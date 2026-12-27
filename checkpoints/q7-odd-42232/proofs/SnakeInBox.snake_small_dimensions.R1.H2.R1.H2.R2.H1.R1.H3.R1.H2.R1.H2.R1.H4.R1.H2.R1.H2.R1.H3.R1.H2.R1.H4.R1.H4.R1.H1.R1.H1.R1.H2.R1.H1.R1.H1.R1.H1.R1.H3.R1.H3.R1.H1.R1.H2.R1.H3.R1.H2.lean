import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2474167 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274616839) (lf 155653) (lf 155653)) (lf 1417261) (lf 6241755211) (lf 141303419363565)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 121510599237829) (lf 3326211)) (node (lf 50031738707987) (lf 103916399648939) (lf 8523604059) (lf 3211569)) (node (lf 2885984291) (lf 140750240579760) (lf 130857723322570) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 12080783412) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 15906611405) (lf 679987)) (node (node (lf 117108525703317) (lf 14228717640) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608667668) (lf 1540282755110715414) (lf 3326221)) (node (lf 4093911069) (lf 4094124077) (lf 193520355475488) (lf 3211577)) (node (lf 12081004709) (lf 14295834821) (lf 7584194637) (lf 3482023))) (node (node (node (lf 1417361) (lf 16644186232) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 16040730831) (lf 7315628093)) (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 122610379350219) (lf 3293463)) (node (lf 1302559) (lf 69823216705591) (lf 16040648871) (lf 3227975)) (node (lf 26940786647049) (lf 1477224663142154248) (lf 69826438324303) (lf 3375485))) (node (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 11216124826914660876304) (lf 101553901283135817486237712) (lf 140754603065534)) (node (lf 88520954929301) (lf 66524279119897) (lf 761885) (lf 3457315)) (node (lf 10671579287) (lf 105015911309487) (lf 136904835670185) (lf 3424599)) (node (lf 1044931881915957384) (lf 58829979639883) (lf 16040943791) (lf 1187845)))) (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 3288703013) (lf 6241755205) (lf 132507057856689)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 12282405043) (lf 990910679573217428) (lf 3482023)) (node (lf 102815008792731) (lf 105015911276699) (lf 8523603999) (lf 3391797)) (node (lf 1351717) (lf 140750106263712) (lf 130857655943338) (lf 3359083))) (node (node (node (lf 92369178460297) (lf 12483436602) (lf 92369178460297) (lf 92369178460297)) (lf 8707709976289488486564) (lf 5436465223) (lf 2039929)) (node (node (lf 116558702772373) (lf 136352864600136) (lf 116558702772373) (lf 116558702772373)) (lf 103366241173668) (lf 136903761928345) (lf 3260687)) (node (lf 6241624093) (lf 11658617006051033448476) (lf 876643) (lf 3522875)) (node (lf 30239724199971) (lf 1630279) (lf 132507057873101) (lf 3424627))) (node (node (node (lf 1679533) (lf 98966247473176) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 14966972615) (lf 208914457788476)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 104465887019158) (lf 999920078253867210) (lf 3473689)) (node (lf 6375612447) (lf 69823216672799) (lf 15570878630) (lf 3424585)) (node (lf 10920724715757726105608) (lf 128107668906183) (lf 13503584176538449985582) (lf 3473789))) (node (node (node (lf 1695919) (lf 128654135607336) (lf 1695919) (lf 1695919)) (lf 16174686383) (lf 132505178579145) (lf 141304358969585)) (node (lf 119307817394325) (lf 34638710399019) (lf 121510263619740) (lf 3227943)) (node (lf 14966579351) (lf 140200551866527) (lf 61030211084331) (lf 3359067)) (node (lf 58827026554915) (lf 120410416455883) (lf 17114718383) (lf 12214255621)))) (node (node (node (node (lf 303109) (lf 16107044871) (lf 303109) (lf 303109)) (lf 7315234853) (lf 13758980293) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 6376022039) (lf 3178761)) (node (lf 102265185861787) (lf 855787295844221082) (lf 122610177917086) (lf 3522869)) (node (lf 29140078370853) (lf 1663175) (lf 62129722712109) (lf 3211631))) (node (node (node (lf 368657) (lf 1736849) (lf 368657) (lf 368657)) (lf 4228259887) (lf 6375989323) (lf 25233924152)) (node (node (lf 1677910035) (lf 16107864176) (lf 1677910035) (lf 1677910035)) (lf 103366241058964) (lf 1794139) (lf 3522835)) (node (lf 14832345243) (lf 103916399665325) (lf 195720318304324) (lf 3309887)) (node (lf 11745435815) (lf 1646791) (lf 130307833036972) (lf 3408249))) (node (node (node (lf 647185) (lf 14228324376) (lf 647185) (lf 647185)) (lf 16040452263) (lf 1712209) (lf 69826438225983)) (node (lf 31338296188951) (lf 31339772813353) (lf 999919527894007962) (lf 3195163)) (node (lf 4228112407) (lf 12819325103) (lf 16175145161) (lf 3162443)) (node (lf 92919941079177) (lf 8560262142083443769540) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 270353) (lf 100067638165556) (lf 270353) (lf 270353)) (lf 16174686377) (lf 1080978823225868432) (lf 141304291852528)) (node (lf 972865490711134356) (lf 34638576115739) (lf 8523604059) (lf 3424553)) (node (lf 2214846489) (lf 12819341489) (lf 13355938164705535475754) (lf 3318163)) (node (lf 10994736874783114616866) (lf 129207314784459) (lf 62129856716849) (lf 14630469637)))) (node (node (node (node (lf 319495) (lf 10201735192) (lf 319495) (lf 319495)) (lf 12684992683) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 1540282755110715414) (lf 3195149)) (node (lf 2214830107) (lf 1548349) (lf 6376103969) (lf 3473719)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 7315742765) (lf 3375473))) (node (node (node (lf 368669) (lf 15704662122) (lf 368669) (lf 368669)) (lf 7449468971) (lf 7449862223) (lf 17181909224)) (node (node (lf 30238650327059) (lf 131956025983066) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3277077)) (node (lf 12684861589) (lf 851282596235411612) (lf 195720318058532) (lf 3195205)) (node (lf 1384489) (lf 44535120453701) (lf 62129856929871) (lf 3506553))) (node (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 62125695688745) (lf 5436448841) (lf 1720444884026638398)) (node (lf 10330428900450345598996) (lf 66524279136297) (lf 6241869853) (lf 3211553)) (node (lf 10805829787) (lf 12819292319) (lf 15638012073) (lf 3211601)) (node (lf 128104984289445) (lf 8560262142083443769480) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 1319057) (lf 119858847760436) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 6107586579) (lf 3219847)) (node (lf 1269787) (lf 11584834534455804051482) (lf 778271) (lf 3195179)) (node (lf 10805829785) (lf 17248526513) (lf 131407546245323) (lf 3473761)) (node (lf 102266259734699) (lf 15772377291) (lf 13577312605488510795824) (lf 17046683653))))) (node (node (node (node (node (lf 286725) (lf 12080021511) (lf 286725) (lf 286725)) (lf 3288703019) (lf 5436448837) (lf 141303419363561)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 119311307415701) (lf 3350935)) (node (lf 10404224882845128286226) (lf 103916399648923) (lf 69825364451407) (lf 3244337)) (node (lf 6644080675) (lf 140750240579744) (lf 130857723322538) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 12214255633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 8707854109071898132676) (lf 203416228479026)) (node (node (lf 117110136316053) (lf 119860189937736) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995733) (lf 136903762026697) (lf 3162383)) (node (lf 6241394717) (lf 4094124061) (lf 1585318752055590944) (lf 3359035)) (node (lf 1368103) (lf 14295867589) (lf 7584194605) (lf 3506545))) (node (node (node (lf 1679505) (lf 17046683665) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 13893198023) (lf 25502253148)) (node (node (lf 10604445847) (lf 139653681234026) (lf 10604445847) (lf 10604445847)) (lf 105015642841255) (lf 122610379350171) (lf 3375385)) (node (lf 2214846491) (lf 69823216705583) (lf 15973810374) (lf 3342663)) (node (lf 89462576903014139050622984) (lf 1477224663142137864) (lf 69826438324271) (lf 3391869))) (node (node (node (lf 1695889) (lf 109962437656616) (lf 1695889) (lf 1695889)) (lf 11879702701) (lf 114912858317001) (lf 140754602934462)) (node (lf 119307280507029) (lf 66524279021593) (lf 121510733455565) (lf 3227941)) (node (lf 12819095707) (lf 105015911309471) (lf 1117024664621220008) (lf 3473751)) (node (lf 1044931881915941000) (lf 1486237360290627659) (lf 140203773485263) (lf 10200743941)))) (node (node (node (node (lf 1161947396767268868) (lf 1736711) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4094042157) (lf 7315497029) (lf 141303419347121)) (node (node (lf 3422773267) (lf 128655075131446) (lf 3422773267) (lf 3422773267)) (lf 12550840499) (lf 972894631594852500) (lf 3514795)) (node (lf 120407194837147) (lf 105015911211163) (lf 140202699612367) (lf 3424565)) (node (lf 29139809902627) (lf 1630405) (lf 1941613) (lf 3391851))) (node (node (node (lf 109961364504713) (lf 13422362641) (lf 109961364504713) (lf 109961364504713)) (lf 1433647) (lf 6376005711) (lf 3080313)) (node (node (lf 116560313417877) (lf 139651399532616) (lf 116560313417877) (lf 116560313417877)) (lf 103366241173652) (lf 136354006204616) (lf 3293455)) (node (lf 10805813403) (lf 12685107381) (lf 811043) (lf 3277117)) (node (lf 10846892702916925472774) (lf 5302198343) (lf 132507057873069) (lf 3473779))) (node (node (node (lf 112161730035856) (lf 100065759117336) (lf 112161730035856) (lf 112161730035856)) (lf 12819226795) (lf 16040714439) (lf 208914457788476)) (node (lf 18143619768341) (lf 100617260679318) (lf 999920078253867162) (lf 3490073)) (node (lf 2080595991) (lf 11732412989545260630046) (lf 130857454583974) (lf 3457353)) (node (lf 10920724719606218145800) (lf 128107132035269) (lf 16175194347) (lf 3506557))) (node (node (node (lf 113261375897744) (lf 131952670539816) (lf 113261375897744) (lf 113261375897744)) (lf 11879686313) (lf 941365585509941392) (lf 17249067257)) (node (lf 119307280490633) (lf 34638710399003) (lf 1826911) (lf 3309863)) (node (lf 14966841503) (lf 140200551833775) (lf 59930565173323) (lf 3391835)) (node (lf 58827831894059) (lf 129206509478091) (lf 9372026984762365821102) (lf 12482723845)))) (node (node (node (node (lf 565253) (lf 16643981319) (lf 565253) (lf 565253)) (lf 7315365933) (lf 14832738507) (lf 9445818464107210014896)) (node (node (lf 15944596496403) (lf 109963645616186) (lf 15944596496403) (lf 15944596496403)) (lf 33538661834789) (lf 5570617367) (lf 3211529)) (node (lf 119857371906203) (lf 855787295844155546) (lf 139652943790238) (lf 3359031)) (node (lf 3020234789) (lf 1728711) (lf 893035) (lf 3285391))) (node (node (node (lf 630801) (lf 14630469649) (lf 630801) (lf 630801)) (lf 7449485359) (lf 7449731147) (lf 25233924152)) (node (node (lf 30238650343447) (lf 16644735096) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 51133398278171) (lf 3178773)) (node (lf 10805813397) (lf 103916399665309) (lf 195720318304292) (lf 3350935)) (node (lf 12282306727) (lf 13893181639) (lf 131957301805228) (lf 3424633))) (node (node (node (lf 253959) (lf 119856968712216) (lf 253959) (lf 253959)) (lf 16040583343) (lf 5436465225) (lf 210015244632158)) (node (lf 31337759301641) (lf 31339772813337) (lf 1810525) (lf 3277083)) (node (lf 6375596055) (lf 12819325087) (lf 16175145129) (lf 3195211)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 17114734831) (lf 3408255))) (node (node (node (lf 401425) (lf 102266661453876) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 1728595) (lf 3162371)) (node (lf 972861642219094152) (lf 34638576050203) (lf 6376087583) (lf 3457321)) (node (lf 2214830105) (lf 17248542909) (lf 13355938164705535279146) (lf 3375457)) (node (lf 102816082665643) (lf 14698537163) (lf 62129722499121) (lf 15704342533)))) (node (node (node (node (lf 581639) (lf 11274616849) (lf 581639) (lf 581639)) (lf 15906218155) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 10182728842672787832836) (lf 131953878499386) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11363464596172608782356) (lf 188022797254678) (lf 3244301)) (node (lf 1946378261) (lf 33539064504365) (lf 6376005665) (lf 3506487)) (node (lf 99517413531813) (lf 5167980613) (lf 925805) (lf 3408241))) (node (node (node (lf 630813) (lf 16107044881) (lf 630813) (lf 630813)) (lf 4228243495) (lf 14027448523) (lf 17181909208)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 11437260579666835947542) (lf 12765561280206010400794) (lf 3162391)) (node (lf 14832345237) (lf 1564735) (lf 16040927431) (lf 3227973)) (node (lf 26940786663461) (lf 40136939708425) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 647215) (lf 139648178307096) (lf 647215) (lf 647215)) (lf 62125695672361) (lf 62127843418185) (lf 141304358756543)) (node (lf 10330428896601853558792) (lf 66524279136281) (lf 6241869901) (lf 3277089)) (node (lf 10805829783) (lf 17114325175) (lf 136905372803273) (lf 3342673)) (node (lf 792726454291169416) (lf 8560262142083443753096) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 1450129) (lf 128654940913716) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 14698586323) (lf 3227907)) (node (lf 32437539397651) (lf 11584834534455803985946) (lf 8523604047) (lf 3260715)) (node (lf 10805813401) (lf 17248526497) (lf 131407546245291) (lf 3490145)) (node (lf 128654538801323) (lf 1679437) (lf 13577312605488510795824) (lf 139271))))) (node (node (node (node (node (lf 155655) (lf 12214255623) (lf 155655) (lf 155655)) (lf 3020251173) (lf 6241787981) (lf 141303419363537)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 121510330671253) (lf 3416479)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 69825364451359) (lf 3309873)) (node (lf 2886000675) (lf 1153025970829394080) (lf 1071986469458493610) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 12215001142) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 1695823) (lf 1728691)) (node (node (lf 117110136348821) (lf 128656283091016) (lf 117110136348821) (lf 117110136348821)) (lf 99517816152213) (lf 119311307448473) (lf 3211535)) (node (lf 4093878293) (lf 4094074925) (lf 193520355377184) (lf 3391803)) (node (lf 30239321546787) (lf 117111747322053) (lf 893005) (lf 3359091))) (node (node (node (lf 1417373) (lf 17046839422) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 14966972619) (lf 25502253116)) (node (node (lf 12215058583) (lf 136355548954736) (lf 12215058583) (lf 12215058583)) (lf 100617327796375) (lf 121510733373595) (lf 3408153)) (node (lf 2214846487) (lf 69823216705567) (lf 15973810342) (lf 3375433)) (node (lf 10920724719606218145828) (lf 119311039013063) (lf 13503521126143666798638) (lf 3416479))) (node (node (node (lf 1433759) (lf 14228455464) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 132505178595533) (lf 1153061708313116862)) (node (lf 119307817394327) (lf 11511308765289750265880) (lf 121510733455517) (lf 3162407)) (node (lf 14966579355) (lf 140200551866551) (lf 1925227) (lf 3490135)) (node (lf 1400875) (lf 1486246156383649867) (lf 140203773485231) (lf 11274616837)))) (node (node (node (node (lf 73733) (lf 14630469639) (lf 73733) (lf 73733)) (lf 7315267629) (lf 7315628109) (lf 141303419314385)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 12550856883) (lf 990909030104334484) (lf 3547567)) (node (lf 120409073885339) (lf 102816351084699) (lf 140202699612319) (lf 3473717)) (node (lf 2751766563) (lf 1663173) (lf 7584194667) (lf 3457387))) (node (node (node (lf 109962438246537) (lf 13422960712) (lf 109962438246537) (lf 109962438246537)) (lf 3288719403) (lf 7449747535) (lf 25233924152)) (node (node (lf 1237015) (lf 14631469146) (lf 1237015) (lf 1237015)) (lf 99517749035156) (lf 119311240331416) (lf 3326223)) (node (lf 10537361557) (lf 12685107373) (lf 7315677221) (lf 3162431)) (node (lf 10846928735012479320070) (lf 1468216364308684806) (lf 131957302051020) (lf 3252619))) (node (node (node (lf 253969) (lf 102264782405656) (lf 253969) (lf 253969)) (lf 16040452267) (lf 16040845519) (lf 208914457788476)) (node (lf 13745439023113) (lf 104465886920854) (lf 999920078253801626) (lf 3522841)) (node (lf 4228112411) (lf 11732696719070832476190) (lf 15973531814) (lf 3490121)) (node (lf 10920724719606218129416) (lf 128107668906181) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 1080978823360118928) (lf 17249067249)) (node (lf 119307817394313) (lf 33539064487963) (lf 778331) (lf 3375401)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 61030076801099) (lf 3440987)) (node (lf 58827831861283) (lf 14698520779) (lf 1974385) (lf 13422362629)))) (node (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 11879686315) (lf 15906480331) (lf 8892402629997261095088)) (node (node (lf 29138736029715) (lf 14228602938) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286629) (lf 6375923735) (lf 3227913)) (node (lf 119859250954395) (lf 846779546229620890) (lf 139652943691934) (lf 3408183)) (node (lf 3557105701) (lf 1728715) (lf 7315742765) (lf 3309935))) (node (node (node (lf 237573) (lf 14630920282) (lf 237573) (lf 237573)) (lf 3154468903) (lf 6375989319) (lf 141303956185305)) (node (node (lf 2080579607) (lf 17047388286) (lf 2080579607) (lf 2080579607)) (lf 34638441930775) (lf 12765570287955625001034) (lf 3195157)) (node (lf 12684894365) (lf 12685058221) (lf 195719646969892) (lf 3547567)) (node (lf 12282355879) (lf 1695943) (lf 1957999) (lf 3449251))) (node (node (node (lf 647175) (lf 128653061865496) (lf 647175) (lf 647175)) (lf 8781505959783715651750) (lf 62127843434569) (lf 210015244632126)) (node (lf 31338296188949) (lf 66524279136309) (lf 6241869901) (lf 3522847)) (node (lf 6375858207) (lf 17114325179) (lf 16712016073) (lf 3342667)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 16175194319) (lf 3441023))) (node (node (node (lf 663569) (lf 109963242962996) (lf 663569) (lf 663569)) (lf 1466419) (lf 745555) (lf 3187075)) (node (lf 972865490711134344) (lf 32439015923739) (lf 778319) (lf 3506473)) (node (lf 10625473221738958618640) (lf 17248542897) (lf 13355929156955920744490) (lf 3408225)) (node (lf 129205167038635) (lf 15772278987) (lf 1657386792662171728) (lf 16107044869)))) (node (node (node (node (lf 1122313) (lf 11275477032) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 14832738501) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 136351925076026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11363446580124630417428) (lf 188021991850006) (lf 3260685)) (node (lf 4093878299) (lf 33539064504349) (lf 6241787937) (lf 3522871)) (node (lf 11544101029) (lf 1459208065542299652) (lf 7584194637) (lf 3441009))) (node (node (node (lf 9887797121271134814212) (lf 16107315312) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 14027448519) (lf 16712007896)) (node (node (lf 3691241495) (lf 139652607492186) (lf 3691241495) (lf 3691241495)) (lf 11437233557518980268054) (lf 12765570287405265141786) (lf 3211543)) (node (lf 14832607389) (lf 34638576148527) (lf 16040927399) (lf 3342661)) (node (lf 22542605918217) (lf 1477224663142154308) (lf 69826572574799) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 7583965261) (lf 140203773386943)) (node (lf 10330428900450345598984) (lf 31339638497305) (lf 6241869853) (lf 3293473)) (node (lf 12819112095) (lf 17114325167) (lf 136905372803241) (lf 3359063)) (node (lf 1044931881915957412) (lf 1663051) (lf 17114718443) (lf 57349))) (node (node (node (lf 1712273) (lf 131953475846196) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 1745107) (lf 3252619)) (node (lf 50031738724379) (lf 11584825526706189451290) (lf 8523603999) (lf 3309867)) (node (lf 725166411895472272) (lf 17248428193) (lf 130307900137643) (lf 3514795)) (node (lf 128655344107691) (lf 5436448843) (lf 1657386792661942320) (lf 1187847))))) (node (node (node (node (node (lf 286727) (lf 12482723847) (lf 286727) (lf 286727)) (lf 7315234859) (lf 7315529805) (lf 141303419347177)) (node (node (lf 3422740499) (lf 14228570166) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 990910679573217476) (lf 3449251)) (node (lf 10404369013426501156891) (lf 105015911276715) (lf 8523604047) (lf 3375413)) (node (lf 87650737709102135901454371) (lf 140750240481440) (lf 129758144315562) (lf 3506533))) (node (node (node (lf 110512261243017) (lf 12482723857) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 5436465227) (lf 1720498)) (node (node (lf 98966516727957) (lf 131954818023496) (lf 98966516727957) (lf 98966516727957)) (lf 103915996881045) (lf 136903762026649) (lf 3244303)) (node (lf 6241361941) (lf 4094074909) (lf 193520221159456) (lf 3440955)) (node (lf 30239724216359) (lf 116561924391109) (lf 892973) (lf 3391859))) (node (node (node (lf 1679517) (lf 92369177608216) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 16040714443) (lf 25502122044)) (node (node (lf 12215107735) (lf 139654083887216) (lf 12215107735) (lf 12215107735)) (lf 104465887019174) (lf 122610245001371) (lf 3424537)) (node (lf 4228128799) (lf 69823216672815) (lf 130857454583974) (lf 3408201)) (node (lf 10920688686960707141640) (lf 114912455614601) (lf 13503584177088541343790) (lf 3441021))) (node (node (node (lf 1695903) (lf 119858042454056) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 132505178595529) (lf 140203706269886)) (node (lf 88520954912905) (lf 1531963) (lf 121510666272924) (lf 3211559)) (node (lf 12819095703) (lf 140200551866543) (lf 61030211084363) (lf 3539287)) (node (lf 58827831877675) (lf 13893214411) (lf 17114718415) (lf 12080021509)))) (node (node (node (node (lf 172037) (lf 15704342535) (lf 172037) (lf 172037)) (lf 4094009381) (lf 14027432139) (lf 141303419314353)) (node (node (lf 82814444134824463330082835) (lf 136351656640566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102266796671155) (lf 990910679573102740) (lf 3383707)) (node (lf 120409073901723) (lf 855787295844221098) (lf 139652943790286) (lf 3506485)) (node (lf 3557072931) (lf 1728709) (lf 7584194667) (lf 3162479))) (node (node (node (lf 237585) (lf 1736721) (lf 237585) (lf 237585)) (lf 3288719399) (lf 5302214727) (lf 25233924152)) (node (node (lf 30238247673875) (lf 15705210986) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 136354006106264) (lf 3424531)) (node (lf 12684861595) (lf 12685107357) (lf 7315431461) (lf 3277119)) (node (lf 100617059377319) (lf 13893181639) (lf 131957302050988) (lf 3375481))) (node (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (lf 12819226791) (lf 8781650092566125297862) (lf 2089087)) (node (lf 18143619768329) (lf 855784546461073558) (lf 990912328639266970) (lf 3162395)) (node (lf 6375596059) (lf 12819325111) (lf 16712081641) (lf 3539273)) (node (lf 97318121824421) (lf 119310502109321) (lf 132507192090831) (lf 3359103))) (node (node (node (lf 139273) (lf 139649252048936) (lf 139273) (lf 139273)) (lf 16174686381) (lf 1080978823360086160) (lf 17249018097)) (node (lf 720660063086346376) (lf 33539064422427) (lf 6376087631) (lf 3408169)) (node (lf 1318945) (lf 9371806279240076607646) (lf 13355938164705535475786) (lf 3490139)) (node (lf 10994520702001000833058) (lf 15772262603) (lf 62129856946257) (lf 1736709)))) (node (node (node (node (lf 188423) (lf 10200743953) (lf 188423) (lf 188423)) (lf 11611234469) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 29139004465171) (lf 119859250413626) (lf 29139004465171) (lf 29139004465171)) (lf 93089501971846011145191444) (lf 188022797254726) (lf 3178765)) (node (lf 1286173) (lf 855786745484361882) (lf 6376104017) (lf 3424567)) (node (lf 3557138469) (lf 115462278529220) (lf 7315742797) (lf 3342703))) (node (node (node (lf 368645) (lf 15704342545) (lf 368645) (lf 368645)) (lf 4228243499) (lf 7449731143) (lf 140754200363224)) (node (node (lf 3691192343) (lf 128657491050586) (lf 3691192343) (lf 3691192343)) (lf 34638307680279) (lf 12765570287955625000986) (lf 3227925)) (node (lf 14832378013) (lf 12685058205) (lf 1603340847549022244) (lf 3178821)) (node (lf 100067236446375) (lf 1646665) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (lf 1450033) (lf 7583965263) (lf 210015244501054)) (node (lf 10330320810210796666888) (lf 31339772715033) (lf 761947) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 12819292335) (lf 16712016041) (lf 3178833)) (node (lf 97318121808009) (lf 8560262138234951729288) (lf 16175194287) (lf 3473791))) (node (node (node (lf 1187977) (lf 14228553780) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 679955) (lf 3195139)) (node (lf 972865490711117960) (lf 11584834534455804051498) (lf 1040479) (lf 3162411)) (node (lf 10805829789) (lf 17248542881) (lf 13355938164155175485482) (lf 3440993)) (node (lf 129205167055019) (lf 129207314800843) (lf 1657386792662171696) (lf 16643981317)))) (node (node (node (node (lf 40134926082057) (lf 12080021521) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 15906480325) (lf 811059)) (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 188022797156374) (lf 3293453)) (node (lf 2214830101) (lf 4094124085) (lf 193520355475536) (lf 3178809)) (node (lf 12080971941) (lf 13758963909) (lf 7584194605) (lf 3457393))) (node (node (node (lf 1286289) (lf 16643981329) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 14966989007) (lf 140754200363224)) (node (node (lf 84022336846697872777953286) (lf 131957099724906) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579666835849238) (lf 122610379350227) (lf 3227927)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 15637995687) (lf 3162439)) (node (lf 31339370061861) (lf 1477220814650114056) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 7583965257) (lf 140754603065566)) (node (lf 10330428900450345582600) (lf 66524279119913) (lf 761933) (lf 3424547)) (node (lf 14966595743) (lf 17114325151) (lf 132506789159081) (lf 3408215)) (node (lf 1044928033423917192) (lf 58829979623499) (lf 16040943823) (lf 139269))) (node (node (node (lf 1543675923) (lf 136351522422836) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 1794259) (lf 3260675)) (node (lf 50031738740763) (lf 11584834533905444192282) (lf 6376087631) (lf 3178801)) (node (lf 2617548835) (lf 104466222547104) (lf 131407411765419) (lf 3375461)) (node (lf 128655344124075) (lf 5167996997) (lf 1657386792527724592) (lf 10200743943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1522465c0a30915 0xe342c048cd8366 0x1e943e887ae919f 0x1f1a468c6230c5a) (w 0x235632188d38d0e 0x19e446bc6a500b9 0x19dc3df86a491b3 0xe5a46dc00b00ba)) (q (w 0xd0432a48dd87e6 0xa2c195831091bf 0xfdc28584c891c3 0x2396341875a91c7) (w 0x239e34787af0c55 0x1f4438948e98eba 0x1a5a476c7af11d7 0x2c01e86730f7a))) (q (q (w 0x23c61fc858691df 0x1a62479c6730015 0x23de01e88f58cf2 0x105402548f98d4a) (w 0x23ee2c18589044e 0x23f6286850b00d5 0xaea47fc44d0991 0x1a243c24901816e)) (q (w 0x240e1a983108f0b 0x1ec2482c8fd0ccd 0x24263c089078f8a 0x197a485c399072d) (w 0x94c035490d8cd2 0x1e22488c447121f 0x244e3e087898fa2 0x245629485930add)))) (q (q (q (w 0x15c248bc5cb0b11 0x243a48cc5290b1a 0x1ef439b490f8896 0x8b40f7491b8ea2) (w 0x19e433b800a845b 0x16842d1803c8cef 0x104c2108586923b 0xa6248fc13d09ce)) (q (w 0x1bea490c279063e 0x40c0f786d30f26 0xdc01a80030002 0xc3ee81ac806f) (w 0xefc21483c283df 0x7be05b81ee8df7 0x7ba491c2890595 0x8d436886790dce))) (q (q (w 0x4c00686fa83df 0x18c44838708924b 0x440078297120f 0xdb41b5806a924f) (w 0x24943f6436b8ff2 0x1f3c32b836a924b 0xa243d782cf0d1e 0x1f8449387e70c66)) (q (w 0x125c1d4854886d7 0x1d743a389250aaa 0x1c1c384868f0d0a 0x1fdc49187e7052e) (w 0x17421284ff06d6 0x6b4374867d0d4e 0x4400780030fba 0x1fa411a81a30fbe))))) (q (q (q (q (w 0x248c3f3436b88ea 0x440078707052e 0x41405b836a852f 0x2b401a800103de) (w 0xbbc17a82f301a2 0xde0a58235006e 0x18e20f7c7ad0e81 0x1ed43ea42358cde)) (q (w 0x14d21b5c76105eb 0x1edc31944ff8c3a 0x1a2c3a6467d8d12 0x24961df86f50e83) (w 0xb3233ec67d0de5 0x3c14e49298676 0x24b613c892b8022 0x1f841b1836100d5))) (q (q (w 0xd641ab806a925f 0x24c621287e1059a 0x24be146892f059d 0xbdc499c68f0e45) (w 0x9e418f8297126b 0x1a9433c86d10206 0x43ee893100ba 0x248c3f380350fbe)) (q (w 0x68c3f48929045e 0x248c49687e6852f 0x17411e86549253 0xcec1b286a50ff2) (w 0x1b4416784250cf2 0x1fac081828d125e 0x1a143e787091252 0x73437686ef0d1e)))) (q (q (q (w 0x1f7405b87e9052e 0x1f7c008800d0002 0x3440a580ad006a 0x1ba201bc0370346) (w 0x1e843db42978f5a 0x24a626b86468dd3 0x1ecc497c7b50f39 0x24de48486309263)) (q (w 0x24e600980110a6a 0x1ebc49dc7d10f9d 0x24fe3c2870c927b 0x25063e287090539) (w 0x3c4a1c6310f62 0x24f431749458022 0x25263d8862e928f 0x1f9a346c68d0e21))) (q (q (w 0x4400789231286 0x1c4430f89388e23 0x1fb2388c7e90346 0x23341d483b1077e) (w 0x1d1c009800d0aae 0xc7c15087090d0a 0xb2c3f3828d0fd6 0x3c38887f71246)) (q (w 0x1fa43f281a30022 0x24e648382988e23 0x2b401b80b70e21 0x9c41c4403781a2) (w 0x1ba637486f28e23 0xb224a5c67d0391 0x13c432b494d8512 0x25461aa88e0929f)))))) (q (q (q (q (q (w 0x191a4a9c66b0c71 0x255626b86850f86 0x1ec44abc7c50f85 0x256e319864712b3) (w 0x18e24aec5d30cc1 0x7243f2495f8aae 0x258e1d1848692c3 0x1f924b2c6890de5)) (q (w 0x1e642fb49678366 0xb224b4c7cf0d1e 0x70c3f2496b851a 0x25be138838692db) (w 0x25c634787cf0cad 0x1f9c18f8279124d 0x16f43294927929a 0x125c21b865292e7))) (q (q (w 0x18bc49e865692eb 0x194c11f834a92ef 0x249c4b587ea92f3 0xfe426749278fd2) (w 0x135c2c787f10fe6 0x191432387f509a6 0x7544b6497b8cde 0xe1c31c825712db)) (q (w 0x1a1c37787c712f6 0xa74384870b0d0a 0x189414687eb063e 0xb2416687e704ea) (w 0x3449387f7129a 0x1fa407c8011001e 0x25de27b8976924f 0x248c4b0c1b312c1)))) (q (q (q (w 0x4400689210fce 0x1f924bdc34f0fd6 0x340e4897d92be 0x1c1c4bd497f8022) (w 0x195c3e7868f0dda 0xd6c3fc897b89ee 0x1fa40b789270676 0x2b40688037016e)) (q (w 0x249e3df86d0806f 0x260602e81050d4a 0x19524c1c28b0621 0x18f24c2c6570872) (w 0x1ecc31649878ac2 0x1b3a4c5c6871313 0x1a1c3d946cf8f7a 0x156e2ad8636931b))) (q (q (w 0x1b2a17ac2f50ca9 0x26463dc898f8efa 0x1e024c9c62f01be 0x265e3a389958f8a) (w 0x153c1e1845f0fe9 0x194a4ccc013001a 0x1f14384499b928e 0x267e2168652933b)) (q (w 0x1dda4d0c4fb0a4a 0x93c03549a38d0e 0xa844ce86c4849f 0x44007800d01be) (w 0x269649d87728543 0x6cc49149a78ca6 0x3c00689929353 0x239e47387ce9327))))) (q (q (q (q (w 0x179c32f49ab8caa 0x14041198980935b 0x1f7432b86550a0e 0x260601a87df0002) (w 0x1fe44d7c4f70cad 0xd9418849b18cd6 0x68c4b049b3851a 0x2586008800d1246)) (q (w 0x153c4dac1b30a89 0x16fc0e187f50fca 0x19e4352805d047a 0x14042da81050da2) (w 0x195c4c086550a0e 0x4400680010fba 0x25aa000c0350fbe 0x1f3c0004679869e))) (q (q (w 0x1a2437986c30d1e 0x3400780df0d92 0x68c4b686388003 0xd6c1c082cd04ae) (w 0xa8418c80010ff2 0x1bcc4d889610fce 0x1b2434786890f9e 0x3c00680df0d86)) (q (w 0x166c29c40018022 0x195c3e7868f0efe 0x4433787f509ee 0x17cc29c46d18026) (w 0x153c3f687f50786 0x257c3f281c70aaa 0x3449181a30c72 0x1d1437680130022)))) (q (q (q (w 0xb744be45f38efe 0x17ce2f986f38fce 0x260424a8925038d 0x4c008800d0cae) (w 0x1f942aa87ed0296 0x248c0d186390366 0x1a3c3e786f3015a 0x1fa400086d10be6)) (q (w 0x2b40a58037016e 0x1f7616e89668da3 0xd6c4a682cd0fce 0x2b400086d10ff2) (w 0x2dc3f480370296 0x1b46469870a8003 0x1fac17587dd0541 0x25343f38679059a))) (q (q (w 0x1fa405680010676 0x2532000c037016e 0x26a43f342a186b6 0xbae17182e10fca) (w 0x1fa400087f71326 0x601b80ad016e 0x1dfa01bc6d10c8d 0x1ed437847dd9276)) (q (w 0x249627585248de3 0x25863f6845f0785 0xf0a4b3c59b0c85 0x1d1c4cc496b8a3a) (w 0x25f64cb83c292db 0x16dc2c585830fe5 0x194c32281e50b6a 0x1c8c3e787c705fa))))))) (q (q (q (q (q (q (w 0x1c1c385868f0d0e 0x4413c831f1242 0xcec0d1897a9303 0x26043f3894d1246) (w 0x1fe43fa87eb09ee 0x1fa4335866f0cf2 0x195c24a83be92f7 0x1a3c34587cf0e9a)) (q (w 0x4c00686ed0dea 0x11d427684b6877f 0x15541df87ec8e9b 0x1fe44af87e50392) (w 0x248c19d835b0346 0x18e40068011129a 0x1fa4056800112f6 0xc7c17c43bf816e))) (q (q (w 0x68c166833b1303 0x1a1439186ef12fe 0xa7438387090d1e 0x1fac13c8011001e) (w 0x25ec1df87e70cf2 0x2b405b87e90002 0x15543a289608003 0x1fd44d787cf0d1e)) (q (w 0xcec335866f0ff2 0x18f4009800d129a 0x1c8e2ab87e4877f 0x18f41df87e705ba) (w 0x1fb425187ee877f 0x1a3c3b9852508be 0x1fd427b89af0f9e 0xcec335866f0ff2)))) (q (q (q (w 0x14924bdc3bf129a 0x1fb43ba897f88be 0x1fbc38484a30d0a 0x13dc13c831f053e) (w 0x19e43fc87f50fd6 0x25ec3f3866b0cde 0xefe008800f077e 0x1fe44bdc33b135d)) (q (w 0x1a3c3e7894d06b6 0x406883bf0be6 0x1bcc05680b70fd2 0x2b400080d1077e) (w 0x1ab2000c0b70fd2 0xdfa1dfc05d0d06 0xcac15445f384e2 0x10ac4cf46838516))) (q (q (w 0x1aec3de86d68de7 0x3c13b89429327 0x19e43f549438022 0x166c322492d925a) (w 0x1f3c4bd894c932f 0x266631787af0d1e 0x1c244cc892d0fcd 0x24b631787b10d0a)) (q (w 0x1c2414e82750591 0x4400787b10d0a 0x18bc1ad894d0fce 0x1fdc056892d0ff2) (w 0x24b605b87e90002 0xd2c35487930e5d 0xbac496472f80ba 0x43fb80b70fd2))))) (q (q (q (q (w 0x129c3f74001815a 0x3cc05187ee85d7 0x24b62ab8555005a 0x2b43f082eb0c7a) (w 0x1d724ccc0010fc6 0x1ed43b0499f8fa2 0x26c61b584969353 0x25b24dbc7d10efd)) (q (w 0x4400782771282 0x25b63e286ee9283 0x1fac34287091241 0x1fa41e186790e8e) (w 0x15543f6894108be 0x4c008800d0c7a 0x2b433787f505d6 0x26643f380010fc6))) (q (q (w 0x173448649418fee 0x1f8c175863a921b 0x1fdc4a089998002 0x1f8c175863c9283) (w 0x1f8449642eb8002 0x18d400087e3015a 0x24b63f387f705d6 0x190c4dcc93b0f81)) (q (w 0x1c8e16887229377 0x1a143a3855512c1 0x9e418f829f0e12 0x1c8c3f486790fd6) (w 0x34175866f0fea 0x2b40098011001e 0xbae4a087f7125a 0x2662391c1a30595)))) (q (q (q (w 0x1fca175c7f705d6 0xd044d7492d8b26 0x258627685209283 0x18524ccc1a30a99) (w 0x1e843a549bd8aa6 0x26fe4c6862a8e97 0x13dc4e0c8e70cad 0x27163d8862a9387)) (q (w 0x9ac0f149c78d0a 0x250a4e5c19b1393 0x2424315494385aa 0x273e2a88544939b) (w 0x150a4b6c96d0e11 0xd6c33149d18766 0x1764233861893a7 0x111c21d861893ab))) (q (q (w 0xb7400f80de93af 0x1f42d8861a93b3 0x7824edc0410086 0x172c46049dd8366) (w 0x11ec26549df8a52 0x1d463de875093c3 0x3f408083df11dd 0x79c0f684b7096a)) (q (w 0x1aac3b8879493c7 0x1f0a4f2c05d0b8a 0x27a632189e7938e 0x14c44f5c8d50f05) (w 0x27be1ad838693db 0x164c32149f1904a 0x23ce33a88f293e7 0x207246cc8d90d31)))))) (q (q (q (q (q (w 0x20924fac55905c6 0x1eca4fbc1e10366 0x18ac42048d591aa 0x27ee34b803c93f3) (w 0x19824fec5590a85 0x26414d49ff86b6 0x1e416a89f09403 0x16c430a49f180f6)) (q (w 0x28161d4849c9407 0xdfc503c3190c89 0x1e431082c10676 0x9d41604a0980f6) (w 0x11fc33386270676 0x1dc0ed81e30a7a 0x13b4422883500f6 0x282424d84eb09ee))) (q (q (w 0x20a434188209413 0x282e0c4827f04ee 0xa6c506c31906fd 0x24425580a31042) (w 0x1dc0f180ef0ab2 0x283e19d807b00f2 0xae247cc8f900b9 0x18a43848a0b141e)) (q (w 0x282405b8819015a 0x1ebc34787130eba 0x6243e1852f0c56 0x156405184aa9417) (w 0xb540f180ef1042 0x2b405b88191416 0x1ec03c80771412 0x14bc31487c30312)))) (q (q (q (w 0x1ebc347875d0e26 0x68c0ed4a098c56 0x1ec03b8a091417 0x6cc0ed4a098312) (w 0x1dc5048825141f 0x14c2504c18900f6 0x14c2508c5290b1a 0x1e04509c5290b26)) (q (w 0x1c5a504ca091072 0x78a17ac2b905ea 0x28244208a158aae 0x28260c4807b00ee) (w 0xaa2497c92f0d8d 0x191413a8a178632 0x9fc3114a198c46 0xf427086429437))) (q (q (w 0x2c33986750d2e 0x1ff43f0806d08ee 0x20e42948a188ce7 0x1e9c0c4839b0ce6) (w 0x20840c681930f86 0x14bc504881d032a 0x20b425188308ce7 0x164c32246738ce6)) (q (w 0x19cc50988389433 0x286441c46738f02 0x3bc14480c6943b 0x1dc02f80a3055a) (w 0x1f0c50e4a1f80f2 0x6f406d4a1d8632 0x24441280b7057a 0xaa415882750512))))) (q (q (q (q (w 0x1a2c38986cb143a 0x18c43d787b90d1e 0x62450f881905c6 0x282440e81951042) (w 0x6f641886731082 0x18ca339c39b0a61 0x1dc507468b85c6 0x271c0de4a0980f6)) (q (w 0x283e22f85fe938f 0xaa250ec45f0be9 0x234c3c14a1f8512 0x1ec03b8a1491a7) (w 0x28860dd85f6942b 0x9fc15c81bf0bed 0xd6c32a88449447 0xcec5108a23104a))) (q (q (w 0x206425388309443 0x6ec5074a2385ae 0x209413f8a230572 0x28842db884506b6) (w 0x153c2aa883d105a 0x18d41c3833b0b26 0x1e6c38a807b00f2 0x208434188290fa6)) (q (w 0x210450a881d032a 0x6240de8685138e 0x13dc3294a159072 0x20f2511c5b71443) (w 0x19ac4228a230cde 0x21043e98a150c72 0x20e40de8685138e 0x16d45108844837b)))) (q (q (q (w 0x1a1c3c18532942b 0x14ca513c7c7144b 0x1f3c3478a298efe 0x28b62c988389457) (w 0x14ca517c5290a65 0x18bc3d886850f02 0x16dc51586529463 0x28d64e685329467)) (q (w 0x28e641c8a378a52 0x1ec03b82db13ed 0x1ec2a789da93ef 0x28ee0b8852493b7) (w 0x197c35184eb00ba 0xf442286970cea 0x82c2da85b90b6e 0x117c50785f50466))) (q (q (w 0x1f8403689db107a 0x211233ac8390ffa 0x117c2fa85b70cd6 0x18543348a1493b7) (w 0x19d431a89db107a 0x137c41884a3105a 0x1f1c50c86430252 0x1a1c3e787750f36)) (q (w 0x1e043c1868f0d0a 0x1f403d85330efe 0x6f402180410b62 0x210433ac8390a52) (w 0x276e0de8a2d1472 0x20c42538a351081 0x276c40c85290b26 0x20624edc1bd1072)))))))) (q (q (q (q (q (q (q (w 0x20e42c684a70cea 0x164c29946759062 0x1ec2a7861a942b 0x10433485b100fa) (w 0x19d441e4a398086 0x163451946759472 0x16d45014a338a52 0x1a3c3e7854f0ca6)) (q (w 0x20f451685330efe 0x19d442284f71466 0x1f403d80430082 0x19d641c81bd0a52) (w 0x147a501c5b70ca5 0x1852516c45f09da 0x2dc24d4a398b6a 0x28fe4cf87ae947b))) (q (q (w 0x191a520c1950539 0x268c3d94a438632 0x1d7c3e287a69347 0x1a3c3d28622948b) (w 0x1d943be871a8d1f 0x291e3da87168f4b 0x117c28f4a498faa 0x29364d1862a9497)) (q (w 0x153c30c4a4f9496 0x294e473865294a3 0x1c4a52ac39907a5 0x16d433049b7936e) (w 0x1a243bc851e94af 0xcec33046898f3e 0x296e146830e94b3 0x1dd252ec5571039)))) (q (q (q (w 0x262c3e34a5f92ae 0x298618f895a9317 0x194a531c8d50c59 0x299e3218a659372) (w 0x3da534c9b90c8d 0x1f443cc4a6b8146 0x29b62fa87cf8f9e 0x18b4537c59b11a9)) (q (w 0x20b2539c83d14e3 0x17c28a4a75949e 0x1f0c3214a7780c6 0x1e44f74a798d0a) (w 0x173430b49ef80f6 0x153c4204a7b9072 0x1f0c34287b10c56 0x186430b858b0c92))) (q (q (w 0xe1c1c4865d0632 0x134c03e807b00f2 0x192653b866d14ee 0x196c32eca4306fd) (w 0x134c03d807913e2 0x1ec434287c314ee 0x191a4f8c8210c56 0x19245394a43863e)) (q (w 0x29d24f8c4d313e2 0x1dc05180f7094a 0x20c427584d300f2 0x27c64f88649107a) (w 0x1e41bf865b0711 0xd6c32e465b80f6 0x29c2539c07b00f2 0x27c440c84d305b6))))) (q (q (q (q (w 0x20924f8c649107a 0x1a1c3e389f114e6 0x29dc269862b0f66 0x27be33589ee8d0f) (w 0x19ac03d8079070d 0x128c525882c93e3 0x1f0c34287750c76 0x191c18c865a8d0b)) (q (w 0x20c427584d30d0a 0x21043358649107a 0xa62324ca770d0e 0x11d451e4037806e) (w 0x1dc2538a6a8d0b 0xc34268468780f2 0x29ce31283f911e2 0x14ca53ac0ad0575))) (q (q (w 0x163c3214a778b1a 0x1dee3be877a94fb 0x207253fc7b90a4e 0x189a4fbc2e313ee) (w 0x1b6c0ba4a818512 0x2a0e02e86a90f26 0x2a1601f804309cd 0x172537ca6f0c55)) (q (w 0x271c51746a78d4e 0xaea4e3c8390b1a 0x16345174a878f4a 0x20f441c81bd1513) (w 0x1e7a545c5d30bba 0x29b45014a8d8f42 0x172c41c4a8f8b6e 0x1ec2c585930c2a)))) (q (q (q (w 0x134c5374a9180fa 0x2a5614786269527 0x197a54bc93d0ca5 0xfc0884a998bba) (w 0xcec1c24a9b80be 0x2a7e2cd85f4953b 0x1c72550c66d0cbd 0x291c15d4aa38e6a)) (q (w 0xc644ad4aa58f8e 0x2aa60908520954f 0x1d2253ac33b14e9 0xf043e38aab8f6a) (w 0x2abe337863a955b 0x198a558c66b0cbd 0x1ed43634ab38cd6 0x1df43ec8652956b))) (q (q (w 0x1ed43c14ab78eca 0x289e51386429573 0x211427b89bb1405 0x134c335883d0b1e) (w 0xa343134abb9072 0x18dc3378aba957b 0x12541e04abb8cea 0x24400f81bf01b6)) (q (w 0x206422f8a4b141e 0x208423d86870916 0x14cc1cc81951062 0x1d243cf87750a62) (w 0x1e843e287830d8e 0x1f1c3e487c30f6a 0x14a454284d30c86 0x207441e882d0b1a)))))) (q (q (q (q (q (w 0x2aec2ab854f0aaa 0x1e6a363c8390cea 0x2ac23c1c5f514f2 0x245c2d94ab18bba) (w 0x134454d830d14e6 0x29ce020804307f2 0x189a55dc4a30c79 0x10c274847b14e6)) (q (w 0x1b1c5428649007e 0x29ce14482aa8d8f 0x1e3a542c2790531 0x171434b878f8f7a) (w 0x1bcc11f8abf807a 0x84c2cd85930b4a 0x148451089af0242 0x1f5432386430a3e))) (q (q (w 0x1f143da87c30eee 0x13dc31587b10f66 0x210403687e109a6 0x174c5504ac18d8e) (w 0x2b0442286491587 0x2b161aa86669583 0x20f42cd89e91081 0x2b0636384d31582)) (q (w 0x2b1e45d84a31145 0x28f2564c7bd0d45 0x220a50dca1b148a 0x18e2522c27904ee) (w 0xd743304acb8aba 0x147a567c5db159b 0x1e9c3114ad18772 0x2b4e06082c88f4f)))) (q (q (q (w 0x4e40544ad586b2 0xb1a56bc2ad0552 0x10a424b4ad986e6 0x237a56dc4f50a4a) (w 0x142432b4add94da 0x191a570c34915bf 0x1f1c3bb84e11552 0x18bc51f849e9553)) (q (w 0x5d416d80b715c7 0xd2402e89a1086e 0x195c329823f0eee 0x1a5c3de86a30faa) (w 0x1a5e34e87930db6 0x2b9613f834105f1 0x14e2573c1b3058d 0x1ef439f4ae9873a))) (q (q (w 0x16b402485ae95d7 0x17456486908b5b 0x2bb60d888648b5f 0xb5443b832b06fd) (w 0xc3c09788fa95df 0x2b416648fb862e 0x1e6a579c1a315e3 0x2bde3228af592ae)) (q (w 0x7d40d04af98bee 0x162c234861495f7 0xcbc19686450096 0x2bf6418837f0632) (w 0x22b257fc28d15cd 0x166c4584b0188ea 0x1aa582c6451607 0x1984331844d02d2))))) (q (q (q (q (w 0x2c261fa8396960f 0x5f2585c319132d 0x772586c1590256 0xc641bc82990312) (w 0xc44586837e961f 0x2c4e0d182bc9623 0x294a58ac5b50a85 0x2c664598b1789ee)) (q (w 0x13ac58dc5dd0ccd 0x1874294849b115e 0x78c01380c4963b 0x1d7458e85330312) (w 0x1ebc3e287d10f02 0x22c42cd862b0f62 0x2bfc335866d1166 0x31a58ec559015a))) (q (q (w 0x1f143e18afd02b6 0x2c6431585b50f62 0x2c7e254863c95fb 0x1912590caff018a) (w 0x19c2591c7c50f86 0x2bf44584b258bda 0x2bfc2ac88b3164a 0x156458e8b21116a)) (q (w 0xc4c2ee81fa95fb 0x31c0b481610cce 0xec42a14b1d95fe 0x22d458c85b51643) (w 0x3142ac8b1f163a 0x99c135837915fe 0x26e43224afd95fa 0x2dc16d80dc963b)))) (q (q (q (w 0x2c9600e802710a2 0x22bc18988e115f5 0x28ce0f181891466 0x6c4223857f0bd5) (w 0xf3c2a48543072e 0xc4c312863d0762 0x28cc1bf8b0d1622 0x22d44588b0d09ee)) (q (w 0x20c4335866f163e 0x22b21e7c37f0ab2 0x22bc26b85dd120a 0x14cc0d885290c86) (w 0x20c433688b10b36 0x1ec43e287c30f02 0x22bc2ef8542920b 0x1ac27b83b31406))) (q (q (w 0xeb2519c83102f2 0x12743de85070e7e 0x9431086910936 0x2dc16d80dd057a) (w 0x202c0d88a3310a2 0xedc0dc882f0fde 0x1ecc3da87d502de 0x1ebc3e8875d0e26)) (q (w 0x18ac3dc877d0d96 0x2394230473f8346 0x148402e84df0d5a 0x2b844d7823f0a4a) (w 0x1cfc51084f71342 0x7840c48905116a 0x1f543658b2503c6 0x1ee43da877d0eee))))))) (q (q (q (q (q (q (w 0xf3c459862b0f66 0x20bc405837f02de 0x156457f8887076e 0x6240d181dc879f) (w 0x1c2c38b8299057a 0xb4c32287c70f6a 0x22c4428859b016e 0x221c13b866f163e)) (q (w 0x2dc42846ad95fe 0x78c15e80270e7f 0xa6458781890346 0x1f143e887090e26) (w 0x2bbc31587b10f5e 0x21dc13b86ad1166 0xf3c18c832b06f6 0xf3e57f88870ab2))) (q (q (w 0x115c01285bf0b5d 0x149406e8a2115c2 0x1cd43b986c30fb6 0x13dc389871d0fa2) (w 0x135c3214025816e 0x23f4356c8ad0b5f 0x166c2fb85b50cce 0x1ec43e287c31062)) (q (w 0x1c763db87a10f3e 0x239601384a901e9 0x1e7c321851d0bfd 0x943e287a10f86) (w 0xb4c15e87150e32 0x73c341887704ee 0x20bc3f7880b0346 0x9c445882570372)))) (q (q (q (w 0x25a45104025816e 0x14742da85448a3b 0x166c4728851004a 0x95c1db866b116a) (w 0x9613888b106fa 0x16d4472c3a90a85 0x1f443ae8b19093e 0x13dc459862b0f5e)) (q (w 0x95c38e86708ebb 0x18ac13888b104ce 0xf3c2ac80251166 0x9657f888715fa) (w 0x3ba1e7c75d1169 0xea424f471d804e 0x2bbe2b08b1e920b 0xa640c4855903c5))) (q (q (w 0x18ac3d887c50e12 0x9dc57788b305aa 0xe0418c832b10ee 0x9c0128aff110e) (w 0x1584254863e95df 0x22d42ac875c95f7 0x2bec41880ad160e 0x1634457475d804a)) (q (w 0x16d42ee85f715fb 0xcbc0554b078cc2 0x28cc1c1871d0656 0x1f542ac8b07116a) (w 0x1ecc3d087b50f3e 0x22cc3ae862b0f6e 0x9c413388b115f6 0x1d760128aef04ae))))) (q (q (q (q (w 0x282a519c5610c71 0xa6415e8b250312 0x1df438487130d96 0x1ebc3dc87c50fa2) (w 0x28cc45986310f62 0x5bc43b827705a6 0xe041c383190656 0x1d7442880b7004a)) (q (w 0x28ca365caff110e 0x2c1c1e74a0b804a 0x1edc3d0879f0ab2 0x282c45982db0c62) (w 0x1b2c12b82711162 0x221c3ae8851016e 0x1ce2012c02515fe 0x8bc15c43cf8f7e))) (q (q (w 0x1eb439d46cb8462 0xf41ce869b0e73 0x1c023aec4df0e77 0x23d612e803d11ea) (w 0x189a505caf70be9 0xf02519c28b0726 0x1e7401087b50e92 0x95c3de85ff0d22)) (q (w 0x162c02e837f0d46 0x1ac2c0814102f2 0x3241d483b50722 0x20bc3f7880b1062) (w 0x8633788b108be 0x78c322801d1559 0xcb41bc81a10b36 0x19bc458845f0632)))) (q (q (q (w 0xaf43d2849e8d23 0x1a8e13b80b705a6 0x1a8c42886910041 0x68c0d88a3310ee) (w 0x155c2a185450752 0x16fc2de85b7115e 0x2bfc44381b90b6a 0x94450866f1162)) (q (w 0x8633588b509ee 0x1f5c3d0879f153d 0x117c0108a210d23 0x19ac33788b51162) (w 0x155c31c80251142 0x1e7c3d087788043 0x117c5368a208e93 0x184c20d86188f4b))) (q (q (w 0x2bbe26b88ac955b 0x22bc57bc58f0c89 0xc64576825503ee 0x22b447e826706fe) (w 0x293c29284d702de 0x6e4418866709d6 0x1ec43e287c308be 0x18ac3d987b50eee)) (q (w 0x8445980251142 0x2bee2ee88ae95db 0x117c2da85f50b1e 0x1edc3d0879f15da) (w 0x22cc01288a10c56 0x1f0c4cb4aed8042 0xb544c44b078f8a 0x11d424b49898f6a)))))) (q (q (q (q (q (w 0x2bb43384b0f8a02 0x1a7a588c5ed0042 0x132234fc03d0ee2 0x134c4568b1987f2) (w 0x149429384eb09e2 0x2c9627b8524963f 0x23e2593c59b141d 0xc9c14d4b29868e)) (q (w 0x236448e4b2b8132 0x8fc11e82b891b3 0xc9426f803c923b 0x2cb63228643064e) (w 0x1384597c3270c8d 0x16942d3803c9663 0x1efc34c8b2d1667 0x202c4d0805d0d4a))) (q (q (w 0x2b843bb882f0fde 0x24743d987b50faa 0x1f44389827705aa 0x1f143e18b310f5e) (w 0xa6259ac62b0f62 0x137c320803d0422 0xdfc0b78526966f 0x14cc29485c49673)) (q (w 0xf43b8820f0f2a 0x17422c86450d56 0x5bc4d085251666 0x1e043f7832b0be6) (w 0x1ddc3d887c50f86 0x2aa434b8a2115c2 0xd1c417880b09ee 0x1ecc3da87d5135e)))) (q (q (q (w 0x22cc01288a10c56 0x22d457f88870042 0x1e0658888b10cda 0x2cb40b78b370cb9) (w 0x21dc13b82d5166a 0x13dc55486970f02 0x20bc3f7880b1442 0x1f0c33688b504e2)) (q (w 0x1f543d887c50e12 0x22c431587b30f6a 0x221c01088b31622 0x13ac332465d95fe) (w 0x17f429285b50d2f 0x1e843da879f0eee 0x117c31587b70f66 0x95c138816f1162))) (q (q (w 0x228419583810706 0x84459865d004a 0x19940b789248f03 0x17d412b85b5070e) (w 0xe02492c45f141e 0x24944588271140e 0x1ec43e287c30cba 0x1ddc3db87a10f3e)) (q (w 0xb5431687b30f6a 0x2bfc443878110ee 0x9445080211166 0x2c462288524924b) (w 0x174c332861709d6 0x22c4138838702de 0x1974492858b15da 0x18b43d987b50eee))))) (q (q (q (q (w 0x221c3c0887705aa 0x22d401088b315fe 0x24961f585808f03 0x4ac457806b0096) (w 0x16d42db858b02b2 0x9ac2fe85ff11c2 0xe041c1825704ce 0x1e0432e88310656)) (q (w 0x135c23f88ac95db 0xe1c0b78527163e 0x2b8459888d8963f 0x2c7c12b85ff11b3) (w 0x16fc2de85b7115e 0x197441787ef1016 0x1ec43e287c30f02 0x1ecc3da87d50eee))) (q (q (w 0x1e7c22f8aed10ee 0x228431587b70f42 0x221c01088b3004a 0x13ec46c4b1f95fe) (w 0x1b2c1c3816f0a4a 0x2c7c2fa85fd04ae 0x2bb443b827705aa 0x20bc3f7880b08be)) (q (w 0x1f143e187810cba 0x1edc3d0879f0f62 0x1ecc3da87d50eee 0x18ac3d787d10e26) (w 0x8445980251142 0x172012caff110e 0x268459447139592 0x8445708b310caa)))) (q (q (q (w 0x2cd414c864507f6 0x21dc025827705aa 0xcac197832d02de 0x9c41c083870632) (w 0x1ddc3ea80251162 0x1f143da87c30e12 0x20c431587b10f66 0x221c41787ef1016)) (q (w 0x22cc3c0865d15fe 0x16ac02540218042 0x59418840258b52 0x1c2659187b08cbb) (w 0x2cb42cc85970079 0x17435287bf0d32 0x1a8a34ccb310b82 0x4ac1c146a589ee))) (q (q (w 0x1e2e3e2878a8f03 0x1c2a3cfc5011159 0x1d441f1470b8f6a 0x2b2601380f691b3) (w 0x1e32576c7090c5d 0x2694292478d8f42 0x2c7e1698900934b 0x270a594c7d5135d)) (q (w 0x244447f4b2d8676 0x188416081a30a96 0x214405b8a3d08e6 0xecc19d88310952) (w 0x134c26b88ad0c7a 0x1c5c3b087c30c86 0x1f543e987b50f8a 0x155c19d84f7135e))))))))) (q (q (q (q (q (q (q (q (w 0x11d426688ac8e2f 0x7d42d984970842 0x16242c084f70616 0x22bc1d484430892) (w 0x22c42da85b7162a 0x1f0c53686548f87 0x117c59487b50ec2 0xcec2cd87171142)) (q (w 0x20c41a8835300d6 0x22c41a788870aae 0x841aa88b50cde 0x1d8623984968e2f) (w 0x841aa897b1169 0xfdc2ef85808043 0x1ed43ea80208f87 0x86459862b0f66))) (q (q (w 0x110430d47178e2e 0x5ec1c4461b8c26 0x8438b895e8f67 0x1c5e01380f48043) (w 0x5f247fc0791619 0x80c116417d80f2 0x9ce03d8272845b 0x11aa236c07d08d9)) (q (w 0x1f4238446b80fa 0x11be03e846e88e3 0x1182488c2170341 0x34011446180ea) (w 0xe76009839c8047 0x6b21d6c01b0759 0x640d541ad8032 0x2fe00b80be8357)))) (q (q (q (w 0x9720ccc0110331 0x3c04e425d80e6 0x26e007809a813b 0x9820bac07102e9) (w 0x1cc12f426180e6 0x289e2cd8a2684bf 0x2a33dc67b0015 0x1a04005467f8cfe)) (q (w 0x1a0634e803c8017 0xf234dc69b0079 0x1aa402e403d8d42 0x176355805c8d3b) (w 0x23a350c6b1011d 0x1b540ab408f8d5e 0x1aa636f818682af 0x188a0c3c6e1030d))) (q (q (w 0x1ea431146ab8f56 0x61e3d081868c47 0x1dba357c77d0ec9 0x1cd436646b18efa) (w 0x1b5639a87288d9b 0x55a350c7350d41 0x1f443b441578e6a 0x1b863e287248dbf)) (q (w 0x1e9a392c7c50ed5 0x1ed404747298f8a 0x1aa63da86a8811f 0x1aea311c7b50c45) (w 0x1ef437246bb8f7a 0x1bde3de86f68dcb 0x1ad2396c7bd0e59 0x1efc37c46b58f7e))))) (q (q (q (q (w 0x1cd63df87528df3 0x1ada34ac7ad0d29 0x1eb435f46b78f5a 0x1b8e3d686e28d7f) (w 0x19fa33dc7ad0cf5 0x1e4c340467f8f26 0x1a763c9869c8d03 0x1b72360c7710d81)) (q (w 0x1dc402e46dd8ee2 0x2e399800a80bb 0x8a01ec7330079 0x17fa011c06f002a) (w 0x225a399c5230e92 0x86c2c4474989ae 0xfe41cb47538b02 0x1da62aa863c8ecb))) (q (q (w 0x1d24321476b8946 0xaac111819c8edf 0x1d4c0254771855a 0x24823bec4c109ca) (w 0x1d4c2d94793832a 0x124c15e47a18b02 0x1e9e02381108927 0x19123d4c4cf0f42)) (q (w 0x166c3c987ab8da2 0xf242b147ad863e 0x1e821e4c5450a9a 0x3c23dac38d0746) (w 0x8542c147bd8146 0x1f1613982210f7f 0x191418f84d710f1 0x1df2586c9670fa3)))) (q (q (q (w 0x121a3bec64909c6 0x121a58ac48b0276 0x190a594cb1509ce 0x22223b7c76f0fa2) (w 0x2c323e8c853016e 0x61c38c4b0d8b36 0x6940c681ed057a 0xb20c3c27f0a52)) (q (w 0x674158402d80ee 0x2cd623e86269667 0x2cde30186070b01 0x143e28980670a1d) (w 0x22fa289c3410cad 0x14c259dc59b0b26 0x2cfe4618b3d8a52 0x222a5a0c1650221))) (q (q (w 0x2d0e289888d1406 0x2cfc5a2c5931185 0x2d1e26b88b6967f 0xe5a5a4c43f08dd) (w 0x150a5a5c449088a 0x1d4c0fc4b4d8aa2 0x1a42228b4f8b12 0x2d4e012858096a3)) (q (w 0x22f25aac15f02f9 0x7c0e64b5789ae 0x164c4454b5985c6 0xb6c16c884696b7) (w 0x217c171884a96bb 0x2dc24f4b5d96ba 0x29419b82aa96bf 0x25664ac8a1896c3)))))) (q (q (q (q (q (w 0x2d8e22e845711f1 0x2d9621f844907b1 0xae25b3c4d71175 0x13b445e4b6984fe) (w 0xb5442f4b6b89ee 0xb7c4384b6d90ba 0x18b45b6cb6d05b2 0x2dc623a849a96df)) (q (w 0x5d25b9c52b11b5 0x13b44564b758dae 0x2de6276887896ef 0x10bc1d6800b0e85) (w 0x1a0436d442f8036 0x2fa5bdc1750e87 0x3f408081751326 0x1ca43e94993828a))) (q (q (w 0x21408c810296fb 0x278c2b84b7f828a 0x2bea4f1c6df0f12 0x20d40354afb8a52) (w 0x1d40388524906b 0x2e0e2aa86369703 0x21425e4b858946 0x2e1e22f83c0897b)) (q (w 0x18ea5c4c6b70d35 0x153c43e4b8b894e 0x18e25c7ca03171b 0x19fc35c4b918a9e) (w 0x2e4e16f862c8cff 0x2e561a2834311f1 0x11aa5cbc2590bf9 0xd0415d4b99887a)))) (q (q (q (w 0x1ee43bd851e9737 0x22fc22f88a4973b 0x72c0bf81ac973f 0x64414c4ba1839a) (w 0x116428f4ba38636 0x149a26ac4d5174b 0x24f42894ba782ea 0x117c547493d8c5a)) (q (w 0xbbc25c4a8f8b1a 0x11e433d42ef8aea 0x280c5c8886a9753 0x2eb649f829c9757) (w 0x2e8a5d7c61d0a65 0x16dc46f4ba384f2 0x2ece2e585429763 0x14e25dac1950a71))) (q (q (w 0x241c5424bb78732 0x5d42914907832a 0x167422e85f49773 0x2ef600f83c29777) (w 0xbe25dfc0810209 0x2d8a08dc29b0236 0x2f062fb85f504b2 0x2f0e5c08b7b0a41)) (q (w 0x147a5e2c3b90a49 0x8e447c4bc78de6 0x8cc11e81c49793 0x2f360d681c49797) (w 0x7325e7c5291181 0x28a25e8c06f00e6 0x25ac4ec4a298d1e 0x2766295867692d7))))) (q (q (q (q (w 0x235a5e9c437092d 0x16dc43e4bd58e6a 0x13ec5e34bd790f6 0xce408b8174978f) (w 0xe1c389821f0dae 0x147c0b7842d0706 0x1e4a08bc5210ca6 0x2f663e3842d8e16)) (q (w 0x141c4ba4bdb9486 0x2f7616f890692eb 0x2e8c10389350e0d 0xbdc2168726926b) (w 0x8e613c831f0472 0x14825efc42d0fa9 0x14925f0c155028e 0x13ec5f1c6f302ea))) (q (q (w 0x1b4c367869d0dae 0x235a5f2c7d50eee 0x1f543bb86d917c6 0x2f9e2d388f697c7) (w 0x1a0404086d30209 0x2fa613c8ba30536 0x97c00481951799 0x235c36985bd020a)) (q (w 0x23dc34086e70e02 0x11dc042849a979b 0xbf44cf810517d7 0x23dc5d182070e0e) (w 0xd1413c8be517c6 0x2f9627b87270686 0x2a145d1818b11dd 0x2cc42588be497db)))) (q (q (q (w 0x290c26f831f0c8a 0x5c571881297df 0x25143fb4ae38036 0x9e427b8ae317de) (w 0x7c434c8652928b 0xbf446b86fd09f6 0x2fa40c588f70d3e 0x9e418f8a851746)) (q (w 0x137c5988343068a 0x2b8e3ea87271486 0x81c17e80f913c1 0x13ac27d88d711ee) (w 0xd0c1a28279063e 0x7945e682fc97df 0xd1425882790b06 0x1c9c2c583430682))) (q (q (w 0x169c3ea86530b6a 0x2fbc32986991182 0xd0c1a2862f1166 0x290c26f84d31662) (w 0x1f54393831f0c8a 0x1a343dd870d12ca 0x7c25e6c4b115c6 0x146437e86530ad2)) (q (w 0x2fa406e869f05fa 0x1ee44ce898f1746 0x54409862f0f62 0x9e45e68017000e) (w 0x2cc41a183450962 0x290c26f831f0c8a 0x2f364a287d50e4e 0x2fbe387898f01b5))))))) (q (q (q (q (q (q (w 0x3c00680011256 0x251613c8945179a 0x2f3618f8907107d 0x2fc6041807f0935) (w 0x10b44a24bf38136 0x28824a2cbd9179a 0xbf437b81f10ad2 0x2e8c5f4818b13f6)) (q (w 0xd1413c892b150a 0x2cc43ea87270686 0x290c26f831f0c8a 0x1fbc5f24bcd8f8e) (w 0x2cc45f34be58962 0x290c26f831f0c8a 0x2fd45c587e297eb 0xd1427b8be317ca))) (q (q (w 0xc7c3228b310686 0x2f963e38a4309be 0x2fde4058b8b0ffd 0xf142354be597ca) (w 0x18442c0863f081e 0x16f4458854f0a86 0x235a1e2c5b5084a 0x2fd61a1834517ea)) (q (w 0xbf21e2c3c5115d 0x4140e1867b030a 0x65424f80b1019e 0x1a6c367870504be) (w 0x169c13c89fb0d3e 0x14941a18345063e 0x2fd437984370b7a 0x290c26f8b310962)))) (q (q (q (w 0x194c4cf831f0c8a 0x3400080da8387 0x13dc0e14bf9801e 0x146424f41c397f2) (w 0x6c00b801501ba 0x267c4c78be50386 0x1c34383870f12ca 0x1f1c3ea8a43179a)) (q (w 0x70e25887270eee 0x2f3626f8b7b0a49 0x2f9627d8bc70de6 0x72a0e1c42d0385) (w 0x2ad437880dd15e6 0x205c27b8b810eee 0x1cc41788231716 0xcec0e1807100de))) (q (q (w 0x2f9a0e1c9450682 0x10b6521864509be 0xc7c3e38aa917c6 0x204c3fb8343068a) (w 0x127a579c4f7107e 0x1ae421b809b00fe 0xa7c47b868111ae 0x9e45fdc1950b4e)) (q (w 0x204c3fb8343068a 0x26a438584f7107e 0x290c26f8b3115e6 0x2b6a5fec31f0c8a) (w 0x1ae40ba809b08ee 0x23dc34086d911ae 0x1fdc0ca85a7053e 0xb7c16e883f1026))))) (q (q (q (q (w 0x3006229852497ff 0x300e36c88d702ea 0x2fcc602c191053d 0x300c603c6b511ee) (w 0x194a604c4a51152 0x2ffc3b9893b17fa 0x290c598864509be 0xd0c1a28279063e)) (q (w 0x2bcc4d4870b09ee 0x12225fec2df05ba 0x2ffe0ca829f0122 0x302416f88b308f6) (w 0x45c26984df09c2 0x1f043e5893b0ef6 0x2bcc38589a917fa 0xd1419d8279063e))) (q (q (w 0x20fc40987f70686 0x22cc16e885909ee 0x302617381c305be 0x2ba2605c195053d) (w 0x1a641e24c0d8b36 0xf1641787ef0ca6 0x10a423b80bf093d 0x1dec214c52515b6)) (q (w 0x5d44d483c50fb2 0x1af436c8be311ae 0x137c2c585a711ee 0xc7c5218b310c8a) (w 0x1fbc5fb8343068a 0xf1627b8341105e 0x2b6e47b8be511ad 0x1c4c05f8437093d)))) (q (q (q (w 0x2fc404d86b30d76 0x138456d8191053e 0x1dec329811709be 0x1f2c38589a91276) (w 0xb9c1e287c70f82 0xd1419d8279063e 0x1fbc1a08bf70686 0x19121e2c4f7105e)) (q (w 0xb741e246b391a6 0x13dc5fd43c58386 0x1aec4d38c028d77 0x23dc5f1870b1352) (w 0x2cc432284df0b4e 0xd1413c831f1486 0x13dc3f188170686 0x269e5f9829e8d77))) (q (q (w 0x2b6c60181910d6a 0x1dec08b84df09c2 0x1f2c38589a91276 0x13dc35d87c70f82) (w 0x128c40b87e3109e 0xc7c173863b094e 0xd0c1a2833b04f2 0x30241e282dd17ee)) (q (w 0x84456d41c38386 0x2cc43228a8509be 0x267449d877b1486 0x1ec43d787b912ae) (w 0x1f9440d831f0c5e 0x63c0f843c59002 0x1bdc34c810505fa 0x1a044fd86530da6)))))) (q (q (q (q (q (w 0x137c108809509ee 0x2cc43228a850536 0x2674370893b1486 0x18bc3d887af12ae) (w 0xd1413c831f078a 0x20043f2881b0686 0x125c04480be878b 0x26a421b80bf893e)) (q (w 0x1aee35e8be311ae 0x20043f2881b17ce 0x10a25f1cb3109ee 0x1af436c88d702ea) (w 0x23dc10889a68853 0x26a43bd84290d6a 0x194c3ea87d90e16 0x2cc432284df17c6))) (q (q (w 0x206c13c831f1486 0x279c27b88010fca 0xd04214c343068a 0x1af625883c505c2) (w 0x16f45f1c54f10d5 0xf04066849e97cb 0x1c2c55589a90536 0x114c5f286530faa)) (q (w 0x10b25fdc4f70756 0x10b63f2881b063e 0x6041028bab03e1 0xa6c04a810505fa) (w 0x1c2c499893b150a 0xc7c21687c70f82 0x1c2c5544bab84f2 0x1b4c37e8bab1656)))) (q (q (q (w 0x2fec34e805d11ae 0x200440d8279063e 0x34c24f4bab89ee 0x1f5455589a90782) (w 0xeac2298be50ca6 0x137c5d240d389ee 0xbf40f385c4974b 0x254292810508be)) (q (w 0xa7a06ac27901aa 0x2e9447b80d5032e 0x24cc49d877b0ca6 0x1f1c3e087cb0e16) (w 0x1f9413c831f085a 0x1a7436988d709ee 0x206c069805d0f2a 0x1dec29040d39002))) (q (q (w 0x2cc40b980d58f96 0x13dc5d580d309c2 0x2e2c251884710c6 0x1af443686390c76) (w 0xd141a181c310ca 0x2e2404d40d38962 0x79e13c89348387 0x1c2c3708be905f1)) (q (w 0x8e432a87d50fa6 0x137c0f388f711ae 0x9e418f8a430c8a 0x2caa11cc4fb09fa) (w 0x26ba216cb310da2 0x24cc08d46bd97be 0x2cc43e387c10e16 0xa7c0c5867a8237))))) (q (q (q (q (w 0x1a6c35c8beb0136 0x137c2d389358d02 0x290c598864505f2 0x1c2c4d489570dc2) (w 0x13dc4d787d50fa6 0x20bc40586bd05ba 0x2cae13c831f0fde 0x149406e801f08c1)) (q (w 0x2eae4a187e89713 0x26c0f8858f1711 0x15c02c814b0286 0x2fa43ac86b70dfa) (w 0x9e418f811a8eb3 0x1a6c34f87588237 0x62c0408b8111ee 0x2a1414d82f905ee))) (q (q (w 0x1c2c370877b1256 0x1f543e987d9156a 0x137c0f384f70cae 0x9e418f8a430c8a) (w 0x12c45ec81e78236 0xa7c040809a8eb3 0x20fc34d86b7032a 0x1f8c49a4b898fee)) (q (w 0x2fdc31d84a71702 0x191426f82071712 0x9e418f8a431662 0x1dec17c82f712ae) (w 0x1f6438589a90dc2 0x13dc32b87d50fa6 0x2cac3ac82df05ba 0x2f223acc279063e)))) (q (q (q (w 0x2a1417b86550422 0x1ebc4ce86e11276 0x2f8a49ac2790f62 0x4140a1852508be) (w 0x18ec251886317d6 0x1b4c315886d0c72 0xbdc26f82070d02 0x290c598864505f2)) (q (w 0x26344ab86e10ef6 0x1f543e987d91352 0x206c3f284f70cae 0xc7c069875910ca) (w 0x241a069c4b104f2 0x25b40e64759863e 0x6460c88ba3041a 0x2fb2483c14d17d1))) (q (q (w 0x1224253885b012a 0x1fe413c829b0122 0x25b62698843102a 0xe64455801f12d5) (w 0x12242438b830122 0x51c06e496b89a6 0xeac1e04b2b82a2 0x2f2646b8b8388a6)) (q (w 0x2f2411d82310395 0x128c455801f1656 0x23dc5c5885b12d6 0x22d442188150ff2) (w 0x25943a5898f0b4e 0x137c4b6870d0e1e 0xc7c5218b310c8a 0x21bc23d87591192)))))))) (q (q (q (q (q (q (q (w 0x34c4378bd9116a 0x52c042810492db 0x36c0b88bbe8297 0x128c455801f01ba) (w 0x52c5c5885b12d6 0x81c26f86810da6 0xbe417b8a430c8a 0x1d2c499898f0f9a)) (q (w 0x1c34383870f0d1a 0x46c3ac88c90f26 0x12c413c831f12da 0x11ec43788430ff2) (w 0x216a4b5c0d3116a 0xb7c16e88c91716 0x21bc45a896b12db 0x1fec00540d381a6))) (q (q (w 0x2e1f28755007a 0x22b44b5c4d717b5 0x290c4dc86569657 0x2f7e26b84f1177f) (w 0x236a5f1c7591175 0x25ac5f14be5978e 0x1c4c08f8b7492d7 0x2dd65c08bc70a42)) (q (w 0x7c0c888f71791 0x2e2c429863b158e 0x135c3f8880d1066 0x1dbc5218b31081a) (w 0x1c34346874b0f9a 0xd0c4b586290f26 0x64659582e7068a 0x24ec3e682390cad)))) (q (q (q (w 0x20cc3c987070d1a 0x46c5ef87f1101a 0x2dc20c8c0d30322 0x2e2c42385210196) (w 0xa6c317886d10ca 0x1c2c4d4898d0ef6 0x13c452187c70f96 0xc7c0c8886709ae)) (q (w 0x45a065c0d304f2 0x646406883316d6 0x13c4417880b022d 0x1f2c49d877b0322) (w 0xb9c5778a430f82 0x6461a183450676 0x1f2c49d877b022d 0x204c41f8a430f82))) (q (q (w 0xd1419d82e716ce 0xb7406984f70686 0x214a11cc0cb05be 0x2e0408b468d9716) (w 0xd0c1a2833b05ce 0x1f2c3bd87c11276 0x2fdc34684d71486 0x34c0c884f70472)) (q (w 0x2efa0c8c0cb05ba 0x22ec3468b6b15de 0xb7c16e819117be 0x45a0c8c0cb01a6) (w 0x13c4400881b05c2 0x3445b8423990ce 0x21b45c588470a42 0x24ec3bd88650472))))) (q (q (q (q (w 0x1f1c3e087cb1352 0x290c19d83450686 0x219c26b84f117be 0x34c17380cb0322) (w 0x21bc5ab8bda8197 0x32c43788b512da 0x101c5d340cb81a6 0x2f1c3898adb0dae)) (q (w 0x34e410806a81a3 0x188a0c8c40f08d5 0x404178843316e6 0x1f0436f84b7096a) (w 0x293406842398f8e 0x195c1a2834301a3 0x190c190832309ee 0x207c40187e70c8e))) (q (q (w 0x169c322468d90fe 0x23dc383c3210daf 0xd141a186bb12d7 0x13dc28986570ca6) (w 0x1f9c34684df09c2 0x21fc4f3881f1006 0x25ae4b588d68d1b 0x207c40187e70686)) (q (w 0xc8420388f892db 0x191c321851f178e 0x2cae32b8343068a 0x9bc0fc83f9122d) (w 0x7e25b9c38504d2 0x4bc4f0851500ca 0x162c2c182190672 0x21f45b983190c8a)))) (q (q (q (w 0x17042de816f10f6 0x195c19d84251342 0x25ac44086530b6a 0xd0c59584d309be) (w 0x13dc32b8aa9068a 0x1ee44c689570ef6 0x1a34171862f0f62 0x207c40187e710ba)) (q (w 0x21fc173888110ee 0x18ac43f468d8196 0x2dce3ea898d12d7 0x2e32346c0cb0d1a) (w 0x2e6a5d3c63912ce 0x1e542e24b9b84fe 0x2f1c43a805d1496 0xd0c5c7863b0946))) (q (q (w 0x195c3298639068a 0x2e9c3e5877b09ee 0x2e9e43b881f1006 0x2784212815f0a29) (w 0xe0c47b88ff11ae 0x2e325dfc3190642 0x10dc1e04bc98b36 0x96c5074be38de6)) (q (w 0x17447b87950b8a 0x2aac5468be311ae 0x2f2432287c70f92 0x128c43a801f177e) (w 0x2e3c5c588490c76 0x18e419d83450686 0x138427b86570ca6 0x21745d384d309be)))))) (q (q (q (q (q (w 0x1a3440f88030fce 0x2e3e065888110ee 0x128c43a8a4b1719 0x2e3627b86390c76) (w 0x2e9e1a2834311ad 0x117c5cbc5bf172d 0x2725dfc54f10fa 0x5c40ab80d717d6)) (q (w 0x2e9c5df88d7016a 0x1c1c47b869b0d6e 0x128c43a801f1706 0x2e2c42486390c76) (w 0x21dc40f88030fce 0x191410382f6816b 0x13dc05a40d78642 0x1dec5c684df09c2))) (q (q (w 0x2aac4d48957151a 0x1f5c3ec87db156a 0x1a345c787d50fa6 0x32c440887710ba) (w 0x200c3f380d0816b 0x2caa068c87f103e 0x344171862d1346 0x1dbc32382130646)) (q (w 0x207c40187e705ce 0xd0c1a2887f09ae 0x34643c84f10cae 0xcec40f8803022d) (w 0x26343bd868b0cae 0xd0c06887c70f96 0x135c1738657068a 0x239c43f887909e2)))) (q (q (q (w 0x1dba068c85d10fe 0xd0c23a82391792 0x195c3298639068a 0x207c40187e705ce) (w 0x45e43c84f109ae 0x45c3ec877b1719 0x2d443c84d701a2 0x2d6065888110ee)) (q (w 0x32e3d8899d1481 0x34613c831d1401 0x45e1d483c11055 0x2022065c0cb1725) (w 0x55e00d8015170e 0x29a103c12d0919 0x6d42a6431d825a 0x1f6e00f8be28d1b))) (q (q (w 0x280629284050a41 0x133a520cb631771 0x3f425b4b8782ca 0x2e3e1a08900971b) (w 0x117c52581230a49 0x5d422e87429773 0x1d0e290851f028a 0x22ca5c6c4d91719)) (q (w 0x251435e4bbf91ce 0x191426f89348d7b 0xc7c3d889571486 0x261427e862d0236) (w 0x206c25883c50cae 0x298208dc8010fca 0x1d6408d886709ae 0x10a432b411b928e))))) (q (q (q (q (w 0xb7c27b82e105aa 0x2e9a08dc11b11ce 0x2d9c5ed43c58cee 0x301a214c86d0d7a) (w 0x2bcc35d870b1352 0x204c3fb831f04f2 0xd0c1a28653107e 0x138426f84f70cae)) (q (w 0x21b421482d105ba 0x2dd460546bb8236 0xd0c1a2881304f2 0x1f2c385877b0cae) (w 0xc7c35d8a430f8e 0x21b421482dd09ee 0x255c5fe46bb8236 0x21b421486bb0fa6))) (q (q (w 0x2e2417c46bd8236 0x2cc426f86bd01ae 0x1c2c4ab86e11486 0x9e435d87d50fa6) (w 0x21b421482dd063e 0x11d411c411b8236 0x10a65c384c88473 0x301235dc3f90f52)) (q (w 0x133a18dc2790636 0x5c447c46bd9682 0x14945dc81748eb3 0x12a43b447a988be) (w 0x200623a87288ed3 0x1c343a58be317e9 0x55a49ac7c715c6 0x127c0abc7630e96)))) (q (q (q (w 0x62c04a83c48ec7 0x2aac490829b17c6 0x229c00f89350e16 0xc7c3fa883b0ed6) (w 0x194c32b827905ba 0x19bc25882dd0f5a 0x20421e2c11b016a 0x2d433783c50f5a)) (q (w 0x2fb21e2c2dd0236 0x1bdc0f8858f1022 0x2e045f489fb05fa 0x25426f83450686) (w 0x290c0f386450316 0x2484495829b1746 0x1c2c4ab86e10ef6 0xf143ea87d30fb2))) (q (q (w 0xc7c13c82dd085a 0x12c408d80b50cde 0x2e945f3864483cf 0x1ddc3e38aa91806) (w 0xf1641d87f5063e 0x2b41cc84ff0935 0xa7c04880f30916 0x2ae438589a9032a)) (q (w 0x1da401688a7078a 0xd1423d831f04f2 0x215c25386570686 0xc7c3e38996878b) (w 0x1ad40ca89a689ff 0x24d618f8279174e 0x2e042cd8b230ee9 0x292c0ca8c0c928b))))))) (q (q (w 0x138459887cb0ef6 0x24d41e780350076 0xd618f8945174e 0xd249ac3a9017d) (w 0x13fc4d4870b1572 0xf1432b86530b7a 0xc7c4cb40358cde 0xbf40c581f0878b)) (w 0x47c08c829f09ff 0x8fc03904f2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(5,2150128559605563366727380833026052),(16,14228611241),(17,145140366901257),(18,1085497818096042128),(22,13423149193),(26,34896217575990947747395216220309857594037367930886),(27,3394471156330082484260),(30,15089778950057228369924),(46,14942214005766452543494),(71,127242468005662085500534803),(77,1243008891927830546),(78,1243022086335799314),(90,1153061154664546363),(95,103373414390132628451999768),(101,4464364296557258154004),(104,11363460092572981239833),(105,927840490963058740),(106,209463274078240),(107,14020939660391073857581),(139,12101964941685715771400),(141,1116985075087925301),(143,427445834174956952683695839196888281915421),(165,1270064574820999191),(171,188579666862087),(186,1297054836638056472),(190,88521290514584),(195,32340942642723846604742678),(200,114912791191752),(204,10773132750418941878306),(213,1324083581899038754),(214,1324087980348203042),(222,128657424261157),(225,188180185188519328770460614660),(243,345763276728657045722328200248631572635673),(247,3252551),(259,8117526774614708166811),(278,1342104578082299938),(282,16712081640),(284,4248443061311291762620759438085071892864090116),(295,927846537807249552),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(313,1080961229026328744),(331,3252519),(336,140200014946454),(373,8053252101),(375,492786358603101778691407981207159686275131),(378,38387453335714659312222246),(397,11363460090923177025556),(398,98966449619093),(437,3137879),(462,178125984563269),(470,179225630408775),(479,15089787958356128956422),(482,208914793062453),(484,9150666055326954225830),(487,3219781),(532,990912328639266975),(534,252230719546564633),(535,2767335909264548052996),(560,12396716465226540220488),(565,114912791199944),(566,131955422773452),(567,131955422773448),(568,131955422757064),(585,93694813499436360385576998),(606,104575551794423932041486355),(618,1585318751988457545),(639,3501622630364165626688855275205095228422004762),(647,17047478490),(649,1720444882952609847),(654,572019282465882160),(685,1153058409979510985),(726,16108069098),(727,25502253147),(761,1085471976418779296),(781,9445818463007429746864),(785,231453774987314),(804,14967087249),(813,140202699358353),(814,8228103644170304241823),(825,1603340847549096009),(826,136904902910097),(827,1769933346462285828),(828,12550856854),(829,1787947744971767812),(830,19932323896),(831,1247515789687308292),(832,14794631044877875544068),(833,12550840484),(834,1540282755714572313),(835,1121513417351569553),(836,202866204311632),(837,206716306530329),(838,130855172759727),(839,227055728476210),(840,210564060921936),(842,3252489),(843,1153061708312854623),(844,63140905940658197167665842912078381060),(845,14610163604140780027908),(846,14794640053176776130566),(847,14942204997467551956996),(848,130869245464505973024653331),(849,3468303168071438483481),(850,4685788276936268890137),(851,14610172612439680614406),(852,127243058301481241373081635),(853,233103042428978),(854,208921840746604),(855,3514711),(856,3514715),(857,23958749244),(858,3219733),(859,3252501),(861,72544330885523709638623418),(862,67405731997311789365149852),(863,3252503),(864,3318039),(867,16711917713),(869,11437233557518980358191),(870,3547417),(871,3186971),(872,3121461),(874,3547451),(875,25501859885),(878,3318049),(879,3383643),(880,3416379),(881,3252517),(882,3186983),(884,3088681),(888,3449129),(889,210015244394575),(891,3186987),(892,3219755),(893,1477224113386323976),(899,25501851693),(900,25300926524),(901,3449141),(904,1153054008375845024),(905,14351918195407746891782),(907,7969898756287098986646),(910,7416352313939464470676),(913,100617260548135),(914,3416411),(916,229254751731762),(918,3187007),(919,193137688850243785514731831302),(921,34156139324222143325405216),(922,3219787),(924,3252549),(925,22972247214597133918404612),(927,116558433542167),(928,3514697),(929,58488323959582045349467637315474161668),(932,119859250438202),(933,3481929),(934,190221686366234),(936,3187019),(937,130857655943341),(940,12961514535936590303646308439838212100),(942,28110181947959307910905860),(944,188030649090118),(945,7379206587923457818631),(946,1058466323049791684),(948,16711753881),(949,16711852233),(951,1711487717651939436),(952,99517749067924),(957,3514721),(958,8781708647608557986005),(960,1153025970829238427),(961,508967238280904784),(962,3481957),(964,3383659),(965,3416427),(966,3481963),(967,3187055),(969,1387141124581662761),(975,119860995547231),(976,1080994768224878794),(978,572019282465882185),(979,112712425390235),(980,106396097959632263914438680),(981,20737523772),(982,508939197244416041),(985,1153024870512304281),(986,1080994768224952517),(990,7969952806079697199254),(991,1071986469458288813),(993,129758144454863),(994,8855509141296394911912),(999,3137905),(1000,981884784526180375),(1005,945885326617211867331729629209),(1006,3137893),(1024,229254751805490),(1050,981897980142665818),(1125,7969952822025031950489),(1126,127556637876393),(1127,130857723322565),(1128,544989436484976690),(1129,3121509),(1130,25300926556),(1131,14462598659850004201478),(1132,1751949738305486923),(1133,193132550029958606017521565700),(1134,986403781008212164),(1135,1720444884026351671),(1136,104466155479194),(1137,9408897944465281007823),(1138,15973810247),(1139,3137657),(1140,2809977),(1141,3383607),(1142,3088695),(1143,188180185409898270404082974724),(1144,129758144454826),(1145,1751918947952803844),(1146,188181697009966716149051817988),(1147,14499483139698522718212),(1148,1582216129875072045039775274549252),(1149,71939757092571824868638864),(1150,1148540515224240272),(1151,10805797016),(1152,11437260579666835947545),(1153,846779546229530778),(1154,188029843783702),(1155,28134910155610123484985071313128629893376243793924),(1156,3088741),(1157,115462278529093),(1158,1148554810352296158),(1159,1076469725167599760),(1160,12080996517),(1161,3121515),(1162,199018987479114),(1163,132506923385002),(1164,1630365194897940522),(1165,2711877),(1166,11437481256048577101871),(1167,1058467423098216618),(1168,1387141124581662756),(1169,100617462005910),(1170,1071986469458534605),(1171,3219739),(1172,25502113852),(1173,1387139475112869893),(1174,15704367109),(1175,3023129),(1176,3088753),(1177,3383611),(1178,103373414863023783465435160),(1179,23958855736),(1180,4464382312605236477988),(1181,3383679),(1182,4686017981958144327735),(1183,2924853),(1184,210015244214327),(1185,66524144902149),(1188,27918278712),(1189,4464364289959383040008),(1190,104465887043734),(1191,210015244476478),(1192,140200283381914),(1193,17114800360),(1194,27985141820),(1195,3416445),(1196,25300918332),(1197,66526627987512),(1198,140754603090110),(1199,17181909161),(1200,193520221249568),(1201,990910679573217485),(1202,3481897),(1203,25502294108),(1204,1724940787072729136),(1205,206724830494772),(1206,63141980947972508099765079381291286556),(1207,1153054008510062752),(1208,227057674731582),(1209,1720444884227965007),(1210,1720563082667376719),(1211,69827109044280),(1212,945882304302586260768028016670),(1213,25637150847),(1214,1607829052335882248),(1215,1585329197550215200),(1216,11584834533905645584410),(1217,855787295844245658),(1218,210015244378174),(1219,136903694819497),(1220,231455318270005),(1221,25569468472),(1222,3449209),(1223,3514649),(1224,3088665),(1225,27505239355246035083657239),(1226,3416421),(1228,15973531687),(1229,572023680512278584),(1230,3416373),(1231,3383639),(1232,1720568580225490976),(1233,3088737),(1234,210562785607712),(1236,3449175),(1237,69827109437502),(1238,140754602934479),(1239,25636626494),(1240,210562785624134),(1241,1148521271623344282),(1242,130857454461097),(1243,2924855),(1244,3137917),(1245,25703579740),(1246,8892402629995650220201),(1247,3448953),(1248,69827109306430),(1249,8523817022),(1250,3407993),(1251,13135135742100748836977),(1252,1044930232648499336),(1253,1044934630963486856),(1254,2924665),(1255,132507124703398),(1256,130857454657737),(1257,140754602934455),(1258,77380661380308926490812592),(1259,9445818460806728736944),(1260,1769969080590188548),(1261,15705251985),(1262,1044935730676441224),(1263,1117025214779031651),(1264,999920078253891738),(1265,37726237701609613682603340368872850858710633857028),(1266,277332120402480537225142599686),(1267,3121273),(1268,8121057372),(1269,23958749276),(1270,59380205322308),(1271,140204444147857),(1272,140204444205201),(1273,25502244956),(1274,8597088041596466176025),(1275,1044914836263608345),(1276,25234964625),(1277,14315015698961427202052),(1278,130855374209193),(1279,140754603065527),(1280,193520355352608),(1281,1720444884228071518),(1282,188029843685398),(1283,25502916716),(1284,100616656683153),(1285,508967238280806460),(1286,104465417109565),(1287,1657386792527667248),(1288,195720653922372),(1289,23891632196),(1290,195720251195428),(1291,99517749035069),(1292,25502244924),(1293,3615985221895981555737),(1294,1657386792662171721),(1295,103366375415972),(1296,25636626542),(1297,210015244656747),(1298,231454446207012),(1299,62128984391716),(1300,486442641329111076),(1301,210563725279268),(1302,1585329197416144969),(1303,195720318378020),(1304,544994935116857380),(1305,13356196021),(1306,66527702040612),(1307,66527702114340),(1308,8892393620597372223599),(1309,1585318751249883161),(1310,1540282755110592537),(1311,3088727),(1312,32156247482411702753523693029000310596371015057412),(1313,208913383776309),(1314,102266795630643),(1315,3449143),(1316,3137847),(1317,1585329197550370889),(1318,2891897),(1319,544997683627786313),(1320,9445854494553630441648),(1321,69827109437534),(1322,7969930299079226622021),(1323,140754602672239),(1324,140754603065407),(1325,855787295844262058),(1326,136904835211304),(1327,3121505),(1329,66527701991480),(1330,209465488818270),(1331,572017633064108124),(1332,25703448636),(1333,7969952806079697199240),(1334,1724940787072729168),(1335,8121098332),(1336,66528037535800),(1337,103366375415956),(1338,11437841596245636210738),(1339,1603343596932317220),(1340,27985281116),(1341,633902378027508740759324074090),(1342,208914793455708),(1343,207264116506656),(1344,14094360757),(1345,193132549993065123368197554182),(1346,11363464597822077575204),(1347,12654745688531666354198),(1348,195720653922340),(1349,1603421671117234321),(1350,3481969),(1351,572019282264440905),(1352,132506721591405),(1353,14832050289),(1354,115461204656308),(1355,207266465562718),(1356,140754603040990),(1357,12483518609),(1358,1153024870512328767),(1359,202317723713616),(1360,140203907727582),(1361,3547447),(1362,14056698238133592277014),(1363,103911969751096),(1364,28186492957),(1365,3449161),(1366,9445818464106941358256),(1367,16712081624),(1368,140204444573918),(1369,140204444467390),(1370,3449113),(1371,188574767890526),(1372,3449189),(1373,136904768659657),(1374,14094393527),(1375,18611443550921692742165749514184556548),(1376,1810577),(1377,17114734814),(1378,140203706269883),(1379,8043757814362546061384),(1380,7969898756287098986644),(1381,140754200436905),(1382,140754603065519),(1383,140754603090095),(1384,12986931216838931570757),(1385,855784546461016217),(1386,100617260621977),(1387,954862638751580312),(1388,1157529020365422758),(1389,4259921471595009711509078536024762669326188548),(1390,38387564232380472663433271),(1391,210015244238879),(1392,210015244181535),(1394,11585127268431583174682),(1395,104465887019177),(1396,107606351922292306368299012),(1397,3187015),(1398,66527701729336),(1399,14631469149),(1400,104465886920727),(1402,3121521),(1403,208914793455676),(1404,508967238280642608),(1405,140203773296739),(1406,128657088454765),(1407,104466155495593),(1408,14631469139),(1409,16107864173),(1410,208923317141564),(1411,27985322044),(1412,1058461375046140100),(1413,25502916721),(1414,1711487717248737339),(1415,188025011920966),(1416,193528073011232),(1417,11437733457627709849622),(1418,972894631594852509),(1419,8523817070),(1420,1058467972988494034),(1421,140203504943294),(1422,25703579708),(1423,11437260579116945915929),(1424,15973810377),(1426,193522569969696),(1427,202317723410480),(1428,8043753310768959422660),(1429,520014602124716401344517034391482388234244),(1430,12818833529),(1431,208913383727133),(1432,25501802525),(1433,846776247292067988),(1434,1745074),(1435,1157557611157856458),(1436,12987363615186629656656),(1437,16108044397),(1438,195720318378052),(1439,1603421121025130564),(1440,122608030023835),(1441,115461271264294843655635003),(1442,139653681234029),(1443,128657491050589),(1444,131956362322120),(1445,122609641054404),(1446,132507124703430),(1447,1071985917487956142),(1448,1071985918897414330),(1449,8892402629445491589264),(1450,122606352302232),(1451,139652607492189),(1452,89464975092337560468619289),(1453,128655075156022),(1454,819747501359702073),(1455,1540282754305286169),(1456,117110136520861),(1457,2292112845403273363680678060802052),(1458,8560293671679284551816),(1459,136354072559709),(1460,11437260581316170539046),(1461,17047437407),(1462,819754099503210553),(1463,1693453527530406009),(1464,188022797328406),(1465,210573121191988),(1467,14631469151),(1468,119858847801396),(1469,188180185373013794954013704196),(1470,210563054059570),(1471,1270046982970499095),(1472,23623090193),(1473,180325209153544),(1474,140754200207561),(1477,140754200207513),(1478,12765570287405265018909),(1479,93696436758871651297673241),(1480,17181909233),(1481,206716306628649),(1482,21103076649220553042591711637287256068),(1483,13577375657530682105897),(1484,114912656949447),(1485,11437553315291949621270),(1486,207264250822736),(1487,1080992566852010065),(1488,732949361370965355011336642568),(1490,193520355352649),(1491,118479416146543790858043398),(1492,14647124667723489001476),(1493,100063678734341),(1494,13171227499348166475796),(1495,195720318181412),(1496,14093884491596361588791),(1497,132506923630790),(1498,1603340845535633449),(1499,195726291075108),(1500,1585329197550215197),(1501,202317723713613),(1502,12101424440460393652249),(1503,25704726740),(1504,500914421684394344904658361086213282119684),(1505,7139640941020871595131666516082692),(1506,12986931206393436872736),(1507,1720568580225597519),(1509,10920972421984172711972),(1510,58487938591320069111708987278722465796),(1511,136355146301539),(1512,1333096278779002897),(1513,1540292101764956239),(1514,12212095882857438904326),(1515,8855491096657959706676),(1516,1715903897379708969),(1518,544968544220520489),(1519,572007184616349749),(1520,193520221020191),(1522,520009945263102323005336260761409772634116),(1525,188022796804115),(1527,11400340052877007552520),(1528,188022796754963),(1529,12618815991593413312533),(1532,153935386189829),(1535,6247526916831853575850995367690281),(1536,1585318751183118368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474167,get4 s2474167 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474167 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0424f899f0e89 0x20443b4880908be 0x6c00b80150ffe 0x2ffa00ac66f006a) (w 0xd613c8857094e 0xd23ffc07516c5 0x290c32284d30b36 0x1f543e9870b12ae)) (q (w 0xc7c23d81e7002a 0x5608d80b50cde 0x248404a818b17c9 0x1c2c49d877b0536) (w 0xd0c3e387c10f96 0x135c5ef8a43068a 0x20443fa883b1172 0xd613c82dd063e))) (q (q (w 0x62e3e989571619 0x147a0f3c4d71485 0x251e521894594be 0x19bc16e87ad0069) (w 0x24ec11c8652806b 0x290c1a283430f82 0x20ec45c84d717be 0x5433788110fea)) (q (w 0x2e5211cc0b50236 0x135c2d187f11066 0x290c598876f09be 0x1b6c3d4476f85ce) (w 0x20cc3b5869d1146 0x1dec1a1834509ae 0x148a3d4c76f0f96 0x2a0a4cbc07500e2)))) (q (q (q (w 0x2e9c37c8521023e 0x24cc3bd87a9132e 0x1f1c3e087cb0e16 0x2d401a831f0ede) (w 0xd14501811b002a 0x194c2de86570686 0x26a425040358472 0x135c52184750f8e)) (q (w 0xd400d8017101a 0x5411c818b002a 0x3c008829e802b 0x96c2d185f6806b) (w 0x5627b80148317 0x13fa11cc47b16d5 0x1c2c3708921120e 0x1bf432987d50fa6))) (q (q (w 0x168c5ca869f0b7a 0x20bc40588b10b1e 0x191426f84d70fde 0x10b41a1831f1486) (w 0xb745ec827905ba 0x13fe18f8b04885b 0x137c5ca85bd1161 0x654574476f89c2)) (q (w 0xec08f85230bde 0xf3c36d8a411496 0x16f45d3869d0df2 0xd0c1a288b11406) (w 0x1dbc3298279006a 0x1c2c01a89331572 0x194c13c831f0f8e 0x1dec41787c11276))))) (q (q (q (q (w 0x2fca01ac4ff0f96 0x22c42de8ba70d6a 0x1c2c01a80390636 0x24ec32987c71352) (w 0x202c27f882f0f82 0x1b4414d4035885a 0x19bc27b80348077 0x47e3688a42806b)) (q (w 0x195c3e989571609 0xd433784f7063e 0x5608d80b5002a 0x280c2da86bb10d1) (w 0xd623d886b0ca6 0x219c01a8b070fa5 0x21ac17384d309ae 0x292c3b58862806b))) (q (q (w 0xd452187cb0ef6 0x19bc27b886b063e 0x219400a811b016a 0xc7c5ee4015802a) (w 0x2d5c23d8488806b 0x354521411b89a6 0x1eb433788c68637 0x10b643780351192)) (q (w 0x292a27fca5f0a45 0x46c24588ab0472 0x24445a84a70ed6 0x1dec5da829f0732) (w 0x1f1c3e58ab90e16 0x231c0ca859b0c8a 0x10b416e885b0cde 0x21bc18f80351192)))) (q (q (q (w 0x46e05a8279002a 0x132c216c31d0919 0x1a761c684868bdf 0x16d435ac3b11699) (w 0x1c1c56d46bb90ea 0x24ec35d86528da3 0x25b235dc96b0f5e 0x1edc3a583450fb6)) (q (w 0x1ec44ab8ba50ca6 0x263455487af1276 0x1b4431587b90ef6 0x24ec3bd8aa9174a) (w 0x1ebc3dc898d12ae 0x217435d862b0f62 0x21fc40f88030fce 0x191235dc343068a))) (q (q (w 0x13dc35d46d18642 0x1aec5b986568d77 0x220405a867109ee 0x297c32146bb8236) (w 0x21da3b7c51f0df3 0x19123d4c8750ed6 0x25ae19089078b46 0x1ddc5548ba513f5)) (q (w 0x137c2708b9492db 0x16f43f3896b12ce 0x17fa4cbc803103e 0x2e542d189a784b6) (w 0x2a343bd8bb9174a 0x1f9c4cb87c90f96 0x16f422f881f1006 0x217435d887d0f52)))))) (q (q (q (q (q (w 0x194a4cbc11b1102 0x1ea422f89970d22 0x46c44086bb10fa 0x153416280c68d23) (w 0x189c25383a901ea 0x51423d8849093e 0x21dc43c814102e2 0x27ec26b816f0e26)) (q (w 0x2ee45258ba50a4a 0x117c40f88030fce 0x14942708758858b 0x1d6622f8a4b174a) (w 0x16d42df85bd0589 0x1dec3ea89a90f52 0x1f4c4ab896b0fb2 0x2a3454f887d0cae))) (q (q (w 0xb434886570fae 0x22043d483b708be 0xb1608d887d0d76 0x1a4627083230c8d) (w 0x1ea626f85a10c85 0x200e4b5869113f6 0x46c44084f70589 0x265e30e8496858b)) (q (w 0x2d435d866f0589 0xea42b18542816b 0x724117825e858b 0x19520e6c1cd045f) (w 0x1afc49a46bb8b6e 0x24d60ca8bd08d7f 0xd0c520c5bf0ca9 0x1d403985fc8687)))) (q (q (q (w 0x2b8e54685f494c3 0x188a355c7850d55 0x1f745014af38a52 0x2a22586ca11160b) (w 0x2c8e55c8a89832a 0x12d236ac6d50f99 0x2e523e6c7c10dbe 0x19525b1c4db09ba)) (q (w 0x17fa2b4c2f70ad2 0x1d40398b738b36 0x24ac5f787e296eb 0x36007800d05d6) (w 0x15a639387d50ad1 0x8160c0820503e1 0x20aa393c5030ca5 0x24ae03a806f0786))) (q (q (w 0x15125c3c399090d 0x9f414d4b898b96 0x6cc0ef4ba3812a 0xaec11d82bc9793) (w 0x10d40aa88d697b3 0x17d25edc01b11ee 0x9ec3944bdd8a2e 0xc9436b4bdf8a56)) (q (w 0x2f8e35585308daf 0xa625f2c3ff0739 0x1c2c2998be78c3e 0x1aac5444be99572) (w 0x26543cd46ab8a52 0x17d4498862c97db 0x2a9605b8aa497df 0x2fce1888219062d))))) (q (q (q (q (w 0x2d7a5fac0b710b5 0x1142d844f589ea 0x28c1554bf7808e 0x28be0cb8a2e97f7) (w 0x14825fec445099d 0x1a3c3e04bff82de 0x1be637c8a4a9807 0x1982602c3551565)) (q (w 0x1f1c3224c078bba 0x1eae3d5829a9813 0xc4a605c52b11e5 0x28c2606c16b02ca) (w 0x14a45184c0f832a 0x149a608c2df032a 0x7dc2c14c1382e6 0xd1c48e8654982b))) (q (q (w 0xc4a60cc8d7182f 0x279c3224c1b8afa 0x307e18f8aec983b 0x30860d8826704a9) (w 0x194a611c30103f1 0x2b7a612c5bd09f6 0x13ac3334adf868a 0x30a61238272984f)) (q (w 0x1eba615c32b061d 0x1cac1944c2d8d1e 0x23ac15e43298d02 0x30be05e849a8e57) (w 0x1982468c52911a1 0x5e40634c318cd6 0x11ec2464c3381e6 0x18bc51f849c986b)))) (q (q (q (w 0xd2405982ba986f 0x241e19289069873 0x190a61dc0810205 0x30f62d28bb50812) (w 0xd2415d81530cad 0x31062e08712987f 0x2462621c1b70a99 0x19bc2ad4c458b6e)) (q (w 0x311e2768a3c8ab7 0x125a624c5570c79 0x27fa625c5070756 0xd9433349ff8cda) (w 0x199c3018662989b 0x51c0a48656989f 0x178c28586668293 0x314e226858098a3))) (q (q (w 0x155c5e44c558992 0xfdc2e785809793 0x11d4276849a98af 0x316e280849a98b3) (w 0x316a391c0ad0e45 0x183c3384c5b88ea 0x2d262ec38306fe 0x141432b4c5f8c9e)) (q (w 0x318e26e864698c3 0x30a632c5531369 0x178460a4c6782c2 0x47e08f8920982b) (w 0xb3231fc55d0c7d 0x9ec14e4c6986b6 0xd3c57f4c6b831e 0x64c0c688ee98db))))))) (q (q (q (q (q (q (w 0x127421a849a98df 0x151e2e58546886b 0x6aa638c4f70a3d 0x1532639c2ff030a) (w 0x9dc49c4c758bba 0x4cc1c2493985aa 0x31e649d894098ef 0x7e263dc62b0f5e)) (q (w 0x4bc0884c7d842e 0x308e10c8c2298ff 0x29a616cc2d0c55 0x14a46164c81894a) (w 0x321628086529907 0x1d72571cae30f6d 0x321e4ab86431662 0x322609e81310625))) (q (q (w 0xdfa645c66d12b9 0xc0c184807b00f2 0x189428884cf1536 0xe44324805f00c6) (w 0x125c27688348c93 0x17c031847308f6 0x4e40534c8d80c2 0x11ec5fe89e0991f)) (q (w 0xae42da899897fb 0x28424ccc34111be 0x14e2648c62d1212 0x16ca649c0130022) (w 0x15340db8c958aa6 0x2d3c20a83910a86 0x257a64bc2890516 0x17a45664c998cd6)))) (q (q (q (w 0x326e1af8662959b 0x23e264ec3b10a91 0x147c29084530242 0x1cb44fd4c9f974a) (w 0x328618f83250696 0x1512339c5a50ce5 0x32962a98ca38362 0x4f6210813d0095)) (q (w 0x27ea653c52d0e51 0x190c32385a10646 0x29061188a409953 0x12a655c3bf0f2d) (w 0x124a198c3310666 0x16342b743338c42 0x32b613886128927 0x32be29a861f0539))) (q (q (w 0x1a9a658c0a30911 0xa2c3134cb382a2 0x32de06380f4996b 0x253265cc1a30a91) (w 0x25ca65dc6570676 0x16fc32c49739276 0xa3459a4659868e 0x1dc02f8cb6997b)) (q (w 0x2df44a74cbf80f2 0xd5419c4cc188ea 0x1c544804cc3870e 0x164c53d4cc58e52) (w 0x29ee03e807b0b16 0x29de41c81bd14ed 0x190a4f6c59b13d9 0x16943214cc789b6))))) (q (q (q (q (w 0x18ac48485349993 0x33360b885209997 0x333e059817101b9 0x17d2668c58d1469) (w 0x2a6a215c42b0872 0x2a6e26586270516 0x25d64cf893b12e9 0x17da5e9c43917a5)) (q (w 0x334e2d186450416 0x33562df83470ca9 0x294266bc47f0c4d 0x294603e807b0ba6) (w 0x195c66cc1510935 0x137426d88f699b7 0xa6c051882099bb 0x27d44fb429b8122))) (q (q (w 0x337e0d081e293eb 0x338603d807703c1 0x2d04671c30d0c4d 0xfe42648589099e) (w 0xaa2672c6c7007e 0x286429983190312 0x2a42673c5930a52 0x2a462cd883d0a9e)) (q (w 0x20d2674c289058d 0x13ec6004ceb88f6 0x33b62538aae9803 0x2c7a677c76b1061) (w 0x135c41a4b1f84ee 0x16d437c847d19ca 0x18c337883d0f4a 0x33bc416806100be)))) (q (q (q (w 0x20c433a8a9109ee 0xc6458e89ae8ceb 0x1e41c383890676 0x19d6548867500f6) (w 0x1f04412893b0a25 0xcac322894d1052 0x1d62672c31906e6 0x1dec3228a0f0416)) (q (w 0x1f5c3ec8957151a 0xdfc19d89af0fa6 0x30c2de85bf19ca 0x17c3f084f70f4a) (w 0x1ff403d807900da 0x1a1c40c866f107a 0x33bc4168a911062 0x2eb61688bac99cb))) (q (q (w 0x155c08d8cbd1051 0x34c327863d197e 0x32fe031806100be 0x29a677c47d0911) (w 0x33bc31d8ce5197e 0x20c4363803f0cea 0xdfa363c9f90ceb 0x1ec03c897b92f6)) (q (w 0xc6436387af1276 0x20d265fc9570c8e 0x18c65f84d707f2 0x442672c05f00c2) (w 0xfc67284cf196a 0x135c41a847b09a6 0x17c0308063197e 0x6f45c34ce59062)))))) (q (q (q (q (q (w 0x19d44208a350a62 0x20d423d84d3132a 0x1840318cbf09ae 0x164c294883100be) (w 0x21044e28ce51072 0x29d40774b878cea 0xa7418c809106fe 0x1ec03c80771272)) (q (w 0xc6414d4a7584ee 0xcec056837f01de 0x76c0d182b9057a 0x29d40c48195103a) (w 0x1ec03c807704ee 0x2e1c06986751082 0x2674031806100be 0x1b1c3d788eb0f62))) (q (q (w 0x29d602081a08537 0x20a414c834f1419 0x282440e811b032a 0x193c03d807914ea) (w 0x18402f8b8701a6 0x1b1c3d8899d00c6 0x19ec11f8cb28237 0x26bc32989750936)) (q (w 0x1f84310827d04f6 0x267c49d87fd00da 0x46c4124a0d89ee 0x1b1c3d78a0d0536) (w 0x18402f8b8701a6 0x684504411b80c6 0x2072504c0410537 0xb5416f88250536)))) (q (q (q (w 0x19d442080410236 0x18402f8b8701a6 0xdfa08dc83100c6 0xa6e03d8079069e) (w 0x283613b8c391831 0x137c14d88f7104a 0x1f8457686430632 0x2cc417087fd00da)) (q (w 0x1ff40368a0c8537 0x31b44124a0d85c2 0xa6c2d288f7141a 0x23ac49d806d0fc2) (w 0x255c36b8b310f5e 0x46c40c86c70f62 0x18402f8b8701a6 0xa6e33a884100c6))) (q (q (w 0x1a7c3988b5f0695 0x2f1c32984df086e 0x16402d84fb130a 0x20a459886d70536) (w 0x1ec44ab806d0fc2 0x1dec3d7899f1276 0x46c40c86c70f72 0x18402f8b8701a6)) (q (w 0x154c41e405b80c6 0x194c41285bd13ba 0x1ec03b84fb0a26 0x28265c38a088537) (w 0x249c14b814b18e5 0x13c448e88d70d4e 0x144c46f82bb16d2 0x1b450488250682))))) (q (q (q (q (w 0x6e447586e10ffa 0xb840688adf04f2 0x18402f8b8701a6 0x20643d8899d00c6) (w 0x24ec02d829b0236 0x19d442086c70f5e 0xa7404a867a80b7 0x6544ce87fd01a3)) (q (w 0x207461e869b17be 0x1b5c598899500b6 0xb8436387b112ae 0x2e1c069811b1032) (w 0x2104031806100be 0x52e3f0806d0cea 0x1a6c0a5827d0cf5 0x2cc436b8c3d17be))) (q (q (w 0x26543fe806d0fc2 0x207436387b112ae 0x17c5c380d300b6 0x2d620a5c06300c2) (w 0xe742cd801f045e 0xf434f873d0e0a 0xa74109840b0132 0x18846078ccb0532)) (q (w 0x20740ca814b0c3a 0x46c40c82e100b6 0x19d4420806d0fc2 0x18402f8b8701a6) (w 0x25943d8899d00c6 0x273a02dc6c70f6e 0x14a4668411b8ba6 0x13ac1d48b5e8297)))) (q (q (q (w 0x8be2ee86670a9a 0x128c2aa866b0c6d 0x121a14dc05b108a 0xe641e983a9191a) (w 0x1dc41c89c71922 0x1ec44ca8ac100fa 0x8bc31987af133e 0x210431987af133e)) (q (w 0x20f415d833b0536 0x8be02d88450236 0x20c214dc7290ebd 0x2102117c1a3045e) (w 0xb5c16d881d1932 0x14c41cc83da87a7 0x16343af899514ee 0x17741d48839093a))) (q (q (w 0x1dc2aa85450a92 0x211408d883d00fa 0x2954648440b80b6 0x15342ee8839138e) (w 0x1ebc4ca899f140a 0x102c42086330f62 0x1dc117861f0c42 0x68c08d883d00fa)) (q (w 0x8be02d884507a6 0x18bc42085551939 0x2dc1178aa30f76 0x16c42281a307a6) (w 0x16c4f78844845f 0x271c52a8a108817 0x1dc2a685dd1072 0x211408d883d00fa)))))))) (q (q (q (q (q (q (q (w 0x1ec44ca83b100b6 0x27d420588410c5e 0x8bc412840b1082 0xa24573411b8346) (w 0x2074410835b045f 0xb1a205c2e305c2 0x16c422867586b6 0x6840ed46c78346)) (q (w 0x2074363891d8512 0x68c03d80770082 0x271e1c5854c924f 0x122424687851516) (w 0x29c3c988310e1a 0xa2414680d31052 0x102c49386c70c4a 0x18402f803f00c6))) (q (q (w 0x2b0402d88450192 0x27bc420440b8346 0x102e02d88450816 0x36c41a80911869) (w 0x20c41cc80b718b2 0x2ad455589a9177a 0x117c030805f00c6 0x155c67046c7803e)) (q (w 0x1b1c317881d1082 0x16342fa879d131a 0x177441e883908be 0x68c56085b50ba6) (w 0x20941e9811b105a 0x1b1e02d88450816 0x18bc00f8a5d1081 0xf4c555898d0782)))) (q (q (q (w 0xea42a2840b104a 0x16c42286c70a9a 0x46c416845f0346 0x197c3248b348e1b) (w 0x68c2a6866b1062 0x1926363805b108a 0x10ac493ccab0b91 0x1b405980cf0a4a)) (q (w 0x1b4447b49cf8ffa 0x17241aa87911052 0x13ac21581270cce 0x1f84292852701b2) (w 0x1ee44c787c700da 0x8f44e783bd0736 0x1d2c1e0856517de 0xea41e9862f0f6e))) (q (q (w 0x68c42286c70a9a 0x1ddc3ce86491082 0x209441e845f0e1a 0x16c08d882d0816) (w 0x1ff4036892681b3 0x14ac0bf85328da3 0x5c427a86d0924f 0x267c5f7823d01b2)) (q (w 0x1924420862f0f5e 0xea4205882507a6 0x117c0d186c70a9a 0x159408d882d107a) (w 0x160206cc05b108a 0x3642c584f58722 0x3660d186c70a9a 0x1b944fac6ff04b9))))) (q (q (q (q (w 0x249c104823d0356 0x16340a58bef0bfe 0x1ec44ca80d91072 0x21042b1862f0372) (w 0x117c386879d0c92 0xf4c08d882d107a 0x1b1c2a2840b104a 0x3660d1805b108a)) (q (w 0x2dc5af851b01b9 0x20417e834c847b 0x36c15d820b0406 0x64c057828316b2) (w 0x17447b86770e62 0x1f840b8817311ae 0x7c02d87fd00da 0x1edc4b287b10dc2))) (q (q (w 0x1ee44c787af11d6 0x2bc46d42038c62 0x1ff403687e10166 0x2bc10180dc815f) (w 0x263c1e0845308b2 0x18c43db87b90e96 0x21040d281a7003e 0x3642a9854f103a)) (q (w 0x1b1c2a685450752 0xf4c08d882d0346 0x16c422840b104a 0x2ce3348a50815f) (w 0x267c4c7823d0781 0x1edc3d787b90e96 0xea400f82e30c62 0x654540882081b3)))) (q (q (q (w 0x25944cf81c9191a 0x20c431887b70f5e 0x2bc06c88250752 0x301a06cc01f05c6) (w 0x14a441c811b86b6 0x2cd2101c05b108a 0x20c4410823d8512 0x162c1018533032a)) (q (w 0x18642a9881d0c2e 0x1f402d88450ba6 0x153449b81b700f6 0x154c40e82e301b2) (w 0x1f403d80610c32 0x211405988410ba6 0x3234313407d80b6 0x2114336807c8167))) (q (q (w 0x138447a407d80b6 0x1f840a589f30412 0x13d441c406d80da 0xef400f839b00da) (w 0x8cc2a183a90782 0x1d2c2fa85ff0b6a 0x1ec43db8957151a 0x16cc22f89f70c66)) (q (w 0x20f42cd80410086 0x9d405940d980fa 0x117c4e783bb057a 0x2ce42283d30aca) (w 0xf0421b8ccf0da1 0x14c405988308407 0x80c4e782bd0c3e 0x23ac4cf898f0ef6)))))) (q (q (q (q (q (w 0x1ebc3dc89950e96 0xf4c31787b10f6e 0x117c057805b108a 0x159403e883d0b36) (w 0x6cc0618c688167 0x8cc059420380be 0x1edc5468bef0bfe 0x80c41283d30c5e)) (q (w 0x117c064805b108a 0x3642b1883d0b36 0x2ce31483b700fa 0x255c546806d0bfd) (w 0x1ec43db839b0b76 0xf4c3178c9117de 0x166c22f805b108a 0x3642b181b9107a))) (q (q (w 0x20e431483b700fa 0x2474573406d8166 0x1b441281b306b6 0x211403d80770082) (w 0x1f406c856300b6 0x160a036c629076e 0x72431d81bd03f2 0x19ac0578061003e)) (q (w 0x21044f7882507a6 0x16cc02d884500da 0x10e020807d0086 0x1de02d8c991089) (w 0x2ae43788a8b0085 0xe2418c86450f8e 0x1ec03c83550c76 0x207402d88450cd6)))) (q (q (q (w 0x10e036884100ee 0x1de02d89f11089 0x210403b8a910085 0x276c243404380da) (w 0x156414481b680db 0x12342a1854d014e 0x11f41d083b1166a 0x2b040648061007e)) (q (w 0x21142ee8043105a 0x9dc15e407780b6 0x1b2057c0b700fb 0x2b0403b847d0742) (w 0x10e4188043105a 0x19b4036c3550cc1 0x309c29040778b9a 0x135c67588308167))) (q (q (w 0x366030805f00c6 0x21142cd8a7b1079 0x28fc62c41bd80b6 0x330c1c442038c56) (w 0x1ec03c8041007e 0x30721a6c05b108a 0x1e40de83890632 0x20f20dec84100f6)) (q (w 0x6f402d88450cda 0x20d432d8a9a837b 0x134c26b80d90632 0x1ec44ab8a6f0c8a) (w 0x18402f80630c56 0x166c420805b108a 0x262441240d9837a 0xdfc322835b0f8e))))) (q (q (q (q (w 0xfc4148339063e 0x211403d80790082 0x6f42cd884100b6 0x18402f80d901a6) (w 0x1c244fc403f80c6 0xfc1aa837f0632 0x16c422807b00f2 0xd3201fc1bd0b36)) (q (w 0xfc02d88450cd6 0xfc34388308083 0xfe02080431032 0x28f2020c66b1715) (w 0xc7c32240438666 0x17e05182ac80b7 0x26ba030c31f0f55 0x147a031c49f06d6))) (q (q (w 0x2da203cc4f109ae 0x9fc15e407b8682 0x36601f824e81a7 0x1aa0dec1b310d9) (w 0x93e4e8806b807e 0xd361eb843d07b5 0x32921ddc24903f1 0x11345a843bd8bae)) (q (w 0x102e294849287a7 0x303a22cc0711505 0x193c00a449385be 0x13d60088c6e802b) (w 0x1d0a28dc3271941 0x4b402546499702 0x1654517465b807e 0x5614880148d0f)))) (q (q (q (w 0x2662363c1b918bd 0x94403546d184fe 0x1c3601381e08e13 0x243a3a1c02703c5) (w 0x160459d47ab82ce 0x5a438447e18b16 0x20660d782c68ffb 0x1324098841d09d1)) (q (w 0x11b240ec38d09a2 0x13a2410c43b081e 0x134426481310832 0x166c44d48259042) (w 0x20b602284e89053 0x134426481310221 0x20e60ca88609063 0x21c241ecc030c85))) (q (q (w 0x2792420c87304fe 0x194c25a823f0866 0x211649d86df0cae 0x27ca48ec3dd1229) (w 0x22c081493781aa 0x262605a88728117 0x26661a0827f0581 0x273e1a0827f150d)) (q (w 0x6424e8c7d311bd 0x53c61d41918876 0x21c221dc4bb096a 0x157c38649db85b6) (w 0x27be08683148e1b 0x199a4f8c1610221 0xfd40fd49f78bd2 0x18fe337863e93f3))))))) (q (q (q (q (q (q (w 0x7e2502c24b03f1 0x28262c38581049a 0x6da506c4e3099d 0x28be2a4854304a2) (w 0x27c232ec16b0cb9 0x1eac2a24a3f8262 0x1eae01f82cb0a92 0xac2528c09f1665)) (q (w 0xcc252ac227044a 0x10842464331807e 0xfc47e4a5d883e 0x29d611181a091fb) (w 0x12a50ac5291429 0x29de01f84e509c6 0x15442ea83b30a95 0x2a0e109832894f7))) (q (q (w 0x243a025c03f0095 0xfc015490f807e 0xa601f80288057 0x23ea012c03f0049) (w 0xfc5a948fb807e 0xfe01f813c950f 0x4f632a898513c9 0x12a4f2c3df11f1)) (q (w 0x1982197c32f065a 0x33746544a8b8bd2 0x2614282871311ae 0x1ec44ab896b0cae) (w 0x14163d7893b0686 0x25ac5b187131951 0x16f43934a91868a 0x24ec1a185051522)))) (q (q (q (w 0x14163d887af12ae 0xa1c191832111dd 0xa1617f82fb050a 0xbee544893f0f25) (w 0xeea393c5611575 0x24fe2c488ef8ea6 0x132408683f10095 0x12a548c47b13c2)) (q (w 0xb2a54dc337066a 0xd7c33042cb8366 0x2b062e18c409577 0x22544438c6d10c9) (w 0x179c2f4806a96a3 0x15140da824e96a7 0xb8c00f894a96c7 0x18cc4c880da9297))) (q (q (w 0x16ba4c8c2e3003e 0x1140ce4b8792ae 0xe5a56bcad70152 0x2f7e1f3844f082e) (w 0x19925f7c3f91411 0x1a6a601c5d30cda 0x177c03546e38dc6 0x1aa613c5e11833)) (q (w 0xc4261cc35906ae 0x1dec2924c3b869e 0xb32620c16f0f72 0x2332637c36d0182) (w 0x29a466c5590762 0x2bda639c48b162a 0x1b3c0814c8d863e 0x16c36a82f89923))))) (q (q (q (q (w 0x241c5e046d5863e 0x1edc4ab8a8d1662 0xe341ea4bc18f62 0x32960cd82b09943) (w 0xe7c1ea840f072d 0x32ae1c684ce9953 0x1c540214cb388f6 0x154c0f040438ebe)) (q (w 0x166c51a4cbf84e2 0xcf419f88d6946b 0x2c6623f8b189987 0x27ba667c161018d) (w 0x160c2d480250662 0x10842c049ef8516 0x3376145831c99a3 0x2cfa670cb1f10b1))) (q (q (w 0x2c344584ce58cae 0x2c3627588b5115e 0x231a675c5b70f49 0x18ac4594cef89ee) (w 0x33ce5df865699e3 0x23243158909167d 0x18ac50988c099eb 0x33e654d82a899ef)) (q (w 0x12224c0c2791301 0x4b40884cfb879a 0x5ac0b184cc99fb 0x340631688c899ff) (w 0x340e129824b0b05 0x25f622f801f12f9 0x34160b5816313c1 0x185a3eec7dd1429)))) (q (q (q (w 0x105c1d34d07882e 0x1e9c1d34d098796 0x342e59d86448f4f 0x194686c0690a29) (w 0x11fc264835d1a1f 0x33cc67a4d11871a 0x11fc2644cf389d6 0x3456035850b1a27)) (q (w 0x11fc2674d17871a 0x33ca68dc38d1a33 0x11fc2648d1d8aaa 0xe6468b8d1b0f4e) (w 0x34441c68cff0676 0x3452688c3510f4f 0x344a68ac38d19fe 0x33cc6894d17871a))) (q (q (w 0x34541c6833b0732 0x345618486269a27 0x113468dc5571885 0x344c68b834f00d6) (w 0x1e9c1c68cff0716 0xe3426447a79a22 0x1e9c689c47b1a23 0xf2c20b846a9a2f)) (q (w 0x142c1ae806a8797 0x32cc0b18d171a3f 0x164c6084d218f4e 0x226444e886110e6) (w 0x33f46594c11816a 0x263467b4d238912 0x33d432b87d51572 0x344c275854f19ef)))))) (q (q (q (q (q (w 0x34843d3833b0732 0x224416a88809a4b 0x2314646887e9a4f 0x2cfa646c89d1182) (w 0x216c463886f12fa 0x20e4439497d9156 0x348a694c0b51073 0xab2691cd0508f6)) (q (w 0x6246948d2b8512 0x195c3ea8ab90a72 0x129c2ab8b3b12fa 0x348c1e6848319ee) (w 0x344c275833b0732 0xf34686836e879b 0x34846928d171a0a 0xe6467b43cd8f4e))) (q (q (w 0x3454659497d89d6 0xf363d3847b079a 0x1e9e461858f118d 0x341644c858f1135) (w 0x1b5268bcbf90fc5 0x231443f82790b1e 0x220236ac89d1182 0x1b1c4364bd797ae)) (q (w 0x1602690c89d1192 0xf4c2644d2384a6 0x33fc691806b08fe 0x94c4674d23871a) (w 0x348e69183cc9a4b 0x34a6266830b0b0d 0x1604696c44d00d5 0x33fc6948d259a4a)))) (q (q (q (w 0xf3669183cd071a 0x44267fc331055d 0x347a691c13102c6 0x11fc2688d1f82d6) (w 0x11fc2684d299a46 0x34be1e6838d1a46 0xcec1cc8d291a3a 0xf3420e83a7071a)) (q (w 0x1e143db8cf09a3b 0x2312694c53519e3 0xe342684d3193da 0x348c2684d3382c6) (w 0x29e659d8a789a47 0xf34691c38d1a45 0x2cf269acd1d08f6 0x34de2c989cd939a))) (q (q (w 0xdba68fcd1f1a69 0x11ec6914d3980d2 0x28de2c98a369a47 0x339269dc1b30a99) (w 0x1f1c3e08ab91276 0xaaa69ecb3b0c86 0xb0c2a64d3f9536 0x1a4226836f0c4e)) (q (w 0x347c69a816b0a2a 0xb0e1c58d1d08f6 0x347620e8d23074d 0x349268fc2890ee1) (w 0xb0c697816b0982 0xa2467c42c3879a 0x348e05b884c99f3 0x21ea692c0671a71))))) (q (q (q (q (w 0x34be521887d14fa 0x34166978d050c85 0x18ea697c0b5113d 0x163c4464d358cd6) (w 0xa2c67f4d399116 0x34ce0b58d3299ff 0x34f669e84f719e9 0x1ac28585d9089d)) (q (w 0x33ca6a0c36706d2 0x173c0354cf38676 0x5ac6798d03119e 0xe2c6848d410732) (w 0x11fc40e82c3071a 0x34260fa858699e7 0xd544be8d1509a1 0xe3423f82c30676))) (q (q (w 0xf346798a771a12 0x1aa679c38d0586 0x35061b38d158a16 0x34c646085291a61) (w 0x1ac28585e7089d 0x28444574d4386ce 0x33c61cc8cf11162 0x5ac6964d4599e6)) (q (w 0x233c18584d11a5b 0xe3423f85871a06 0x11c46a18d3c8617 0xe646798d450742) (w 0xf3420e84d30676 0xc2c699838b071a 0x67a185c2c308fe 0xc2426843cd8516)))) (q (q (q (w 0x33ce2aa83a688e3 0x346c313844d08e1 0xc2c1a8806b157a 0x11fc699838b071a) (w 0x9a430b42c38586 0x222c5ad8b3c8617 0x30ce61980f688e3 0x33f2167c1b5059d)) (q (w 0xd044434d0382ca 0x210652288409a67 0x29161c685cb0b01 0x34f62648d03099d) (w 0xbf26a1c4f71335 0x143467e4d45863e 0x351e6898cb30912 0x344c6598d030911))) (q (q (w 0x352e0cd82a89a93 0x15326a6cb3d115d 0x21f26a7c5e90362 0x2b226a8c89b1486) (w 0xb844254d5382f6 0x9242a64d5585aa 0x160412685869aaf 0x356e13f888e9ab3)) (q (w 0x31da0ccc6e30331 0x4bc3c046e38272 0xbe411b81f08f03 0x8342fa41f185fa) (w 0x534082420d8bfa 0x3576289888c98ef 0x8a2629c3f718a5 0xfdc62a426384c6))))))))) (q (q (q (q (q (q (q (q (w 0x357e501889a98ab 0x23226b0c1610999 0x5a46b04d6389ee 0x226400a887a9ac3) (w 0x226c00a887c9acb 0x2d0c6af88989acf 0x357e2c785f69687 0x4426b4c0c100d5)) (q (w 0x35ae31284cf0852 0x2cf26b6c1b5058d 0x14a44574d6f9572 0x35ce4ab8d0a9ae3) (w 0x35d6145832b17f5 0x153212ac1d304a9 0x25a26bbc449089a 0x24e26bcca030b6e))) (q (q (w 0x21ec434888b032a 0x11dc33b4d7b9182 0x164c2948be311ae 0x223c13b8349068e) (w 0x1fdc409883f10fe 0x19b41854be39a6e 0x338c2c34d7d8bb6 0x31546ac806a99c7)) (q (w 0x12a6bfc47f0852 0x341e0f9824d1a0e 0x360621f844d0c2d 0xa346c1c1b71aed) (w 0x1ac6c08215061e 0x99468382289b0b 0x360c03542659b0a 0x185c121854c9b07)))) (q (q (q (w 0x105c55e8d830bae 0x67c1c582650096 0x21fc0c78d2884cb 0x35ec69b8be30a52) (w 0x33dc02583a3157a 0x10946c08cf5043e 0xc64275847f0732 0xb0c1978264843f)) (q (w 0x10a4267810d0aa6 0xc2a5f1c47f071a 0x1ac2eb8be3082e 0x4341618265043e) (w 0x11fc26784291afe 0x7ea10fc553071a 0x90468342659b0a 0xa2c195830f04ca))) (q (q (w 0x10a41618553043e 0x35fc23f84cf021a 0x954114421f871a 0x1e3c4b6425583e6) (w 0x1fcc45282658b8a 0x24ac329823f1426 0x26344ca874b1276 0x18ac3d887b70f5e)) (q (w 0x15d45d288d88617 0x2ae43c4877b12da 0x14a45da877f0f0e 0x2304454886d0b26) (w 0xc2c3fb883f10fe 0x1ac212897d19ea 0x80411481e503e6 0x13ac1cc84b10096))))) (q (q (q (q (w 0x284c457430b833e 0x22cc5b787b1132a 0xe6418583a3157a 0xaa246cc5ed08fe) (w 0x25f6145804b042e 0x25f40248d5703f5 0xb0c46c828b061e 0x183c301810d0716)) (q (w 0x189a307c5530aa2 0xe3423f84cf0606 0x10a4267821f0c1e 0x87e1c68d7f08fe) (w 0xcb4131c1f304c5 0x9ac33883808c1f 0x23145828b3c91b3 0xb0c46c497d9182))) (q (q (w 0xe8c02583a10ac6 0x2c341d1832f021a 0xcc418748d98732 0x133c10f88d89427) (w 0x87e1c68d7f08fe 0x1ac46cc3cb1af9 0xe3410f84290a16 0x353c2b14b0d88fe)) (q (w 0x1ac5868cf10742 0x10a41c5821f0a16 0x87e1c68d7f08fe 0x2304462858d12f9) (w 0x21dc0ca886492fb 0x924126854c961b 0x2f8e133837e96df 0x4ac2148c7f18b9)))) (q (q (q (w 0xe3423f84cf1682 0x1aa67bc2c3043e 0x11fc1c684291afa 0xf2e67b850b0796) (w 0x33c4683c3a10ac5 0x2d040958c7f17c6 0x10a4285806b099e 0x33dc1e5847f071a)) (q (w 0x87c1c682c31afe 0xf2e16c8886843f 0x1322678c5931131 0x87e1c6847f043e) (w 0x11c35e4cf78a9e 0x2cf45da88688d7b 0x34a459e887a9a53 0x346a69bcab91a53))) (q (q (w 0x34dc3e34d578716 0x360655e8d569a6f 0x343423f806b089a 0xe3423f8429043e) (w 0x3616545806a9a1b 0xb0c686850b0cd6 0xe3423f8429043e 0x2d0431a87809a1b)) (q (w 0x35262678d491b0f 0x224a6c4c44d0bd5 0x2d46b28d6719d6 0x35226b2cb3b1a5e) (w 0x35326a4c38d08fe 0xc6432287c71572 0x124144819d0552 0xe6459d83a71aca)))))) (q (q (q (q (q (w 0x35242ab8d570aaa 0x87c1618d0f1b12 0x343467b838d1afe 0xe9c6c38d469a93) (w 0x351e6558b41008e 0x19ac1c28c290cc1 0x1140958d470ac2 0x32ac2868b4118fe)) (q (w 0x11fc1618d0d1a92 0x346a10fccf7043e 0x13222b0cd65129a 0x87e23f838d043e) (w 0x57c1618b370709 0x23c453b82150432 0x13046ac8c5300d6 0x19c41c24c29843e))) (q (q (w 0x86410a8c291957 0x57c47882c314ee 0x3564629806b0a1a 0x194a614c21f0982) (w 0x13ac5dfc8b5177e 0x16d40358c290a1a 0x13044678c531ab2 0x154c18544c1843e)) (q (w 0x130420e8313042a 0x2fcc14584e50742 0x17b416184c314ee 0x87c20e832f043e) (w 0x153430183828617 0x57c2a9832f036e 0x10741c5830b00ca 0x130c53b8bf3051a)))) (q (q (q (w 0x23f2185c2c3043e 0xc2c301c50b11b2 0x236619783128617 0x27a44be4c2983e6) (w 0x23f24becb3b19ea 0x13ac4be8cf59a9e 0xe641858cf78ac6 0xe84260838b09a6)) (q (w 0xa24621430b843e 0x14545fd8069089a 0x2a6c62e815f16aa 0x180c1c585531822) (w 0xc2c272841d0586 0xe8467b84c1043e 0xe2c10f84d30732 0x15441d3430b8982))) (q (q (w 0x180e10f841d0616 0x1ec44ab8a7d115d 0x33de45988b10c56 0x130410f84d30c06) (w 0x14346c2430b8616 0x153c18544c18a16 0x14540af837e8c07 0x23c46298219042a)) (q (w 0x314e10f8a770586 0x346c6c08a811ac9 0xe842ab8c531b12 0xe2c301830b097e) (w 0x10746798d0f043e 0x130225fc30b043e 0x12fc161830b0cd6 0x65416e811e8617))))) (q (q (q (q (w 0x21ac44d887d10ae 0x130620e83a6897f 0x33fc14582171425 0x284e22f88a08c07) (w 0x314e23f830b1039 0x18aa686cd6f0f8d 0x2ae43bb4a7f94fe 0x21fc0ca8527142a)) (q (w 0x5bc53f886d1182 0x113c228860d070a 0x9bc131806b0baa 0x29142a9819f065e) (w 0x29dc242860309a6 0x87c20e838b0586 0x11ec18584d1021e 0x29bc677419f98a6))) (q (q (w 0x3424131cd3112fa 0x29dc2698399033e 0x67e1c68c53043e 0x154c6088a9b18b9) (w 0x564269839904c6 0xe3426881310222 0x32aa131c41d08fe 0x23c45228219042a)) (q (w 0x444025815904c6 0x11fc1c684d10262 0x87c20e82c3033e 0x43c26841318616) (w 0x8a20cfc47f00d6 0x31a4147819b1536 0xe84313856304d6 0x42c0b0804b19ee)))) (q (q (q (w 0x11fc03581ff09a2 0x87c20e84d3033e 0x14f42f38c4f13ee 0x4c458d8667071a) (w 0x190a098c2c30616 0x338c3018b3b1a6e 0x153c26982c30732 0x134453b84850aae)) (q (w 0x33cc23d838d0616 0x98e098821f083a 0x155c2aa85eb0ac1 0x8541bf428f8a9e) (w 0xa3c4788219070b 0x19c1c58a770586 0x27c4088815900ca 0xe3418584d104c6))) (q (q (w 0x107467984e508f6 0xb0c5598131043e 0x20b2098c1310616 0xfcc03542198092) (w 0x123405184ae843f 0xc943234263890e 0x4341f6804a851f 0xb0e23f84cb0992)) (q (w 0x1952185ca770919 0x119430b44859376 0xc241f984d08ac3 0x183653b89e08c07) (w 0xc3a416c28d1875 0x20b210dc32d0436 0xb64441497d865e 0xb8c42449bb90c2))))))) (q (q (q (q (q (q (w 0x9e417b4a4585be 0x2941854a7f863e 0xb54443430b88f6 0xb544424ab390ee) (w 0x11ec4654c1190ea 0x1f5a61dc4a51197 0x237c4464c538f1a 0x2e7c2fa4c5d9136)) (q (w 0x30e41644c69917e 0x134c48e84c89957 0x24763c5895713e6 0x2852671c1951429) (w 0x255c6734cf3961a 0x189448e4cf7932a 0x85c0ce4d0f99ee 0x332626f8cc89a37))) (q (q (w 0x14c2698c1f50095 0x8ec0e24d37881a 0x8c65e586550462 0xc44187810d1a61) (w 0x14943ab84608477 0x2f2e3488b948eaf 0x149a698c4690845 0xe026a3c07500e2)) (q (w 0x29467d4d498676 0x33ee53b847b0616 0x28ea548ca771521 0x23dc3ad88d708c2) (w 0x66c1144461807a 0x28ee08684d08eb7 0x132a6a6c3f90ea5 0x1b5c4fd4d5788e6)))) (q (q (q (w 0x1a1c46986d69acb 0x2f2e3838bca9adf 0x76a6c0c32f0475 0x1e243bf4d858336) (w 0x362e08884cc9b0f 0x1a3a6c6c1310845 0x12946584d8f84f2 0x4cc09a82aa9b23)) (q (w 0x365652a8a769b27 0x121a548c7531521 0xb844264d97894a 0xc742444d9990e6) (w 0x36760fa88f09b37 0x12a3b2c47f0ec9 0x1141854cfb99f6 0x35fe1fc8d7e8617))) (q (q (w 0x1e4a6cfc1951035 0x19b4567479385be 0x313e1aa8c4e959f 0x315a6d0c5db0cc1) (w 0xfdc5484c57804a 0x278467e8c349523 0x30d40b18cfc9b47 0x4ac0884da593c2)) (q (w 0x259c6a84da782b2 0x11c2108d8a92cf 0x344e6898da29aa3 0xdfa414c8290c85) (w 0x134c4f44d8b84d6 0xfc46684da39676 0x36a6107832899a3 0x2c0e4ab8b030c85))))) (q (q (q (q (w 0x36ae0ae816701e9 0x199a6d6c3f70f41 0xfdc3a94daf86b6 0x36ce41383289b63) (w 0x1aa69bc4091a6d 0x36de1ae8db586be 0x36e605b82d70579 0x28fe2648a3f09a1)) (q (w 0x22526ddc2d110fd 0x36f645a8d339a66 0x30ce05184a71865 0x16ca6a8cd511b59) (w 0x4c42434dbf8842 0x21bc5cd885e9b83 0x371627c88d69b87 0x21dc45887ad10c9))) (q (q (w 0x372609b816c9b8f 0x372e6ac8c7d0b0d 0x7c26e6c47711e5 0x89c01f40818102) (w 0x373e1818c7e807f 0x27e26e8c3ff07c5 0x11ec50649f980d2 0x35060b58d40941b)) (q (w 0x36126a2c2791a89 0x9e40304d8584d6 0x1b1e14886c680c3 0x36ca528c04514a1) (w 0x141c4b94db38fd6 0x25ce6498ae88a0f 0x1182574cb81193d 0x2e0459544619702)))) (q (q (q (w 0x294619b8a509657 0x321a34cc5c30d31 0x19a46d04c878022 0x28f44484c9f86ba) (w 0x26e42894da190b6 0x156e254855a9373 0x315a6e9ca5f1495 0x36fa51dc3f71476)) (q (w 0x10d41d64c578432 0x375e1fc85889bab 0x376e2f28dd983ee 0x14826eec3f9033d) (w 0xa341634ddf82e6 0x2fce5f981fa9bc3 0x2b2a68cc3f71a31 0xec3234de38cde))) (q (q (w 0x379620f83a68077 0x11b26f3ca8d0e31 0x11b61ec83d7082e 0x19146f4c593115d) (w 0x37b62c9887a9bd7 0x23620d7c1af03c1 0x43c0cf81fb0826 0x23e26f7c06700ca)) (q (w 0x37c63f9880f106e 0x11c6f9c0450b65 0x37de1aa86629beb 0x377603280671bb9) (w 0xb0a6fcc02b03c5 0x8940d04dfb83e6 0x2c7658e86569bfb 0xc3a6ffc3ed0845)))))) (q (q (q (q (q (w 0x112c2a44e018482 0x110c2a1444b8a8a 0x1c242a14e03888e 0x16dc4574e058a92) (w 0x38261d88a2e9c0f 0x382e2ab81b10a91 0x15242a182510bd5 0x377460a806a84a3)) (q (w 0x11fc10f84c89c1b 0x183a10fc06900ce 0x382c18783cd0b5a 0x37ec1618391065a) (w 0x132c0878b1900d6 0x2292161c47f0992 0x22ba1e6c8a71446 0x24ec307c8b11446))) (q (q (w 0x382e18c8deb0f82 0x3832161c21f0585 0x77262bc2c318ae 0x68467981b104ce) (w 0x22bc4f987c71572 0x22c45098c7099e7 0x22d432187cb0ef6 0x1ac65a8cf30aaa)) (q (w 0x2cec2698def08fe 0xb0e62b82c30432 0x207446ec3b511b9 0x382c45a4c5788fe) (w 0xb0e62b82c299e7 0xb0c11ac54f0469 0x15bc62986548587 0x315e2db858d0a52)))) (q (q (q (w 0x381406c890f0a89 0xd4c1a8806a921f 0x189a705c2c31bdf 0xe5a301c47f0c06) (w 0x180c7054e0d876a 0xed42a142c38586 0x382e1fc87a08c07 0x383e45385b71149)) (q (w 0x38460fa85ab0b05 0x22c2709c19510c5 0x2c7c42d4e079c0e 0x151258fc8811122) (w 0xc5a123c2470486 0x17846ec4bf397e6 0x112422685429bb3 0xb0c70bc5151c2b))) (q (q (w 0x131c1f688d89c33 0xb0c46e8514898f 0x11fc70c85ad0262 0x35dc55e81b69c33) (w 0x1e0a70dcdd90aae 0x386c0354e1d88be 0xb0c70c8e171bb2 0x840db4dd988fe)) (q (w 0xdfc10a81fa9c2f 0x57c0328cf3181a 0x33ce1618dd902d6 0xe5c20e897d1c2d) (w 0x43c03283b10a92 0x33cc1fc8dd90852 0x22ac2cd86f8883b 0x2c0c3e94e19918e))))) (q (q (q (q (w 0x194a581ce190ca6 0x13042144a6994d2 0x1522260c3f9072e 0x376455e80651c2e) (w 0x16042da8b029c2f 0x10a426982191b7e 0x13ac20e8e170722 0xb0e1618dd919e6)) (q (w 0x14ec10c8dbf0b01 0x15541fc84c10852 0x11fc6ec8cf30586 0x314c2bb42c3846a) (w 0x13062f38602883b 0x2c822bbc36713ed 0x2a2c68a46038bd2 0xb0c3358355180a))) (q (q (w 0x2a2c2868c049517 0x17842c44a8b8586 0x2b5e56b87709607 0x2c8670183911c09) (w 0x328a602c5df1b59 0x143464d4c538bc2 0x327c0354ca38cd6 0x2a245f685f4993f)) (q (w 0x16b40984bed88be 0x26b628589ac99e7 0x19ac6518acd00d6 0x323e64783129947) (w 0x2d7a68ac38d0b11 0x1f1c4ab89a90086 0x232c098863c9b5b 0x32c40518d95094e)))) (q (q (q (w 0x150a465c4a708f6 0x13040cf4cb18722 0x23640f988fc9b2b 0xd5453b84e30986) (w 0x133c6e7837e9bb3 0x23f45908627048e 0x30d424384af01d2 0xd54651847b0a1a)) (q (w 0x164c4604dcf9bb2 0x22a470e88c49bb3 0xdfa70bcb3b1c07 0x12bc6394e1982f2) (w 0x236410a8e1b9c32 0x138c196806b021e 0x2b142f3857714ee 0xd5423d8dcf1946))) (q (q (w 0x387e087806a9c3b 0x179c2bb8e1d0996 0x38766e7847b158a 0xd5470e8e1f11c1) (w 0x373c2bb8ac50bce 0x14341c58e049b9f 0x3652702cdcf0a16 0x373c7028577071a)) (q (w 0x138c2618c289b2b 0x95402544c394ee 0x16b4211832f04ce 0x353c1c884cf021a) (w 0x36542b185e91692 0x328c23d83670986 0xe2c67a425591fa 0x3654651856304aa)))))))) (q (q (q (q (q (q (q (w 0xcbc1358e1a84ab 0x43c5f9860d0516 0x67c03583ed06d2 0x15dc651847b11ba) (w 0x3654651856304aa 0x322a12acd9519e6 0x1aa261c2551a82 0x130c6274b4991ba)) (q (w 0x1aa12acd9504aa 0x23f45488b1b06d2 0x95612a85dd1bb6 0x31fc095835d17c5) (w 0x353c1c884cf0222 0x328c286847b0ac6 0x2b8c31544c384aa 0x130c0354a918b1a))) (q (q (w 0x2312261c50b0a1a 0x2cec4f488a90df2 0x130c5f1c4d315c7 0xdfa261cca309d6) (w 0x133c0888c7f0256 0x243c47e8b21048e 0x1434285825508f6 0x328c2758be30986)) (q (w 0x27da095c8fd159e 0x14a42b7424786ba 0x1edc3c58a8d18d2 0xc7c50544c38f62) (w 0x231444e887f08be 0x2cec261862b1152 0x16d46d286668987 0x328c12a82630986)))) (q (q (q (w 0x4ac264838d07ba 0x2cec46a4be388f6 0x2a3412e8a0e9853 0x190c38987c90dfe) (w 0x231470b84f90b76 0x204c41f88a91182 0x1ac2128c290c56 0x158c0dc866706be)) (q (w 0x2b8c59d8a770402 0x4ac5f1824709a6 0x27a470b4ae39946 0x134c59d8ae30b6a) (w 0x4ac5618ca317c6 0x23543158e0293d3 0x16d42e984c291ab 0xe341318da50cce))) (q (q (w 0x95423d84c907ba 0x3412261cca30256 0xd7c5a44ae393ce 0x2f8e333847b048e) (w 0x2cec46a4c298256 0x30a42da85d31946 0x2b8a46ac4c309a6 0x2b8a614cd8b1536)) (q (w 0x385c6148a2f129a 0x150c6d385b50ba6 0xe2c68e8a3f09a2 0x29dc27188d5071a) (w 0x328c23d84c309a6 0x4ae4f4812b04aa 0x11ec1fc86bd1c15 0x4ac2ee877d04aa))))) (q (q (q (q (w 0x1aa12ac8fd159e 0x238c265824702c6 0x36d2261cb1b08f6 0x2c6c53b8db1048e) (w 0x95426186bd8bba 0x89430a412b8256 0xac212ac26d03c6 0x114451c44c38146)) (q (w 0x9b40cd81e291ab 0x27a61af8c0291c7 0x200a51ccc7705f9 0x11ec2f74ae38e26) (w 0xe6454982628bdf 0xe5c12484c69527 0x11ec1d083b10a9a 0x30d2263c3670256))) (q (q (w 0x30a623d84871902 0x23f2627c47b1969 0x1a3454a44c7898e 0x11ec61a8d3d0722) (w 0x2a5609583a1098e 0x147a634c3b1072d 0x180a63bc4090806 0xfb467d4c7f8ab2)) (q (w 0x90c12486030452 0x189c1e482a3054a 0x4ac651847b18fe 0x131c2438c351a7a) (w 0xe842d6847b152a 0x180e6d188fd0256 0x129454ac31d191d 0x320623d8487186a)))) (q (q (q (w 0x3742301c5e90c05 0x23f2645cbe51236 0x93464046038c06 0x23f40958367098e) (w 0x23f463f812a86cf 0x1f1c55c8a8910da 0x23044628367191a 0xd9e651860310fe)) (q (w 0x2ae45448c7f10d9 0xd9c26989f30f8e 0x230446288fd0256 0xd9e651860310fe) (w 0xd9c263c3a10255 0x90c151837e86cf 0x31fc1e4862701b2 0x11ec2438c350bd2))) (q (q (w 0x5f465188fd0a16 0xd9c185812b1876 0x5c43ff42438a1a 0x1dec28f852102e6) (w 0x29dc10089f30f96 0x30ec42c824309a6 0x204c3fb84eb0256 0x23f411588c51182)) (q (w 0x5ce1b38ca30c06 0x5ca121c2571abd 0xc7c44d4173898e 0x3444614436790fa) (w 0x5cc265810d0256 0x24521e4cda308f6 0x134c1ee8a7d1226 0x1ac08784cb09a2)))))) (q (q (q (q (q (w 0x15dc56285b50bce 0x230465188c508f6 0xf260b98ca30792 0xf222f4c47b0c4d) (w 0x365c2f743c9989e 0x180e095817308f6 0x115c2fd49139b46 0x16d438186a704ba)) (q (w 0xcfc0f686670cf6 0x1b546a2833b067a 0x230441f88130fee 0x7b644e887f118a) (w 0x15d425282f319c1 0xe441ee882107a2 0x11dc0f680f909a2 0x80423d888f1b1e))) (q (q (w 0x14a444e8b3b14ee 0x1f243c68a8d148e 0x21b42ac87c11266 0x32343e38ab91512) (w 0x230446286030792 0x244c095817310fe 0x28fc16641ed9946 0x15bc03583dd06da)) (q (w 0x36bc0de85b50bce 0x5cc23d824703da 0x1f243c685291676 0x32343e38ab91512) (w 0x21fc46088c50792 0x4ac1d08ca31226 0x17dc68788be83db 0x18ac3d887b7151a)))) (q (q (q (w 0x16d4151837f04ae 0x30d447f86670c4e 0x5cc23d84cb1b4a 0xf240f6812b1876) (w 0xdf43ad42f39676 0x314317816d16ba 0x131453c81ff0f62 0xcd41af866318d2)) (q (w 0x29dc5f185e700d6 0x11ec12382f309a6 0x7b40958c3b02e6 0x11ec54085ad0792) (w 0x90a179c4c703da 0xa8c48e837f0f36 0x23fc33386270b6a 0x11ec2658da5186a))) (q (q (w 0x328c0958c3b118a 0x15bc1ee8c688487 0x2f8c3e485b50f1a 0x14a412184d314fa) (w 0x2304462847b1676 0x4ac0b982f30792 0x4ae26381ed1946 0x5ce0958ddb11f9)) (q (w 0x11ec61a83f91a79 0x21220b9c1730256 0x1df20f6cd5513b6 0x5cc47e812b0bca) (w 0x5cc58c812a82e7 0x131c09581730d7a 0x5ce06c89c68257 0x90e40f89351035))))) (q (q (q (q (w 0x23f4179cacf0255 0xdb61c884d0867b 0x1aa1becaa10255 0x19b41be85d91936) (w 0x4ae19e812b05e6 0x286a179ca131161 0x2a246d4433d8a52 0x29f457b84df0296)) (q (w 0x26344ca89571552 0x84432862b0f62 0x1fbc41788af1162 0x4ac56784eb1166) (w 0x5bc1bf437d85ce 0x283c292831904ae 0x255c546877b15ee 0x18ac3d887b70f72))) (q (q (w 0xf262c788a11426 0x1a6c39c839d1421 0x2aa44b58a7d09be 0x1ec44c6899512ae) (w 0x4ac41787ef09d6 0x22541e4862b076e 0x13ac45988af1162 0xdf40958acf06ba)) (q (w 0x89c09a833886fb 0xe041c3832f1536 0xdf43358acc826b 0x19243ff8bcc844f) (w 0xce624f8b5f017a 0xea463a82491bad 0x8ac27588870672 0x202c41787ef0bca)))) (q (q (q (w 0x2bc424f43398256 0xce40da868d0752 0x267c3bd8aa912d6 0x1ebc3dc898d12ae) (w 0x22c444a862b0f62 0xd742f28ddb09d6 0x22cc1138acf0256 0x92c6eb41b58256)) (q (w 0x155c62943398bca 0xce43358c0686fb 0x14340358227036a 0xe4441841b58a16) (w 0x2084650422788fe 0x91e0da82468673 0x2a421e4c4f9185d 0xf4645988af1426))) (q (q (w 0x1c4c47980bb0869 0x13161448ad2886b 0xda608783690621 0x163c03581411781) (w 0x219445885b50bce 0xd540108c030cce 0x131e405882f0fde 0x2acc3178c1f112a)) (q (w 0x2b0c458858f10ee 0x179c1b4806a8a17 0x91c562832b0516 0x11cc3944369836a) (w 0x2bec31587b1123a 0x199c286c5b50256 0x6d4123806b06be 0x355a301c12b115e))))))) (q (q (q (q (q (w 0x1ec4158872919fa 0x28d4269862b0312 0x199c1b9852914de 0x180c03385e7135a) (w 0x142c1b4889504fe 0x2b0c4588247110e 0xda609588af036a 0xb9c2638b9316a1)) (q (w 0x225413c850c898f 0x131e159812b098e 0x207441283d507a1 0x11fc014853d0a82) (w 0xa2411784c5058e 0x179c03584c710ee 0xda41ad8daf0b6a 0x4ac12388af1162))) (q (q (w 0x2f62014c1b51586 0x27ec33d84350176 0xb5443e42c78d36 0xa44594369911a) (w 0x314403540298256 0x6d40148ddd048e 0x36d458d412b86aa 0x91e0148247036a)) (q (w 0x35421e8ca6f1161 0x178c03387c31586 0xa4095824707ee 0xeec2a24029836a) (w 0xfdc48b8db1166e 0x22c417987828257 0xa66518028836b 0xe1a123cdc71129)))) (q (q (q (w 0x35cc3d8438782f2 0xd9433144c58c5a 0x142e08281f0898f 0x14362d587bf0c25) (w 0xaea301c0291169 0x152a331c147028a 0x16dc205468d8346 0x2274030887e8d7b)) (q (w 0x1b5623a8c4680c3 0x1c0e44b805b10f1 0xb8413e80950539 0x1efe0bc871c8efb) (w 0x12a3e1c16706dd 0xdfa412ca9b194a 0x19413381e101b2 0x2bbc32340d980d2))) (q (q (w 0x1ec447ec9571063 0x247633687109227 0x22ea4d6cc591171 0x26a44d68a6f18b2) (w 0x20c657788310f8e 0xf524e3c1cf1939 0x15224edc3b308c6 0x271c1bf4a11839e)) (q (w 0xac406c806b02ce 0x38c2ac802701ca 0x11fc234883081b3 0x2b41d88ca907aa) (w 0x6c413381e081cb 0x9c1cf89da9063 0x277406349c78ab2 0x28441584a138ab2))))) (q (q (q (w 0xecc4e38a9b1426 0x156441880e300d6 0xe7c07249c7804e 0x19c06c83191536) (w 0x12a42528559138e 0x362c02540d9804e 0xf641eb84171536 0x5e456483b1013e)) (q (w 0x156401380d902ce 0x11044da80c681cb 0x39403583b307b2 0x36401385591062) (w 0x39613381ae81b3 0x354a0d7c62b1191 0xa428a43d7813e 0x14461d784418a22))) (q (q (w 0x271e0cd826b0e85 0xecc1ec84630096 0xf5e1eb80270ab2 0x9c2ac883100d5) (w 0xf5c06c871702f2 0x11a41cf83d487af 0x9c471804b004e 0x27c0bd871c9423)) (q (w 0x276c035471d81b2 0x18941cb49db873e 0x271e2ac89c69427 0x22c42fd88fd0f35) (w 0x95c50483191676 0x15643a186830552 0x23f61eb84a5138e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(5,2150128559605563366727380833026052),(6,5608350661152870907909),(10,92367500042293),(16,14228611241),(17,145140366901257),(18,132507057873052),(20,2089179),(21,13423018121),(22,13423149193),(26,66524413337641),(27,3394471156330082484260),(29,3394471156330082484244),(30,15089778950057228369924),(31,15906611389),(32,140204444393625),(33,125731753547593655125327897),(37,13691617436),(45,208914457518133),(46,14942214005766452543494),(47,959366238378950809),(48,74960263815616339657555988),(49,572008834420686870),(53,13825851550),(54,140754603065531),(59,140203907702971),(60,193522570059856),(61,11437553315291949621286),(62,11437233557519181594646),(64,52178243255081260601996605983754985491),(69,10404224894390134603803),(71,127242468005662085500534803),(77,1243008891927830546),(78,1243022086335799314),(87,11437233557519181594649),(89,12987656376651138957344),(90,139650057699387),(95,103373414390132628451999768),(101,4464364296557258154004),(104,65969186411649679419251041395990904836),(105,11437247068867953737750),(106,209463274078240),(107,14020939660391073857581),(108,905323042246434967),(114,1044935730609332360),(139,12101964941685715771400),(141,140754603040951),(143,414363605069635620),(149,77682376312869371107729594),(152,129758010237125),(154,1153051810426503344),(158,7748194939218750526739385363333126),(164,210015244001311),(165,66528037658660),(171,188579666862087),(185,1071969974233850014),(186,1297054836638056472),(190,88521290514584),(195,32340942642723846604742678),(197,1657386792661655593),(200,14027415752),(204,1541591888941272553707278082113540),(207,8191340770308690239662),(213,1324083581899038754),(214,1324087980348203042),(215,206725233705086),(218,8855392028460132958300),(222,1116993324109987880),(225,188180185188519328770460614660),(230,752757008528485587979675664392),(243,208913316667445),(246,819754098429468729),(247,3252551),(248,6369414459848786694579663816376346),(257,8120918038),(258,1342130966160039973),(259,8117526774614708166811),(262,1657386792661942317),(268,14832795821),(269,1067457577842262189),(271,122060556427471),(275,999919527155679390),(278,1342104578082299938),(279,104465887043753),(280,115463336817676664395079716),(282,2040049),(284,139652272644191),(285,71032472495102539003814066),(286,14295687349),(289,1333164457022914577),(291,8855392020768249675832),(295,1071984268153307294),(296,9372026982013452533958),(298,72846562326909967893078152),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(305,74961518342881623808704693),(306,571692987870727545146988693267986841206788),(313,1080961229026328744),(322,6368864801173122999914150580240388),(327,208913383727149),(331,3252519),(333,188572821504050),(336,140200014946454),(353,1144051209248342203),(354,9150666055325813375047),(355,255943100211847719118189366267358534184055651904307204),(357,100617260703894),(359,855784546461147286),(373,8053252101),(375,492786358603101778691407981207159686275131),(377,131955624050769),(378,38387453335714659312222246),(381,4169446078257838858281),(389,986405429537317021),(397,423388946467561504),(398,98966449619093),(404,188185324230183448801647394820),(407,13691756731),(408,112162871140533),(409,11437355163505415086118),(412,8855482102108055453832),(414,3948026615222753484825),(417,1720444884227678255),(422,8560262141533687939208),(435,1080966177230815293),(436,8855256909476933795897),(437,3137879),(438,999919527893983386),(446,136904969674921),(450,855787294904639648),(451,1153025970023948441),(462,178125984563269),(470,179225630408775),(477,102266125508775),(478,16174669993),(479,15089787958356128956422),(482,208914793062453),(484,188021991727135),(485,954863184681312297),(486,14094393464880949616712),(487,3219781),(488,131955623403612),(489,129207583236282),(491,972888032578707609),(517,1630365194897940554),(526,14130701415250976653354),(532,990912328639266975),(533,1657386792527847503),(534,66498779337643690846019736),(535,2767335909264548052996),(538,64640648082164774061308268163037708292),(541,7018411948854286449054533474811925),(544,14966964382),(549,15570952358),(556,23575750731575332442406918),(560,3925083617061781419952412678152535570640846852),(565,114912791199944),(566,72544109439018734414512264),(567,131955422773448),(568,1603410122418716726),(578,572017633064091710),(585,544994935116832809),(606,104575551794423932041486355),(607,72542412176413472540459100),(608,17114661071),(609,959370086870974617),(610,1080992561550032952),(611,1153061707239088311),(618,1585318751988457545),(634,22971103372340579086237702),(639,1715923141249335328),(642,933445177185323512411352776708),(643,227057674887247),(645,28685292827509674815923575552947507181664432521234),(646,9445818464107142906029),(647,17047478490),(648,122609037009054),(649,1720444882952609847),(653,1541619128760588146333754964705284),(654,572019282465882160),(675,1085496718383431846),(685,136905372541081),(688,77380144857966262764544176),(692,1039908020416364322709259640882),(699,140202632241327),(726,16108069098),(727,25502253147),(756,14698586290),(759,67103500542409780936212632),(761,1085471976418779296),(769,14698578046),(774,999919528095088794),(775,1720507014756073599),(781,9445818463007429746864),(785,231453774987314),(799,136905372663977),(804,7139687983347417645198686195736580),(812,14093884491595489140783),(813,112161730027669),(814,1004406083547447455),(817,11437233557518980227103),(825,195719647043657),(826,140200014921894),(827,1769933346462285828),(828,12550856854),(829,1787947744971767812),(830,19932323896),(831,1247515789687308292),(832,14794631044877875544068),(833,12550840484),(834,1540282755714572313),(835,195720250826797),(836,202866204311632),(837,206716306530329),(838,130857454583847),(839,227055728476210),(840,25501851677),(842,3252489),(843,1153061708312854623),(844,7707630119709252583934787307225092),(845,14610163604140780027908),(846,990910679573217483),(847,14942204997467551956996),(848,130869245464505973024653331),(849,3468303168071438483481),(850,4685788276936268890137),(851,14610172612439680614406),(852,127243058301481241373081635),(853,4169446090902021226537),(854,208921840746604),(855,3514711),(856,3514715),(857,23958749244),(858,16175186121),(859,3252501),(861,1720444884228071486),(862,1630372891680661578),(863,119998506065966369440251928),(864,3318039),(867,69822948220969),(869,11437233557518980358191),(870,3547417),(871,3186971),(872,115463853646305335274045495),(874,188022595706905),(875,25501802541),(878,3318049),(879,3383643),(880,3416379),(881,1153025970023932053),(882,3186983),(884,3088681),(888,3449129),(889,210015244394575),(891,3186987),(892,508966137829752905),(893,1477224113386323976),(897,14020507383004687859802),(899,25501851693),(900,131405465313438),(901,3449141),(902,8892235963821471350937),(904,1153054008375845024),(905,14351918195407746891782),(907,7969898756287098986646),(910,905323042246467737),(913,100617259638807),(914,3416411),(915,136903493492905),(916,229254751731762),(917,15237262836703147900950),(918,3187007),(919,193137688850243785514731831302),(921,34156139324222143325405216),(922,3219787),(924,3252549),(925,22972247214597133918404612),(927,116558433542167),(928,3514697),(929,8560194570494699405465),(932,119859250438202),(933,3481929),(934,190221686366234),(936,3187019),(937,130857655943341),(939,960747860090075234451061276704),(940,479136349876861461947115259306474276438020),(941,71333560148283137287602345),(942,28110181947959307910905860),(944,188030649090118),(945,7379206587923457818631),(946,129207314727108),(948,16711753881),(949,16711852233),(951,59379936886864),(952,99517749067924),(957,3514721),(958,11363739314099469885459),(960,140750240325787),(961,508967238280904784),(962,3481957),(964,3383659),(965,3416427),(966,3481963),(967,3187055),(969,1387175209643450409),(975,119860995547231),(976,1080994768224878794),(978,572019282465882185),(979,1144046262451945581),(980,25502294093),(981,1044940129192788134),(982,508939197244416041),(985,1153024870512304281),(986,1080994768224952517),(990,7969952806079697199254),(991,7416352313389708656788),(993,9371806279240076607639),(994,8855509141296394911912),(998,14056842373115293614154),(999,3137905),(1000,981884784526180375),(1005,945885326617211867331729629209),(1006,25703571492),(1008,131957368897645),(1022,1076482920313839767),(1023,279798931323641768027426439172),(1024,229254751805490),(1025,14316384831183379365892),(1036,855784546461147305),(1038,999919528028291269),(1040,16107839691),(1042,918833841128571028),(1044,1711499812279124026),(1046,103366643867802),(1048,127555094257800),(1050,981897980142665818),(1052,837768498012176421),(1054,486442642000461874),(1056,102266796671027),(1058,562167573919715774491444159240730038108166),(1125,1121516718034165913),(1126,13490380969),(1127,130857723322565),(1128,544994384287301682),(1129,3121509),(1130,8892393620595224207441),(1131,14462598659850004201478),(1132,918838790138970266),(1133,193132550029958606017521565700),(1134,120410617798852),(1135,1720444884026351671),(1136,104466155479194),(1137,8892375578158967365768),(1138,15973810247),(1139,3137657),(1140,2809977),(1141,3383607),(1142,3088695),(1143,8781708636061336690855),(1144,129758144454826),(1145,1751918947952803844),(1146,188181697009966716149051817988),(1147,14499483139698522718212),(1148,1582216129875072045039775274549252),(1149,8781708629464334090410),(1150,2676410686603608572479297046264119934759845968),(1151,10805797016),(1152,11437260579666835947545),(1153,846779546229530778),(1154,188029843783702),(1155,208914793013293),(1156,3088741),(1157,115462278529093),(1158,1148554810352296158),(1159,127557174812830),(1160,12080996517),(1161,207272573304892),(1162,199018987479114),(1163,132506923385002),(1164,1630365194897940522),(1165,2711877),(1166,1148550408748474528),(1167,1058467423098216618),(1168,1387141124581662756),(1169,100617462005910),(1170,1071986469458534605),(1171,195720317820963),(1172,25502113852),(1173,180333329285137),(1174,15704367109),(1175,3023129),(1176,3088753),(1177,3383611),(1178,1333096279584350225),(1179,58830181072928),(1180,544968543952085028),(1181,3383679),(1182,4686017981958144327735),(1183,1071985917487956135),(1184,210015244214327),(1185,66524144902149),(1186,209463274078288),(1187,423388947876896821),(1188,27918278712),(1189,4464440851153048338457),(1190,104465887043734),(1191,210015244476478),(1192,140200283381914),(1193,17114800360),(1194,27985141820),(1195,3416445),(1196,25300918332),(1197,66526627987512),(1198,140754603090110),(1199,17181909161),(1200,193520221249568),(1201,990910679573217485),(1202,3481897),(1203,1711499812279844956),(1204,1724940787072729136),(1205,208914793062445),(1206,126951526156315762056364036),(1207,1153054008510062752),(1208,227057674731582),(1209,13135541006139197554724),(1210,227057674633295),(1211,69827109044280),(1212,945882304302586260768028016670),(1213,1720478423561011327),(1214,112162736890010),(1215,1585329197550215200),(1216,1414164371814653978),(1217,855787295844245658),(1218,210015244378174),(1219,136903694819497),(1220,1144016572014460980),(1221,25569468472),(1222,3449209),(1223,3514649),(1224,4464440851152175808532),(1225,27505239355246035083657239),(1226,3416421),(1227,188023132897350),(1228,11437553315291882373142),(1229,572023680512278584),(1230,3416373),(1231,3383639),(1232,1720568580225490976),(1233,3088737),(1234,210562785607712),(1235,13577312604387119833129),(1236,3449175),(1237,69827109437502),(1238,1540363028586692630),(1239,25636626494),(1240,210562785624134),(1241,1148521271623344282),(1242,130857454461097),(1243,2924855),(1244,1715941283325239351),(1245,6863008542919232012345),(1246,8892402629995650220201),(1247,3448953),(1248,69827109306430),(1249,8523817022),(1250,3407993),(1251,905323042515001497),(1252,1044930232648499336),(1253,1044934630963486856),(1254,66527702114372),(1255,12655038424156780027926),(1256,1873567271356948535),(1257,140754602934455),(1258,77380661380308926490812592),(1259,9445818460806728736944),(1260,1769969080590188548),(1261,8560212598637439729800),(1262,1044935730676441224),(1263,1117025214779031651),(1264,999920078253891738),(1265,37726237701609613682603340368872850858710633857028),(1266,145655974592827369775372087065332959723524),(1267,3121273),(1268,140203907596447),(1269,23958749276),(1270,62128984391748),(1271,72846562340426815028764842),(1272,102265051635863),(1273,25502244956),(1274,1747423596542001192),(1275,140202632265903),(1276,113813077983403),(1277,14315015698961427202052),(1278,130855374209193),(1279,140203907727543),(1280,193520355352608),(1281,1720444884228071518),(1282,105015844110507),(1283,25502916716),(1284,1062978718233215148),(1285,508967238280806460),(1286,986405430141468826),(1287,1657386792527667248),(1288,596757224049573870868114931865),(1289,111063963566259),(1290,23891632164),(1291,99517749035069),(1292,25502244924),(1293,3615985221895981555737),(1294,1657386792662171721),(1295,103366375415972),(1296,25636626542),(1297,210015244656747),(1298,231454446207012),(1299,62128984391716),(1300,486442641329111076),(1301,210563725279268),(1302,1585329197416144969),(1303,127556637868200),(1304,544994935116857380),(1305,13356196021),(1306,66528037584932),(1307,8121049124),(1308,52177918696914427649436388845980712978),(1309,72846451601415579159355579),(1310,1540282755110592537),(1312,1720444884227596335),(1313,208913383776309),(1314,810731503931039785),(1315,3449143),(1316,3137847),(1317,1585329197550370889),(1318,2891897),(1319,544997683627786313),(1320,99517077889177),(1321,69827109437534),(1322,130304276013204),(1323,140754602672239),(1324,140754603065407),(1325,855787295844262058),(1326,1067470223769706644),(1327,3121505),(1328,202317723713553),(1329,66527701991480),(1330,209465488818270),(1331,572017633064108124),(1332,572017632124567612),(1333,7969952806079697199240),(1334,1724940787072729168),(1335,8121098332),(1336,66528037535800),(1337,103366375415956),(1338,12685050021),(1339,121510733455532),(1341,132505044328614),(1342,208914793455708),(1343,1414164371814653994),(1344,14094360757),(1345,269893900405549592242462785540),(1346,11363464597822077575204),(1347,1085498367852232860),(1348,1603343596931948585),(1349,136903896236219),(1350,3481969),(1351,572019282264440905),(1353,614082642533976425750927908933),(1354,7010605020107404148885),(1355,207266465562718),(1356,140754603040990),(1357,13691756725),(1358,1153024870512328767),(1359,202317723713616),(1361,3547447),(1362,14056698238133592277017),(1363,103911969751096),(1364,28186492957),(1365,3449161),(1366,9445818464106941358256),(1367,16712081624),(1368,140204444573918),(1369,954863188641259577),(1370,3449113),(1371,188574767890526),(1372,3449189),(1373,140754603065503),(1374,14094393527),(1375,18611443550921692742165749514184556548),(1376,117572721930475793989894150),(1377,17114734814),(1379,8043757814362546061384),(1381,140754200436905),(1383,17114734767),(1384,12986931216838931570757),(1386,100617260621977),(1387,954862638751613080),(1388,1157529020365422758),(1389,4259921471595009711509078536024762669326188548),(1390,38387564232380472663433271),(1391,210015244214303),(1392,210015244181535),(1393,7707595447412743662510125931872260),(1394,11585127268431583174682),(1395,104465887019177),(1396,58487938588842074040215266024526757892),(1397,3187015),(1398,66527701729336),(1399,14631469149),(1401,231454378967090),(1402,3121521),(1403,208914793455676),(1404,508967238280642608),(1406,128657088454765),(1407,104466155495593),(1408,14631469139),(1409,129206173687978),(1410,1607854893543809118),(1411,27985322044),(1412,1058461375046140100),(1413,25502916721),(1414,116560313516069),(1415,188025011920966),(1416,193528073011232),(1417,11437733457627709849622),(1418,972894631594852509),(1419,8523817070),(1420,129207516233947),(1421,140203504943294),(1422,572016532612694076),(1423,93701122785877303921459262),(1424,15570919582),(1425,1896077572711030825),(1426,193522569969696),(1427,202317723410480),(1428,8043753310768959422660),(1429,63478344985927295086000614549741420548),(1430,12818833529),(1431,208913383727133),(1432,25501802525),(1433,846776247292067988),(1434,1745074),(1436,12987363615186629656656),(1437,16108044397),(1438,195720318378052),(1439,1603421121025130564),(1440,122608030023835),(1441,115461271264297046370148446),(1442,139653681234029),(1443,128657491050589),(1444,986403780269818014),(1445,122609641054404),(1446,132507124703430),(1447,1071985917487956142),(1449,17114718366),(1450,122606352302232),(1451,139652607492189),(1452,89464975092337560468619289),(1453,128655075156022),(1454,819747501359702073),(1455,1540282754305286169),(1456,117110136520861),(1457,1071984268153381022),(1458,8560293671679284551816),(1459,136354072559709),(1460,11437260581316170539046),(1461,17047437407),(1462,819754099503210553),(1463,13288988843),(1464,188022797328406),(1465,202317723467824),(1466,24696987665),(1467,14631469151),(1468,119858847801396),(1469,188180185373013794954013704196),(1470,210563054059570),(1471,1270046982970499095),(1472,23623090193),(1473,180325209153544),(1474,140754200207561),(1475,27985281115),(1476,132506923630758),(1477,140754200207513),(1478,12765570287405265018909),(1479,93696436758871651297673241),(1480,17181909233),(1482,21103076649220553042591711637287256068),(1483,13577375657530682105897),(1484,114912656949447),(1485,11437553315291949621270),(1486,207264250822736),(1487,1080992566852010065),(1488,732949361370965355011336642568),(1489,11363464596172608577555),(1490,193520355352649),(1491,118479416146543790858043398),(1492,14647124667723489001476),(1493,100063678734341),(1494,107898658781172032686293012),(1495,195720318181412),(1496,14093884491596361588791),(1497,132506923630790),(1498,1603340845535633449),(1499,195726291075108),(1500,1585329197550215197),(1501,202317723713613),(1502,12101424440460393652249),(1503,1144050659021930590),(1505,7139640941020871595131666516082692),(1506,12986931206393436872736),(1507,1720568580225597519),(1508,1121496923871936648),(1509,7707630109734470919033465816006660),(1511,136355146301539),(1512,1333096278779002897),(1513,188023938105423),(1514,12212095882857438904326),(1515,9372026982009962094644),(1516,11437233557518980341782),(1517,1927017100693637863179502787624964),(1518,13577312605488510918749),(1519,8781650093665636950214),(1520,193520221020191),(1522,178125917454405),(1523,11363640238757300838436),(1524,15532644931812305838116),(1525,188022796804115),(1526,34156213174257078814285865),(1527,1062978719374065836),(1528,188022796754963),(1529,8633932013241554550938),(1530,1143997876691984407),(1531,15906717853),(1532,153935386189829),(1533,959370086871089305),(1534,990912328840634522),(1535,193524851785820),(1536,1585336893124976672),(1537,140203907596478),(1538,1080993117883719884),(1539,140754603040958),(1540,28186607676),(1541,1751954682080706564),(1542,1004406083547381919),(1543,4464598508477295796265),(1544,7379517383580169338937),(1545,1585317651738239001),(1546,129758144192687),(1547,115463853326510728799469615),(1548,131407411527838),(1549,71637525696216612669448346),(1550,8121057340),(1551,544994932499611701),(1552,1071961176664260777),(1553,103915862737067),(1554,210015244656719),(1555,16040943774),(1557,855786745685754026),(1558,66527030820914),(1560,140204444598462),(1561,9187437915495692705928),(1562,990912328840544404),(1563,544980639586648086),(1564,13825990839),(1566,1711563576638349353),(1567,115463853326510728799469599),(1568,207268747133008),(1569,1071965575180566696),(1570,1630372891680661546),(1572,16711876777),(1573,1540300897052647497),(1574,1148548761762881719),(1577,129208186953897),(1578,8707921669664318046415),(1579,572019282264277054),(1580,22951976982),(1581,188025011920918),(1582,115461271048122061541998702),(1583,98967321829435),(1584,1720444882751307807),(1585,208913316675613),(1586,132507124555945),(1587,10403119255),(1588,115462278553796),(1589,1387139475112747028),(1590,12550856873),(1591,1148518521434792089),(1592,193522570068048),(1593,7969952822025031942296),(1594,140203504746662),(1595,193520355352645),(1596,227057674444855),(1597,69827109019703),(1598,102266259726501),(1601,66527634800690),(1602,210015244632155),(1603,1032474636417778668382061895696),(1604,995399983804268701),(1605,405366852450582597),(1608,14351828114618972332050),(1609,23891640325),(1610,1067481218483060905),(1611,71939831082206804470775980),(1612,17114800297),(1615,1148554810352058526),(1618,846776247359185044),(1619,1878060973500547109),(1621,113261980041366),(1622,9445818464107210014889),(1623,107605761446326966176481300),(1624,15973810379),(1625,990912328840552602),(1626,14094393525),(1627,7969813182946242404488),(1628,15570878503),(1629,14094136730561775919198),(1630,14295720119),(1631,132502493905032),(1632,572011034853228594),(1633,118477608298068373619736582),(1634,29621708125840470060711961),(1635,208914457780301),(1636,3113037),(1637,66527030706212),(1638,1585318752055189529),(1639,12215083159),(1640,1071985918763294925),(1641,1711570176124502061),(1642,1720444884227645487),(1643,1794226),(1644,1540282755110658079),(1645,14094852773211955413023),(1646,842271547012087957),(1647,8560099994902725992584),(1649,195720250826793),(1650,115465550999020521906536510),(1651,1711563583618695275),(1652,104465887043750),(1653,572019282331656265),(1654,136905372639385),(1655,139654083772511),(1656,128655343591482),(1657,1080992569067528389),(1659,229260322553963),(1660,112162468438180),(1662,102265185853589),(1663,918837140468826260),(1664,1693493114512064568),(1665,122608030015637),(1666,14020606488585172320348),(1667,9150666052577906958504),(1668,1062978718233223341),(1669,208923317321788),(1670,209464213725252),(1671,15385584476999713144939),(1673,8191345281055881379998),(1674,130857655902378),(1675,153941828894725),(1676,1058466873409659034),(1677,11476992165),(1679,100617462022292),(1680,9372062984418702459000),(1681,837753097467387927),(1682,1144028117624897718),(1683,9371765743541136859193),(1684,13135135721761327120452),(1685,100617461989524),(1686,131406606360750),(1687,1144016572014461054),(1688,72846488485888830205403332),(1689,954865387798782015),(1690,17114800344),(1691,195719647174733),(1692,1080992565644075062),(1693,130855172759721),(1694,8117553796212875280533),(1695,112162334195860),(1697,69827109437496),(1698,1414162722144469018),(1699,23623073809),(1700,140750106263615),(1701,846776247694762153),(1702,130857656082605),(1703,140201021530281),(1705,7969898756286897660052),(1708,129758144315567),(1709,1116992771199557683),(1710,115461271030077425455972411),(1711,1657386792662163504),(1712,990912328102043799),(1713,139654620708959),(1714,117279824370417759823200260),(1715,8855274923878597517424),(1716,927842140230459543),(1717,8117553791813754970268),(1718,104465887019183),(1719,7181082669),(1720,15705210979),(1722,117110539198617),(1723,14966972582),(1724,4685981960860928294960),(1725,74962034712087604405026876),(1726,1148550411970019503),(1727,129758144463067),(1728,8670956115124821647538),(1729,1004402784140066974),(1730,815246651652620424),(1731,2974053),(1732,9372026984762365960366),(1733,855787294904623264),(1734,71335220530913798463791306),(1736,8117526774615043907737),(1737,99517749010589),(1740,6862999526923884249145),(1741,66498890031626628566835352),(1742,1062978719374074029),(1743,92362533806097),(1744,103372529342778942411227218),(1749,972882533544042632),(1750,14056842353321668034585),(1751,140203706269879),(1752,1071985918628978861),(1753,56217854791930927072509980),(1755,17114448063),(1756,11437229051169969848345),(1757,9150395774467387613225),(1758,1144030866068389951),(1759,131957301944492),(1760,71335220530913799000727762),(1761,767599597861852779397077336086),(1762,14462675238636929286150),(1764,67103537305263849730162838),(1765,1062978718233215141),(1766,1751945887061426180),(1768,1486237360290619461),(1769,1715933586744115273),(1770,12619041164980665245718),(1771,130857656082602),(1772,136355146301549),(1774,1058467972921122975),(1775,1585318752055173145),(1776,104466155495590),(1777,16712081577),(1778,130306356609221),(1779,3023159),(1780,15705210989),(1781,208922914488380),(1782,128654940938292),(1783,13825990843),(1784,579387977797812130688010534940),(1785,131957301805213),(1786,16108069021),(1787,140754602934459),(1788,8560190066895072034968),(1789,8191345281054136459435),(1790,15906275493),(1791,8707854115119413436612),(1792,7010609527555859292335),(1795,1080992567657488495),(1796,127556839194792),(1798,115462614106308),(1799,8855491107653075984456),(1800,1085498367852109997),(1801,900812289283104805),(1802,15571083471),(1804,855787295105867929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474167 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc1c4835f0ce1 0x16d447e82a7039e 0x284c23f85430a92 0x20c425489db18d2) (w 0xf5420d84510672 0x271c02580270ab2 0x1efc1eb80e90e3a 0x156441880d913b6)) (q (w 0x1c744e3804b004e 0x271c025839f0762 0xec450840d98e3a 0x36638e855901b2) (w 0x36413881a10e85 0x129405580ee81d3 0x88c6c58dab02ce 0x1ac0bc80e9008a))) (q (q (w 0x20c406c82710e86 0x9ac0d040ab804e 0x1102074c1e103be 0x1a94426433982d2) (w 0xf5e44f888310e6 0xa243b880a31161 0x18f40e98ad88d4b 0x2fec5c584a700be)) (q (w 0x17e35288b10512 0x2fd226cc4d91bbd 0x166c5f446a5894e 0x374c2d7471d832a) (w 0x352c025474389ae 0x23f62c988b68f7f 0x30224e3c4450671 0xa444449db97d2)))) (q (q (q (w 0x284627b84ed1122 0x28fe41980291085 0x285253cc43f043d 0x2b5a548c6311212) (w 0x16444d34aa18512 0x2aac5c188da8b23 0x2b162a78bb2934f 0x2ada564c55512a5)) (q (w 0x151a55bcc5b0a02 0x116429045478aa6 0x165c3214acd978e 0x1664192864495a7) (w 0x2bee2c688a495e3 0x12da59bc59b0b5d 0x135c3c14b5188ea 0x155c00a4b9388be))) (q (q (w 0x194c11f86569767 0x6403e88049783 0x15ac25a4019802e 0x18744ab87250c86) (w 0xeec2c4456b89ae 0xa6409281c2900b 0x4960c7800918d6 0x253a0e1ca771b21)) (q (w 0x316a4d8c5011362 0x2ba21b5c94f06d6 0x13c45708bcd9782 0x2fd6052804a97c7) (w 0x302669e8cdd099d 0x110462a841f1809 0x30161c684c90852 0x6da614c21504e5))))) (q (q (q (q (w 0x1a46bb8e150aa6 0x2d361d98b4c985f 0x11146bb88ef122d 0x17543368a9900ee) (w 0x341426b870280ef 0x175403547039676 0x154c5c445d78bae 0x42c26748ef8366)) (q (w 0x185420785809877 0x32fa207c5cb0b52 0x151c21e846b078e 0x172c2a98615081e) (w 0x188439543c784e2 0x2dc3198c370f5e 0x11ac055885b05b6 0x68c2a183a9087a))) (q (q (w 0x172c4648615078e 0x9c420788ef1122 0x29dc45a43c78aa6 0x22f403583911876) (w 0x18ac3d889570b5e 0x30bc51d812a887b 0x16bc45e847f087a 0x150c31587b112ae)) (q (w 0x23bc2e588c9077a 0x16ac012858b0aa6 0x262c2d7412b878e 0x22d423d84ce877b) (w 0x16bc45e864309a6 0xc4c19d8b1e887b 0x15f40c880ab13de 0x22f4086843d13ae)))) (q (q (q (w 0x1ebc4ab88eb0b5e 0x942c588ef0f62 0x9c430c85a9065e 0x232431585530b96) (w 0x1c4221ec3c70256 0x349c42d817b1536 0x5ca2a3c89105b6 0xe0418581771a4a)) (q (w 0xc6445a82710e22 0x16c32288bd1102 0x34043d889570b5e 0x9421e889f0a8e) (w 0x4ac1e3858b0b52 0x4ae46485cb11de 0x12320b9c4af091d 0x16cc20f817788fa))) (q (q (w 0xf1e2a98a551b7e 0x34fc2d985cb192d 0x314c52e843d94aa 0x77a1e3c3c708fa) (w 0xe5c63485410056 0x18940248415192e 0xac4e4454798a6 0x1cae20f83a10096)) (q (w 0x31a44e4c5790a85 0x9ac0f1802b0762 0x28c39585470096 0xf1c1528625014a) (w 0x275e31282628a8f 0x27be1c4815d0269 0x14fc3b284e713ad 0x28c025802b1b0a)))))) (q (q (q (q (q (w 0x155c2ac83c7014a 0x275a29fc5530b5a 0x155c2ac853f0842 0x28c0158d848a7f) (w 0x32543da83c70a7a 0x156420f85530b5a 0x18044f743c78a7e 0xec463485431642)) (q (w 0x12c05188e30056 0x2fdc3128a9b104a 0xf1c2a385ad04e2 0x28c1528df88a7f) (w 0x10542108c69091a 0x18942d682710a7e 0x1caa29fc3c70a8e 0x2fdc41280a3054a))) (q (q (w 0xf1c2a3853f083e 0x2d8454d87be878f 0xf1e1e38b348a7f 0x231c4558b570df1) (w 0x30e4117454796d6 0x154c13881dc8c03 0x22dc0a588b88e57 0x1efe23a89b08297)) (q (w 0x27024d8c5b71189 0xb6c42b49d78676 0x34cc32b49ef911a 0xb6c4484a3b9276) (w 0x112c2f54a5d90b6 0x38640354b1f8a8a 0x76a0eac1b103aa 0x6d2617c37f01ce)))) (q (q (q (w 0x16242da81b595de 0x30ee1458d6b140a 0x2814125835300d5 0x36461d82aa940b) (w 0x2c0c0354c3b86fe 0x74c2a64c47940a 0x35840da4c4f8a86 0x112c07785b500d6)) (q (w 0x7640e781d70a8a 0x3642c58c3b04ce 0xac452a8dbf078e 0x3be6fa8825082a) (w 0xe0433884411635 0x1ac623826706fa 0x177c64b82aa83af 0x105452a81d700d2))) (q (q (w 0x3bc0bc8df5104a 0x75e1a9830e81df 0x3641528cd70369 0x295650982a883b3) (w 0x162c2da857903b2 0x3bc1e380d91bca 0x2254282862a83b3 0x1fbc45888b3115a)) (q (w 0xd7c45a882f1016 0x754035876506a6 0x150c2a685570362 0xf1c06c8de503b2) (w 0x313c1fa8a5483ab 0x3646f281d50bbe 0x841dd41d5878e 0xe441e385890ea6))))) (q (q (q (q (w 0x840fc41d983aa 0x1d4c5028c2f04ce 0x3bc1e381d90b12 0x7660ea83b50722) (w 0x36fc2148b6b177d 0x774075826b0c7a 0x14ec2a0806b03be 0x7642da85dd0bc2)) (q (w 0xe441c980ef078e 0x189a075c1d5076a 0x3bc1c980eb054a 0x307445940eb83aa) (w 0x3ac1e3858b0632 0x7566b58cd681df 0x151c3228a3b0f81 0xdcc11781d516d6))) (q (q (w 0x3bc2ab86390cd6 0x2a6c01f832b082a 0x3646fa80eb0632 0x3682075c3c70b16) (w 0xea42a185b514d2 0x19143e389a9092e 0x19ac5778b6b1602 0x18e41b9822f0632)) (q (w 0xcac20a81d50aae 0x162c19b8a9b007e 0x2a2077c0eb078e 0xdf41e3843d1be6) (w 0x13c44dc41d581d6 0x11c05482aa83b3 0x77e63484ac83bb 0x75420f81dd0c4a)))) (q (q (q (w 0x3bc2ab863d078e 0xe444e440eb81d6 0x3ae2ab80eb01df 0x31d20eacc5d118d) (w 0x6720eec5dd100a 0x16dc42a4267844a 0x1f342d7437d90b6 0x5f229dc4d7087b)) (q (w 0xbcc03c417d9b26 0x2b8a2a0c8b5115a 0x13c4533457989fa 0x160c22385868f9b) (w 0xc561458314900b 0x1aa4dcc52b0355 0x2722e7c5cf0ba2 0x27606e80df00fe))) (q (q (w 0x16bc2e8ca5f1459 0x28ee45e8b571393 0x29561708de31191 0x1cac0158a751c31) (w 0x154c13880e906b2 0xec42a285d70366 0x29d62a981b30a92 0xa243d5c7ab045d)) (q (w 0x29d60d9855314ea 0x2b8e224816900d5 0xe0c1c4824504e5 0xa2c1c68a08848b) (w 0x30be2268440977f 0x2dc16b89cf1479 0x13dc0148880939f 0x3f417c4b7996f2))))))) (q (q (q (q (q (q (w 0x2bce57988689877 0xd3c437801510c1 0x38041394c4786b6 0x8541874273851a) (w 0x2184146837f04e6 0x191c521816f0632 0x1f1c3bb84d70a42 0x13b442e8c47137e)) (q (w 0x341c70a427390ce 0x29bc269821f10ca 0x2b54035847f11ba 0xa3443586291ada) (w 0xa462380b510c2 0x2174170884704e6 0x268c4bf421f96da 0x5bc49b42738c56))) (q (q (w 0x3604137886906fe 0x134c43784f70096 0xa34416810d043e 0xa405a8861069e) (w 0x138c432493796da 0xcba49bc9371347 0x2d443089371346 0x26a405f49378052)) (q (w 0x1740ba84371552 0xd2c39886c10dba 0x28844d78bc10292 0x164c43440bf89ee) (w 0x113418285850d83 0x132426784290a2a 0x1b762c5847b0052 0x1b7636e83f10d81)))) (q (q (q (w 0x268e30a83790c21 0xcbc43286dd1839 0xa405a88610632 0x35b40fd46dd926e) (w 0xa3410d8025188f 0x29e430a421b869e 0x175c23f8b490262 0x35b4623826f00d6)) (q (w 0x434087821b1afe 0x24dc36e882d061e 0x21841a7828d043e 0x86e0148b6d016a) (w 0x219c33c80ad0405 0x12da10fcb6d0436 0x26a436f8c591326 0xc6c52187c70f82))) (q (q (w 0xc6e23a84ed09ae 0x86c433821f10c2 0x86e42e82e105aa 0x1b210fca250f39) (w 0xea434646dd8cd6 0xcf623a833c926f 0x3724c9c4751179 0xf844f24a25956a)) (q (w 0x178c2f2806a93cb 0x17ac0328b208bc7 0x2b72223ccb1088e 0x22d417988871c0e) (w 0x179657e88951162 0x111a521c529144d 0x20740ef44478052 0x155c223847f1892))))) (q (q (q (q (w 0xec425641df846a 0x31240ef8e1504a2 0x77e2ab8029046a 0x2f244ee821d0341) (w 0x17962f288b084a3 0x19403385eb136a 0x6cc11385488bd7 0x17ac22585150aae)) (q (w 0xa416185e50366 0x77c3b48de30aae 0x89e2538c4883bf 0x11ec268838d18e5) (w 0x9462ab82508587 0x152a28aca151185 0x379c03e45e58bae 0x22443528a0f05a6))) (q (q (w 0x231c42d88811156 0x1a6432945eb8946 0x204441d88bf19de 0xf345708a0f103b) (w 0x291c4ab8a8d0faa 0x2bc38cc7150e32 0x360148277001a 0x222c4428ceb1119)) (q (w 0x215c27b8d78815f 0x18a4057800d10aa 0x21d2006cb3b0946 0x26d643e8bd70f4a) (w 0x21544278ceb10ad 0x2be25180af05a6 0x17ac25189b5001a 0x378c12b80291676)))) (q (q (q (w 0x89c01580e90346 0x77c62485570946 0x280c5ee8642801b 0x265449d87c90f36) (w 0x16dc50a877f0f0a 0x1c6426f88f48bd7 0x1f42df86431662 0x13dc05b87a51b5a)) (q (w 0x1fcc42a888b015e 0x2be2f584a3106e 0xf3645287dd0799 0x285435189950085) (w 0x215c677888d05a6 0x128c1e680af117e 0xa459d84a3136a 0x28544db807c8087))) (q (q (w 0x220444886a505a6 0x80402188c310b6 0x340f181890342 0x68c6f181b90052) (w 0x128c113802b01d2 0x6cc2ab81df1892 0x128c015855701d2 0x360ef82271892)) (q (w 0x10e4ee8375045d 0xaa415884471811 0xde453b8b1f039e 0x2be23d802904d6) (w 0x12c46e846f1bfd 0x29dc23d80a50906 0x13246c48c4e8343 0x111c0d08c350716)))))) (q (q (q (q (q (w 0x66c53b847b0052 0x73e35985388343 0x20c405781a103c5 0x3411a86390b5a) (w 0x89c62484a30056 0x1d62006c1df0aae 0xf746b540af8756 0x27cc2b7828b09a6)) (q (w 0x1e2c4ab859319ee 0x32cc1d2865a8343 0x11ec53b84870912 0x13cc23c8b8c83bf) (w 0x1c4c479803d045a 0x8b639b873d0dee 0xdfa1bcc16b121d 0xd541c143cd866e))) (q (q (w 0x11be02088b0888f 0x28a223ccce310d5 0x14a42f5c277032a 0x1642e2465b88ea) (w 0x27ec56d878f0d67 0x338c36b8a211782 0x255c3bb87d51552 0x1fd43af89a9132a)) (q (w 0x1aca38cc83b1022 0x1d8424346b380ae 0x148429284d30772 0x11cc55e47618732) (w 0x5040a280c70936 0x3240b7817501ea 0x312c0928dcc8fbb 0xd2c2e2827705a2)))) (q (q (q (w 0x28844d78bc10d66 0x1f743b087731276 0x23dc396878f0db2 0x338c36b8b3113f6) (w 0x1fd44ca8957133a 0xa446b3883b1022 0xe6c38c802d002a 0x21ac253876b114e)) (q (w 0x32423788c7044e 0x1c2c3e3881c8fbb 0x5a414e89ad1bba 0xb4404880ad018e) (w 0x3dc07a82b304ee 0x1d840b78149017e 0x1c643ee87750fa6 0x20ec40887f50736))) (q (q (w 0xa446b38cef0192 0xb423788c7002a 0x21ac0ca876b114e 0x223205fc4a7044e) (w 0x188455e8535175a 0x2b424d84730c3a 0x33bc07b80f50122 0x33ca239c19508de)) (q (w 0x22e423d8487180a 0x146a3b0c4d309ae 0x187429589fb086a 0x2cc432389af1782) (w 0x24ec29a8c3d0dae 0x1dcc55c89a912ae 0x10d60ca87770eea 0x148438c816f08e5))))) (q (q (q (q (w 0x33bc46380c9174a 0x2afc510447388de 0x338c61e86d71662 0x255c49d805700b2) (w 0x1dd43b984351572 0x2fc3b084730eee 0x33bc41d88110fea 0xa446b3886b0c7a)) (q (w 0x229c016846f118e 0x22c425382270ed6 0xb402f8c32817f 0x22c443e8769044e) (w 0x135c3e6405f817e 0x10d6253863c817f 0x30ca237c0a31a55 0xa445c4473805a))) (q (q (w 0x14841908b7a8e33 0x2aa432383c909aa 0x26344ab899f0ef6 0x11d43d887af0f72) (w 0x21f23b0c4d709da 0x226c117831b8636 0x3244468c6d06b6 0x23123e6c0291172)) (q (w 0x1b3c4b647dd8c56 0x26b4290821316fe 0x1dec2d78647096e 0x1d844ab8725133e) (w 0x1ec43d787b9131a 0x13b426b87cd0fba 0x1fd401488b908ea 0x229c02f80c91076)))) (q (q (q (w 0x48409485208f9b 0x267c4828d3a8fbb 0x18ac52987af0b6a 0x2d2240ec0ad118a) (w 0x32ec6b348dd8182 0x16d416249058cf2 0x24140568a53093e 0x18ac3d7893b133e)) (q (w 0xb1627b805f118a 0x19e4150831b1135 0xa445c89ad015a 0xb143d788c7133e) (w 0x17c46280c90c56 0x11d464142c5911a 0x7763a981dc8637 0x1c66276871919dd))) (q (q (w 0x93e03585df049d 0x9661a1825912d1 0x93a487c0ad0e2d 0x2dbc581496998a6) (w 0x72406682bc935b 0x33652386f105ae 0x16024dac05f10ad 0x11ec0e149b78bba)) (q (w 0x3ae11a80ea8387 0x2e3a53cc6251811 0x17740ee4abf84fe 0x237623f88dc83bb) (w 0x19da031c4f700c5 0x2bf64ec8533031e 0x148258fc4fd1999 0x5d2590c4fd0292)))))))) (q (q (q (q (q (q (q (w 0x2cdc44d4b498292 0x2e3e1ad838096df 0x10e621c82330e25 0x2cda5d6c93b15c1) (w 0x1b543af8bc992ae 0xea40d183d697bb 0x193c2da85430a8a 0x127c48380ae87af)) (q (w 0x26a44ab877b17b2 0x1f543e987d9148e 0x210416983d71442 0x1fac413880710e6) (w 0x220c69184f7109a 0xf5e2148440815f 0x302658c83f91c2a 0xf5a619c58f19d5))) (q (q (w 0xf5e58c83f907a6 0x11ec2698c331132 0x224c44a84d7112e 0x311c3b58894988f) (w 0x1d260148748988f 0x1d263a48c47113d 0x226a623c4a7014d 0x1d263a48c51846a)) (q (w 0x2fec016837b14d5 0xa2411384a71716 0x1dec6384a6b8ed6 0x1d244148c558f96) (w 0x227c449889b08be 0xa45ee889698bb 0x220c11a889b18ba 0x31ae426876b047a)))) (q (q (q (w 0x89c638c76908e5 0x31ae11e8c6b18e7 0x227c27b8dd31051 0x1dac44d88930082) (w 0x46a414c74919da 0x14a462e88990cd6 0x17b43a4876b144e 0x151208dcc6b1072)) (q (w 0x1e0c44985b50aaa 0x68c4fd84030736 0xa7404a80cd1816 0x2ae438585390a66) (w 0xdc3e38325064e 0x1fac41388070c86 0x21cc16e859b0e92 0x2104414884d18d6))) (q (q (w 0x218441c811b1106 0x6cc05740cd98d6 0x227c449802b01d2 0x3342ab8c990ed6) (w 0x2254628882918d6 0x3360a88656815f 0x185208dc43716bd 0x1d262a982710322)) (q (w 0xeee5c4850d0775 0x143616a8277187d 0x44a403c4eb1631 0x13c445d482982c2) (w 0x263449d862f0cae 0x1b241cc7c70f82 0x1842036c66d0ba6 0x2b0a420c55108ce))))) (q (q (q (q (w 0x19b42e98611087e 0x9fc16c88d0887f 0x31462c9885491a3 0x376462ec2351675) (w 0x314436082e318d7 0x32061448caa98ff 0x37a2641c5931149 0xb7c6ec866f1716)) (q (w 0x31fc59d86c11bda 0x14262848cda991b 0xe04070826f1665 0x2fec6f440e18706) (w 0x31fc144837304df 0x376416c8b5b191a 0x9ba1b9c6c118ba 0xdc42b0426f8512))) (q (q (w 0x30e41b9826f1536 0x2d6c1448ad50bae 0x1b0462e8dd905b2 0x162c59d8c8d18fe) (w 0x134c6c688fc84df 0x255c4cf864718b6 0x162c31587b10f5e 0xdc44ae8b4486e3)) (q (w 0xc6454d846507ce 0xed42a180ad01c2 0x35b403585d7129a 0x9bc59d828915aa) (w 0xb645ad8c7f191a 0x3863608c5d1bb2 0x316c47e813111b9 0x18ac5a287af133e)))) (q (q (q (w 0xed42a180e10cda 0x25346b680ad00d6 0xa2456a85d704de 0x31746ec82d916b6) (w 0x162c63f86c1191a 0x169c6f840e19676 0x1fcc132426f8b26 0x2cec2f685930b4e)) (q (w 0x24ec3298bc1131a 0x2d22132c62f0f5e 0x1a045c186db019e 0xeac3f9849f0b4e) (w 0x138413285c11342 0x194c4cf87b70e96 0x1dec5c087af1276 0x13dc317840d0f72))) (q (q (w 0x33c5e38264819f 0x1ee449d877b1702 0x33e27b862f0f5e 0x1852132ca4d178d) (w 0x26fc554437184e2 0x29345d28be104de 0x13dc32b8bc104ca 0x175c30a426591ce)) (q (w 0x1ac134861286e7 0x29244a043e78bae 0x9ba309cabf0ac3 0x2aa45e085210292) (w 0x1ee44c6893b0ef6 0x135c278862b0f5e 0x119c1ba861491bb 0x8d46ec43759082)))))) (q (q (q (q (q (w 0x13dc54b862f1083 0x150c2da85d3168a 0x23340708b3b0aa2 0x2d324dfcc830762) (w 0x2c5c6ec4a498baa 0x2cec2e98b450b6a 0x9ba54bcb3b046a 0x27fc59d4b179782)) (q (w 0x110c26449ff952e 0x6541184b4d8892 0x31740678dd897c3 0x27fc5a28c6501c2) (w 0x27fe59d89bf152e 0x3842a880cf1905 0x4f2067cb3b0aa6 0x2e743164a97901e))) (q (q (w 0x13ac22884d7173b 0xa46018d7d11fa 0x2cec2a980e10b16 0x33e0678b4498bb) (w 0x164c54b4c5d98ba 0x17b427e826f005e 0x261432b85a51676 0xc8c2b48a9698cb)) (q (w 0x9fc61f826f005e 0x24ec475898519e2 0x2d1431687af131a 0x317419d835106ba) (w 0x2d6c2d285ed0456 0x2cec2a980e113fe 0x54c00584b88457 0x190419181850172)))) (q (q (q (w 0xbe417f8b690576 0x1ebc370872511d6 0x3fc02c827f0f62 0xdbc01488fd0c5a) (w 0xcec5ad85a50282 0x2e2d387f319e2 0x10946f883231875 0xa41af88fd00d6)) (q (w 0x2e62d3833b0b4a 0x69c05c813d1689 0x203c41b800b16d2 0x17b4678827f0b26) (w 0x1ec437089ff16b6 0x18b43d788eb1276 0x154c36080e10456 0x37a2005c33b1676))) (q (q (w 0x7c62880b99aea 0x8cc13b81cb1bda 0x54e6418c17034e 0x15a64ff8ae116b5) (w 0x17b441b8153152d 0x1edc4b289ff16b6 0xcec2b4865511d6 0x24ec005806d168a)) (q (w 0x3842a8862d0f5e 0x164c59d85530d82 0x16945708b168017 0x1a14496876082a7) (w 0x2d140368cf10ad3 0x27fc5ad8aa902a6 0x1ebc4cf893b131a 0x23f426b8d47084a))))) (q (q (q (q (w 0x320c31687b90ef6 0x2cec2a980e10aa2 0x13c46018b448ec3 0x2cec3b0892d89d6) (w 0x2cea3b0c8fd0016 0x2e47e800b125a 0x159c1f2880f17a9 0x256c08e84b90866)) (q (w 0x21122b3c02f09ba 0x9dc09286411752 0x37a46ba8ded1af6 0x31443f985a70d36) (w 0x14402a87db0b82 0x144c678856704de 0x16942f68bc11336 0x267431489ff16b6))) (q (q (w 0x1edc3a587b10e4a 0x320c31687af1276 0x154c36080e10aa2 0x1ac0a088fd1676) (w 0x156005822b0ec2 0x1b46788b810ad1 0x23f40058055168a 0x1ebc4cf89ff16b6)) (q (w 0x320c31687b90ef6 0x2cec2a980e10aa2 0x15608788e08017 0x2e0058029019d) (w 0x37ec30a84190095 0x1ac220826903e6 0x239c2708152819f 0x7ce5a284f704ca)))) (q (q (q (w 0x29ec2338371036d 0x1a421281f31906 0x2384187810d019e 0x27fc5ad828b0656) (w 0x162c59d800b0bae 0x169c56d40cf8052 0x2e04137843716be 0x1dec5548bc10032)) (q (w 0x24ec475899f175a 0x18bc3d787b9131a 0x169427b8d431286 0x37b45ad82d5168a) (w 0xa44ff80cf0033 0x7cc1ba8c82819f 0x33c1a8806b084a 0x2c2eb89ff16b6))) (q (q (w 0x33e014858b1676 0x7ce5a28c7b16b5 0x1ebc4758c1718c9 0x33c413f83410c5e) (w 0x33c2115c9ff16b6 0x27fc01480cf03e6 0x18542288078819f 0x2cec2c580e104e2)) (q (w 0x144c3ec877b127a 0x33c47e85d709e2 0x27fc5ad8b3b0016 0x19b421f83e683e7) (w 0x314405c8dec84cb 0x263431782db05aa 0x185422880790eee 0x23f44ff8b5b04d2))))))) (q (q (q (q (q (q (w 0x2d140f98cf1019e 0x175c2c5800b04ca 0x109446e40b99676 0x9945a280b900d6) (w 0x2cec2c580cf11fa 0x54a05cc00b0b4a 0x24ec3bd8aa9178e 0x135c3d787b9131a)) (q (w 0x2d6c31580cf89e2 0x11fc214415393fe 0x2ac0c8846b0832 0xb6c1388c510c2a) (w 0x2d6c59d858b01c2 0x2e4033800b13fe 0xd4c02a801883e7 0x18bc3d7893b0456))) (q (q (w 0x193c05c89ff03e6 0x2e7200cc15311fa 0x13ac26b80e108a2 0x27a447e8cad0c22) (w 0x645a280290cda 0x2e40058b3b0b16 0x9bc5988dec8017 0x13ec19d834700aa)) (q (w 0x237c329865519e2 0x33c4ab893b11fa 0x5042d287b10f5e 0x2e44ff8b5b0c56) (w 0x2c2e98b450b6a 0x2e59d88411676 0x324200cc4dd165d 0x51404389fb05da)))) (q (q (q (w 0x14846a38729096e 0x1c9423a849b0fba 0x267c3bd86470426 0x1ec43d787b912ae) (w 0x3782043c4ed09ae 0x15b441e40b9869e 0x33e26b84750a76 0x1f1c3ea8ae10d31)) (q (w 0x7ce62f80ae82a7 0xc6418f830f015d 0x99626b828e8457 0x9be4c887231295) (w 0x2dc1d48cb91331 0x16f4281899a851f 0xdc62f48a8a85db 0x20604d80090101))) (q (q (w 0x17fc104823311e9 0x2c59e42098bea 0xf9e312848686eb 0x231c596881d0599) (w 0x17c46281b30f9a 0xf92162c2b3058a 0x1fd45e6443f9236 0x2c7c2788a4b1022)) (q (w 0x1f5432386430426 0x335a2b3c7770f8e 0x11ec1eb4569851a 0xd9c6778a6887af) (w 0x2cd46a682890b6a 0x134c53b8029118e 0x2af21b3c56907ae 0x27ac50a43d788f6))))) (q (q (q (q (w 0x2ce22b4cb3b117e 0x1a0c11481ff0496 0x2f5c507833504ae 0x6240ca8a8d0ef6) (w 0x117c51387c90f96 0x134c3018a7713e6 0x344378b3b0b5a 0x155445588c30a52)) (q (w 0xafa125c029118e 0x1d6409481bb17b6 0x190c50785910782 0x1ddc33985330c8a) (w 0x255c546874b11d6 0x1b243618ab5132a 0x7c16b80db0d8a 0x1a94253845f10b6))) (q (q (w 0x11ec61a84870122 0x4c459d88910c06 0x210c3fc88150b5a 0x16e4294800d10de) (w 0x155445588c30b76 0x6ee1258029118e 0x164447b8dc50eb1 0x1e1c4ca877b0f36)) (q (w 0xafe26f84e108be 0xafc6718a8117ad 0x21bc42187f9102a 0x230c2dd85b9001a) (w 0x15b623d8029118e 0x292c0df849501b5 0x2a343bd83c1141e 0x1f243e58ab51556)))) (q (q (q (w 0x15b44f98a270f8e 0x129c22f885b003e 0x11ec61a84870122 0x21bc2d681311676) (w 0x22ac4618529001a 0x92c01488c70aaa 0x163c45a8a3b0376 0x230c46385551156)) (q (w 0x6fe1ad8c308377 0x92e59d85550a8d 0x19cc58f84d911f1 0x1f2c55c81930ef6) (w 0x16bc27885670ad2 0x1fd44088b3b09ae 0x229c43588b91076 0x16dc2e185c1136a))) (q (q (w 0x155c2aa85290496 0x135c36f8b508497 0x1b7405780ff09e6 0xc8c34f40ff8b6a) (w 0x2854339864b0326 0x17407f877f0f82 0x2bc32785c70f2a 0x1fd440885b50dba)) (q (w 0x192a07fc4d71076 0x255c392878b05de 0xf8421b83c10e8e 0xbbe26b845309de) (w 0x19941f0c1690185 0x223421bc35b0542 0x19ac27684751436 0x114e06486dd015e)))))) (q (q (q (q (q (w 0x338c53f89330efd 0x7ac11f845310fa 0x2bc45c82ef01fe 0x3fe00f85b50dba) (w 0xbbe26b85d114f9 0x10da17dc2dd05f5 0x330c55244378cd6 0x11dc6e686771006)) (q (w 0xcec34b445384fe 0x61c2298cc51436 0x22243e882d704fe 0x203417d8879086e) (w 0x16e417788330fe2 0x2bc33580c901fe 0x22b207fc5b50dba 0x2cda0c3c8530082))) (q (q (w 0x61e0c384d70ba2 0x92c59d80ff136a 0xbbe02088a081ff 0x213c21b86d51109) (w 0x26a4544887505de 0x228c59b87c71572 0x92c2aa80ff114e 0x82207fc5290b6a)) (q (w 0x1041cd88471826 0x289c4f68a8d0ef6 0x135c3e487cb10ca 0x218c2948b3708be) (w 0x1f9440d886b10ce 0x155c2aa824b01fe 0x2d1c4e440ff9676 0x13c46e9424b916e)))) (q (q (q (w 0x2292177c4d70c86 0x316a125c8bf0496 0x3fc12542fb816e 0x190a07fcb3b0aaa) (w 0x10de01488c318aa 0x1dec507825b0eb1 0x114e3e487cb151a 0x1d640b782010489)) (q (w 0x95c6a442458a4a 0x2a3449d8a0f135e 0xc6412287790ee6 0x129c1be84530c8a) (w 0x11ec24384f70c6a 0x2e7c21b84d3115e 0x203c2d681311676 0x155445288370fe6))) (q (q (w 0x16f42df855710d2 0x22fc07f80291186 0x26bc5d28bca848b 0x1e1449d877b0f92) (w 0x2df221bc77f0f0e 0x27ec32b82751b9a 0x14a43488bcb19ce 0xa1c07d808e892b)) (q (w 0x269c05684770126 0x2b7c5a18905172a 0x1f1c3e0893b135e 0x19cc0c68193092a) (w 0x359c6778437142a 0x17042e1852905ce 0xa441d87f51022 0x155c435801f01fe))))) (q (q (q (q (w 0x16dc4da8555114e 0x624341408f848a 0x24e6718a1510fa 0x21f4048828b0ee1) (w 0x2ae44c7815301b6 0xb5c05b80930f0e 0x226c54583d7111a 0x1fd440880ff011e)) (q (w 0x155c435801f1076 0x16dc4da8555114e 0x3fc01481bb048a 0x221432d8874811f) (w 0x228c452886315f6 0x16dc45b4093914e 0x23941e040fb9172 0x2e7c707808f0b6a))) (q (q (w 0x168c50740ff8b6e 0x13dc3ac41bb84b6 0x1e740dd8779048b 0x7c07f874b1556) (w 0x203c2de85bf1c1e 0xdf42db88370fe6 0x128c70340ff8c9e 0x22da12dc08f0c7a)) (q (w 0x26a436a8287801a 0x21a4021888b0eee 0x96c015863901fe 0x16dc327837d011e) (w 0xa1e03c8286886f 0x2e7c07f8869086e 0xa1a07fc5b704b6 0x96e2db876b173e)))) (q (q (q (w 0x203c2de85bf0489 0x9162db88370fe6 0xc94122876b1149 0xb7459d819513b6) (w 0xdf42db825b10d2 0x381c32780ff17ae 0x19e4633882c848b 0xc646f88ae11116)) (q (w 0x16c32284df015e 0x2cc4483800b0c86 0x1dd43b989571276 0x16fc07f8bd7048a) (w 0x3fe32785b70b7a 0x23c07f84351c0d 0x1f449b849e81ff 0xb4c05b8a471352))) (q (q (w 0x11e2122c5b502a6 0x23c2da854b0366 0x359a12dc0ff117e 0x2b445c8679001a) (w 0x96c1d4849f161e 0x9144468ab91352 0x22fc3278cef17ae 0x20443fa883b136a)) (q (w 0x22e212dc0ff011e 0x2b7c26b889b07ae 0x1f1c3ea8699163e 0x914446825b0eee) (w 0x20ec3fa881117ae 0x193c0478cef117e 0x1cba122c0ff136a 0x25345e580c30282))))))))) (q (q (q (q (q (q (q (q (w 0x20ec3fa88110566 0x17c45f85c10b86 0x383c3bb8ba50f8e 0x195c19d82450ed6) (w 0x193c07f8cef0faa 0x3ec59d85ae8187 0x30c5a1828b06e2 0x193c67787c70faa)) (q (w 0x2d7a061c24501fe 0x33bc04785b511ca 0x3ee07f89b50c9e 0x26a407d823d1119) (w 0x381c07f82450186 0x231c04789528187 0xafc51340fb8186 0x16ec2dc85291512))) (q (q (w 0x1b7446188150ff2 0xb742da87ad015e 0x92a07fca3f032a 0x3fc25884d71486) (w 0x2cec0ca80fb0186 0x9166dc889081ff 0x33dc47582750512 0x68c1e087470e8a)) (q (w 0x117c2a185450752 0x3fc4a988c31102 0x30c04785b5003e 0x254c45540ff81f6) (w 0x21ba125c0c3011e 0x30c04780ff12a6 0xa40c340ff8496 0x3ec06180ff10b6)))) (q (q (q (w 0x3fe04784350496 0x22ac3d3800d1475 0x3ec06180ff1932 0x3ec4a988b481f7) (w 0x125a07dc0c3011e 0xa0c14089a9085e 0x16bc067853b0f8e 0x1da46d040ff89da)) (q (w 0x9fc4d480af0dba 0x16d435680cf0f8e 0x3fa067c4ed08ea 0x19ac23a83b70ff2) (w 0x22b2067c0cf170a 0x3fe45e866b170a 0x22443358b85110d 0x19ac5c288ae830f))) (q (q (w 0x3fc0c380cf1186 0x180a067c0fb0186 0x3ec06180cf0ed6 0x1dac0df88b4819f) (w 0x30c07d80cf0b6a 0xc2c0d040c39676 0x2a2459e88810732 0x28743ce879b1572)) (q (w 0xf8a067c5290b1e 0x17d401e84570eaa 0x1e243cd89150316 0xe6459e877f132a) (w 0x33c45584a3090e 0x137c23d800d10de 0x27cc45e84d309c2 0x210c3fc80c3166e))))) (q (q (q (q (w 0x230c463858f116a 0x3ee39388b4819f 0x230c463858d0a8e 0x287446340ff801a) (w 0x322c1168be4830f 0x61c6af85f508ae 0xffc34180af03d6 0x2cfc0c4818d0326)) (q (w 0x163448c840b142a 0x231c06180ff10de 0x210c3fc88151186 0x1e3454687c71572) (w 0x33c3e086df0f92 0x33c59187c681ff 0x3fc44088c3118e 0x3fc07d886e81ff))) (q (q (w 0x3ec0c388aa81f7 0x33c3e48a8d0186 0x33e46188c70b1e 0x1aa07dc2771625) (w 0x3fe187836306c2 0x11ec4658abd1a5d 0x19bc463859b1476 0x62e45a8b8b1156)) (q (w 0x6866bf8d0914ed 0x6fe23d8c05090d 0x17840cf8c0d00d5 0xfc3d081f50bbe) (w 0x6840df84e314ee 0x34bc2cd8a3b07f2 0x22d423984a71156 0x33b406788c70316)))) (q (q (q (w 0x34434d418b916a 0x2cc430f852b0736 0x1c3c2998bb50376 0xb743c387cb0f46) (w 0x1d92068c59b032a 0xf0c1e083990752 0x166c51d80d10e82 0x1fe440a88c708be)) (q (w 0x2b120cfc01f1086 0xa3469741a18752 0x72437688eb048a 0x189c5c482750346) (w 0xa44455801f0a9e 0x6540c5885b05ba 0x216c0cf847b10de 0x6fe455886f0316))) (q (q (w 0x6fc5b58993092d 0x62c42d819f0342 0x68635788ab10de 0x7240d1854f1711) (w 0x6540cf81a10dea 0x216c16e88ab003e 0x33a0c5c86f0316 0x62e45a818b046a)) (q (w 0x138c3c185b50f41 0xc2c6b5419f89a6 0x32d41fc819f180a 0x166c51d847b0c4e) (w 0x33c45588c708be 0x68645a819f846a 0xcc20c5c18b1102 0x28c5fd848b074a)))))) (q (q (q (q (q (w 0x7261448e08837f 0x62e0c5876b1169 0x72431e84a915ad 0x1b1c44b41c98aaa) (w 0xb220f5c86710f2 0x191a116cd6d1ad2 0x24c42ff424596ae 0x1104264424b8c56)) (q (w 0xc9439d425b8852 0x190c32284e109be 0xf2416342838a72 0x137c14a8c6d1122) (w 0x187430f8a6f0c8a 0x227c42187f9102a 0x63c0cb859b00b6 0x210c3fc873a850f))) (q (q (w 0x8cc4fa42bf876e 0x31dc12584f90872 0x14c415f84031776 0x6e45468815050e) (w 0x166c1db8283032e 0x1932143c7f91086 0x21ba15fc32709c2 0x1fe41418195050e)) (q (w 0xedc4ca88c91086 0x166c4ab8881057e 0x23ac3db87b1118e 0x1ee43bd87af133e) (w 0x83c3ae4283835e 0x14c4537864509c2 0x166c42187f9146a 0x375461b4287876e)))) (q (q (q (w 0xb8c27a8aeb0162 0xc2e107819913f6 0x1a8424d814f020d 0xf404880b10642) (w 0x1cf424686cf1816 0x14e44b983990e6e 0x137c6c8885b0616 0x29bc32284d309c2)) (q (w 0xa1c30e861f0a56 0x20541db82830522 0x1eec46488430ff2 0x11ec3d7899f132a) (w 0x1ec44ab85af117a 0x2c6463859b035e 0x230c2698c0504c5 0x22f423d852914de))) (q (q (w 0x6bc3d889570b5e 0x232405888c70b36 0x41c5498530820f 0x16bc45e847b132a) (w 0x232405887b112ae 0x41e463859b035e 0x164215817512fd 0x1b6c0ca85c90efa)) (q (w 0x1a0447a878f1816 0x29bc48384df13f6 0x166c50782330a52 0x124c339820882eb) (w 0x220415f8175146a 0x22ac22f8187020e 0x210c3fc88150162 0x255c4ca859b1192))))) (q (q (q (q (w 0x1edc54687b1133a 0x231c0d787b90ef6 0x12943de40b1916a 0x5d61448cd6820f) (w 0x21ba0c3c10f1205 0x62a0d7c89105b2 0xac12842099bc6 0x62c21a82838e4e)) (q (w 0x66c67c42878052 0x180c53b84e3050e 0x62c2ab80290316 0x29c24542878052) (w 0x367444f430b8742 0x62411282d3023e 0xac0d081e31102 0x2244269826b0ed6))) (q (q (w 0x155c42d8a77050e 0xa40c5800d0c06 0xa40c58603044e 0x686014880c823f) (w 0x35fa143c4f71701 0x16c323800b09a6 0x32b2198c957063e 0x14b402d43618aa6)) (q (w 0x267413c89211002 0xd8e4ab83311066 0x20ec1bec59b0495 0x1ca4294883711de) (w 0xd8c16a882308ea 0x1d413c83311066 0x26743c9881b00e6 0xcc42c5805a8663)))) (q (q (q (w 0xb7440d433192ae 0xd8e0208de3102e 0xd8c4218acb0029 0x255c1e243638cde) (w 0x37e21ebc83b0787 0x157413884a70946 0x6246cf84038c7e 0x26741eb83631242)) (q (w 0xcc64178331107e 0x19bc2a783bb0b05 0xf146f588b10b96 0xc7c173805b0b16) (w 0x15c082436392ae 0x29fc4908ba3040a 0x2234572834105a6 0x1a041b386fd0da6))) (q (q (w 0x24a427088b90d3e 0x286468589b50fea 0x191c20683c50dae 0x26744ab831f00b6) (w 0xd9e1b183310dc2 0x191c269858b1afd 0x255c02d800b063e 0xb7456588668777)) (q (w 0x9e4542829f0102 0xf5e370899d063e 0x6240ca840310cd 0x19bc37e86b907ae) (w 0xeec3f8869f0d02 0xd9c1b183310dae 0x191c2068b311252 0x16c0058565063e))))))) (q (q (q (q (q (q (w 0x79c45c436392ae 0xd9e70a837883cf 0x295449081890805 0xde6253885b0316) (w 0x255c1bc83c5118d 0x155c31e8363133a 0x180c1b180290316 0x11142c2437986c6)) (q (w 0x5ac53f844103ca 0x9121ddc6610676 0xde41b18957063e 0x16142228c9e848b) (w 0xcec0b58a7f03ca 0x19a448685cd0cc2 0xeee1dd865e87af 0x162c1eb859b03cd))) (q (q (w 0x16c00583790dc2 0x22e20f3c24512ae 0xc7c02d859b1252 0x296417b424592ae) (w 0xeea1bcc58503ca 0x2c2e6858b0dc2 0xa4122895700b6 0x91601482450cda)) (q (w 0x12cc5d481811a89 0x204c3fb88da8777 0x100e1028a7e87af 0x1b8413c83bb194d) (w 0x255c18f864700b6 0x1ae437e80808777 0x1594040c6810d3e 0x1034093800b0dae)))) (q (q (q (w 0x231402d864705c2 0x79c19886e112ae 0xa7c0078a850786 0xf0e4ce8279063e) (w 0x1b8413c86d70101 0x16c206800f0662 0x255c18f8647024e 0x15944ce831f053e)) (q (w 0x9e44ab805b0016 0x204c6058d648103 0x1ca404082e1012a 0x3c54281e70662) (w 0x191c093805b081a 0x9e418f829f12ae 0x1b5c3404081933a 0x16c20683310d72))) (q (q (w 0x102e4ab831f0c8e 0x21b2215cbfd0881 0xb4c16e888f11de 0x20c205809b05c2) (w 0x2a140f3800b0102 0x49c02d83c3001e 0xc7c14f89570c8e 0x1a6a040c99d04f2)) (q (w 0x4419884dd0776 0x84418f8647081a 0x20e040895700b6 0x142a093c93b15bd) (w 0x14c00389291432 0x5342014005800a 0x7c4046810500ae 0x1b4c37082791432))))) (q (q (q (q (w 0x4434f86fd0d02 0xc7c323840d0662 0x2044ab805b0422 0xbf41a28104800f) (w 0x1c004818105ee 0x14b439480050106 0x1a0434f86d30dfa 0x4419886e104f2)) (q (w 0x191c20680810422 0x13844ab805b063e 0x164ab831f0c8e 0x26040c084b3000d) (w 0x191c04086e114fe 0x1a42029c957063e 0x60451c408392ae 0x1ca402980070012))) (q (q (w 0x1034340852d0da6 0x24a402d86470422 0x1b844ab831f04f2 0x20c04080110662) (w 0x22f45ab8a2c800f 0x22d4251819e8013 0x47c6028c3480a7 0x1dec14e80090122)) (q (w 0xaf438a871b133a 0x14c440827705a6 0x6240d180b708fa 0x27740f181e11122) (w 0x22ac253802b10b6 0x62c2ab88c70946 0x2645a8209019e 0x2dc13b82d30579)))) (q (q (q (w 0x6cc3ce8891148e 0x3a42cd8a0f0346 0x129c015885b0522 0x82446384a31156) (w 0x95c0c58557116a 0x67c44040098012 0x312445a84a30012 0x1c4e240098316)) (q (w 0x16e520825c80a7 0x20ba040cc270a99 0x37c40b80838146 0x33e1d0848a811b) (w 0x606039807506f9 0x172c2a881170a99 0x20ea08bc06f00ea 0x68c08b81818302))) (q (q (w 0x1edc4b2874b0396 0x45e039806f0c5a 0x205c0718ad90c75 0xf043a786cd01ba) (w 0xab405680810752 0x287c674892302ce 0x1bc03880750512 0x1d3c366808c81c7)) (q (w 0x236048806f00e2 0x205c2fc892f01bd 0x20bc2a684730b6a 0x24ac1e0852f0752) (w 0x1c403a8091011a 0x624071807300de 0x20ec156808d9056 0x59e2aa81890a9e)))))) (q (q (q (q (q (w 0x62e18c8b070e8d 0xe5c246857f123d 0xea43b2882f0a9a 0x62c49583c10732) (w 0x1d40b386250546 0x20ac2a7883b00de 0x16d456e41678aaa 0xea42a68c750012)) (q (w 0x1d449583c10a5e 0xa2c413882b00de 0x67e27b80088317 0x2aac0f0c79d16e9) (w 0x15542a7883b0316 0x62404682ae8317 0x38c41181670316 0x20ec0dc8bd10312))) (q (q (w 0x20fc2aa882b0a9e 0x16d4530408d822e 0x1e741e083a90a9a 0x23437a86f10e82) (w 0x153c41d806f00ea 0x45c41f85551056 0x1bc43ce8b72811b 0x1d404681a30396)) (q (w 0x153c41d807300de 0x782046c117107e 0x6e404682430de2 0x45c41f854f1076) (w 0x20bc6ba8d12811b 0x13ac26984d71066 0x1ee43bd8b811a8e 0x207c1448ad50c56)))) (q (q (q (w 0xb6416f88171046 0x201c5c040e385c6 0x2cdc419864309a6 0x1e6c3d189570ef6) (w 0x20ec415859b141e 0x38c41f854f0aaa 0x24d2046c08d00e6 0x38e41f82df0cfa)) (q (w 0x45e31686e917a1 0x210a0b3c0b701b9 0x2a345b9418b850e 0x8d441d818b0ef2) (w 0x72e039807512a6 0x134c26b8b191065 0x1dec5c08d4709d6 0x72c41f862b0f72))) (q (q (w 0x2c531408d811a 0x7864ac862a8397 0xbc0468df1142e 0xcc026804f00a2) (w 0x16342fd41e78062 0x28620f8c07300ea 0x1e6c4ab82a90632 0xbc026808d1be2)) (q (w 0xc40288033009e 0x17b406181f08413 0x13c017804d1be2 0x7c601880510066) (w 0x7c4108c2351075 0x79c41f808d0412 0x20ac3d2883a83cf 0x1dac676808f1086))))) (q (q (q (q (w 0x205c41784350082 0x1e72047c08d05ba 0x30c0f8c5fb1646 0x1cc03a82351076) (w 0xbc0268df10b26 0xc40288033009e 0x79c104c08d103e 0x1cc03a81f08487)) (q (w 0xbc026808d1be2 0xc40288033009e 0x207c12180e283e3 0x265450a41e783ce) (w 0x208a143c7470487 0xb7416b881f1542 0x20ac3b58769102e 0x15241d482870782))) (q (q (w 0x37c40dc806f00ea 0xbc0f38189011a 0xcc026804f00a2 0x1bc0e381a30062) (w 0x71e0f3818900e6 0x71c121c2430ddd 0x79c0c4808d1be2 0x1340278051005e)) (q (w 0x17e20e3c0310066 0x20ec061858d043e 0x1cc03a81c70a9e 0x37c429481e70312) (w 0x13c017804d011a 0x71e01880510066 0x1346f8824317a1 0x144019804f005e)))) (q (q (q (w 0x6240e3821f8062 0x37c20e3c08d03ce 0x79c0c4808d146e 0x14401781c7107e) (w 0xc4019804d009e 0x207c1448822838f 0x7c20f3c2df05b2 0x2e4441d80c30b1a)) (q (w 0xbc026808d1be2 0xc40288033009e 0x7c60e381e7107e 0x19bc41d858f011d) (w 0x1340468df103e2 0x144019804f005e 0x71c0f3883f0062 0x1da4239882e811f))) (q (q (w 0x79c41f81b903e3 0x71c047881f0512 0x79c16b881683cf 0x23c40f82891046) (w 0x1fc33f408f838e 0x2ad406f80dd013a 0x87c2fc818d0f3a 0x1c43ef80750b1a)) (q (w 0x37c43fd807300de 0xcc027802f009a 0xa44047803100a2 0x205c04685ed0186) (w 0x1c40b340738422 0x263c144882300de 0x71c047862d0f72 0x1ce0398817107e)))))))) (q (q (q (q (q (w 0x286418c80830561 0x18b40c487b112ae 0xbc0268df1022e 0xc40288033009e) (w 0xbe039808d011e 0x1cc01781f1107d 0xbe0e381b90512 0xbc40f80e30412)) (q (w 0xc65268d46805f 0x19d2019ca3f09ae 0x2934292404d8512 0x13e038807509ee) (w 0x20ba028c3a107cd 0x31ec41340739aea 0x8ba039c84300e6 0x206c03fc9c30676))) (q (q (w 0x210c0398823005e 0x20dc403852480e7 0x1ec43dc8cf70ef6 0x134c26b88330c56) (w 0xa2403880750062 0x1cc40b82db1046 0xc432780328063 0x135c27f86468063)) (q (w 0x2e3c51f84eb0632 0x1d4327866d13a6 0xbc40d827100e2 0xcc02788428067) (w 0xc440f82d51046 0x28fa018c62f0302 0x2e04019c4ed09ee 0xc601887b90ef6)))) (q (q (q (w 0x1c32027c77b1649 0x326440d407384e2 0x210c018883f005e 0xcc4d289ae8107) (w 0x1dda03ac07100ea 0x62c05b82d3144a 0x1c44178227102e 0x206c018883f00de)) (q (w 0x1be041864f005e 0xcec1b18aff104d 0x193c0c580750eea 0x206c03788230106) (w 0x1be018883f005e 0xd044138a330a85 0x8bc32988230b6a 0x1d43b9833b1276))) (q (q (w 0x1bc40f818b0066 0x206c018883f0aae 0xbe041864f005e 0xc64888dfd0b05) (w 0xce46f8a110ca5 0x1be2a183910f41 0x7d408483ef0095 0xa240d987aa80e3)) (q (w 0x20e0d0881480eb 0x1262046c2351021 0x203423a84ed02ae 0xedc00b801b0052) (w 0x13dc3b1408f811a 0x2341db80170036 0x20a046c08f102a 0x6c24f8c5909ee))))) (q (q (q (w 0x1dac4044017802e 0x2d8a00dc80b011a 0x5a041cad50bae 0x5e00d881311d2) (w 0x1d7a00dc00b0b5d 0x2bcc3e3408d92aa 0x108420986471b96 0x219c247847509a6)) (q (w 0x2a6c13f81c3074a 0xab443083190446 0x12940518d7517f6 0x364432408f81b2) (w 0x23e06c885f011e 0x27662d82b5129d 0x1894067c0a3019d 0x38e280851281bb))) (q (q (w 0x36404780dd10c9 0x23c2528864811f 0x1294067408f81b2 0x285444540cf8c4a) (w 0x33e0678886822f 0x23a0abc08f05b2 0x23462c41678796 0x41c0e180ad1112)) (q (w 0x23c16c83350632 0x134c06a8928811b 0x2844247888902de 0x28c1d281c3011a) (w 0xc6454d833502ce 0x46c08f05b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,229256697700405),(3,27984879669),(4,17047691390),(5,1917037),(6,136904902926505),(10,92367500042293),(11,7),(12,208913316618269),(13,25503285339),(16,14228611241),(17,145140366901257),(18,132507057873052),(20,2089179),(21,13423018121),(22,13423149193),(23,17),(24,130857655763109),(25,1720475121737383995),(26,66524413337641),(27,3394471156330082484260),(29,3394471156330082484244),(30,15089778950057228369924),(31,15906611389),(32,140204444393625),(33,9482671389617721516168),(37,13691617436),(38,140200014946470),(39,235853767639072),(40,990910679573143731),(41,8120655925),(42,986392784549617823),(45,115463631965613179963539496),(46,14942214005766452543494),(47,136905305038960),(48,74960263815616339657555988),(49,69823686492182),(53,13825851550),(54,17114734779),(55,1080994768225108172),(56,8670884048183659585691),(57,1085478022457639065),(58,127555631227049),(59,140203907702991),(60,193522570059856),(61,11437553315291949621286),(62,11437233557519181594646),(63,824258248953553017),(64,129205905178782),(65,8892375589154754805913),(67,13909335977818562592772),(69,10404224894390134603803),(70,534850852467408928382913552441),(71,905323592807555112),(73,594281949061111223888777642056),(77,1243008891927830546),(78,14094852773211753881655),(85,8892375591904741761177),(87,16711630906),(88,139654621692030),(89,12987656376651138957344),(90,139650057699387),(92,12550856870),(95,69826371223643),(97,136905305702511),(101,4464364296557258154004),(102,1720444882952380439),(103,7416410872281237233718),(104,8681151106876645184891676094676996),(105,11437247068867953737750),(107,14020939660391073857581),(108,110513066680473),(110,7969952817076222976153),(112,128654135631929),(113,1720444882751283255),(114,1044935730609332360),(116,1044934080939212936),(117,1121526615115210921),(119,130307900375243),(125,11437733457627709874198),(127,7600905337914900496554),(139,1603410122418602020),(141,12618072897658319986713),(143,136904030511230),(146,51176819439514443145693861434781466628),(147,227057674444831),(149,9372063014658963218558),(152,129758010237125),(154,1153051810426503344),(158,7748194939218750526739385363333126),(164,210015244001311),(165,8855491117548277809188),(169,8518926503855319409912520997126148),(171,60755237865727895419166777),(185,74961518342876125981769876),(186,14698340533),(187,120960574849172),(190,815249399894753432),(195,986391685037965471),(200,14027415752),(204,1541591888941272553707278082113540),(207,17047691359),(213,1324083581899038754),(214,1324087980348203042),(215,9371765736944067092537),(218,8855419056661006762092),(221,1657386790178627625),(222,1116993324109987880),(223,534854480019716595059573276825),(225,8080633281518480228505),(228,1121512868938162344),(229,128650981376056),(230,752757008528485587979675664392),(231,59378191794212),(234,115461787800152708001693806),(235,846779546229620895),(236,1715941283123912759),(238,1148547111153352890),(239,986407079945773228),(240,8121049148),(245,8043618184635377246298),(246,819754098429468729),(247,3252551),(249,1121498573877608575),(257,8120918038),(258,1342130966160039973),(259,8117526774614708166811),(262,1657386792661942317),(268,14832795821),(269,810740300024061992),(275,136903493230745),(277,9187334330504500977717),(278,927845989125341337),(279,104465887043753),(280,115463336817676664395079716),(282,2040049),(284,139652272644191),(285,71032472495102539003814066),(286,14295687349),(290,229265287634997),(291,8855392020768249675832),(293,544997684567212080),(295,1058473469271195806),(296,1121496924610175112),(298,72846562326909967893078152),(300,38387564232380471254048809),(301,990912328639299786),(302,1369121227842879528),(303,1369155862660497452),(304,1369155862660481064),(305,74961518342881623808704693),(306,208913316618285),(307,15906177189),(311,453139856041862882764267921428),(313,544997683627630624),(321,9187437916045381542040),(322,6368864801173122999914150580240388),(327,93700310881380151570391065),(331,3252519),(333,188572821504050),(336,140200014946454),(351,208914457468957),(353,67103463635410833561043096),(354,8855337975921641390174),(355,255943100211847719118189366267358534184055651904307204),(357,100617260703894),(359,855784546461147286),(373,8053252101),(374,4686017992405652463672),(375,572019282331525193),(377,131955624050769),(378,38387453335714659312222246),(381,1540300897656430617),(389,65289853518031810450391192),(394,846779546430947482),(397,66527634874418),(398,98966449619093),(404,188185324230183448801647394820),(407,13691756731),(409,11437355163505415086118),(412,14966964375),(414,3948026620170555809817),(417,1720444884227678255),(422,8560262141533687939208),(432,1153054011731837097),(435,15571083455),(436,8855256909476933795897),(437,69825095778326),(438,999919527893983386),(440,136903896031410),(441,8892393620597372223646),(442,195728774094916),(444,52177391762837842668835628004822966322),(450,855787294904639648),(451,1153025970023948441),(462,178125984563269),(470,179225630408775),(478,66527701983288),(479,15089787958356128956422),(482,208914793062453),(483,130306423562409),(484,188021991727135),(485,954863184681312297),(486,855783446815178909),(487,3219781),(488,131955623403612),(489,129207583236282),(491,614054530138036315000466980880),(496,14966522007),(519,1085496718383489200),(526,14130701415250976653354),(532,990912328639266975),(533,8228238769203300253850),(534,66498779337643690846019736),(538,136904768659609),(541,7018411948854286449054533474811925),(542,3984920108869878431818),(543,1463728158246797387),(544,14966964382),(547,1153061704957386912),(549,15570952358),(553,4248445785896416655387858039495724359198228484),(556,23575750731575332442406918),(560,3925083617061781419952412678152535570640846852),(565,114912791199944),(566,72544109439018734414512264),(567,959367338091905177),(568,1603410122418716726),(569,75263491484806059574755481),(578,572017633064091710),(606,104575551794423932041486355),(607,72542412176413472540459100),(608,17114661071),(609,959370086870974617),(610,1080992561550032952),(611,1153061707239088311),(618,1585318751988457545),(642,933445177185323512411352776708),(643,227057674887247),(644,1720563082667376671),(646,115463853326546462927396895),(647,17047478490),(648,122609037009054),(649,1720444882952609847),(650,1603421121025130532),(653,1541619128760588146333754964705284),(654,572019282465882160),(671,959378882964111529),(672,12987651874152903246024),(685,136905372541081),(688,170982581428279),(693,1878059875130130523),(699,140202632241327),(700,63140905945606331469744279400877178884),(726,16108069098),(727,25502253147),(743,132507192090782),(747,16175194270),(753,140203773485214),(754,1085495066834026654),(757,3984938117768413618217),(759,67103500542409780936212632),(761,1085471976418779296),(768,113261980065961),(774,999919528095088794),(775,1720507014756073599),(777,571989592027619353),(781,9445818463007429746864),(785,231453774987314),(804,7139687983347417645198686195736580),(812,14093884491595489140783),(813,3984978655112862277673),(814,1004406083547447455),(817,11437233557518980227103),(825,195719647043657),(827,1769933346462285828),(828,12550856854),(829,1787947744971767812),(832,14794631044877875544068),(833,12550840484),(834,1540282755714572313),(835,195720250826797),(836,202866204311632),(837,206716306530329),(838,130857454583847),(839,227055728476210),(840,25501851677),(842,3252489),(844,7707630119709252583934787307225092),(845,14610163604140780027908),(846,990910679573217483),(847,14942204997467551956996),(849,3468303168071438483481),(851,14610172612439680614406),(852,127243058301481241373081635),(853,4169446090902021226537),(854,208921840746604),(856,3514715),(857,1648379043718709279),(858,16175186121),(859,3252501),(861,1720444884228071486),(862,1630372891680661578),(863,119998506065966369440251928),(869,11437233557518980358191),(871,3186971),(872,115463853646305335274045495),(874,188022595706905),(875,25501802541),(878,140204444598459),(879,3383643),(880,3416379),(881,1153025970023932053),(882,3186983),(889,210015244394575),(891,3186987),(892,508966137829752905),(893,1477224113386323976),(897,14020606488587319853236),(899,25501851693),(900,131405465313438),(901,3449141),(904,1153054008375845024),(905,14351918195407746891782),(907,7969898756287098986646),(908,16107044959),(910,15532667449810442690601),(914,3416411),(915,136903493492905),(916,229254751731762),(917,132502493905060),(918,3187007),(919,193137688850243785514731831302),(921,34156139324222143325405216),(922,3219787),(924,3252549),(927,116558433542167),(928,3514697),(929,508966137829744713),(932,8892402629995314872489),(933,3481929),(934,190221686366234),(936,3187019),(937,130857655943341),(939,960747860090075234451061276704),(940,479136349876861461947115259306474276438020),(941,71333560148283137287602345),(946,129207314727108),(948,16711753881),(949,16711852233),(951,59379936886864),(957,3514721),(958,11363739314099469885459),(960,140750240325787),(961,508967238280904784),(962,3481957),(964,3383659),(965,3416427),(967,3187055),(975,119860995547231),(976,1080994768224878794),(978,572019282465882185),(980,25502294093),(982,508939197244416041),(985,1153024870512304281),(986,1080994768224952517),(991,69825095843902),(993,9371806279240076607639),(994,8855509141296394911912),(999,3137905),(1000,981884784526180375),(1005,945885326617211867331729629209),(1008,131957368897645),(1022,1076482920313839767),(1023,279798931323641768027426439172),(1025,14316384831183379365892),(1026,129758144356522),(1036,855784546461147305),(1040,16107839691),(1042,918833841128571028),(1044,119857237680279),(1046,103366643867802),(1048,127555094257800),(1050,981897980142665818),(1052,14057535996729556975672),(1054,486442642000461874),(1058,562167573919715774491444159240730038108166),(1126,13490380969),(1127,130857723322565),(1128,4464593996081776746537),(1129,3121509),(1130,8892393620595224207441),(1131,14462598659850004201478),(1132,918838790138970266),(1135,1720444884026351671),(1136,104466155479194),(1137,8892375578158967365768),(1138,15973810247),(1139,3137657),(1141,3383607),(1142,3088695),(1143,132506923229353),(1144,129758144454826),(1145,1751918947952803844),(1146,188181697009966716149051817988),(1147,14499483139698522718212),(1149,8781708629464334090410),(1150,128657491075162),(1151,10805797016),(1152,11437260579666835947545),(1155,208914793013293),(1156,3088741),(1157,115462278529093),(1159,7969898756287098986519),(1160,12080996517),(1161,207272573304892),(1162,199018987479114),(1163,132506923385002),(1164,1630365194897940522),(1166,1148550408748474528),(1167,1058467423098216618),(1170,1071986469458534605),(1171,195720317820963),(1172,25502113852),(1176,3088753),(1180,544968543952085028),(1181,3383679),(1182,4686017981958144327735),(1183,1071985917487956135),(1184,210015244214327),(1186,209463274078288),(1187,423388947876896821),(1188,27918278712),(1189,4464440851153048338457),(1190,104465887043734),(1191,210015244476478),(1192,140200283381914),(1195,3416445),(1197,66526627987512),(1198,140754603090110),(1199,17181909161),(1200,193520221249568),(1201,990910679573217485),(1202,3481897),(1203,1711499812279844956),(1204,1058473469271154846),(1205,208914793062445),(1206,126951526156315762056364036),(1207,1153054008510062752),(1208,227057674731582),(1209,13135541006139197554724),(1210,227057674633295),(1211,69827109044280),(1212,945882304302586260768028016670),(1213,1720478423561011327),(1214,112162736890010),(1215,1585329197550215200),(1217,855787295844245658),(1218,210015244378174),(1219,136903694819497),(1220,1144016572014460980),(1221,25569468472),(1222,3449209),(1223,3514649),(1224,4464440851152175808532),(1226,3416421),(1227,188023132897350),(1228,11437553315291882373142),(1229,572023680512278584),(1230,3416373),(1231,3383639),(1232,1720568580225490976),(1233,8892402629997261095101),(1236,3449175),(1237,69827109437502),(1238,129206173876399),(1239,25636626494),(1240,9150665994297548857451),(1241,1148521271623344282),(1242,136905304703000),(1243,140203572158666),(1244,1324112719359836199),(1245,6863008542919232012345),(1246,8892402629995650220201),(1247,128655142264904),(1248,69827109306430),(1250,3407993),(1251,14966939799),(1252,508966137695526985),(1253,1044934630963486856),(1254,66527702114372),(1255,38386863129977942421348377),(1256,1873567271356948535),(1258,77380661380308926490812592),(1259,105011884269662),(1260,1769969080590188548),(1261,486421748863377444),(1262,1044935730676441224),(1263,1117025214779031651),(1264,999920078253891738),(1265,37726237701609613682603340368872850858710633857028),(1266,17780270328602092265278209970992627716),(1267,3121273),(1271,8855256894083771007033),(1272,102265051635863),(1273,25502244956),(1275,140202632265903),(1276,113813077983403),(1277,14315015698961427202052),(1278,130855374209193),(1280,193520355352608),(1281,1720444884228071518),(1282,113262516863147),(1283,25502916716),(1284,1062978718233215148),(1285,508967238280806460),(1286,986405430141468826),(1287,1657386792527667248),(1288,12214591542),(1289,111063963566259),(1290,23891632164),(1292,25502244924),(1294,1657386792662171721),(1295,103366375415972),(1296,25636626542),(1297,210015244656747),(1300,486442641329111076),(1301,210563725279268),(1302,1585329197416144969),(1303,127556637868200),(1304,544994935116857380),(1306,66528037584932),(1310,1540282755110592537),(1312,1720444884227596335),(1314,810731503931039785),(1315,3449143),(1316,16174932169),(1317,1585329197550370889),(1319,544997683627786313),(1320,99517077889177),(1321,69827109437534),(1323,140754602672239),(1325,855787295844262058),(1326,9371765728147974070329),(1327,3121505),(1329,66527701991480),(1330,209465488818270),(1331,572017633064108124),(1332,572017632124567612),(1333,1121513417486016665),(1334,1724940787072729168),(1335,8121098332),(1336,66528037535800),(1337,103366375415956),(1338,16174735529),(1339,121510733455532),(1340,8117553791813284987029),(1341,132505044328614),(1344,14094360757),(1345,269893900405549592242462785540),(1347,1085498367852232860),(1348,1603343596931948585),(1349,136903896236219),(1350,3481969),(1351,572019282264440905),(1352,66527634587684),(1354,7010605020107404148885),(1356,140754603040990),(1357,13691756725),(1358,1153024870512328767),(1359,202317723713616),(1360,954863738464567448),(1361,3547447),(1363,103911969751096),(1364,28186492957),(1365,3449161),(1366,9445818464106941358256),(1367,16712081624),(1368,140204444573918),(1369,954863188641259577),(1370,3449113),(1371,69826371084310),(1372,3449189),(1373,140754603065503),(1374,14094393527),(1375,11437553315291949621273),(1376,117572721930475793989894150),(1377,17114734814),(1379,8043757814362546061384),(1380,17114800329),(1382,63477776521375401448801641810792480774),(1383,17114734767),(1384,12986931216838931570757),(1385,208914390679629),(1386,100617260621977),(1389,4259921471595009711509078536024762669326188548),(1390,38387564232380472663433271),(1391,210015244214303),(1392,210015244181535),(1393,122608902586519),(1395,104465887019177),(1396,58487938588842074040215266024526757892),(1397,3187015),(1398,66527701729336),(1399,14631469149),(1400,208914390360109),(1402,3121521),(1403,208914793455676),(1404,508967238280642608),(1406,118790096345335695637790724),(1408,14631469139),(1409,129206173687978),(1410,1607854893543809118),(1412,1058461375046140100),(1413,25502916721),(1414,116560313516069),(1415,188025011920966),(1416,193528073011232),(1418,972894631594852509),(1420,129207516233947),(1421,140203504943294),(1422,572016532612694076),(1424,1720568580225597471),(1427,202317723410480),(1428,8043753310768959422660),(1429,63478344985927295086000614549741420548),(1432,25501802525),(1433,846776247292067988),(1434,1745074),(1435,25502294107),(1437,16108044397),(1438,195720318378052),(1439,1603421121025130564),(1440,122608030023835),(1441,115461271264297046370148446),(1444,14094609578827983323160),(1445,122609641054404),(1446,990912328639307975),(1447,1071985917487956142),(1449,17114718366),(1450,122606352302232),(1452,89464975092337560468619289),(1453,128655075156022),(1454,819747501359702073),(1455,1540282754305286169),(1456,117110136520861),(1458,8560293671679284551816),(1459,136354072559709),(1460,11437260581316170539046),(1461,17047437407),(1462,819754099503210553),(1463,1711499812279115834),(1464,188022797328406),(1467,14631469151),(1468,12080373812),(1469,188180185373013794954013704196),(1471,1270046982970499095),(1473,180325209153544),(1474,140754200207561),(1475,27985281115),(1477,140754200207513),(1478,12765570287405265018909),(1481,508967238280896585),(1482,21103076649220553042591711637287256068),(1483,13577375657530682105897),(1484,114912656949447),(1485,11437553315291949621270),(1488,732949361370965355011336642568),(1489,11363464596172608577555),(1490,193520355352649),(1491,118479416146543790858043398),(1492,14647124667723489001476),(1493,100063678734341),(1494,227057674412063),(1495,195720318181412),(1496,14093884491596361588791),(1497,1121524408843198517),(1498,1603340845535633449),(1499,195726291075108),(1500,1585329197550215197),(1502,12101424440460393652249),(1503,8707921657017383936172),(1504,210015244501039),(1505,7139640941020871595131666516082692),(1506,12986931206393436872736),(1507,1720568580225597519),(1508,27985322075),(1509,7707630109734470919033465816006660),(1511,136355146301539),(1513,188023938105423),(1515,9372026982009962094644),(1516,11437233557518980341782),(1517,1927017100693637863179502787624964),(1518,62128514326553),(1519,8781650093665636950214),(1520,115463336817676664797782057),(1521,520009945263102336607190717095668625752068),(1522,178125917454405),(1523,11363640238757300838436),(1524,15532644931812305838116),(1525,188022796804115),(1526,34156213174257078814285865),(1527,1062978719374065836),(1528,188022796754963),(1529,8633932013241554550938),(1530,959378882964062357),(1531,15906717853),(1532,153935386189829),(1533,959370086871089305),(1534,990912328840634522),(1535,193524851785820),(1536,1585336893124976672),(1539,140754603040958),(1540,1058473470546632914),(1541,1751954682080706564),(1542,1004406083547381919),(1543,4464598508477295796265),(1544,7379517383580169338937),(1546,129758144192687),(1547,115463853326510728799469615),(1548,131407411527838),(1549,71637525696216612669448346),(1550,8121057340),(1551,544994932499611701),(1552,1071961176664260777),(1553,103915862737067),(1554,210015244656719),(1555,16040943774),(1556,1080961229026320552),(1557,855786745685754026),(1558,66527030820914),(1559,16040845470),(1561,69826572542025),(1562,990912328840544404),(1563,544980639586648086),(1564,13825990839),(1566,1711563576638349353),(1567,115463853326510728799469599),(1568,207268747133008),(1569,1071965575180566696),(1570,1630372891680661546),(1571,9187455946936565334165),(1572,16711876777),(1573,1540300897052647497),(1574,1148548761762881719),(1575,130855172645029),(1577,129208186953897),(1579,572019282264277054),(1580,22951976982),(1584,1720444882751307807),(1585,208913316675613),(1587,10403119255),(1588,115462278553796),(1589,15704457325),(1590,12550856873),(1591,1148518521434792089),(1592,9187437915495692828825),(1593,1121513417418907801),(1594,140203504746662),(1595,193520355352645),(1596,227057674444855),(1598,102266259726501),(1600,113261980065942),(1602,210015244632155),(1603,1032474636417778668382061895696),(1604,995399983804268701),(1609,23891640325),(1612,17114800297),(1618,846776247359185044),(1622,9445818464107210014889),(1623,107605761446326966176481300),(1624,15973810379),(1626,14094393525),(1627,7969813182946242404488),(1630,14295720119),(1631,132502493905032),(1632,572011034853228594),(1635,208914457780301),(1636,3113037),(1637,66527030706212),(1639,12215083159),(1640,1071985918763294925),(1641,1711570176124502061),(1642,1720444884227645487),(1643,1794226),(1644,1540282755110658079),(1647,8560099994902725992584),(1649,195720250826793),(1650,115465550999020521906536510),(1659,229260322553963),(1660,112162468438180),(1662,102265185853589),(1663,918837140468826260),(1665,122608030015637),(1667,9150666052577906958504),(1668,1062978718233223341),(1669,208923317321788),(1670,209464213725252),(1671,15385584476999713144939),(1674,130857655902378),(1675,153941828894725),(1676,1058466873409659034),(1677,11476992165),(1679,100617462022292),(1680,9372062984418702459000),(1682,1144028117624897718),(1683,9371765743541136859193),(1684,13135135721761327120452),(1685,100617461989524),(1686,131406606360750),(1688,72846488485888830205403332),(1690,17114800344),(1691,195719647174733),(1692,1080992565644075062),(1697,69827109437496),(1703,140201021530281),(1705,7969898756286897660052),(1708,129758144315567),(1709,1116992771199557683),(1710,115461271030077425455972411),(1713,139654620708959),(1715,8855274923878597517424),(1718,104465887019183),(1719,7181082669),(1720,15705210979),(1722,117110539198617),(1723,14966972582),(1727,129758144463067),(1729,1004402784140066974),(1730,815246651652620424),(1731,2974053),(1736,8117526774615043907737),(1740,6862999526923884249145),(1741,66498890031626628566835352),(1751,140203706269879),(1752,1071985918628978861),(1753,56217854791930927072509980),(1755,17114448063),(1757,9150395774467387613225),(1758,1144030866068389951),(1760,71335220530913799000727762),(1761,767599597861852779397077336086),(1764,67103537305263849730162838),(1765,1062978718233215141),(1766,1751945887061426180),(1768,1486237360290619461),(1771,130857656082602),(1777,16712081577),(1778,130306356609221),(1781,208922914488380),(1783,13825990843),(1786,16108069021),(1787,140754602934459),(1790,15906275493),(1798,115462614106308),(1800,1085498367852109997),(1801,900812289283104805),(1804,855787295105867929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474167 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23406acbfb110d 0x23604782d902ae 0xb6404684a5110d 0x33c06a408d811e) (w 0x23e046895b0632 0x221c6c8847b1111 0x23e04784d309ae 0x1294067c0dd17f5)) (q (w 0x123c269895a81ab 0x33c18c8a9b074a 0x23406ec4a50146 0x2f045548acc820f) (w 0x195c1a48157802e 0x1ee44c6893b0ef6 0x2dac577862f0f5e 0x23408388b50192))) (q (q (w 0x13dc0ab4107811e 0x134c0b3c93b175a 0x1ee43bd898d0f5e 0xe7c3b241818c5e) (w 0x61c11d8b190a22 0x195c44a833b0516 0x24ec0c084f71282 0x13320c0c62f0f5e)) (q (w 0x24f417c84eb01f2 0x134c44a827f0682 0x59c31787b10dc2 0xc6454d832b07e2) (w 0x1dec4c687af0302 0x59a07cc62f0f72 0x1ee43bd87af131a 0xadc24d41678c5e)))) (q (q (q (w 0x24ec31084f7135e 0x11643ab4181933e 0x138426f85c11582 0x305c51184f71a86) (w 0x59c4578ae10302 0x24ec475877b01f2 0x22d431787af0f72 0x23c04680c9076e)) (q (w 0x3e60178017020e 0x12940e18335019d 0x111a067c10701f2 0x1fbc32440f98656) (w 0x2c044b583230936 0x267c3d8895715de 0x244c3dc877b0f5e 0xa45bb410796ee))) (q (q (w 0x6061208c2882cf 0xc3c0c08bff06fd 0x2254195828b06aa 0x2bbc458810702ce) (w 0x18bc3dc877b0052 0x1e040bc8112820f 0xa44a8835501f2 0x13ac29040f98cda)) (q (w 0x9a403585d90cca 0xe0c1c0816f02f2 0x19b43dc877b15de 0x59e01489130632) (w 0x23ac5b481a314f5 0x1ac44a862f0f5e 0x59c19d835d06be 0x324317810701f2))))) (q (q (q (q (w 0x23c06780dd01b2 0x15644b4408d811a 0x33e6ad889c811f 0x75a06ec165185d) (w 0x5c34c41078656 0xbc4fd4165805e 0x61e01788f682cf 0xf20c5c02f0d35)) (q (w 0xbc34f403d805e 0x70e01786808343 0x17600b802f00b9 0x71e00b802f077d) (w 0x75e01780170e25 0x79e00b802f0d4d 0x7c600b802f11ad 0x19ea104c01711e5))) (q (q (w 0x5c33b4211802e 0x88e00b8b2a843f 0x116211dc0170ffd 0xbc56d4241802e) (w 0x5c5ca4243802e 0xbc5d34269805e 0x5c4ec4287802e 0x5c01787588547)) (q (w 0xbde0178bda856f 0x25b217cc02f1005 0x5c57442fd805e 0xd76017851a8663) (w 0x278a1b1c0171751 0x21121bec017005e 0x2a0a1cfc017005e 0x5c28243bb805e)))) (q (q (q (w 0xbc56043bf805e 0x5c60543c3802e 0xbc00b828487cf 0xbc00b813c850b) (w 0x100e00b8460827b 0xca2205c02f190d 0x5c5e54329805e 0xbc47a442f805e)) (q (w 0x10e600b8dcc886f 0xb1e00b802f058d 0x15e20ccc02f0331 0x2f8a223c017005e) (w 0xbc0924457802e 0x5c017872e824b 0x118600b8afc88b3 0x11e6017801713c9))) (q (q (w 0x34600b802f01a1 0x54e00b802f02a5 0x5e00b802f08a5 0xf5a229c02f16f5) (w 0x8240b3402f805e 0x124e68d858287af 0x1dd43e986d502ad 0x1ca431183490ebe)) (q (w 0x79a24ac4751982 0x1ddc0ab44979782 0xa74193809a82af 0x1adc108818317ce) (w 0x55c15a81e70e16 0x2ec13b89af1782 0x99426a8bc28137 0x1f644ab877b1662)))))) (q (q (q (q (q (w 0x31641e4809b0fa6 0x135c24a84751896 0x99422b409b84ee 0x255c3bb87d50c8e) (w 0x135c04d875f1352 0x128c253884f0fc6 0x21b46dd888e8137 0xa445d418396da)) (q (w 0x59a22bcd6309da 0x199224cc5990b2e 0xcba254c66d06b6 0x7ec2148c0d07da) (w 0x12ce032847b14ee 0x194a26ac9b11181 0x23244608bcf083a 0x13660058642883b))) (q (q (w 0x283453b81f511b1 0x43c23d83f90852 0xe1446c44ef86a6 0x29dc2718385865a) (w 0x13d60af8353021e 0x10a41f683850965 0x43c23d815f09ea 0xdfa1c2c4ef06a6)) (q (w 0x23643068215065a 0x43c1c289e109c6 0x115c29044b386a6 0x1f2c4c6877b0c5e) (w 0x28ba27ac4d90f8e 0x222a27cc635001a 0x13fe460887b05aa 0x16d40f684570839)))) (q (q (q (w 0x12bc27a85510a86 0xb0c1c084f90ce2 0x854259816f02f2 0xcb41ee88d903ca) (w 0x13441b684d309c6 0xe1414689e10c1a 0xd4c02a84ef17e6 0x43c032847b0052)) (q (w 0x85606184d480ab 0x4fa161c4a5091d 0x1cd40f8432d8142 0x1a40db844a86db) (w 0x117c3448a1c870b 0x12ce1448bfa883b 0xf9226ac75102cd 0xa2c59a436d86da))) (q (q (w 0x13d6270852089df 0x2daa27cc03d0e79 0x772282c4eb099a 0x142e6db84450892) (w 0x144654c8c0706aa 0x146e03480650881 0x2fb2296c28b1855 0x163c50e452f8b1a)) (q (w 0x14ee45b88b90186 0x151e1a083a900c5 0x15765cb87cf0685 0x18a44518ac7130d) (w 0x15a621c81668acf 0x68c2da88e50d45 0xac2cd80e90f4a 0x159c3b5800916d6))))) (q (q (q (q (w 0x22242ab88b90cd6 0x19bc06482910506 0x150c2a380ae81d3 0x243d285b5196a) (w 0x22e42ab859b0cd6 0x159c23e87d1046a 0x222406480e910f2 0x151c2ab80428a8f)) (q (w 0x3a443c87270056 0x214a074c95f0192 0x3a645680e9044e 0x7c22a3cc33116d) (w 0x2bd438345678b7a 0x29ac239456d8376 0x1dcc09381d688e7 0x214c00b82b705f2))) (q (q (w 0x15742de856d08e6 0x1fc40578b6b0f4a 0x242cd88ad10ce 0x13bc451845f01d2) (w 0x1dba093c8ad0ed6 0x16d43da848709a6 0x117c2f684f70f4a 0x166c45684a708e7)) (q (w 0xada2aec0091146 0x2dac3d28b830b7e 0x34400f87410ef6 0x276c192855d10a6) (w 0x11f455e888905a2 0x22b43f888a30a8e 0x21e40ca80090b36 0x1dac0748867024e)))) (q (q (q (w 0x3a409381eb115a 0x8d445c41278012 0x16fc12c4127824e 0xc4c3128d9a83d7) (w 0x8ac2518b8b09a6 0x13640f283550632 0x24643818af70d5a 0x19ac45187890f92)) (q (w 0x2a24297877f0f0a 0x49c07488670522 0x30c45b88b90b36 0x37436e422b846a) (w 0x37633589511bee 0x2e0c2b787511ba1 0x2aac3c58167167a 0xc8c19084df1572))) (q (q (w 0x282c3c1879d0f36 0x214c22f853b003e 0x18a43f88b8b158e 0x22e42cd80e910ce) (w 0x22dc29482350186 0x3740578d350cd6 0x22b4093822b10f2 0x3742858c068457)) (q (w 0x1b7212ccab10cd6 0x1eb4057850b8bba 0x214c12c887905ba 0x22e407488671716) (w 0x8ac093866b046a 0x18ac45d40e9915a 0x57c07a412781d2 0x57e5b283390882))))))) (q (q (q (q (q (q (w 0x8ae01383a10699 0x1aa060c0c10e2d 0x396013822b01ca 0x3d60ac816101e9) (w 0x8ae1d9846707b1 0xd3631689090a71 0x354a065c2df0195 0xd7c1c343b38142)) (q (w 0x2401480e8870f 0x20a21ecc4f709da 0x8645f7412f825e 0x13ac558819e8433) (w 0x92612481b6833f 0x2ee429dc2410a49 0x14d61ce85348a8f 0x9422aec5611735))) (q (q (w 0xbd2021c5570086 0x7c20d3c5bf034e 0x2fc41f342519782 0x1586191826885eb) (w 0x2e433c844d0ff9 0x2e636e866b098e 0x2a2c07582191afd 0x30c53284d881d7)) (q (w 0x53421984588433 0x194c5e084b5096e 0x113649d86df0cae 0xdf63e0852906f9) (w 0x131e21384330f05 0x13643e0893b1909 0x163626f8ad28af3 0xe0e1bf860b0705)))) (q (q (q (w 0x2c822c8cc410c55 0x1ee43bd87af1276 0x16ee02e87048b73 0x170e433802910dd) (w 0xf4c1c589ad00d5 0xf4e1fc8b19186a 0x191c11184070775 0x1f54554851f0c86)) (q (w 0x221a111c7770f8e 0x89c44344079716 0x11ca2e3c88718e2 0x2214020889108fa) (w 0x221c253859b0ed2 0x11ce203866f111a 0x223444580c30a5d 0x221442f84070cde))) (q (q (w 0x11cc2e388710ed2 0x101e44384a71892 0x11ce07480291121 0x221a297cb4d04b5) (w 0x334429745c78e4e 0x30c2a1806f0722 0xbbc3d280e90b6a 0x221423e8c991122)) (q (w 0x155c443859b0b8e 0x378c446406f8bda 0x2e4c239406f80de 0x166c44580c31866) (w 0x29e41e94473911a 0x190c26983f907a7 0x11ec00b8cb50c4e 0x1e9407485bd0b7e))))) (q (q (q (q (w 0x11cc12c889105de 0x101c42587e90b36 0x2234508806f10be 0x1d94074452f846a) (w 0x2844525847309ae 0x2ef41e083990752 0x117c06887410ef6 0x2234425801f0fd2)) (q (w 0x1bc42f840710e2 0x1dac11a88850a5e 0x8d444640d1910e 0x15417c88828783) (w 0x16fc074801703ae 0x1fa43d282ef0b7a 0x1bc42f84071096 0x221200bc8870282))) (q (q (w 0x221c2cd80170ed6 0x22441e08a1101a2 0x135c69c841c802f 0xa44448b85110a) (w 0x3441af8a57180e 0x284444385ed0cd6 0x175a00bc0170782 0xe043888cad02ba)) (q (w 0x172c35a406f84e2 0x26342dc815681a3 0x16e45e3845882bb 0x1852177c7b90ef6) (w 0x10341eb43c18b96 0xa643238aed04f6 0x1b5c07488bb0fe2 0x1166097830e880f)))) (q (q (q (w 0xae2239c9270355 0x225a140c9270502 0xa54322452f80a6 0x31b429745c78a66) (w 0x14be07488891176 0x129407281790181 0x14bc43c40c18ab2 0x21e416f82d510ce)) (q (w 0x2222072c0e91176 0x3a445d82db18da 0x129423e81be8a5f 0x394145852f10a6) (w 0x287c0c48972837f 0x19140c583190e72 0x13844ca895712d6 0x18ac2cd8a6f0f62))) (q (q (w 0xedc3f881bf112e 0x2224144853f07f6 0x39406c885305b6 0x22da0dfc0e91176) (w 0x18ac3d88cf711de 0x39414480e91176 0x22240df88b90b93 0x22ec06c885305b6)) (q (w 0x2fea0dfc0e501d2 0x9722e8c0e51616 0x166c54f8a0f0466 0x68438285d988be) (w 0x1a444b585e187f6 0x214c29788970a7e 0x1edc4ab8a8d0ba2 0x172445c862b0f62)))))) (q (q (q (q (q (w 0x3a445d87f10512 0x6fc45180e50372 0x137c11984368a5f 0x29bc4b58a9f141e) (w 0x1edc546845f0b36 0x18ac3d889570d22 0x6245db848c8467 0xc6415584c30c4a)) (q (w 0x28c321864509a6 0xde40c886168b93 0x250445e866d0b9a 0x35d444b827f0c82) (w 0x247445e41918b16 0xfbc4128941026e 0x18945df8a09091a 0x191c18c82ab194a))) (q (q (w 0x17242c5800b0322 0x24ec11988b904e2 0x1ebc4ca89570dc2 0x28c44b862b0f62) (w 0x222416d88531aea 0x1fc40df88a30a5e 0x6e407480e51176 0x28c68f4191915a)) (q (w 0x22b4119c853037f 0x219c17182d91112 0x39407488bb0322 0x64623e896281cb) (w 0x2b416688051871 0x1ee445b898f01b6 0x252c3458a910346 0x3a445d80e5003e)))) (q (q (q (w 0x5f40ad8c8085b3 0x56e1448c3906fe 0x22dc0ad83af1611 0x3940ce8a91043a) (w 0x62407488bb0192 0x5f615383a108fa 0x191c1d284d302ed 0x5f453983191536)) (q (w 0x39431787b112ae 0x22e20bbc0e91176 0x2c2cd83ef1a62 0x191432384d30b16) (w 0xaa467c8319074a 0x1ec44ab828902ee 0x3a445d80e50c5e 0x194c3ed842e82ef))) (q (q (w 0x146415088bd0cae 0x191c4c880df015a 0xc6444b809107f6 0xaa43418d2b19f2) (w 0x1ec44ab82890fe2 0x1ebc49d87b70e96 0x39431787b9131e 0x37e00f80e91176)) (q (w 0x228c06f80490339 0xb620bec86702ee 0x29cc68d82250122 0x6240be8a9b0096) (w 0x219c0bb88a301be 0x37e119828916c2 0x2bbc1114177915a 0x394317898d0fe2))))) (q (q (q (q (w 0x61a0bec0e91176 0x2da444b42338b4a 0xf8a153c33b06aa 0x100421882d989aa) (w 0x27e403543798ae6 0x7dc0fa8141075f 0x7d403883ae8863 0x8dc1bc407183ee)) (q (w 0xebe13b8c16846f 0x8b2129c2531a59 0x3944a444d5851a 0x4bc18b4519800e) (w 0xb2207fc28d01fe 0xd9458d8bf302c2 0xa342bb85e700d6 0x146443c412f989a))) (q (q (w 0x225c07488bb009a 0x5dc43c404d825e 0x6cc0978897048a 0x3a445d8949009a) (w 0x2b9c0bb404d81ca 0xce2097c28906b6 0x4bc43c41619aee 0x39431787b1048a)) (q (w 0x29c20bbc0e91176 0x225c03688b901ca 0x91607488bb02ee 0x59c3be83e71469) (w 0x26744ab86d7032a 0x1fc418bc62f0f62 0x219c07480e51176 0x21e4146836515ce)))) (q (q (q (w 0x225c03688b9025e 0x91426f84e102ee 0x13046838396825f 0x1354571844508fa) (w 0x2bbc09788530cf2 0xd94573806d048a 0x146c0bb8897051a 0x22da026c0e9009a)) (q (w 0x80416c412f86ea 0x7940fd84df0aea 0x1e2c554830f13e6 0x1ec44c6831912ae) (w 0x23f4072862f15da 0x14a407488bb0fe2 0x111c09e4177916e 0x1ebc49d88eb182e))) (q (q (w 0x20e431784fd09f6 0x3a445d87f1127a 0x91613f834101ca 0x39407489771175) (w 0x8de11f823685b3 0xdd62cc832115d9 0x130626f859714c5 0x2bb4270820f058d)) (q (w 0x2bb228cc3c914c6 0xb1a297c599041e 0x10e41e4869106ea 0x1a441ba816704fe) (w 0x222413f82bd02fe 0x130c1948a1f0fa2 0x2bbc27083190312 0x286450a852f0982)))))))) (q (q (q (q (q (q (q (w 0x23ac4cf80e509b2 0x1ec43d7899512ae 0x159414887f10c56 0x29c2297c0e91176) (w 0x3a445d857395de 0x2dac0be457781ca 0x22dc14888ef01be 0x165e02688bd0a5e)) (q (w 0x15de2cb85771171 0x37c117833b05b1 0x37e02688bd0aee 0x22f41228cb5112d) (w 0x14bc23e80df1112 0x281428d89f68aef 0xed42c48753169e 0x6da2cbc5dd0722))) (q (q (w 0x1f4428d84c303a6 0x2a6c15382bd1636 0x31d42a183ef0346 0x23ac444859703ba) (w 0x39406f862f0f5e 0x9d42ee80e91176 0x22dc23e86270516 0x3942b985770a5e)) (q (w 0x33fa0e9c0e91176 0x17cc02380a504ce 0x1c447f8a870b02 0xcec6ba852d11c2) (w 0xcac5b582d902fa 0xa4445e8245112e 0x22e42e580df1112 0x37e29788b703a6)))) (q (q (q (w 0x19b403b8abb1069 0x22e42e580df159e 0x37e29788b703a6 0x5f6195828b0555) (w 0x8ec0e9c4530a49 0x6dc63a88b683bb 0x13406f887919c6 0xe64509404d90ce)) (q (w 0x1ec44ca812f02ee 0x3a445d80e50c5e 0x1e842f088a282ef 0x6e415f8177011e) (w 0x22e402686d70b36 0x2a3444b806d06aa 0x1edc4ca8957000e 0x109422484450f62))) (q (q (w 0x146c61784410c5e 0x37c43c87f10a1e 0x13ac07480e51176 0x916327850e82ef) (w 0x25cc0c784390a31 0x59c39c87050bb2 0x29bc26f818b0342 0x166c15f859b04ee)) (q (w 0x22f403688b90dae 0x219c6368889048a 0x265407288bb0fe2 0x23ac3db8a8d12ae) (w 0x1c44b87af133e 0x21e407481270f62 0xea44cb424581be 0x1b445c804d146a))))) (q (q (q (q (w 0x5dc03284eb1176 0x1c44b87af133e 0x21e412281950372 0x49c3d8899501be) (w 0x194a026c50f01d2 0x1ebc4ab893b02ca 0x309412841278f62 0x18bc3d7893b117a)) (q (w 0x5de07488bb01ca 0x147a122c3551635 0x5dc11d818709be 0x2cc43dc877b0fe2) (w 0x21e43d88957120e 0x24ec45e8bc101be 0x22ec072862f0f5e 0xc5c011417781d2))) (q (q (w 0x219c34a82971742 0x25fc636818b0be2 0x5244448a010a4a 0x194c5e0817715c2) (w 0x24ec3db89650fe2 0x225c3dc877b0f5e 0x241c59888bd000e 0x39431787b112ae)) (q (w 0x37c43c80e91176 0x255c664417796d6 0x394128c62f0f62 0x2222153c0e91176) (w 0x7c4038882d075e 0xc642c08583030e 0x191c5e3858b0426 0x24ec3f885b90c86)))) (q (q (q (w 0x1ee43bd87af11d6 0x172c4ab8b31117a 0x225c12281771172 0x39431787b1000e) (w 0x37c43c80e91176 0x2f0215fc2a7009a 0x1ebc49d82d996d6 0x1c44b8245117a)) (q (w 0x394026862f0f62 0x37c43c80e91176 0x2b40d5807c888b 0x101c0b68195031e) (w 0xcec1a5883502de 0x4f421289a11746 0x1cc422281f10486 0x62c0d08187052e))) (q (q (w 0x1ee43bd899d0fe2 0xa9c4ab8b310aca 0x10c40388c150c82 0x24ec47582bf0b06) (w 0x172c2c585810f5e 0x91445e81771172 0x18bc3d88007112e 0x3a445d80e5009a)) (q (w 0x255c36b80df10f2 0x22ec072862f0f62 0x101e06f887901d2 0xe4405680fb0a99) (w 0xcec41a816f02da 0x7c409e84251342 0x20b44448277182e 0x16042c180710862)))))) (q (q (q (q (q (w 0x1ebc475893b182a 0x172c2b287b90ef6 0x61c18c81771172 0x22f42038645064a) (w 0x1c44b82451662 0x1ec44ab80df10f2 0x22ec072804d0c5e 0x3ee3f882a701d2)) (q (w 0xcec1c6842d11b1 0x24ec121813d0192 0x15943dc877b0f5e 0xafc577847d09a6) (w 0x22f42038645064a 0x1fc415389571662 0x9140bb88b90b52 0x18bc3d88007112e))) (q (q (w 0x21e407488bb01ca 0x3ec2be804d01be 0x13f43598652857f 0x10b416c82be885b) (w 0x191419281a10f2a 0x1fc44ab8b31080e 0x91445e8177054e 0x21e43d88007112e)) (q (w 0x1ebc49d856501be 0x22ec072804d0c5e 0x3140b642bf81d2 0xacc035816f0212) (w 0x10944d080c90676 0x7c4121813d06ba 0xafc48b81f7088a 0x1e5407d8025085a)))) (q (q (q (w 0x191419281a1030e 0x5dc45c82a7080e 0x159412288bd1662 0x1ebc49d89570fe2) (w 0x1c44b87b90ef6 0x394026862f0f62 0x37c43c80e91176 0x49c27d81f081f7)) (q (w 0x31b4671886682ef 0x5dc57082a79112 0x225c3d7893b132a 0x16345788187000e) (w 0x3ec59887f1116e 0x1ec44ab80df10f2 0x3a445d80e50c5e 0x5dc1d782a682ef))) (q (q (w 0x1ebc475893b132a 0x18bc3d88007112e 0x21e407488bb01ca 0x5de07d88b701be) (w 0x28740a5840b025d 0x22e42da858f120e 0x22f456183550cce 0x225c07d88b702ee)) (q (w 0x26544ab8007151a 0x13431787b10f6e 0x22ec06f887901ca 0x9f4108404d81d2) (w 0x3960c7821081bf 0x8a2074cc770739 0xf7c1eb40fb84da 0x52e00488c8825f))))) (q (q (q (q (w 0x12320bbc0af1139 0x12a114c487188e 0x1f0426c426d924a 0x13457782b3089a) (w 0x2a2c004879f1602 0x191a13ec0b905ce 0xc64577844d0f82 0xacc1738c67105a)) (q (w 0x243cf8b01009a 0xa9e33c8a8b0172 0x1e8420d850f089d 0x8d426a8c270b02) (w 0xe5456a834f0172 0xa9c14686270726 0x338a05cca8b04fa 0x13c410c427d960a))) (q (q (w 0x2e2153c00909ae 0x1b3c0b340b9997a 0x147c08c8b7f07fa 0x2ad455b8d170a42) (w 0x12d425b877b0faa 0x11d464287d90d62 0x89c141411989e2 0x13441298db08507)) (q (w 0x37bc68c83f714ee 0x162c05f425388f6 0xc1c2c485870b6a 0x94c0268b3507ea) (w 0x94e1aa80091bde 0x94e12983091669 0xafe23e8d150919 0x94c15f8c8909cd)))) (q (q (q (w 0x1084209858485b3 0xafe15f82d9060f 0x94c644830709cd 0x121c2538a9485b3) (w 0x11f41458589071a 0x2cd416c82bf04a6 0xc3466b42bf9bae 0x15453b806b17fa)) (q (w 0x126a16cc1f703ea 0x212214dc4750536 0x18da04dc0b70136 0x12c33786e30c12) (w 0xc1e1d187b5119e 0x2ca421084130b01 0x18241bf4309890e 0x19bc24481370c6e))) (q (q (w 0x1ed446783070096 0x310a183c3090746 0x7dc3da838b1bc6 0x1aa184c2bf0172) (w 0x12c09b816d076a 0x7dc2be84211426 0x31436e850f061a 0xb641808307094e)) (q (w 0x2e459a82bf03ea 0x94c23e8309091a 0x12c6e4806a8727 0xe4c2c083ef07ea) (w 0xc340fb8309091a 0x129c06286dd0a1e 0x7d416c8301060e 0x2cd4129847d057e))))))) (q (q (q (q (q (q (w 0xed450943098172 0x4cc0b6806b07ea 0x3141848483014e 0x1b742878307094e) (w 0x7dc0fa847d0172 0xc04145825305b2 0xafe15f8b35061a 0xb2180c38d1a11)) (q (w 0x31431e80f70aae 0x5b460c43078172 0xc1c0b6c9b70a1e 0x2c5424483a1026e) (w 0xafc2c382d91ab2 0x26c55b413784a6 0x2425385b50137 0x2cd4145801716d6))) (q (q (w 0x4dc2c382d9009a 0x4de4db80b9057e 0xe342bf8c890919 0x4de12982bf026e) (w 0x3140fb857f02d9 0x28409983131afe 0x2e409b81390276 0x23c2062c253057e)) (q (w 0x247c34e413785b2 0xf5a09dc3130b0e 0x14ac17580bb023a 0x1c9410984a1096e) (w 0x299c53489a90c46 0x18a432987d50fa6 0x16d4004801708ea 0x121c26980410752)))) (q (q (q (w 0x12c1fd83a31426 0x67c09d81f50afe 0x9d405c80a7094e 0x1340628b350516) (w 0x29e12982bf026e 0x194c3ea89a9161d 0x284c1d485dd0012 0x16d424084e707de)) (q (w 0x1340cf8b35057e 0xc04025411d826e 0x474246413b8746 0x314053813b0916) (w 0x121c09c8c46814f 0xe8c46c40c5891a 0x15ec189803f018a 0x94c59a828b014e))) (q (q (w 0x173c2d9403f857e 0xafc01f80450212 0x44c6178b18814f 0x12c110837f02b2) (w 0xafc12983a3014e 0x29e01f8b350606 0x1234243812d188d 0x2cd4145803f014e)) (q (w 0x139c533811e814f 0x322421084d3033e 0x16d4129858b014e 0xfc59a830d057e) (w 0xa2c2738228814f 0x161c1c683ef026e 0xfc59a830d014e 0x3146448206818b))))) (q (q (q (q (w 0xc340538587071a 0x11f401f8253166a 0x41c0968112807f 0x1a0c1558d1b062a) (w 0x84545828b0656 0x332416340a7807e 0x2f452389a912ae 0x195c1b587d50fa6)) (q (w 0x255c59b839e818b 0xd2419887750ee6 0x125429580c5068e 0x2c0a062c7ef1142) (w 0x93c0fb8c1501de 0x1f8437c41078aaa 0x15342a784431162 0x1ac0db85df0896))) (q (q (w 0x162c1ee843c8213 0x4240fb8c151606 0x2bbc05c8b01033e 0x22840108a8b009a) (w 0x462083c03f020e 0x15543b485450b6a 0xdc1928327018a 0x2bbc2b282e70012)) (q (w 0xb4413b8b0d009a 0x219400b80a710ee 0x6dc0cf8a8b1602 0x2e4010810700ca) (w 0x1f4a01bc50b007e 0x2c2f5403f970e 0xdc45788770a52 0x2a2c580802110ca)))) (q (q (q (w 0x22c2032c0b9002e 0x37411a80091866 0xdc45788a100ca 0x22bc35588b080cb) (w 0x2a2c5808865006e 0x1940e4887704ee 0x29e05c80170042 0x28f414d856b0ebd)) (q (w 0x156c5bb88510e7e 0x72443b8277014e 0x2e400b8b0100ca 0xdc4578a8b009a) (w 0x26c02640658042 0x31241138017001a 0xdc1ec8de30186 0x19405c8c990012))) (q (q (w 0x2fa04dc06509de 0x30c1b8804d0016 0xdc06e8009046a 0x196c43540a78516) (w 0x3165c9887d117e 0x11ec2538dc10869 0x4c41c2825a81bb 0xc742154107871a)) (q (w 0x374083848d0bde 0x19405c847b00aa 0x13202ac0a70136 0x8642698055054e) (w 0xf6401b85ad0012 0x134062809280ab 0x2e400b80550052 0x29c01b80c30136)))))) (q (q (q (q (q (w 0x19ac05f800880ab 0x2e1401b80c3009a 0xc2a049c06500aa 0x11ec0ef8769008a) (w 0x19402a84a30126 0xa6a02ac235014e 0x2c02a4065816e 0x2cec0da4037806e)) (q (w 0x1f540a98a2080ab 0x26e5358c728127 0xfe423d842907a5 0x2e6014804c814f) (w 0x316014855d0011 0x1c9c06ecb37114d 0x31643af89571bc6 0xbfc02c8104820f))) (q (q (w 0x2bac21c8185075a 0x11dc17c86910d9e 0x255c37089990936 0x1f543e98a471352) (w 0x241a0865700c6 0x2dc083804d0052 0x1c9c42788a70fda 0x2bc13f83d91bc6)) (q (w 0x3140574059806e 0x166423c40c5806e 0x229426b84b5170e 0x2f6419d833f180e) (w 0x2a8c3358b8d1202 0x1d7c3b3814b0e4a 0x13423a8c59139e 0x1fb405b82d7018a)))) (q (q (q (w 0xf643148863109e 0x16401b80af04fe 0x21d202cc76b002e 0x1f4c00387690136) (w 0x10400483410cae 0xdc057801700b2 0x8f443a404187b2 0x10401b80af002a)) (q (w 0x26fc1be8b36802b 0x135c52b8c07114a 0x134335835b08ea 0xf6401b80af0052) (w 0x16611a88a70fda 0x89c4af802b0085 0x10402c8009002a 0xbc4151883c802b))) (q (q (w 0x26bc25b82870202 0x52020c7d30dbe 0x13ec22340158ed6 0xe740bf85368087) (w 0x26642cd861d0872 0x214439f88b1147a 0x59c3b482350e72 0x1a4406b8cc90316)) (q (w 0x291c4d489570dc2 0x25043ea87d31572 0x2bc1a0827f07b2 0x543f78009006e) (w 0x233405a4059802e 0x722062c037015e 0x1642aa80c500ea 0xdc1234059802a))))) (q (q (q (q (w 0x22845648058818b 0xa3c5af4015802a 0x291c4d480071092 0x2bc28987d50fa6) (w 0x259a02cc3d9006e 0x13422f84d7128a 0x7cc1ec814b0052 0x35e00a80370c52)) (q (w 0x13402f84d7097d 0xdc6b3814b0052 0x35e11a80d70c52 0xa0c0048059002d) (w 0x35c11385571932 0x541db805480b3 0x301c52b823500b2 0x156335802906b6))) (q (q (w 0x21dc43282d10189 0x16464c8055002e 0x134c6044055846a 0x280c4a3847f115e) (w 0x1f4c1ec85411766 0x22c417980070eea 0xedc01b80af10ee 0x2411a8059002a)) (q (w 0x2a8400b405580aa 0xf6425685131892 0x541db8037015e 0x2e5c0eb405980aa) (w 0x5c4432801f1706 0xf6425685251892 0x255c546877b05f2 0x1f4c3eb87d91556)))) (q (q (q (w 0xdc05780590faa 0xbcc45888510fde 0x34d202cc015076e 0x18a402c814b095a) (w 0x2aba02cc015076e 0x16400a83b7095a 0x1ab452f854080b3 0xedc02c805f0b36)) (q (w 0x2e9413440c5802a 0x24ec3bd86571772 0xdc05787c10f96 0x8145d740d7802a) (w 0x50c0a282850936 0x26a4370877b0a4a 0x1f543e987d91572 0x158437b81d7135e))) (q (q (w 0x35c32282f91992 0x31407588650ada 0x30c2df85b70b7a 0xdc057864f0f4a) (w 0x166c17987ef00aa 0x541db805900be 0x2bbc4e440c587b2 0x3140a58029009a)) (q (w 0x17c00a86290b36 0x184a02cc23500b2 0x5d402a405f85ae 0x8d406187a4818b) (w 0x166c00a80290012 0x16d427187a081af 0x5c56e80a707f2 0x166c06b80c50c4e))))))))) (q (q (q (q (q (q (q (q (w 0x11ec01b809b015e 0x15402c80290012 0x35e00a845f046a 0xdc04d80a70c4d) (w 0x29e02c847b00aa 0x146c1ee84291b05 0x343c48a84d30512 0x11ec00684d919ee)) (q (w 0x1f4c3c58957117e 0x8d402a80c30ca6 0xf6401480590012 0x155c4e5400d81ae) (w 0x2dc2ae82d710d6 0x314053801714ee 0x2bc06b89b5001a 0x2401b809b0056))) (q (q (w 0x1640148015076e 0x162004c23500aa 0x22fa006c055047a 0x135c20e89b5067a) (w 0x1341ec80af1676 0x5411a80c30012 0x1660068017006e 0x135c36a8a4b1369)) (q (w 0x26a4004804d002a 0x195c3ec877b0faa 0xf6401b80af0682 0x260068017046a) (w 0x16400482590295 0x4ba004c62900aa 0x2274460810101fa 0x1aa006c0090fee)))) (q (q (q (w 0x71c3cb40158bb6 0x160c0388580802f 0x7ec0228828806f 0x255c00d404597e6) (w 0x16631680558f62 0xb2204dc8d319c5 0x1162053c28d06ca 0xd940538bf3008a)) (q (w 0x3132022c28d0052 0xd9407f824d0a36 0xb3c022802900d2 0x1161b2828d008a) (w 0x11d422b8b670969 0xa60048029009a 0x2b0c03b8abb0881 0x2e1a03bc66d0b9a))) (q (q (w 0x22a053c7b1010e 0x22e25a84bb029e 0x2162057c0090ac5 0x2443f40c38012) (w 0x35e00488b2818b 0x22a2075c009095d 0x2433840fd8012 0x40600488c481ff)) (q (w 0x2302082c009111d 0x243fb41078012 0x466004886c8213 0x277a08ec0090955) (w 0x240de411f8012 0x4be0048d20825b 0x182098c00904c5 0x2409540618012))))) (q (q (q (q (w 0x4de0048bce8257 0x33a017c009005d 0x2405840cf8012 0x4e600481728163) (w 0x60a09dc00908ad 0x2427f41438012 0x144c00287d28013 0x516268804c800b)) (q (w 0x1320a7c4cd0099 0x52412141598992 0x24ec3bd89071782 0x1ee427084df12ae) (w 0x293c13987b10f5e 0x86c08c41498c56 0x5c6693814a82db 0x35a0b9c9bb02ed))) (q (q (w 0x304407e41759566 0x60e6cc817682ff 0x422095c0770255 0x154411541859756) (w 0x6d625283b2833f 0x20620decc3909a9 0x440cc41c786ae 0x2ae2ac80aa8333)) (q (w 0x20a0e4c3d101ad 0xc842b040838aa2 0x7ce664842e83bf 0x69a0fdcc9308c1) (w 0xb541d741a7868e 0xe0018124840b 0x132092c47b0099 0xfc4026420788fe)))) (q (q (q (w 0x86e1fc804c8433 0x132110c3e90099 0xfb4026422787ee 0x43e087804c8453) (w 0x132086c10d0099 0x1394026410b8216 0x8d6271804c8457 0x132123c3f30099)) (q (w 0x133c026424f8996 0x44e2588112809b 0x1ba08ac4b10229 0x1884045406f8aa6) (w 0xe13d80028117 0x60a02dc05b04c1 0x1ec20c1c291000e 0x18ac05c82539792))) (q (q (w 0x15212dc0c504b3 0x2e412d887d00ee 0x7fa02ac0c50c56 0x271c150424d849a) (w 0x162c2ee89b71b5e 0x19b459d425b80aa 0x257459d426184b6 0x96e12d826106b6)) (q (w 0x9860ac8d030099 0x30a131cc390701 0x6a4354427585ba 0x6a629481e9031e) (w 0x5620f4c3c30ca9 0x13c4111428387ba 0x5dc0228104850b 0x794296428f84ee)))))) (q (q (q (q (q (w 0xa9e16980c28537 0xb32155c34703ad 0xb7c0b642bf8366 0x43402642c98522) (w 0xb3e2528174859b 0xb4626b8a6f06d1 0x32b2169c1050172 0x27540f187091bfa)) (q (w 0x157c039866d070e 0x50c01382d304e2 0xdca039c10503da 0xb4e2af827108ce) (w 0x157c12a84670155 0x17540554255804e 0x9c412a8cde85b3 0x7b416c855f004e))) (q (q (w 0x11b212ac143020a 0x5d42528cb700ce 0x50c2ac8255004e 0x243a16cc10503da) (w 0xea4443849f094a 0x18ac3d7899f05b2 0x4140f681431422 0x288c047800885b3)) (q (w 0x50c31587af1276 0x9541b4807302e2 0x4140f682d902f2 0x4142cd8c1c80e7) (w 0x173c2c2408f86d2 0x864026810f060a 0x135c2c5832f024a 0x191444184d3110e)))) (q (q (q (w 0x244ab80070c8e 0x21c431581e10f62 0x4140478319020a 0x24ec4bd408f8632) (w 0x50c138862b0f5e 0x26f212ac105011e 0x190c26c858b0b9e 0x5bc0bc852708a2)) (q (w 0x1ec44ab84d304aa 0x9c431587b90ef6 0xb6608281ed0286 0xb76275874902b1) (w 0xb7429284511379 0x1b5c0c386d91692 0x255c5988cc90fd2 0x1dec3d7893b05c2))) (q (q (w 0x1ec443882d90f72 0x1cc0a182710c56 0x8dc1a542d9820a 0x194c0048b5b02aa) (w 0x1e2c2da85cf0caa 0x1cb400387af1276 0x21c436b8b3102ce 0x1ec44ab8cc90fd2)) (q (w 0x8de08284d70c56 0x191400482951429 0xb64438858b004a 0x18ac3d8899512ae) (w 0x4940ba42d9820a 0x135c0ae42d985b2 0x5763d7893b09e2 0xb642e7823709b1))))) (q (q (q (q (w 0x1ec44ab817902f6 0xb840f6862b02ba 0x8de12a810510e2 0xd54441831f03c1) (w 0x1dc33680090702 0x50c13882371122 0x8de047810510e2 0x95605c810505a2)) (q (w 0x83452085bb00b5 0x13f427d86510bfa 0x16742df81dc841b 0x95c12585fd0b3e) (w 0x5bc091814706fe 0x117c1068a4f12fe 0x1ebc49d87b7151a 0x48e31587b90ef6))) (q (q (w 0x5c450889c10209 0xcec091420d84aa 0x1fa40a181b9041a 0x1cc0bf887105c2) (w 0xda412a8171011e 0x1602039c105046e 0x186c00a408f844e 0x563368271195a)) (q (w 0x35c08684d30659 0xc7c4ab81770c86 0x195c58e87d30632 0xcbc0bb41238276) (w 0x83619d834106fe 0x8de31589311439 0x95c4ab8a070711 0x3fc315824b0f62)))) (q (q (q (w 0xf2429d425588be 0x10dc105864485a3 0x1ec427084df12ae 0x18ac12585bf14de) (w 0x132125c45f046e 0xb6608682070436 0x126c322820f175d 0x255c4cf877b03ba)) (q (w 0xad41a38349132a 0x1ebc3dc84e109be 0x18ac53789c10f62 0x15444087e716f2) (w 0x162c03982d506d2 0x255c2e341dd8192 0x107c1ed42dd932a 0x9ac2ff85b308a2))) (q (q (w 0x16d401881e304ae 0xb743cd87d30ca6 0x4042c580d7094a 0xb7e2d68027018a) (w 0xad40f783ad0941 0x2b844d7865903ce 0x18743af87d3184a 0xa5439e897283df)) (q (w 0x19146648b31007a 0x7bc4ca89570dae 0x314084858b05be 0x14da0f7c101076e) (w 0xf414a873d073a 0x1b5c3228cc91662 0x7ba16fc99512ae 0x1cc0a185590276))))))) (q (q (q (q (q (q (w 0x20f20f7c17103ba 0x5a458d42eb88ea 0x9c38b8cb706be 0xddc2f180b285e3) (w 0x1f2c3bd816f02f2 0x2e426b8511166e 0x2cc16782f08167 0x7740a181ef0202)) (q (w 0x4ec3a140b38b5a 0x2e40f7c0fd0202 0x774059858b059f 0x2b841fd836c85e3) (w 0x16f41ee893b0f42 0x10f43e085b50b7e 0x1594080864314ce 0x972179c50108ea))) (q (q (w 0x1e9450787010b7e 0xc9c29c839b030e 0x1e6436b8645052a 0x59a17cc77f0f82) (w 0x4240eb802f012e 0x1c2c299829f0a56 0xc9c32287c71572 0x25e0eb810902ce)) (q (w 0x9043e5845f009d 0xe6c04b80390dae 0x3f408080c90b16 0x1e6c22d85fe8073) (w 0xc9c4ca805b030e 0xe40e78539064a 0x7c407e81090b16 0x40461281d70dfe)))) (q (q (q (w 0xb04328849a8073 0x13e30e82a30176 0x13c3118477005d 0x6ac02d87c715f2) (w 0xa540c781970c8a 0x7c437f82970072 0x309466a81d703ce 0x24ec475899f15c2)) (q (w 0x404084858b05f2 0x31405980fd04ee 0x5c40a181b900e6 0x309201cc1dd05e2) (w 0x13e22a85bd14da 0xbe05e80bb005d 0x1cc0f682a70189 0x337c11281e2812f))) (q (q (w 0x2c42059c0270abe 0x175c3ec86190ef6 0xcec09d89af0aa6 0xe241c0816f02f2) (w 0x50c04b803904e2 0x127c0b78bc4839f 0x26bc19d82b512de 0x26a449d877b0276)) (q (w 0x19143e387c10f96 0x3f42c581cf0632 0xe403982710166 0x73e0b88143012e) (w 0x2b4434384e10485 0x24ec3bd849f0012 0xd242d48ab91352 0x1f043e582b5068e))))) (q (q (q (q (w 0x191458e820d0f8e 0x162c064831906f6 0x2cc07e839b0212 0xe403980c504e2) (w 0x73c0b88143012e 0x4dc16e41cf8276 0x26bc09187d3004a 0x14940b783830676)) (q (w 0x1e62c583b900f2 0x2460081a903ad 0x59c01284530422 0x48c05e80bb0316) (w 0x18c19283270faa 0xcec58e89af0f7e 0x4242c580c90706 0x4ec0e780790736))) (q (q (w 0x3f4039827702e2 0x50c06282710166 0x14ca031c0970072 0x2ae40c5847701ca) (w 0x4dc0498d6f0c46 0x5ec27a80250012 0x4242c5806302de 0x9c405980fd0736)) (q (w 0xe403980c504ee 0x4ec0b88143012e 0x7c41d5849e80c7 0x26bc5e08187056a) (w 0x24ec5d686d71662 0x1dd43b989a912ae 0x42409d80630eee 0x9c405980fd0736)))) (q (q (q (w 0x25c01c8073018a 0xbaa031c1710286 0x2e403b84d7026e 0x31413b858b00c6) (w 0x18e04b803900e6 0x2e449d89af02e1 0x162c32182eb0f82 0x1e603980c504ee)) (q (w 0x2c7455c82950a6d 0x135c05c81710126 0x1cc19d813b00f2 0x18c06281090b16) (w 0x337a03cc1370012 0x4d407680490aa6 0xe4138807912de 0x2c7203cc143012e))) (q (q (w 0x1ecc10683190276 0x16a4012817102f6 0x162c039807900ee 0x50c04b803904e2) (w 0x48c01f89ae80f3 0x16a4012817b041a 0x1bec0f840e58b16 0x87c00e83470692)) (q (w 0xa540c781e3163a 0x2aac23b85370312 0x24c00ec6231572 0x4ec0728009026e) (w 0x1e4336860702e2 0x31413b81090b16 0x9c405980fd00e6 0x18c0a180970072)))))) (q (q (q (q (q (w 0x24c2a9801c80f3 0x3f413b81090276 0xd1c1a48242803b 0x332459886550167) (w 0x1dec3e481530dae 0x1e1c3c28ab91276 0x1cc0048b3d0efe 0x314084858b0192)) (q (w 0x39604b817100c6 0x8ac0ac838d091d 0x3b627584f10472 0x2e1c091c22b05b1) (w 0x195c18f87d302ee 0x28410680ed163a 0x3942d4802502f6 0x314138858b00e6))) (q (q (w 0x25c01c817100f2 0x16ba03cc1750286 0x2e403b80091a1a 0xe42c5806300f2) (w 0x83c0cc4063812e 0x1e629885390a56 0xca2050c0a10919 0x2450a820f1282)) (q (w 0x1e41cc80a1004a 0x134c2708175024a 0x24ec32186451992 0x1ebc0ae899512ae) (w 0x3240dc862b0f62 0x25c01c87e70b16 0x1cc16a80551102 0x147a01cc0630286)))) (q (q (q (w 0x90a031c65311aa 0x103427083470b4e 0x1914323865515c2 0x255c3f380970192) (w 0x22043dc877b0f62 0x18ac3d7893b00aa 0x2aa050c07305aa 0x166c12540e5833e)) (q (w 0x2eb42a340ed8fce 0x1ebc3dc877b16f2 0x4d6064862b08be 0x16fc2de855902fe) (w 0x154440809706d2 0x28403982d50286 0xf6a0a9c1430aa6 0x7d4410804b0822))) (q (q (w 0x16d45eb85830b02 0x250443980e50333 0x129431587af1276 0x1544408027036a) (w 0x7842c0800881cb 0x54c07285b50e92 0x25c01c81750142 0x67e03982d50286)) (q (w 0xda42df85bd0269 0x25c072817f033e 0xb5402a88810072 0x2840ba814300e6) (w 0x250444040a182a6 0x239c03982d500aa 0x2ac03382d281cb 0x12940cc8a5280cf))))) (q (q (q (q (w 0x22045bc8175036a 0x9c072887300aa 0x19c03982d50ab2 0x2ae0a180970072) (w 0x2202047c5df011d 0xb545bc805513ae 0x16441bf413580e6 0x175430a8451026a)) (q (w 0x2de405083190072 0x154c138807305aa 0x244439541358286 0x175c03581b11842) (w 0x9c409a8def1c32 0x28418c8143012e 0x1cc16a80e510e6 0xd2428382408143))) (q (q (w 0x27043d784e1068e 0xda43158a4f04e6 0x2ac0bf8b790142 0x1cc16a80551102) (w 0x902050c0970192 0x24ec2838bad19aa 0x15c12e8b268157 0x2e940c384530e02)) (q (w 0x1f043b98799120e 0x2cc202bc4f70156 0x1cca055cbb914be 0x61c02d85a109be) (w 0x335402e81f10e0a 0x24ec2838bad120e 0x14943ba877312ae 0x13dc055845f00ae)))) (q (q (q (w 0x3f408480c90372 0x159c32940578202 0x159a02eccd515c2 0x86c2c040ab8b7e) (w 0x25c02b814281cb 0x5c40508073018a 0x4d62cd82ce80af 0x28402b81538202)) (q (w 0x5fe1138dee80af 0x1aa0ccc2191411 0x494047824f01ea 0x39207ac4d309ae) (w 0xbcc533819f8b6a 0x1564418815f01ea 0xe40ba84a50b36 0x50c02b802700e6))) (q (q (w 0x9e0508101012e 0x9e01380a10275 0x4dc51082df0fa5 0x4240138c6b042a) (w 0x28402b83b7018a 0x4dc1ee89b6804f 0x2e426b82eb0052 0x166c59b87c10dbe)) (q (w 0x1cc06282770072 0x9c0a580b90202 0x1c4e840278142 0x3d61a98e1880af) (w 0x19b41c385530029 0x2b840ab401584e2 0x55e3ea850109ae 0x2cc413285a51785)))))))) (q (q (q (q (q (w 0x1f644ab8b870ef6 0x26a41e4809d0fa6 0x140423a810902ae 0x32400a817109ae) (w 0x2840628039012e 0x560a1802700e6 0x47c04ec7490b01 0x28401c8143026e)) (q (w 0x25c0a18067004e 0x50a08fc0270072 0x55e0138039013a 0xc94193877b03a5) (w 0x2f44d78b1d0fb2 0x2b8424b40bd856a 0xb740c787d30422 0x2f424f83ab0a66))) (q (q (w 0x26a455c801d0736 0x188c23b813b01fa 0x114413b81090126 0x9c406285530c2a) (w 0x50c0ab800918d6 0xe404b80c900e6 0x5405c8171004e 0x3d2004c0a1023e)) (q (w 0x15c32281770632 0x175c32987d312ae 0x31404b807318d6 0x5c40a1802704e2) (w 0x28409d80150172 0x242e580090b6a 0xe404b8067004e 0x260a004c143004e)))) (q (q (q (w 0x30546f7806b021e 0x4c200ac32b011e 0x154c30a84690832 0x238200ec3a304e2) (w 0x81c7064027806e 0x1345a081588073 0x372c13082b080af 0x15c42e083e280cf)) (q (w 0x89c0ac40738aea 0x25e1d08c688127 0x286083813b151d 0xb0a05ec15519b1) (w 0x86402640f5874a 0x26dc2ee8cb0823f 0x4e41c784888287 0x3d605180f48273))) (q (q (w 0x13209cc0eb0271 0x9fc18d4155871a 0x55e448889f1186 0x57e092869d02b1) (w 0x28607e80a10201 0x5c6072810f0b9d 0x25a0bac219009a 0xfd404b41a98436)) (q (w 0x73e0c78cca836b 0x30b206fc27b01bd 0x5c2e241d38546 0x77660b813c802f) (w 0x1f9a0c2c1850fcd 0x4c0078011195e 0x16540c98532801f 0x198c29040118a52))))) (q (q (q (q (w 0x14045a1401389e6 0x78631587af1276 0x1b44275839102b1 0x12440e941ed927a) (w 0x237c5cd80ab0176 0x24ec4758c3f127a 0xa0a0e9c62f0f5e 0x83650186bd09d6)) (q (w 0x20461c8ae30125 0x6cc1658ae7038e 0x896522816c8103 0x223438c893d1135) (w 0x87e23b821e8473 0x1aa0d4c1250351 0x906049824f021e 0x215a132c21b0289))) (q (q (w 0x93a13dc88d0daa 0xa6c48c424f89a6 0xa5635d85b70676 0x1aea14dcd750041) (w 0x99c402429f85d2 0x30e411642a79a36 0xb12153c2a7045b 0x99c26142b58e32)) (q (w 0x874402815a8583 0x27c07b4217842e 0x24f444c40f782f6 0x17044cd42c39116) (w 0x361c14a42c589f6 0x2a42165ca2b0a66 0xb3e43788c3032a 0xb4e138855313b9)))) (q (q (q (w 0x219460f80211129 0x22bc6b88593181e 0x8145f0885e85ab 0x5c60128170840b) (w 0xe740e742d9821a 0xf40b3873d0412 0xb7601082c8839f 0x392147c279051d)) (q (w 0xf9c0e742df8b96 0x2c340e680230efa 0x25944ce802110ca 0x59c00388950f6e) (w 0x61c380818b0d2a 0x2cc466487ef0dae 0x21dc31787b112ae 0x22520e7c3b70bda))) (q (q (w 0x14e164802100a6 0x90a0e7c1cf10ee 0x734118801f085a 0x25940108865161a) (w 0x1dec3d7893b0f6e 0x1c0400388950f72 0x1fbc66481870f22 0x1ec44ab86d71662)) (q (w 0x1dc45a88770c56 0x22842f682d50aca 0x225416e8877039e 0x21dc31587b1000e) (w 0x1cf81ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,93090092267656369448181784),(2,572008833682432053),(3,27984879669),(4,12215287865),(5,1917037),(6,579412157863798495400436187163),(7,1603450804214628357),(8,195720250761257),(9,871603482802538615208688369695),(10,1062978717226541146),(11,4132570630348928827422),(12,208913316618269),(13,25503285339),(14,596759038729642947911290888361),(16,14228611241),(17,145140366901257),(18,132507057873052),(19,8781713157803174486197),(20,190232625348682),(21,13423018121),(22,13423149193),(23,4427569888700884336663),(24,130857655763109),(25,1720475121737383995),(26,66524413337641),(27,1071986469458370715),(28,113813011071066),(29,3394471156330082484244),(30,1842014031989407748),(31,25703579739),(32,566298482527857442610393163512627866329092),(33,114852638845343482478182404),(34,140203437547703),(37,13691617436),(38,990907380299677786),(39,572019282331426889),(40,990910679573143731),(41,116556353183797),(42,17114234932),(43,8117513259417108447322),(44,128650981367864),(45,14094681636423095124008),(46,14463967798672516431927),(47,571989591960395801),(48,6862999509330825773076),(49,7748752051229083549577456755916892),(50,3615985226843515404313),(51,4787230564778926969926807817986138),(53,13825851550),(54,17114734779),(55,1153054011597226153),(56,1058457525413044379),(57,7343049355335212795873778186420266),(58,127555631227049),(59,17114734827),(60,881445951772531728233001189404),(61,11437553315291949621286),(62,11437233557519181594646),(63,824258248953553017),(64,581898317132664301364895268954),(65,1085478023397261465),(67,13909335977818562592772),(69,856739739850376759401481920540),(70,905323592807555193),(71,129758144356442),(73,8670969634721139122266),(75,117112082874569),(77,209464146173993),(78,8892402629997462356137),(80,1080992566852182136),(83,1697910941695967236),(85,1765480880501809182),(87,131957033337000),(88,17047617662),(89,63477776521369960212742759797580038148),(90,139650057699387),(92,2089050),(94,188021991792671),(95,69826371223643),(96,959377233830813849),(97,10201530392),(98,12080578612),(101,544964695325745172),(102,1720444882952380439),(103,102266796179507),(104,16175161545),(105,11437247068867953737750),(106,959377234166456473),(107,1736824),(108,110513066680473),(110,1711499813218639944),(111,218256615301124),(112,128654135631929),(113,1720444882751283255),(114,130857723322458),(116,1585445196026937413),(117,14564262040),(118,54406347900650717306060840),(119,130307900375243),(122,8117526771866264838297),(123,972877035851686024),(124,1148550408681463961),(125,72846488341756047795757220),(126,13422755912),(127,17249059056),(128,16107110512),(130,12214796342),(131,15704457322),(132,983045),(133,87421711769690),(134,102814874558554),(135,102815008776282),(137,86871888846939),(138,102265051635803),(139,1603410122418602020),(140,11275272232),(141,12618072897658319986713),(142,14564360392),(143,8670960622023990263898),(145,1058463022971068506),(146,14295916634),(147,113945944453610362674331652),(149,132506923114622),(150,100616522104872),(151,1144016572014461048),(152,8117526774614976921781),(154,1148549859797565553),(155,15704457315),(156,990909029432885396),(157,983135),(158,115457101750653244953444382),(161,140203572158696),(162,999914579554418778),(164,314473344153917471515975286788),(165,17046683768),(167,999920077112557658),(169,140203840307320),(170,990907379964133466),(171,76775423459525043369746523),(172,999920077649821786),(173,7600905335715743006872),(174,207266465407000),(175,999920078052565082),(176,14966636695),(178,114852638836342879890423812),(179,1747438439814627332),(182,98967321255976),(184,8892389092255243395162),(185,837769597523804217),(186,596758434229871177646676074586),(187,12483231802),(190,12550840468),(191,1058457525681610842),(192,131953275003048),(193,1878103309395894325),(194,12215287813),(195,1769956437951479812),(197,1783467236833591300),(200,120960776315085),(204,8707921661415765934170),(207,129758143570010),(208,1823999633479925764),(211,38387563989156953713926185),(212,129206912098394),(213,1324083581899038754),(214,1324087980348203042),(215,9371765736944067092537),(218,1058463024514982089),(221,1657386790178627625),(222,113262248517785),(223,959367338091937945),(225,1805985234970443780),(227,100617260753065),(228,16107864156),(229,128650981376056),(230,752757008528485587979675664392),(231,16174973108),(233,314473344153759836183302914052),(234,115461787800152708001693806),(235,213860246470686),(236,1715941283123912759),(238,63476924660177488761413007810893332510),(239,38386272807148185377529860),(240,72544183090873841325383771),(243,217708537167902),(244,14353287334229856206878),(245,4685981960857706684457),(246,63476924890463955526103279522692923447),(247,1080973869785645147),(248,215509513912350),(249,14020097496057117106180),(253,1770110373874540562),(257,8120918038),(258,63476925078622380529403831587313197103),(259,1728602),(260,213857293451268),(262,945895605918218872143764873306),(264,218255339962372),(266,1080992561953177711),(267,584378729871401879180414328984),(268,129206375243866),(269,15772246106),(271,216059605172228),(272,113813212455002),(273,15495837030751920357380),(274,810740302104961081),(275,129206509461594),(276,13758980186),(277,121510330343514),(278,113261980041369),(279,104465887043753),(280,115463336817676664395079716),(281,1769974579893338116),(282,121510330736730),(283,544997684701659209),(284,72542412185398129726455864),(285,34155142983842989261160452),(286,14295687349),(288,71032583247635570348114010),(289,63477776521369959585503913998972813316),(290,140203504943291),(291,13893197914),(292,100067035119783),(293,38387859393796450428452868),(294,131407344517291),(295,999914576332693594),(296,8120803384),(297,25300967515),(298,76775644703326801595564105),(300,17113751665),(301,140200014356532),(302,1369121227842879528),(303,1369155862660497452),(304,8117513259417108389978),(305,1153034766922473648),(306,1058467972316872794),(307,15906177189),(308,314460346836157933512206548996),(310,8781713157804315213980),(311,453139856041862882764267921428),(313,544997683627630624),(314,684613117883621417),(317,12618653910393661816923),(318,4685981960310299729961),(320,107605835413450544845873187),(321,999920077648904267),(322,15495837029652341620740),(323,1765480878152605755),(327,1148546555893424179),(330,115465772058179096544157803),(331,3252519),(333,102816485286041),(335,115457101755157394269626411),(336,140200014946454),(337,216060678782980),(339,8670793971243108573337),(341,14352138889383889002526),(346,1080973874013872240),(347,7139687983346901266978908468879364),(351,104465886945430),(352,8744716061025198473369),(353,579412160151356915419934605368),(354,572023680310829112),(355,3813849392709847079488476608207203957200879620),(356,92367097372725),(357,463044283272051745643356241956),(358,8117513259417175564378),(359,76775423378429463415423029),(360,58492968631378260595836454995511967768),(361,132503433453704),(364,1085496715363180634),(367,132506990764122),(373,486442642000535602),(374,4686017992405652463672),(375,945900135958416569349100191790),(378,14353107174850725847044),(379,235231579674516340720154148868),(381,1540300897656430617),(382,15497012470253388922884),(395,2454451359462387463967276515139588),(404,22971841336692315527544836),(409,11437355163505415086118),(412,14966964375),(417,1720444884227678255),(422,544994933103591460),(430,188185928803782732706757197828),(432,1153054011731837097),(433,1787979085415464964),(435,15571083455),(442,544994382743797805),(444,492747146377226122766426051666722190229508),(449,1085497815076405408),(463,8376949636931952454022231090675742),(477,32946032764349315459284996),(478,66527701983288),(479,13909417050858192330756),(480,8892393622248250540208),(481,1751970081485447198),(482,208914793062453),(483,130306423562409),(484,188021991727135),(485,954863184681312297),(486,855783446815178909),(487,3219781),(496,14966522007),(499,213861655527428),(513,479136183723361989740284750751041939775492),(517,126034501515842122605232165),(519,1085496718383489200),(534,14094960859604220461087),(540,213860581916676),(541,7018411948854286449054533474811925),(543,1463728158246797387),(544,14966964382),(553,22971214034791723016847364),(565,114912791199944),(567,959367338091905177),(568,1603410122418716726),(569,13135405898148362911783),(578,572017633064091710),(585,1071986469458215077),(588,1747456585984344068),(596,1148550412104351927),(601,959370087005331609),(606,104575551794423932041486355),(608,66527634759736),(609,959370086870974617),(610,1080992561550032952),(611,508966137695428683),(620,25503285340),(636,1463711663290286084),(642,1144035265188413535),(644,1720563082667376671),(646,115463853326546462927396895),(649,1720444882952609847),(650,1603421121025130532),(652,3813849399190482660426487466870058063008907268),(654,572019282465882160),(662,104466155479210),(666,13135541000641639415844),(671,959378882964111529),(692,3062501813999003467780),(700,1053912139175788635),(726,16108069098),(727,25502253147),(732,207266465415199),(737,92367433187368),(747,16175194270),(754,1085495066834026654),(761,1085471976418779296),(768,113261980065961),(775,1720507014756073599),(785,231453774987314),(814,1004406083547447455),(825,195719647043657),(834,1540282755714572313),(838,130857454583847),(839,227055728476210),(840,25501851677),(856,3514715),(858,16175186121),(861,1720444884228071486),(863,119998506065966369440251928),(869,11437233557518980358191),(871,3186971),(872,115463853646305335274045495),(874,188022595706905),(875,25501802541),(879,3383643),(882,3186983),(889,210015244394575),(899,25501851693),(901,3449141),(908,16107044959),(910,15532667449810442690601),(914,3416411),(916,229254751731762),(917,132502493905060),(922,3219787),(924,3252549),(932,8892402629995314872489),(934,190221686366234),(936,3187019),(941,71333560148283137287602345),(957,3514721),(958,11363739314099469885459),(964,3383659),(965,3416427),(967,3187055),(976,1080994768224878794),(978,572019282465882185),(980,25502294093),(986,1080994768224952517),(991,69825095843902),(993,9371806279240076607639),(994,8855509141296394911912),(1008,131957368897645),(1042,918833841128571028),(1046,103366643867802),(1126,13490380969),(1128,4464593996081776746537),(1132,918838790138970266),(1135,1720444884026351671),(1136,104466155479194),(1137,8892375578158967365768),(1141,3383607),(1142,3088695),(1143,132506923229353),(1149,8781708629464334090410),(1151,10805797016),(1152,11437260579666835947545),(1155,208914793013293),(1157,115462278529093),(1172,25502113852),(1180,544968543952085028),(1181,3383679),(1183,1071985917487956135),(1184,210015244214327),(1190,104465887043734),(1191,210015244476478),(1192,140200283381914),(1195,3416445),(1197,66526627987512),(1200,193520221249568),(1202,3481897),(1205,208914793062445),(1208,227057674731582),(1209,13135541006139197554724),(1210,227057674633295),(1212,945882304302586260768028016670),(1214,112162736890010),(1218,210015244378174),(1220,1144016572014460980),(1221,25569468472),(1222,3449209),(1223,3514649),(1224,4464440851152175808532),(1226,3416421),(1230,3416373),(1231,3383639),(1233,8892402629997261095101),(1236,3449175),(1237,69827109437502),(1239,25636626494),(1241,1148521271623344282),(1243,140203572158666),(1244,1324112719359836199),(1248,69827109306430),(1250,3407993),(1254,66527702114372),(1267,3121273),(1271,8855256894083771007033),(1272,102265051635863),(1278,130855374209193),(1281,1720444884228071518),(1287,1657386792527667248),(1288,12214591542),(1290,23891632164),(1292,25502244924),(1294,1657386792662171721),(1295,103366375415972),(1296,25636626542),(1297,210015244656747),(1300,486442641329111076),(1301,210563725279268),(1302,1585329197416144969),(1304,544994935116857380),(1310,1540282755110592537),(1314,810731503931039785),(1315,3449143),(1316,16174932169),(1317,1585329197550370889),(1319,544997683627786313),(1320,99517077889177),(1325,855787295844262058),(1326,9371765728147974070329),(1329,66527701991480),(1335,8121098332),(1336,66528037535800),(1337,103366375415956),(1338,16174735529),(1341,132505044328614),(1344,14094360757),(1348,1603343596931948585),(1350,3481969),(1357,13691756725),(1358,1153024870512328767),(1359,202317723713616),(1363,103911969751096),(1364,28186492957),(1366,9445818464106941358256),(1370,3449113),(1372,3449189),(1374,14094393527),(1375,11437553315291949621273),(1386,100617260621977),(1390,38387564232380472663433271),(1391,210015244214303),(1392,210015244181535),(1395,104465887019177),(1398,66527701729336),(1422,572016532612694076),(1432,25501802525),(1433,846776247292067988),(1434,1745074),(1435,25502294107),(1437,16108044397),(1438,195720318378052),(1439,1603421121025130564),(1441,115461271264297046370148446),(1445,122609641054404),(1449,17114718366),(1450,122606352302232),(1452,89464975092337560468619289),(1454,819747501359702073),(1455,1540282754305286169),(1456,117110136520861),(1463,1711499812279115834),(1464,188022797328406),(1468,12080373812),(1475,27985281115),(1484,114912656949447),(1485,11437553315291949621270),(1490,193520355352649),(1494,227057674412063),(1496,14093884491596361588791),(1498,1603340845535633449),(1504,210015244501039),(1507,1720568580225597519),(1513,188023938105423),(1515,9372026982009962094644),(1516,11437233557518980341782),(1518,62128514326553),(1519,8781650093665636950214),(1522,178125917454405),(1524,15532644931812305838116),(1525,188022796804115),(1530,959378882964062357),(1531,15906717853),(1532,153935386189829),(1546,129758144192687),(1547,115463853326510728799469615),(1549,71637525696216612669448346),(1550,8121057340),(1552,1071961176664260777),(1553,103915862737067),(1554,210015244656719),(1555,16040943774),(1559,16040845470),(1563,544980639586648086),(1564,13825990839),(1566,1711563576638349353),(1567,115463853326510728799469599),(1570,1630372891680661546),(1573,1540300897052647497),(1575,130855172645029),(1577,129208186953897),(1579,572019282264277054),(1580,22951976982),(1584,1720444882751307807),(1585,208913316675613),(1587,10403119255),(1589,15704457325),(1590,12550856873),(1591,1148518521434792089),(1596,227057674444855),(1598,102266259726501),(1600,113261980065942),(1602,210015244632155),(1609,23891640325),(1624,15973810379),(1631,132502493905032),(1635,208914457780301),(1636,3113037),(1639,12215083159),(1641,1711570176124502061),(1642,1720444884227645487),(1649,195720250826793),(1650,115465550999020521906536510),(1659,229260322553963),(1660,112162468438180),(1662,102265185853589),(1669,208923317321788),(1675,153941828894725),(1677,11476992165),(1679,100617462022292),(1682,1144028117624897718),(1684,13135135721761327120452),(1691,195719647174733),(1697,69827109437496),(1703,140201021530281),(1710,115461271030077425455972411),(1718,104465887019183),(1719,7181082669),(1722,117110539198617),(1729,1004402784140066974),(1730,815246651652620424),(1751,140203706269879),(1753,56217854791930927072509980),(1758,1144030866068389951),(1761,767599597861852779397077336086),(1765,1062978718233215141),(1778,130306356609221),(1781,208922914488380),(1783,13825990843),(1786,16108069021),(1800,1085498367852109997),(1801,900812289283104805),(1804,855787295105867929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474167 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2216ac2071579 0x7c216ec009119a 0xb54443820515c2 0x225461281870042) (w 0x24ec47588b50dae 0x2e44ab800712ca 0x13843d887b70f5e 0x29c431684df09ae)) (q (w 0x21dc0e788b10fde 0x722029c87700a6 0xbc605c81cf89ae 0xb561e282d502ed) (w 0x7c405586f3153d 0xc940cb8be885e7 0x4dc147868e832f 0x14e02980d685f3))) (q (q (w 0x1424625823f002d 0x24ec23a894f190a 0x2a9c41642ff933e 0x172c072803709ae) (w 0x21ea180c58b0016 0xc44008810d02e2 0x16bc27083190652 0xd3c1808a630c8a)) (q (w 0x2d44c48cc9051a 0x265443e87e710ba 0x29d431687b112ae 0xf0c642417190fa) (w 0xc0e49d82ff0603 0xe2129c2530c59 0x98c0728071083e 0x80443d8c270096)))) (q (q (q (w 0x834087810d0302 0xd3c416830f0652 0x2d44c484df051a 0x1e2c26985ed01fe) (w 0x4a418c87af1276 0x18b43d889570c8a 0x94c0928a710b36 0x14c3f3888102e2)) (q (w 0x30940f986568073 0x31b443983430086 0x255c49d80390fce 0x5c431687b10f5e) (w 0x13c455440399102 0x135c4ad80b50776 0x263444087e70b4a 0x772021c3bd0c5a))) (q (q (w 0x2a0b8c341187e 0x21f40eec58b05be 0x43460d82cc83e7 0x172c19d80e5004a) (w 0x44118887b027a 0x137c5708329041e 0xc6409480b510e6 0x7cc531864509a6)) (q (w 0xe443888810fce 0x25943d88957132a 0x18b43d7893b0f6e 0x10c092887d10ba) (w 0x6ec4b9401180a6 0x79c1948739041e 0x137c6128ae1016a 0x33543db8a8d132a))))) (q (q (q (q (w 0x1f9c44087af1276 0x255c2cd86450252 0x29c442e862d0f62 0x4601c88710022) (w 0x144c29181210775 0x1ebc3dc893b0ef6 0x135c278862d12b6 0x2c2d283c108a2)) (q (w 0x21c444087e70b16 0x4413885530072 0x305c14081aa8087 0x1b9c13f834100f6) (w 0x1ec44ca81870652 0x18b43d788eb1276 0x21f402183bc8243 0xcec2be88d88087))) (q (q (w 0x12c09e810d059a 0x172c2078c1701ca 0x14cc439887b0c3e 0x8041078707142a) (w 0x4a426f8ae10242 0x7cc321864509a6 0x26544ab893b11d6 0x1f9c31687b10f5e)) (q (w 0x14c092887d10e2 0x21f42a981b904e2 0x4401c88810086 0xaf432884bc8087) (w 0xa5c1f289b90572 0xbcc0f387350546 0x17dc30e861f187e 0x83c1058a151462)))) (q (q (q (w 0x1ec439289950b36 0x335447587b7151a 0x136c31687af1276 0xbb426d812114e2) (w 0x1ec44ab86450252 0x436538859b0c5a 0xbcc10783cf12e5 0x92c26f8ae10242)) (q (w 0x33543db8a8d132a 0x191409487af1276 0x166c31687b112ae 0x440dc804314e2) (w 0x1f9c440803910e2 0x14ac5ac85348023 0x97c0e281ad0006 0x25e201cc1950462))) (q (q (w 0x1e54278894f085a 0x169400381a10e62 0x3c00c85930b4e 0x26544ab899d1276) (w 0x4431687b10f5e 0x140c1cf40438566 0x69432081f106c6 0xe40e289390a1a)) (q (w 0x25944ce8995032a 0x1ebc475893b0f6e 0x1ce437581870b26 0x684382825f0316) (w 0x1ec44ab80190b4a 0x2f1a01cc5a70c5a 0x217c28681f109ae 0x6410281870072)))))) (q (q (q (q (q (w 0x1dec00785a70b4a 0x26744b2893b11d6 0x1ebc3dc899512ae 0x18b402187b10f6e) (w 0x10ea01cc3bd0022 0x32c14c83630c82 0x65400f80df0006 0x62c392899d006a)) (q (w 0x1b5c00c81c30da6 0x1ec44ca8957187a 0xf9c04340358c5a 0x73401a80230efa) (w 0x1edc4b2899d032a 0x1a4c0d0870502ce 0x1b5c3fc8019030e 0x16041ee8957187a))) (q (q (w 0x230c46385cb0b16 0x18b43d8899519c6 0x1ec44ab85af10de 0x8e00880390c5a) (w 0x11d418180bd129d 0x5a01ac99f1276 0x32144ba85091782 0x267c49d84750a02)) (q (w 0x135c2c580628073 0x24ec3d889570b5e 0x19443dc877b0f5e 0x1ebc49d8c85129e) (w 0x7c2021c2710aa6 0x2f040c3850d178e 0x135c2788cc9111a 0x10c3fa889b18da)))) (q (q (q (w 0x23ac49d80070046 0x643dc877b0f5e 0x443d889570dae 0x4ac02c40438c5a) (w 0x8e0118043118e 0x62c27b873901d1 0xd72021c1290812 0x350c28482c7047e)) (q (w 0xa4c30e8cc9135e 0x10c1a68531031e 0x267c475893b132a 0x1b5c3dc877b0f5e) (w 0x255c32286430252 0x2654007862f0f62 0x10e31787b1133a 0x18e14984390e51))) (q (q (w 0x10e428c850906b9 0x350c4d7823f031e 0x14cc17a829c810f 0x62c27b80df010e) (w 0x24ec4ce899502ce 0x1b5c3d7899f11d6 0x255c32286430252 0x90a043c62f0f62)) (q (w 0x3324043401f803e 0x26740ee800f010f 0x18bc3d8899512ae 0x25ca05ec0230022) (w 0x7c4b940cb9c26 0x194c2da80e50b16 0x10b40e681d709f6 0x62c3c787050e72))))) (q (q (q (q (w 0x8c445f81670342 0x338c36b8cc91662 0x255c4b2893b0ef6 0x1edc3d787b9132a) (w 0x21ac31681950f62 0x8c00880bd0fea 0xb7c0918024803f 0x255c0ee8086817b)) (q (w 0x29d431781850f62 0x2cc08d81d6810f 0x59c636888d175a 0x332444d86571782) (w 0x267c3bd8aa90dae 0x26344ab80071276 0x350c3d887af0f72 0x21c3fa87190c5e))) (q (q (w 0x7e00f80230022 0x21e46380bd059d 0x8240d1808900f9 0x59c0c4818f0e56) (w 0x130450a82770e52 0x29d446188910a52 0x2cc444f80870256 0x255c00388eb0dae)) (q (w 0x18ac3d887af132a 0x8c00f88c70ff2 0x298a00fc01100a6 0x10a011c5a109b6) (w 0x13f40a44043876e 0x92c11b83170156 0x61c39c80430196 0x324c32283270316)))) (q (q (q (w 0x241c4ca859b1992 0x7c31687b112ae 0x10e424d40438022 0x145c055865702a2) (w 0x25cc2ff85f7031e 0x59c382873900b6 0x33240d0818b030e 0xc9c48381b9076e)) (q (w 0x17203ec59b0c8a 0x16c44285ff0a2e 0x61c449870518da 0x1f4664824b0342) (w 0x324c4838645064e 0x1c546893b133e 0x1edc3d7899512ae 0x166c538862d0f62))) (q (q (w 0x4400f80430372 0x442f680b08023 0x19b41b04011803e 0x1dc00d401f8ba6) (w 0x2fac081401b8172 0x360c25c81410087 0x9141ee89b309d6 0xc644db8c15006e)) (q (w 0x256c2c585dd0d9e 0x135c2d788bf02ce 0x21ac44d8ce3187a 0x1b5c00c800f0036) (w 0x26743928007133e 0x1ec43d7899512ae 0x4402a80b90c5a 0x22c0098042806f))))))) (q (q (q (q (q (q (w 0x1b3c275888d0972 0x59c1228c6d07ba 0x13642c585a5136e 0x3c44d84d70b5e) (w 0x1dec36b80190036 0x1c9400388eb133e 0x1ee44ca8957133a 0x2e431687b10f5e)) (q (w 0x94c01b801100aa 0x14ca007c0110172 0x462d38645041e 0xbbc269811f12f9) (w 0x663d7893b0566 0x6e11a85a902e9 0x16201bc18f00c5 0x132021c0b900ee))) (q (q (w 0x7d4025821b0456 0x6e00d82d911b2 0xb6400d817f0099 0x26401d404d824a) (w 0xee18f827909c2 0x7ea031c5a70465 0x1843e380951572 0x42401d80630c8a)) (q (w 0xee0628177063e 0x1b7c1cf814d096d 0x195427d82aa80c3 0x1f657081650ca6) (w 0x2a3459e8a1d0815 0x1f4c3eb8a2b1572 0x21e6b7859b0faa 0x1362d784d30099)))) (q (q (q (w 0x29d408240898c86 0x52c0628005016a 0x1e445e985c48117 0x2f043298b3100c6) (w 0x1ac44d487d30f96 0xf7425a876d0e4a 0x172c26b84750b02 0x162c635859303ba)) (q (w 0x182031c5ed0212 0x11f400d84d708ea 0x1f0449d86570676 0x6e2f685650112) (w 0x7943bf878900e5 0xa3408c830f19c6 0x1f419d810514ea 0x286418c81370cae))) (q (q (w 0x2cc40b387510b5e 0x6c0838d6f0212 0x3324062805300c6 0x2ae401b8a1480c3) (w 0x59c03087d50fa6 0x42450c8cc91662 0x6c0838d6f026e 0xde062805300c6)) (q (w 0x2b84347821f03e1 0x170453a810504ee 0x2f04329818f0232 0x2ae449d8a1519c6) (w 0x4dc01b87c70f82 0x5dc031801b020e 0x31408480530116 0x3c00dc13b0296))))) (q (q (q (q (w 0x153401d86be806f 0x6cc0f881e70b6a 0x2b7c1a18653184a 0x143af87d3020a) (w 0x3140bb812f000e 0xee080813b0296 0x18603587b51695 0x61c02e82d50209)) (q (w 0x1b5c0848cc91662 0x18e080859b0b5e 0x7dc613806102b1 0x20b4187810f00e2) (w 0x186092834f051a 0x2ac23983490571 0x1b2c12e40718b7e 0x1c638080710bee))) (q (q (w 0x14ac027802f0935 0x69c29989730c3a 0x41413b8071032a 0x291c4d48a8d00c2) (w 0x18c3ea87d71572 0xc6426986e50e7a 0x16bc0b38187007a 0x332459886450c86)) (q (w 0x4042cd81090dae 0x60418c8380805f 0xa3408c88fb0e3a 0x842031c10118da) (w 0x117405b80bb0006 0x16c23985ff057a 0x75c37f82770b36 0x309457081e7052e)))) (q (q (q (w 0x8ec04a82d08007 0xa74193861d0546 0xc0ca871d0a66 0x41413b805d15c2) (w 0x309419d85b500c6 0x1dec32b8bc10ca6 0x26a40cb8a8d1276 0x1f2c55c870b148e)) (q (w 0xbc3e387c90f82 0x3fc09d814b0212 0x288a001c1010b36 0x41c09b8215010e) (w 0xdc080803b0006 0x3c0a580c500a6 0x1446681048007 0x33245988186800b))) (q (q (w 0xa3c175402f8dae 0x31ac06280b909ae 0xc03b813700ee 0xec44fe4037801e) (w 0x16e2ee81190077 0x1c744b9832709f1 0x1e841fd805b032a 0xa40f78a4b07ba)) (q (w 0x135c08485dd0276 0x1dec3e086df1572 0x2cdc3e381970f96 0xdc080859b0172) (w 0x16e00780c50006 0x1f0402d847505f1 0x40400180b9166e 0xe00780c5006e)))))) (q (q (q (q (q (w 0xde1ff843f17c9 0x9b202dc34f14b5 0x43f1405d9c22 0x18e16c82648003) (w 0x2fe400b81270445 0x194c5e085b9178e 0x24ec4c684f102ba 0x1ee43bd898f0f5e)) (q (w 0x331c0b3401789ae 0x264442a40718932 0x134c1414073914a 0x255c3c586430ade) (w 0x21e0c189c480fb 0x127a044c32318c5 0x1f044d4893b019a 0x1c840eb802f0f8e))) (q (q (w 0x242c694402f8e3e 0x265405e824703ba 0x18ac23e87b102ba 0x22040de83b500a6) (w 0xb8c11280b510e6 0x2453a82c902da 0x29d416480550006 0x6c045c0030012)) (q (w 0xc7c04d864a8037 0x135c0838c6b02ee 0x6c05c8077008a 0x29d40b6808b018a) (w 0x31200dc0030012 0x61a022ca4504ea 0x22e61281f10f52 0x25627b81491125)))) (q (q (q (w 0x25204cc01b0569 0x1ec404c80070fd6 0xb8400d82dd0162 0x3c00482c918da) (w 0xb2463680870c56 0x18204ac00f0012 0x262447d8019060a 0xcec4668051016a)) (q (w 0x129409285b517ae 0x288432b8bc109a6 0x57449d822310ee 0x6c05887af131a) (w 0x2de43f3800f0012 0x6631580c9012a 0x51c22985a304a9 0x270426f84e102de))) (q (q (w 0x6443a8a4f04e6 0x21f43f380b10192 0x6604a8b790036 0x11446680ed10e9) (w 0x25443e8019044a 0x6c058800f0012 0x146004800e8033 0x31bc5a981611b5d)) (q (w 0x3c16481b3057e 0x14400c805506b6 0xb24636808680c3 0x18400c8055001e) (w 0xbec446400f80a2 0xd14630401990ae 0x41c23e81b480a3 0x464097827d037a))))) (q (q (q (q (w 0x6c08080c50182 0x52c02980030012 0xba029c00f0276 0x6cc172854d0752) (w 0xbe15981090372 0x4bc2a183b50379 0x16d42df802f015e 0x14c07e804f0f4a)) (q (w 0xc00480c50192 0x52c00d81010b36 0x76a017c00f0276 0x283c2da82570062) (w 0x3f4050802b143a 0x5dc00380050f36 0x11408c812d18da 0x3140a5813b005e))) (q (q (w 0x4042cd80030012 0xda002c00f0036 0x4645448bb5098e 0x6c080859b018a) (w 0x7bc0148a2d119a 0x1f2c55c86df0ef6 0x135c59b87c70f82 0x4042cd80050172)) (q (w 0x3c00d80030012 0xa002c2910007 0x135c1424007847a 0x195c27580928013) (w 0xab2007c33b1872 0x8d410c82611b96 0x85a00dc003024a 0x2a6c67c804b0966)))) (q (q (q (w 0x9412880a70036 0x33dc4618b610162 0xc144862d0f62 0x18cc4768abe8037) (w 0x260028008805f 0x2232018c07310d1 0x108a01bc7e9077e 0xdd444540458452)) (q (w 0x14e32a88df04d2 0x19a02ac7e90011 0x2e2030c0030436 0x441944067877a) (w 0x192a043c00500e7 0x33dc44c40938646 0x36400140958006 0x26e0df80028133))) (q (q (w 0xa840568c590171 0xa2404140a18006 0x8740ad40838006 0x287c52480a7833a) (w 0xc041855100ea 0x2c2e589a28157 0x2a6c57684690b16 0xc2a880ab0632)) (q (w 0xea434683328157 0x194c51e8b5f0b6a 0x227c42684f71106 0x216c4a0884a8167) (w 0x170406882c2816b 0x33243488bc10806 0x224450887070066 0x1ec44ab85ed076e)))))))) (q (q (q (q (q (q (q (w 0x267c05980b50ef6 0x15443d7893b11d6 0x18bc3dc898f1a2e 0x2ee00180ab011a) (w 0x10e430e801102cd 0x9441d481a5186e 0x172c095854b1b86 0x23ac06981a3132a)) (q (w 0x1ec44ab86910f5e 0x10cc0f840bd8c5e 0xba40c385710aea 0x137c322852906ea) (w 0x2f426c800b1186 0x24045ec833f0d22 0x2ec05b827f005e 0x263c68b80b3016a))) (q (q (w 0x1e2c49d88eb133e 0x1ec43d787b912ae 0x1544055808d0c5e 0x1d400140ab8006) (w 0x10e02180aa80eb 0x35423783350339 0x2252055c00301b2 0x2ce45888b5077e)) (q (w 0x10c31687ef011e 0x24ec30780b0816b 0x10c055862d0f5e 0x22c205dc003011a) (w 0x2f63f788b5077e 0x8b405580b50175 0x2ae001808d0512 0x1ac103816904c9)))) (q (q (q (w 0x30e46408d6d18ce 0x2d60018289011e 0x2d402180b30c5d 0x18bc3dc898f1a2e) (w 0x66205dc0ab000e 0x2b7c04540c18092 0x1ec44ab896b0686 0x263c68b87af1276)) (q (w 0x21a062c62d0f72 0x220c6648a3d0c3a 0x4a4062884d09ee 0x345c2cd8a630c8a) (w 0x255c4ca80b10472 0x263c3d7899f0f62 0x2142062c62d0f72 0x225445a8887005e))) (q (q (w 0x2ac0d480bb005f 0x213417d88828197 0xaec4b582f6819b 0x1a1424e84dd17b2) (w 0x29c401180b704fe 0x231c42d889108ea 0x1ec44ab87f9113e 0x18b43d7899f11d6)) (q (w 0xefc0008b9a81a7 0x34c00c80cd006e 0x18b43d788eb133e 0x2ec05580018086) (w 0x2405840198196 0x8d421140bb931a 0x14fc11083a508c6 0x32e00182890c02))))) (q (q (q (q (w 0x25c50f8247014d 0x10c06584c50632 0xc09280190156 0x29e0558043018a) (w 0x29c00381e101a5 0x29e00c80ab0086 0x22c4457829f1889 0xde2062cd0b112a)) (q (w 0x16dc50186bb05d2 0x24ec3d8878b115e 0xc84094862f0f5e 0x342c04a88b1116a) (w 0x263c68b800b09b2 0x1ec44ab82890f72 0x6405380ab0c5e 0x2ac01780030086))) (q (q (w 0x263c68b80b3014e 0x2ac053862f0f72 0x6a42d640198086 0xaa2053c0190086) (w 0x2ae0018289054e 0x2ac13380a90561 0x1ec44ab86450632 0x29c2c588cd0c5a)) (q (w 0xc02180191bea 0x2a4046802e8153 0x10c2d68003014e 0x1c059402f8032) (w 0x18b43d889951926 0x10c00c802f0b16 0x234000802e8033 0x19a000c0030032)))) (q (q (q (w 0xea00cc00504b6 0x2cdc13d402f8bba 0x1ebc4cf87b112ae 0x23405c803b8c5a) (w 0xc02180010032 0x6654080028003 0x8b2021c039118d 0xc14480b5011e)) (q (w 0x23e13f817080cf 0xc2e583c70139 0x8ac5288138814f 0x29c0728025014a) (w 0x272054c0030b96 0x81c0f6409d8b96 0x23ac49d8887112a 0x190c269862f0f5e))) (q (q (w 0x1ec44ab809d0b16 0x2a4477812b0c5e 0x9242a640b38002 0x16042c180670722) (w 0xe0a05ac0b30b96 0x81c599800f0266 0x2e445a864309a6 0x2a6c2d580250b16)) (q (w 0x2252007c0030b52 0x23ac49d8887011e 0x22d431885ed0f5e 0x255c49d80b5001e) (w 0x2cc31887b10f5e 0x2e42b280010152 0x36cc01980b08167 0x334c32284050252)))))) (q (q (q (q (q (w 0x754538859b153e 0x1ec44ab80e50b6a 0x1ebc49d87b7151a 0x19c05c80b30c5a) (w 0xcdc02b4033800a 0x186001821b00c2 0x74a05ac08f1119 0x24ec05a888704fe)) (q (w 0x32e44a88b511d6 0xa2411783590101 0xf1c10380cb0006 0x265464987af0aca) (w 0xcc2c5864309a6 0x2cc31687b112ae 0x982040c0030172 0x81c13382b101de))) (q (q (w 0x134c04080af0006 0x162c32286430632 0x18b43d889570066 0x216a019c0b30002) (w 0x206455886f04de 0x6c3a6808507cd 0x22ac2d38b7105fa 0x16bc26b84ed0ff2)) (q (w 0x255c392899f002e 0x18b43d887af131a 0x403b85ed0066 0x9fc00984528037) (w 0x22442d386850a42 0x2aa412887f9113e 0x5c2d784d709da 0x1ec44ab898d0066)))) (q (q (q (w 0x1dec3d7899f11d6 0x1dc2f6862d0f72 0xbfc45a40138036 0xe445a40179142) (w 0x159400986310f5e 0x4e03b85ed0066 0x6e46380b51135 0x1241f581f90b09)) (q (w 0x18040e3853f0bbe 0xe600183c70512 0x26542cd8c930175 0x220a042c62d0f62) (w 0x2ce00287eb021a 0x24ec05980e3006d 0x6c058862d0f5e 0x23ac49d80330aca))) (q (q (w 0x6e4009862d0f5e 0x308c26140378072 0x11f46a78c4f0c4e 0x26dc2c1803b0722) (w 0xf1c01c80370bba 0x73c00180130066 0x20201bc0130066 0x6741008329077e)) (q (w 0x137418c82a90312 0x8c2cd8a630c8a 0x2440518d170086 0xcc2b282891a3e) (w 0x263c3d889570f5e 0x401b862d0f72 0x8e00180050026 0x6a01dc59b1925))))) (q (q (q (q (w 0xcc2b28023010a 0x18b43d788eb1276 0x32c449f401b8026 0x2bc00d85dd0a8a) (w 0x6e0098001006e 0xcc011c0bd1129 0x6e00d80130c5a 0x6c0a1858b0b5d)) (q (w 0x1ec44ab8037015e 0xcc00080130c5a 0x6e50a88988027 0x4c00d807b022d) (w 0x1ebc4ca88eb0a2a 0x68c0c4862f0f62 0x9c41698cbf03c6 0x401580130aa6))) (q (q (w 0x14a469b80868037 0x136432281291132 0x21a2019c00b1926 0xa24452885504de) (w 0x6240488a150006 0xde0018a1f14e6 0x14a021c08f1115 0x2b7c16281670786)) (q (w 0x265409485291a6e 0x18b43d7893b0f62 0x23ac49d80430642 0x1ec44ca8c930f5e) (w 0x14e009800b0c5a 0xe2c23886d1167d 0x6c051848d0732 0x24ec475803300ea)))) (q (q (q (w 0x1ebc269899512ae 0x2c3168a630f62 0x1d600185530026 0x564627810b185d) (w 0xe340aa838b00ae 0x6c05184c3091a 0x136432284d30632 0xc09280130016)) (q (w 0x12cc01b401b9316 0xe3402b40378006 0x4940518a51091a 0x14c53140578006) (w 0x15a2029c0130016 0x28544688409031a 0x230c44885c3167e 0x4a4190803700a6))) (q (q (w 0x2bb453180330632 0x1ec44ca8c9312ae 0x4009800b0c62 0x1d200dc5ed0036) (w 0xc04021405388fa 0xdc0b3815700a2 0xcc32283190642 0x255c49d88eb1926)) (q (w 0x1ebc26e84db132a 0x2c3168a630f62 0x14c00d85ed0026 0x77c0f4401b8002) (w 0x34dc1628adf02ce 0x24ec45a88af0a52 0xc8c4ca8c930f5e 0x1ec44ab86450642))))))) (q (q (q (q (q (q (w 0xcc0e5800b0c5a 0x18b43d8899512ae 0x4c200dc01b0026 0x49459e80438732) (w 0x2292028c00309a6 0x14e00588bf0496 0xcec1448ae7006d 0x2c427b89af1686)) (q (w 0x265400984c50632 0x18b43d7893b0f62 0x6001801b0002 0x24ec3c580c51169) (w 0x18b43d889570f5e 0x600d80130002 0x6e00183c7003d 0x405c801300b1))) (q (q (w 0x4e26e80928003 0x7e0b3826903d1 0x7a00cc1250031 0x137c1908adf0fde) (w 0x136432288b5115e 0x1f9201bc00b0d22 0x26340ae800905c6 0x221c16d885080b3)) (q (w 0x21bc171885a80eb 0xc53a81be80f7 0x2540ef8dea8103 0x37941d3806707f6) (w 0x10941448247072e 0x81c00183b512ae 0x2160018289045a 0x91c5ef84e90a09)))) (q (q (q (w 0x21e2758cfd076a 0x3cc4f882470289 0xa2456a822d010e 0x175400184eb01ee) (w 0xb408e8289045a 0x81c0018a750106 0x1fbc00480851382 0x20c31587b1131a)) (q (w 0xce4127402d800e 0x25342128bc718ce 0xc103833b050e 0xdc0078066810b) (w 0x1c1c0c38085130a 0x1dec3f786911992 0x225402c89571276 0x18ac3d887af0f72))) (q (q (w 0x1c53a8001005a 0x8842c480e0801f 0x2a6c63e86451252 0x1a4259846f0632) (w 0xc144822d0baa 0x18ac3d88957116a 0x453a800f00f6 0xd43838070801f)) (q (w 0x1fbc04488a1002e 0x18ac3d887af12ae 0x219200bc5ed112a 0x279c2d7402d85c6) (w 0x17542328614806b 0x2fc11a8044806f 0x11a41d286150b6a 0x3ec5fa82b0808b))))) (q (q (q (q (w 0x15241ea824d03a2 0xec435a83a10c0a 0x2c0228a9b00de 0x9c42a983c701a2) (w 0x3c03a40458006 0x23452e80450002 0x19e001800f0002 0xc20c84170261)) (q (w 0x5ec69283cc80df 0x28c037882508d6 0x55a038c00308fa 0x4fc269822b090a) (w 0x209470c833b02c6 0x2c0bc80a31536 0x15e411a407b8006 0xc1d1813109a6))) (q (q (w 0x273411a8042810b 0x1ec04288c302ae 0x175c001847d0016 0x29c03886150b6a) (w 0x19c1388553078e 0x1f0a021c003001e 0x5ec1e680f118a6 0x154c04e8025013e)) (q (w 0x12a012c00304e2 0x7fc2f9817b0eb6 0x185423580691a4a 0x1a60018a9b04e2) (w 0x58c0a787bf02ad 0x32c41d4833b02d6 0x6c42a1838306de 0x66c471872b01ce)))) (q (q (q (w 0x2fdc2d8882509d2 0x942a98a9b00d2 0x3c0338043023a 0xfc32b40698006) (w 0xcec0888505029e 0xfe03584411842 0x25c2035c20704c1 0x4543e085051b7a)) (q (w 0x1ae005806b0b5e 0xce400bc017029d 0x5e403580f1199e 0x7f4023800b007e) (w 0x10c08e80250092 0xdc0338749001e 0x9c42a986150832 0x7442a2403f80d2))) (q (q (w 0x3c4079837b0562 0x2ab402380c700d6 0x108420a82710aa6 0x47401288b5007e) (w 0x1a40338043001e 0x5a400b40498006 0x5e403580f1199e 0xfc20a84210092)) (q (w 0x9445a8069008e 0x19c021800f023a 0xc644f38dea802f 0x175c4d5833b1c32) (w 0x9445a80170b6a 0x19c1388043023a 0x2e642a14017801e 0xf1c1388615003a)))))) (q (q (q (q (q (w 0x76001855308fa 0x12c152822b0911 0x642012c0030a7e 0x16d405f8025046a) (w 0x11f4053800b003a 0x238c0f18075003b 0x5c52e802b01d6 0x9c42a9800f00ce)) (q (w 0x15a00bc0030002 0x2a426c802589a6 0x18ac3d8805912ae 0x31e4443403f8002) (w 0x18ac021c1af0f5e 0x2340d78173007e 0x5c007800116ba 0x1fc058400f8006))) (q (q (w 0x14a00bc003001e 0x1c1c56f84fb003e 0xcc5a18c930d22 0x3c0588cc91676) (w 0x57416d8054803f 0x13dc0584033931a 0x6a45a1803f801e 0x18ac3d780331276)) (q (w 0x400b800f0162 0x5c000808d00ea 0x8ac03040478006 0xc1e380c1104a) (w 0xc051847d0093 0x22544a0888680a7 0x18ac3d7893b0162 0x67c3294055801e)))) (q (q (q (w 0x1541e3803f0066 0x26544ab893b003e 0x11c31587b10f5e 0x3c05881b90002) (w 0xa00bc003002e 0x1c646ae401f9a3e 0xd0c4b5808a8067 0x1a4456f80330076)) (q (w 0x2c4051801f02e6 0x24ec3d88957132a 0x5c000862b0f5e 0x2d7200fc003001e) (w 0x5c000801f000e 0x307418c80aa803f 0x31411385df0fc2 0x1e2c4ab80b10046))) (q (q (w 0x8b43d7893b0f62 0x5c31580430512 0x400f800f112a 0xb4428400f8006) (w 0x7c000800f0047 0xb8c435400f802e 0xf2c432401790ae 0x2b410180b8803f)) (q (w 0xb600780030542 0x1dc00580350171 0x3a01ac00f0067 0x84c229403b84b2) (w 0x11d44b083c9174a 0x135c34885af1252 0x2e43fa888d0e32 0xe6403c403f801e))))) (q (q (q (q (w 0x4c26984db0262 0x142cd8a6f183a 0x2dbc06e803f0006 0x255c4ca800f0172) (w 0x1dec3d7899f0f62 0x36423e862b0f72 0x6c01681b90192 0x27ba009c003001e)) (q (w 0x400d80130076 0x3a009c02d001e 0xd4009802d85e2 0x1dc05781428027) (w 0x255c2d784d90b16 0x2e426b862b0f62 0x4c007809b011a 0xd4016403b8006))) (q (q (w 0x29bc00b402d8076 0x3c05c84d70066 0x60008013005a 0x81c4e084eb00c5) (w 0xb6447088b50676 0x2007c0030002 0x232009c0030536 0xca200bc0030106)) (q (w 0x22bc29480110ce6 0x37ac64988a10252 0x46002800b09b2 0xb63f780091169) (w 0x41738011001e 0x1ec44c68957132a 0x3e46ba80170c56 0x16a008c0030002)))) (q (q (q (w 0xcac1a783810302 0xca460e40178006 0x6ec2cd825109c2 0x7c45081c91162) (w 0x417387ef10ca 0x1431587b7151a 0x35d407f8017011a 0xc00880130002)) (q (w 0x27c0bc8112802f 0x346c0c082b106fe 0x2e44a883550a5a 0x5c00fc0030656) (w 0x4600080110026 0xb9c6498d3700e5 0x14a432181290002 0x26544ab88af000a))) (q (q (w 0xcac00140058f62 0x5e14580028027 0xa01ac2af0005 0xa94001403b8512) (w 0x10e4708002807f 0xa023c0a50005 0x35d400140558542 0x166098800280af)) (q (w 0xa030ccf70005 0x238c00140639b0a 0x1a629f800280cf 0xa035c3c70005) (w 0x130c0014073943e 0x1e6296800280eb 0xa03dc17d0005 0x540014027804e))))))))) (q (q (q (q (q (q (w 0x1fe07a8002802b 0xa041c2950005 0xb0400140858596 0x5c09286268007) (w 0x22600b8b34810f 0x2045c8ff0be5 0x7dc03c408d8112 0x84000408f86a2)) (q (w 0x16c68d80728043 0x2634016405b8026 0x344053402d8c56 0x1ec023805c80e7) (w 0x298a013c0271bde 0x255c013858b009a 0x16c5ae862d0f62 0x400885cb00e6))) (q (q (w 0x37bc0458310804f 0x1a4138806b006e 0x4c00880170aa6 0xec42f240378002) (w 0xc2026c10f0aa2 0x4442a888b016e 0xd4048804d00a2 0x10c03c8d1b0492)) (q (w 0x2c4ca8013002e 0x18ac3d8895709b2 0xc6000803700b6 0x3392021c1b714f5) (w 0x1640af839909d6 0x37bc1a8804301d6 0x49402d80310676 0x1ebc49d89950002)))) (q (q (q (w 0x1ec44ab84d909a6 0x9c01b80110c56 0x18ac3d889570b5e 0x3a013c0270016) (w 0x18aa007c027005a 0x3c0058c1d000a 0x1ac00a4005804e 0x27043e28a9c8017)) (q (w 0x13ac32e8c2f16aa 0x23c00a82411bea 0x3e0008011002e 0x8a4211809700dd) (w 0x1ec11a81910906 0x9e092801700d2 0x82016c0610fa5 0x3fc0074021811a))) (q (q (w 0x190c2698207116a 0x1400980150b16 0x23431587b112ae 0x22c2007c0010042) (w 0x234007802304a6 0x3e01080050022 0x22d445780831161 0x24ec3d8878b000a)) (q (w 0x3c046862b0f5e 0x1601980018002 0x1404682f10001 0x1604880348003) (w 0x16a007c0010211 0x4c1a7882d0116 0x26a4004401180ae 0x3401440098daa))))) (q (q (q (q (w 0x1db40c9818d0e9a 0x31ac06786231452 0x405c84d708ea 0x38641b3807c801b) (w 0x1f4c18c85b50bae 0x1c44a08b1d0c2a 0x4140bb83410276 0x15c02282710aa6)) (q (w 0x41c23e806b0296 0x56000807318d6 0x4dc00a84d705d5 0x204067807318d6) (w 0x190a00ac00100ae 0x25043e98957004a 0x15c0bb814b03ba 0x400a8081020a))) (q (q (w 0x172c24980748043 0x191c26c858b0632 0x144c3e98957170e 0x5401084d709e2) (w 0x41402b81770296 0x46200ac0010102 0x1dc00d8137001a 0x402b8081002a)) (q (w 0x78c075801c801b 0x9c4022802b00ce 0x3400085530296 0x1c02f8104802b) (w 0x5dc0a5800d0186 0x5600080150232 0x1ac01340118022 0x2404380148037)))) (q (q (q (w 0x4140a5800d0186 0x26000800f0022 0x285406d81890009 0x152002cab9156a) (w 0x342e984a907c2 0x4ec03240118012 0x33c00081050186 0x1dc09b801100da)) (q (w 0x4004800d0172 0x402004c00101ae 0x2f74006c0090002 0x5604c80c30023) (w 0xbac061801f019d 0x41405c84d70022 0x3400080090b36 0x41405c81ef002a))) (q (q (w 0x3200ac0090002 0x6a406b401d8b36 0x14f40f1401f8002 0xfc072826b00c6) (w 0x30402380690096 0x14c03580490056 0x400f80d7024a 0x2e00080d70016)) (q (w 0x41400681d9166d 0x5dc005814b0072 0x22400080d70002 0x54a005c00101ae) (w 0x24000800b005e 0x1f042de80408017 0x2cdc26b80bf170e 0x3c23a85010b36)))))) (q (q (q (q (w 0x5dc000814b001a 0x30a00fc0010352 0x3943bd8003056e 0x16d43ec83190642) (w 0x4ec3d28941163a 0x7ac00c81050682 0x2c02781770232 0x3400780010b36)) (q (w 0x400f80fd0296 0x42cd81ee8007 0xc00f800d0012 0x35a001c00101ae) (w 0xe00080030112 0x26dc3d0842100fd 0xa400883dd0186 0x1b7c2ee8007020a))) (q (q (w 0xc05c8b370f82 0x35c00680010012 0x4d400140078002 0x1c004800d0002) (w 0xc00081068007 0x52c0168a22800f 0x400680070076 0xf8c2138adc8017)) (q (w 0x1c1c191803d0eaa 0x315c4ab84011a16 0x2ec41a087d3090a 0x2c082814b042a) (w 0x3400080070012 0x3e001800f003a 0x14743ea81c10009 0x1c06182151446)))) (q (q (w 0xc000800d003a 0x46416b80850012 0x15c061801b016e 0x4dc00581050296) (w 0x3c0bb8013002e 0x400e8003000e 0x2fc00080d7001a 0x2400e814b042a)) (q (w 0x2e4002c0030002 0x12003c00d166e 0x26a409b80150142 0xc000801d000a) (w 0x70f8e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h62 h64 h92 h96 h97 h107 h112 h114 h115 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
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
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u97 Z2528 97) 115) 121)
  have good : Claims4 f s2474167 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3945,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1057,(R u6 Z1914 6),Z2887⟩,⟨⟨(R u1 Z373 1),Z4062,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),Z2154,Z3327⟩,⟨Z599,Z1459,(R u43 Z2394 43),Z3546⟩,⟨(R u1 Z798 1),(R u96 (R Z1635 u92 92) 96),(R (R Z2747 u113 113) u125 125),Z3776⟩⟩,⟨⟨⟨Z162,Z3984,Z162,Z162⟩,(R u70 Z1099 70),(R u70 Z1951 70),(R u57 Z2928 57)⟩,⟨⟨Z460,(R Z4102 u42 42),Z460,Z460⟩,(R Z1295 u58 58),(R (R u43 Z2196 43) u59 59),Z3380⟩,⟨(R u6 Z647 6),(R u62 Z1490 62),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3582⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u97 Z1721 97),(R u62 Z2767 62),Z3830⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4010,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u71 Z1994 71),(R u62 Z3178 62)⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,(R Z1348 u59 59),Z2304,Z3428⟩,⟨Z686,Z1547,(R u115 Z2639 115),Z3645⟩,⟨Z963,(R (R Z1824 u44 44) u52 52),Z2820,Z3873⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4034,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1189 u32 32),Z2034,(R (R Z3259 u123 123) u125 125)⟩,⟨Z554,Z1391,(R u62 (R u48 Z2345 48) 62),Z3483⟩,⟨(R u71 Z723 71),Z1571,Z2693,Z3719⟩,⟨(R Z1002 u92 92),Z1866,(R u115 Z2845 115),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u6 Z1923 6),Z2898⟩,⟨⟨(R u1 Z383 1),Z4068,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1246 121),(R Z2166 u122 122),Z3335⟩,⟨Z609,Z1466,(R u43 Z2401 43),Z3564⟩,⟨Z845,(R u96 (R Z1639 u92 92) 96),(R (R Z2752 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3988,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1105,(R u7 Z1965 7),Z3052⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4110,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R (R Z1317 u92 92) u122 122),Z2269,Z3386⟩,⟨(R u6 Z653 6),(R Z1502 u32 32),(R u57 (R u50 Z2493 50) 57),Z3596⟩,⟨Z909,Z1746,Z2782,Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4016,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u71 Z2002 71),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z527,Z4166,Z527,Z527⟩,(R (R Z1371 u92 92) u123 123),(R Z2323 u125 125),Z3436⟩,⟨(R u7 Z695 7),Z1553,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3654⟩,⟨(R Z975 u52 52),Z1833,(R Z2832 u51 51),Z3877⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4043,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1198 96),Z2049,Z3295⟩,⟨Z566,Z1430,(R (R Z2381 u112 112) u126 126),Z3501⟩,⟨(R u71 Z730 71),Z1576,Z2704,Z3733⟩,⟨Z1017,Z1880,(R u115 Z2850 115),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3971,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1938 70),Z2906⟩,⟨⟨Z421,Z4076,Z421,Z421⟩,Z1269,(R u43 Z2183 43),Z3351⟩,⟨(R (R Z627 u69 69) u73 73),(R Z1477 u125 125),(R (R Z2430 u107 107) u112 112),Z3570⟩,⟨Z856,(R u97 (R u65 Z1679 65) 97),Z2757,Z3820⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3994 u42 42),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u7 Z1973 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u43 Z478 43),(R Z4119 u42 42),(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1321 u92 92) u122 122),Z2276,Z3410⟩,⟨(R u70 Z668 70),Z1512,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3611⟩,⟨(R u115 Z931 115),(R u115 (R u97 Z1775 97) 115),(R (R Z2804 u114 114) u126 126),Z3859⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4021 u42 42),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),Z2011,Z3231⟩,⟨Z533,Z1377,(R Z2328 u125 125),Z3443⟩,⟨(R u7 Z703 7),(R u96 Z1562 96),(R u115 Z2679 115),Z3661⟩,⟨Z980,Z1846,Z2836,Z3881⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4048,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1207 96),(R Z2063 u112 112),(R (R Z3311 u112 112) u126 126)⟩,⟨(R Z576 u92 92),Z1440,(R u48 Z2385 48),Z3510⟩,⟨(R u48 Z746 48),(R u96 Z1615 96),(R Z2722 u61 61),Z3756⟩,⟨(R Z1027 u5 5),Z1886,Z2869,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2910⟩,⟨⟨Z433,Z4085,Z433,Z433⟩,(R Z1291 u58 58),(R (R u43 Z2192 43) u44 44),Z3373⟩,⟨(R u6 Z635 6),Z1481,(R u48 Z2439 48),Z3577⟩,⟨Z866,Z1693,(R u62 Z2762 62),Z3826⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4006,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u7 Z1978 7),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,(R Z1344 u59 59),(R Z2300 u61 61),Z3417⟩,⟨(R u70 Z676 70),(R Z1532 u126 126),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3633⟩,⟨Z951,Z1800,Z2809,Z3863⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4029,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1170,(R u48 Z2022 48),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z550 u44 44),Z1384,(R u48 Z2333 48),Z3470⟩,⟨(R u71 Z714 71),(R u96 Z1566 96),(R u115 Z2683 115),Z3690⟩,⟨Z990,Z1850,Z2840,Z3885⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4054,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u57 Z2083 57),Z3320⟩,⟨Z580,(R Z1451 u61 61),(R u48 (R u43 Z2389 43) 48),Z3519⟩,⟨(R u96 Z771 96),(R u96 Z1628 96),Z2729,Z3761⟩,⟨(R (R Z1051 u69 69) u81 81),(R u97 Z1895 97),(R Z2882 u52 52),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1060 6),(R u6 Z1918 6),Z2890⟩,⟨⟨(R u1 Z377 1),Z4063,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),Z2158,Z3328⟩,⟨(R Z601 u5 5),Z1460,Z2396,Z3547⟩,⟨(R u1 Z802 1),(R u96 (R Z1636 u92 92) 96),(R (R Z2748 u113 113) u125 125),Z3778⟩⟩,⟨⟨⟨Z163,Z3985,Z163,Z163⟩,(R u70 Z1100 70),Z1952,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z463,Z4104,Z463,Z463⟩,Z1301,Z2263,Z3382⟩,⟨(R u6 Z648 6),(R u62 Z1491 62),(R (R u48 Z2459 48) u64 64),Z3589⟩,⟨Z898,(R u97 Z1724 97),(R u62 Z2768 62),Z3831⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4013,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u71 Z1997 71),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z4161,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1359,Z2306,Z3432⟩,⟨(R u7 Z688 7),Z1549,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3651⟩,⟨Z972,(R (R Z1825 u44 44) u52 52),Z2821,Z3874⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4036,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1191 96),Z2038,(R (R Z3260 u123 123) u125 125)⟩,⟨Z557,Z1395,Z2360,Z3491⟩,⟨(R u71 Z726 71),Z1572,(R Z2699 u114 114),Z3721⟩,⟨(R Z1003 u92 92),(R (R Z1874 u5 5) u33 33),Z2846,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3957 u42 42),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u6 Z1071 6),(R u6 Z1924 6),Z2900⟩,⟨⟨(R u1 Z385 1),Z4072,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1249 121),(R Z2167 u122 122),Z3337⟩,⟨Z610,Z1468,Z2422,Z3566⟩,⟨Z847,(R u97 (R u65 Z1670 65) 97),Z2753,Z3803⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3991,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1110,(R u7 Z1967 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4112,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R (R Z1318 u92 92) u122 122),(R (R Z2270 u107 107) u112 112),Z3388⟩,⟨(R u70 Z661 70),(R u96 Z1508 96),(R u57 (R u50 Z2497 50) 57),Z3602⟩,⟨(R Z921 u51 51),(R u43 Z1751 43),Z2783,Z3839⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4017,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1150 71),(R u71 Z2003 71),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨Z528,(R (R Z1372 u92 92) u123 123),(R Z2325 u125 125),Z3437⟩,⟨(R u7 Z697 7),(R Z1555 u32 32),(R (R u115 Z2645 115) u123 123),Z3656⟩,⟨(R Z976 u52 52),Z1837,(R u115 Z2833 115),Z3878⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4044,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u96 Z1200 96),(R Z2059 u112 112),(R u96 Z3297 96)⟩,⟨Z568,Z1431,Z2382,Z3505⟩,⟨(R u71 Z732 71),Z1578,Z2706,Z3735⟩,⟨Z1019,Z1881,Z2856,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3973,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1940 70),Z2907⟩,⟨⟨Z422,Z4078,Z422,Z422⟩,Z1274,(R u43 Z2185 43),Z3352⟩,⟨(R (R Z628 u69 69) u73 73),(R Z1478 u125 125),(R (R Z2431 u107 107) u112 112),Z3572⟩,⟨(R u50 Z858 50),(R u97 (R u65 Z1681 65) 97),(R u62 (R u50 Z2758 50) 62),Z3823⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3997,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R u7 Z1974 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z480,(R Z4120 u42 42),Z480,Z480⟩,Z1322,Z2283,Z3412⟩,⟨(R u70 Z670 70),Z1513,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3613⟩,⟨(R u115 Z933 115),(R u115 Z1778 115),(R (R Z2805 u114 114) u126 126),Z3860⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4023,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1156 71),(R u48 Z2016 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z535,Z1378,Z2329,Z3446⟩,⟨(R u7 Z704 7),(R u96 Z1563 96),(R u115 Z2680 115),Z3663⟩,⟨Z981,Z1847,(R u115 Z2837 115),Z3882⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4049,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,Z2064,Z3317⟩,⟨(R Z577 u92 92),Z1442,(R u48 Z2386 48),Z3512⟩,⟨(R u48 Z752 48),(R u96 Z1617 96),(R Z2724 u61 61),Z3758⟩,⟨Z1032,(R u97 Z1889 97),Z2875,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2911⟩,⟨⟨(R Z443 u42 42),Z4086,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1292 u58 58),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3375⟩,⟨(R u6 Z638 6),Z1486,(R u48 Z2444 48),Z3578⟩,⟨Z882,(R u50 Z1705 50),(R u62 (R u50 Z2764 50) 62),Z3827⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4007,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1127 7),(R u71 Z1988 71),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u43 Z490 43),Z4137,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1345 u59 59),(R Z2301 u61 61),Z3422⟩,⟨(R u70 Z677 70),Z1534,(R u115 Z2626 115),Z3635⟩,⟨Z952,Z1803,Z2810,Z3864⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4031,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1176,Z2023,Z3247⟩,⟨(R Z551 u44 44),Z1385,(R u62 Z2337 62),Z3472⟩,⟨(R u71 Z717 71),(R u96 Z1567 96),Z2690,Z3696⟩,⟨(R Z998 u92 92),Z1851,Z2841,Z3886⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4058,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),(R u121 Z2096 121),Z3321⟩,⟨Z586,(R Z1452 u61 61),(R u48 Z2390 48),Z3522⟩,⟨(R u96 Z777 96),(R u96 Z1629 96),Z2730,Z3762⟩,⟨(R (R Z1053 u69 69) u81 81),Z1905,(R Z2883 u64 64),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3949,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1063 6),(R u6 Z1920 6),Z2893⟩,⟨⟨(R u1 Z379 1),Z4065,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),Z2161,Z3331⟩,⟨(R Z602 u5 5),Z1462,Z2398,Z3550⟩,⟨(R u1 Z804 1),(R u96 Z1637 96),(R Z2750 u125 125),Z3780⟩⟩,⟨⟨⟨Z164,Z3986,Z164,Z164⟩,(R u70 Z1102 70),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z466,Z4108,Z466,Z466⟩,Z1303,Z2264,Z3384⟩,⟨(R u6 Z650 6),(R u62 Z1499 62),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3591⟩,⟨Z900,Z1730,(R u62 (R u50 Z2770 50) 62),Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4014,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u71 Z1999 71),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z4162,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,Z1362,Z2311,Z3433⟩,⟨(R u7 Z691 7),Z1550,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3652⟩,⟨(R Z973 u52 52),Z1830,(R Z2829 u51 51),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4037 u42 42),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1193,Z2040,(R Z3261 u125 125)⟩,⟨Z560,(R Z1400 u32 32),Z2362,Z3498⟩,⟨(R u71 Z727 71),Z1573,Z2700,Z3722⟩,⟨Z1004,(R (R Z1875 u5 5) u33 33),Z2847,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3961,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1925 6),Z2902⟩,⟨⟨(R u1 Z386 1),Z4073,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1255 121),(R Z2168 u122 122),Z3339⟩,⟨Z616,Z1471,Z2424,Z3568⟩,⟨(R u50 Z849 50),(R u97 (R u65 Z1673 65) 97),(R u50 Z2754 50),Z3806⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3992,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u7 Z1113 7),(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,(R Z4114 u42 42),Z474,Z474⟩,(R (R Z1319 u92 92) u122 122),(R (R Z2271 u107 107) u112 112),Z3390⟩,⟨(R u70 Z664 70),(R u96 Z1509 96),(R u50 Z2548 50),Z3606⟩,⟨(R Z924 u51 51),(R (R Z1769 u33 33) u51 51),(R (R Z2800 u114 114) u126 126),Z3854⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4018,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),(R u71 Z2004 71),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z529,(R (R Z1373 u92 92) u123 123),(R Z2326 u125 125),Z3439⟩,⟨(R u7 Z700 7),(R Z1558 u32 32),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3658⟩,⟨(R Z977 u52 52),Z1839,Z2834,Z3879⟩⟩,⟨⟨⟨Z315,Z4045,Z315,Z315⟩,Z1202,(R Z2061 u112 112),(R u96 Z3299 96)⟩,⟨Z571,Z1434,(R u48 (R u43 Z2383 43) 48),Z3508⟩,⟨Z735,Z1579,Z2712,Z3737⟩,⟨Z1022,(R u97 Z1883 97),Z2859,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2908⟩,⟨⟨Z424,(R Z4079 u42 42),Z424,Z424⟩,Z1280,(R u43 Z2188 43),Z3353⟩,⟨(R (R Z631 u69 69) u73 73),(R Z1479 u125 125),(R (R Z2433 u107 107) u112 112),Z3574⟩,⟨(R u50 Z860 50),(R u97 (R u65 Z1684 65) 97),(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3998,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1122 7),(R u7 Z1976 7),Z3095⟩,⟨⟨(R u43 Z481 43),(R Z4122 u42 42),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1328,(R Z2297 u61 61),Z3413⟩,⟨(R u70 Z673 70),(R u96 Z1518 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3620⟩,⟨(R u115 Z942 115),(R u115 (R u97 Z1784 97) 115),Z2806,Z3861⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4027,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1158,Z2017,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z539,Z1379,(R u48 Z2331 48),Z3467⟩,⟨(R u7 Z706 7),(R u96 Z1564 96),(R u115 Z2681 115),Z3670⟩,⟨Z984,Z1848,(R u115 Z2838 115),Z3883⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4051,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R u57 (R u43 Z2076 43) 57),Z3318⟩,⟨(R Z578 u92 92),Z1445,(R u48 (R u43 Z2387 43) 48),Z3514⟩,⟨(R Z760 u32 32),(R u96 Z1622 96),(R Z2725 u61 61),Z3759⟩,⟨Z1039,(R u97 Z1890 97),(R (R Z2880 u52 52) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R u57 Z2926 57)⟩,⟨⟨(R Z446 u42 42),Z4087,(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1293 u58 58),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3376⟩,⟨(R u6 Z641 6),Z1487,(R u48 Z2450 48),Z3579⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R (R Z1715 u33 33) u42 42),(R u50 Z2765 50),Z3828⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4008,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u43 Z493 43),Z4139,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1346 u59 59),(R Z2302 u61 61),Z3424⟩,⟨(R u70 Z679 70),Z1545,(R u115 Z2627 115),Z3641⟩,⟨Z954,(R (R Z1820 u44 44) u52 52),Z2814,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4032,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1184 u32 32),(R u48 Z2025 48),Z3257⟩,⟨(R Z552 u44 44),Z1389,(R u62 Z2339 62),Z3473⟩,⟨(R u71 Z720 71),(R u96 Z1569 96),Z2691,Z3716⟩,⟨(R Z999 u92 92),Z1852,(R u115 Z2843 115),Z3895⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4059,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R u121 (R u97 Z2098 97) 121),Z3322⟩,⟨Z590,(R Z1453 u61 61),(R u48 Z2392 48),Z3524⟩,⟨(R Z787 u112 112),(R u96 Z1633 96),Z2736,Z3763⟩,⟨(R (R Z1055 u69 69) u81 81),(R u6 Z1909 6),(R (R Z2884 u52 52) u64 64),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3951,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1067 6),(R u6 Z1921 6),Z2896⟩,⟨⟨(R u1 Z382 1),(R Z4066 u42 42),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1235 57),(R Z2164 u122 122),Z3333⟩,⟨(R Z604 u5 5),Z1465,(R u43 Z2399 43),Z3563⟩,⟨Z814,(R u96 (R Z1638 u92 92) 96),(R (R Z2751 u113 113) u125 125),Z3782⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,(R u70 Z1103 70),(R u7 Z1962 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4109,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1312,Z2265,Z3385⟩,⟨(R u6 Z651 6),(R u62 Z1500 62),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3593⟩,⟨Z903,(R (R Z1745 u66 66) u114 114),(R u62 (R u50 Z2771 50) 62),Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4015,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u71 Z2000 71),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z4164,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,(R (R Z1370 u92 92) u123 123),Z2317,Z3434⟩,⟨(R u7 Z694 7),Z1552,(R u115 (R Z2643 u113 113) 115),Z3653⟩,⟨(R Z974 u52 52),Z1832,(R Z2831 u51 51),Z3876⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4039,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1194 96),Z2043,(R (R Z3263 u123 123) u125 125)⟩,⟨Z564,Z1428,(R (R Z2379 u112 112) u126 126),Z3500⟩,⟨(R u71 Z729 71),Z1575,Z2703,Z3724⟩,⟨Z1013,(R u97 Z1879 97),(R u115 Z2849 115),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3969,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u70 Z1935 70),Z2903⟩,⟨⟨Z391,Z4074,Z391,Z391⟩,(R (R Z1263 u73 73) u81 81),(R Z2169 u122 122),Z3341⟩,⟨Z622,(R Z1476 u125 125),(R (R Z2429 u107 107) u112 112),Z3569⟩,⟨(R u50 Z854 50),(R u97 (R u65 Z1675 65) 97),(R u62 Z2755 62),Z3818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3993 u42 42),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u7 Z1971 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z477,(R Z4118 u42 42),Z477,Z477⟩,(R Z1320 u122 122),(R (R Z2274 u107 107) u112 112),Z3405⟩,⟨(R u70 Z667 70),(R u96 Z1510 96),(R u50 Z2560 50),Z3610⟩,⟨Z929,(R u97 Z1773 97),(R (R Z2801 u114 114) u126 126),Z3858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4020,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),Z2005,Z3211⟩,⟨Z532,(R Z1374 u123 123),(R Z2327 u125 125),Z3441⟩,⟨(R u7 Z701 7),(R u96 Z1561 96),(R u115 Z2678 115),Z3660⟩,⟨Z978,Z1840,Z2835,Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4047,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1204 96),(R Z2062 u112 112),(R u96 Z3308 96)⟩,⟨(R Z574 u92 92),Z1436,(R u48 Z2384 48),Z3509⟩,⟨Z739,Z1586,(R Z2721 u61 61),Z3739⟩,⟨(R Z1025 u5 5),(R u97 Z1884 97),Z2862,(R Z3917 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2909⟩,⟨⟨Z427,Z4081,Z427,Z427⟩,Z1290,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3372⟩,⟨Z633,(R Z1480 u125 125),(R u48 Z2437 48),Z3575⟩,⟨(R u50 Z863 50),(R (R u97 Z1687 97) u113 113),(R u62 Z2761 62),Z3825⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4005,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1124 7),(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u43 Z484 43),Z4135,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1334,(R Z2299 u61 61),Z3415⟩,⟨(R u70 Z674 70),(R u96 Z1519 96),(R (R u50 Z2566 50) u58 58),Z3632⟩,⟨(R (R Z945 u67 67) u81 81),Z1799,Z2808,Z3862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4028,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u48 Z2019 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z549 u44 44),Z1383,(R u62 (R u48 Z2332 48) 62),Z3469⟩,⟨Z709,(R u96 Z1565 96),(R u115 Z2682 115),Z3689⟩,⟨Z989,Z1849,(R u115 Z2839 115),Z3884⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4052 u42 42),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u57 (R u43 Z2080 43) 57),Z3319⟩,⟨(R Z579 u92 92),(R Z1450 u61 61),(R u48 (R u43 Z2388 43) 48),Z3517⟩,⟨(R u96 Z768 96),(R u96 Z1623 96),(R Z2726 u61 61),Z3760⟩,⟨Z1045,Z1892,(R (R Z2881 u52 52) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨Z161,Z3983,Z161,Z161⟩,(R u70 Z1097 70),(R u70 Z1950 70),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,(R Z1294 u58 58),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3378⟩,⟨(R u6 Z644 6),(R u62 Z1488 62),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3581⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u97 Z1720 97),(R u50 Z2766 50),Z3829⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4009,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u71 Z1993 71),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R Z1347 u59 59),Z2303,Z3425⟩,⟨Z682,Z1546,(R u115 Z2630 115),Z3642⟩,⟨Z962,(R (R Z1823 u44 44) u52 52),Z2815,Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4033,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1187 u32 32),(R u48 Z2028 48),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z553 u44 44),Z1390,(R u62 (R u48 Z2343 48) 62),Z3481⟩,⟨(R u71 Z721 71),(R u96 Z1570 96),Z2692,Z3718⟩,⟨(R Z1001 u92 92),Z1860,(R u115 Z2844 115),Z3899⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4060,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),(R u121 (R u97 Z2107 97) 121),Z3323⟩,⟨Z596,(R Z1454 u61 61),(R u43 Z2393 43),Z3545⟩,⟨(R u1 Z795 1),(R u96 (R Z1634 u92 92) 96),Z2742,Z3775⟩,⟨(R (R Z1056 u69 69) u81 81),(R u6 Z1912 6),(R (R Z2885 u52 52) u64 64),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
