import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 4094042157) (lf 106115691323553) (lf 61029942616103)) (node (node (lf 10671562899) (lf 3187075) (lf 10671562899) (lf 10671562899)) (lf 12148170915) (lf 129206375243971) (lf 69826438324271)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 123709890977997) (lf 3244303))) (node (node (node (lf 630813) (lf 3490133) (lf 630813) (lf 630813)) (lf 1433647) (lf 15235326147) (lf 15638257865)) (node (node (lf 84628054252200188107194376) (lf 92369177608216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101716973740181) (lf 6241755205) (lf 140203773485231)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405299277976) (lf 53332287332425) (lf 140754603065534)) (node (lf 1035927981128999074) (lf 35738356244535) (lf 8265136760400524181660) (lf 3244315))) (node (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 1646787) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 12819292327) (lf 6376005711) (lf 17248886993)) (node (node (lf 1008911880453079196) (lf 138551887888456) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 52232909905995) (lf 17249050849)) (node (lf 101716705222821) (lf 106115691405471) (lf 53332690018337) (lf 3195179))) (node (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 99135754527527676485861384) (lf 68726792478797)) (node (node (lf 6241394717) (lf 109963242962996) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 1513262256791076940) (lf 66527500640313)) (node (node (lf 15235113123) (lf 1835104) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 68725987057755) (lf 3416479)) (node (lf 102815948431523) (lf 9371810785588751548574) (lf 1859683) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 9445602264933595545776) (lf 1612345848116297766)) (node (node (lf 1302681) (lf 3416479) (lf 1302681) (lf 1302681)) (lf 12282388627) (lf 129207314800843) (lf 16040943847)) (node (node (lf 4228112411) (lf 139650191573046) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 12544200349672429731908) (lf 140754468831452)) (node (lf 10847144912193109418018) (lf 139101174472885) (lf 139103053766869) (lf 3490067))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 1613893) (lf 16712016073)) (node (node (lf 12416393353) (lf 105563317338136) (lf 12416393353) (lf 12416393353)) (lf 846777897163571348) (lf 13758980293) (lf 17248936173)) (node (node (lf 10625756950164884652056) (lf 126456722931776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638576050203) (lf 48933972287513) (lf 17249067261)) (node (lf 26940786663461) (lf 35738356211743) (lf 53332690034767) (lf 3211553))) (node (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1892553) (lf 13355938164155175485482)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 7449862223) (lf 1153052362330144944)) (node (node (lf 2885984291) (lf 1736788) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 17249018049)) (node (lf 6789194545579406164104) (lf 140200686117047) (lf 12986944728738600517664) (lf 3211569))) (node (node (node (lf 10182981059645553156114) (lf 3391859) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 864788446912544936) (lf 15638077641) (lf 16980484331)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023593) (lf 15101206735) (lf 1693419987324829752)) (node (node (lf 29140078370853) (lf 138553498501216) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 51133398294557) (lf 3547567)) (node (lf 129204361715875) (lf 1581121) (lf 7181459523) (lf 3440955)))) (node (node (node (node (lf 40134926082057) (lf 3490127) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 9445602263833815416992) (lf 1071984270166999206)) (node (node (lf 1499295) (lf 3539325) (lf 1499295) (lf 1499295)) (lf 1482805) (lf 1679437) (lf 17114718439)) (node (node (lf 1319071) (lf 123157785346106) (lf 1319071) (lf 1319071)) (lf 136902151184553) (lf 12544200349672429617172) (lf 139104060407996)) (node (lf 100617059377319) (lf 139100905971869) (lf 123709890928845) (lf 3277077))) (node (node (node (lf 148439304618014) (lf 3277149) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 1459208065542299714) (lf 1117020816129196200)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 14832771277) (lf 17248936145)) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (lf 11584825526706189451290) (lf 66526963769369) (lf 141304358969569)) (node (lf 89462576903014139050622984) (lf 69823216705591) (lf 69825498701855) (lf 3227941))) (node (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 1892559) (lf 131407411962027)) (node (node (lf 981886983818403986) (lf 126455112319016) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558553) (lf 16040730831) (lf 1153051262549885104)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 14765744330) (lf 3162371)) (node (lf 8560118009301034123400) (lf 105015911309471) (lf 123709890896033) (lf 3424565))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 1663051) (lf 139104127639725)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 15101206729) (lf 17181909176)) (node (node (lf 99517413499043) (lf 2031736) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3178765)) (node (lf 1053937981860438178) (lf 35738221944865) (lf 15504007363) (lf 3277119)))) (node (node (node (node (lf 11275534473) (lf 3277139) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 5570650179) (lf 57731273269289)) (node (node (lf 48930482233365) (lf 3441023) (lf 48930482233365) (lf 48930482233365)) (lf 11363464596172608782356) (lf 7315497035) (lf 17114718383)) (node (node (lf 1564831) (lf 136351925076026) (lf 1564831) (lf 1564831)) (lf 9150449853405433594024) (lf 14765695124) (lf 210015244632126)) (node (lf 127005338427555) (lf 9298023808194401632412) (lf 139103322218653) (lf 3490073))) (node (node (node (lf 13825851550) (lf 3408225) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 112163609419970) (lf 59930565173323)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103861798) (lf 15906611405) (lf 15906709713)) (node (node (lf 123708011454621) (lf 1638472) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 52233044189267) (lf 141304358772929)) (node (lf 89464347826477860678565896) (lf 69823216672799) (lf 1843297) (lf 3408169))) (node (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 57729259970569) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 139649252048936) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 1712209) (lf 203416228479026)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 14698496154) (lf 3227907)) (node (lf 10994520702001000833058) (lf 140200551833775) (lf 140752589652128) (lf 3359031))) (node (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 12684861589) (lf 116560447045686) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 5704933395) (lf 68726792364093)) (node (node (lf 98967590576290) (lf 139653412798566) (lf 98967590576290) (lf 98967590576290)) (lf 139101174472891) (lf 68725718556749) (lf 3293453)) (node (lf 3020251173) (lf 11806208974138999439392) (lf 1053968771877191842) (lf 3440961))))) (node (node (node (node (node (lf 548883) (lf 3408201) (lf 548883) (lf 548883)) (lf 7315267629) (lf 141300197728433) (lf 61029808365607)) (node (node (lf 12282175635) (lf 3219847) (lf 12282175635) (lf 12282175635)) (lf 12148170899) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 48933972369429) (lf 141304224653533)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 139103322218715) (lf 3260687))) (node (node (node (lf 147339658756124) (lf 3539285) (lf 147339658756124) (lf 147339658756124)) (lf 3288719403) (lf 1663171) (lf 15638257833)) (node (node (lf 10805780629) (lf 98966247473176) (lf 10805780629) (lf 10805780629)) (lf 99517816152213) (lf 7315497029) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 119859653066816) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 66526963769429) (lf 17181958334)) (node (lf 1035927981531660455) (lf 35738356244527) (lf 9298167940976811344028) (lf 3277083))) (node (node (node (lf 5570256915) (lf 3309923) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 15503794371) (lf 13355938164705535475754)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530086) (lf 7449747535) (lf 17248886961)) (node (node (lf 1008911880453079192) (lf 139651399532616) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 102816351084699) (lf 52232909905947) (lf 17249050817)) (node (lf 128104984289445) (lf 140200686117051) (lf 53332555800657) (lf 3260715))) (node (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 11879686313) (lf 14027399365) (lf 68726792478765)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 114912858317001) (lf 206716307046488)) (node (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977645) (lf 53332555816989) (lf 3449251)) (node (lf 129204227498147) (lf 9371810785588751483038) (lf 7181492323) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 9445602264933595545760) (lf 1612349146718330918)) (node (node (lf 1499289) (lf 3441021) (lf 1499289) (lf 1499289)) (lf 12550824099) (lf 129207314768067) (lf 17114718443)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 12544200349672429731860) (lf 140754468831420)) (node (lf 96218610196643) (lf 139101174472877) (lf 121510733455517) (lf 3178773))) (node (node (node (lf 13691617436) (lf 3440987) (lf 13691617436) (lf 13691617436)) (lf 3154468903) (lf 46734143692867) (lf 16712016041)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (lf 828761849185206420) (lf 14832738507) (lf 16040960209)) (node (node (lf 10625756967207516225564) (lf 128655746220096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11584834534455804051498) (lf 66526426865689) (lf 141304359002337)) (node (lf 26940786663433) (lf 69823350956087) (lf 69825498701915) (lf 3277089))) (node (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 1695939) (lf 131407546245347)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 12322920488879407095882) (lf 1071986469257216176)) (node (node (lf 6644080675) (lf 126458065109076) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 12765561280206010400794) (lf 141303956119745)) (node (lf 8560118009301034123428) (lf 140200686117039) (lf 12986944728738600452128) (lf 3309873))) (node (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 14027399305) (lf 15906726093)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 123709085556937) (lf 1693419987324829752)) (node (node (lf 1315075283132653602) (lf 139653010145376) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 68723570810925) (lf 68725718605901) (lf 3383707)) (node (lf 129205167055019) (lf 35738356260913) (lf 7181459491) (lf 3522875)))) (node (node (node (node (lf 145140366901257) (lf 3178833) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 1597507) (lf 1908841)) (node (node (lf 100066162573458) (lf 3359103) (lf 100066162573458) (lf 100066162573458)) (lf 33538661834773) (lf 5436448843) (lf 16040911055)) (node (node (lf 12819112095) (lf 1523770) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 121510330671253) (lf 2089087)) (node (lf 127005338443943) (lf 7084401006900703232156) (lf 139103322218709) (lf 3375385))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 117111478853827) (lf 1925227)) (node (node (lf 50031738740763) (lf 1245208) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 15906513101) (lf 17248936113)) (node (node (lf 123708011454623) (lf 116561655005256) (lf 123708011454623) (lf 123708011454623)) (lf 11584834533905444192282) (lf 66526426767385) (lf 141304358969537)) (node (lf 89464347826477860678582308) (lf 69823216705583) (lf 69825364451407) (lf 3162407))) (node (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (lf 1369121227842879528) (lf 126457663258818) (lf 129207851638955)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 1695947) (lf 811091)) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 14765744282) (lf 3187075)) (node (lf 8560118009301034107016) (lf 140200551866551) (lf 141302345474209) (lf 3473717))) (node (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 58829040083011) (lf 16980484301)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 1008921229322191048) (lf 16712007864)) (node (node (lf 99517413531813) (lf 2064508) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 53332555767837) (lf 3195149)) (node (lf 1053944578930204834) (lf 11806208975238779568176) (lf 15504007331) (lf 3350935)))) (node (node (node (node (lf 13423018121) (lf 3375445) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 6644392003) (lf 66527500509225)) (node (node (lf 10330573028833030774804) (lf 3473791) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 11363446580124630417428) (lf 5436448837) (lf 140203773485287)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 9150449853405433594008) (lf 14295793812) (lf 210015244501054)) (node (lf 127005875298467) (lf 9298010295745849426076) (lf 139103053717709) (lf 3522841))) (node (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 116561655931074) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711974) (lf 8707854109071898132676) (lf 15906709681)) (node (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 52233044189259) (lf 17249050873)) (node (lf 97318121824421) (lf 96111964126363120197550110) (lf 53332690051161) (lf 3424553))) (node (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 12101532535098593321028) (lf 1062978719843958954)) (node (node (lf 6241361947) (lf 100067638165556) (lf 6241361947) (lf 6241361947)) (lf 35737953542185) (lf 53331750412361) (lf 1859763)) (node (node (lf 12013854883) (lf 136354072559706) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 1810525) (lf 3260675)) (node (lf 10994736874783114616866) (lf 140200551833759) (lf 1153045214430625952) (lf 3408183))) (node (node (node (lf 810733705035423890) (lf 3473785) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840787) (lf 12175328513094859710530) (lf 69826438324327)) (node (node (lf 14832345237) (lf 119858981978166) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 6107586627) (lf 208915598770268)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 68725718556701) (lf 3326221)) (node (lf 4094009387) (lf 106115691421881) (lf 1892455) (lf 3522881))))) (node (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (lf 4094009381) (lf 106115288670369) (lf 1612349146718330978)) (node (node (lf 1253523) (lf 3375485) (lf 1253523) (lf 1253523)) (lf 12550856883) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 51132995624981) (lf 141304224522429)) (node (lf 56628540203047) (lf 106115557138605) (lf 123709890977949) (lf 3293455))) (node (node (node (lf 1417373) (lf 3178841) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1859779) (lf 136904835915945)) (node (node (lf 12416393365) (lf 100065759117336) (lf 12416393365) (lf 12416393365)) (lf 103915996881045) (lf 7315628109) (lf 140203773452463)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399003) (lf 53332287332377) (lf 140754603065534)) (node (lf 1035927981531652258) (lf 35738356244511) (lf 9298167940976811278492) (lf 3522845))) (node (node (node (lf 10109185075051814354963) (lf 3359079) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12819226791) (lf 1695945) (lf 13355938164705535279146)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 6375989323) (lf 15638077617)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 141304224555201)) (node (lf 128105521160357) (lf 106115691372719) (lf 53332555800609) (lf 3309867))) (node (node (node (lf 10182836931263069331474) (lf 3482023) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12953460909) (lf 15638012101) (lf 1639370194860736556)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14027448525) (lf 206716307046456)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 51133398294605) (lf 3482023)) (node (lf 129205167038635) (lf 9371810785588483047582) (lf 6913024067) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 9445602264933595480224) (lf 1612349146651181094)) (node (node (lf 1302675) (lf 3473789) (lf 1302675) (lf 1302675)) (lf 12550824083) (lf 981897982156300482) (lf 16040943823)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 12544182333624451366932) (lf 140754468700348)) (node (lf 100616656707747) (lf 139101174472861) (lf 139103053766861) (lf 3195157))) (node (node (node (lf 385055) (lf 3490139) (lf 385055) (lf 385055)) (lf 4228243499) (lf 46734412128323) (lf 15638012073)) (node (node (lf 828750302635262088) (lf 116558433779736) (lf 828750302635262088) (lf 828750302635262088)) (lf 846776247694688404) (lf 15906480331) (lf 17248936169)) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051482) (lf 66526963769417) (lf 141304359002305)) (node (lf 57727649128487) (lf 69823350956079) (lf 53332690034719) (lf 3178789))) (node (node (node (lf 1269907) (lf 3539303) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 15503843523) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 14027448523) (lf 1153052362329948336)) (node (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 17248821441)) (node (lf 8560081976655523119240) (lf 140200686117023) (lf 12986944728738332016672) (lf 3375413))) (node (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 128106595131529) (lf 15906726061)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 14027432137) (lf 17181909224)) (node (node (lf 95119098552483) (lf 1884262) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 68725718605853) (lf 3178761)) (node (lf 129205167022243) (lf 35738356260897) (lf 13060772241828601151522) (lf 3178813)))) (node (node (node (node (lf 145140367032329) (lf 3211601) (lf 145140367032329) (lf 145140367032329)) (lf 12685025453) (lf 5033730115) (lf 66527500755017)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 5167996997) (lf 16040911023)) (node (node (lf 1302683) (lf 126456320278586) (lf 1302683) (lf 1302683)) (lf 136901614182553) (lf 14765695172) (lf 69826438225983)) (node (lf 127005875314855) (lf 9298023808194401697964) (lf 123709890928797) (lf 3408153))) (node (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 117111747289283) (lf 61030211084363)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103861810) (lf 14832738501) (lf 16040730801)) (node (node (lf 106113677893785) (lf 119860189937736) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 12691792317210304249880) (lf 17249067233)) (node (lf 89464347826474012186542088) (lf 69823216705567) (lf 69825364451359) (lf 3309863))) (node (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (lf 1369129474381430828) (lf 1646665) (lf 1071986469458690250)) (node (node (lf 2214830107) (lf 136350717116456) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 16040714443) (lf 811059)) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 120960977551514) (lf 3195139)) (node (lf 1400875) (lf 140200551866543) (lf 140752589652176) (lf 3506485))) (node (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 58829979623499) (lf 16980484269)) (node (node (lf 12684894365) (lf 105565330604086) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 6107603027) (lf 140754200363192)) (node (node (lf 94569275629730) (lf 2080894) (lf 94569275629730) (lf 94569275629730)) (lf 106115557187757) (lf 68725987057741) (lf 3244301)) (node (lf 1417261) (lf 11806208975238779568160) (lf 15772442819) (lf 3375425)))) (node (node (node (node (lf 13423149193) (lf 3391829) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 1614019) (lf 1621361843598311496)) (node (node (lf 10330573028832560971784) (lf 3506559) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 11363464594523139899412) (lf 6241787981) (lf 131407411994799)) (node (node (lf 53328528793625) (lf 139650460008506) (lf 53328528793625) (lf 53328528793625)) (lf 9150418326558640242840) (lf 120960574849172) (lf 1720444884026638398)) (node (lf 127005875364007) (lf 9298023808193998979228) (lf 139103053717661) (lf 3162395))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 116561924366530) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 12416639155) (lf 1695823) (lf 17248919761)) (node (node (lf 864779649745649816) (lf 128656283091016) (lf 864779649745649816) (lf 864779649745649816)) (lf 105015911276715) (lf 51133398278219) (lf 141304224751841)) (node (lf 101716168335525) (lf 106115691405495) (lf 53332690051153) (lf 3457321))) (node (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 12101532535098123517960) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 102266661453876) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 53331750395977) (lf 1851570)) (node (node (lf 15235080355) (lf 138553095848026) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 53332555817045) (lf 3293443)) (node (lf 102816082665643) (lf 7084410014100092207262) (lf 140752589553824) (lf 3424567))) (node (node (node (lf 954848893111279762) (lf 3506553) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282405043) (lf 120410416455883) (lf 61030076833839)) (node (node (lf 14832607389) (lf 123157516910646) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 6107586579) (lf 208915598770236)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 7315234859) (lf 141300197744829) (lf 61029942616163) (lf 3547567))))) (node (node (node (node (node (lf 141841429446674) (lf 3162443) (lf 141841429446674) (lf 141841429446674)) (lf 7315234853) (lf 7121298999747529801888) (lf 13208364209916567371814)) (node (node (lf 12282224793) (lf 3391869) (lf 12282224793) (lf 12282224793)) (lf 12282388643) (lf 129206509461699) (lf 13503516619794991923246)) (node (node (lf 6375612447) (lf 138550679928886) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 51132995510293) (lf 139104127525053)) (node (lf 10847144907794660253730) (lf 106115557138589) (lf 121510733455565) (lf 3326223))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 15235375299) (lf 128108608430249)) (node (node (lf 12416458905) (lf 102264782405656) (lf 12416458905) (lf 12416458905)) (lf 846777897163571364) (lf 14027432139) (lf 9372022478413690945710)) (node (node (lf 10625612834976808796184) (lf 1572928) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638576115739) (lf 66526426865737) (lf 17114710206)) (node (lf 1384489) (lf 69823350956091) (lf 9298167940976408625308) (lf 3178785))) (node (node (node (lf 1220755) (lf 3408231) (lf 1220755) (lf 1220755)) (lf 16040452263) (lf 15503843529) (lf 13355929156955920744490)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 7449731147) (lf 1153052362330144976)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 17249018081)) (node (lf 128105521225897) (lf 106115691372703) (lf 12986944728738600517712) (lf 3178801))) (node (node (node (lf 10182981046451145187346) (lf 3359091) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12953460905) (lf 13490495625) (lf 1639378441399271468)) (node (node (lf 6241624093) (lf 1474612) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 14027448521) (lf 206716306915384)) (node (node (lf 29139809902627) (lf 136354475212896) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 68725718605909) (lf 3514795)) (node (lf 102816082649251) (lf 9371806279240076607646) (lf 6913024035) (lf 3391803)))) (node (node (node (node (lf 13020446866) (lf 3359055) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 9445602264933327044768) (lf 15638257891)) (node (node (lf 1499283) (lf 3506557) (lf 1499283) (lf 1499283)) (lf 6863008549520194945170) (lf 1053955576194228418) (lf 16040943791)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 12544200348022960848916) (lf 1153060608667254972)) (node (lf 127004935774371) (lf 139100905971885) (lf 139103053766813) (lf 3227925))) (node (node (node (lf 647199) (lf 3178845) (lf 647199) (lf 647199)) (lf 7449468971) (lf 46734412161093) (lf 136904835670185)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 14027432133) (lf 16040927441)) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455803985946) (lf 53332287234073) (lf 17249067257)) (node (lf 57727649128485) (lf 69823350956063) (lf 69825498701903) (lf 3195173))) (node (node (node (lf 1466515) (lf 3309929) (lf 1466515) (lf 1466515)) (lf 35737416622121) (lf 1892547) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 1376296) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 1712335) (lf 1153052362061512880)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 121510733373595) (lf 9482770506747171569856)) (node (lf 8560118005452542083208) (lf 105015911309487) (lf 12986944727638820388896) (lf 3391797))) (node (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 1044949476249731208) (lf 139104127639757)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 15101206733) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 1917034) (lf 99517145063587) (lf 99517145063587)) (lf 95507501207548606221221916) (lf 53332555767885) (lf 3227913)) (node (lf 837765199746654370) (lf 35738356228129) (lf 15772475619) (lf 3277117)))) (node (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 6644342851) (lf 66527500754985)) (node (node (lf 18143619751945) (lf 3408255) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782372) (lf 6241755211) (lf 17114718415)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 120960574849172) (lf 210015244632158)) (node (lf 100617059360931) (lf 9298023808194401697948) (lf 139103322218701) (lf 3424537))) (node (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 117111747322053) (lf 61030211084331)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146674501828646) (lf 15906480325) (lf 17248919785)) (node (node (lf 123705863938201) (lf 123158724870216) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 1794139) (lf 17249067201)) (node (lf 89464347826477860678582280) (lf 69823216672815) (lf 12913153249393756454942) (lf 3375401))) (node (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 57729796874309) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 1958095) (lf 679987)) (node (node (lf 15235063971) (lf 1785946) (lf 15235063971) (lf 15235063971)) (lf 68723839311931) (lf 120960977551514) (lf 3219847)) (node (lf 58827831861283) (lf 140200551866527) (lf 123709823778976) (lf 3522869))) (node (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 106115288719529) (lf 5704933443) (lf 2072701)) (node (node (lf 98967322140834) (lf 138553901154406) (lf 98967322140834) (lf 98967322140834)) (lf 106115557187741) (lf 68725987057693) (lf 3260685)) (node (lf 3288703019) (lf 11806208975238511067168) (lf 15772442787) (lf 3408193)))) (node (node (node (node (lf 368669) (lf 3424597) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 13624713411) (lf 16712016103)) (node (node (lf 10330573028833030774792) (lf 3539327) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11363464596172608667668) (lf 7315529805) (lf 140203773485263)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433495704) (lf 120960574849172) (lf 17181958382)) (node (lf 819750800968704162) (lf 1564735) (lf 9298167940976811344076) (lf 3195163))) (node (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 13893181635) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 12819308727) (lf 5436465227) (lf 17248919729)) (node (node (lf 1008894837821505688) (lf 136352864600136) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105015911276699) (lf 51133398278171) (lf 141304224751809)) (node (lf 128105521160359) (lf 106115691405487) (lf 53332690051105) (lf 3162411))) (node (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 12101532535098593320968) (lf 1941613)) (node (node (lf 4093911069) (lf 105565196386356) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 1513254010252525640) (lf 2039929)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 53332555817037) (lf 3350935)) (node (lf 129204361732267) (lf 9371810785588751548590) (lf 1153045214430625952) (lf 3473719))) (node (node (node (lf 954862087519248530) (lf 3539321) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550840499) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 8117414157133615939732) (lf 1490998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 12470404363979179180050) (lf 208915598639164)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 123709890978005) (lf 3211535)) (node (lf 3288703013) (lf 106115691389089) (lf 57731273482279) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237a4c2c0ed0055 0x236a4c3c2cd05a6 0x26264c388f505be 0x23024c5c2c5054e) (w 0x23d24c6c8f505d2 0x1dc28d498f85be 0x108420f86549323 0x219c44a88729327)) (q (w 0x265e3b1888a932b 0x1dfc01849998df6 0x1d54441877e9337 0x6144cec0070062) (w 0xd9437e499f8306 0x268e1d887189343 0x269613f8373068d 0xaa4d3c4890aa1))) (q (q (w 0x204a337c6710cde 0x26ae40389a99102 0x1f624d4c9a90ef9 0x26be43989ad912a) (w 0x22043b849b18566 0x26ce00380230ea2 0x26d62fa848b0cb5 0x1dca3a8c751000d)) (q (w 0x1dfc3abc0230eae 0x1a8434f8038936f 0x26ee241802a9373 0x197410e84ad0055) (w 0xa3400749bd8cae 0xaa4e0c28b137f 0x27161c189c38702 0xaa4e3c3830cdd)))) (q (q (q (w 0x1dac40d49c98b1a 0x27362f786dc9397 0xd1a4e7c1810565 0x32c2a949d18782) (w 0x275607e834693a7 0x142a4ebc3d70e4d 0x219442549d980a6 0x21d24edc7df1097)) (q (w 0x1ca438f49dd9112 0xe24f0c69713bf 0xe24f1c3d707aa 0x12b438449e58192) (w 0x27a64f1872693cf 0x1c7a4f5c1ed001d 0x92401c49ed8e5e 0x27c6344865c93df))) (q (q (w 0x19724f9c6930071 0x135c01c49f583da 0x135c4f749f78d4a 0x1d8c3ee82b493df) (w 0x9b44fdc89913f3 0x279e25589e693fb 0x1bc24ffc3850055 0x22544224a018e62)) (q (w 0x9bc1ae8296908b 0x1f0e42f87c29407 0x1f3a502c3890e15 0x1d2437749dd93ba) (w 0x2262504c307140f 0xbec3784a0b90f2 0x1f963b587e4941b 0xbec3774a0f8656))))) (q (q (q (q (w 0x2014432887a9423 0x28562b086fe9427 0x285e302884510e5 0x21cc50cc8951125) (w 0x1bca50ec7191437 0x222440e4a1f8616 0x1f52511c8031443 0x2082512c821107e)) (q (w 0x286c37347678ece 0x289e1c5802a9043 0x28a63b088750dcd 0x1da43eb4a2b903a) (w 0x28b62bf85528faf 0x1f3a517c3510655 0x99c2084a299452 0x28ce27885dc9463))) (q (q (w 0x269251ac5ab0e35 0x26b43e64a378786 0x28ee3a586ec9473 0x21d451ec889110d) (w 0x1c22520c6ff147f 0x10d428a4a438b36 0x291e2448558948b 0x1b643e6889510cd)) (q (w 0x1d963b287bc9493 0xd1a3dec3570dfd 0x99c2074a4b86fe 0xa141bc8346949b) (w 0x1e7e441879e949f 0x294601880b90efe 0x294e38d84c90e31 0x1fe252ac62f143d)))) (q (q (q (w 0x1e7252bc87710f2 0x1804372479d9102 0x296e3b1887694b3 0x29763ec88950fe9) (w 0x183252fc4370a29 0x18a43764a618cf6 0x282e505871894c7 0x21f43ccc83f0f31)) (q (w 0x1ede4d687b694cb 0x1f3a533c6750055 0xc1c3784a699112 0x130e261871694d7) (w 0x1fda536c5af0b9a 0xbd43784a6f94d2 0x29ce30f86ec94e3 0x20ea4e5c9cb1125))) (q (q (w 0x91401c47638ec6 0x29de534879494eb 0x1c7a53cca19106d 0x65430846a38d46) (w 0x29f64cb881e94f7 0x299a4cbc9970fa1 0x19cc3684a7f8ce6 0x2a0e4cb86fe9503)) (q (w 0x1c5a3ddc8790f75 0xe243864a858d06 0x2a2617a86f2950f 0x114a545c26d0535) (w 0x222441c4a8d883a 0x1b6c32b481d903a 0x2a461ae832c951f 0x1d7e018875f0f0d)))))) (q (q (q (q (q (w 0x99c2034787906a 0xdcc15348358606 0x96c2034a9384fe 0x2a5e339802a952b) (w 0x2932518c3031461 0x13042614a998606 0xe441c78a968987 0x1e0c42f87f0952f)) (q (w 0x1c6a1ddc0310776 0x22243dc47f18756 0x2a7634589ec9537 0x1bec54fca191109) (w 0x2a8e51085109543 0x1bc2552c30d0ddd 0x5ec3084aa7861a 0xeac38c4aa98bc2))) (q (q (w 0x2ab651088749557 0x1b8a402c8651009 0x73a557c89914b6 0xb4c3734ab18316) (w 0x1b4411e86c69567 0x2ade1338408956b 0x299e07b84b914cd 0x27ca55cc6210c21)) (q (w 0x2a6c3e749f38d2a 0xf261e487228f9f 0x2a6e34b84e70d9d 0x10324e4c58f1391) (w 0x28255dc1110232 0x2afe1708abd8022 0x1c24385838b1391 0x2b0e1c6870c9583)))) (q (q (q (w 0x19d433989c90056 0x1a543674ac59582 0x2b2625a843c958f 0x19da565c0910071) (w 0x2b3625c802b0b32 0x1c7c39183cd13dd 0x4e42cc85d8959f 0x2b4e17b82c295a3)) (q (w 0x66634a81990c21 0x742513c38d144d 0x2b5e17b8ad5832a 0x268a027c04f0125) (w 0x1bfc442876b1126 0x224e2ce8a7e8ed7 0x290a56cc70d0e16 0x1d0c56c8a270ce6))) (q (q (w 0xe5c01283949487 0x107c254843c872b 0x201e4408806872f 0x1a1c3c2883310c1) (w 0x18414c48618062 0x1bfa56ec26f15b7 0x1d9c2854adf86ca 0xd3c2064ae190fa)) (q (w 0x1d4c3a84ae3873e 0x1d4e030850a8ea3 0x1b9a4ccc99910ed 0x1dc40114ae585ca) (w 0x9bc1a8829695cf 0x17414c4ae985be 0x2aae33d8aaa95d7 0xc2576c26d0569))))) (q (q (q (q (w 0x4941fc49b7936e 0x1d56441875495df 0x282e1598a0b0fb9 0x1e4e3ec88950f25) (w 0x26ca3ecc9af0569 0x1baa578c4f709f2 0x19ec3034af385da 0x2bde13a82b495eb)) (q (w 0x1fea57cc67b0c09 0x1fee1fa87698ed2 0x1ca43844afb913e 0x2bfe247855895fb) (w 0x1ba2580c5830e19 0x1dc24cac6d9132a 0x1dc60118479100e 0x1812403c30b0ddd))) (q (q (w 0x19e43654b038cf2 0x2c1e09285c8960b 0x21da584c34f0dfd 0x1b9c2e487638ec6) (w 0x17e243bc2eb024a 0x1b9a585c0090016 0x1952586c52b05d6 0x2b843744b0f8bde)) (q (w 0x142a570c52b00c2 0x1d9c2844a2b9456 0x21e44244b11913a 0x1f72589c8991093) (w 0x2c5644c87dd90f2 0xa6a58bc1810c0d 0x14945834b1980c2 0x2c6e29186e2960f)))) (q (q (q (w 0xc7a328c6510699 0x21da58ec31900ee 0xe7c39048778a62 0x2c861428344963f) (w 0x1b92591c26d052d 0x2a7c38b4b259332 0x2a7c37f4b278df6 0x2cae03b80ac9653)) (q (w 0x1bea596c27f068d 0xd1a3b0c761110e 0x1bfa597c6550db6 0x32c57f4b3186ba) (w 0x20fc41e4b338016 0x17243b186ea907b 0x27ec38d4763824a 0x2cde53c85c8966b))) (q (q (w 0xc259cca170dc5 0xe9c38c47818f02 0x2cf63a085dc9677 0x2cfe3718aad0a11) (w 0x1baa5a0ca1b0dc9 0x63c3084b438a66 0xa3e14786dc968b 0x1c5a5a0cb410e35)) (q (w 0x2d263718b479436 0x1ca45a5c6910e3d 0x2d3e4e086dc969b 0x2bfa028c0510199) (w 0x1f8a57fc00b009a 0x27e444547e38ffa 0x2d46329855893f3 0x29ca5a9c74914d5))))))) (q (q (q (q (q (q (w 0x21e43cb4b558e92 0x2d5e14286dc8f2f 0xa5a40fc879103d 0x3e453f4b5984de) (w 0x2d7620f848e96b7 0x1c8a3bec8810ef9 0xf2c01c4b5f93c6 0x9bc13688f296c3)) (q (w 0x2d961ec803896c7 0x2d9e39183cd0071 0x2da612e86990d9d 0x2dae34c83d50e41) (w 0xe25b6c72f14e5 0x2dc64f08b6f8232 0x1c7a434c8690db1 0x1cbc5b88b738d32))) (q (q (w 0x201a5b8c72f0e46 0xe8415948078c56 0x2dde1678b7584ea 0x1f25bcc4b309e5) (w 0x2dee15582a701f2 0xe4a5bec72f0dd9 0x21da5bfc0270052 0xaa5c0c55d0b56)) (q (w 0xaa5c1c5970b32 0xa5a5c2c59d0b36 0x90c0f84b8793ba 0x233400889369713) (w 0x2e2e04e809b024a 0x15dc37f80df0b91 0xf7a5c6c88b1076 0xaa1efc3e10066)))) (q (q (q (w 0x8741f0c0ef13ce 0x1c344f3c5530aa2 0xe9c47a4b8f8b12 0x2e4e4d187191723) (w 0x2e5613a83b10659 0x26f25cbc1950585 0x2e661a6834501de 0x2e6e3a684f10d9d)) (q (w 0x2e7608780eb027d 0xd125cfc15302f1 0x16ac5a44ba183da 0x26a64d480309693) (w 0x181a5d1c67b0e2d 0x1bf25d2c1830bce 0x1bea443c889110e 0x5641a24ba78ac2))) (q (q (w 0x5540bc4ba982b6 0x124076807e9757 0x2eb61bc870a80ff 0xd125d7c1eb0689) (w 0x1d540034a8f951e 0x2ec60c781788eab 0x85c25c80f70055 0x25125d9c4090816)) (q (w 0x3140074bb58ac2 0x8c4198778818b 0x270406283468ef3 0x2ee60728298976f) (w 0x2eee02e836d0531 0xee45dec5b10e35 0x8d411982b2977f 0xdac2ba80229783))))) (q (q (q (q (w 0x2f0e37e86fb06da 0x15dc5e2c36d0dfd 0x2f2610881f0978f 0xd123bec77d0061) (w 0x19b40154bcb83ca 0x7940154bcd8cd6 0x1c2c533870c979f 0x1a3c346803894cf)) (q (w 0x2f4e02a809a97a3 0x21d25eac4ef0bb5 0x19840114887910e 0x220c3b98bc30cc6) (w 0x2f1c33f80310efe 0x1dfe075840a8ee7 0xe2428c88910a1 0x21e43e84bc38266))) (q (q (w 0x2f0e5e1840a8fa3 0x1b9a5ebc0170159 0x2f6e4458bd994b6 0x21525eec8870dcd) (w 0x1344368485590ca 0x4d420848658d92 0x2f86334870a97bf 0x74c0e8821b173d)) (q (w 0x54e0a981a4973f 0x169c5f1c0290739 0xb741fa4be581fa 0xa145cb4be7824a) (w 0x2d762548b5c97d3 0x2eaa5f5c73f1759 0x17bc4f84bab841a 0x2b463a28ad093e3)))) (q (q (q (w 0x292a0ccc5f30331 0x178c5304a4b84fe 0x2fb63a18ac494c3 0x27f2570c2e515c1) (w 0x17dc4fa49fd8596 0x1d663ac800693eb 0x1a3adc75b000d 0x1ddc01140078eba)) (q (w 0x1dd63ba80228ebb 0xc2011c77b0045 0x1e1401847778f06 0x1163c480448063) (w 0x132a074c7a501d1 0x2044265477b901e 0x13fe40c84fe8997 0x17b23c1c8430bd9))) (q (q (w 0x219c36c45ed9082 0x1e2643586d88f0b 0x1b623d2c86d0db1 0x20fc41646d990de) (w 0x11641f8044901f 0x1e6a265c83f0995 0x1ff43f5479b8ffa 0x3a63fe80e88fd7)) (q (w 0x1dea3fec895104d 0x22543c2477b912a 0x1f9e44487e68f0b 0x21a2408c8891051) (w 0x21e43c448199112 0x1ece44087b28f13 0x1e323dfc8810f7d 0x220c3d7478d9106)))))) (q (q (q (q (q (w 0x1f0644187c08f5f 0x2162404c8831011 0x220c2f648279106 0x1dbe438876e8bdb) (w 0x1ec23c7c8710f1d 0x21c43ac47b190e2 0x202e42f880a8eb3 0x1d723adc85f0eb5)) (q (w 0x217c3bb475d90be 0x1e41980068eef 0x8a018c8330061 0xef452740238fe6) (w 0x20a6144800e8fe7 0x20b609282e707f1 0x20ce32a82110cb9 0x20fe1d082cf07e5))) (q (q (w 0xaac154821902e9 0x23fc18088b29083 0x216659888e69087 0x145242fc20b0cad) (w 0x1452433c51b01f6 0x255a434c8670b4a 0x22ca435c9610ac2 0x2292436c9610a62)) (q (w 0x2282437c2e7059e 0x21c643788c105a2 0xaa4157828102e9 0x1b740ab82a690f3) (w 0x14bc49f48818502 0x22aa441c9671172 0x22c2444c9370a62 0x2226444852d0a66)))) (q (q (q (w 0x17d436e48839106 0x1ab435b8654912b 0x17dc14086dc949f 0x2fc61d8871a97df) (w 0x2fce48587f111e5 0x17cc5fac5f1001d 0x1c6c5f88b9097ef 0xe9c1d888f49723)) (q (w 0x2e465c88bf297f3 0x172a57ac5e315e9 0x20cc0f74bf3824a 0x2f3432a4bfb8cba) (w 0x7b45e6865697fb 0x24645f8898097ff 0x440dc4919920a 0x14b4463498185da))) (q (q (w 0xb5c4504c01919a 0xbb44524c0385b2 0xaa2601cc031182 0x2e62602c079070e) (w 0xd5c1f94c0783da 0x77c32c4c098742 0x303613a82b29817 0x303e45f82cd1181)) (q (w 0x303c16b82e311b5 0x30461d38926981f 0xb8c46f4c138e36 0xb7c45f4c15918a) (w 0x26da60acc1505d2 0x305e2e48a6d0ade 0x30664cd880908f5 0x20aa60dc79f1335))))) (q (q (q (q (w 0x3742a3850b103e 0x1ddc3d5812701aa 0x15742e385c90986 0x1d743d54c1d89ea) (w 0xe3433747ab824e 0x2da60fc7090e1a 0xc4c3784c219836 0x309613788189847)) (q (w 0x166c3378a270e15 0x1dd2613cc1f0b3a 0xc043784c298f1e 0xbec18088a89857) (w 0x187c3774c2d8de2 0xed41d989b6985f 0x19ec30f896c9863 0xbec61386ef12de))) (q (q (w 0x1c5c1d388ff124e 0x1bc2619c71b17e2 0x133c2794c359086 0x206444b8716986f) (w 0xad261cc5e30cf6 0x1e3c3d04c3b8762 0x40c61ec0b900ce 0x2f9c1fa80d5007a)) (q (w 0x273a61fc299065a 0x1f746064c418762 0x31163b4889e9887 0x23da623c83d0b8d) (w 0x2bd2624c91f05f6 0x5a414b4c4b8302 0x1b9a627c359189b 0x6bc1f94c5185c6)))) (q (q (q (w 0x315626e85c698a7 0x315e573855f8abe 0x178c33d86190c09 0x2d1e5a386e498b3) (w 0x267262dc3510531 0x206262ec17f02fa 0x31862f48c5f89f6 0x318e0088125013d)) (q (w 0xe9c632ca43124d 0x1b944398a190e36 0x186c49c4c6785c6 0x25b2635cc6718d3) (w 0x319c636c6170892 0x16ac4ab4c6798d6 0x25b2633cc6718d7 0x24e262ccc5914e6))) (q (q (w 0x22644248c590c52 0x319c4b88c330dda 0x319e376897098b3 0x25d44b98c6b18b1) (w 0x6a46064c59919e 0x2f9c1f98b591086 0x1f743b483a706a2 0x227c16289270fa2)) (q (w 0x30cc3788c271132 0x255c4b8896f0b56 0x16743374c3392e6 0x1b92637c70b0e1a) (w 0x296c3b4829718a6 0x1c6c44c889f0fa2 0x309c49383a706a2 0x25cc4ab896f0b56)))))))) (q (q (q (q (q (q (q (w 0x31644678c3305c6 0x2d02619c97504de 0x1d625a0c3a705d2 0x30cc4734c5389fa) (w 0x14943a94c3392c2 0x6a41598c3498b3 0xb6c5f383f316b2 0x1f4413783a706a2)) (q (w 0x227c3b488990fba 0x249c18988b2986b 0x13d42ae8c5918e3 0x226440f86f11292) (w 0x31c43784c35986a 0x31ce2b78c5498e3 0x31d627b84f90ea1 0x30d64b88c3512ad))) (q (q (w 0x1f5c2a383250531 0x316440d88230ffa 0x13d413782e100c2 0x252463883258aba) (w 0x255c4b8871b074e 0x59c0b48af098ef 0x30d46358c7695e3 0xed41928c1c986b)) (q (w 0x255c38d83a70766 0x21cc43e8a19107a 0xb8c4a485230dce 0x9bc6274c1d919e) (w 0x1d5a63bc2e3189f 0x307263cc5730ade 0x30cc4678c3518d6 0x1fac44f4c1d92ea)))) (q (q (q (w 0x239c60e89609867 0x16245c78708983b 0x30ce619832c971f 0x30f261ac66f0e15) (w 0x279c3844c3d807a 0x1e0263dc70d13cf 0x35412780670f1e 0xfcc5f383f5007a)) (q (w 0x294206ac299065a 0x2e3c4a44a51845e 0xe9c1a88c3e98fb 0x1f9c44c87d104de) (w 0x30fe44f8769112e 0x31f660e8c7d12e5 0xa6463fc0530a31 0x320e44c87d11903))) (q (q (w 0x352642c2e312e1 0x1da413783a706a2 0x21d443f8a690fce 0x1186008846081ab) (w 0x76c198803d0171 0x1922643c79f0f82 0x6da644c6430932 0x35c1964c8b8022)) (q (w 0x88c60d4c8d8532 0xa641f9803d0172 0xe9c1a8832d0656 0x1f9c44c87d104de) (w 0x306e44f8769112e 0xa62647c7b102d5 0x3246137835b00c6 0x324e1a8811f07e9))))) (q (q (q (q (w 0x32562fb81e30cad 0x108c247800f0cde 0x214066855909a6 0x29bc14c4c978112) (w 0x1e22537c06117ce 0x76c3ac84f70bd2 0x2e43d087a30f86 0x9440b38c9980b6)) (q (w 0xa64196832b049e 0xe9c1a883f316b2 0x326e3e88c9104de 0x1c2c64ec58f14fd) (w 0x1846384c9f8e1a 0x327c1a78c718532 0x1da464d87d104de 0x226444b87e7113e))) (q (q (w 0x327e29b88cf0e2e 0x227c3b48c9b124d 0x326e44c88970fce 0x227c3b48c93124d) (w 0x328e61688fe9943 0xed438b8bed1941 0x329e61188b2994b 0x249a64fcca5193d)) (q (w 0x1f4464885371836 0x163c5614c1b9132 0x16c45628c1a994b 0x1c62562cc9f0b5e) (w 0x85c4e44c1b9822 0x2b0463d87070812 0xe7c60d88ff05f6 0x2b1656287191346)))) (q (q (q (w 0x328260dc5371935 0x306e5f68c1b076a 0x18464bcc971165 0x19e413783230532) (w 0x1c2c384858f069e 0x1fdc5f38c969937 0x19e41918c9b14d2 0x1c242c7834f0e2a)) (q (w 0x163c1c989270e16 0xc8c385870916fe 0xe4c64e8c7a8727 0x233c5f68c1b1826) (w 0xb846534393958a 0xb6c49388cf158b 0x32621c9c8cf0726 0x2d6414c824f0292))) (q (q (w 0x324c1f9832d0656 0x225c3f383a706a2 0x3244137889f0ed2 0x306e44c87d1189e) (w 0x24b4649c5230dcd 0x306e44c8a5b1836 0x31e464bc4c30b8d 0x32663d387a90efa)) (q (w 0x304e29b8c1b1825 0x296c64dc6e712e1 0xcb4528832a993b 0x16c64e87e9193f) (w 0x9bc29b8c910532 0x326a64ec351074e 0x3274650c7d710fe 0x327e3f38c9e993b)))))) (q (q (q (q (q (w 0x32a645c86e710ea 0x22e4655c08b1209 0x29bc64e8523195b 0x327613783a706a2) (w 0x16c15a8c9f0fb5 0x327e1378c910532 0x32be3e689ad0569 0xd4464fc26f193e)) (q (w 0xe9c60d8719193a 0x233c60985b10b5e 0x1422609c5370726 0x28aa216c4f7085a) (w 0x22a260dc4f900b6 0xa6c0308c9d8116 0x10b460d875902ce 0x1e044cd8ae718f2))) (q (q (w 0x1c645c983b30efa 0x313c6488a2104de 0x148c373887514d2 0x304e60989269963) (w 0x31e42168c1b0eb1 0x1df43c0899b15ce 0x16c42d783b31967 0x286451087170e32)) (q (w 0x21d45348c9110e6 0xcb265ac5230dce 0x1c3c2a9834f015e 0x2e41178332996f) (w 0x1d6c3ac87a30f02 0x142420b88189973 0x32e660d8cb909ee 0x105c19582950a19)))) (q (q (q (w 0x1a04342822f0f06 0x2bc43bc899b1032 0x59c137856f18f2 0x32e43f38a2102d2) (w 0x1f9c510816704de 0x1c6443a8a691922 0x286438d85af0b62 0x32e629186e710e6)) (q (w 0x1b9c43a8a211965 0x105c3c14cb38a46 0x1de420bc8190a1a 0x19fc2e3856f15e2) (w 0x18465984c3150a 0xecc60b8c99024e 0x32d465c8715076a 0x29a450c883d1922))) (q (q (w 0x21d4439887d1442 0x5a44b885230dce 0xfa4137853702ce 0x32f611789b69977) (w 0x3a65fc0af0aa5 0x1dbc0094cc18882 0x6cc05c861b0f42 0x8bc11981b10666)) (q (w 0x9540d84cc38452 0xccc26e814d0026 0x31e409380b90b9e 0x1e9c3e38ae70f3e) (w 0x32cc3be899b0eda 0x1c6c2d885af1986 0x21ec3b287e70e32 0x21f441e88731432))))) (q (q (q (q (w 0x18402d8c4f1922 0x1b9c43a8a690536 0x305a661c26f0a46 0x305e2918c99024e) (w 0x25b464cc4491271 0x4c12a81b118ba 0x31e409385cf09ba 0x1db43d387c715ce)) (q (w 0x32cc3be899b000a 0xed41d98c170b5e 0xa6c02d80611986 0x286441e8c91189e) (w 0x21cc43e8a690eca 0x148c373887510f6 0xfa44678cbb12e2 0xe4c13785371826))) (q (q (w 0x6c622880388027 0x233c00983931909 0xe4e14388288027 0x1db649883a11211) (w 0x25d2414c35114dd 0x19bc56040138026 0x4c60e4a6f994a 0x1c5460b401398fa)) (q (w 0x32e465a83b50766 0x20f44398a1902ce 0x29a46278c9110fa 0x304e29186e710ea) (w 0xe260eccb915d1 0x1f6c15a4c5d878a 0x32960ac81ee98fb 0x32ce27b84f90ea9)))) (q (q (q (w 0x2592009c01312e5 0x4c4b04cb58cf6 0x2b9c21687548027 0x32ee02f8057085b) (w 0x31e465d8cb31455 0x32ee291877d1336 0x1d52662ccb3167d 0x4c473405980b2)) (q (w 0x1df4216899a8027 0x325e2d78c96885b 0x32b2663c08b1171 0xd7414c80611926) (w 0x296c3e883b104de 0x33262b88b311116 0x332417182e11959 0x76c1984cc98762))) (q (q (w 0x1e743df85e90172 0x2b9c3ba87590f0a 0x12940b3805b0a0a 0x31dc5ac8c910532) (w 0x29a43f38b310dfa 0xd7443a8873147a 0x22c2665c2e304de 0x1b9c2958ccd8116)) (q (w 0x23f44b382e31996 0xec41da85371992 0x22c4504cc98766 0x222c52d8ae51997) (w 0x23042b885231662 0xec466488cd11aa 0x9bc1ae8c709993 0x2cc444587d1074e))))))) (q (q (q (q (q (q (w 0xe9c4938ac50ae2 0x4c6648961119e 0x13e402d850a958b 0x142c0b38cb298e3) (w 0x31c405c8063053a 0x9bc1ae899b0f3e 0x2cc444587d1103e 0x16c05c4cc98ae2)) (q (w 0x333e1378c910532 0x1e7c66782c91955 0x148c29288b91336 0x1f4429b835d1992) (w 0x233c2b88b311116 0xa72655c5af0b62 0x5246594cc980c6 0x2e4031829d0a16))) (q (q (w 0x31c43bb899b0f46 0x222c3e8881f0a6e 0x1f94195822f065a 0x16c438c835d04de) (w 0x221450c871b0b5e 0x76a668c5711662 0x1e8c3c487c30c7e 0xa6466781670a06)) (q (w 0x1f441378b59189e 0xb6c65147c3845e 0x14dc1ae87c30592 0x18a437a47c39116) (w 0x1e8c66782c519a7 0x14943e188c70eee 0x16bc6558cd10a42 0x1c6438d822f0b62)))) (q (q (q (w 0x1f9450c832d0656 0x2cc444588850fa2 0x14dc137835d0ae2 0x7f450787cc8f87) (w 0x16c14e4a0f989e 0x76c00f81690172 0xcb419581510c7e 0x22143e887890fca)) (q (w 0x2582655c26f1116 0x25d40098ac50f86 0x130c09385cc8f87 0x1ddc3d385af158b) (w 0x226441d87a30f3a 0x28a65148c76999f 0x20ec3d48ac51335 0x1427f4ac59132))) (q (q (w 0x22c47f40058002 0x2e2668c3b118ef 0xa643ae803d0f46 0x26ca66ac26f189e) (w 0x33444594cd782ce 0x76c3b9871699a3 0xcc44cd87c50b5e 0x33540b387570ef2)) (q (w 0x9bc1ae8b59189e 0x15d45e383b3076a 0x336644c87e91662 0x25c2650c5371942) (w 0x33446508cdb8a62 0x1c5c265889c9943 0x185c3c187730c72 0x1043c4899b0dca))))) (q (q (q (q (w 0x25c429880670006 0x1e4464d85bb0b86 0x59c3ab87790eba 0x296c5ac8c4f0532) (w 0x1bf42ba8ca10fa2 0x9bc1ae8b31178e 0x6da265c3b3076a 0x19ec12a861d0312)) (q (w 0x170e33f81da8313 0x23e430ec08b1159 0x222422488b48f07 0x185c29888ff0116) (w 0xec464d89710dca 0x132e265888b14b6 0xcc2444c88b19b1 0x266c3ab81fd197e))) (q (q (w 0xed4137835d0b5e 0x180c0d94c9b8766 0xc3c285ed0bfa 0xcc405c80430002) (w 0x1dcc0b481fd0406 0xecc1da826f0eae 0x15d41ae86fd178e 0x2b1438b80439662)) (q (w 0xecc1da8ccf1936 0x2f1c44c87e9074e 0x15d42ad835d0dfa 0x1d943e6888b1662) (w 0x17b629b88890fa6 0x7f41988bd30171 0x1ddc4cd87a30eae 0xed413785af0b7e)))) (q (q (q (w 0x1e8c0214ac58766 0xecc1da87771336 0x1de442d86648087 0x1bc417d892697a7) (w 0x29cc4804c9b874e 0x14dc0218a851936 0x14dc56287170762 0x15d41ae86fd178e)) (q (w 0x1d943cc85ed1662 0x22243e987cd0faa 0x14dc3f4888b1132 0x17b631d81da8087) (w 0x30b44598c2317f1 0x14644a44889874e 0x1dcc3324c9b8ab6 0x14c64d8b309943))) (q (q (w 0xd7413787d10532 0x19842f486409937 0x1d643ab8c8708e6 0x16bc38a87811336) (w 0xecc1da826f06ba 0x213c0c48c8688e7 0x25c26e87b50f96 0x17242e380311336)) (q (w 0x9bc1ae8575192e 0xe9c1d983b1076a 0x170c3be40978e2e 0x335457383310f7e) (w 0x20f42398717012e 0x223c42a87e51432 0xed464d888d110a 0x313c3dd86df0766)))))) (q (q (q (q (q (w 0x1545dd8b5902ce 0xd7413787d10532 0x10e29b80431112 0x14bc3788a631891) (w 0xe9c1d88889012f 0x1732021c4cb0086 0x3214021418989b6 0x1b42239c0130f86)) (q (w 0xe9c61645c384ca 0x2fe461188a48f6b 0x11cc1d882e10f6a 0x10e3e180130086) (w 0x1de438b885b1941 0x2d642ba8207158a 0x1e645988bc70dfa 0x28f453487e71432))) (q (q (w 0x1b9c43a887310fa 0xed41ae8ccb0a62 0x11ce1d888c10766 0x17223dac57518a9) (w 0x233a3ddc88f107a 0x30a403340438086 0x22261378a0e909f 0xcb2507c6810cc9)) (q (w 0x225c3e887e719aa 0x216c50787191132 0x22243ab87791336 0xd7459886fd0aea) (w 0x283e2d785b104de 0xcac38c805514a1 0x1f9450c8299065a 0x283c44588850fa2)))) (q (q (q (w 0x16bc2d8826f06ba 0x2f1c4cb8bba958b 0x9bc4fc8a0e9853 0x30b61378b350a6e) (w 0x22143e887e51919 0x137a624cbc71116 0x336c2e6809f0022 0x1e44017810300ce)) (q (w 0x1d7401e8cd5102a 0x20f414c832d0eae 0x22743cb87d10fce 0x283c38d8899112e) (w 0x2cc437e85751112 0x40e29b826f06ba 0x1e843c78ac500cd 0x1c6c01e85b10172))) (q (q (w 0x1f9450c8299065a 0x1e8644588850fa2 0x14dc137835d0206 0x22262988ae48207) (w 0x3126137835d1891 0x320c38d4a0f941e 0xd74598855b141e 0x31243d08a0f84de)) (q (w 0x252429b826f06ba 0xb8c37889708f43 0x32f23d0c7a1058a 0x2d641958719040e) (w 0x21cc53487e71432 0x116a62ac26f10ea 0xa6446387d3100a 0x14c309842908ca))))) (q (q (q (q (w 0x235428c86ed0a2a 0x16ec2de8c550dce 0x2cc437e855b0aea 0x16c4624826f06ba) (w 0xf4528445b8b5e 0xa64196832b0e32 0x22143e887e51432 0x16c42d7845b1116)) (q (w 0x116e624826f06ba 0x15d42decc8f0ee9 0x2cc419581f90292 0x1f4451e87e716b2) (w 0x116c38d8899112e 0x116e137835d1892 0x303c3e9c2e51995 0x321e37888d49907))) (q (q (w 0x232422d82c51906 0x14dc00980430f42 0x1f3c0dc40438f86 0x116e0b48c4f0406) (w 0x1e862be875d1061 0x3945dd8a770141 0x129422d87a101c2 0x9bc1ae8b310dfa)) (q (w 0x10e021896088b7 0x25d23e1c105013d 0x1df43d340438086 0x2a7c38d4127824e) (w 0x1f3e2b085ab1662 0x14c453bcc771165 0x3dc0564c8d8dce 0x124c27d8544991f)))) (q (q (q (w 0x171c4cd87570eaa 0x25c2249c5ab192e 0x2cc44458a5b191a 0x326e1d889570ac2) (w 0x328647d8a0d1245 0x124a65ec3a70762 0x328c6148055012e 0x223c3fe8a19107a)) (q (w 0x32f42b08b31110a 0x2d64627829902ce 0xec41da826f06ba 0x25e64d83a70766) (w 0x224459885611941 0xe9c64d80970fae 0x1f3c4ab40978762 0x25840218013012e))) (q (q (w 0x1b9c2988cca812f 0x283446a4493919a 0x23044628a5b0926 0x2cc41d883a71116) (w 0x233446585610f9e 0x25e0218013012e 0x25a5dac5711769 0xb6c1648ca3190a)) (q (w 0x321a642c09705c2 0x1f3c1d888c10fa6 0xb1464288cd1196 0x25d40218013012e) (w 0x10e13a8c7c8027 0xd5c04bc12507e9 0x321625384f28fa7 0x185c0c089b10dc9))))))))) (q (q (q (q (q (q (q (q (w 0xcbc13d80b89363 0x127c4db427b8656 0x1bec2e38c9706be 0x1c6c1d983b50dfe) (w 0x4e00988e6865f 0x1f4a643c5310dcd 0x9d461d4c9b874e 0x328e261845e9943)) (q (w 0x32f61da83b31335 0xd7c37e81fd0655 0x22ec3a188a8999f 0x33561d3808b19a3) (w 0x16bc2d88cb11259 0x331a658c715074e 0xb8c5144cd98a46 0x1b9c4ee8c909453))) (q (q (w 0x33766638cdb85c6 0x304e1718c131985 0x306c60983511951 0x9bc04588b905c6) (w 0x33742d785b10a6e 0x4c66c8cd50e32 0x20f460b4ca99292 0x336c60bcc5110fa)) (q (w 0xe9c1d983b51452 0x33646638cc38e36 0x32a66658ca90c3a 0x29a414d81671975) (w 0x2b9451488751442 0x18429282e104de 0x16bc1d989711997 0x32e414d4cd58b62)))) (q (q (q (w 0x9bc572887514d2 0x32e6030852505c2 0x20a266cc53712e2 0x335466c482984de) (w 0x9bc1ad8aea99ab 0x233c66a894895d7 0x21f441e8c9699ab 0x336e2928ae51996)) (q (w 0x25fc66ec7431259 0xe9c1d983b519b6 0x1d0c4904cdb8e36 0x336c670c95119bf) (w 0x2312671c71b074e 0x338c672c8d70e86 0x32a466a871b074e 0x1d0c4834ca98026))) (q (q (w 0x304a66ac3b117f2 0x314443a8a69183a 0x3354609c2e30a46 0x327c1a88cdc983b) (w 0x24141d882c91346 0x14dc60e8c9f92fe 0x30764a485af0b62 0x16c466583b31971)) (q (w 0xec466c4cb98b5e 0x335629b8cb9120a 0x2b9466cc3b10fb1 0x33544a788f90a62) (w 0x30761378c1d05c2 0x148c6078cd90dcd 0x307446a88c91182 0x338c6614c1d84de))))) (q (q (q (q (w 0x246446088f90a46 0xc8c6548c1d17e2 0x32f460949198026 0x14dc60eca2918f2) (w 0x32a666385bb0b5e 0x327c2dd85af1839 0x14dc65485af0b62 0x314406a8cde983b)) (q (w 0x30744a8894f05c6 0x30762dd85af0b62 0x327e17087431961 0x25fc64f882919b9) (w 0x327e17085371972 0x2522654c4a50ead 0x230260ecc1d193e 0x266a64fc3b10116))) (q (q (w 0xcb40fd822f18f2 0x22c6074cb18666 0x32c43f48a5b0dce 0x16bc2d88c9f0e32) (w 0x32c438c4c9f8b76 0xa641ac8c79197a 0x18443a8a690fce 0x327c45082e515ca)) (q (w 0x23544648553015e 0x16c42d785bb183a 0x305a1acc55b04de 0xecc1da85231452) (w 0x15cc4b8871b074e 0xd6e1ad8bb8982f 0x305e5f88c170f05 0x2a1433f8af1082d)))) (q (q (q (w 0xa6c0b38ccb0ef2 0x28a443a8a2114d2 0xed438b826f15ca 0x1494170871b0766) (w 0x15bc4b8841780c2 0x339460b89490ae6 0x24641ac871b074e 0x1d0c49143598026)) (q (w 0x32e460983a71233 0x232c4ae894512b6 0x148c6614af18b56 0x1e0a609cbf1195a) (w 0x105a609cc1317e2 0x336c4ad85730ade 0x304c670871b064a 0xe9c672871b074e))) (q (q (w 0x4c1ac8af10e36 0x16c0858a50864b 0x9bc14c832d0656 0xc96192896086b3) (w 0x249a20bcc9d11e9 0x140406a8a518e86 0xb8c62885af0b62 0xac33a871081ab)) (q (w 0x2e5403a84a9069e 0x230428c85150fce 0x2284373808b10ea 0x154405780d51906) (w 0x30ea06ac5890aa6 0x22c4398907135a 0x235c45d82e318a2 0x23ea06ac26f01aa)))))) (q (q (q (q (q (w 0x22c1718c5119b2 0x4c06a88cb115e 0xd6a06ac5ab04de 0x22c5fc435b84de) (w 0xc92578ccd10e86 0x19bc38840d581aa 0xd41a7848f172b 0x33420f84a90532)) (q (w 0x154402980ed0092 0x162428a85190aa6 0x23ec62089589827 0x22bc49a808b0892) (w 0x21cc53489ad1826 0x22be137832310ea 0x1c42578c3a715e1 0xcb41a78c1794fe))) (q (q (w 0x1f3405780ed0fca 0x162460985530a32 0x256260ec26f0646 0x2bc460e89350892) (w 0xb8c45786e50c2e 0x268c52c82b2915f 0x23444d6887f0762 0x11243e687d71182)) (q (w 0x22846008c130116 0xc8c45788cb1906 0x14b42d5826f0026 0x1b944d78c0c915f) (w 0xec452cc6170302 0x22c224890712ee 0x235c45d894105c6 0xc9406a852d115e)))) (q (q (q (w 0x23c076807a81ab 0x30763a1891e915f 0x304a61dc74311e9 0x255c172826f0646) (w 0x1b9c43a8a690b56 0x354192853105ca 0x22bc28c40d592e6 0xec46568905012a)) (q (w 0x16ac4ad85890aa6 0xb246578c12915f 0x31062d5895b195a 0xcb4628c7e70fed) (w 0x3374137835117ce 0x154c05788af1882 0x23544bf895b0b12 0x4c19185ab01aa))) (q (q (w 0x1c6a06ac32504de 0x29a460948af95e2 0x12403d48d590ea 0x2354572495b81da) (w 0x9bc19188af0a62 0x65c16148af85c6 0x1d0c190803911ab 0x244047800f050e)) (q (w 0x2541cf84450882 0x2fc438d83a71876 0x328c2af8c308643 0xc8460e861b0022) (w 0x201441e8aeb1232 0x21d443d887d14d2 0x4c2988ae51452 0xc86171871b074e))))) (q (q (q (q (w 0x2bc248cc08b1169 0xc9400988af0642 0x3a190c0d50e36 0x4465143258916) (w 0x325c09348af8c36 0x2fc453b4a298b92 0x25cc19088ce95e3 0x304e227800e8643)) (q (w 0x4c38d83a719b9 0x35606a832112fe 0xa1c190c5f70db9 0x35606a8960983b) (w 0x29da61dc2db187d 0x2fe415a4c418562 0x1f74137874314ee 0x22240098c4105c6))) (q (q (w 0x233c06a889914b6 0xd445f340d592e6 0x25c263cc3a717cf 0x148c4a440d581aa) (w 0xa2614486dc9907 0x258264fc3c50361 0x296c64640d581aa 0x255c2b08b311116)) (q (w 0x14045f8871b0996 0x14042658102991b 0x255c28084cb1892 0x35464685ab0207) (w 0x323651f8b308997 0x2522651c5711926 0x132e06a8ca30996 0x2cc437e857518a9)))) (q (q (q (w 0x31241ae8875147a 0x222c3008c4298ab 0x112459888c111a2 0x30042dd88a10116) (w 0x315437388890dca 0x1c6438d8a530b62 0x124a239c53708e6 0x2fc444588c114b6)) (q (w 0x232c2b085ab1662 0x11ce06a84cb08e6 0x28f459885610205 0x252406a8473112e) (w 0x35646780d51946 0x354081c2e3119d 0x123a06ac97112c2 0x256c2a9447389a6))) (q (q (w 0x10e2265c5190927 0x1462621c41d08ca 0x30ec4934c5592b6 0x32b61d3871a9877) (w 0xb845758c4f0ead 0x32be3fe883695d7 0x354009873b12e5 0x20a616e88289963)) (q (w 0x2cc265cc55b0a31 0x1d240094cc38ac2 0x30ec38d4cc781aa 0x30ee2808c110f9e) (w 0xb8461485ab1589 0xb2420b4ac584de 0x30f4196441785b6 0x22143e887e50532))))))) (q (q (q (q (q (q (w 0x105c6248a0f1116 0x16ac2d88c11158a 0x9bc2808cc71876 0xa6220bccb106ba) (w 0xb8456d4a0f932e 0x30ee31486f29853 0x222c3e88c291939 0x24845fc85711662)) (q (w 0xd7413783a70e92 0x265e4cb8b30987b 0x3322614c5711852 0x13e465980b902ce) (w 0x266c3e287a31956 0x222c3e880310eee 0x1f94195822f065a 0x1c6a0b3c26f110a))) (q (q (w 0x1f3c4908ac5187e 0xd741378c2905c2 0x31246168782958b 0x1f3c490894505b6) (w 0x42c0b34ac5958a 0xcb438d8a530e32 0x2cc444287e51432 0x1f3c3a48ac50ae2)) (q (w 0x9bc0098417187a 0x233c658835d01aa 0x35651e87da8027 0xa62009c01312c1) (w 0x5442f641678fa2 0x105e009897482a3 0x2cc22f6c4f50a11 0xe9c04b4ac58f76)))) (q (q (q (w 0x105e20b88e6812f 0x30a620f84a90871 0x5f43034c2d8a2a 0xf1c62e4c3d8bce) (w 0xb9c09283f6987f 0x6d40ff82549893 0x23c0074c5d836e 0x32ae10386fc993b)) (q (w 0x1bfa46ac28711a9 0x32ce2bb8cb186c2 0x1bca663c2e71935 0x28645784cc98c3e) (w 0x8c40b4af190e6 0x33462f188189997 0x6e40da822504a9 0x33562c9870c8373))) (q (q (w 0x9bc02d80b50089 0x134066404589ea 0x30d41c58b8280b7 0x164c28c4cd9983e) (w 0x4ec17c840a99b7 0x307c2cc8cd899bb 0x16de3c385b6983f 0x10e23c3c57f0a31)) (q (w 0x16446214cd9883a 0x23fa66fc5190a36 0xb143784ce1856a 0x2b6e16e8ada99c7) (w 0x1e92672c13b0bb1 0x2c403347a58ece 0x1fac4484ce7816a 0x22143fe85448fd7))))) (q (q (q (q (w 0x15ac2b68c3099d3 0xcac31b871899d7 0x33b622280388c6f 0x18da677c74b1419) (w 0x23e231bc7e91132 0x308a678c92119de 0x33bc47d4cf38e96 0x52c0b54cf59246)) (q (w 0x5240fc81da8297 0x2b944ee829883b7 0xcaa0fcc52b00c2 0x1d0466a49dd83b6) (w 0x33de13286cc99ab 0x25ca67cc4ef0055 0x31964a483a718ca 0x151a67dc8750dc9))) (q (q (w 0x29fc3854cfd89ea 0xe9c4938ad119ff 0x22ca568c9730e82 0x337649388ff19ba) (w 0x289c09d8b8317a9 0x1d0449388b30716 0xb8c1a781f9074e 0x13c400e4d0184de)) (q (w 0x3f407c85df015a 0xbe420782150736 0x22ec3a68d038276 0x7e46808907125e) (w 0xc8c1718ad1069e 0xe9c1d8839f04de 0x2b4620b8c6512e2 0x177a632c5b30e2d)))) (q (q (q (w 0x33546784d018d72 0x3224194854a99ab 0x32443ab856508ea 0x214c65e8ce3189e) (w 0x1e242d987cd1056 0x178c33d8c390f0a 0x307c67a890309ea 0x9bc506890117da)) (q (w 0x1d1c53983a70762 0xec466a83a7124e 0x29fc3844329874e 0xe341c587471706) (w 0x25cc1d38329124e 0x33aa194c41715a2 0x2864598845b115e 0x21ec4398a3d100a))) (q (q (w 0x13a42ea445b90ea 0x214e30d86e488eb 0x1752568c26f1901 0x32062788c398e9a) (w 0x296c4b88c6d0dc9 0x222c5984c6d85c2 0x31b66408c6d0ab6 0xd741708ad11291)) (q (w 0x3206429893895a3 0xb843eb887f12e2 0x156c6468c809913 0x31b46448ad112e2) (w 0x337420b832905c2 0x1d341d383b1073e 0x186c22d4ad1882e 0x24e464080110a66)))))) (q (q (q (q (q (w 0x31b46448c4f12e2 0x249a22dc5b905c2 0x1842568c3a715a2 0x7e44b84c4f8d12) (w 0x31b61ae826f05c2 0x31b4493874d19b9 0xe9c1d8839f082e 0x2a12568cad10652)) (q (w 0x31b422d4c818b66 0x1bdc5688395082e 0x22ca22dc3230652 0xe7c47f845b1a06) (w 0x2b441ca874d0762 0x105c19183290dee 0x116e36d8bfa8653 0x2b460ca82ff039d))) (q (q (w 0x2fee15a8231056d 0x24a636c10d1335 0x1ccc6114c89822a 0xa64512850a991b) (w 0x1752512c35d0ace 0x1b5414b44b38966 0x2fec1d4877c99ab 0x9045e44bfb856a)) (q (w 0x7625e4cb2d0696 0xd320a6c22b029a 0xd2a115c347041e 0x157462c4cdd81e2) (w 0x12dc0154ce389ea 0x33c63f186d899d7 0x33d61c783910055 0xaa2681c62908dd)))) (q (q (q (w 0x1e144424d0580ee 0x342631786f29a0f 0x50240ec81d0b91 0x6ca685c0ad0222) (w 0xc543784d0d8302 0x344604481409a1f 0x74a535c74b14d5 0x4842e74d1384ce)) (q (w 0xeac1594d1589be 0x1b9c51f8ade9a2f 0x346e0f586569a33 0x34761db8bc10e31) (w 0x142a68fc35d17b9 0xb940fc4d2189ea 0x34961da8bbc9a47 0xd12693c3730689))) (q (q (w 0x1e144394d2986f2 0x34b60308a249a57 0xdbe3ae87ef06dd 0xada696c4f51a59) (w 0x28fc6494d2f8fc6 0x11e620a84789a63 0x1fba55bc743156d 0x2bc1a347ef8eba)) (q (w 0x16ac38d8547073e 0x34d61dc82b49a67 0x1df269bc03d016d 0x156c37f4d398cfe) (w 0x1d246694d3b869e 0x2743c982b699a7 0x34fe31583169a7b 0xa643e8888b15bd))))) (q (q (q (q (w 0x35061b280610ae2 0x16da0fcc36503f1 0xfd26a1c71b14a6 0x335a52bc6e714ae) (w 0xd941f94cd782d2 0xacc6a3c1a91a8b 0x1f443ee8769052e 0x9b41638899113e)) (q (w 0xd326a4c3650756 0xf926a5c1eb07aa 0x149c3734d4d8492 0x354651e8ade9a9f) (w 0x18426a9c1eb0699 0x15c45984d558c46 0xa5c0ff83f29aaf 0xd8c6264d5986c6))) (q (q (w 0x31363a38a7286c7 0x356e27a85670a15 0x1bfa6aec73b14e5 0xdfc1564d5f8ace) (w 0x26ce21589b29ac3 0x358e13c84f91031 0xa5a112c22507e5 0x8920a7c14f028e)) (q (w 0x28f43fb42258462 0x359e09e85dc9acb 0x35a639386ad0e45 0x35ae08281070e35) (w 0x2b426b6c69f0e4d 0x1ca43914ad18c4a 0x35c61d789b69adf 0x15c46a086d718b1)))) (q (q (q (w 0x35d633c86569ae7 0x26a6bbc4c309c1 0x13a43634d79824a 0x35f612686ca9af7) (w 0x1bfa6bfc67b0e31 0x29ea6c0c3690ada 0x1aac2ed4d838c46 0x1176008845c9b0b)) (q (w 0x346a6c3c7290e41 0x280a6c4c5ef0d3a 0x18ac37a4997932e 0x2ab6556850c9b17) (w 0x363617b83bd17d1 0x5d260fc745183d 0x363e15482ad0616 0x1b92260c4c118d9))) (q (q (w 0x2e1e166826d170e 0x4fa636c0f1019d 0x1d043844d9181ee 0x2f665ec87f89b27) (w 0x1b8a6cac4a90919 0x12dc21c4d2b9a56 0x3f407883489b2f 0x366e07c807a9b33)) (q (w 0x367609185730b91 0x367e13682c70565 0x202e23d880b0f45 0x177a6d0c4a317a5) (w 0x266a2efc4f10e9a 0x1c645298d6b0452 0xa04141800e9b47 0x1b9c2e083f49b4b)))))))) (q (q (q (q (q (q (q (w 0x222c4488a5b0ed2 0x16fc2dd8a568b83 0x17062e086ff14af 0x1d0c6d3c2670da1) (w 0x36ae1e587209b53 0x1c8a6d6c72d0d4a 0x36b45b34daf879a 0x26da396c72d0d46)) (q (w 0x171c2e484db01be 0x64c30840df8f6a 0x17526d8c6231b5b 0xe443864db389e2) (w 0xe0c53f4db58cde 0x30826dbc70d0e12 0x15342a2810901b6 0x29fc1c0870a8a9b))) (q (q (w 0x30866db85991706 0xaa629c4fb18a5 0x287a6dcc4b901fa 0xdf40154dbb8c4a) (w 0x9fc153837d86f6 0x36fe0f6865a9b7b 0x9d441f8c510655 0x9fc1a2483f8742)) (q (w 0x1bba6e0c37f18a3 0x1b226e1c62b05fe 0x6ec2034dc584ce 0xd1c0ac80eb02ea) (w 0xbbc15782c3068a 0x26920ddc025077a 0x6ee1de81bb01da 0x365a6e3c0770a31)))) (q (q (q (w 0x108421c4dc98842 0x373606585569b97 0x1c5a665cccb09bd 0x26626e7c5450c6a) (w 0x32c1a549998ae2 0x374e10183f29ba3 0x114a543c743150d 0x4742e44dd5884a)) (q (w 0xaac0238b7a9baf 0x376e24585509bb3 0x1bf26eec36707e5 0x1a1438c4ddf86ae) (w 0x378e17b8b969bc3 0x19526f2c061053d 0xae26f3c4710cbe 0xc043794de985a6))) (q (q (w 0x15e421785089bd7 0x37be2bd86fe9bdb 0x3841fa4df186d2 0x37d60d281c89be7) (w 0x114a6fbc6690e11 0x16ac3f84df98846 0x37f62b08aa11bf7 0x35ca6ffc24f0ef9)) (q (w 0x16bc0c44d7385ba 0x129424f85ce8313 0x80c10483f89c03 0x38162b886fa9c07) (w 0x1ea703cb290e31 0x1edc0da4e098016 0x1a4455c47b7856e 0x382e13682b69573))))) (q (q (q (q (w 0x1cdc706c3c30e41 0x89c1294e0f8d16 0x2f5a113c3f507f2 0x2bda708c30900ee) (w 0x6341614e138742 0x385e03b82ac9c2b 0x1c4270cc1ed0cad 0x5540ba4e1b86fe)) (q (w 0x34be697884c9c3b 0x1bf20adc15b033d 0xc241554e1f86ba 0x2a12711c0771c43) (w 0x27f43f84e258b5e 0xb2c14c4e278756 0x34c437d4e2980c2 0x9f46ec4d318ae2))) (q (q (w 0x38ae004807a9bb3 0x171a716c27300cd 0x37a717c5ab0ac2 0xb1c59140df9ad6) (w 0x1e5c04f4b2386ca 0x38ce1d88c0c9c63 0x11ba71ac3790e19 0x1346444e37899e)) (q (w 0x37e62698df89913 0x542652c23f1949 0x17dc6df415183fa 0x36c634a8db09b7f) (w 0x260257cc5e315f1 0x148463949818c36 0xd8e16d836298e7 0x1d8a6a0c2dd1a81)))) (q (q (q (w 0xbac0fc476385d6 0x34b61378d2c83f3 0x2892009c7130025 0x69c1944a2584de) (w 0x167c01385a28653 0x168e29887628b3f 0x2892009c2910025 0xa44194476389ea)) (q (w 0x289612380388653 0x74a71cc01703a1 0xf6c5b24e3b802e 0x38f608c89ee96cb) (w 0x1c7a71fc6a10e41 0x3e41ce4e418d3e 0x18416e8d789c87 0x39160c882c29af3))) (q (q (w 0x1494092881d18b1 0x3c425a85a6903b 0x391e1cb85590aa2 0x2ed44a3856712a9) (w 0xb441d087d292ab 0x236c45188dd176b 0x38f438f4e4991be 0x942d34e4b8e46)) (q (w 0x154407880cc9c9b 0x341c37d4e4f8ab2 0x3946255848e9a0f 0x394e46e827511b5) (w 0x64681841d1591 0x334c2ea83130622 0x131c4304e5589e2 0x1c6c38b8545046a)))))) (q (q (q (q (q (w 0x32b272bca190ffa 0x6445694e59953e 0x396e105826895a7 0x176272ec41711b9) (w 0x2040074e5f8266 0xec413a82ba8103 0x13362668c849cc3 0x1042642c08d001d)) (q (w 0x18b43684e6384ca 0x399e34b871e9ccb 0x152c2a2810b1a6d 0x34de09d85dc8217) (w 0x37123d6c7b30f59 0x18b471c4e698e9a 0x39ae33d88ea9c73 0x154a736c0c30695))) (q (q (w 0x38c3ab4e6f822e 0x39ce2b386fa9ce3 0x175a73ac0f30279 0x16a35ec5d90d7a) (w 0x1a94393405b822a 0x39e6145800e9cef 0x7c273dc0bd0aa5 0x123273ec00d090e)) (q (w 0x362a73fc4d30846 0x18226c5c3110e92 0x29ba740c1810c32 0x36d43844a6f8e7e) (w 0x163c67a8c349b6b 0x9040f74e838b1a 0x1c84743c5f71d0b 0x3a263458bfd0cb2)))) (q (q (q (w 0x3a1e32a8e870cb1 0x196c32a824303dd 0x3a362c385569d17 0x3a3e2c885950055) (w 0x1c9a748c4db08bd 0x3a4e1ea83450486 0x16a74ac0470125 0x38f43084e9781e2)) (q (w 0x1aa63548d849c7b 0x21e26c2c66f0cad 0xaba74cc073060a 0xe6274dc21d0436) (w 0x298a74ec21901fa 0xf5c4f74e9f8e8e 0x3a8639189ef8e3e 0x26b474086d5056d))) (q (q (w 0x12e428e4845908a 0x86c1564ea3896e 0x3a9e67a870b1d4b 0x33a754c7350e45) (w 0x3a4c121834d01de 0x24439384d70072 0x5e2755c285011e 0x3dc28c4ead8432)) (q (w 0x161c0154eaf80ee 0x128c3ba4eb18b16 0x794061802a9d67 0x267a75ac345068e) (w 0x31b227cc4f709f2 0x31b61a58345022e 0x25b275bc20906dd 0x303a75cc8cf0c2e))))) (q (q (q (q (w 0x3a12607c2c50556 0x7841a24ebb8682 0x33c01581170702 0x374e1048dd29d7b) (w 0x3afe38c8a5310c1 0x3082760c3bd0585 0x2c741564c218e82 0x1ca46db4b1d854e)) (q (w 0x3b161c08b849d87 0x3b1e1bb83750055 0x3b261a58117019d 0x3842765c6c10bb1) (w 0x7a401c4ecd8236 0x3b3e34b8b6683d3 0x368a567c737159d 0x15ac2b68dd30eae))) (q (q (w 0x377c768c3f507e6 0x3b4e1ab83a70f7a 0x3b563868a970e11 0x285276bc16f054d) (w 0x16545e64ed9947a 0x3b7639f8c269db7 0x1c62500c3071401 0x27ee163826d13f6)) (q (w 0x1c2c384859b19e9 0x3b863148b7c9dbf 0x3b8e56c8a971dbd 0x3b9617582d911e9) (w 0x3b9445482d31149 0x3b9e17f86f29dcb 0xe045e54ee98c5e 0xc0417f80189797)))) (q (q (q (w 0x3bb63a48a629dd7 0x80c6d180e11951 0x35141fa89a115be 0xd943fc888b1132) (w 0xeac30189fa8407 0x61c3d6816a93f7 0xfcc14b8d590352 0x26ea0d4c365044a)) (q (w 0x8962a985510186 0x146428a80f919d5 0x26ee0c08c768f5b 0x87a4ffc38713fd) (w 0x152a361c6c30d6e 0xb9453b4ca98ace 0x29d2675c6e5059a 0x33026acc089088a))) (q (q (w 0x39844894eef82de 0x5ec6ac840706e6 0x3bbc04588ff0392 0x356600b80850276) (w 0x2246ac825b19d9 0x249c1698c769ab3 0x35661628d591cc3 0x356446782d718ed)) (q (w 0x2c6c29389611272 0x1c826acc6e50dc6 0x188c6d44eef879a 0x34e63408d389de3) (w 0x196432a816103dd 0xa2c33481f083df 0x3c46cc8347046e 0x3bce25c82170056))))))) (q (q (q (q (q (q (w 0x43c1468583019d 0x8441a48345173a 0x102407b83130056 0x12e439f8ef3081a) (w 0x3bd6140800e9de7 0x3bde347825d0d95 0xaba77cc3d30e4d 0x3a3c28c4efb82ea)) (q (w 0x1bac532809c9dfb 0x2e9a532c2ed0022 0x940ba4eff947a 0x3912780cb7b00fa) (w 0x1fda781c27d05e2 0x3b661ab87d31db2 0x1ef4196855b197d 0x9f41788b96997f))) (q (q (w 0x3c1e2458e8a9e0b 0x3c2634887370e49 0x1a2785c7b10ee9 0x378a034c7510856) (w 0x23c5fb4de39c7a 0x3c3e1de83469e1b 0x25aa64fc3c7193d 0xf4401c4f11824a)) (q (w 0xd941fa4f13879e 0x14ac29388aa9e2b 0x27de04889f69e2f 0x1844858763125d) (w 0x3c6624586548ec7 0x20726aac6911aa9 0x96c0e4481d8aba 0x146c433807a9e37)))) (q (q (q (w 0x3c7e5b287229e3b 0x3c861ec83db0361 0x27de79089f70e4d 0x3b8a634cc69119d) (w 0x264447c4f218e52 0x3c9604480389e47 0x33d4793c173055d 0x1dc28c84b5170a)) (q (w 0xa046094f299322 0x1b6c1554f2b8506 0x3cbe34d87269e5b 0x3582798c4b513fd) (w 0x19d43854d6184fe 0x188c0e84f33871e 0x1d345ea4f3584ce 0x5fc33e86069e6f))) (q (q (w 0x47608e809e9e73 0x3cee17286150dd1 0xd3269bc74d1a6d 0x39b279ec119022a) (w 0x19ac5e68e6d86fa 0x2ff279fc27f0cae 0x3ada7a0c02b0906 0x12743d04f43893e)) (q (w 0xe0e1c1802a893b 0x25827a2c5711249 0xc2403e4f478ae2 0x1b727a4c2a7055a) (w 0x2abc38d4f4b8be6 0x3d3e26985509e9b 0x25b27a8c28b0db9 0x25b27a9c96f0bc6))))) (q (q (q (q (w 0x1c647aac96f0cf6 0x3d661828d049eaf 0x1bec7a3cf471291 0x3d7617782a69eb7) (w 0x178c3034f5f93fe 0x2ab655686e29ec3 0x244c548c26f1521 0x3d9607680cc9ec7)) (q (w 0x1b327b3c4171225 0x90432b4f698e9a 0x2c4c6254f6b8492 0x25b44b788ff1afe) (w 0x3b943724b13919e 0x3dbe1eb80389edb 0x331a7b8c1e702c5 0x22cc6bf8f73988a))) (q (q (w 0x249c4b78961119e 0x3dde13788e69eeb 0x87a7bcc28b1e95 0xd944734f7b82e2) (w 0xe627bfc9271efb 0x3d5a7c0c0270052 0x25327c1c8731432 0x258249ec93d0a4e)) (q (w 0x1247b24f858a46 0x3e263a186cc9f0f 0x263a7c5c2ef1081 0xb1c496498f930e) (w 0x3a4c7c98f120a 0x5dc10f4f8d8196 0x3e467c385189f1f 0x32b27c9c3090551)))) (q (q (q (w 0x1c40074f739ee6 0x3a7cbc5191f2b 0x3e6601c808f0896 0x23fa7cdc7491419) (w 0x3a7cec8e7059a 0x39ac4744f9f808e 0xaae13e82aa9cd7 0x1b327d0c41f001d)) (q (w 0xdc1ee4fa38e9e 0x3e9e15f80ac9f4b 0x3ea613783510659 0x6a27d5c05b0aa9) (w 0x302c743414f829e 0xb6445941a98492 0x3e442a94fad91fe 0x154424480389f5f))) (q (q (w 0x19641a085569f63 0x3ed616986e49f67 0xab27dbc9d3001d 0x45c0664fb986fa) (w 0xffc3784fbb81e2 0x3eec2ac43ff8bba 0x3e261328f889f77 0x28327dec73f1845)) (q (w 0x2d742ac4fbf8e7e 0xf9a7e0c035022e 0xbbc1544fc3806e 0x3f1e4ff82a89f8b) (w 0x249a7e4c4b51885 0x235a7e5c9130f7a 0x241c4bb897f14b2 0xd5c46f4a599236)))))) (q (q (q (q (q (w 0x9f47c54fcd86ba 0x3f3e17982aa9f17 0xaaa7afc27d1ebd 0xd47e14fd185e2) (w 0x3ec07e82ac9f87 0x3f562c2802a9fa7 0x3eee005848b1f75 0x87a7ebc2d71361)) (q (w 0x3ee219ac33d066a 0x3e341a54fb984fe 0xdf47dc820d02e2 0x122432c4fd984fe) (w 0x5da7edc03917a2 0x17bc5a74fdd8516 0x3f860f2865a9fbf 0x23f27f1c2cd11cd))) (q (q (w 0x3f727f2c8f70a5a 0xcd619a8fdd84fe 0x23927f3c3070551 0x2f9c45d4fe99c92) (w 0x246c4b4892f11de 0x23fc1d089269fd7 0x12d42a84fed9226 0x1b727f7cc290872)) (q (w 0xd45ae4ff184fa 0x29627f9c5511f5e 0x241c49782d70742 0x3fd648d897f11ae) (w 0x3fba7fbc57f1591 0xe9c495446588ca 0x19ec59d4ff9922e 0x246c1d3892e9ff7)))) (q (q (q (w 0x304660889129ffb 0xe5a0f9c1f30495 0x1c5a7f9c5511fe6 0x3ffe4398a191eaa) (w 0x261e4c3898f11b5 0x259c45c8525129d 0x304438d500190da 0x40167ff86e4a007)) (q (w 0x1a5634a825f1ed1 0x23e2803c25f0071 0x65c01c50098762 0x394a0cbc2c3001e) (w 0x77c01c4e5396c6 0x1be037800ea017 0x40360158c95001d 0x4032037c06f0055))) (q (q (w 0x195a806c0bd018e 0xcc2807c5f703d2 0x4cc2ef501186ba 0x361e3458d86a027) (w 0x405648583ab11e5 0x3d2a80bc4d516b9 0x3d1c4b950198502 0xaa40e282aca037)) (q (w 0x407e7e68912a03b 0xa9a4c7c98f11cd 0x5b40b1502182e6 0x239c1668298a047) (w 0x57c36e502591fe 0x40a64d188fea04f 0x40b64ba902b9226 0x40be16682e51149))))) (q (q (q (q (w 0x40c632a82430cb5 0x2102819c57112c5 0x9d447f5035863e 0x23e41d08920a06f) (w 0x10341878b9ca073 0x184556503b8812 0xc6677a8318955b 0xa9a3bfc0ef0efd)) (q (w 0x87a77ac27d05e2 0x146212bc1df04ae 0x1abc2ed503d80ea 0x154c806810f0d5a) (w 0x41061d5890aa07f 0x410e48a83a71251 0x246c4888571121d 0x1db63b6891ca08b))) (q (q (w 0x1182823c04d001d 0x19ec8214a139426 0x247a824c71b1ff2 0xb0a825c90d074e) (w 0x331c45b504d814a 0x25f44b2892b11a6 0x3fec49248b7922e 0xc627fdc9631222)) (q (w 0x2b7c48543198506 0x237637f8fcd11ba 0x1ef25bbc18116ed 0xc3403e4e599cb2) (w 0x25da7e6c2ad054e 0x3e52819c94b2066 0x414628c904f97de 0xaac36e81571081)))) (q (q (q (w 0x1ef2155c27d05ea 0x3e1a06acb7701aa 0x154c5ae9053806a 0x30a42a850558aa2) (w 0x41660ce82c2a0af 0x3a82dc0a3080d 0x1a2c7a0505d9b7e 0x3dc67b88038a0bf)) (q (w 0x249a830c5711299 0x3d62831c8ff0756 0x3a832c27f06e6 0x9fc36e50679e96) (w 0x249c1d58b12a0d3 0xeac4804b1391fe 0x9b447f506b9252 0x41be5898974a0db))) (q (q (w 0x1b72838c1e102c5 0x30543725073851a 0x41de0c5824aa0eb 0x2e8283cc68b0e4d) (w 0xd0c32d4ba18516 0x23fc58b88ce8687 0x24ac3f88902a0f7 0x41fe7a386fea0fb)) (q (w 0x420649c85271291 0x420e16982d71189 0x149c49b498d931a 0x421e3718b1b210b) (w 0x23fa844c1910495 0x2864845c9270fe2 0xdf41a2508d90e6 0x1c4421a89c2a11f)))))))))) (q (q (q (q (q (q (w 0x412682487169387 0x4246499852d128d 0x421a849c6e3210e 0x175a84ac94914b6) (w 0xbdc2034ecb9d96 0x19ec83e509784ce 0x14a4459507d8e2e 0x87a84cc9391292)) (q (w 0x41fa7eec33b1fba 0x97c206509b947a 0xd1411b8408a13b 0x41868308964a13f) (w 0x428647e857111f1 0x1196232841f0aa1 0x3f92851ca410dc5 0x252a600cc0105ae))) (q (q (w 0x2b027f2c93b0a4e 0x3b1c1a44ac18e7e 0x994763821ea14b 0x7945d08177214f) (w 0x3f2423250a99d8e 0x42ae51e8fca88cb 0x83484750ad912e 0x23e2847cfb904fe)) (q (w 0x1db2857c8c90302 0x2b7c47350b197f2 0xe40648558a167 0x42de4ff821ea16b) (w 0x774007844b2169 0x7762ac80cb03c2 0x7c285cc13b1d95 0x42ee596834b0482)))) (q (q (q (w 0x42f62ac84ab06fa 0x421684885232109 0x952726c0291c99 0x3ee2848c77d0f8e) (w 0x7d406f50bf8b0e 0x156c75886ff0b92 0x37e38d8717046a 0x1452860c36b0dfd)) (q (w 0xefc84e50c38afe 0x12243468654a13b 0x3f562c08fd4a18b 0x346a5d7cf6b175d) (w 0x19e464a4d1b8d1e 0xdd45d49070a18f 0x43267ea85d8a0e3 0x3f5407e84ab0b4d))) (q (q (w 0x8ac1a385591d62 0x4212865c0cb13a6 0x146a866ceb11faa 0x42f44e950cf9f3e) (w 0x147285ec27f0196 0x2a8438c50d19d62 0x37461468dd09543 0xa2c1a6824b13c9)) (q (w 0x9b44ed8d16a1a7 0x1b3286ac1811896 0x12142ac50d78d2e 0x24da86cc039067e) (w 0x436e4a089330ae2 0x3c3a86eceb10aa5 0x21443204f0f850a 0x27ae4f5834aa1bf))))) (q (q (q (q (w 0xd2c73ccdd11cf1 0x155c327848b21c3 0x3b1c787464f9d8e 0x23dc2938f22a1c7) (w 0x4396248802a9e47 0x27a873c57f1b8d 0xbb44514107820e 0x9bc19550e985c6)) (q (w 0x7546ba50eb86ba 0x1fa444c832b0e32 0x43b606085529aeb 0x23da868c07921a1) (w 0x23f2877c8e1059a 0x16a878c8e5059a 0x220c2a885590b0a 0x35d2879c08b1bf2))) (q (q (w 0x296c1ae8e1f0cbe 0x15626bac875147a 0x14cc45250f581e2 0x3a791c8f71e46) (w 0x215444d40838106 0x43de038851c9137 0x43e617482eb1141 0x17642ea813919f1)) (q (w 0x24ca67cc74d219a 0x43ee78b88ad0a66 0x1752660c08f1981 0x1d342788cf71faa) (w 0x21ec4258af8a1fb 0xb8c880c6e521ff 0x440e4b688cf11ce 0x25ba882c57f1b65)))) (q (q (q (w 0x1922881c6132206 0x3ac09e414d829a 0x1d043874649821e 0x1f8c43d8d58a20f) (w 0x28ca3f1c84d1096 0x35663a6884d8276 0x22cc3f189bb15e9 0x1f8e4a4910105da)) (q (w 0x264250bca170dc9 0x285c17688b308ca 0x440c7a986130fc6 0x1f8e4b688cf0cf6) (w 0x18220bec17d0c11 0x285e43d884b0302 0x1bfa6b8cdf11ae1 0x15c45c6832f1d6e))) (q (q (w 0x3872880c5231c0a 0x35ac2e65103841a 0x1d5c40b899b09be 0x1f8c4b745cd8046) (w 0x442638a86048fc7 0x3f52885c2e30406 0x13c487e85d50cda 0x1c6433c90fd8e9a)) (q (w 0x296c88589272212 0x442e675887b1096 0x30f4303817f0859 0x21ec42588751442) (w 0x1a140be842ca21b 0x306c37f836b221a 0x2f1c2d785b10a46 0xb8c88589611e8e)))))) (q (q (q (w 0x212c43a8a3d1442 0x10b64a48ceb10f6 0x79486481391e81 0x1d3414283bd1732) (w 0x249c33c891311fe 0x80c38c8d751362 0x23fa4d8ca5b05c6 0x2e663058b570302)) (q (w 0x244a6bac36d1bdd 0x26c438a83291732 0x1b542f0887b1096 0x3aca4d8c61319d6) (w 0x1bfc284875906d6 0x3d1c2918e051836 0x179c6ba89b112c2 0x28f421686d30bca))) (q (q (w 0xb8c67588751442 0x25cc4a4861311ce 0x21ec4259108885b 0x18240d581069363) (w 0x23fc04588b30a56 0x35ac50b892707ee 0x212c29b85b721fa 0x1da443e879910f6)) (w 0x19e452985b910fe 0x50bc7190d0a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1801489334609272867),(3,222655534088210),(9,1008898684031033397),(17,224855228514332),(24,222656339492894),(33,1873531533806469175),(34,15827716289542090039315),(39,100067571908760),(40,837767947586076827),(44,14499523684190199717909),(45,12483526811),(52,7890540700787627417682253623500818),(55,7859231816388424515733),(63,116560313409685),(64,106663500832921),(65,106664910143641),(75,792320012116377257676477235225),(98,873801142920011931),(106,37782732306603249683062825),(111,4259959620607583615838609139337373747832881225),(116,130869614444426742494085140),(129,92367097372725),(131,84628312650745602659000328),(133,7018411948854286449054533474811925),(142,84628386437721897497206792),(147,23576414872910430543773720),(165,1315105519970877477),(166,7342970122034726864140270297251879),(167,435612607472192712366031549903601534386215),(168,1342132618984276011),(169,1035927981531652261),(173,819753550150434983),(179,15532428756830967447572),(190,13208337187768711323683),(196,106390158035979637269012512),(203,510089936098419493731738828946),(204,127558852403363),(212,8707921659766834151599),(216,15503573150),(220,6166585411447797499450269177774088),(221,58337607614451320251367581),(237,1342130966160039973),(238,986399381619318955),(244,1058459173606678686),(247,71939794188730202393526444),(249,4827792899038322532088157576675490),(252,37783396357864705432633369),(257,126941897095516477280682037),(274,1058466873409495212),(275,792373505903281064101879808032),(277,855786745484386458),(299,71335294196275858717909156),(317,6369374840931900075437192479227932),(324,15168102547),(327,8338766090915047293074),(341,1121496924677275796),(396,614076899472182916168176525480),(400,15772041379),(402,1058466322579734674),(404,76775939702581303783628841),(407,520014602124716410713876761506771750051868),(410,71333670855770826777927848),(417,71335294344902343807885467),(428,28685404098480700806685072708070102317776863928348),(429,11363613216609780801565),(433,11363487112521276825641),(439,22971952030670855738851356),(446,112162871140533),(449,1139522868595876012),(457,13020618931),(458,1135012671898730676),(459,14228742341),(477,23576414949485369715179550),(484,140754602696887),(495,1144019871287689398),(496,9445872488058130366619),(511,9445854485755524030655),(523,1144037462735388731),(534,2341843274829426185104742682700425925997953522649126395945),(557,71939757146614470708412578),(558,99135754527523827859398681),(560,812120101089506725772176728089),(562,15638159557),(569,128656552321218),(570,140752589652175),(572,12175256455500821782597),(585,990912326625591445),(590,29017651170518961557438492),(601,1153051811836035277),(608,1765463286167887918),(609,210015244394575),(613,990912328840413336),(614,123159329726664),(636,31132976175410885589000222),(639,14757800629119163580434),(678,57491017589530227767376192838092308498),(687,106389051217826065685258313),(719,1135030266232520916),(721,36573843403010711197589529),(731,3542202753600092225566),(734,2804103279580172009500),(736,309521583406484639259858272312),(737,9445795942808658911405),(742,4259921471595435760966298947619563121364271132),(751,1013430875927879840),(758,12544200351321898524740),(782,116560514154520),(795,1039908020416364322709259640882),(804,105563922063512),(807,586854611130726402679935295642),(808,72241988714110318246510746),(823,139104127639708),(842,8707903658013849297071),(849,140754603008207),(852,1076490618170736800),(862,130307229188256),(865,9482675895965591093412),(876,237501088940082),(918,140204712976577),(936,213859441066002),(937,102762089264516544363667481),(938,216058464321554),(939,216059135492124),(940,218257487577106),(941,220456510832658),(942,220457182003228),(943,224855362748446),(944,229256563884124),(945,41874576550409952040758813476614742041),(946,3481897),(947,3514709),(948,3547457),(949,38388006954229444257472567),(950,9371810782839703584831),(951,3252489),(952,27203708975719462916685852),(953,7707630123940640769769795096002590),(954,217708402933788),(955,220457316237342),(956,222656205258780),(957,15237506052525516251210),(958,213860246470686),(959,9445602264933326889115),(960,217708537167902),(961,116553870131224),(962,227055728476210),(963,123709756711060),(964,231453774987314),(966,3219733),(967,3252501),(969,2547993),(971,3449113),(972,3514649),(973,3547417),(974,3186971),(975,3219739),(976,29017651170518961221894172),(978,187473309876274),(981,22971951954095916701679640),(982,1067474072261599404),(983,3219749),(984,3252517),(985,3186983),(986,106390084249006641569701961),(987,257508455162200752619421728776),(989,14056855885013754511392),(990,1711436584052072507),(991,3186987),(992,3219755),(993,84628054283738580041015304),(999,38388006895682099480059957),(1000,3449141),(1001,792319407653467451461401509913),(1003,3547445),(1004,1697891148137685042),(1006,3449143),(1009,70730757666142477465149561),(1010,3383611),(1011,3416379),(1013,3121467),(1015,174277693636636),(1016,1720444882952658999),(1017,1139516821147672730),(1021,15975173135897138233376),(1022,3383643),(1026,3481929),(1027,140754199945385),(1028,3219787),(1029,10441334570166161858626),(1031,3514715),(1032,3416411),(1036,229254751731762),(1038,240188780735814989583839830041),(1039,3449173),(1040,210564597612600),(1043,3219821),(1044,29319587364915352709799961),(1046,96717644530287597978984473),(1049,1071985919098699949),(1050,7121298999747328417952),(1054,3514721),(1055,19647258443769187041361961),(1056,6789217068525479542932),(1057,136901613240344),(1058,124825391233283209270992934),(1060,3449191),(1061,3481959),(1062,1153045213155434649),(1063,25390246315180194898550802),(1064,3416427),(1065,1693419985244192809),(1066,3481963),(1068,1711466822836650043),(1071,8781713157805590323373),(1072,4095654622004349616158),(1074,1153051262549876912),(1075,14295793821),(1076,9298167939327208292548),(1077,123159933067357),(1078,123155503849561),(1079,819738699427684393),(1080,819747501359243321),(1083,4464548966684787482649),(1084,6936804533563573993620),(1088,103366442524835),(1089,1117015866313211993),(1091,207266331328572),(1092,1693419986854780953),(1097,139104127525077),(1098,15772180658),(1101,3137899),(1111,7748692595648568592598700642344985),(1115,53174231578040400452942991209448595562),(1130,855785096552505507),(1134,14020390289414376366172),(1164,126456118951960),(1182,8634031099576356520025),(1194,1008926177526521949),(1197,98966449619093),(1216,89464975092337560468619289),(1218,112161730027669),(1219,9150449851756031451193),(1220,864791196093849657),(1221,58035376137026914900451385),(1222,864791195288543289),(1223,1116998272919437369),(1224,117111143178393),(1225,1071986469458452675),(1226,36573843407511011618914354),(1227,4612100382032457539620),(1228,1697925786243965013),(1229,215509513912350),(1230,2877989338365145890834),(1231,31132717844420014532444178),(1232,1711436585125814325),(1233,1720444884026351671),(1234,869299194237984922),(1235,129207382008015),(1236,185272944148510),(1237,2761035),(1238,3383607),(1239,3088695),(1240,113945944440104514614976575),(1241,210472778962622732014591377426),(1242,1062978719374139562),(1243,2878034374362090684444),(1244,140203773485214),(1245,84119552073767),(1246,8781708649255677542556),(1247,106665178718370),(1248,13020651699),(1249,626468994619286449688080244892),(1250,139101912670395),(1251,1139541013624758459),(1252,139103053766828),(1253,3137877),(1254,15772475570),(1255,93695551328666912121307177),(1256,7121289991998116454554),(1257,120960977428627),(1258,8154316667325106069658),(1259,140203705983135),(1260,12544457057050414456914),(1261,2941239),(1262,6369414459848860486064506487029797),(1263,17114833134),(1264,17114833103),(1265,140201558532283),(1266,986401580642582683),(1267,1153060607593504957),(1268,140203706138811),(1269,71031550085839609549504658),(1270,17114800366),(1271,140754602680507),(1272,129208120066218),(1273,16040911006),(1274,1071985917487964323),(1275,17114652855),(1276,1715905546647167026),(1277,38387195247935761393557543),(1278,1724912745834782745),(1279,112163139592373),(1280,1148554809278210229),(1281,11363757331797856657444),(1282,1153060608667033781),(1283,136904768495800),(1284,136904768495797),(1285,38387453335714659312222246),(1286,140754200043703),(1287,14056689230934203318292),(1288,1153058409375342775),(1289,933438224939473992712290902041),(1290,1711436584387829820),(1291,19185134082485753987314989171250700317269606664350508712919081),(1292,3383679),(1293,3137913),(1294,207266465562686),(1295,136904768397481),(1296,3416405),(1297,2793801),(1298,131405465313438),(1299,139101912703165),(1300,4259921471595435760967508242320001734476529688),(1301,36573400640615597048528916),(1302,123709756711066),(1303,94903075195733588503314474),(1304,9445602263833614033056),(1305,140752589496480),(1306,1720444883154198590),(1307,1148524020402397338),(1308,2548021),(1309,136904768757953),(1310,3416445),(1311,3121529),(1312,207266331197500),(1313,16980287681),(1314,120960574922947),(1315,129207314800794),(1316,169881123831858),(1317,1139515171880214682),(1318,9445602264933326987424),(1319,1157554312488698058),(1320,17249050688),(1321,210015244378174),(1322,136902688022697),(1323,299610809463487925791524094008),(1324,5111781307899804131835154268667960),(1325,3449209),(1326,2629943),(1327,120960574922953),(1328,1612358492768493606),(1329,17181909193),(1330,36573843362466766256283668),(1331,140754468438177),(1332,3416373),(1333,136904298733749),(1334,115465402853035462605004832),(1335,1139547610694770881),(1336,140754199961781),(1337,17181909223),(1338,113262516822174),(1339,442392),(1340,3137889),(1341,8781695141208057634985),(1342,3121493),(1343,16980484252),(1344,9445872504002324308144),(1345,169882935853116),(1346,1720444883556876367),(1347,139102986444981),(1348,136904768413877),(1349,11363446581224343371796),(1350,126457663258821),(1351,71939794188723605458084010),(1352,11585118262331840045082),(1353,869297544769216676),(1354,58337681405931764070031520),(1355,139104127262901),(1356,9445602264933125660832),(1357,9445881511201511907504),(1358,17114800363),(1359,3137917),(1360,4686036005156035461182),(1361,15384998937023700566036),(1362,1153058409375244441),(1363,140754199945369),(1364,1071984270165958695),(1365,14093884488297558319159),(1366,299612924825381814909878575129),(1367,210564597743704),(1368,70124486727690471777525896),(1369,1693419986250899511),(1370,1153051262549885103),(1371,9334921800491338236073),(1372,1148544913740734630),(1373,1153027620096835743),(1374,693273021061321334668216442900),(1375,693273021061307823869334331412),(1376,1139547610761879745),(1377,1153060607593291933),(1378,309514329740872988887852949536),(1379,9445777927860393476271),(1380,121510263562434),(1381,13825925294),(1382,1067481769648562348),(1383,2089153),(1384,9187518980837935972488),(1385,7121298996998348071081),(1386,70126220762173494508462216),(1387,70126220802705891154796680),(1388,140754468643004),(1389,93090424349585941761245209),(1390,93090424327067394069930009),(1391,1711436584052072501),(1392,36573843380487764587225113),(1393,9445602257235134111805),(1394,1693419986250801177),(1395,213310356422684),(1396,11363739320698083385380),(1397,118788325313792732328960025),(1398,1396149973103861813),(1399,96717644530287598515912729),(1400,1697926884815757336),(1401,13872496536165005205529),(1402,13208440772759567261734),(1403,1396149973305196599),(1404,1612358492768501863),(1405,14130498728526183071776),(1406,140204713017564),(1407,1053962723154034835),(1408,1153060607929049276),(1409,1612420065218322530),(1410,1062977069368344687),(1411,106389051217826615239647257),(1412,208919893876828),(1413,128658297348243),(1414,1693419986049572889),(1415,1071986469458731210),(1416,14130620340011451170884),(1417,70730646814520908402647144),(1418,3137847),(1419,108202919607636519910039593),(1420,93090424309049696622772249),(1421,1693419987324903509),(1422,5030565002197725974164590453653668),(1423,140754603065407),(1424,855787295844262058),(1425,11363757335096324431908),(1426,4612231013362907709496),(1427,4686036005156035477596),(1428,210564866080828),(1429,7859141737248246145160),(1430,855787295844245658),(1431,589330793994077820207731531930),(1432,1711436584052023349),(1433,8634062628077853696147),(1434,4685896367175817945138),(1435,14130642861308592717856),(1436,4464607518978239905880),(1437,1720444884026400827),(1438,139103322112160),(1439,36573843380489414056230980),(1440,38387859353256356664008745),(1441,13872496536163998695449),(1442,8781695141208057520291),(1443,4686017990757257560120),(1444,38387859380283454134116440),(1445,17181958375),(1446,17114833127),(1447,15168192699),(1448,1058470721700061338),(1449,16711688373),(1450,16711999681),(1451,15168135351),(1452,11363464597822077575204),(1453,139104127262869),(1454,128656686538949),(1455,140754602803387),(1456,1148531167630712990),(1457,102266795630643),(1458,140201558532279),(1459,1153061706165395630),(1460,9445881511201578803369),(1461,140754602647727),(1462,17114800359),(1463,13825990830),(1464,17114833145),(1465,17181958319),(1466,11437274092115052650534),(1467,11437445232199628939305),(1468,1067476271016558792),(1469,64079857656643871470452882),(1470,17114800360),(1471,923343489412317364),(1472,38387859321729511347200025),(1473,139103322218668),(1474,139103053717676),(1475,4464580473187998277668),(1476,1076488965346123938),(1477,5679629346612557052161115407196180),(1478,15495828025202067570717),(1479,140754468692181),(1480,14094177265709348806750),(1481,14094177263506634424379),(1482,1139539913106489500),(1483,8523251547150365376681),(1485,8781695137907845111984),(1486,123156108107928),(1487,71637414930178279128506504),(1488,1058450378654703779),(1489,1720444883825385566),(1490,13208364209916567019555),(1491,1711436585126076507),(1492,855787295844130979),(1493,12080996517),(1494,1153060608667033787),(1495,71335294344894647226482863),(1496,8523206504556082290853),(1497,77379997207428838781845688),(1498,96718677692073663307112473),(1499,7158192487895150117023),(1500,93090719474970923953963037),(1501,93091900048575593386844185),(1502,1720444883153960991),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,633893309792395881202069209262),(1506,1711436584051974173),(1507,1711436584387518493),(1508,586854307718535750471763902618),(1509,9335110951675620638893),(1510,15906726044),(1511,1058458075168858268),(1512,16040943774),(1513,490950638600290332),(1514,1153045214430601376),(1515,7416419872882147139732),(1516,176479737151544),(1517,209465085984824),(1518,4612231013361833705528),(1519,77378373745326615895974041),(1520,140754468823228),(1521,9298082356639026282652),(1522,76170591772478738653487284),(1523,96717644530288698228908057),(1524,8523251548799699968169),(1525,1139547610761666747),(1526,16980336833),(1527,15772065955),(1528,1720444882952609847),(1529,106389051217826614904102937),(1530,127008828047506),(1531,15504007314),(1532,864791192536604731),(1533,117579473290164895983525938),(1534,1071985919098699932),(1535,8781708649255543267484),(1536,67707225415796216883257401),(1537,819747501359702073),(1538,7859182271295569412253),(1539,71939757254703061325463715),(1540,96718677547955176495046704),(1541,8781713157803979694253),(1542,11437260581316170539046),(1543,55012692590050775334330425),(1544,105565599555647),(1545,15503474834),(1546,864790095776915513),(1547,139102986403996),(1548,32039412254177979615526942),(1550,15772082339),(1551,139103993340097),(1552,16980385979),(1553,140754200043673),(1554,1878054926186668085),(1555,1153060608600088769),(1556,13624737989),(1557,140754199961753),(1558,120960574906568),(1559,140754200355000),(1560,38386272807148185243189276),(1561,14130485216627722174490),(1562,1153060608599883932),(1563,123159329734856),(1564,123709823779009),(1565,16711753912),(1566,13208364209916566904867),(1567,113262651236535),(1568,1499160),(1569,15638036677),(1570,3137857),(1571,15827743316089871466576),(1572,96717644530288697490612249),(1573,108203546810446375008264233),(1574,16711999713),(1575,1058473471284887718),(1576,855787295844245674),(1577,218259165700130),(1578,990909028090732696),(1579,7870446465324424555621626866401308),(1580,102762273749971679968665625),(1581,93089686452799196591702036),(1582,6166585411447797499451368689418248),(1583,1878054926790713394),(1584,1878059874593038386),(1585,693275741697894364184561655833),(1586,1720444884026613839),(1587,17181769848),(1588,109962438058089),(1589,119855291048031),(1590,66801195160903945496641682),(1591,1153060608600088764),(1592,12544200349672429494291),(1593,12986944728738130665545),(1594,213860716535842),(1595,1253430),(1596,96718751479049958145302553),(1597,140754468700379),(1598,1873531533605134386),(1599,14765694997),(1600,1720444883556851791),(1601,116556353511513),(1602,13020446879),(1603,1693419986854805529),(1604,12215083160),(1605,732891938021731965830582026265),(1606,140204444229785),(1607,8154289629232989634696),(1608,11363577187812761837597),(1609,1693419986855043128),(1610,1071986469458256035),(1611,115465402853035462873514063),(1612,1892424),(1613,792320013149539043741067051033),(1614,13020618914),(1615,127006546583735),(1616,1396185707433099319),(1617,37783396411918896480059445),(1618,102266125508775),(1619,140754200043544),(1620,104576695492558151838416922),(1621,1711436581904424997),(1622,1720444882952659003),(1623,2892123),(1624,1711436584052023325),(1625,1711436584387567645),(1626,8634085102639039438944),(1627,6369310517320004572560590169923634),(1628,14295400541),(1629,462804125553516762099777406969906507005977),(1630,1765480878152605755),(1631,7708093141925606582600031508324402),(1632,13490380962),(1633,14020088499305101877301),(1634,973057444721689385484767756322),(1635,792320013149539043741066928153),(1636,16711999672),(1637,2988723862498156314652),(1638,123157584019480),(1639,114859537981652103437107245),(1640,1878059875398467634),(1641,136902688121016),(1642,11363640238757300838436),(1643,22972025781609006702493714),(1644,13691846853),(1645,139103322153108),(1646,8154307660125851435165),(1647,128108205875348),(1648,1396215944204189746),(1649,12544222869319833788441),(1650,1153045214430503065),(1651,83419239239165634297397269),(1652,14056842373115293614154),(1653,206716307046453),(1654,13490307230),(1655,136904298733751),(1656,170980635459634),(1657,136904298733721),(1658,139101912670389),(1659,9445804952206936907949),(1660,68010157928053215750725721),(1661,228706539601976),(1662,12765570287955625025562),(1663,140754468438172),(1664,9445800446959183167648),(1665,1121510669915029640),(1666,7859159753297432559769),(1667,4612172461069388365874),(1668,136902688047273),(1669,67706930276891641863372936),(1670,732891939128536614101915607076),(1671,140754199847065),(1672,1008911880453062809),(1673,8560158546095726952584),(1674,58492846944351301531223146260305518617),(1675,93696436785893249061896230),(1676,37783396389402548013301813),(1677,1062978719843836079),(1678,115463853326510728799469615),(1679,37783396461460141648576565),(1680,12544200351321898524692),(1681,4464494904794943995929),(1682,1720444883153936415),(1683,7121298999197572677802),(1684,9334921800491271078058),(1685,4464580494080934035506),(1686,309512516130751096919064748057),(1687,1616823056242982950),(1688,4612231013362437890104),(1689,63477654977974575030106340879084773458),(1690,11437553313642615029791),(1691,123709018349721),(1692,1751970081485447198),(1693,208922041884797),(1694,217894373905068582172509765640),(1695,75264229318541860272504984),(1696,37782510914149167374155801),(1697,115457101678586854822494238),(1698,96718677547956825762471984),(1699,6490680577825688097965428208623653),(1700,115759333264081156944863273),(1701,9408897926320587399322),(1702,9372022455321329320094),(1703,1693419986049638456),(1704,1878069770264780853),(1705,8670825501388973662362),(1706,1148544913740472486),(1707,14020088499304699224117),(1708,123708548587673),(1709,12544348970109601751060),(1710,16980582631),(1711,1711436583985127484),(1712,1139513522209980564),(1713,1878054926387961875),(1714,3121473),(1715,77379554427023722693230744),(1716,17114669246),(1717,210015244001311),(1718,140203504820414),(1719,17114833086),(1720,63140905975313870098120941067699601452),(1721,102763306790157804699557913),(1722,1711436583582212125),(1723,14094825751614325399628),(1724,84628386437737842697740313),(1725,9445804952208547782863),(1726,1071986469257216049),(1727,1720444883825385534),(1728,1711436583984963613),(1729,1071983720075288745),(1730,9335124487216131555484),(1731,140204713009342),(1732,1062978720179380399),(1733,16711688361),(1734,1040437629345521833),(1735,75262569062031781549850772),(1736,1008927823371681944),(1737,139104060448988),(1738,981897982089142466),(1739,130305551278274),(1740,995399983804268701),(1741,851279295821291666),(1742,106389051217824416216391709),(1743,11437274093764252966950),(1744,490950638130528284),(1745,14463967798669093511201),(1746,13020602547),(1747,9445795942808658911401),(1748,9335115478366401601705),(1749,1153061708312879279),(1750,8781695141208057569449),(1751,140754602696863),(1752,127008761045161),(1753,140752589652169),(1754,1153060608600146101),(1755,140754468700347),(1756,130306960498860),(1757,136904701288617),(1758,918837140670292132),(1759,1062978718233223331),(1760,1139515171880214698),(1761,140754199961769),(1762,9445804952208547520681),(1763,120960574726297),(1764,130307363242181),(1765,124808261599429),(1766,990912328102273171),(1767,7748737161489540230007468514304082),(1768,986391685037899923),(1769,11806407135271785529389),(1770,126459072594120),(1771,106389051217826615440695321),(1772,7822248250201748045976),(1773,129207382008003),(1774,96718677547956825762431021),(1775,1711436585125814331),(1776,1720444883556614191),(1777,574474002033296809050093461670),(1778,93090424327065744601022489),(1779,1071985919097937995),(1780,11437526296993122934822),(1781,136904768413849),(1782,102763306749625409194270793),(1784,1711436583582310429),(1785,96717496956336108619628573),(1786,4665409825786960047547858786992264),(1787,140754468823260),(1788,15436701896),(1789,14093884482799194873911),(1790,38388006945224995862224951),(1791,14351918205854382628894),(1792,12986998773583127879712),(1793,11806407135271382786080),(1794,1711436585126076501),(1795,4686036005154961473596),(1796,878300893853974677),(1797,1396146674501853222),(1798,1153061708312879291),(1799,140203504705723),(1800,7859218298442515480729),(1801,1396151622572638263),(1802,7010591510958326489251),(1803,7859159751647963676825),(1804,8781713157805590405283),(1805,1139540462862295221),(1806,94569476980901),(1807,1711436585125765173),(1808,6678523088336269287572),(1809,7859128224800700661913),(1810,1720444883556900943),(1811,4685896368825018261529),(1812,93090424327065194845323289),(1813,810737553594581141),(1814,83418980845132615935787029),(1815,106390158162085375443140688),(1816,15532554857619124330504),(1817,11437553315291949621286),(1818,1153060607593291963),(1819,1044948926493917320),(1820,7416419876731041923225),(1821,70125113957525223174865049),(1822,1044962122311131302),(1823,1153061708111528111),(1824,140754603040975),(1825,9298023808193998979221),(1826,7010591510958326538409),(1827,1135030266098254021),(1828,6490846498365386159343272775655476),(1829,2097407),(1830,1135030266232471725),(1831,986399381552087186),(1832,1053963822665654466),(1833,102266796671027),(1834,9445854485755792531649),(1835,8376949635118416150647697652203550),(1836,4686035996358868475963),(1837,864788446912536744),(1838,9371954898027645567028),(1839,1153045214430503071),(1840,105563384913977),(1841,9445602263833815392416),(1842,9445795929614049476777),(1843,17181958351),(1844,8781713156156255903913),(1845,8634112153374935605300),(1846,66196215737755668879589533),(1847,120960977461407),(1848,1769956439092461589),(1849,1711436585126027349),(1850,864779649745617045),(1851,140203236245679),(1852,8080547705979137319082),(1853,120960977199261),(1854,7637866384454172639403),(1855,14631403723),(1856,13208332681418627276841),(1857,9445872505652464279733),(1858,860289794953273506),(1859,71939794188730202729169068),(1860,633902377843036793124737613980),(1861,71335294344902343740719266),(1862,986405430141468826),(1863,123709890928812),(1864,99135754568064471581401096),(1865,1148521271623303343),(1866,100066162573461),(1867,14832582811),(1868,58337607587423674300604569),(1869,1067454278904684692),(1870,9298154414233064259749),(1871,16711950537),(1872,17181958331),(1873,130306423758996),(1874,8744603467186022228116),(1875,77380587426671405947003028),(1876,17114603710),(1877,1148537764499120311),(1878,103915929772194),(1879,959366237238042777),(1880,121510733455532),(1882,71032472495102539003814066),(1883,32946032777861764011687964),(1884,126455112474729),(1885,860282098304696475),(1886,5131989433243117727418520215707794),(1887,115457101723629448165965854),(1888,7121285486749557342374),(1889,140204712886459),(1890,1139532216055341243),(1891,112163139592379),(1892,539799590273130441112164728978),(1893,128108205932704),(1894,7859218298442515423265),(1895,1153061708379988142),(1896,520004628351200906427196130107838102470712),(1897,7748821399743546596121815091208248),(1898,140754468700341),(1899,6936804533563976655011),(1900,309514329630070912962005499929),(1901,1067482319404376277),(1902,1139547610694721729),(1903,1153060608667197621),(1904,17114800329),(1905,140754468642997),(1906,864791194214801465),(1907,136904768413865),(1908,136902688039081),(1909,136901614297225),(1910,16711753921),(1911,1153061708312879263),(1912,9335115477816645787817),(1913,626472924255425522336682967227),(1914,846777347407683748),(1915,8707921676260649328809),(1916,140203705983159),(1917,56826302738952798155849876),(1918,123709353722004),(1919,1878069771338784859),(1920,4300326452619072284963998948040850),(1921,855784546662473897),(1922,1040435979809628329),(1923,584378731273516566066379456674),(1924,140203236270270),(1925,161083554103324),(1926,15504007351),(1927,869298094726373530),(1928,9371954865034578108441),(1929,113262516986039),(1930,96718677547956825762471968),(1931,900803496478711893),(1932,8781713157805590667459),(1933,58337459986447837458366600),(1934,959374484850278546),(1935,140754602803383),(1936,140204712829109),(1937,60453522924162998984187958),(1938,13825851545),(1939,6936804533563641110676),(1940,9335011869184880877721),(1941,15503630515),(1942,1022418282630906004),(1943,140203505017022),(1944,995403832497774773),(1945,140754468380845),(1946,8523265057948307865736),(1947,1013430876196315296),(1948,108202808927172077652664361),(1949,113643491619760125164036121),(1950,102816283967647),(1951,71939757254719004244091050),(1952,8781708649257690824860),(1953,32946217245302501107204124),(1954,8265006104876052815936),(1955,123159530414173),(1956,524943402849046212464709173394),(1957,15503605923),(1958,4686017987458051539006),(1959,14765744335),(1960,15168135331),(1961,15705358435),(1962,128658296529007),(1963,1720503715952058430),(1964,7859182273494592667801),(1965,1711491017931202668),(1966,7121289989799294681252),(1967,918840439138066596),(1968,13208364211565901963302),(1969,11585393016543927246874),(1970,837756402512601234),(1971,1144037463138140328),(1972,8781713152306824356016),(1973,1062978719843868847),(1974,13872816334623797616744),(1975,1148531167496462510),(1976,559611164336586053228418064542),(1977,314474552489441271388800622617),(1978,38884462611879762835003384970858709051),(1979,12080078899),(1980,15503679651),(1981,71333560148283137287602339),(1982,98964435640381),(1983,105565196886077),(1984,1135019818925662394),(1985,1697985717815205950),(1986,123153423212629),(1987,102265185853589),(1988,9335124487764679598253),(1989,7121267470700773654676),(1990,986394983572717723),(1991,584364524697841972512619298978),(1992,990909028493410459),(1993,6936791021115222990996),(1994,959373385405841557),(1995,990909029030469794),(1996,100616992211102),(1997,16711688375),(1998,100067638714425),(1999,13020446869),(2000,111613651992722),(2001,5152356036069506648599916885573808),(2002,7637816842660053696670),(2003,7047480482860056608904),(2004,11584848046354197815322),(2005,990912328102264988),(2006,100065759666233),(2007,990912328840462494),(2008,1058466873409388702),(2009,589330793994158900944882360507),(2010,1693419987324641335),(2011,990912327565402274),(2012,918837140468826260),(2013,8670965130570749173946),(2014,139104932602009),(2015,139104932602039),(2016,1053962722549948575),(2017,1144028117624897718),(2018,7121289989799294681236),(2019,7527140877968797483156),(2020,15638175941),(2021,1711473424000327772),(2022,616558219569349973360910762130),(2023,824258248618221716),(2024,824258248953856148),(2025,995395035397914781),(2026,123709890977964),(2027,4464575970687882510377),(2028,66196215769284165007417492),(2029,8707921669111542005918),(2030,584364222429493580707906519195),(2031,129208120000699),(2032,8707921672961711890605),(2033,98964167139383),(2034,8486457146986680074329),(2035,9187347846801680384148),(2036,6490925728341436736077993987776564),(2037,6490995062655264653233704760475710),(2038,105565600006207),(2039,120409946628290),(2040,15168102581),(2041,1053963273782206650),(2042,623996741687014832859635843196),(2043,1013431426891686082),(2044,8633941019887630368831),(2045,945855711513664509613915856992),(2046,9298023806541174374463),(2047,1697985717815205982),(2048,1117015867118518361),(2049,1720480623255085150),(2050,70730646521753393223680056),(2051,113262651121822),(2052,7822239212209657339963),(2053,1058459173740961950),(2054,589330793994154389098380648603),(2055,8781713157804248031390),(2056,94905288791508336031121434),(2057,1013430875927879839),(2058,7084387493899240202298),(2059,131407344656581),(2060,15503630499),(2061,138553499222109),(2062,8597029514596345782420),(2063,864793395117137981),(2064,6936804533563976687785),(2065,68310876628332994337489059),(2066,93094003535883734136274964),(2067,15168004259),(2068,1720475121737383995),(2069,1720477324451766382),(2070,1720514708115996782),(2071,819738703185780789),(2072,1062978719843958959),(2073,9298194964223439454301),(2074,5030513005693503166717893411012756),(2075,12214296627),(2076,7822284278442500808763),(2077,633893007081312119729128022171),(2078,120960574529689),(2079,4787230568708489367078400853295263),(2080,7084387463658375430199),(2081,8486367067297953923135),(2082,9298167936026860560442),(2083,13020446875),(2084,115461049885357062149365854),(2085,7379562422875380580415),(2086,7010587004609114611861),(2087,1058463023441027221),(2088,1058466873006899381),(2089,113811936993429),(2090,8634067138823836876949),(2091,120960977535173),(2092,8523251547150365376687),(2093,58337681405931764137009301),(2094,8707921659767035486354),(2095,9408897947763815579804),(2096,8634085149369223168093),(2097,105565331120191),(2098,959372836052836505),(2099,127006613586066),(2100,15168135349),(2101,8486367065098930667583),(2102,12214247475),(2103,76775423657688928290668648),(2104,559607235438393309120177668259),(2105,15168135315),(2106,13872816333525359730792),(2107,71938096822548198619160739),(2108,17114685630),(2109,108205576227017358930927714),(2110,115461049714214774791528542),(2111,1711491017931202620),(2112,116561655308377),(2113,864783495552507959),(2114,1008922878186299481),(2115,13872960459705397608533),(2116,71938096854073946102120617),(2117,1720480622986649694),(2118,1697962624849797214),(2119,7527127368819182772372),(2120,2877980332815964012574),(2121,13872960466307769114728),(2122,15533167432941628760168),(2123,7121298999747462635680),(2124,116561655562329),(2125,1878124204143910972),(2126,9445602263834016735392),(2127,633883637795520634162293129391),(2128,8265096208206829166646),(2129,4612231011163079114812),(2130,7527140881267734954138),(2131,71334150498142738835652772),(2132,4787230559942596448126039307428008),(2133,1878106610213036124),(2134,1724984222882439260),(2135,7822239234750920949799),(2136,9371810782839703068731),(2137,1711466822836650049),(2138,986401581649322158),(2139,584369360880758296593372102820),(2140,1049462423000981657),(2141,579412764798977389192006615194),(2142,70730240963632739168567443),(2143,66801232166982083801284756),(2144,1711436584051974189),(2145,123709756711108),(2146,1062978719844098255),(2147,1062978716286869615),(2148,1153045214363222176),(2149,9298145405934163607699),(2150,8154447278860722446425),(2151,117111143284898),(2152,8080633278769701159069),(2153,4827755765672994872631162500858019),(2154,2576130970268040847244437831983145),(2155,9445881513400602321072),(2156,66195883714380039219167390),(2157,9298167936027800084552),(2158,120410818838682),(2159,15385080012813586153546),(2160,8080547705979137245338),(2161,918840439406518426),(2162,11544002637),(2163,1013430326977274009),(2164,810731503931039785),(2165,11585118262331840045098),(2166,120960977182867),(2167,7379517383580169338937),(2168,8264961099118228013113),(2169,74961887304779197266190425),(2170,121510733365405),(2171,990909029164687507),(2172,756688308402659385),(2173,954873082366861401),(2174,8781708648707935248577),(2175,1697926885688541287),(2176,38368677939556807279683302190898299897913088147508),(2177,11476992165),(2178,1153045214363558089),(2179,1139540463198109884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea5ccc2511bb9 0x26c450b4c1b8906 0x22ca4d8c6131292 0xba417689271a6e) (w 0x32ea4d8c4f11362 0x5fc4dd88b305da 0x21d45108c3d0c0e 0x331250bc87b1096)) (q (w 0x216c332817d0946 0x285c34280311336 0x148c70286ff0412 0x25847a385af0b62) (w 0x252431986131362 0x21ec4258875147a 0x26c62dc85b682fb 0x23c00781e91e7d))) (q (q (w 0xd5c22284411226 0x249c47f82e907ea 0x19e430190fd0576 0x4046b5810d0e32) (w 0x23fa0f4c6d50bc2 0x132430581811fe2 0x2f3486280388577 0xdcc4d281bb0192)) (q (w 0x244c49388ff04fe 0xe7c1d983ad076e 0x6ee11086850e32 0x14dc0f482bb1361) (w 0x39c20f4c5e10376 0x142c4cd82090946 0x148c70286ff0a12 0x25847a385af0b62)))) (q (q (q (w 0x178436981bb03d2 0x212c4d6876902fa 0x21cc43f8a21147a 0x2524309887510f6) (w 0x14ac16b8a7682fb 0x10b20ddc6e30dca 0x21cc50c897302fa 0x5f630989490376)) (q (w 0x7a62c187411bed 0xe215dc9c90449 0x431468d834b022e 0x3c2fb828b1742) (w 0x7941c089b51ba2 0x327215dc6690576 0x9f436e8bef0bea 0x249c5bb88ff085b))) (q (q (w 0xaec489841717da 0x21cc4d6817d03d2 0x25b446789490376 0x5f63f186310c26) (w 0x28f41b48df30dfd 0x182e43f876910ea 0x120c4d8c5810975 0x26d40074a178cd6)) (q (w 0x32ee0f28c95187b 0x331601581392191 0x1d34662866d19ed 0xda437f4cc589e2) (w 0x266c3ab8ddd8aee 0x65a6f7c5af0b62 0x11142208c3f011e 0x23f20cbc2ef04fa))))) (q (q (q (q (w 0x204c68a4ccd999a 0x34562328a169027 0x30c269dcd3b0bb5 0x1840944df39966) (w 0x19940b48e03053e 0x1bf437f88e70af2 0x1e9c75a834f06fa 0xa144cd877d104e)) (q (w 0x1c6c845839f075e 0x29a450c87691be2 0x21fc3418685147a 0x2d1c489887510e6) (w 0xfa41748b410dca 0x19e466241298c66 0x13c468a8a190e2e 0x21cc0dd47a7924e))) (q (q (w 0x13c468a81290f4e 0x4a646786130b72 0x824342849f0b99 0x1bfc38b8a850b8e) (w 0x28f450c883d1c0a 0x21cc43e8a5b171a 0x3d1c58d852310ea 0x25244b9812912c2)) (q (w 0x1f8c31884550c26 0x33d4388412982fa 0x3ad45e583828377 0x13b425d4383850a) (w 0x163425d45cd8906 0x1e9e334848309da 0x18125a0c54f0695 0xe0c6084cc58d06)))) (q (q (q (w 0x1c6c5f6839f2116 0x271433487108707 0x21cc50c83829c0b 0x25240f489611636) (w 0x184c09484650f4e 0x25b40be87e30c62 0x5f6036800e8253 0x119409e900f0a2e)) (q (w 0x1ab43a680eb021e 0x3b2c4d38ddb0d6e 0x43e2bf8a2d1b66 0x3ac40f28b410cb1) (w 0x274c65d82248707 0xdf413f83830f4f 0x85423486cc9683 0x79432b86db0706))) (q (q (w 0x18c4087874f1d62 0x4a438c86790f4e 0x40347b2410f8fc6 0x154c6ed90f70a3a) (w 0x42a4132833488d3 0xcd67638eb10706 0x9940f28c951f1d 0x3b1c5a08335044a)) (q (w 0x10dc2c384ba866b 0xe0e335848309da 0x3ad23d3c4652185 0x19525a0c27f06fa) (w 0x2e8436d828d064a 0xe7c1c18ec71d6a 0x2e8638b871b0cf2 0x3ac465dc0790a31)))))) (q (q (q (q (q (w 0x193e061864e9ce3 0x244c5a0839f021d 0x25cc1c189271936 0x233c45982ed12c2) (w 0x21fc3b488731432 0x18c44c8886d0dc6 0x1f8c09487a708ca 0x78c7bd4eb38c26)) (q (w 0x994220800f1d6b 0x145428d8eb100e2 0x18c4759838313fe 0x3ace3f1812908ca) (w 0x16fc2ba8e031bdd 0x43c4d08adf075a 0x244c4b08973124e 0x28f409487a7082e))) (q (q (w 0x1da44398a1910ea 0x239c17186e510fe 0x43e30988cf1d66 0x42a42dfceb10449) (w 0xcd433c8719073e 0x244c3188383021e 0x1f8c09487a7082e 0xb8c37288731432)) (q (w 0x184c4678eb311ce 0xa7c4168e2c821f 0x19940b4825106c6 0x2b7c3c688270aea) (w 0xebc4cd89a106ca 0x2a1438d8685124e 0x2f1c0878b471742 0x28f45348a190ed2)))) (q (q (q (w 0x1b9443a887310fe 0x239c20b82e31226 0x25cc3d389611d66 0x1f8c31986310c26) (w 0x233c4b681290a02 0x6ec7028f66821f 0xe0c087858903d2 0x43e31887e30252)) (q (w 0x387c493864f1225 0x1b9443a8a3d1342 0x3ac473888e705c6 0x19a43368bcd12e6) (w 0xe0c467810f0cbe 0x18c430987e30252 0xefc1e08038821f 0x5a61d68d708253))) (q (q (w 0x301a0f4c28d2195 0x25c219ac5f70516 0x5cc10f410f821e 0x274c4f5436383ca) (w 0xac7ea80c31bb6 0x193e13f837d06c6 0xd8e1bd826306c5 0x193c0e181c71b79)) (q (w 0x71e2778a168387 0xe20e1c4650386 0xaa327c5f71a36 0x1c623f1c27f1cda) (w 0x120c82e482d8cf2 0x285e3f18dd113d7 0x122c8628d1b2169 0x120c32d4ba18bea))))) (q (q (q (q (w 0x3f48704c078fc6 0x2dbc8654d718186 0x12240078dbd851a 0x36f2702c0c30ab2) (w 0x7ac00780cb148e 0x1bfc1a78a1703da 0x2e841b181c31e8e 0x5b400741c392e6)) (q (w 0x249c1a790a71ba2 0x193a50bcadf0dfe 0x154c4d3800f0192 0x285c716c55b13a6) (w 0x892736cba103ca 0x71c7368eb39faa 0x39b643a8a3d12e6 0x285e01481e5142d))) (q (q (w 0x169a6dfc4831b7d 0x27ae6b88dd113d6 0x32c2d384830ab1 0x7b40f5800f1c0a) (w 0xd3c50b822513d6 0x239c7368f470dfe 0x1b8c43a8a3d0386 0x119430989490a4e)) (q (w 0x43c31689391742 0x193c00741c392e6 0x15fc81f89d3134e 0x193e2df80291742) (w 0x21d451e8e2d142d 0x193c4b0852d0dc6 0x70c2df836311ce 0x184c5d0893912e6)))) (q (q (q (w 0x8920e1c10f0c5a 0x89632f86fb0ab6 0x1b8c43a8a3d12e6 0x19b42df8eb3210a) (w 0x43c31686130386 0xa0c02482ac8387 0x24343de891e8c9f 0x1d340998a3093d7)) (q (w 0x24543de8928942f 0x3816042800e9ae3 0x38b62fa848b1065 0x39b6187813b0821) (w 0x4cc2e88bd11ed1 0x6fc1ef824a9d67 0x77c32b8f2d1fa2 0x124063803917a2))) (q (q (w 0x5cc1318553134e 0x285c12b8fb0837f 0x92e0b9802913fe 0xf7e0b681e3043d) (w 0x2e4a50bcb09001e 0x408c33c818d070a 0x78c1408c9507be 0x285c822800f0bee)) (q (w 0x77c85b8fa2942f 0x12245e88fb109e6 0x285c2a98551018e 0x98c014862d02e6) (w 0x31e7268ddb021e 0x28b46ed903f1f21 0x220a50bc0290afe 0x14b48784f3f9322))))))) (q (q (q (q (q (q (w 0x1b8c37290f321de 0x122c5818bfc9ecb 0x3acc5184f7b8bea 0x156c5848fcb0e9a) (w 0x2cec863800e9f1f 0x376c1258927037e 0x6fe48982631f1e 0x387c6ba857917a5)) (q (w 0x28640df88e71662 0x1b8c43a8873147a 0x184c50b89490a4e 0x18b449c81f50c66) (w 0x31c42c41bf9226 0x31e48989731e8e 0x95c77a83031be9 0x5cc5848fcb07be))) (q (q (w 0x11a46f9882c8497 0x6c125855b0aea 0x244c01481f51322 0x387c2ba8bd28497) (w 0x31c12588e71662 0x21cc51e8a191966 0x16bc29686e310ea 0x25cc48981bf12c2)) (q (w 0x184c0fa82631272 0x70c319810f0c5a 0x1d3451840c788ca 0xe4347900e837f) (w 0xa040b78f488497 0x342fa8f0684af 0x7160e282a887bf 0xa0c2ac80492039)))) (q (q (q (w 0x3ec0e28fd2905b 0x17dc862824a838b 0x3a42cce7b0497 0xac42c8a17a1da) (w 0x216623281c71faa 0x5bc15780fb04ad 0xaa12bc3df001e 0xa0c4168483038a)) (q (w 0xc0c37f834f04ae 0xf7c42c8f471f96 0x1b8c43a8a3d12e6 0x18b449c89490a4e) (w 0x3a12bc10f0c26 0xac05e80c10496 0x154c416c5510906 0x70c06383df04ae))) (q (q (w 0xac09b8eca84af 0x156c7a388b3038e 0x9bc1ae8b311a46 0x21d451e825711ce) (w 0x184c4a485270dc6 0x18b449c80c708ca 0x70c4898973021e 0x3ac441690dc838f)) (q (w 0x70c06383df038e 0x176c0758552818f 0x26644b041c79faa 0x25cc4a481c7210e) (w 0x95e614851c838f 0x3ac486e855101da 0x1ae43368bcd038e 0x184c063865f0d6e))))) (q (q (q (q (w 0x2482063c10f0c5a 0x3ed40e3c91f0a4e 0x33e404589871e46 0x1b8c372908521f6) (w 0x149c87f86e2905b 0x25b449c896f1292 0x43c316861310b3 0x9fc1534999818e)) (q (w 0x3cfa67cc37b02e6 0x4c47c34df3a186 0x3d942a98ecb12b6 0x184c3718df30a2e) (w 0x439c04589868a2f 0x2584459857f2172 0x1b8c372852d0a66 0x25b449c896f21fe))) (q (q (w 0x18b430980c71332 0x19b41b140c7821e 0x31e063897086c7 0x3d042fa81e9001d) (w 0xe7c19a8b41004e 0x286438b871b0cf2 0x252429386e310e6 0x31c31686131272)) (q (w 0x10224ccc10f06c6 0x37d618183850e9a 0x102268ac4ef1a29 0x99c181874d13fe) (w 0x37d61318df49cf7 0x440268acd151cf5 0x304468a896118e6 0x20f438d8cad073e)))) (q (q (q (w 0x21f452d8a3d1432 0x149c371887510e6 0x184c49c89491226 0x31c08782910c5a) (w 0x19524ccc9731332 0x17d42458833044a 0xe7c19a81e9001e 0x286438b871b0cf2)) (q (w 0x33ac43a8873147a 0x896309897311ce 0x9bc6758d2315e1 0x252448988e706ba) (w 0x184c4cc822512e6 0x430a112c971018e 0x26662bf85511852 0x15445e6848308d1))) (q (q (w 0x280a578c51d00f2 0x2bc445988e705ca 0x81c23289130116 0x30c447f835f0dfa) (w 0x19e40e1891317e2 0x1c6c54287b501be 0x286441e8b8d0e2e 0x21f452d8a3d14d2)) (q (w 0x14b4371887510e6 0x24e44b9899912c2 0x43c316861312da 0x385206fc225018e) (w 0x37c4b841c3850e 0x25244cc896081bf 0x296c37185270a5a 0x3d5449c87171132)))))) (q (q (q (q (q (w 0x31c087862d0c26 0x31ea063c97101be 0x3e1a06fc5830e82 0x1ab44c2900d0702) (w 0x376c384851d0906 0x16242a985510e22 0x2bda112c66908ca 0x3bd415388ff058a)) (q (w 0x26b467a81730506 0xfca3dac9c90b1a 0x249a4ccc35105be 0x239c4cc8a0397da) (w 0x3c3e582530f6a 0x1c543428c950062 0x16bc33481a70cf2 0x27240fa89610b62))) (q (q (w 0x1ed60e18c9c8063 0xe7c6088a8585ee 0x3dec01887192056 0x286443d884b0b1e) (w 0x1b8c43f876910e6 0xaec48989390a4e 0x32dc7d48a5095e3 0x29461378553015e)) (q (w 0x1c546088a852055 0x6ec4738a51073e 0x19a46ed85510906 0xc2528c2bb1226) (w 0xc633486791e32 0x1c6465e80591861 0x142c59f842f0062 0x178436985e50bce)))) (q (q (q (w 0x156c4e48af103ea 0x37c4b085af14a2 0x28844b682bb1226 0x21cc50c88750fce) (w 0x149c371887f0ed2 0x18b430989491272 0x25c40638225021e 0x244c6568a028063)) (q (w 0x1b8c4398a190576 0x89449c89490a4e 0x31c087862d0c26 0x1812018c9710062) (w 0x21ec425896d1eaa 0x160c2c490850dc6 0x43fc4b640599ea6 0x14b437140df92de))) (q (q (w 0x184c06f8c2112c2 0x296c28b40df9272 0x3fcc4938b3b1132 0x37c48988591486) (w 0x18b430980591eaa 0x25c401880c7021e 0x16658590728063 0x31e18181730391)) (q (w 0x3cec0308aa310e9 0x3b1c1df840c81bf 0x2f343478c0a821f 0x3b1c7ea8bd4844b) (w 0x9041a342bb86ea 0x216611b86cc8a2f 0x1b0a501c28b0695 0x301a528c1e102e2))))) (q (q (q (q (w 0x2a8e0ba815702aa 0x1c22578c04100cd 0xc44ba4b5b96b6 0x160427585d48063) (w 0x22a43de88ba89d7 0x11046d24c07914e 0xbac1698a7698e7 0x58e0f68162996f)) (q (w 0x72265ec2cd15d9 0x62c78d4ceb9756 0x385629588b29a2b 0x239c7ce82e51881) (w 0x371c7988f589d97 0x10cc6d24f079322 0x3e72783c9911e0e 0x20cc2df4f198116))) (q (q (w 0x3a0e7418db49e37 0x692791cc73054d 0x1022798c23f02b2 0x3dee4e4870304c2) (w 0x3e3e2c689c50e15 0x251a7c8c1e51ba1 0x22c27d1c5310a56 0x3fce7d188ad1636)) (q (w 0x163c81fc9c70e19 0x2bec6bf505d8cde 0x42a62208e04a14f 0x30f60f28f911879) (w 0x1a2c7c8c7350e3d 0x156285cc031216f 0x420c6664ebb9d76 0x3812666c6e51636)))) (q (q (q (w 0x393482f85f70bea 0x393413f8aa31fa6 0x2a8e01890b90c5a 0xab4863c06b001d) (w 0xe6436d85f702ea 0xe6672683df20be 0x1b6c2fb81751fa5 0x387418c82aca197)) (q (w 0x21e417990cb0cae 0x1a2c1cc80fb01fa 0x244218cce4d07be 0xc621ccc9250f7a) (w 0x18b485c80311546 0x196475d87268633 0x417c2d385f70906 0x2a8e72680310d16))) (q (q (w 0x35a2870c4831d11 0x43be18f90ed96ca 0x431432b8e1d055e 0x2a8c07d80fd2196) (w 0xc4345862d0632 0x3e4a18cd0b91c9a 0x3aec6b44aa3a18e 0x17dc2418ebb8cb2)) (q (w 0x3934345905f0b4e 0x417c07e81c4a0bf 0x3f2c4b941c584fe 0x421c43a8a3d038a) (w 0xc430983190c62 0x7164a490b90ab6 0x2dac3908e671edd 0x2dae3948e828633)))))))) (q (q (q (q (q (q (q (w 0x3a0e72690e10b4d 0x1c9474283cd0495 0x3dc51890cb0cae 0x1cdc7068e8301fa) (w 0x2dac34581c51c9a 0x30f20e2d0b90062 0xac61ec37d192a 0xc434586310b9a)) (q (w 0x1c82741c1c508ca 0x120c60d8fb30d82 0x3dbe232868b0056 0xc47b783631d05) (w 0x274c1924e83838a 0x2d043f18fb303da 0x1a2c7418027004a 0x3f2a3f1c1c50062))) (q (q (w 0x28f452c8b419e8e 0xbcc5a08ff494b3 0x17d4007806b1082 0x333443a8a3d0db6) (w 0xc485c8b6b012a 0x193c2a9406b8c26 0x834327c48b001e 0x3a0e32b8655041e)) (q (w 0xac64a87e300d6 0x11940e286310b9a 0x1ae4a480310d16 0xc242fa90c71e59) (w 0x1954107864e8b9b 0x32540b985cd0cae 0x120c2a845cd8d16 0xc403585cd0056)))) (q (q (q (w 0x1c9c018406b838a 0xf646018a588b9b 0x193e737839f0072 0x173252ccff30dc5) (w 0x1f8c0e289a70c9e 0x2dac85c8a5910ea 0x193e018868b0c26 0x3a0e3458c951d05)) (q (w 0x193c4d3862d1ba9 0xc403581c51d06 0x306c3608e8880d7 0xc4035802b0906) (w 0x1ae3f181c508ca 0xf7c0e285f7142d 0x193e3f1806b004a 0x1b94741d0ab10e9))) (q (q (w 0x303c7fa8f471fea 0x1cc50b82811f9e 0x71485c8b6b0c26 0x195c70e87e307be) (w 0x94018868b0c9e 0x3a142e641c580d6 0x43bc5bd45cd804a 0x7142e680090502)) (q (w 0x1f8c03580251c3a 0x1a2c3278657218a 0x18b422941c58062 0xf7c32790c5038a) (w 0x1ae3f1806b004a 0x1cdc7778b610e41 0x1a2c0e2c7371cce 0x1ae018806b07bf))))) (q (q (q (q (w 0x27aa2e6d0e10055 0x1c7a327c94121b6 0x1a2c03587e38d6e 0x1c428d406b8062) (w 0x11946b48fbb001e 0x27ae018868b192a 0x27ac1c1868b08d1 0x11941c1868b187a)) (q (w 0x27ae018806b0c62 0xe0c4f58e710055 0x22524f5c06b0c62 0x6c00781c90542) (w 0x116a150c07700e2 0xa841568283064a 0x3bd410f81df034a 0x246a150c173192a))) (q (q (w 0x3b94520890715ee 0x41e47108fd1073e 0x26f400786db00e2 0xa841a7820f136a) (w 0x21cc4d68b6b0ab6 0x5cc1b1868b192a 0xac1b1846904c6 0x161c2a842a18d16)) (q (w 0x119401882a10906 0x9486842a18c5a 0xabc03b813e88d3 0x5cc1c290c31462) (w 0x173209fc30308d2 0x3bbc09f8eb11ede 0x1b8c23482a10e6e 0x11944f5862d1be6)))) (q (q (q (w 0xc4035868b0c26 0x2f343368e70827f 0x35a2035c06b027e 0x79432c848913c6) (w 0x3ec209fc0310d16 0x77c150cd691cde 0x1a2c64a81770d86 0x42dc726813f072a)) (q (w 0xc4345871f0062 0x1736018868b13be 0xc46b48a4713c5 0x3aea4f5c02b0186) (w 0x1a2c4f584831b7e 0x27ae03585cd0062 0x285e2fb90270cad 0x21d451e88dd12e5))) (q (q (w 0x1cd480d8af7a0ea 0x184c018806b13d6 0x27ae018868b0e3e 0x17344f589c915f9) (w 0xc41ef806b0062 0x32c5a88dd08b9b 0x3c14686dd13d7 0x2e847db8be516a3)) (q (w 0x35a439a83d70496 0x1ac018868b0632 0x361c39489ee8633 0xc470780310632) (w 0x261c7298ce08633 0x3a1408c8fdb07b2 0x26b43458e4d142e 0xf5e1cf909310e6)))))) (q (q (q (q (q (w 0x376c150803708a5 0xc64394873507ae 0x184c03585cd0c5a 0xa860188d690062) (w 0x156c18cd0ab12e5 0x1a2c150871e87af 0x1a2c38f42a18062 0xc41ef82a08b9b)) (q (w 0xa8409f85be8543 0x1564024851a827f 0x3fd22dfc4650912 0x16fc01c83db11ba) (w 0x21d451e8fbb001e 0x77c2ad861320ea 0x1a2c64a81770d86 0x1ac09f83950c5a))) (q (q (w 0xa8475880310e52 0x14720bbc0311ad2 0x154c0efd00d1f0e 0xc434581771bb6) (w 0xa841c1813f08ca 0x156c7418f6482ef 0x1ac39a813f02ee 0x1ca44b986130062)) (q (w 0x306c0ef406b8062 0x1a2c0358ddb0aa6 0x1b0415084650062 0x1ae01885cd027e) (w 0x1ae03583df0061 0x1aa09fc31910e9 0x1ae018868b0fc6 0x5de1ea8335001d)))) (q (q (q (w 0x3d920efc1390bb5 0xa8630990750c5a 0x35a41cf8f6311cd 0xe5608b8d688707) (w 0xe0e2a980af0705 0x23bc7d4839f1ad1 0x2bc1c1892f1236 0x2d044b943838aa6)) (q (w 0x1f9c1eb838287bf 0x1ca439a82a110ea 0x111487642a18062 0x1b9479f89911dca) (w 0x119439a86130dc6 0x1ca42ad82a1027e 0x420c47c43838062 0x3e8c3168ccd0116))) (q (q (w 0x1b944168a5907af 0x119439a86130dc6 0x156c1c18e4d027e 0x4fe01887290e6a) (w 0x233c4938b7711fd 0x43dc1ca80cc8707 0xc423284690aa6 0x421209fc13f0542)) (q (w 0x1b8c3728a5907ae 0xf7a150c7350c26 0xa841cac875147a 0xc43948735027e) (w 0x35a434c8b6e827f 0x244a1ebc71f1cce 0xf5a1efc9271bbe 0x23ba09fc031027e))))) (q (q (q (q (w 0x249a234c90715da 0x26b423485bfa166 0x1b9443a8873147a 0x3ee2234c613130e) (w 0x11a44c881731d2a 0x275c3938ef9073e 0x3ac42ad86310062 0xc4394813f0b0e)) (q (w 0x239a234c4650d5a 0x25cc360c9271aa2 0x142413b80688d87 0xaca034c7851456) (w 0x1a436b8c750306 0x198457387750f1e 0xb4c6b186fb0412 0x249c47f86ff1be2))) (q (q (w 0x25b449c89731292 0x28843938ef9073e 0xa444b789ad147a 0x421443a88730d86) (w 0x3d4c2ad84690542 0x1ab439a813f00d6 0x1542034c0310e52 0x1a6034806b9bf2)) (q (w 0x1ab4393844513c5 0x1a60348031027e 0xa8639383d519d9 0x1a409f89ef1ad1) (w 0xf4c6b440698062 0x1a439b83d6827f 0x2f3486240318062 0xc6018897080d3)))) (q (q (q (w 0x2942234c7290b99 0x122478d45cd86f6 0x1a487a89a68d5b 0x45c7c340698912) (w 0x23e23f1c5530a3a 0x20b648790af181a 0x3a024c3c4ab0ab1 0x36aa4f1cb7713b6)) (q (w 0x1bfc4b949ef8d32 0x29461308406942f 0xaba52cc3031f8d 0x154a5b0c30302de) (w 0x13457f85590956 0x2dae39c8dae95ff 0x249a607c1731de9 0x239a60dc8e705be))) (q (q (w 0xbac4514c3d85be 0x33861ec8726999b 0x15626a8c0351f49 0x10326b1c5511d2e) (w 0x254a6b4c2130432 0x25d26c3c94d0cf6 0x39ac4784dab9eaa 0x36fe13a89129b5f)) (q (w 0x243a6f9cdf91ac5 0x2c0494e0fa012 0x1b742fa8f9e9c3b 0x2fbc13e82ab1c43) (w 0xc43148df29cdf 0x3a0e39983c89ce3 0x3a1610982150559 0x692744cf9f1081))))))) (q (q (q (q (q (q (w 0xb844524e97848a 0x12c03e4ebb8592 0x2a5e54b870c8097 0x1cec79989c91da9) (w 0x3a6c02582a69ddf 0x1e94284404b8436 0x31166228c789e37 0x258445983a71051)) (q (w 0x244c47389751292 0x18644674829924e 0x3cfe25886d09e5b 0x3d8e07e80f70821) (w 0x169a79fc4b91e7d 0x3d9a79fcf3f1ec6 0xb443e94f638622 0x20b452e8cc69ecb))) (q (q (w 0x40e446488ad1242 0x1f4a416c95112a6 0x410c45a8d711aca 0x25dc4bc89631252) (w 0xc544144f6f922a 0xaa27d1c913082e 0x276613586d713b2 0xd5411484dd136d)) (q (w 0x173c6928b9306a6 0x226404b83f7192e 0x4945fc87f91076 0x2fe618a86f2812f) (w 0x1f602480ed00f9 0x281a076ce711411 0x3b60768f631ce2 0x31f2503ce710de5)))) (q (q (q (w 0x59c1014f63858e 0x3e9616e806102cf 0x243a7d8c7890405 0x2ddc450482d905a) (w 0x1f743b48c9b114a 0x249c3de888b1122 0x35446c4fb38ae2 0x15c47d989311212)) (q (w 0xc2c186882d1226 0x3b47d182c505ea 0x240206ac973140e 0x22c1868e5318fa) (w 0x410c6b88f6f147a 0xb144bb89792066 0x20b406a8960905b 0x229206ac0ed140e))) (q (q (w 0x3b613a88f50fa6 0x35606a8e7116f9 0x23e2416cf771225 0x281e49090391eca) (w 0x3d9644887691769 0x3dbe16382cb1151 0x35473887470ddd 0x340c20e8ff68ddf)) (q (w 0x13c451985d50156 0x44409e40ab8e8e 0x3dde2ee85d501ee 0x1d1c6f984f10156) (w 0x37ca055c6ef01aa 0x3543a380ab1caa 0x3563988e4a8157 0x3fe07f81130285))))) (q (q (q (q (w 0x228a0a1cd510e4d 0x326a377cf6f05a2 0x13ca6b2c7bd1aca 0x85472ac6d110ca) (w 0x163c4e48a7f0e16 0x298c63d8fa38b1a 0x31ee055873b1ce2 0x31ec2c189e71601)) (q (w 0x429a055c0ab0e76 0xc3437949e7874e 0x27845b28d6e98f7 0x19f40c28f6096cb) (w 0x47e08f85c8830b 0x36e233ec30f1c75 0x107c6ca4db9843a 0x11e624a84789b2b))) (q (q (w 0x27ba71dc0371cf9 0xfa437749ef8e6e 0x39c619190b08ddf 0x6c25ffc5f717fd) (w 0x8743d6419d833a 0x39f639c871e8f5b 0x40427b0cfbb1bb5 0x19d47c44fb384de)) (q (w 0x31e13080c69f13 0x8920bbc6a102ed 0xf4c7554225804a 0x35e62928d789d57) (w 0x3ce279dc5331e75 0xa2c7b84f398bc6 0x3eee28990549ee3 0x2f227e3c029211d)))) (q (q (q (w 0x9474c4bc984fe 0x21160c088449d33 0x3bca753c0291d4d 0x186c53247078e0e) (w 0x3bce145907094cb 0x427a7e7c27f2175 0xb6c86a4fdb877e 0x3dee6dc8f7a9fe7)) (q (w 0x3e8a15dc74d0575 0x1c4c1944fa38b06 0x34675e80d08653 0xd62457c533115d) (w 0x2e0c76a43598992 0x1c7a75ec7411e66 0x36e43d64ff58d36 0x32a627a8ca88f5b))) (q (q (w 0x3a62794c3091e51 0x1c1c5f54387870e 0x2fae2dc80128e0f 0x342532c53314c9) (w 0x149c06f40d18012 0x1dce340877281bf 0x25a74cc3651f49 0x15cc285409787d2)) (q (w 0x13b4540406380c6 0x3e9628282989503 0xf2c39786990e41 0x40261898cd29fef) (w 0x1b2271fc3cb1c7d 0x22ca5bcc6cf16f2 0x2ad256dc92715b6 0x2ad63a3862909e2)))))) (q (q (q (q (q (w 0x1bea4fdc9fb1a2d 0x1eea7a2cddf1e8a 0x2c244ec47bb824a 0x27665108a3d1032) (w 0x3da254bca9715f9 0xb1c7d84afd979a 0xcd2584c26d0756 0x1c6c38b839f0cf2)) (q (w 0x163c4e28cfe9f63 0x33fe39d8db70b1a 0x17d4808c48b0cb9 0x5de35081eb02ee) (w 0x2fe280dc48b2169 0x32c6a550278c5e 0x1c220bbc177051a 0x2c2c1444d4b9f1e))) (q (q (w 0x48609085c88513 0x9b416389fb1611 0x2c2e14282c293f7 0x7c27c7cfa31b6d) (w 0x153c1a44fa38456 0x40ce241837c8a9f 0x440c0ba82191ba1 0x24c409288bca0ab)) (q (w 0xd1c6dc90c4a0bf 0x32c1f2803913a6 0x27ac8198558a0e3 0xa941a550338196) (w 0x421e3978806a107 0x224409183690ff5 0x1fc44cd8def0eae 0x169a847c3ab177e)))) (q (q (q (w 0x424e2a885590186 0x3642507ca0f0dfd 0x3f8284fc4110782 0x17dc64e454f8a9e) (w 0x42ae1428b57112a 0x3a82ed05d1a95 0x1b7444a9033a066 0x1562857c27f17de)) (q (w 0x42e621190b19912 0x3912576c2c715d9 0x3942722c285079e 0x24c2ac8553006a) (w 0x154a85dd0b91912 0x3224728c5591ca2 0x235c7f98906a187 0x25f64be88ef12ee))) (q (q (w 0x279e092835113cd 0x248445682d111f1 0xad46509040a18b 0x432e1c18912a083) (w 0x3a626a0c26d1a81 0x22c447283ab04da 0x251c492896911fa 0x42c66fc90b09d33)) (q (w 0x4346290852f1159 0x434449985251155 0x42e422290c2a1a3 0x435603080a0a187) (w 0x41ae83e906b0e35 0x222c40f8d7311cd 0x25cc2b888b32166 0x18ac3794d73924e))))) (q (q (q (q (w 0x2582870c2ff21b7 0x1cec7c74d739ae6 0x22cc6a088e69f1f 0xa2c1904d4191fe) (w 0x35066a089268643 0x25ca5a8c32116a1 0x3e3c6a0ce991a82 0x3a664a4862b17f2)) (q (w 0x29a440c8fa50dfd 0xeac1638c7d147a 0x3a627c7c26d06ca 0x40cc36e4e99a1c2) (w 0x28648354fa597de 0x5bc21285f8a067 0x1b74857805916f6 0x3a6413f830b17f2))) (q (q (w 0x37425bdc9750c56 0xa344f590710482 0x42e4007808d03d2 0x42e400789d317ca) (w 0x42ac1908a630e76 0x18ac5bd8a1f17f2 0x2fe477490c2811b 0x236046862b16f6)) (q (w 0x3d024f5c73b20b9 0x3c2ac85f50186 0x37e4042808917a2 0x27ac190806b1c9a) (w 0x1ac5f28b5096f7 0x27ac6a08285112a 0x25f24f5cb7b1292 0x24bc46b89410c32)))) (q (q (q (w 0x2114470494192ee 0x3e3c44288e9117e 0xb147a990b311fe 0x30c03f8141015a) (w 0x746fc80890ab2 0x27ac04589410ae2 0x3e3a03fc08d19fe 0x23f447289650bc6)) (q (w 0x22c4a0807f12c6 0x1fe0468cff13d6 0xb240c08d2f162d 0x19ec2f1826d0c32) (w 0x247c462892b11be 0x3fca495c92911ea 0x23e449988e30c32 0x1fc4a5894d1192))) (q (q (w 0x27ac046808b1256 0x33fc6b9894880ff 0x420a03fc97500fe 0x3764155910300fa) (w 0xaae13f808b05ea 0xc8444a90c71081 0x1bcc309906f04fe 0x23403f82ab061a)) (q (w 0x1fc15590b09257 0x330203fc92b011a 0x129c23742ab8642 0x2f942a88e47091e) (w 0x3c7898161068a 0xaac02c84450882 0xa145ab82f51dd6 0x1fc31486f319fe))))))))) (q (q (q (q (q (q (q (q (w 0xc5c19090a88557 0x18a437982ab011a 0x145c1a5492b80fe 0x13b424790928a2f) (w 0x2a4222844108de 0x18a43798cff1c8e 0x1bcc04683171256 0x236155807f0c52)) (q (w 0x1104861827f1f49 0x1bcc155808d061a 0x2fe203fc07f0c52 0x109c147408d8c56) (w 0x2aa054c00b001a 0x18ac50f407f80fe 0x23f45bb88cc851f 0x2312155c911124a))) (q (q (w 0x6440e8492b8302 0x1c1c71a494184ba 0x109400747078e7e 0x2c2c0478b5702ba) (w 0x25f603f83bd05f6 0x27247bd8261213d 0x2b041bc8e351846 0x15624f5c3110e7e)) (q (w 0xc962d380c3064a 0xefc560ca470071 0x7a40658b0b8782 0x7c425590a496a3) (w 0xd401980c9216a 0x99c3158f3e96f7 0x34244f5806b0e92 0x2c624f5c07f0622)))) (q (q (q (w 0x16485d4cff8596 0x1fc39f8a6f1846 0xc940354a6f92fa 0x19ac5d0800e864b) (w 0x1fc5a88321064a 0xefc6de432594de 0x1104190800f03d2 0x29bc1928b51888a)) (q (w 0x2dec049432580fe 0xf041df90d896f7 0x3c21286dd16f6 0x234a5bdc7491846) (w 0x21243048af90302 0x25d483f88ff1116 0x1b1c309896d1ea6 0x36e4258845309ae))) (q (q (w 0x1d241a2834f1d8e 0xf0404948d392e6 0xa2c36e816111a6 0x308c02c8b7b001a) (w 0x1ac726832513d6 0x1fc3a48a6f12fa 0x234e6c3894a80b3 0x25f403f90092185)) (q (w 0x197202cc059064a 0x164055407f848e 0x1cbc1eb86ec80b3 0x271202cc059064b) (w 0x160c5808d4b0966 0xd480d43d78e7a 0xb1c50744b38066 0x35ac1fa473d84da))))) (q (q (q (q (w 0x27ae1368e2892fb 0x1bb2079c0f30821 0x2c063158a6f8e8e 0x2dee49c8f2d12d9) (w 0x190a5d0ce790a2d 0x13a42ee4d418bc6 0x2d5c0458dd50c92 0x3a7c6fc85590e8e)) (q (w 0x37547ee86dc9a97 0x177427486b90d8a 0x7746a590b1014e 0x37e43158fd50ab2) (w 0x3a7c37686f100d6 0x29e02c80ab0e8e 0x33bc8588b512185 0xf5c053874b1846))) (q (q (w 0x22ca02cc0590156 0x135c30840a780c2 0x19bc0f2854e8157 0x16344e289c90b1e) (w 0xf5e5998bf683bb 0x304a2a7d06d11cd 0x2fdc35cc6dd0516 0x1ae26a5c9d316a3)) (q (w 0x7762c681dd1666 0x16340ee85ef07ad 0x77602c8d4b08a2 0x1640ee81e916a1) (w 0xcfc211855883bb 0x7a6839800f0dba 0xf5e320889b0e31 0x7760ee8f5103d1)))) (q (q (q (w 0x154c2558423091d 0x2cca35cc55903d3 0x7841a5489b930e 0x261e0138be283c3) (w 0x226e065889b13a5 0x2cce0f2866d0cad 0x2fda5f1c0c91ca1 0x114402c489b9136)) (q (w 0x1640ee85ef1136 0x8fc121861083bb 0x8f411c8610847f 0x352e7d1834c9137) (w 0x1c5a6b9c20b03e1 0x66401c4b299652 0x361e1f28d4a8333 0x1bb24e4c9c917c9))) (q (q (w 0xf5473b4be58e92 0x38a634e865c9b7b 0x210271ac48b1c9d 0x1a746d64e479e02) (w 0x15640548e508d3b 0x3c52054c3dd022e 0x197252ec2b514ba 0x30a432c8c291b92)) (q (w 0x264423286f29b5b 0x1b428d4dc9861a 0x415c28a406d801e 0x15642fa8f8c9cef) (w 0x1ab634f84890d5a 0x228239ec3650e79 0xa1c7a54e7985b6 0x3a662f886dc850f)))))) (q (q (q (q (q (w 0x1ae2775c72f185d 0x22ca35cc727022e 0x8341a54f01824a 0x3cb613f8fb906f6) (w 0x2fd279fc07117ed 0x1c45fac6dd1e96 0x1ab480d800e9e83 0x27341908177051a)) (q (w 0x3944013805a851b 0x4092356cd63091e 0xe27a8c9731efe 0x1ca45c74f7b889a) (w 0x3e9616b88fe9f47 0x87a7d7c0331f5d 0x6f61308407037a 0x6c2130c0350d71))) (q (q (w 0x1a446de86b993ae 0x154461487e29b7b 0x3f566de86910e4e 0x113c72880510db9) (w 0x17c435640518b16 0x36f47ea845100a2 0x3cba028c69104c2 0x2f9c47747e38fc6)) (q (w 0x23be4b4891b125e 0x162c5e68f6b16dd 0xa347b08fef0fc6 0x1442f780691e5e) (w 0x74c10d86ca80a3 0xf54393406984c6 0x144035428d8d32 0x25a630a89388fc7)))) (q (q (q (w 0x27926dec7370e45 0x3be411586990d2e 0xf0c6de49e5850a 0x2c1626c8b049b7b) (w 0x74e131817303a5 0x34324f2c3d313c9 0x16244b943eb87d6 0x1b0443a4d0d8fc6)) (q (w 0x258a360c9890dce 0x1b944b4893b0a5a 0x1b042df888b14b6 0x1444f28d0d1312) (w 0x37cc3f18eb10ab6 0x1446f98dbd00a2 0x372c4c890b08b7f 0x161c758805113ca))) (q (q (w 0x16fc13f86dd0fc6 0x25c22dfc0511be6 0x1aa2dfc5bf064a 0x14602885bf0afe) (w 0x1b2a2dfc1730399 0x4032360c6590416 0x154c24180bd179a 0x171a3f1cddb0aa2)) (q (w 0x1b724c4c4a10936 0x11145ae4d0d82c2 0x154402885151b7b 0x7a626981e89be7) (w 0x72a6decdbd0aa1 0x1224727431b8636 0x36e47524f2f806a 0x229c577890a9d4b))))) (q (q (q (q (w 0x9748444aef9222 0x3d462a78f509ec3 0x3f5617e80171281 0x72a57bceb915ed) (w 0x964316818b02da 0x3fbe31080309fbb 0x64c806c0170399 0x409623186caa037)) (q (w 0x7a257bcaf712e1 0xa34727858b019a 0x142066c5150066 0x2bfc0665057a186) (w 0x14467680cd806e 0x7a60f4855895ff 0x2bfe57f905d8192 0x22ca4f2c9e520ad))) (q (q (w 0xf74393506d95ca 0x98657f80cd04c2 0x11bc35880a90e45 0x1a4434b8af7002e) (w 0xc947f78fa304c2 0x14542ad8aff019a 0x33b2054c08b00a2 0x415c066805107b6)) (q (w 0x1a5c56542618152 0x415c130872707bb 0x712054c0a9019a 0x2a439b82619d9e) (w 0x1446de80a9819a 0x275c1508050819b 0x1a6434b90b48543 0xa8605482a1202e)))) (q (q (q (w 0x3e9a358cd510d59 0x3f040a086b108ce 0x3eec02884330e4e 0x2a4066858b0542) (w 0x1c9c7e08cec819b 0x2a4066905719c2 0x405c6b140cd80a2 0x2a415080cd0283)) (q (w 0x1b1c1328676819b 0x405c5ae84e71536 0x3f0439142a18e6e 0x3ac41328a9b0072) (w 0x27bc39b82a10aa2 0x3e8c0548437019a 0x2a619280511fde 0x26446f989e51d61))) (q (q (w 0x264482b40cd8152 0x134c72742a18152 0x119c223828888cf 0x338439383db0072) (w 0x1a641ee43db80a2 0x33606682a107b6 0x144c7ec84330d59 0x161c02880cd0866)) (q (w 0x50c0548df31d62 0x33421985131fb2 0x37cc758858700a2 0x3ae437242a18152) (w 0x3f640a082a087b7 0x14406684330a26 0x2a46f98eb10b0e 0x3f0427380388543))))))) (q (q (q (q (q (q (w 0x14467087270d96 0x9f47528e850282 0x10cc2898fd90542 0x37cc7588587019a) (w 0x2a419280511fde 0x3366c8840c8153 0x195a054cacf0151 0x3eba0a0c6bf046e)) (q (w 0x433a0bbc0a902ee 0x96412586cb08c6 0x162c7588bcd1c5a 0x2a4345803302ee) (w 0x5de19280511fde 0x5dc34587e30071 0x1b02150c0a9134e 0x2f3401c84e70912))) (q (q (w 0xa843458eb10b16 0xc940288fef02ee 0x32547168c850152 0x2a4345858b179a) (w 0x4412054c2a11d62 0x14602880a90e6a 0x25b2054ca3f1681 0xd9c4db417792d2)) (q (w 0xc9616f8d188543 0x27fc10e80f50735 0xe6e204840f1d8e 0x277a1a9c3530ead) (w 0xb4c49343dd8d32 0x1b9c289c8ff08cf 0x1ab235fc3950d63 0x1ab602890850882)))) (q (q (q (w 0x1b060198e35001d 0x1ab435880510729 0xd5c65f4395806e 0x27bc67083948fc7) (w 0xe561ee828d0d32 0x21d451e87e70fc5 0x248447c8ab304ea 0x1a660288951121e)) (q (w 0x1ef407682b511e9 0x154c772855b0732 0x92c360804d010a 0x244c4b98f450cbe) (w 0x1c9c1cf86990066 0xe543508ce113de 0x21d451e828d07ba 0x21fc3b48873135a))) (q (q (w 0x1a8467089ef0d62 0x3e144a4404d872a 0x25c4028804d0497 0x16435289ec809b) (w 0x7c2026c051009a 0x1a440e2428d841a 0xe6605c8330872b 0x19f21eec54f1031)) (q (w 0x2f34743415382a6 0x269c2ac8e4d0182 0x122434f80511e5e 0x13482e80388183) (w 0x1a6435686be8d33 0x4646b787230e6e 0x244028804d0072 0x258a34cc04d0072))))) (q (q (q (q (w 0x13e415942ab8556 0x1a860c78d5489f3 0xe434c811920f1 0x1a962288699809a) (w 0x393a356c4d71df1 0x278434c42898512 0x50e26b81428d7f 0x7c485e89c91ba1)) (q (w 0x14400789d31c9a 0x1b0c43a46c1809a 0x55c4c58f490dce 0x1b2c13490850dba) (w 0xce436085a70972 0x393406180cb067e 0x15641e180310ab6 0x112c26787270aa2))) (q (q (w 0x13422284d709a6 0x1a9402886bf0d32 0x3c5e689b4809b 0x27d406180cb0682) (w 0x1a7c2448a471ada 0x1a643568699009a 0x1c7c39b8142809b 0x32e34c804d09ae)) (q (w 0x114401a84d30511 0x1afc26b87270182 0x25c402686990196 0x3067b287bc809b) (w 0x3f32065c2cb141d 0x2db402c41439fa6 0x13639a804d00a2 0x2aa4159405196e6)))) (q (q (q (w 0xbb445441579032 0x198c3ba4289918a 0x2dac01c43398cc2 0x1445b787228683) (w 0x1360268e67009a 0x146336885f0d91 0x324a2d3c2d11171 0x1a6644c82d314b6)) (q (w 0xad234fc04d12e9 0x28747da4105820a 0x1f7410146a58756 0xa5c6a38d168d5b) (w 0x22443e887dd0ed2 0xd941d58adf0406 0x2e4454f88dc8d7f 0x1b0e0428c128d83))) (q (q (w 0x1e41868eaf0159 0x1dd462987a08e47 0x93c1d18c488fc7 0x269e4aa897290bf) (w 0x26d60b7818d039d 0x27264ff8f270055 0x274e0c9825b03a1 0x277e0b78ab119d9)) (q (w 0xaa4f0d0371a0d 0x345467640c7818e 0x5c220800f02de 0x27960448085061e) (w 0x16824f6c13517ad 0x274c01c4a1d8972 0x5c0a981d0948f 0x2ec433e4153861e)))))) (q (q (q (q (q (w 0x2794133830f1e6a 0x4640de4a9b802e 0x2a6c10d820d0432 0x3cd433e8039025e) (w 0x5c18789d304ce 0x1fe652807e837b 0x59a10ccdb91dbd 0x17ac40c416786ca)) (q (w 0x2a6e138866513a7 0x207254fc5e90cc9 0x239c4ab896109ea 0x24dc29488b0903b) (w 0x15744b04aa9a1a2 0x482558c94912ae 0x11c78e41218ac6 0x1cec37645638a36))) (q (q (w 0x10e257fc62b15ef 0x24c28c800b0b36 0xd454640939d2a 0xaa049c5630126) (w 0xa2c0f04b6ba042 0x2ec61d588fe83c3 0x249447e83ab15d9 0x31e44794aed91ca)) (q (w 0x410446d88a511ea 0x405438c4aed95da 0x145c1f24c139726 0x2bb67298aec992b) (w 0x410265fc7dd0ed2 0x242a670c7f90fba 0x3fa414c836506ba 0x3ff47f54d159ca6)))) (q (q (q (w 0x2e4444c87d11a2a 0x23d462d88f29a33 0x1fe467087d111b6 0x10e262dce531a32) (w 0x3c7403d841d004e 0x12d466c4027808e 0x336628c851b00f7 0x156c3604027804e)) (q (w 0x1b0662d80530a32 0x316e4458cbf1121 0x28e65768a391a29 0x338447e85ab11f5) (w 0x146426580531472 0x1b0462d88dd0ab6 0x36475b46c19ca6 0xdf421b899091f7))) (q (q (w 0x8ac72183469473 0x2a3401a8e9495db 0x22946b288f298b7 0x23f447a8909120e) (w 0x226e44d8ac6997f 0x2b1e49785671241 0x25ca68ac5671291 0x39c480a4d199ab6)) (q (w 0x45c6a6476d8eda 0x25826a3c34b068a 0x281c4564d51989a 0xd5c84d4a078ae2) (w 0x15c450389210fee 0x313463d904512e6 0x187c50481dd1aa2 0x21c46508cbe940f))))) (q (q (q (q (w 0x22f265fc7dd124e 0x32fc49889090182 0x193a060c9731226 0x21bc29280970892) (w 0x24bc4a889831236 0x222c6038fcb11ae 0x31ec0ee8a070182 0x354430f8a09189a)) (q (w 0x16ac59b8dfa812f 0x257409285250183 0x24bc48389511306 0x37fc465464f9176) (w 0x16ac2d785b115ce 0x173c1fb849f1c06 0x1da46f886fb0b92 0x227444f8a3d107a))) (q (q (w 0x37ec4ab486f912e 0xeac092852510de 0x31344d388ff1292 0x22cc30f8c7b10e2) (w 0x2824493861f18f6 0x269c32789750c3e 0x31345048d51012e 0x357404bc61f18f6)) (q (w 0x1cbc54b89a68c9f 0x2ac2437c55b009a 0x313443780971dde 0x1464038906690df) (w 0x156c437844f1b4a 0x22ee0d582b890df 0x2fdc87b8c291b99 0x241a46bc27f0dba)))) (q (q (q (w 0x287c4374907a142 0x11c723486f8c3e 0x187c54440479082 0x2e2a437c86f1083) (w 0x249446688b105ce 0x24be53c8dfa9237 0x442e48e311075 0x22cc3dd8fca92bb)) (q (w 0x16ac4ba47bb924e 0x287e0cd8610940f 0x23d21a9c35506a5 0x1c4c3b687d318fa) (w 0xd5463e88a486ab 0x224451e876901da 0x3f2a076c7130eda 0xd56437861f1412))) (q (q (w 0x1c6411484dd211d 0x31245cc85cf0312 0x23cc461852f024a 0x1da4453890d1216) (w 0x22440768a19107a 0x25841aa8885111e 0x313430f8a090eda 0x1c4c18682c510de)) (q (w 0x3b6664830b05ea 0x235c0389055217d 0x17c413f8f4b001e 0x14bc0604189a0d2) (w 0x24e44ab88ff024a 0x62418689271166 0x1bdc389809701da 0x21bc66482f50616)))))))) (q (q (q (q (q (q (q (w 0x31344b0861f1412 0x942d240978892 0x3b602689568183 0x2db44ba418992ea) (w 0x12d42d24097812e 0x1c8c6e489911b8e 0x1376623889c86ab 0x33f43e9c4c508f5)) (q (w 0x21be001803d1952 0x128c6388a9b0ea1 0x32a246bca210a12 0xfc01e88190c72) (w 0x10ac33288d700ca 0x13d428484a31022 0xc21846399442 0x235c54f88188007))) (q (q (w 0x18e400180650526 0x8c3c8880110ba 0x38c2518ae70eba 0x357c37d85090412) (w 0xe51e8a2109ea 0x1b9231cc30319f1 0x366c38748019482 0x4f242ec59319b6)) (q (w 0x3de2ea85dd01ee 0x235e36b82e50531 0xd54056873f1a21 0x1c8e186872300ee) (w 0x193e66482f50c9d 0x3a39fc34f1abd 0x290604480850332 0x260e4a985711305)))) (q (q (q (w 0x3a53cc2d31925 0xc24044808513be 0x1e466d49df802e 0x12d428c4a9794fe) (w 0x1d0c5f04a9b8a36 0xb1c1368166953f 0x18b45cd4ab18756 0x82c0e64b8b84ce)) (q (w 0x2f8616f82029733 0x2b9c2be82071bc9 0x1bea417c82f094a 0x38ca2a5c54b0932) (w 0x14225fbc2d70302 0x198437d49899312 0x1bf2624c579188f 0x32b2654c66306d6))) (q (q (w 0x14bc2e74cbf8b56 0x39045b34cf9824a 0x34ca5b3c7331c7e 0x3702688ca190ffa) (w 0x34ce13f837f1d92 0x50c07d81551b1d 0x31b41088b850056 0x1c2c38684b904fe)) (q (w 0x3ec6c7414386fe 0x1247534c6d804a 0x31b461a802b1792 0x1c3425c827f0012) (w 0x772636c37f0e16 0x1c3463681430b12 0x12dc4c2414386fe 0x1452636c5150a32))))) (q (q (q (q (w 0x1cec0a14d51896e 0x357601b83e48287 0x12326b1c7dd2195 0x26f4366842709d2) (w 0x2b6c4a449bd8cb2 0x166461a4adb86a2 0x1cc43764c358e1a 0x29361878a4c8e63)) (q (w 0x35b638b82350e35 0x35be62589db17ed 0x16924efc44113bd 0x341a6cdc4b501fa) (w 0x11dc2a64d0789ea 0x9e613b82790eb2 0x373a2a6c7350e49 0x21cc50c88751022))) (q (q (w 0x16540488d668e4b 0x20845f84d678baa 0xc6e806831a9b7b 0x313a6e4c5ef17f9) (w 0x6543118c4f8bde 0x3b1c1e0840c9b9b 0x1b2c25386549b9f 0x129e34485ef0cd6)) (q (w 0x29646dc84b70a39 0x2daa52cc3030552 0x37461818c0513fe 0x5bc0078f2b1d31) (w 0xc0c15482a700e2 0x188c6894de59e56 0x296403b82a50036 0x3cac181800f0886)))) (q (q (q (w 0x99c0e54a599bca 0x3d2c52c4d138c46 0x374425b84b921ee 0x3eb43734a599e56) (w 0x37ce52d8de590da 0x9f45fac08f17e9 0x22f416c89089bff 0x38d61e083449c63)) (q (w 0x2582721c56712ad 0x251a635c97518d6 0x16ac5f84e478b56 0x39c62568e7e9c9f) (w 0x22e44a78529127d 0x146249fc44921f6 0x408a4a7c0790b2a 0x399a5ccc16d1732))) (q (q (w 0x179462f4e878e6a 0x77e3a681de98bf 0x33a62b08ce9174d 0x3a6634283b30e31) (w 0x26ca501c1ed1405 0x14246f6805f00ae 0x15e27a85291ab6 0x39cc4d9ca7d1ab5)) (q (w 0x23c44a800e94fb 0x33fe1368cfe9d4f 0x2582593c5ab164d 0x1a8c5af4ec98b56) (w 0x22cc40e89268d47 0x202e25f880a903b 0xd2c1a2811707c9 0x357c47d854696bf)))))) (q (q (q (q (q (w 0x20444b98ded0df6 0x20ec41c881f147a 0x36da47dc4f50a42 0x36de4e2873b0b36) (w 0x2aa26a9c3cf1aa5 0x39bc74a4aa994c6 0x3b7e644834a9d9f 0x440c0f68e210559)) (q (w 0x388613f82f51dbe 0xd141a581171d9d 0x388415382a92206 0x12b42464e2184fe) (w 0x3032256c6570cba 0xd2a678c27519e2 0x18b418d4ecf84fe 0x357601a8d5c8637))) (q (q (w 0x188c5cb8f0d1c79 0x57c4df4edf832a 0x2fe20afcba10a2e 0x3e8474549bf8c4a) (w 0xaa2141c27f0506 0x1b2a5d0c07305e6 0x3cc43c4eef84d2 0xe2453f86750d76)) (q (w 0x1ce0398c8e81e7 0x1c2a26ec4dd1959 0x1c3a35dc70d143a 0xa0414148798e8a) (w 0xa0e2c991068503 0xe2e5c1838b1cc5 0x100e36584030d8d 0x287609d874d0821)))) (q (q (q (w 0x8e612382390d91 0x3d9a647cd6312d9 0x20744a44e6396e2 0xf34206481d98d6) (w 0x3c765b889749e1b 0x3cae01a80330d4d 0x255c797c4f51291 0x1cec6db8ad89e6b)) (q (w 0x164c5ad8cda9b6f 0x2e3c02c4b5b95b2 0x2e3e57b861f0e76 0x165c10782151379) (w 0x3f44b086791706 0x22643858dfb0e3a 0x25bc3ee8df70cd2 0x6047f983ab1b3e))) (q (q (w 0x249c4ab896d12ea 0x2dc447388cf11fe 0x187c31586130e76 0x2bd22cbcb8f15ee) (w 0x25bc1d88c0d13b6 0x1c766108c1f1226 0x329c6138ce31291 0x28844258c4b12de)) (q (w 0x255c39d87db0fbe 0xb2438e8961171e 0x25b431588cf0302 0x1c7657b86130c3e) (w 0xe7c1d887071225 0xb240c0871d0566 0x187c4b6862b119e 0x153c47f8f1d15ee))))) (q (q (q (q (w 0x2062383c59711ce 0x383c4a9471d9ea6 0x187c7718092937b 0x24e39d8af70c52) (w 0x146428d859b1885 0x2bdc39d86f1014a 0x2dfc6e540938126 0x398a4edcad90dba)) (q (w 0x2bdc3158a711b6e 0x3402606c0930e76 0x164c66d885d1cea 0x29c40478091181a) (w 0x1cec0498c2b15ee 0x23c7df8092811f 0x21767238944811f 0x23e5c7808f1e69))) (q (q (w 0x1abc5e881311679 0x17842cc81d51b0a 0x33c418b8df70656 0x1bc44b787e906a2) (w 0xeac7f98c8f1226 0x25d416481811842 0x153c46788ff18d6 0x165c047873b11ce)) (q (w 0x184c315861f171e 0x187c4b6892715ee 0x9bc56d42c995ee 0x142c2ad8df68b2f) (w 0x1f543c287671ea6 0x244c13785970f9a 0x42644598c2100c2 0x30ac4738927103a)))) (q (q (q (w 0x18a430f873b0592 0x14040478b8f15ee 0x37ec75e89608593 0x23fc1c187dd1132) (w 0x25b44898957124e 0xe0c39d8a708707 0x2bdc30f862b12ea 0x2dc41648143171e)) (q (w 0xb2639d8a0d0287 0xc1c1c480f30e15 0x2bdc0a1862b0e76 0x2e3c635870681e7) (w 0xe0e07982c916e2 0x165e4b68dab20f5 0x394c7a9871d108e 0x3cc1c18c21183e))) (q (q (w 0x184c0a18b710592 0x23c57b861f0c56 0x2522079c949011f 0x3ca0a1c08f1486) (w 0x36dc4a440938126 0x279c4ba40f3811e 0x244c459892712c2 0x276a164c96f11ce)) (q (w 0x25243788563057a 0x30ac0478af70c52 0x29c4079873b0126 0x23e0a180930e76) (w 0x237a049c5ab1745 0x1e92079c6ef1ede 0x248a0a1cce309ea 0x248445488df0ec6))))))) (q (q (q (q (q (w 0x249462c88a88707 0x34fc37845999242 0x14a41c146af8dda 0xe0e49088a9123e) (w 0x1bbe46f82e7117d 0x1bbc17082dd1189 0x22a473c88a28ddf 0x36ac38b46ef8dde)) (q (w 0x1c7662c88b28e0f 0x2b7a39dc3b10f9d 0x1d9e4aa87639366 0x68a16dc2db0d7d) (w 0x108c2394245848a 0x1afe6d286dc88e7 0x36423d2c44900b1 0x1f3620884090226))) (q (q (w 0x5e23e7cdbb00b1 0x6c5688ad50426 0x189417f8d09050e 0x1894537882882f3) (w 0x1340ee80590f9e 0x26fc02c42879b16 0x26fc0134287850e 0x189622482871b76)) (q (w 0x1f3e46f83ab11e1 0x229446d82dd11e9 0x1dcc38b40f381e6 0x23414785628fab) (w 0x258c65a896a8fd3 0x20a603b8d0a903b 0x14642a984371309 0xa5a452ceb10a2a)))) (q (q (q (w 0x2145a848f19506 0x1c8c2e98b2a810b 0x102a2e9c30d1b8e 0x2c544e747238786) (w 0x9fc51c8d049247 0x1ab63568d9e92ab 0x2a9a4d9c561164d 0x34ca2e9c01d0ba6)) (q (w 0x2e142c48071041a 0x222445a407181f6 0x3b644a3420d92c6 0x251448788ad1242) (w 0xb5447a488992a2 0x21c643888a9118a 0xfe21d0c3a11db1 0x3ac50149458236))) (q (q (w 0x10bc59f40eb81ea 0x47a07ac4f50aca 0x46c2eb411f8aba 0x276e2958aac92a3) (w 0x33a004c009019d 0xec007400b8016 0x126024800e8077 0xe4a007c0bf001d)) (q (w 0x1a6c58740bf8886 0x1a6e1428d52819f 0x193a4f3c04d1d55 0x1a246e4464f9b76) (w 0x2a0e13e8ba09473 0x35ba0a0c23d0281 0x149c07a423d8c2e 0x2ab66d28e8881eb))))) (q (q (q (w 0x2aa2568c6df0651 0x9b452e4aa98a02 0x1ab616386ac94bb 0x176a1accc9106b1) (w 0x1fac8754adb8266 0x17cc7cf47eb9c3e 0xc6ad4af78be2 0x16c46eb40039442)) (q (w 0x16c46b585c8962b 0xeb61d68718964f 0x17c5154b3d8d0a 0x29fc56681de96a3) (w 0x1b440efc6690cea 0x2b3613384f10c5a 0x21bc05b802f08f5 0xbe27a85470a8a))) (q (q (w 0xbe609d82f9081d 0x18ac0798a6f0d81 0x23c046828f1b16 0x31bc10c8db48d83) (w 0x21be3978dc28433 0x357a5b8c0610ecd 0x1d345264b8f86ca 0xebc38d4ba18276)) (w 0xeac5f04c0d8b6a 0x1b2c3a684cc984f 0x323e31182671b8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126035128795224718254448664),(2,1801489334609272867),(3,222655534088210),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(9,1008898684031033397),(17,224855228514332),(19,117111411605656),(23,258938084672289295428763177134649706772803397490016277),(24,136355080093915),(29,13020446739),(33,1873531533806469175),(34,15827716289542090039315),(35,64079857656643871738970264),(36,106663500800149),(37,586847658626514359212085313688),(38,2089179),(39,100067571908760),(40,9445804951658791977133),(43,6896328778060040830614779828912153),(44,136904634491092),(45,12483526811),(49,102762273731957281459183645),(52,71939646493170526301003912),(53,126458602938568),(54,959374485789884569),(55,7859231816388424515733),(56,76472712510875412037148821),(57,8154289642427397644424),(61,14832697541),(62,116558635663509),(63,71032730740510171787002023),(64,106663500832921),(65,106664910143641),(66,15503679641),(70,16711491737),(71,2072825),(73,14093884488297558581339),(75,136904701288573),(83,83568588398613),(84,13909853954454651879549),(85,1044962122311262374),(95,127007083389107),(96,9298167940976811278509),(98,873801142920011931),(99,61662338058802992224895112),(101,309512817329053221160864653332),(102,5192851522472700311601660032172184),(103,1148547663124029642),(104,76472601789873624123146395),(106,17114800353),(111,299612622741500858894458986521),(116,130869614444426742494085140),(117,1058448727709327517),(118,2089050),(121,864791196094103609),(122,4464580490232441970761),(123,9445746390017544274072),(127,4543804502870746586786549281783956),(129,92367097372725),(130,11437233557518980227103),(131,84628312650745602659000328),(133,7018411948854286449054533474811925),(135,77378779596215884910551200),(142,84628386437721897497206792),(143,871539107576431130094172905503),(144,106389051217826065684865049),(147,23576414872910430543773720),(148,113262651236539),(159,140203370438839),(160,1157554312018534575),(161,29622261658783013325389849),(165,1315105519970877477),(166,7342970122034726864140270297251879),(167,435612607472192712366031549903601534386215),(168,1342132618984276011),(169,4706088541220902511881684694409369),(171,69292297416595456813086117321003950130),(173,819753550150434983),(175,8080547705979137286298),(177,71032730672951778725888163),(179,314474551308705530535108558868),(180,7707630123939681408462028938928172),(187,126457259958377),(188,9187518980838674210968),(190,959373384130699413),(194,13208350699117684908079),(196,1032282),(203,905329640255955102),(204,1044962120968724638),(206,127005875298462),(212,8707921659766834151599),(216,15503573150),(220,6166585411447797499450269177774088),(221,1139540462862434485),(222,70126220861262583056113817),(223,8301904131263621832864),(225,855785096552456355),(226,17114710209),(227,7822320312739561152576),(233,8560118012050081652872),(237,1342130966160039973),(238,136903896236219),(239,1139541012953825473),(240,846779545894019226),(244,15705268378),(247,71939794188730202393526444),(249,4827792899038322532088157576675490),(252,37783396357864705432633369),(257,126941897095516477280682037),(262,113647513554938936351834165),(268,1153060608600088757),(274,129206173687981),(275,792373505903281064101879808032),(277,855786745484386458),(284,1153051262549614759),(286,38387859366772102945759273),(287,1044962122311000235),(290,1035932929870856359),(293,123159530381401),(299,990909029634605204),(304,140754602696878),(316,4427168890484478487884139451902799893477351470),(317,6369374840931900075437192479227932),(320,71335294344899594626162860),(321,1139540463198052540),(323,136903896236201),(324,7084306412612870471737),(326,1053937981793280162),(327,16711590057),(336,309508586679025420711510655004),(341,767592345856569750032133455968),(349,8302021227603249553568),(356,5152311462972840131563289806954552),(365,314474552304843220764550643753),(380,77379554359468630448930969),(396,1878139595965022300),(397,5030535291636561755099159722246308),(400,15772115107),(402,4612231004565740724277),(404,9150157052351189786665),(407,520014602124716410713876761506771750051868),(410,1071985916682657955),(412,1783494179231195164),(416,1148541613863608494),(417,71335294344902343807885467),(425,1769956439361036347),(426,76171514123193772030501000),(428,427445830382119131187872109894350653554741),(429,11363613216609780801565),(433,1058448728917385385),(439,22971952030670855738851356),(446,112162871140533),(449,41875103957465476092991803716981489720),(451,869294245160394905),(453,77380587521268989361062048),(457,13020618931),(458,17114652865),(459,14228742341),(460,52177918696913520918137652931182428178),(461,633901471185425953764293410992),(464,309514329630070911312536723481),(470,1720444884026400815),(477,23576414949485369715179550),(484,140754602696887),(491,38387453542908282603651134),(493,1693479915003781176),(494,1878101112252022866),(495,1711473424000327788),(496,9445872488058130366619),(501,49183545469675962533086529752505065508),(511,9445854485755524030655),(513,8781713156155115053245),(523,1144037462735388731),(534,15772082357),(557,71939757146614470708412578),(558,99135754527523827859398681),(560,812120101089506725772176728089),(562,15638159557),(563,105561236906039),(564,17114833131),(569,15705145547),(570,140752589652175),(572,1486237360290619461),(585,990912326625591445),(590,29017651170518961557438492),(595,1058473471284715696),(598,71939757254718455763452074),(601,1058466322043068575),(608,1765463286167887918),(609,210015244394575),(613,990912328840413336),(614,123159329726664),(622,314466089898014509988858830907),(629,1153045214363492553),(636,51509674135329560964319169906576080926),(639,14757800629119163580434),(649,105565331071033),(651,846779546229661850),(677,940939006552386073973335105562),(678,140203706294462),(679,12215287859),(687,106389051217826065685258313),(689,117111143170200),(715,886441843551989960257565425762),(716,6896573926459320468402597370789941),(719,1135030266232520916),(721,36573843403010711197589529),(723,9150269673678358126647),(731,3542202753600092225566),(734,2804103279580172009500),(735,70124376051731828506411144),(736,309521583406484639259858272312),(737,9445795942808658911405),(742,9482675895416372175011),(745,9187437925391297478809),(751,1013430875927879840),(758,12544200351321898524740),(773,13909408017268712341533),(782,116560514154520),(786,136904701599913),(795,1039908020416364322709259640882),(796,869297544567824553),(804,105563922063512),(807,1144051210053648565),(808,72241988714110318246510746),(823,139104127639708),(830,70125113998057619821199513),(842,8707903658013849297071),(844,14130750949348447100983),(845,1058448729051619482),(846,8671014676765800259753),(847,1794174),(848,1148544913740472483),(849,140754603008187),(850,4686017990757257322551),(852,1076490618170736800),(854,38388006751550968015790118),(855,9445854467611837235352),(856,1693459025222377560),(860,1148548762366861486),(861,77380587516763741741351068),(862,130307229188256),(863,15168192693),(864,75263491421755663985926269),(865,15503474841),(876,237501088940082),(887,864790095777169465),(899,14094456515277746069598),(910,102764302914341634648457269),(913,77380661164111953778901152),(914,933445177037821636662268747858),(918,140204712976577),(920,140204444549345),(925,38388006895682099278700597),(926,4612100385330925314068),(927,1711471770638966869),(936,213859441066002),(937,102762089264516544363667481),(938,216058464321554),(939,216059135492124),(940,218257487577106),(941,220456510832658),(942,220457182003228),(943,224855362748446),(944,229256563884124),(945,309512818472899990111752986644),(946,3481897),(947,37222805972195599452026996823521927188),(948,3547457),(949,38388006954229444257472567),(950,1144019870952112191),(951,3252489),(952,27203708975719462916685852),(953,940872817863847750216039440414),(954,217708402933788),(955,220457316237342),(956,222656205258780),(957,15237506052525516251210),(958,213860246470686),(959,9445602264933326889115),(960,217708537167902),(961,116553870131224),(962,227055728476210),(963,123709756711060),(964,231453774987314),(966,3219733),(967,3252501),(969,2547993),(971,3449113),(972,3514649),(973,3547417),(974,3186971),(975,3219739),(976,29017651170518961221894172),(978,136903896236233),(979,128108205924565),(981,22971951954095916701679640),(982,15906545853),(983,3219749),(984,3252517),(985,3186983),(986,873802793664045225),(987,257508455162200752619421728776),(989,475425195744571307511635476568),(990,1711436584052072507),(991,3186987),(992,3219755),(993,84628054283738580041015304),(998,633893008114343298656281952408),(999,9371810779533182165044),(1000,3449141),(1001,12175328522440708546626),(1002,7748821341412801931678169761751070),(1003,3547445),(1004,1697891148137685042),(1006,3449143),(1009,237712598167525897845615116316),(1010,3383611),(1011,3416379),(1012,136903493451945),(1013,4612172441275964235818),(1015,174277693636636),(1016,1720444882952658999),(1017,1139516821147672730),(1021,15975173135897138233376),(1022,3383643),(1024,4612231011163078885432),(1026,3481929),(1027,140754199945385),(1028,3219787),(1029,10441334571815429300290),(1031,3514715),(1032,3416411),(1033,64474697443937081386017061187587645465),(1036,229254751731762),(1038,9371999958216127406176),(1039,3449173),(1040,210564597612600),(1043,3219821),(1044,554661519984123328310537298056),(1046,12483723315),(1047,528169410950154573952685046749119635488793),(1049,1071985919098699949),(1050,7121298999747328417952),(1054,3514721),(1055,19647258443769187041361961),(1056,136904701305013),(1057,136901613240344),(1058,15237474515781641756713),(1060,3449191),(1061,3481959),(1062,1153045213155434649),(1063,25390246315180194898550802),(1064,3416427),(1065,1693419985244192809),(1066,3481963),(1068,9445804952206936760491),(1070,8265123246297402040404),(1071,96717644530287048156061721),(1072,4095654622004349616158),(1074,1153051262549876912),(1075,14295793821),(1076,9298167939327208292548),(1077,123159933067357),(1078,123155503849561),(1079,140204444147881),(1080,864791195288797241),(1083,4464548966684787482649),(1084,9335115474518916210876),(1088,103366442524835),(1089,1117015866313211993),(1091,207266331328572),(1092,41875225666782005251897739189076607032),(1097,139104127525077),(1098,15772180658),(1101,9445777927861601697967),(1106,120410819076268),(1111,945885326617256903328003334169),(1115,53174231578040400452942991209448595562),(1117,93694038668630720015310857),(1129,9371999958215322099796),(1130,855785096552505507),(1131,93091752596224042141425684),(1134,14020390289414376366172),(1143,6490995062655264653233702880919577),(1144,37782326334113491792052260),(1149,480520574741858827350530639634610908512308),(1155,9298167936026592124982),(1164,126456118951960),(1165,5679629346613442856212455095992340),(1169,115758447536633894559694889),(1173,7084306385671010312231),(1175,13023973326524040880183),(1182,8634031099576356520025),(1183,1117019715409215577),(1184,8560118013149727498376),(1186,11806641322452274577456),(1191,123709353795741),(1192,123709823778849),(1194,7859218301742057169049),(1197,98966449619093),(1198,1967626492090138489501570184773657),(1204,109959283810407),(1214,945882908765365463143800045599),(1216,89464975092337560468619289),(1217,9372081013107238641757),(1218,112161730027669),(1219,1135019818925662388),(1220,7140250009032021575736528674111565),(1221,58035376137026914900451385),(1222,864791195288543289),(1223,1116998272919437369),(1224,117111143178393),(1225,1071986469458452675),(1226,36573843407511011618914354),(1227,4612100382032457539620),(1228,96718529974004236287385648),(1229,215509513912350),(1230,2877989338365145890834),(1231,31132717844420014532444178),(1232,1711436585125814325),(1233,1720444884026351671),(1234,869299194237984922),(1235,1135030266031145053),(1236,185272944148510),(1237,2761035),(1238,3383607),(1239,3088695),(1240,71334925378498971968291012),(1241,4686036005156035502171),(1242,70124486763725866201800840),(1243,2878034374362090684444),(1244,140203773485214),(1245,84119552073767),(1246,9371900854832250650687),(1247,136904701190297),(1248,13020651699),(1249,626468994619286449688080244892),(1250,139101912670395),(1251,1139541013624758459),(1252,61662338072320388378099860),(1253,3137877),(1254,15772475570),(1255,93695551328666912121307177),(1256,7121289991998116454554),(1257,1878059873988919331),(1258,8154316667325106069658),(1259,140203705983135),(1260,8458220421365709051710911130804306),(1261,36573843348960916988665881),(1262,6369414459848860486064506487029797),(1263,1044945626616635545),(1264,55010736964926696837496891),(1265,31133455745713659206623273),(1266,905329640121639065),(1267,17114292407),(1268,140203706138811),(1269,11363577188362450542617),(1270,60755643707602818621972628),(1271,17114341551),(1272,129208120066218),(1273,16040911006),(1274,1071985917487964323),(1275,17114652855),(1276,1715905546647167026),(1277,767561212363858469187100270645),(1278,1724912745834782745),(1279,112163139592373),(1280,1148554809278210229),(1281,1058449279075770522),(1282,1153060608667033781),(1283,139644487065691),(1284,136904768495797),(1285,38387453335714659312222246),(1286,140754200043703),(1287,37782326334113491792052244),(1288,1153058409375342775),(1289,933438224939473992712290902041),(1290,1711436584387829820),(1291,208924121464892),(1292,3383679),(1293,3137913),(1294,8301904131263823216793),(1295,8781695141208057634979),(1296,3416405),(1297,2793801),(1298,131405465313438),(1299,139101912703165),(1300,4259921471595435760967508242320001734476529688),(1301,36573400640615597048528916),(1302,123709756711066),(1303,94903075195733588503314474),(1304,9445602263833614033056),(1305,140752589496480),(1306,1720444883154198590),(1307,1148524020402397338),(1308,129208120066204),(1309,136904768757953),(1310,3416445),(1311,3121529),(1312,1044962120968978585),(1313,16980287681),(1314,120960574922947),(1315,574474001295427046650863141000),(1316,169881123831858),(1317,1139515171880214682),(1318,9445602264932320280729),(1319,1157554312488698058),(1320,58337681405931763935813792),(1321,210015244378174),(1322,136902688022697),(1323,299610809463487925791524094008),(1324,8744797139563191902377),(1325,3449209),(1326,37781330218940710865248288),(1327,120960574922953),(1328,1612358492768493606),(1329,17181909193),(1330,544975689837912084),(1331,140754468438177),(1332,3416373),(1333,136904298733749),(1334,115465402853035462605004832),(1335,16712007905),(1336,140754199961781),(1337,17181909223),(1338,113262516822174),(1339,442392),(1340,13872496532316513378359),(1341,8781695141208057634985),(1342,4612172457220829257748),(1343,16980484252),(1344,9445872504002122948784),(1345,846777347407585433),(1346,873804443334140073),(1347,139102986444981),(1348,136904768413877),(1349,11363446581224343371796),(1350,126457663258821),(1351,71939794188723605458084010),(1352,11585118262331840045082),(1353,869297544769216676),(1354,58337681405931764070031520),(1355,1139541012953866421),(1356,9445602264933125660832),(1357,14295867540),(1358,17114800363),(1359,139103993077948),(1360,4686036005156035461182),(1361,58639839042330630196314265),(1362,1153058409375244441),(1363,140754199945369),(1364,9445854485202009268309),(1365,14093884488297558319159),(1366,873799494927712418),(1367,210564597743704),(1368,4686035980413466746900),(1369,1693419986250899511),(1370,1121526064688472239),(1371,9334921800491338236073),(1372,1148544913740734630),(1373,1153027620096835743),(1374,693273021061321334668216442900),(1375,693273021061307823869334331412),(1376,1058466320633544858),(1377,1153060607593291933),(1378,309514329740872988887852949536),(1379,9298113881829974696000),(1380,121510263562434),(1381,13825925294),(1382,9445872500153563750569),(1383,2089153),(1384,4686017964915714072617),(1385,7121298996998348071081),(1386,70126220762173494508462216),(1387,70126220802705891154796680),(1388,140754468643004),(1389,9445746396615688069279),(1390,93090424327067394069930009),(1391,1711436584052072501),(1392,36573843380487764587225113),(1393,9445602257235134111805),(1394,1693419986250801177),(1395,213310356422684),(1396,11363739320698083385380),(1397,118788325313792732328960025),(1398,623979815249778180857485541525),(1399,6490925728341436600904028160196656),(1400,10182981076687983411221),(1401,13872496536165005205529),(1402,13208440772759567261734),(1403,15504007317),(1404,1612358492768501863),(1405,14130498728526183071776),(1406,71939757250209357705379996),(1407,16980582569),(1408,16711950505),(1409,1612420065218322530),(1410,1062977067220328529),(1411,106389051217826615239647257),(1412,38388006900180751506399285),(1413,8670956109077574803610),(1414,1693419986049572889),(1415,1071986469458731210),(1416,14130620340011451170884),(1417,70730646814520908402647144),(1418,106390158035981836895903769),(1419,108202919607636519910039593),(1420,93090424309049696622772249),(1421,1693419987324903509),(1422,5030565002197725974164590453653668),(1423,140754603065407),(1424,855787295844262058),(1425,11363757335096324431908),(1426,4612231013362907709496),(1427,115465402853035462873514015),(1428,4686036005155095937084),(1429,7859141737248246145160),(1430,855787295844245658),(1431,589330793994077820207731531930),(1432,1711436584052023349),(1433,1071985919098577069),(1434,4685896367175817945138),(1435,14130642861308592717856),(1436,4464607518978239905880),(1437,1720444884026400827),(1438,1720444883556638767),(1439,36573843380489414056230980),(1440,14020534418896909189245),(1441,13872496536163998695449),(1442,8781695141208057520291),(1443,4686017990757257560120),(1444,38387859380283454134116440),(1445,17181958375),(1446,17114833127),(1447,15168192699),(1448,299609298047922971021548953625),(1449,16711688373),(1450,16711999681),(1451,15168135351),(1452,11363464597822077575204),(1453,140754468741333),(1454,128656686538949),(1455,628931575333132726761755623594),(1456,7121289988698977624212),(1457,102266795630643),(1458,17114833079),(1459,140204444573889),(1460,9445881511201578803369),(1461,61662153604879651886669980),(1462,17114800359),(1463,13825990830),(1464,37222805972195599452026996823521927193),(1465,17181958319),(1466,11437274092115052650534),(1467,11437445232199628939305),(1468,77380034150473625606095024),(1469,126457260343401),(1470,17114800360),(1471,923343489412317364),(1472,38387859321729511347200025),(1473,139103322218668),(1474,139103053717676),(1475,4464580473187998277668),(1476,1076488965346123938),(1477,1071980419862765737),(1478,15495828025202067570717),(1479,14020088496006164389941),(1480,14094177265709348806750),(1481,14094177263506634424379),(1482,1139539913106489500),(1483,8523251547150365376681),(1484,574472489105044779997573963912),(1485,8781695137907845111984),(1486,123156108107928),(1487,71637414930178279128506504),(1488,1013416031782510745),(1489,1720444883825385566),(1490,13208364209916567019555),(1491,1711436585126076507),(1492,855787295844130979),(1493,12080996517),(1494,1153060608667033787),(1495,71335294344894647226482863),(1496,100064081485887),(1497,77379997207428838781845688),(1498,96718677692073663307112473),(1499,7158192487895150117023),(1500,93090719474970923953963037),(1501,93091900048575593386844185),(1502,1720444883153960991),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,633893309792395881202069209262),(1506,1711436584051974173),(1507,1711436584387518493),(1508,71637488735172821102379162),(1509,9335110951675620638893),(1510,15906726044),(1511,1058458075168858268),(1512,16040943774),(1513,490950638600290332),(1514,1153045214430601376),(1515,7416419872882147139732),(1516,176479737151544),(1517,209465085984824),(1518,4612231013361833705528),(1519,77378373745326615895974041),(1520,126941897095547263807635509),(1521,8634062628077182607519),(1522,16712007873),(1523,96717644530288698228908057),(1524,8523251548799699968169),(1525,756674562896650293),(1526,16980336833),(1527,15772065955),(1528,1720444882952609847),(1529,106389051217826614904102937),(1530,15503646898),(1531,93696437038120666986373161),(1532,136904768299161),(1533,117579473290164895983525938),(1534,1071985919098699932),(1535,1071985916481134748),(1536,67707225415796216883257401),(1537,819747501359702073),(1538,7859182271295569412253),(1539,114857250887196314448920600),(1540,96718677547955176495046704),(1541,8781713157803979694253),(1542,1720444882751332383),(1543,846777347407716521),(1544,105565599555647),(1545,14094177265709348806766),(1546,864790095776915513),(1547,139102986403996),(1548,32039412254177979615526942),(1549,105565196853305),(1550,15772082339),(1551,139103993340097),(1552,16980385979),(1553,140754200043673),(1554,1878054926186668085),(1555,126941897095547263807578165),(1556,13624737989),(1557,140754199961753),(1558,120960574906568),(1559,140754200355000),(1560,38386272807148185243189276),(1561,14130485216627722174490),(1562,1153060608600187068),(1563,123159329734856),(1564,123709823779009),(1565,16711753912),(1566,98964167204921),(1567,113262651236535),(1568,1499160),(1569,15638036677),(1570,115759333137980367646924825),(1571,1711436585058926669),(1572,1711436585058869325),(1573,108203546810446375008264233),(1574,16711999713),(1575,129208187412646),(1576,855787295844245674),(1577,218259165700130),(1578,990909028090732696),(1579,7870446465324424555621626866401308),(1580,102762273749971679968665625),(1581,8486403102145978237077),(1582,6166585411447797499451368689418248),(1583,1878057675569782834),(1584,1878059874593038386),(1585,693275741697894364184561655833),(1586,1720444884026613839),(1587,17181769848),(1588,109962438058089),(1589,139653010899039),(1590,1067474072261460123),(1591,1153060608600088764),(1592,12544200349672429494291),(1593,13490364595),(1594,213860716535842),(1595,1253430),(1596,96718751479049958145302553),(1597,136904768397465),(1598,1873531533605134386),(1599,14765694997),(1600,1720444883556851791),(1601,116556353511513),(1602,13020446879),(1603,1693419986854805529),(1604,12215083160),(1605,732891938021731965830582026265),(1606,140204444229785),(1607,71939794170716354579538089),(1609,1693419986855043128),(1610,5152207466035754578351618797060250),(1611,115465402853035462873514063),(1612,1892424),(1613,792320013149539043741067051033),(1614,13020618914),(1615,127006546583735),(1616,1396185707433099319),(1617,37783396411918896480059445),(1618,102266125508775),(1620,1711436585058607149),(1621,1711436581904424997),(1622,1720444882952659003),(1623,2892123),(1624,1711436584052023325),(1625,1711436584387567645),(1627,8120705081),(1628,14295400541),(1629,120960574726301),(1630,1396182409099534389),(1631,14093884482799194873915),(1632,13490380962),(1633,14020088499305101877301),(1634,13208440771110232670287),(1635,792320013149539043741066928153),(1636,16711999672),(1637,2988723862498156314652),(1638,6641512480203614920756),(1639,114859537981652103437107245),(1640,1878059875398467634),(1641,136902688121016),(1642,11363640238757300838436),(1643,22972025781609006702493714),(1644,14295826580),(1646,8154307660125851435165),(1647,128108205875348),(1648,97023381411537649175814194),(1649,12544222869319833788441),(1650,1153045214430503065),(1651,83419239239165634297397269),(1652,37782916796577929981739082),(1653,55617229322867031479206024),(1654,13490307230),(1655,136904298733751),(1656,29621708125842119395303462),(1657,136904298733721),(1658,139101912670389),(1659,9445804952206936907949),(1660,106389051208812818109833241),(1661,228706539601976),(1662,12765570287955625025562),(1663,11363577185613537116185),(1665,1121510669915029640),(1666,7859159753297432559769),(1667,37782916801080430097506354),(1669,67706930276891641863372936),(1670,11946778787),(1671,140754199847065),(1672,8377100688286760867958216534483026),(1673,8523265057948307865764),(1674,116556621914203),(1675,93696436785893249061896230),(1676,12544920927262277804052),(1677,1062978719843836079),(1678,115463853326510728799469615),(1679,37783396461460141648576565),(1680,12544200351321898524692),(1681,4464494904794943995929),(1682,1720444883153936415),(1683,7121298999197572677802),(1684,9334921800491271078058),(1685,4464580494080934035506),(1686,309512516130751096919064748057),(1687,1616823056242982950),(1688,4612231013362437890104),(1690,11437553313642615029791),(1691,123709018349721),(1692,1751970081485447198),(1693,114857398609779788940050557),(1694,217894373905068582172509765640),(1696,13355938164705535516714),(1697,115457101678586854822494238),(1698,96718677547956825762471984),(1699,628945780359091657592909742250),(1700,115759333264081156944863273),(1701,70729171052474814881349786),(1702,9372022455321329320094),(1703,1693419986049638456),(1704,130306893586637),(1706,1148544913740472486),(1707,14020088499304699224117),(1708,123708548587673),(1709,12544348970109601751060),(1710,1144028117692047542),(1711,1711436583985127484),(1712,1139513522209980564),(1713,15533023303458694168679),(1714,314474552489432264189546004505),(1715,77379554449550519205027992),(1716,9445602264932588757152),(1717,210015244001311),(1718,210015244501039),(1720,114856439230457069416792156),(1721,1053939631262097570),(1722,1711436583582212125),(1723,14094825751614325399628),(1724,10330613577174810533913),(1725,9445804952208547782863),(1726,1071986469257216049),(1727,1720444883825385534),(1728,1711436583984963613),(1729,1071983720075288745),(1730,9335124487216131555484),(1731,42207735425443832538644666528216367258),(1732,1062978720179380399),(1733,16711688361),(1734,1040437629345521833),(1735,75262569062031781549850772),(1737,139104060448988),(1738,119860593516741),(1739,130305551278274),(1740,995399983804268701),(1741,9298167940976811221181),(1742,106389051217824416216391709),(1743,11437274093764252966950),(1744,490950638130528284),(1745,14463967798669093511201),(1746,13020602547),(1747,9445795942808658911401),(1748,9335115478366401601705),(1749,139653682085999),(1750,1071985917353828522),(1751,9371999958213174616116),(1752,127008761045161),(1753,140752589652169),(1756,15906611389),(1758,38387859308217061452742711),(1759,12482699315),(1760,1139515171880214698),(1761,140754199961769),(1762,9445804952208547520681),(1763,120960574726297),(1765,124808261599429),(1766,129208119910569),(1767,77378779596215884910428319),(1768,7859231815839272812713),(1769,11806407135271785529389),(1770,126459072594120),(1772,7822248250201748045976),(1773,129207382008003),(1774,1711436584387616797),(1775,1711436585125814331),(1776,1720444883556614191),(1777,574474002033296809050093461670),(1778,1693476617408675961),(1779,1071985919097937995),(1780,11437526296993122934822),(1781,136904768413849),(1782,102763306749625409194270793),(1783,7707630123940124206880991633326124),(1784,1711436583582310429),(1785,1896138600640348281),(1786,8301904132363133493417),(1787,140754468823260),(1788,15436701896),(1789,14093884482799194873911),(1790,38388006945224995862224951),(1791,15503646901),(1792,12986998773583127879712),(1793,11806407135271382786080),(1794,13020446873),(1795,4686036005154961473596),(1796,878300893853974677),(1797,1396146674501853222),(1798,1153061708312879291),(1800,7859218298442515480729),(1801,1396151622572638263),(1802,83571004612693),(1803,7859159751647963676825),(1804,8781713157805590405283),(1805,1139540462862295221),(1806,107214598815896),(1807,1711436585125765173),(1808,75264303087504856045650072),(1809,7859128224800700661913),(1810,1720444883556900943),(1811,4685896368825018261529),(1812,8671010170415783207082),(1813,810737553594581141),(1814,1071985918628880557),(1815,106390158162085375443140688),(1816,9371765728147974070329),(1817,11437553315291949621286),(1818,7121289991998116544671),(1819,1044948926493917320),(1820,7416419876731041923225),(1821,932356736383549611),(1822,1044962122311131302),(1823,1153061708111552687),(1824,140754603040975),(1825,119855156797525),(1826,842274297670394025),(1828,6490846498365386159343272775655476),(1829,2097407),(1830,1135030266232471725),(1831,14093884482799194824759),(1832,1053962723153952922),(1833,102266796671027),(1834,77379960363497330633670832),(1835,8376949635118416150647697652203550),(1836,4686035996358868475963),(1837,864788446912536744),(1838,9371954898027645567028),(1839,1153045214430503071),(1840,105563384913977),(1842,9445795929614049476777),(1843,17181958351),(1844,8781713156156255903913),(1845,8634112153374935605300),(1846,77379554359467530467483801),(1847,1121525512113922216),(1848,15906586827),(1849,1711436585126027349),(1851,120960977641672),(1853,8301953673608906055849),(1854,140203706294465),(1855,14631403723),(1856,13208332681418627276841),(1857,140204444229815),(1858,815249400968618132),(1859,17114603727),(1861,71335294344902343740719266),(1862,986405430141468826),(1863,123709890928812),(1864,99135754568064471581401096),(1865,1148521271623303343),(1866,100066162573461),(1867,1035932929870848162),(1868,1720444883556589615),(1869,1067454278904684692),(1870,9298154414233064259749),(1871,16711950537),(1872,17181958331),(1873,130306423758996),(1874,8744752085973725454484),(1875,129204898644130),(1876,17114603710),(1878,103915929772194),(1879,959366237238042777),(1880,121510733455532),(1881,71335294340409189943607457),(1882,71335294173754012357468323),(1883,32946032777861764011687964),(1884,126455112474729),(1885,819738698890780713),(1886,16980385973),(1887,115457101723629448165965854),(1888,7121285486749557342374),(1889,140204712886459),(1890,1139532216055341243),(1891,112163139592379),(1892,123153825914971),(1893,12080586809),(1894,7859218298442515423265),(1895,846779546430947482),(1896,520004628351200906427196130107838102470712),(1897,7748821399743546596121815091208248),(1898,140754468700341),(1899,6936804533563976655011),(1900,309514329630070912962005499929),(1901,1067482319404376277),(1902,1139547610694721729),(1903,1040432681274720425),(1904,17114800329),(1906,864791194214801465),(1907,136904768413865),(1908,136902688039081),(1909,140204444541112),(1910,16711753921),(1911,589330793883424378461810426024),(1912,9335115477816645787817),(1913,68311430107225745406591139),(1914,846777347407683748),(1915,8707921676260649328809),(1916,140203705983159),(1917,56826302738952798155849876),(1918,123709353722004),(1919,1878069771338784859),(1920,83569393803297),(1921,855784546662473897),(1922,1040435979809628329),(1923,959377234502000793),(1924,140203236270270),(1925,161083554103324),(1926,77380661164111953040507039),(1927,869298094726373530),(1928,9371954865034578108441),(1929,113262516986039),(1930,96718677547956825762471968),(1931,900803496478711893),(1932,98966315147321),(1933,29622077177831479294066738),(1935,140754602803383),(1936,140204712829109),(1937,905326891543994532),(1938,13825851545),(1939,6936804533563641110676),(1940,1139527815861182617),(1941,1144045712696983711),(1942,7527113854721228750996),(1943,14227824723),(1944,126456052408487),(1945,140754468380845),(1946,14631469139),(1947,1013430876196315296),(1948,13208350699117684842537),(1949,13872496535614242856985),(1950,102816283967647),(1951,1040456322788008085),(1952,1040448624059105429),(1953,32946217245302501107204124),(1955,123159530414173),(1958,4686017987458051539006),(1959,14765744335),(1960,93096586134130792160239636),(1961,15705358435),(1962,128658296529007),(1963,1720503715952058430),(1964,7859182273494592667801),(1965,1711491017931202668),(1966,7121289989799294681252),(1967,918840439138066596),(1968,8781505963632006348969),(1969,15347983837390677909554),(1971,1144037463138140328),(1972,8781713152306824356016),(1973,1062978719843868847),(1974,13872816334623797616744),(1976,68311909709049317496742046),(1977,314474552489441271388800622617),(1978,38884462611879762835003384970858709051),(1979,1153045213625188504),(1980,15503679651),(1981,127006680662174),(1982,98964435640381),(1983,105565196886077),(1984,1135019818925662394),(1985,1697985717815205950),(1986,123153423212629),(1987,102265185853589),(1988,1139541561568665773),(1989,7121267470700773654676),(1990,986394983572717723),(1991,38388006900182400773840949),(1992,17114710241),(1993,6936791021115222990996),(1994,959373385405841557),(1995,990909029030469794),(1996,100616992211102),(1997,16711688375),(1998,100067638714425),(1999,13020446869),(2002,100063678767145),(2004,11584848046354197815322),(2005,990912328102264988),(2006,100065759666233),(2008,14094370921041806483550),(2009,11585118260682169860122),(2010,1693419987324641335),(2011,990912327565402274),(2012,918837140468826260),(2014,139104932602009),(2017,1144028117624897718),(2018,7121289989799294681236),(2019,855786745685713044),(2020,15638175941),(2021,1711473424000327772),(2023,70729097265500169176367258),(2024,824258248953856148),(2025,995395035397914781),(2026,8560194574343392796825),(2027,4464575970687882510377),(2029,77378373745328265700458671),(2030,7416419876181554569379),(2031,129208120000699),(2032,8707921672961711890605),(2033,98964167139383),(2034,8486457146986680074329),(2035,9187347846801680384148),(2038,105565600006207),(2040,15168102581),(2042,140754603040999),(2043,140204444229807),(2044,8633941019887630368831),(2045,945855711513664509613915856992),(2047,1697985717815205982),(2048,1117015867118518361),(2049,1720480623255085150),(2050,70730646521753393223680056),(2051,113262651121822),(2052,136902688120985),(2053,1058459173740961950),(2055,8781713157804248031390),(2056,8781708649257691013290),(2057,1013430875927879839),(2060,15503630499),(2061,574474001110883039772300050585),(2062,8597029514596345782420),(2063,864793395117137981),(2066,8781713156154645323952),(2067,136902687924377),(2068,1720475121737383995),(2069,1720477324451766382),(2070,1720514708115996782),(2071,819738703185780789),(2072,1062978719843958959),(2073,124830224987370437984903262),(2074,5030513005693503166717893411012756),(2076,7822284278442500808763),(2077,633893007081312119729128022171),(2078,120960574529689),(2079,9445872506752915439803),(2080,93698835407597418945372210),(2081,8486367067297953923135),(2083,13020446875),(2084,115461049885357062149365854),(2085,7379562422875380580415),(2086,7010587004609114611861),(2087,1058463023441027221),(2088,1058466873006899381),(2089,113811936993429),(2092,8523251547150365376687),(2093,58337681405931764137009301),(2094,128657558823071),(2095,9371810764144247578657),(2096,8634085149369223168093),(2097,105565331120191),(2098,959372836052836505),(2100,15168135349),(2101,115461049885357061880930398),(2102,1693437030895910965),(2106,13872816333525359730792),(2107,71938096822548198619160739),(2109,108205576227017358930927714),(2110,115461049714214774791528542),(2111,1711491017931202620),(2112,116561655308377),(2114,1008922878186299481),(2115,140204444131497),(2117,1720480622986649694),(2118,1697962624849797214),(2119,519972560685168442112456595208799173066796),(2120,2877980332815964012574),(2122,15533167432941628760168),(2123,7121298999747462635680),(2124,116561655562329),(2126,9445602263834016735392),(2129,4612231011163079114812),(2130,7527140881267734954138),(2131,314469112544483328403635109920),(2132,13490208921),(2133,15772115127),(2134,1724984222882439260),(2139,17114685665),(2144,1711436584051974189),(2145,1053962722818310296),(2146,7822284278447064383545),(2147,873797844385079445),(2148,1153045214363222176),(2150,8154447278860722446425),(2153,4827755765672994872631162500858019),(2154,693273021504043199034315448328),(2155,9445881513400602321072),(2157,16711614633),(2158,120410818838682),(2159,15385080012813586153546),(2160,16711606441),(2161,918840439406518426),(2162,11544002637),(2163,1013430326977274009),(2164,810731503931039785),(2165,11585118262331840045098),(2172,756688308402659385),(2177,11476992165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb341b68bb91001 0x9b469a4bb984da 0x28fc6ba4c91859a 0x35ac0954ca78dc6) (w 0x32d671e82c28257 0x3c3266dc4b50871 0x4540054d018266 0x4540044d09a08e)) (q (w 0x16ac6de41159a12 0x1b9c50d8a349a13 0x1cdc3488e0c9a67 0x139e27386c69a7f) (w 0x102409c82650055 0x354e3a689ff0816 0x35be46782d51165 0x25c46b78f9b11fd))) (q (q (w 0x249c46788b305da 0x35be46788b305ce 0x233c49382cf18ed 0x1d246114d919ade) (w 0x35ba6c8cd911ade 0x25c416b88ff0116 0x25826b7c8cf1b22 0x15844b04d91946a)) (q (w 0x36de33189b69b6b 0x19fc4b74dbb92de 0x113c2288a409b93 0xdcc1fe81f29483) (w 0x249c86381730552 0x1b244b882d31f3a 0x9744df81cb0db6 0xe40cc81931b62)))) (q (q (q (w 0xb14311865f13e6 0x290445941f391fe 0x13ca6ebc6231b63 0x5bc6894e0d8962) (w 0x274e13b89d29c1f 0x255c79a856700ae 0x2524510896f0cc6 0x23fc64481e91c8f)) (q (w 0x14cc17586e710ea 0x66464e4e639166 0x39d622784510122 0x2f8c73ccca11225) (w 0x21d44398e47135a 0x46478489750dce 0x2f8e16c89490a4e 0x12c443a85551c8d))) (q (q (w 0x1d3426684f30dce 0xe412f86c90d96 0x398c4938be313e6 0x115432f8451089e) (w 0x22cc16c89490a4e 0x1b225f1cc8911fe 0x391e4f9803904be 0x40aa731c3cd1e11)) (q (w 0x1b246e78a190cf2 0x3a3c373826510e6 0x25d45f1853305b2 0x176404488b31cc6) (w 0x17742778e7511fe 0x391c09984491272 0x319c32f874d08a2 0x35ec7234be38e9a))))) (q (q (q (q (w 0x3a3a633c74d13e6 0x22c5894d7b84ca 0x1d24309862b12ea 0x332437886f30e5e) (w 0xa723c9711993 0x1cbc58f4e898ace 0x239c33c8dab1b3e 0xc344938b7b20f6)) (q (w 0xc4c18a83011086 0x1f6c4b68f53012a 0x210e4b88e47108e 0x1bb428d8fc90a31) (w 0x25d4026872f1e6a 0xa645898cd100a6 0x3dfc5bd88e70a9e 0xc4c18a8301061a))) (q (q (w 0x210c5348e47058a 0x210e4b8896d12de 0x249c47f90630d59 0x33467708974963f) (w 0xc3442188e7163e 0x23fc72381810626 0x210e467897112da 0x210c18ac3151991)) (q (w 0x30ba421c6df0116 0x25c4214c2f8e92 0x184c6d38eb89993 0x208c3cd809c9b3f) (w 0x184008850b0f37 0x362c4738d6f119e 0x334c49c909914d6 0x3cd442188b305f6)))) (q (q (q (w 0x252402c89570ace 0x310c2c8851899a7 0x3b84398856318b6 0x280667788431402) (w 0x1bb43098d2f1895 0x1d244b7854f0302 0x35bc67788ff12da 0x28044ba8d8b119e)) (q (w 0x334e6698a0194d6 0x362c27880191a05 0x356c28790990852 0x334c2a787851036) (w 0x159c53588e700c2 0x252402c89571e6a 0x3d4c42188b31402 0x6430f8be28033))) (q (q (w 0x10a639784168033 0x3ae44004a0194e6 0x1b044ba4cd39ade 0x22ca681cee11dd2) (w 0x25240308d2fa04e 0x9bc1918a0f1a06 0x1b02507c56106ba 0x2df4379897505fe)) (q (w 0x22cc2978d2d1292 0xc8c5078939062a 0xb7445942ff8c56 0x255c17fc31505fe) (w 0x362c4934315809a 0x3b9c3604315862a 0x249c17f8957050e 0x18ac18a89751b16)))))) (q (q (q (q (q (w 0x13420b42ff8646 0xbfc14885b9062b 0x2bac2608ac4941f 0x2f9c67c852f10be) (w 0x24e442188b3024a 0x20e43fb86290c3e 0x222c3e883e90632 0x15844b78661142a)) (q (w 0xc8c37b8a0f12ae 0xc6617f88cf06ba 0x25b44218b7d0591 0xfa46b782910646) (w 0xb241488a008593 0xb262dc82ff0632 0xc661648be5124d 0x17402a8c6119ad))) (q (q (w 0x1edc7058d3d0fb6 0x25bc4b686610302 0xb244938f9b11fe 0x233c008861f0c26) (w 0xc6431489390a5e 0x15617f8d6f04de 0x16e402a831512ad 0x105a02ac2ff0522)) (q (w 0x16e402a88b3191a 0xb2449382ff0522 0x1b2443286a680ab 0xbfe39b90d68593) (w 0x25b44898e990b6d 0xc6623586ca862b 0xe44f9823b1282 0x2fc3108b970232)))) (q (q (q (w 0x2444f9446b888e 0x217e6b68dba8983 0x25060458c631165 0x36ea500cdc91b75) (w 0x294c37c84a512fa 0x28f450c87691f96 0x21d4439887f0c16 0x233c4938c9910a6)) (q (w 0x187c4b84a0f9ade 0x25d473a8623141e 0xe7c11083d9079e 0x283e2288acb193e) (w 0x41c06ec0dd1b75 0x294c38d809f093e 0x201450c879908be 0x299443d887310fa))) (q (q (w 0x233c299801110a6 0x187c31188b312e2 0x39d404582c50c26 0x67401c82c30442) (w 0xe4c2288c990122 0x372083ca0f089e 0x27c3e1849f0986 0x201450c879908be)) (q (w 0x299443d887310fa 0x233c299801110a6 0x187c31188b312e2 0x39d404582c50c26) (w 0x67401c82c30442 0x113c1c984511932 0x3760488107141e 0x283c06e872712e9))))) (q (q (q (q (w 0x19844b740dd8982 0x20040708abe820f 0x67630d836d00ba 0x22cc48b813b021d) (w 0x2fc45a388af0cfe 0x286443d880504be 0x13063a686e510e6 0x40b408785d10aa1)) (q (w 0x16cc2278957091e 0x23fc52984c10e2a 0x188449c88cf01ba 0x2864389825f006e) (w 0x35bc30986e510e6 0x1a54277874d0c46 0x17c4a444c18cbe 0x14cc00885190142))) (q (q (w 0x46c2e888b31d2a 0xe146a9840d060a 0x34c5dc802b11ce 0x1a5427784c11b76) (w 0x23fc083865f0e9a 0x188449c88cf01ba 0x29a412f82210066 0x1b9443e879910ea)) (q (w 0xe163118d6f0c26 0x13062d78dc9168d 0x1b740f385f11f19 0x130e13f8b2d068a) (w 0x20044ab834f1226 0x15dc65988e70b56 0x13046dd8bb9171a 0x41c1c289610a5a)))) (q (q (q (w 0x188449c80dd11fe 0x29a451e8a5b0442 0x35bc30986e510ea 0x4e47d543858c46) (w 0x123c20684c30ba2 0x13bc227895713fe 0x239c3a686950b6a 0xee464889610e36)) (q (w 0x28644d68385177e 0x23fc32f86e510e6 0x188c6b7861301ba 0x3c244ba825f006e) (w 0x36ec6598912870b 0x294c38d81070b62 0xd8431b8ebe8983 0x244c13a8d351b76))) (q (q (w 0x296c50c89ad14a6 0xf2c4ba86e510e6 0x8841c2839f077e 0x37447f85fb020e) (w 0xe163118d6f0c26 0x9d41cf87d90dc9 0x35bc06e88ff1226 0x6c21e5c6130c46)) (q (w 0xf2e1c283cb0782 0x130e0838bbf10bd 0x25ba2e8cf0912e9 0xedc38c86958d02) (w 0x103436285dc8f87 0x36ec2b68801069e 0x25843a681330f86 0x3c244ba85ab0b66))))))) (q (q (q (q (q (q (w 0x286406e88ff020e 0x188c6b786e510e6 0x4044ab83cb0c26 0x1b161c284510072) (w 0x106426386351831 0x200406c85490a8e 0x2d1c50084198ada 0x21d440881071ada)) (q (w 0x35bc37288731432 0x4044ab86130c46 0x1b141c284510072 0x25822e8c3cb0ba2) (w 0x12ec4d890cd171a 0x3bcc01584e508fa 0xe47bd8f8d0be6 0x26941a280c92206))) (q (q (w 0x2ee4473837304fe 0x198c33f89b701a6 0x2fc41dc891312de 0x296c0838b470e36) (w 0x11941e5887514d2 0x1344ba87c30cbe 0x1b944398a190ba2 0x18843118d6f070a)) (q (w 0xee606e88ff0c26 0x26921c2c3850361 0xd8431b447d8192 0x11f448983b104ea) (w 0x1344ba8bb911ce 0x102c044831c8c6b 0x1d3409982bb08fa 0x16bc33f8961205a)))) (q (q (q (w 0xe1408086351b76 0x29a452d86df020e 0x25d43e183cb10ea 0x21cc50c85d1009a) (w 0x184c3118d6f0dca 0x25bc1dc80dd11fe 0x3e3422881988577 0x12c42ab4199889e)) (q (w 0x3b1c20184ed099a 0x113c0cc89c1068e 0x197c15d8c6713e6 0x6641df81b08333) (w 0x26b468e84c08333 0x21cc51e8a19063b 0x233c6b7885310ea 0x244c13a83b112c2))) (q (q (w 0xc721c2c0dd11fe 0x1b9c43a8873147a 0x244c13a83b112c2 0x36c218ec0dd11fe) (w 0x37447f831d05b2 0x25d449c89610a5a 0x11440f943b9809a 0x226452d86e71bca)) (q (w 0x24e429683850772 0x25d40cc844f0892 0x319c4b080dd009a 0x38ba0ccc65f0576) (w 0x27947ac84d9210a 0xb6413388b30d96 0x32844b0865f1ade 0x20f46d286ff069e))))) (q (q (q (q (w 0x227422787dd147a 0x2fc44738899112e 0x15844f985ab0e76 0x319c4b0819912ae) (w 0x37447f865f0576 0xee62968c9883e7 0x419449c88fb1291 0x64c45988e71c72)) (q (w 0xb146b782d9059a 0x38bc41d8a5b0dce 0x23fc12f86cb09b2 0x16ac2b083e901ba) (w 0x7cc489819912ae 0xee437b839512ea 0x197c15d8c6712c2 0x130a0c9c1b113e6))) (q (q (w 0x286441e8b8d192e 0x1584439887d14b6 0xc4a441998b56 0x38bc25788391322) (w 0x1b2c0de84d909e6 0xb3413388b311ce 0x6643738d6f05b2 0x37447f865f0ac2)) (q (w 0x16e40c980350576 0x12c42a841f38772 0x1b2c0de84cd09e6 0x35bc16c82671166) (w 0xaec06e88ff0cbe 0x27021cac193006a 0xf040648347089e 0x286437f831d069e)))) (q (q (q (w 0x1b9c43a8873147a 0xee42dc8193072a 0x154a1cac1f312ae 0x323c2a843cb8192) (w 0xf2c2248939070a 0x7cc4ab83950ab6 0x7ce2dc81930cbe 0x64c0f98e6312e9)) (q (w 0x7cc5f1896083e7 0xaec5f141f38576 0xe1604488b28577 0xb646eb43958a66) (w 0x37447f86e71ade 0x100e5e388e68797 0xe7c1db847d1b76 0x1c5c38c89130b5e))) (q (q (w 0x28f450c89571346 0x41c43a88730332 0x37447f83cb0202 0x1a444ba86790326) (w 0x66615d896103e6 0x25840cc85310709 0x275a0c9c1930576 0x8a46dd41998d22)) (q (w 0x29b430583f70e32 0x244c0cc897520c6 0xb4c0838bb5024a 0x21f441e88731432) (w 0x249c559887f0ed2 0x23fc0c983b90202 0x6220ccc38501ba 0xb4c7e5831d0ac2)))))) (q (q (q (q (q (w 0x286443a8a3d0b72 0x249c1dc8ab310e6 0x7ce06e88ff0326 0x239c13f8e930361) (w 0x7cc0cc834f064a 0x21d451e85610dfe 0x37447f83b91566 0x1344ab8193124e)) (q (w 0x36ec1198de88333 0x2efc305871914a6 0x26b40cc897520c6 0xee455988731432) (w 0x37447f82d3020e 0x117a0ccc193124e 0x61c6bb861b0356 0x2b9c3ab87b3102a))) (q (q (w 0xfdc6f482771932 0x41c6dd8d6b1a6a 0x294c0cc82d30bf6 0x26b443d880520c6) (w 0x2acc43f876910e6 0x37447f8193124e 0x37483187190d2a 0xe540d841878326)) (q (w 0x7ce87389568357 0x6ae11081ab1931 0x14cc4a490e71165 0x112447389390a4e) (w 0x16d46b5895714ba 0xb4c08381ab1b76 0x1fc4529819912c2 0x374831892711fe)))) (q (q (q (w 0x1da46e941ab8326 0x6ac559818710fe 0x418c49388ff05a6 0x36c20c3c19301ba) (w 0x184c55981ab8a66 0x249c06e88ff1f6a 0x296c13bcc990326 0x9da0c3c1871132)) (q (w 0x23fc16981870c16 0x64c49380dd20c6 0x227c07087fa830f 0x64e1b487191c0e) (w 0x25d43488f9112c1 0x1cc20c3c199030e 0x6660c389710c3e 0x239c50483a1124d))) (q (q (w 0x187c06e88ff00aa 0x9de162818712e2 0x22ca15dc72f0d45 0x239c7758aa504ee) (w 0x258415d891300aa 0x13439789570332 0x6660c389710c3e 0x25c213bc09711cd)) (q (w 0x7a215dc18714e6 0x255c2278f791f1a 0x105c6a489131bf6 0x1bcc467830d11ce) (w 0x249c47f861f137e 0x6644ba80dd0e92 0x25c415d874712c2 0x25c18b431d830e))))) (q (q (q (q (w 0x37418e86f30c4a 0x25c430f82bb0e92 0x2b7c13b431d830e 0x15846fd8897147a) (w 0x249c4b0831d12ae 0x25d415d87490e8e 0x25c406e88ff0332 0x29244f540dd830e)) (q (w 0x3fdc130418784da 0x98627482fe8333 0xce213bce8f19c9 0xa4c032896f0f1e) (w 0x356c69580e3007e 0x3d4c4ab8d5f09ea 0x1b8c43a8a3d1442 0x24e429380dd02ee))) (q (q (w 0xa4e04a90c9007f 0x92448982f92051 0xb24364810f0cf2 0xc4149802904ca) (w 0x286401f804d12ea 0x5dc29386e310e6 0x37432f884d1272 0x4ec04a874d0dbe)) (q (w 0x36ec6b78418807f 0x19e408484c71716 0x1c6c6b68cfd0a8a 0x41c50c87fd0e2e) (w 0x3a3a087c4f50ace 0x35bc400429399ee 0xf346808a4d069e 0x99409d89ef0072)))) (q (q (q (w 0x34dc274855b04ee 0x339442680dd02ee 0xaee01f89490e9a 0xb241a782490819) (w 0x35bc31888010d92 0x3740bb86df0cbe 0x23fc7f1880085ff 0x39b461f834f13fe)) (q (w 0x5dc15d82ff149a 0xa4132855b09d2 0x213413b8ce51a6e 0x37409d803f1292) (w 0x156c400403f8e9a 0xedc1b68dba84ef 0xbdc18188ff11ce 0x156c37f834f0812))) (q (q (w 0x16cc2da87190baa 0x2d1c4ab8a3d1432 0x19e4018887510e6 0x367c7b486d10dca) (w 0x1b7c06e81070cbe 0xaee13389750e9a 0x2f1217fc0dd12d9 0x2be44b7431d8ada)) (q (w 0x2d0c19cc87b1096 0x13c449c8177070b 0x22cc17f80dd0576 0x36ea15dc975007e) (w 0x3a6438c856d076a 0x212c50c86ff198a 0x21d443d8873147a 0x255c49c85330dc6)))))))) (q (q (q (q (q (q (q (w 0x1b4433c80310c5a 0x13bc4898d9f1ed2 0x239c1a789ff06e6 0xaec16282e50812) (w 0x3747a981070cbe 0x22cc3a686df05fe 0xaee1338975007e 0x3742998f830dc5)) (q (w 0xe7c4ba803f1166 0xf2e2788e64872b 0xf2c49c89690729 0xbfc32f82670576) (w 0xbbc6a942bb8e9a 0x23fc6dd819d11ce 0x2d1c38c8b17021a 0x13bc33c82210492))) (q (q (w 0x197c36886c90592 0x21f43cc874d020e 0xbfc4398a19198a 0x212c06e8f5312ea) (w 0x22cc29986e510f6 0x4044db419d807e 0x13a4015803901a6 0x1b1a1cac20709de)) (q (w 0x6dc0bf83951606 0x934132825f1302 0x11540088631033a 0x1d3436f81070cbe) (w 0x1d94467803f1166 0x3d4c4ba82ff198a 0x35bc372887b1096 0x36ca0cec0dd1d72)))) (q (q (q (w 0x13ac4ab43959d1e 0x34c015805f1ab6 0x25ba02fc3951292 0xbfc0838dbb1e72) (w 0x19e401886c6879b 0x16d438c841992ae 0x11f636f865f021a 0x11f45a3810f0831)) (q (w 0x2524295805f079a 0x1d3436f865f072a 0x2884467803f1166 0x21cc50c8cc510ea) (w 0x212c7a9897505fe 0x3ae46b786e510f6 0x67449c84f101ba 0x32c41dd410f8576))) (q (q (w 0x11f40bf83cd0ada 0x1c643038b1712ae 0x1b4433c8031168e 0x13c4087826519ee) (w 0x2864662819d1272 0x21ec4398a3d1096 0x35bc75c86e510ea 0x197c4ba82bb119e)) (q (w 0xfa417f80dd1ea6 0xf2a087c74d0dbe 0x34020cec74d04ce 0x98401c81331a76) (w 0x3ada15dc9ef0e9a 0x20641e488ff04ea 0x159c27a805f15c2 0xe544a4852b1abe))))) (q (q (q (q (w 0x288451e82bb04ca 0x6746b786e510ea 0x41c32f84f11b3e 0x1d341f480dd1ea6) (w 0x1344ab803f1166 0xf2447f405f821e 0x35bc00881b70302 0x1d341268267119e)) (q (w 0x1b8c43d8765021e 0xfc45989390a66 0xaee17f805f12d2 0xd3c37f855b0bb1) (w 0x98401c81331a02 0x1b8c43a8a3d0576 0x17c49c89690a66 0xbfc32f810f13de))) (q (q (w 0xfe01f88b30e9a 0x17e6f289e51f39 0x2b3c4ba833905fd 0x22cc7838f18821f) (w 0x1b8c58d85311292 0xfc4b0810f0dca 0xfc045886c821f 0x30fc7818aca84c3)) (q (w 0x22c83688e7088a 0x3740878eb904c2 0xd24220904684c3 0x3ab450583b11226) (w 0x29d4512907702f6 0xcc5d5854f03a2 0x279400b830f006e 0x379402f81530cfa)))) (q (q (q (w 0x25d401f826111fe 0x36ac75c82670c26 0x17e56780dd021e 0x23fc5e38d1d1b6d) (w 0x22c4738f9d0a9e 0x37475c810713ca 0x38944d68875147a 0x21cc50c8ba30b62)) (q (w 0xbfc087896f00be 0xfc4b08acf12ea 0x1df42bb8812821f 0x2982130c1071b76) (w 0x22cc43682610462 0x2e8c6bf85b1021e 0x212c50c883d1c4a 0x17c43d887310fa))) (q (q (w 0x1154567897512de 0x17e01f896105fe 0x21ec4258af905fd 0x25d44b7852d0dc6) (w 0x25a401f89611272 0x2ce2087c2ff00be 0xfc4b089390a5a 0x3d4c17f805f12d2)) (q (w 0x714087403f81ba 0x210a01fc03f0cf2 0x1d240cc405f81ba 0x66600c8960821f) (w 0x6601f801912e1 0x11940e2cb530ac5 0x16ac4ab8c230dda 0x25c456789750e92)))))) (q (q (q (q (q (w 0xfc4b88199007e 0x255c2d581988463 0x2b3c4ba823100b2 0x66601f897101ba) (w 0x210c5d189cb0e39 0xbfc00c896112de 0x255c27a85670332 0xfc4b880dd00b2)) (q (w 0x25d2118c8e71292 0xfc4b88231021e 0xfc7768970821f 0x159c7a989d88463) (w 0x37402c895709ea 0x25844a48521060e 0x43c11889390032 0x3762130c03f12e2))) (q (q (w 0x6140da88ff02ca 0x3a440908dbb02fe 0x200c41c8847023a 0x4413087950f72) (w 0x201c30988cf1ade 0x25bc66488b31412 0x258411889390a42 0x255c08783070032)) (q (w 0x374083894900b2 0xfc4b8874905fe 0x2d4c4b840198332 0x13f466b410f807e) (w 0x29a440c8c5f1776 0x255c70587b70fb6 0x22cc2b1801108ca 0x60413686ed1846)))) (q (q (q (w 0x233c6b78b7b11fe 0x3d4c0838d8b141a 0x643a482ff01ba 0x43c473803f12e2) (w 0x9a00cc2311272 0x233a013c28f011a 0xbfc06e8f531d02 0x115401388ff1092)) (q (w 0x250201fc0dd00b2 0x35bc04588b30a5e 0x249c4b090e1119e 0x226401f87970032) (w 0x4763d38a6e821f 0x32744c381610689 0x244c5ab84211b96 0x2a2415e82bf082e))) (q (q (w 0x1bdc026801921c2 0x16423286f3023a 0x374c847417f81ba 0xfc38c87f90d0a) (w 0xb140bf88ff20c6 0x115408384650de6 0x249c17f810f1c4a 0x258402689750032)) (q (w 0x5fe06e8059023a 0x1c6444586851bdd 0x41c831803f20fa 0x249c026897505fe) (w 0x47408789610032 0x5fc28a8eb103ea 0x158a01fc0dd00b2 0x43e3798a890602))))) (q (q (q (q (w 0x66618082f50ac5 0x3e52118c08b0ac5 0x2d5c2e68261884a 0x1e5c3fc8c9b1226) (w 0x49429780110142 0x1bc4118808b1166 0x14c01f810f0332 0x146c4678d6f1d62)) (q (w 0x25840bf87e90a2a 0x13402c8975023a 0xfe00c892701ba 0x22cc092852f12b9) (w 0x258404585ab0ac2 0x1d1c4678d6f12ea 0x249c538828f0e5e 0x28601f89570032))) (q (q (w 0x1842b385290ec5 0x249c45985631292 0x239c01f89570032 0x2df2087c08b0142) (w 0x16ac4ba811d827e 0x244c447883d0b92 0x494297805515be 0x255c00c89270ac2)) (q (w 0x15605088e7007e 0x28627784b50ba9 0x372c37882bd0db9 0x1544b087470142) (w 0x22c22a810f1166 0x43e3978ea080ab 0x4fe00c80dd1625 0x25d408789e31225)))) (q (q (q (w 0x249c17f8f53027e 0x2dec02a88ff0032 0x4fe46780dd08aa 0x5fe28c8c5b0a29) (w 0x1bfa0ccc0dd0ab6 0x23fc00c906313f2 0x4fe147813e8463 0x2524445819915bd)) (q (w 0x3747a981870f12 0x6449383651166 0x61e47f88e704da 0x1abc118872f12e9) (w 0x61c27a89490332 0x4fc473836504da 0x23fc02f88b305a2 0x249c01f895700aa))) (q (q (w 0x267a01fc4550032 0x1b5c68b8cc51a6a 0x15627e84fb05a6 0x17242d48bfb15cd) (w 0x3a8209fc6d7024a 0x6664b081878e6a 0x14cc02a8975027e 0x21cc4d681071166)) (q (w 0xda4104887d107a 0x28f47e582d31002 0x3ed443d884b10ea 0x11540bb8019124e) (w 0x3d4c17f803f12e2 0xfac7eb405581ba 0xc2415688cf02ca 0xb4c17f8d0500ee))))))) (q (q (q (q (q (q (w 0x5dc7da887b0eca 0xfc4b8845501ba 0x249c1b288e7069e 0x13d44a480550032) (w 0x28f47e5827f0dae 0xd944738fb510ea 0x3740bb82d31002 0x249c01f897108aa)) (q (w 0x2aac4b740558032 0x1544ab804d12ea 0xbfc7da88731432 0x25c40bb8019124e) (w 0x15622a80dd007e 0x22c45982eb0709 0x5dc00c892705fe 0x115406e803f12e2))) (q (q (w 0x310209fc04d12ea 0x6415dc92705d6 0x341215ec03f12e2 0x2e8c4b7430785e6) (w 0xce617f89e712ea 0x3be46dd85b512e9 0x181433c82330992 0x286448983390c12)) (q (w 0x21cc1b483571096 0xaf4372880110f6 0x15447f813f12ae 0x249c17f8f53020e) (w 0xfc4b881770032 0x401202ac45501ba 0x25c422a80dd02ee 0xebc6dd413f807e)))) (q (q (q (w 0x15b429c8d6d0e36 0xce600c8927020e 0xce4035c06b12ad 0x3d4c4f38975198a) (w 0x212c02a855b05fe 0x1b944398a1910f6 0xfc4b88177057a 0xc5219cc45501ba)) (q (w 0x41241d385c112fa 0x21d451e8cc51da6 0x21ec42588731432 0x21fc3b48f5305fe) (w 0x115406e81770dca 0x64493803f12e2 0x19e43bd43159226 0x17542a68dbb09b2))) (q (q (w 0x1cd41cf83a3074a 0x14f429f8961065a 0x255c2b685390ac2 0x244c18a8975009a) (w 0x21d443987e70672 0x249c08382bd0dca 0xfc4b881770032 0x156c36b845501ba)) (q (w 0x26da18ac0550df2 0x34d468e860b1ba6 0x3d4c0839063198a 0x212c16986d705fe) (w 0x21cc4d68a1910f6 0x23fc7da887f0ed2 0x25c422a80dd02ee 0xce600c8927007e))))) (q (q (q (q (w 0x25841c2c7351c95 0x1344ab85610747 0x15418a833912ea 0xc561d7897c80ab) (w 0x36ec30482330c09 0x33e42d184db0b5a 0x158417f8f53020e 0x21f441e887b1096)) (q (w 0x3740bb852d0dc6 0x249c01f897108aa 0x12d46e542338032 0x371c4c886dd0673) (w 0x22cc0018949074b 0x28f437f83690466 0xc94135887511ce 0x14b42b08d2b0dc6))) (q (q (w 0x5dc00c89271ea6 0x115406e803f12e2 0xe8c026895700aa 0x41ac15e813e80ab) (w 0x1bfc2b685770b6e 0x28f40838dbb06d2 0x21ec4258cc510ea 0x115406e81771ea6)) (q (w 0x25d44398a19167a 0x249c01f897100aa 0x3d5a09fc2ff0032 0x21cc50c813f075e) (w 0x5dc00c89270dc6 0x115406e803f12e2 0x7ca119c05512ea 0x2f8438d88e70b6a)))) (q (q (q (w 0x296c09f8a19075e 0x25d400c892710e6 0x22cc296896100aa 0x8cc29389490a66) (w 0x23fa02ac03f12e2 0x1543728fb5057a 0x115401f897102ee 0xfe00c892701ba)) (q (w 0x74c6858e8f1b8d 0x384400b80771d5e 0x18b402ac8b311ce 0xb146b782eb05be) (w 0x249c01f89390dca 0x74c77e413f8032 0x1a9a0f9c0770612 0x1a47ea823389ae))) (q (q (w 0x4dc853802b20c6 0xbfc06e8bd70236 0x13c43898019124e 0x1a601f8939002e) (w 0x381c0c981830fc5 0x23fc8318b1f1612 0x249c17f8f53020e 0x25bc33180dd1eaa)) (q (w 0x4de00c8f7f11ce 0xac0c682631c71 0xbf4034807502fa 0x10dc0f98f7f026e) (w 0x6400b846f0866 0x13c42dc896f0a02 0x5aa034c03f1272 0xa6414f87b104e2)))))) (q (q (q (q (q (w 0x64c3e880990eea 0x220c1cbe1214e 0xd344ad80ef0f0e 0x30441428c9d068a) (w 0x1b2c12482430306 0x244222803904ba 0x197c4738f7f026e 0x6449382ff020e)) (q (w 0x198c06e8f550a02 0x22cc22085b912de 0xfc49c84f100d2 0x3c0c12486ca826f) (w 0x244222803904ba 0x351c489418389e2 0xfcc6048243069e 0x88412e82530d96))) (q (q (w 0x3ae430987130cbe 0x2aac44f87690c2e 0x64c3ab87c911fe 0x3747aa86e120c6) (w 0x25bc3318019124e 0x369467682ff020e 0xfc49c84f10882 0xfdc747895083e7)) (q (w 0x3cac365824d04c6 0x2aac44f876903e6 0x4dc0c188ff20c6 0xfc49c865f09e2) (w 0x184c3898019124e 0x25bc30b80dd1d72 0x239a09bc6e105fe 0x94c71c8d450612)))) (q (q (q (w 0x197c110825d0472 0xfc49c8019124e 0xfdc76688e68307 0x60c164824d1a8a) (w 0x227c3ab87690f92 0x23fc8318aab0326 0xbfc06e81070cbe 0x64493803f1272)) (q (w 0x21b404586630e26 0x6437b81370e9e 0x3ae430987130dbe 0xbfc7aa896f0c2e) (w 0x4de09f86e101ba 0xb1417582df00a9 0x184c75c81370dce 0xfc49c80dd027e))) (q (q (w 0x20a02ac019124e 0x26d4278846f083a 0xb7c47f88e7002e 0x6449382c505a6) (w 0x23fa09bc03f1272 0x3747a9808b1f1e 0x644938b0d1166 0x277c47380551292)) (q (w 0x644938b0d1166 0x15401f89391292 0x4fe2818ab080ab 0x1520c1cd6f07b5) (w 0x24e406e81830c5a 0x1a43244055807e 0x15b42eb8957145a 0x37c437f89490ab6))))) (q (q (q (q (w 0x37bc4b084f106d2 0x2cf443a8a3d1746 0x198c02a88731432 0x249c08382ff12de) (w 0x1a601f89390032 0x1efc262814d14c1 0xebc0348ae71b76 0x198c6bf8ba31676)) (q (w 0x3d4c083896f1eaa 0x212c43a885101ba 0x21cc50c8b3d10f6 0xbfc00c892700aa) (w 0x5361d78bbc80d3 0x38940a68ddd1b75 0x2cf443a8a3d020e 0x249c02a88731432))) (q (q (w 0x22ca0c9c2ff0032 0x249c03482eb026e 0x1a60c989610032 0xfe41268b030d95) (w 0x197c1b486ff01c2 0x6449382ff1ea6 0x21ec4258875147a 0x13c402a887f0ed2)) (q (w 0xfc49c819312c2 0x3740348eb91ade 0xfdc33c8d7c81c3 0xf341d78d6b0e32) (w 0x35bc75c80e1198a 0x3d4c32f8069119e 0x6449382ff01ba 0x21cc50c887b1096)))) (q (q (q (w 0x13c402a887f0ed2 0xfc49c819312c2 0x30346c083cc80d3 0x18b46628957119e) (w 0x286403486130062 0x21ec4398a3d1096 0x3747a9805510ea 0x1b7c01f893905fe)) (q (w 0x249a018c019124e 0x1a600c8055996e 0x3d42070c3091051 0x5c685808b00a6) (w 0x5ac0a28e04826f 0x4dc17e88ff1646 0x1f243d780e111ce 0x5c4a482270882))) (q (q (w 0x25844368c930246 0x1da43e880d3003e 0x3740c181a71122 0x1a4373803f1272) (w 0x15b437f888b14b6 0x25d4026836912ae 0x6449386f70062 0x9344a285dc803f)) (q (w 0x7c27887350796 0x296c3b4818300d2 0x15b437f888b1122 0x24e406e865f06d2) (w 0x255c00c8927007e 0x7e0188975009a 0x14ac2ee81311165 0x1cd401f893909e2))))))))) (q (q (q (q (q (q (q (q (w 0x1772034c03112ea 0x1b1c34b80390222 0x1cd42788b690cbe 0x25d401f89390c5a) (w 0x380c66540d38062 0x21fc41e87690b9e 0x21dc37385a910fa 0xfc08382eb024a)) (q (w 0x158400f8019124e 0xc44ba804d12ae 0xe421f80828223 0x18b47ea89b5010e) (w 0x2522098c309002e 0x28f40018fcb12aa 0x4c447f8ab310ea 0x239c08888b30612))) (q (q (w 0x249c01f8939064a 0x34c4b085610032 0xc44ba804d12ae 0x4de2228f248263) (w 0x38e40c5c18b1c09 0x81c427419384ba 0x1cf43c488f10082 0x222c1b282d304da)) (q (w 0x3f5447f41f395be 0x64c18488e703e6 0x148c4598441026e 0x25842b081310a62) (w 0x3d4c083862d01a6 0x24e400c892701ba 0x25d40268957007e 0x169200fc01f0062)))) (q (q (q (w 0x264428b84b501e2 0xd3c13f81371b8e 0x2b7c6698fcb11ce 0xfc49c85b90ac2) (w 0xc44ba804d12ae 0x7c0c18875147a 0x1bdc06e8019124e 0x6cc12686cc81a7)) (q (w 0x23fc58b81810cf2 0x9fc156830702ca 0x197c4008fcb069e 0x35bc46782ff1ea6) (w 0x1d9443a8a3d1d72 0x7c0c1887b1096 0x24e427880dd0032 0x34c4b08735007e))) (q (q (w 0x4c603b803112ea 0x4c40c9c55b0ba9 0x1cd401f893909e2 0xc44ba80d312c2) (w 0x239c0c98ade8263 0x258427887350262 0x25d401f893901a6 0x60c43a8a3d0062)) (q (w 0x37400c8927003e 0x399c034803881a7 0x148c4b0873516e6 0xc44ba80d31292) (w 0x3a24069894880d3 0x1344ab88b300d2 0x60c43a803112ea 0x3f2a034c0dd003e))))) (q (q (q (q (w 0x60c43a8a3d1d42 0x1cd406e8019003e 0x4444b0803112ea 0x13c439a819300d2) (w 0xfc49c811112c2 0x7e034803112ea 0x25d400f85310745 0x24e200fc0690062)) (q (w 0x1cbc018c03f14c6 0x20da034c01f12e2 0x239c2e48a892066 0x25845b885ab024a) (w 0x1644ab85670c52 0x1a44ba80dd0a02 0x7c4b88019124e 0x1b1a069c03f1272))) (q (q (w 0x1d1c2788ab50466 0x197c03480d30223 0x7c4b8862901ba 0x25c2034c03f1272) (w 0x100a018c01f0062 0x5347128dbb1512 0x28f450c8d6d20d6 0x3740838839106e)) (q (w 0x24e400f89710c52 0x6449382ff007e 0x4c6544849281a7 0x4c48318afb20d5) (w 0x1be42b0851912ae 0x37406985c90ab6 0x644938ee112ea 0x18a437982c512c2)))) (q (q (q (w 0xfc49c801f12e2 0x16ac86189568263 0x6449381250262 0xc43a38961012a) (w 0x1a44a48ee112ea 0x7c4b8803f1272 0x224402e80e88307 0x394456f8dbb015e)) (q (w 0xe41b2855b0442 0x2a2404888e70996 0x16bc22289570306 0x110409885b10b56) (w 0xc43a38961024a 0x1a44a48ee112ea 0x18a400c8927020e 0xfc49c801f12e2))) (q (q (w 0x6b4306405d812a 0x1da433c83f90c0a 0x222c44886cb1092 0x146c56f825908c6) (w 0x244715855b0072 0x2a242228cc10996 0x229401283650c52 0x137c0a689a880d3)) (q (w 0x1a143418bf31432 0x2b7c59480d3110a 0x1a44ab85610b56 0x1d1c4678961024a) (w 0x41c32f80311dd2 0xbfc04a80dd1ea6 0x2a2447382dd06ca 0x24e400f89710c52)))))) (q (q (q (q (q (w 0x1a600c8927007e 0x2524292811112c1 0x18a406e865f00d2 0xfc49c801f12e2) (w 0x41aa034c71300ba 0x9b44fe82310b76 0xb4483180dd06ca 0x64493806911fe)) (q (w 0x25c4018874712c2 0xae2018c05d003e 0x25bc6bf88990fba 0x239c52a88cf0302) (w 0x23fc83182d10062 0x6449382ff00d2 0x7c4b8803f1272 0x24e400f897119a2))) (q (q (w 0x17c4594019807e 0x6600f89710032 0x2d5a00fc5f11939 0x159c02b40318bde) (w 0x24cc69688aa807f 0x228202bc93511c2 0x22fc46588c91a5a 0x228c16a88da80bb)) (q (w 0x3874229405f9d76 0x34e1248b6e80d3 0x3a3c2ea84af0a29 0x15b43ba40e98056) (w 0x4462278fde820f 0x9b41d589f91341 0x23fc16788ce8263 0x64e22786be8307)))) (q (q (q (w 0x64a0d6c37d1c41 0x63c5cc41b38c1e 0x89e2b090c083e7 0x8c611f8e5b0d95) (w 0x3192119c95b15d9 0x94e606877d1a72 0x335214fc61b15e5 0x64a15cc36b1956)) (q (w 0xd744f541938bde 0x94c0908c56857b 0x22642d5852f04a2 0x28f46af42519076) (w 0xb466228cbe859f 0x146a17fc28517e9 0xce428d43a399b6 0xc4c37943398a32))) (q (q (w 0xf267ca82a8875f 0x12321e6cf130689 0xfae32b865b09aa 0x14621fcc1331b9d) (w 0xb9c04f440382fa 0x288c230409f824a 0x1d433789c28833 0xfaa210c5190a2a)) (q (w 0x1c221f5c00d0bee 0x3b14637443fa07e 0x16b408f443f887e 0x118651e8d74823f) (w 0x2742231c27d1eb9 0xb5c46c447d8192 0xd5c40044939212 0x130e44a8f948983))))) (q (q (q (q (w 0x132e2198e090a35 0x135e7588c890455 0x15f226cc6231b89 0x4c40c85b90a7e) (w 0x36c4d084a504de 0x2b7c3f383a71522 0x18cc00c44db947a 0x13ae3bc885b0cca)) (q (w 0x2684252826f199e 0x1f9c1d38a9101b6 0x357a279ca3d15be 0x13ee4a48a3d06ba) (w 0x255a281c9a71661 0x13cc49344fb89f6 0xc4c05382988a53 0x29e1ae826f058a))) (q (q (w 0x29c30f874b0de9 0x14a427d805914d2 0x355c4b040a79292 0x29e51e80a71292) (w 0x23fc28e84651421 0x333c14e83b100a6 0x255c3a48bd3040e 0x9bc00c8633124e)) (q (w 0x29c27987e714d2 0x387c2528bc7142a 0x28f41ae86ff0ab6 0xb2c45044fb92c2) (w 0x17e148805f1182 0xa640298cdf1475 0x362c3a38c2300be 0xd741378a6919de)))) (q (q (q (w 0x13cc49384fb014e 0x1a7a053c97500bf 0x35428144f380be 0x13ee2798a3d0dee) (w 0x13ec4af8d5f12a5 0x13cc02f8a3d06ba 0x81c785814a80bf 0x2584661895689f7)) (q (w 0x28f427980d50a07 0x2d9c49340a7814e 0x314c0a48fb289e7 0x28f428145298a7e) (w 0x390c4a44503809a 0xe161c285028a73 0xd0639c8e410681 0xd022a6c0a712e1))) (q (q (w 0x20621a0c7391c7e 0x1f9c137852909f6 0x1bfc2b68e1f094a 0xe62294ca3d06ba) (w 0x5461d983b502a2 0x19a1ccc2e512e1 0x1e443e281511abe 0x17943ad80070f46)) (q (w 0xcc44b6803d0bce 0x7f466788cf1b9a 0x25d45e982e31f3a 0x29c3f3829112e2) (w 0x3942528b59070a 0x29a41ae829d0dfe 0x28f470f80190c66 0x29c1cc826f1032))))))) (q (q (q (q (q (q (w 0x1e534835d16b2 0xcc41da853f0171 0x1d740fe8ccf12ea 0x9bc3c587910f3a) (w 0x387c25283850fce 0x54651e835d0dfe 0x1040a8839900cd 0x2d6405380070a0a)) (q (w 0xa7451e86ff01ca 0x1e534826f06ba 0x40ba0a8c74d05f1 0xb3447e88f51742) (w 0x43aa0fec2e3119e 0x9bc40c83290c76 0x28f470f80a70fce 0x1b3c6dc86a8853b))) (q (q (w 0x1e8217cc4e910ca 0xbe450e43298a7e 0x14a408342f98276 0x81c1ae86ff094a) (w 0x41e0038a3d1c3e 0x2f4c14e85050651 0xb8c548829906b6 0x1f9c534826f15a2)) (q (w 0x81c1ae86ff094a 0xa760038a3d1c3e 0xa6428281070f41 0x206410385b914d2) (w 0x1bfc70f84a509f6 0x9bc0038a3d06ba 0x2eec5e9432986b6 0x81c534826f05ca)))) (q (q (q (w 0xd7437f84a5000e 0x15344598a3d1c3e 0x28f470f80190c66 0x14fc63a87a08733) (w 0xe7c8758a910292 0x13ec40c88cf149a 0x16e43a6813b053a 0x2b9c1cc87e704de)) (q (w 0xd7437f84a5040e 0xece0038a3d1c3e 0xd7437f84a50b79 0x1c51e8e1f040e) (w 0xcc41da80b889f7 0x13ec00081490656 0x4c0d38001820e 0x9bc3ae87a30766))) (q (q (w 0x129400382070fce 0x28f470f835d0dfe 0x7f40a889608173 0xcb4467839f04ce) (w 0x15dc06d835b053a 0xd7413786ff0172 0xfa43f38a69147a 0x199205cc54d0732)) (q (w 0x136a083c2070c76 0x206463a84fb034e 0x2b9c42d8831020e 0x52406d87790eba) (w 0x24b41d390eb1522 0x1c10387e704de 0x387c1ae86ff094a 0x29e51e80a70172))))) (q (q (q (q (w 0x9bc3ae87a30001 0x129400382070fce 0x28f470f835d0dfe 0x36c608832c8003) (w 0x9bc19181a70002 0xd7405c86ff0fce 0xa741944001947a 0xa445f58c150026)) (q (w 0xd7405c86ff14d2 0x25d400080a7147a 0x284c14f4001870a 0x3a3c52f40078a66) (w 0xc0c54940138056 0x2e60f2834a814f 0x36e4b5852312a5 0x3f12083cda51ba1))) (q (q (w 0xb8c67d415184fa 0x10cc28d41fd8002 0x83e1078b82853b 0x145214fca27153d) (w 0xa1476042e38866 0xcb617183928653 0x1dc71181731df9 0xd6e007802a8663)) (q (w 0xe16133830f1c71 0x4cc6808db90bb5 0x67413386970072 0x18b42788b691716) (w 0xe662c88f368727 0x286437e8ae30e31 0xece43a8873147a 0x371226dc379153d)))) (q (q (q (w 0x23c4b844fb8c5a 0xd41e68b5e8a0b 0x120401540358066 0x7b40f280c50176) (w 0x38f457b82a88177 0x9f40ca8f0505e2 0x14a65578a34818b 0x233a2a6c9ef0071)) (q (w 0x4ec2ef457d93ca 0x369403b829c8b53 0x15f67d2857c853b 0x13d42ae85231455) (w 0x16ee14e8f588b5b 0x173e6b68b8d1451 0x17463a183870d75 0x3bea303c3730e45))) (q (q (w 0x9940058009218e 0x181c3bf8409025e 0xc141b98a370786 0x1742303c737009a) (w 0x2fb41c48f0713ca 0x31440f38f8c8ba3 0x111401c83bf0a2e 0x79e13f83730882)) (q (w 0x182615781711c09 0x21cc4d68e7912e9 0x2794307ceb90dca 0x112402688ff0afa) (w 0x9fc23e81e68c4b 0x15320f3c62506e6 0x101a23ec089088a 0x22401c83bf04be)))))) (q (q (q (q (q (w 0x1822203c3050c1e 0x101c09a802b0146 0xc142248441088a 0x11f447f857d13ca) (w 0x5d418288808147 0x3c8c051802913ca 0x28f450b40a3860a 0x269c75c86e510ea)) (q (w 0x79c051834f0892 0x3c1c2be89e50ba2 0x37cc44540a39ab2 0x296c84086e683cf) (w 0x37606e86fb1116 0x25ca203c3731c69 0x153c49388cf05b6 0x156c16dc8e711fe))) (q (q (w 0x14e629c82da88fb 0x42422a6c08f12e5 0x20ec2e741ff83fe 0x198c3308ae68afb) (w 0x437408c822a8b9f 0x1bea2e8c0c91382 0x3ae459246098032 0x1896052851a8c1f)) (q (w 0x12ce82e84b30ba1 0x1e822e8ceb90dc5 0x16fc634463581ce 0xdf428b45bf8c26) (w 0x18ee0b780a68c6f 0xdc17b8c3f1529 0x198e00681748cc3 0x19f646c8cbf1185)))) (q (q (q (w 0x1f3234aca1b1345 0x29fc3878b8504ca 0x1b740ad80aa8d3f 0x87c5c240ab806e) (w 0xc24793415b8e22 0xc1e13e83068d47 0x302353c16f1fa1 0x1a5c77740c18052)) (q (w 0xe9c4ba4697806e 0x1aee1ab883e8d53 0x26e28c80530135 0x24a2362c74714e1) (w 0x258c45a88d11ee6 0x19cc38746df92ee 0xa0e54b82828dc3 0x273a37aca2710f1))) (q (q (w 0xe4415442d585aa 0x9fc69340fb81f6 0x13bc1fc80388df3 0x11ba1fccf6909d2) (w 0x742271c43709c6 0x20a0e7c1cf0426 0x38dc21981cf031a 0x5c17e84e30056)) (q (w 0x12c4196904c8427 0xac685843708de 0x7440e7825b0476 0xbf410980390322) (w 0x1cc0704191802e 0x195a039c0170612 0x3860d28f310d1e 0x1bfa0e7c30f13d9))))) (q (q (q (q (w 0x78c1f5421390d6 0x96e2cd8b850b12 0x16244e280d103c1 0x378a068c59b170a) (w 0x73a05fc0bf032a 0x10cc70241cf80ea 0x2d244b042fd8a36 0x27e008809e865b)) (q (w 0x16921f5c0ef0229 0x7ac6cc86590956 0x5fa271c04d07aa 0x3f24376468f9f92) (w 0x266a0e2c749038a 0x272389cc0d1ada 0x30c204ec2b50f26 0x24bc583471d86c2))) (q (q (w 0x16ac45188db11be 0x25844ba857114aa 0x1bca391c957204e 0x1e9431787230622) (w 0x362c5c843118a02 0x1e944ab472392ea 0x17c44b87230b56 0x25844ba85011226)) (q (w 0x362c845405f8622 0x7744ab89750b56 0x1c8e4b0850100be 0x226440f8ce31a5d) (w 0x7744ab83110e46 0x17e4b0850100be 0x1bdc8048c7b0a71 0x18a44ba850100b2)))) (q (q (q (w 0x28f439f8e208623 0x37ec6fe88970032 0x15c45a989270f76 0x1c8e45985250b56) (w 0x23fc3918eed0a71 0x255c4ba86f70622 0x17c224850100b2 0x494744405f92c2)) (q (w 0x3645e943118b92 0x16ac2a285470932 0x1bec104881109ea 0x28f430486330dfe) (w 0x1c8e2b88975112e 0x1cc628081dd1f95 0x28f4398872312ad 0x422a391c571112e))) (q (q (w 0x1c8e39189750b56 0x31f4163864f11cd 0x28f447f892704ea 0x77439889130eda) (w 0x15c4391895700b2 0x162163c9610a02 0xaf445947238c9e 0x187c44587d117f2)) (q (w 0x1c8c47384171aae 0x774489805912c2 0x193a15ec8ff0a02 0x56432c47238a02) (w 0x1b1c11c84cd033e 0x197c6c58689189e 0x1d2430f86fb0c12 0x67c4fa8f668473)))))))) (q (q (q (q (w 0x19543358c371136 0x17bc6c58689189e 0x1e220cfc7490c3e 0x131c31e878104f2) (w 0x26cc38d8d6d1cae 0x6447f8bbf17e2 0x1ff42a28471033e 0x8e444588851432)) (q (w 0x17c2b885fb0e46 0x255c2d584f5058e 0x67e4b08975057a 0x199444782090dfd) (w 0x11ec2a28ce9101e 0x266c2158809104e 0x14846f68e250a12 0x35b427a893912da))) (q (q (w 0x1c5c7aa8633177e 0x25842b889750b56 0x197c1a78b2e8473 0x182437f8471015e) (w 0x222c2a285470df6 0x8e440d881f0ffa 0x2fc41cf86791226 0x13d42b8871b0e2e)) (q (w 0x8e64b089750b56 0x18cc06c820917a5 0x1bfc2a285470932 0x28f440886fb0c12) (w 0x13d42b88239112e 0x23fc4b089750b56 0x17c15e8957033e 0xf406b80b680bf)))) (w 0x42426383ba816f 0x35e6b685450a8e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,126035128795224718254448664),(2,1801489334609272867),(3,36573843326437971049390105),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(9,1013427027637010588),(12,15704498285),(15,127008828219554),(17,224855228514332),(19,136903493484713),(23,258938084672289295428763177134649706772803397490016277),(24,129208119943351),(26,76773873942032803291283615),(29,13020446739),(31,841837009003611811611706408985),(33,1873531533806469175),(34,15827716289542090039315),(35,64079857656643871738970264),(36,106663500800149),(37,586847658626514359212085313688),(38,2089179),(39,100067571908760),(40,9445804951658791977133),(42,12885893177),(43,36225763251205354675166584226892439608),(44,136904634491092),(45,12483526811),(46,36225763201684126326292529342530912296),(47,9372067508909184622677),(49,102762273731957281459183645),(52,8486430125393009950872),(53,126458602782810),(54,959374485789884569),(55,7859231816388424515733),(56,76472712510875412037148821),(57,554663938610602375907344982169),(61,14832697541),(62,116558635663509),(63,71032730740510171787002023),(64,106663500832921),(65,106664910143641),(66,15503679641),(70,16711491737),(71,2072825),(73,14093884488297558581339),(75,136904701288573),(77,84632924899731577332039705),(78,217896187330714016858897547272),(79,84628386437731245627875353),(80,140752589529285),(81,7416460412427028340857),(83,869297544567791780),(84,13909853954454651879549),(85,8560329705973861499048),(91,1270046982769172501),(92,8670816494189718904986),(93,8670884048183659585691),(95,70126220951334575603638441),(96,1135030266232520877),(98,8560329685081529950377),(99,61662338058802992224895112),(101,309512817329053221160864653332),(102,5192851522472700311601660032172184),(103,1148547663124029642),(104,76472712510875411835805852),(105,16040706239),(106,17114800353),(107,4259913304818913612178836355476897766926925878),(109,9371954912317672464473),(110,579425761673960989393551065144),(111,299612622741500858894458986521),(112,71335294362929936121258146),(116,1153045213960568988),(117,1058448727709327517),(118,2089050),(121,864791196094103609),(122,4464580490232441970761),(123,9445746390017544274072),(125,9335047897981899915421),(127,4543804502870746586786549281783956),(129,92367097372725),(130,11437233557518980227103),(131,7859231816389833957545),(133,7018411948854286449054533474811925),(135,17114800315),(136,15772475579),(138,14631010459),(142,140204444180663),(143,106389051204313617334280223),(144,106389051217826065684865049),(147,23576414872910430543773720),(148,113262651236539),(149,115463041669793476415594524),(152,38388006945207401327288373),(155,13490307225),(159,314474552194252843708808880181),(160,1157554312018534575),(161,29622261658783013325389849),(165,1315105519970877477),(166,1720444883153985567),(167,435612607472192712366031549903601534386215),(168,869298094457921684),(169,4706088541220902511881684694409369),(171,69292297416595456813086117321003950130),(173,76473265913198172744007844),(175,8080547705979137286298),(177,71032730672951778725888163),(179,314474551308705530535108558868),(180,7707630123939681408462028938928172),(187,126457259958377),(188,9187518980838674210968),(190,959373384130699413),(191,8486493182935826874520),(193,100066832949305),(194,13208350699117684908079),(195,17114603707),(196,1032282),(197,873794546320072857),(200,4706073689567503698567203044688025),(201,15772475573),(203,905329640255955102),(204,17114292320),(206,1062973220608024745),(212,8707921659766834151599),(213,1044962115263864905),(214,75264303159562450083578008),(216,15503573150),(217,15638257845),(220,6166585411447797499450269177774088),(221,1139540462862434485),(222,70126220861262583056113817),(223,8301904131263621832864),(225,855785096552456355),(226,1121517817545891992),(227,7822320312739561152576),(231,7859218305039585222809),(233,8560118012050081652872),(237,1342130966160039973),(238,136903896236219),(239,1139541012953825473),(240,846779545894019226),(243,1715994615545528441),(244,15705268378),(247,71939794188730202393526444),(249,574474002033229249557520736392),(252,37783396357864705432633369),(254,4612231011160864235561),(255,2877980332815963955230),(257,126941897095516477280682037),(262,113647513554938936351834165),(263,1139534415615467691),(265,1711491018333855804),(268,1153060608600088757),(274,129206173687981),(275,14020088499305101828141),(277,855786745484386458),(280,4827797863493861211727622019834024),(281,623979815249778180857485525141),(286,38387859366772102945759273),(287,1044962122311000235),(290,1035932929870856359),(293,123159530381401),(296,571695480092067719622057701186631083827225),(297,117582129842010983993188398),(299,990909029634605204),(301,9335115480016541622435),(304,1022434225549492373),(315,8154023897060476420152),(317,6369374840931900075437192479227932),(320,71335294344899594626162860),(321,1139534415078588597),(323,136903896236201),(324,7084306412612870471737),(326,1053937981793280162),(327,16711590057),(329,633897239908258405401644105921),(334,959377233696678041),(335,139103993168065),(336,309508586679025420711510655004),(341,767592345856569750032133455968),(348,114859316620743559686299693),(349,105565398179897),(356,633902075611577402363443806382),(359,1878069770197835836),(360,38386973850978080128409625),(362,93695551328666362029875225),(365,76169411005200041977569372),(369,120960574890179),(380,633895426113619533647870034073),(382,959377232421396628),(383,15503679671),(387,959370087005331609),(392,69293148997983555003973162988632449089),(394,115464222261397151128420383),(396,8781713156154645151881),(397,5030535291636561755099159722246308),(398,1711436583984865309),(400,15772115107),(402,4612231004565740724277),(404,869297544769233062),(406,67704531916409991041081432),(407,520014602124716410713876761506771750051868),(408,8301994199407677218969),(410,1071985916682657955),(412,124808865579156),(416,140203504967873),(417,71335294344902343807885467),(425,1769956439361036347),(426,76171514123193772030501000),(428,427445830382119131187872109894350653554741),(429,7527145383217088184475),(433,1058448728917385385),(439,22971952030670855738851356),(446,112162871140533),(449,41875103957465476092991803716981489720),(450,905329639316308121),(451,869294245160394905),(453,77380587521268989361062048),(457,9445881507352818491561),(458,1153045213960806572),(459,14228742341),(460,1013427027905618080),(461,633901471185425953764293410992),(464,309514329630070911312536723481),(465,995412629060599956),(466,959376683940855961),(470,1720444884026400815),(471,136904768495769),(473,7647102304213958635494433285324908),(476,127001713975385),(477,23576414949485369715179550),(484,64382458077957500022702242),(485,9445795938959898312873),(486,7600905337914900496554),(491,38387453542908282603651134),(493,1693479915003781176),(494,1878101112252022866),(495,1711473424000327788),(496,9445872488058130366619),(501,14631280795),(508,633897239908258390006736224430),(511,9445854485755524030655),(513,990909029030314137),(515,7121285485099954290847),(523,1144037462735388731),(524,844306542110926612919553957913),(528,76473229051248967887052953),(532,9482747973351308066875),(534,15772082357),(543,1153060608600088763),(557,71939757146614470708412578),(558,99135754527523827859398681),(560,1878069769794920477),(561,869298094457921700),(562,15638159557),(563,105561236906039),(564,17114833131),(565,8707903644818099069097),(569,15705145547),(570,140752589652175),(572,1486237360290619461),(574,76170480961393413722538111),(585,9371765736944067092537),(590,29017651170518961557438492),(595,1058473471284715696),(598,71939757254718455763452074),(601,120410818961567),(608,37783396443447942565027896),(609,8670929080881868193941),(613,7859218306139835039896),(614,123159329726664),(619,547235693911930744598749921432),(620,9445804952208480411817),(621,139103993077947),(622,314466089898014509988858830907),(625,5172638442650769978507397606891695),(627,9445804952208547635401),(629,563009881905659932),(633,140204444573760),(636,51509674135329560964319169906576080926),(637,9445804952206467145897),(639,14757800629119163580434),(641,15385733098532436926517),(642,2072696),(649,105565331071033),(651,846779546229661850),(660,38387859353258007676518462),(668,5111707026057502181688313572745341),(677,940939006552386073973335105562),(678,2039932),(679,12215287859),(687,106389051217826065685258313),(689,117111143170200),(702,571737849640150882344903514102688083329048),(715,886441843551989960257565425762),(716,6896573926459320468402597370789941),(719,1135030266232520916),(721,36573843403010711197589529),(723,9150269673678358126647),(724,1013430875927879833),(726,4464548965035050205204),(731,3542202753600092225566),(733,7859218305040860487833),(734,2804103279580172009500),(735,495230726101522799879695310953),(736,309521583406484639259858272312),(737,9445795942808658911405),(742,9482675895416372175011),(743,1747465382212231196),(744,1693479915003781208),(745,9187437925391297478809),(751,1013430875927879840),(758,12544200351321898524740),(771,9408708775136439107737),(772,208922913775708),(773,13909408017268712341533),(775,69519433296866425078251576),(782,116560514154520),(786,117111143211161),(794,29017651170518961222033452),(795,7527113854721564467354),(796,869297544567824553),(797,869297544567791779),(804,105563922063512),(807,1144051210053648565),(808,72241988714110318246510746),(816,7121289989798891954336),(817,107213927809189),(823,139104127639708),(830,945862963666521512465297580072),(839,70428415454202740835008664),(842,1697926885889499191),(843,631420755219127316055925817512),(844,14130750949348447100983),(845,1058448729051619482),(846,8671014676765800259753),(847,5192923323902411111642323863437464),(848,1148544913740472483),(849,6936791018366443921556),(850,4686017990757257322551),(851,824258248953847956),(852,139642339319867),(854,38388006751550968015790118),(855,9445854467611837235352),(856,1693459025222377560),(860,1148548762366861486),(861,37781330205429361757470761),(862,130307229188256),(863,15168192693),(864,75263491421755663985926269),(865,15503474841),(866,136904298651829),(876,237501088940082),(879,41875347376088862118649921357424083003),(880,1153060607593390268),(887,864790095777169465),(890,9335115474518916300993),(892,869299194237984938),(899,14094456515277746069598),(905,118488824206714809048744001),(910,314474551788383930695167729708),(914,933445177037821636662268747858),(918,140204712976577),(925,38388006895682099278700597),(926,4612100385330925314068),(936,213859441066002),(937,102762089264516544363667481),(938,216058464321554),(939,216059135492124),(940,218257487577106),(941,220456510832658),(942,220457182003228),(943,224855362748446),(944,229256563884124),(946,3481897),(947,37222805972195599452026996823521927188),(948,3547457),(949,38388006954229444257472567),(950,1144019870952112191),(951,3252489),(952,27203708975719462916685852),(953,940872817863847750216039440414),(954,217708402933788),(955,220457316237342),(956,222656205258780),(958,213860246470686),(960,217708537167902),(961,116553870131224),(962,227055728476210),(963,123709756711060),(964,231453774987314),(966,3219733),(967,3252501),(971,3449113),(972,3514649),(973,12581075805825126268936),(975,3219739),(981,22971951954095916701679640),(982,15906545853),(983,3219749),(986,873802793664045225),(990,1711436584052072507),(991,3186987),(992,3219755),(999,9371810779533182165044),(1000,3449141),(1001,12175328522440708546626),(1002,7748821341412801931678169761751070),(1003,3547445),(1006,3449143),(1010,3383611),(1011,3416379),(1013,4612172441275964235818),(1015,174277693636636),(1016,1720444882952658999),(1017,1139516821147672730),(1022,3383643),(1024,4612231011163078885432),(1026,3481929),(1027,140754199945385),(1029,10441334571815429300290),(1032,3416411),(1036,229254751731762),(1038,9371999958216127406176),(1039,3449173),(1040,210564597612600),(1046,12483723315),(1047,528169410950154573952685046749119635488793),(1049,1071985919098699949),(1050,7121298999747328417952),(1054,3514721),(1056,136904701305013),(1058,15237474515781641756713),(1060,3449191),(1061,3481959),(1064,3416427),(1065,1693419985244192809),(1066,3481963),(1068,9445804952206936760491),(1070,8265123246297402040404),(1072,4095654622004349616158),(1075,14295793821),(1076,9298167939327208292548),(1077,123159933067357),(1078,123155503849561),(1079,140204444147881),(1080,864791195288797241),(1083,4464548966684787482649),(1089,1117015866313211993),(1091,207266331328572),(1092,41875225666782005251897739189076607032),(1097,139104127525077),(1098,15772180658),(1106,120410819076268),(1115,53174231578040400452942991209448595562),(1117,93694038668630720015310857),(1129,9371999958215322099796),(1130,855785096552505507),(1131,93091752596224042141425684),(1134,14020390289414376366172),(1143,6490995062655264653233702880919577),(1155,9298167936026592124982),(1164,126456118951960),(1165,5679629346613442856212455095992340),(1169,115758447536633894559694889),(1173,7084306385671010312231),(1182,8634031099576356520025),(1183,1117019715409215577),(1191,123709353795741),(1197,98966449619093),(1204,109959283810407),(1216,89464975092337560468619289),(1217,9372081013107238641757),(1218,112161730027669),(1219,1135019818925662388),(1220,7140250009032021575736528674111565),(1221,58035376137026914900451385),(1222,864791195288543289),(1223,1116998272919437369),(1224,117111143178393),(1225,1071986469458452675),(1226,36573843407511011618914354),(1227,4612100382032457539620),(1228,96718529974004236287385648),(1229,215509513912350),(1230,2877989338365145890834),(1231,31132717844420014532444178),(1232,1711436585125814325),(1233,1720444884026351671),(1235,1135030266031145053),(1237,2761035),(1238,3383607),(1239,3088695),(1241,4686036005156035502171),(1243,2878034374362090684444),(1244,140203773485214),(1245,84119552073767),(1246,9371900854832250650687),(1247,136904701190297),(1248,13020651699),(1250,139101912670395),(1251,1139541013624758459),(1252,61662338072320388378099860),(1254,15772475570),(1255,93695551328666912121307177),(1257,1878059873988960291),(1258,8154316667325106069658),(1259,140203705983135),(1260,8458220421365709051710911130804306),(1261,36573843348960916988665881),(1262,6369414459848860486064506487029797),(1263,1044945626616635545),(1264,55010736964926696837496891),(1266,905329640121639065),(1268,140203706138811),(1269,11363577188362450542617),(1272,129208120066218),(1273,16040911006),(1274,1071985917487964323),(1275,17114652855),(1277,767561212363858469187100270645),(1279,112163139592373),(1281,1058449279075770522),(1282,1153060608667033781),(1283,139644487065691),(1285,38387453335714659312222246),(1290,1711436584387829820),(1292,3383679),(1294,8301904131263823216793),(1295,8781695141208057634979),(1296,3416405),(1298,131405465313438),(1299,139101912703165),(1301,36573400640615597048528916),(1303,94903075195733588503314474),(1304,9445602263833614033056),(1305,140752589496480),(1306,1720444883154198590),(1307,1148524020402397338),(1308,129208120066204),(1310,3416445),(1311,3121529),(1312,15571148953),(1313,16980287681),(1314,120960574922947),(1315,574474001295427046650863141000),(1317,1139515171880214682),(1318,9445602264932320280729),(1319,1157554312488698058),(1320,58337681405931763935813792),(1321,210015244378174),(1322,136902688022697),(1323,299610809463487925791524094008),(1324,8744797139563191902377),(1325,3449209),(1327,120960574922953),(1329,17181909193),(1330,544975689837912084),(1331,140754468438177),(1332,3416373),(1333,136904298733749),(1336,140754199961781),(1338,113262516822174),(1339,442392),(1340,13872496532316513378359),(1341,8781695141208057634985),(1342,4612172457220829257748),(1343,16980484252),(1344,9445872504002122948784),(1345,846777347407585433),(1346,873804443334140073),(1347,139102986444981),(1348,136904768413877),(1349,11363446581224343371796),(1350,126457663258821),(1351,71939794188723605458084010),(1353,869297544769216676),(1356,9445602264933125660832),(1357,14295867540),(1358,17114800363),(1359,139103993077948),(1360,4686036005156035461182),(1361,58639839042330630196314265),(1363,140754199945369),(1364,9445854485202009268309),(1365,14093884488297558319159),(1366,873799494927712418),(1368,4686035980413466746900),(1369,1693419986250899511),(1371,9334921800491338236073),(1372,1148544913740734630),(1373,1153027620096835743),(1374,693273021061321334668216442900),(1376,1058466320633544858),(1377,1153060607593291933),(1379,9298113881829974696000),(1380,121510263562434),(1381,13825925294),(1382,9445872500153563750569),(1383,2089153),(1385,7121298996998348071081),(1386,70126220762173494508462216),(1387,70126220802705891154796680),(1388,140754468643004),(1389,9445746396615688069279),(1390,93090424327067394069930009),(1391,1711436584052072501),(1392,36573843380487764587225113),(1394,1693419986250801177),(1395,213310356422684),(1396,11363739320698083385380),(1398,623979815249778180857485541525),(1399,6490925728341436600904028160196656),(1400,10182981076687983411221),(1402,13208440772759567261734),(1403,15504007317),(1406,71939757250209357705379996),(1407,16980582569),(1408,16711950505),(1410,1062977067220328529),(1411,106389051217826615239647257),(1413,8670956109077574803610),(1414,1693419986049572889),(1415,1071986469458731210),(1416,14130620340011451170884),(1417,70730646814520908402647144),(1418,106390158035981836895903769),(1420,93090424309049696622772249),(1421,1693419987324903509),(1422,5030565002197725974164590453653668),(1424,855787295844262058),(1425,11363757335096324431908),(1426,4612231013362907709496),(1427,115465402853035462873514015),(1428,4686036005155095937084),(1429,7859141737248246145160),(1430,855787295844245658),(1433,1071985919098577069),(1434,4685896367175817945138),(1435,14130642861308592717856),(1436,4464607518978239905880),(1437,1720444884026400827),(1438,1720444883556638767),(1439,36573843380489414056230980),(1440,14020534418896909189245),(1442,8781695141208057520291),(1443,4686017990757257560120),(1445,17181958375),(1446,17114833127),(1447,15168192699),(1448,299609298047922971021548953625),(1449,16711688373),(1450,16711999681),(1451,15168135351),(1453,140754468741333),(1454,128656686538949),(1455,628931575333132726761755623594),(1456,7121289988698977624212),(1457,102266795630643),(1458,17114833079),(1459,140204444573889),(1461,61662153604879651886669980),(1462,17114800359),(1463,13825990830),(1466,11437274092115052650534),(1467,11437445232199628939305),(1468,77380034150473625606095024),(1469,126457260343401),(1470,17114800360),(1471,923343489412317364),(1472,38387859321729511347200025),(1473,139103322218668),(1474,139103053717676),(1475,4464580473187998277668),(1476,1076488965346123938),(1477,1071980419862765737),(1478,15495828025202067570717),(1479,14020088496006164389941),(1480,14094177265709348806750),(1481,14094177263506634424379),(1482,1139539913106489500),(1484,574472489105044779997573963912),(1485,8781695137907845111984),(1486,123156108107928),(1487,71637414930178279128506504),(1488,1013416031782510745),(1489,1720444883825385566),(1490,13208364209916567019555),(1491,1711436585126076507),(1492,855787295844130979),(1493,12080996517),(1494,1153060608667033787),(1495,71335294344894647226482863),(1496,100064081485887),(1497,77379997207428838781845688),(1498,96718677692073663307112473),(1499,7158192487895150117023),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,633893309792395881202069209262),(1507,1711436584387518493),(1508,71637488735172821102379162),(1509,9335110951675620638893),(1510,15906726044),(1511,1058458075168858268),(1512,16040943774),(1513,490950638600290332),(1514,1153045214430601376),(1516,176479737151544),(1517,209465085984824),(1518,4612231013361833705528),(1519,77378373745326615895974041),(1522,16712007873),(1524,8523251548799699968169),(1527,15772065955),(1528,1720444882952609847),(1531,93696437038120666986373161),(1534,1071985919098699932),(1535,1071985916481134748),(1536,67707225415796216883257401),(1537,819747501359702073),(1538,7859182271295569412253),(1539,114857250887196314448920600),(1541,8781713157803979694253),(1542,1720444882751332383),(1543,846777347407716521),(1544,105565599555647),(1545,14094177265709348806766),(1547,139102986403996),(1548,32039412254177979615526942),(1549,105565196853305),(1550,15772082339),(1551,139103993340097),(1552,16980385979),(1553,140754200043673),(1554,1878054926186668085),(1555,126941897095547263807578165),(1556,13624737989),(1557,140754199961753),(1558,120960574906568),(1559,136904701386936),(1560,38386272807148185243189276),(1561,14130485216627722174490),(1562,1153060608600187068),(1563,123159329734856),(1564,123709823779009),(1565,16711753912),(1566,98964167204921),(1567,113262651236535),(1568,1499160),(1569,15638036677),(1571,1711436585058926669),(1572,1711436585058869325),(1573,108203546810446375008264233),(1574,16711999713),(1575,129208187412646),(1577,218259165700130),(1578,990909028090732696),(1580,102762273749971679968665625),(1582,6166585411447797499451368689418248),(1583,1878057675569782834),(1584,1878059874593038386),(1588,109962438058089),(1589,139653010899039),(1590,1067474072261460123),(1592,12544200349672429494291),(1593,13490364595),(1594,213860716535842),(1595,1253430),(1596,96718751479049958145302553),(1598,1873531533605134386),(1599,14765694997),(1600,1720444883556851791),(1601,116556353511513),(1602,13020446879),(1603,1693419986854805529),(1604,12215083160),(1605,732891938021731965830582026265),(1606,140204444229785),(1607,71939794170716354579538089),(1608,11437553349376742957087),(1609,1693419986855043128),(1610,5152207466035754578351618797060250),(1611,115465402853035462873514063),(1612,1892424),(1614,13020618914),(1615,127006546583735),(1616,1396185707433099319),(1617,37783396411918896480059445),(1618,102266125508775),(1619,37783396443445744883900445),(1620,1711436585058607149),(1621,1711436581904424997),(1622,1720444882952659003),(1623,2892123),(1625,1711436584387567645),(1626,70126220951325229083672742),(1628,14295400541),(1629,120960574726301),(1630,1396182409099534389),(1631,14093884482799194873915),(1634,13208440771110232670287),(1635,792320013149539043741066928153),(1638,6641512480203614920756),(1643,22972025781609006702493714),(1644,14295826580),(1646,8154307660125851435165),(1648,97023381411537649175814194),(1649,12544222869319833788441),(1650,1153045214430503065),(1651,83419239239165634297397269),(1653,55617229322867031479206024),(1654,13490307230),(1655,136904298733751),(1656,29621708125842119395303462),(1657,136904298733721),(1658,139101912670389),(1662,12765570287955625025562),(1663,11363577185613537116185),(1667,37782916801080430097506354),(1668,314473343563608158605127647287),(1670,11946778787),(1671,140754199847065),(1672,8377100688286760867958216534483026),(1673,8523265057948307865764),(1674,116556621914203),(1676,12544920927262277804052),(1677,1062978719843836079),(1678,115463853326510728799469615),(1679,37783396461460141648576565),(1680,12544200351321898524692),(1681,4464494904794943995929),(1682,1720444883153936415),(1684,9334921800491271078058),(1685,4464580494080934035506),(1688,4612231013362437890104),(1689,38387859321729511548502072),(1690,11437553313642615029791),(1691,123709018349721),(1692,1751970081485447198),(1695,140203236270267),(1696,13355938164705535516714),(1697,115457101678586854822494238),(1699,628945780359091657592909742250),(1701,70729171052474814881349786),(1702,9372022455321329320094),(1703,1693419986049638456),(1704,130306893586637),(1705,8301953673608906080437),(1706,1148544913740472486),(1708,123708548587673),(1709,12544348970109601751060),(1710,1144028117692047542),(1711,1711436583985127484),(1712,1139513522209980564),(1713,15533023303458694168679),(1714,314474552489432264189546004505),(1715,77379554449550519205027992),(1716,9445602264932588757152),(1717,210015244001311),(1718,210015244501039),(1719,1376313),(1720,114856439230457069416792156),(1721,1053939631262097570),(1722,1711436583582212125),(1724,10330613577174810533913),(1725,1013431426489000113),(1727,1720444883825385534),(1729,1071983720075288745),(1730,9335124487216131555484),(1731,42207735425443832538644666528216367258),(1732,1062978720179380399),(1733,16711688361),(1734,1040437629345521833),(1735,75262569062031781549850772),(1736,1720498211481411646),(1737,139104060448988),(1738,119860593516741),(1739,130305551278274),(1740,995399983804268701),(1741,9298167940976811221181),(1742,106389051217824416216391709),(1744,490950638130528284),(1745,14463967798669093511201),(1746,13020602547),(1748,9335115478366401601705),(1749,139653682085999),(1750,1071985917353828522),(1751,9371999958213174616116),(1753,140752589652169),(1754,123153691680859),(1756,15906611389),(1758,38387859308217061452742711),(1759,12482699315),(1760,1139515171880214698),(1761,140754199961769),(1762,9445804952208547520681),(1763,120960574726297),(1765,124808261599429),(1766,129208119910569),(1767,77378779596215884910428319),(1768,7859231815839272812713),(1769,11806407135271785529389),(1770,126459072594120),(1773,129207382008003),(1775,1711436585125814331),(1776,1720444883556614191),(1778,1693476617408675961),(1779,1071985919097937995),(1780,11437526296993122934822),(1781,136904768413849),(1782,102763306749625409194270793),(1784,1711436583582310429),(1786,8301904132363133493417),(1787,140754468823260),(1788,15436701896),(1789,14093884482799194873911),(1791,15503646901),(1792,12986998773583127879712),(1794,13020446873),(1796,878300893853974677),(1798,1008927826593300680),(1799,69822587354719135307448483),(1801,1396151622572638263),(1802,83571004612693),(1803,7859159751647963676825),(1804,8781713157805590405283),(1805,1139540462862295221),(1808,75264303087504856045650072),(1809,7859128224800700661913),(1810,1720444883556900943),(1811,4685896368825018261529),(1812,8671010170415783207082),(1813,810737553594581141),(1814,1071985918628880557),(1815,106390158162085375443140688),(1816,9371765728147974070329),(1817,11437553315291949621286),(1818,7121289991998116544671),(1820,7416419876731041923225),(1821,932356736383549611),(1822,1044962122311131302),(1826,842274297670394025),(1828,6490846498365386159343272775655476),(1829,2097407),(1830,1135030266232471725),(1831,14093884482799194824759),(1833,102266796671027),(1834,77379960363497330633670832),(1835,8376949635118416150647697652203550),(1836,4686035996358868475963),(1837,864788446912536744),(1838,9371954898027645567028),(1839,1153045214430503071),(1840,105563384913977),(1844,8781713156156255903913),(1845,8634112153374935605300),(1846,77379554359467530467483801),(1847,1121525512113922216),(1848,15906586827),(1849,1711436585126027349),(1851,120960977641672),(1853,8301953673608906055849),(1854,140203706294465),(1855,14631403723),(1857,140204444229815),(1858,815249400968618132),(1859,17114603727),(1860,15385147557460872699928),(1861,71335294344902343740719266),(1862,986405430141468826),(1863,123709890928812),(1866,100066162573461),(1867,1035932929870848162),(1868,1720444883556589615),(1869,1067454278904684692),(1870,9298154414233064259749),(1871,16711950537),(1872,17181958331),(1873,130306423758996),(1874,8744752085973725454484),(1875,129204898644130),(1876,17114603710),(1878,103915929772194),(1880,121510733455532),(1881,71335294340409189943607457),(1882,71335294173754012357468323),(1884,126455112474729),(1886,16980385973),(1887,115457101723629448165965854),(1889,140204712886459),(1890,1139532216055341243),(1891,112163139592379),(1892,123153825914971),(1893,12080586809),(1895,846779546430947482),(1896,520004628351200906427196130107838102470712),(1897,7748821399743546596121815091208248),(1898,140754468700341),(1899,6936804533563976655011),(1900,309514329630070912962005499929),(1901,1067482319404376277),(1902,1139547610694721729),(1903,1040432681274720425),(1904,17114800329),(1906,864791194214801465),(1910,16711753921),(1912,9335115477816645787817),(1914,846777347407683748),(1915,8707921676260649328809),(1916,140203705983159),(1918,123709353722004),(1919,1878069771338784859),(1920,83569393803297),(1922,1040435979809628329),(1927,869298094726373530),(1928,9371954865034578108441),(1930,96718677547956825762471968),(1931,900803496478711893),(1933,29622077177831479294066738),(1935,140754602803383),(1936,140204712829109),(1938,13825851545),(1940,1139527815861182617),(1941,1144045712696983711),(1942,7527113854721228750996),(1943,14227824723),(1944,126456052408487),(1945,140754468380845),(1948,13208350699117684842537),(1949,13872496535614242856985),(1950,102816283967647),(1951,1040456322788008085),(1952,1040448624059105429),(1953,32946217245302501107204124),(1955,123159530414173),(1958,4686017987458051539006),(1959,14765744335),(1960,93096586134130792160239636),(1961,15705358435),(1962,128658296529007),(1963,1720503715952058430),(1964,7859182273494592667801),(1965,1711491017931202668),(1967,918840439138066596),(1968,8781505963632006348969),(1969,15347983837390677909554),(1971,1144037463138140328),(1972,8781713152306824356016),(1973,1062978719843868847),(1974,13872816334623797616744),(1976,68311909709049317496742046),(1978,38884462611879762835003384970858709051),(1979,1153045213625188504),(1980,15503679651),(1982,98964435640381),(1983,105565196886077),(1984,1135019818925662394),(1986,123153423212629),(1987,102265185853589),(1988,1139541561568665773),(1989,7121267470700773654676),(1990,986394983572717723),(1993,6936791021115222990996),(1994,959373385405841557),(1995,990909029030469794),(1996,100616992211102),(1997,16711688375),(1998,100067638714425),(1999,13020446869),(2004,11584848046354197815322),(2006,100065759666233),(2008,14094370921041806483550),(2011,990912327565402274),(2012,918837140468826260),(2014,139104932602009),(2017,1144028117624897718),(2019,855786745685713044),(2020,15638175941),(2021,1711473424000327772),(2023,70729097265500169176367258),(2024,824258248953856148),(2025,995395035397914781),(2029,77378373745328265700458671),(2030,7416419876181554569379),(2032,8707921672961711890605),(2034,8486457146986680074329),(2035,9187347846801680384148),(2038,105565600006207),(2040,15168102581),(2042,140754603040999),(2044,8633941019887630368831),(2045,945855711513664509613915856992),(2047,1697985717815205982),(2048,1117015867118518361),(2049,1720480623255085150),(2051,113262651121822),(2053,1058459173740961950),(2055,8781713157804248031390),(2056,8781708649257691013290),(2057,1013430875927879839),(2060,15503630499),(2061,574474001110883039772300050585),(2062,8597029514596345782420),(2063,864793395117137981),(2066,8781713156154645323952),(2070,1720514708115996782),(2072,1062978719843958959),(2073,124830224987370437984903262),(2074,5030513005693503166717893411012756),(2076,7822284278442500808763),(2077,633893007081312119729128022171),(2078,120960574529689),(2080,93698835407597418945372210),(2081,8486367067297953923135),(2083,13020446875),(2084,115461049885357062149365854),(2085,7379562422875380580415),(2087,1058463023441027221),(2088,1058466873006899381),(2089,113811936993429),(2092,8523251547150365376687),(2093,58337681405931764137009301),(2095,9371810764144247578657),(2096,8634085149369223168093),(2098,959372836052836505),(2100,15168135349),(2101,115461049885357061880930398),(2102,1693437030895910965),(2106,13872816333525359730792),(2111,1711491017931202620),(2112,116561655308377),(2114,1008922878186299481),(2115,140204444131497),(2117,1720480622986649694),(2118,1697962624849797214),(2122,15533167432941628760168),(2123,7121298999747462635680),(2124,116561655562329),(2126,9445602263834016735392),(2129,4612231011163079114812),(2130,7527140881267734954138),(2132,13490208921),(2133,15772115127),(2134,1724984222882439260),(2139,17114685665),(2146,7822284278447064383545),(2147,873797844385079445),(2153,4827755765672994872631162500858019),(2154,693273021504043199034315448328),(2157,16711614633),(2159,15385080012813586153546),(2160,16711606441),(2161,918840439406518426),(2162,11544002637),(2164,810731503931039785),(2172,756688308402659385),(2177,11476992165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148420a84950861 0x1e7c05b87670a1e 0x131c3be899b0ffe 0x35b460685450a8e) (w 0x2ca440f8a190ffa 0x2b7c1b2888b110a 0x16ac27a85710a02 0x1c6c06b871681b3)) (q (w 0x1eaa06bca190ffa 0xc2e488971ad6 0x30ec48f85211bda 0x338c2cc8bc70602) (w 0x206c2d584f500be 0x140437f8209106e 0x15c44ba88850df6 0x30ec48f400392c2))) (q (q (w 0xaa4029850b0a42 0xc46f819f85ea 0x206c44286ff069e 0x15c448980d7050a) (w 0x16ac27a805f0562 0x67a001c96112ea 0x1bfc46e834f04fa 0x25842b8881b110a)) (q (w 0x179c3aa40d780be 0x1e1431e841b1cae 0x131c05a83271336 0x35b469285450a8e) (w 0x28643fe871b0e2e 0x16ac001832301ae 0x25844ba857109ea 0x244c14384168007)))) (q (q (q (w 0x35e02c81dd0c9e 0xe280800312ae 0x239a06bc50101ad 0x255c2d58e5901b2) (w 0x15c44ba800301ae 0xf403240d992c2 0x142c2a38b071b3a 0x223c40f87fd107a)) (q (w 0x19627a888b110a 0x225c44e883d0621 0x17846f3419f8ae2 0x276437d86090a8a) (w 0x13d42b88a3d1022 0x1e3c03241dd8b56 0x325c1f687811abe 0x19e40ee88390b92))) (q (q (w 0x1c6c38b8d6d181a 0xa442d58571033e 0x67e04588aa80cb 0x19429085251876) (w 0x35c4ab80d905ea 0x17c4ba89610006 0x335a001c05f1f36 0x228c4cb8c7100c6)) (q (w 0x14246f6842b013e 0x2374445881f0f2e 0x1bdc1c184f50ae2 0x1bbc280805d00ae) (w 0x18a45548a711226 0x21bc3978b7d023a 0x255c4b0808b1d06 0xa02bc003009a))))) (q (q (q (q (w 0x13cc00c405d96da 0x43c489835d0e02 0x15c43c4888b15be 0x1344ab84f512c2) (w 0x2a747a9405f8006 0x17c0878b6280c7 0x17402b800300c6 0xe84462405f91ce)) (q (w 0x644f040639142 0x13d44b085711ea6 0x17402b804d12ae 0x176001810f1226) (w 0xe7c4598ed9124d 0x2d9c34588710e42 0x43c553891300ba 0x15c026895712c2))) (q (q (w 0xc02f90870e5e 0x15e78089268007 0x68c12282470669 0xeac7b1405d8342) (w 0x3a7c001405f84da 0x343c02c853880cb 0x3544ba8747189a 0x1abc00186f70a02)) (q (w 0x16206bc0030e8e 0x3662808003189a 0xfc251849f0831 0x22cc84c88cf17a6) (w 0x25b46ba85e71272 0x362c62688e716f6 0x182431980d700ca 0x357c10485010ace)))) (q (q (q (w 0xc06c89571ce6 0x2f4c2518f1a807f 0x35d4280854f2132 0xfc47386090c66) (w 0x13d47398d5f0412 0x19406c89570ace 0x22cc84c8752807f 0xfc445881f11ce)) (q (w 0x159c27a80650a02 0x1d2c61180d912ae 0x30aa01fc00301ae 0x35e01f80030e8e) (w 0x184170879b1a31 0x22cc84c88cf0022 0x3644ab88e71272 0xfc06b87471b86))) (q (q (w 0x19400185010dee 0xe42748d36807f 0x195c72d86cc81af 0x194538806881b3) (w 0xc6268747154e 0x1a60198037007e 0xc3a38aa71eed 0x38847e541a1807e)) (q (w 0x222c6af8609069e 0x159c3a38aa7100e 0x3134280805912ae 0x1a1a0d1c03f0006) (w 0x201c3af88631ac6 0x68c001803f0e8e 0x24020d1c0190c66 0x8bc46889290d76)))))) (q (q (q (q (q (w 0x25d40d186850452 0x1d1c4038c4d01aa 0x304c489803f0006 0x3543b6897514a6) (w 0x640d690ad0006 0x159c3a38aa7100e 0x3134280805912ae 0x23fa0d1c03f0006)) (q (w 0xb14489876d0086 0x68c7398a3d0de2 0x1a427480390202 0x1d1c53881a109de) (w 0xfc626805912ae 0x10e00180d50a02 0x13bc02181ad1625 0x3544ba8a710342))) (q (q (w 0x201c6268b7b154e 0x19401f80030e8e 0xe01f800314d6 0x32043be403f9292) (w 0xeac3564043981a 0x25d463f8ab080cb 0x1bdc47f847d01aa 0xa4458080d512ea)) (q (w 0x2846214069807e 0x30ac37682910ac6 0x249c3a3803f00d2 0x2862ba8c4680d3) (w 0x12d42d280f113a9 0x146428d84d70203 0x411c28b41a18466 0x1eb418c81cc8347)))) (q (q (q (w 0x9740d1862f1d5a 0x357408c803917a2 0x438419081a11d2e 0x145a0d0c4411382) (w 0x322428c851b1b36 0x23fa0d1c0391d2a 0x1b040d080190262 0xb144ba89270522)) (q (w 0x1bdc03490e121b6 0x23e442e8e26835b 0x5fa0eec059115a 0x6b403dc56300f6) (w 0xa4400190e103ba 0x6b64ba8069124e 0x8cc28c81010a35 0x21cc4d68ca08203))) (q (q (w 0x8be1338e6c83bb 0x13c42ef8f891705 0x13a461f8d528467 0x2c9a11cc2ef09de) (w 0x21f441e88731432 0x9e61878bde848b 0x1da437385c507e9 0xa1e44c889f14b6)) (q (w 0xeac1438a570fe1 0x26b465e42bd85a6 0xbb464542c790e6 0x4e453a80c685c3) (w 0x39ec4ff8a310226 0x31e27484ef0e9a 0x26b41d4810507e9 0x41643f876910e6))))) (q (q (q (q (w 0xc46415888b0a95 0xa2218cc2091b41 0x3b147614289a1f2 0xe0e13e89cc864f) (w 0x1bec37f832f1e85 0x222c44c8b8d0b8e 0x16246ed432f9076 0xfb62ad90508753)) (q (w 0xc420e2c1c502fd 0xc9c56c43118ad6 0x371408989f2864f 0x106613384091462) (w 0x106e52d82450af9 0xea62c483a91f6d 0x20f41228c970775 0x20401c443190fa))) (q (q (w 0x5c0e6901b031e 0x146421b806e892b 0x1a24365406f8a2a 0x135e1608e3c8933) (w 0x58a11fc23f03e1 0x1344ac41638516 0x32ac14b44f392f2 0x644d0450f86d6)) (q (w 0x14961f583448a43 0x28a071c0e306dd 0x5240ec45398116 0x152e1338a1c8a8f) (w 0x6460e780870321 0x2794039c0731b8d 0x15c65ce9096839f 0x27fc0df85bb0039)))) (q (q (q (w 0x15f609d83991656 0x3e5a2ccc2a50a31 0x8e461c45bb948a 0x171613e8dd10b22) (w 0x177e13383030811 0x17a424b84c50ee1 0xd6a24bc6430c8a 0x2ec01c847f1c76)) (q (w 0x125a05dc1eb03ca 0xd6e38c822d845a 0x35fc5d1810d0775 0x3ce42f18cc51896) (w 0x9b468e410d8c2e 0x1d345ea86f48777 0x77e35581de88ff 0xd94356826d029d))) (q (q (w 0xf341f5834c829f 0x10840be4365850a 0x108600c8dde87d7 0x1ba2f1c2e31f2d) (w 0x14cc55e406f85c6 0x3de27880f685c7 0x342004c0ef0011 0x8d411640d18b3a)) (q (w 0xbbc13e82c281df 0x8d61c48a9e845b 0xab4154830302e9 0x37822f4c37304fe) (w 0x114409443b7876e 0x28f450c87d48c5f 0x266a31ec87510e6 0x1d62322c63d0b5e))))))) (q (q (q (q (q (q (w 0x7945c2464f84e6 0x199621f8703151e 0x1a82193c729064d 0x1dc7c946878be6) (w 0x14c45ec8bb48d43 0xa1c52b8cac8d57 0x7dc13d4287874e 0x368c1f8879f0eae)) (q (w 0x2a0c5b541f7874e 0x386213dc27d19ea 0x13541e643f18bee 0x2ebc32d865716be) (w 0xfae1f58518879b 0x38474b86db0689 0x1ab65c2806e89ab 0x25ca33ec67d1189))) (q (q (w 0x3204389403f807e 0x1aee047803e8d5f 0x33bc03486c511cd 0xf441e781b08ddf) (w 0x187c6f582850202 0x1bbc42086f70d76 0x40417d8c2e8203 0xbee297809e8203)) (q (w 0x237c45f88a311c2 0x3bfc44b87068deb 0x16ac4ab89750032 0x4044ab90ab12c2) (w 0x58a080c6ef12ea 0x4042a641638bee 0x5e64df81788203 0x4021cec0fd0739)))) (q (q (q (w 0x17347154101823a 0x3ac42128c9d0116 0x119428a851b10ce 0x1aec36e86f30de2) (w 0x8aa08ec2850202 0x132c1428f8d057e 0x1aec08088a5004a 0x109608e82f50602)) (q (w 0x25ba15fc2bf0239 0x266c3e081d90c86 0x88459485b10b5e 0x258486980390cf2) (w 0xd141a78215088a 0x17844ba84b30646 0x5740a2801903ea 0x1824446885502c2))) (q (q (w 0xa1436e85190ab6 0x942128e2b0f0e 0x1aec17a8301114a 0x23c4b9804d023a) (w 0xce20aec2bf0202 0x1aec36e81e912b6 0x4040ae8301050a 0x2b0208ec11d05ea)) (q (w 0x225460e8f8d0d36 0x1aec08084b3023a 0xc5c61d4101850a 0x38146fc811d8342) (w 0x57c2f78db91816 0x15fc7588e2d169e 0x13419083a90202 0x40408e817e82bb))))) (q (q (q (q (w 0x47619083a9009a 0x474034c06911cd 0x122c5a784030bde 0xf946a6815d0aae) (w 0x25cc259804d0202 0x3a3208ec3210752 0x904767837d0906 0x12cc58583e5023a)) (q (w 0x147208ec101009a 0x3b3c1be84ab0952 0x26e46a6415d8ca6 0x1964751837c8343) (w 0xcdc6c741d99d9e 0x5740d081d903ca 0xc84834904f0232 0x57613f88950202))) (q (q (w 0x5741b9904f1fcd 0x10e20aec27f112a 0x4d443480ad08da 0x2b61898cf30de6) (w 0x31ac13682cb1669 0x2b477e88e71166 0x7947cf8a9b0056 0x5741cf89c10696)) (q (w 0xf0c4ba811d1dba 0xffa056c10111fe 0x197c4d989610e96 0x197432d867909a2) (w 0x22542fa8487067a 0x25cc094811d12ae 0x4d61e189751dba 0x2b41fe83fb0de1)))) (q (q (q (w 0x4640d040ad826a 0x25ca09ac0ad0202 0xe7464a41d980d2 0x40420180c10232) (w 0x4640d140c19382 0x57408e81d90182 0x2b40808d5d1382 0x145c4e386588183)) (q (w 0x35740608b6f0482 0x4d44e080ad0202 0x68e39e89268183 0x1cbc06081350e3d) (w 0x261c73f40c18182 0xd2c056815d023a 0x27045a780c10ca6 0x1c142548514823b))) (q (q (w 0xd2c08e843f138a 0x27045a780c10ca6 0x684211865c8183 0x22542fa833d0232) (w 0xc8408080ad0182 0xc8444a9046815b 0x1692056c0ad067e 0x2f2c28c80c183b2)) (q (w 0x2b40158fc70db6 0x2a3a08ec02b1666 0x366408e8ec7179a 0x196208ec0ad0a32) (w 0x47409ac4b90956 0x124576411d8a32 0x271476386db0bea 0xcd4547865706fa)))))) (q (q (q (q (q (w 0x87408a834882bb 0x366409a802b02ba 0x14520aec11d015a 0x1b6c4e0865d083e) (w 0x1241a6415d82ba 0x4740ae81a1912a 0xd3208ec0ad066a 0x27020aec8951f1a)) (q (w 0x4740ae86db2022 0xaa08ec0ad066a 0x79400780491536 0x4740568335112a) (w 0x22cc13680ca83b3 0x14c827817d11ce 0x225408088ff1536 0x3f4015855b069e))) (q (q (w 0x2e144b981d9068e 0x2b419a811d03ca 0x100c037817e8197 0x225436e85ef0196) (w 0xcd408e81e50202 0x219c01540cb815a 0x3f632a89930902 0x219a0bec4b91aa1)) (q (w 0x5f401581d9883a 0x32c36d89c101fa 0x31b2065c11d03ca 0x145207ec0251b32) (w 0x189482d411d883a 0x14c4ad88e70346 0x4742ad841d0a36 0xac337821712e6)))) (q (q (q (w 0x41a45a7834901fa 0x192c0be864d0f5a 0x32c056810111fe 0x27042118fe081fb) (w 0x7941a2811d8db6 0xcec0ae80c08347 0xdec0f280290642 0x3f40d183750702)) (q (w 0x47411540c1815a 0x30605680fd0182 0x1b6c4e0841f1fc1 0x30428a85190342) (w 0x3f419080ad03ca 0x17d424083428183 0x382208ec049112a 0x9fc22590311e4a))) (q (q (w 0x2a6c44a85f50902 0x57607e80c10056 0x6864e08651169d 0xac54d811d02ba) (w 0xc8406580ad0182 0x3c0d040c181fa 0x2b419080c103b2 0x1574492400f8196)) (q (w 0x3c01f40ad9242 0x39c4714400f811e 0xfe2f781eb1b12 0x1aea060c0030a99) (w 0x3362013c449004e 0x9fc22486dd1e7e 0x6477f40cb8d76 0x25cc626886a81fb))))) (q (q (q (q (w 0x25d208ec537011e 0x4041d78b7d05b6 0x23c08e861f004e 0xc5c379411d8196) (w 0x32c08e861f004e 0x47630f8be50202 0x99401c8eb11e9d 0x57635d84b304be)) (q (w 0x57436784cf16f1 0x27cc30f8eed0e92 0x361a0aec6bb0966 0x2ac36d85f11f1a) (w 0x11246e540ab806e 0x57c03686dd130e 0xe404789c11f1a 0x187c5b68f790156))) (q (q (w 0xc5c35d84b3001e 0x404013815d0196 0x107423e851480db 0x2db44ba808f00da) (w 0x9c0658c4d02ba 0x255c37981010d76 0x2392013c61f023a 0x249a036cdaf1366)) (q (w 0x3c47f806d0262 0x1b6013810112ea 0x362c046810f0359 0x2ae57f8973004e) (w 0x156c2388c550aad 0x1b455083d712ae 0x23ac6d789750f9e 0x234147810f01e6)))) (q (q (q (w 0x3d4c08088ff1b16 0x3c57f89730032 0x2ac01386bb1602 0x2ae61181c480db) (w 0x1d2453180270202 0x212430640cb8d76 0xeac0c087191132 0x249c6d588cf12da)) (q (w 0x1b408789750196 0x3c08088ff1ea6 0x554146400f804e 0x2ddc07e87da804f) (w 0x3c489804d12ae 0x1cbc055892680db 0x2492036c2b100da 0x35404a82b1038a))) (q (q (w 0x28f400c87008157 0x2ac5bb83570fb6 0xac404a817f0ab6 0x1f6a055c00f1226) (w 0x174c15588e50002 0x1b405588b1191a 0x354158800f1226 0x1b654e854d034e)) (q (w 0x2ae5be862b119d 0x29628c80a502fd 0x32e0528fc90ac5 0x244a036c06d0155) (w 0x23c4b9800f0f7a 0x6dc58a81fe8157 0x1a0c3b2883d036a 0x282c3ef87e10d0a)))))))) (q (q (q (q (q (q (q (w 0x18640c082d50022 0x249448f88c50a5e 0x244c1d882750156 0x5fc2ad8c07001e) (w 0xec463e8a3d0562 0x23c007891304ea 0x3f62e984168157 0x3c48989750156)) (q (w 0x2ac07e88708157 0x2ae158800f1226 0x28f42ad800f1f95 0x9d41d88c7d014a) (w 0x153406a89750562 0x3a7c626800f1226 0x1532052c7470de2 0x29447f406980d2))) (q (q (w 0x1bc416280690d8a 0x24e2034c6bb0e8e 0x258446788b305f6 0x1e5449380690602) (w 0x244c04789730002 0x1b44b640a5801e 0x29447f8ca112ea 0x25cc00087db058a)) (q (w 0x2960078913011e 0x244c05284290de1 0x1bd2052c069001e 0x1bc444583010f2e) (w 0x1b43978a1511fe 0x23a472e804d12ae 0x3c80f80a511ca 0x296047897300d2)))) (q (q (q (w 0xbd447f806d0155 0x23fa036c0a500d2 0x1bc439780690156 0x1a47ba40ab80da) (w 0x25cc737800f1226 0x25d400e806906aa 0x2ac4ba800f1822 0x29403686f10e5e)) (q (w 0x1e5c04d406d811e 0x331c6b287f90ab6 0x494173800f1226 0xe8453888fe8137) (w 0x26c4ba84f30e5e 0x22d449d82e70a5e 0x1b4494896311a2 0x3c48980a506aa))) (q (q (w 0x23c4b9801d00d2 0x23c4b980031292 0x1b60348960803b 0x7204dc00f1ecd) (w 0x2db400e40a59876 0x25c4b940ab9dc2 0x244c81c8888812f 0x25cc0018069001e)) (q (w 0x25e047809681ab 0x3f666c844f1f29 0x25c0524101a032 0xc3486d40a5861a) (w 0xa8c26140a5814a 0x25c185801c821f 0x47486d801c823b 0x2954737411d812e))))) (q (q (q (q (w 0x248c0314131823a 0x255c2d586df1722 0x23fc13a887100da 0x1a44ba89731226) (w 0x2312031c00f0eda 0x55613a89cf0f7a 0x244c5c986792049 0x35c20aec629001e)) (q (w 0x57444c87dd02aa 0x3ac428d866d1d0a 0x2fbc7cb904f07da 0x31f451e8063112a) (w 0x2ac4b989750eda 0x21c46398275011e 0x3c489813111fe 0x47452a80a5012e))) (q (q (w 0x35400190c4823b 0x164098808f12e6 0x29604b80a5023a 0x25c04780ab00c5) (w 0x2a22031ca550a6e 0x24aa031c0630c52 0x28f433d8a0b1bbe 0x9d46708c7d116e)) (q (w 0xb1417a88ff0eda 0x29544b98c3b0032 0x244c026808f12ea 0x2960528069001e) (w 0x25b4052806312ad 0x25c00e4063812e 0x72031c28f00c6 0x18c1868c3b011a)))) (q (q (q (w 0x18ac00e4063812e 0x26a00ecee116fa 0x25e034801d00c6 0x3cc67081ad1c91) (w 0x23487088ff1ca6 0x1b400e8975012e 0x3c047897300c6 0x23c3608972803b)) (q (w 0x18c0bc8975001e 0x17c3c1408d803a 0x248400087f718f2 0x18c036808d11c6) (w 0x25cc001800f1226 0x1a420b8975011e 0x2db4007891300c6 0x767768003803a))) (q (q (w 0x24e2031c091032d 0x33bc065401d803a 0x11543788c230dda 0x1aec001874b003a) (w 0x7422a807a80d3 0x1a6034896080db 0x3a0c376868f0ac5 0x11540018733191a)) (q (w 0x1cec473407b803a 0x23fc0368fbd12e6 0x255c001800f1226 0x3e6c034807b12ea) (w 0x1a606089490006 0x16400e84551ced 0x15fc20b401d80d2 0x362c0078913003a)))))) (q (q (q (q (q (w 0xc034804d00b2 0x3c5aa8002801f 0x760908c30801f 0xe0018b53001d) (w 0x1da446e88ef180d 0x3e43a887f147a 0x23b44bf82dd1db1 0xc4b3892d1172)) (q (w 0xb7c57288a880b3 0x1a466688de80d3 0x255c00780590dce 0xdf474e400f9226) (w 0x12d43508e231e52 0xf3c7b040599322 0x2ec32a406983d6 0x241a6406d8cae))) (q (q (w 0x1842d64009868a 0x2679e800880f7 0x352c0f880250229 0x23e0018970811b) (w 0x2366a5808d0a49 0xf4c0468d0d0011 0x3be2004c285009a 0xf4c02683650486)) (q (w 0x25ca004c009006e 0x24b2046c961174e 0xc77289050b4e 0x23fc233808e812f) (w 0x29656789268137 0x6c202cc0591b8d 0x2acc47f403f807e 0x2ee4458a5b0157)))) (q (q (q (w 0x1bea060c46912e5 0x2ac43a8a3d10d6 0x35634589e88197 0x37e422589f51c09) (w 0x35400184451106 0x3be4060803f0196 0x1a2c026808f13ae 0xfe32f80a5216e)) (q (w 0x17dc2fa8e0510d9 0x377c5d389108183 0x296c06080aa8197 0x255c32f80cb1116) (w 0x32740018971009a 0x17dc01f90b7014a 0x30623489730bea 0x22cc06ac2eb190d))) (q (q (w 0x32c4458a5b12e2 0x29432f803f12c2 0xc0268957216e 0x32a079c46912e6) (w 0x255c04589730176 0x75425640bb809a 0x11142208fed0fd6 0x25b4026896911ce)) (q (w 0x7547f6832a822b 0x1b74135829d1b5a 0x454372411d9322 0xfa41ab811d131e) (w 0x244c00187e514b6 0x25cc065888b110a 0x22c125804d12ae 0x30407989710176))))) (q (q (q (q (w 0x11a485b80a50d16 0x2ee001803f0cbe 0x39c46278ca513e1 0xfc05d8ff50d6e) (w 0x421201fc04d0cda 0x1b8c83a88831322 0x21ac46e40bb8006 0x2ec43a8a3d0d7e)) (q (w 0x25c41f4804d12e6 0x313c61484230c26 0x42dc0528ab91aaa 0xfc06785ef08d2) (w 0x140c47240bb8006 0x255c80f8a151222 0x39fa060ca3d009a 0x13405d8ca50052))) (q (q (w 0x33c34585ef0cae 0x362435c40bb807e 0x2ee01f868b0176 0x1964365820b0d2d) (w 0x111426984cf0c62 0xfc05283e90d16 0x1c9c5b780030176 0xaa400740cb8d16)) (q (w 0x3e7c4d3831f2002 0x3e0425585151c0a 0x1b6c2fa8d95091a 0xf547b583d90352) (w 0x11a485b804d073e 0xcc80780a507d2 0x32c01b803f0d16 0x3ae483a400f8006)))) (q (q (q (w 0x1a2c00787268197 0x33e13e8ea6801f 0x3102079c68b1df1 0x4764b0811581aa) (w 0x25cc1f480c110ea 0xc04590008243 0x48621681208263 0x25a405581cf0495)) (q (w 0xe844008a5b1166 0xd5c3de82d31116 0x25844b688ff10d6 0x1344ab89731226) (w 0x2ec007808f0242 0x2ae85b8469014a 0x5564898e1311fd 0x1f6c00183e9131e))) (q (q (w 0x2ac4b983e90182 0x11a485b80a50242 0x3df410940ab811e 0x24ea060c04d147a) (w 0x23a4106852d2152 0x1b9c01f83f112c6 0x25cc0608875131e 0x1a2c04780ab01e6)) (q (w 0x11a405283e90176 0x379205dc003216e 0x1b9405d89692152 0x263c4b980c110ea) (w 0x11a485b80a507d2 0x2ac1f880f3011e 0x2ee001868b007e 0x11142f184e30071))))))) (q (q (q (q (q (q (w 0x3e5a060c9d707e2 0x413c06080f38746 0xfc423490b7112a 0x2ec13f868b007e) (w 0x70436540c18156 0x9fc7dc82a9203a 0x3e7c21d84bb06fa 0x167c1f8844509a6)) (q (w 0x2ec007804d08d2 0x1a2c85b803f0156 0x2ac4f4844b099e 0x3ca007c0c10d16) (w 0x30f4373403f9f2a 0x734187801a809b 0x2ee00186308157 0x25ea060c0030e9d))) (q (q (w 0xc49640f38006 0x576001831e8243 0x2c720afc0031105 0xc18d41798006) (w 0x686001900082ff 0x40d20d1c003127d 0xbdc20b40038006 0x3b7a0d4c2c305de)) (q (w 0x188c53d81ad8db6 0x6de2ac8956836b 0x6d20e0c55512ad 0x21b404741b593e6) (w 0x3ce49e80f2838b 0x25d20eccf9d011d 0x11540bb41e9801e 0x52e103814a83ff)))) (q (q (q (w 0x297a068c28b01a1 0x17bc34e420d8b36 0x85618189c88427 0x2b3210bc6db0501) (w 0x36e45d942218e8a 0x90e39b83928457 0x2fa12fc27f080d 0xc142be40bf8c4e)) (q (w 0x9ee179827a8503 0x3cb2145c3c515a5 0x189c0de428d8052 0xa3e3a2838a837b) (w 0x1a01ace350069 0xbb417140078c36 0xaae30d82e08547 0x23a025c21d0095))) (q (q (w 0x1d045ad42bf9bca 0xb563a682f88597 0x246a16dc35f0e39 0xc0c20c42dd82be) (w 0xb3616683ba85bf 0x942017c567005d 0x120c4ab424f849e 0xb86245895684a3)) (q (w 0x255a171c48912ad 0x16044ab42e78afe 0xbd62c1895685e7 0x255a17cc58512ad) (w 0x16244ab42fb8b1a 0x32606489568603 0x255a061c0c312ad 0x163c4ab40bd817a))))) (q (q (q (q (w 0xc362c589568617 0x255a189c58712ad 0x3e344ab4317890a 0xc7e2a989568637) (w 0x123219bc55112ad 0x14dc00543398a6e 0xcee29b85a08017 0x1b219ec5370b49)) (q (w 0x94025406d87e2 0xcfe7a8808e8097 0xb7a1a1c08b1acd 0x2044f942df8c46) (w 0x125410d816d0d96 0x111c278844304c6 0x19dc1c880c48103 0x37342358e9b0056))) (q (q (w 0x66c65a40c585e2 0x19cc7c0416d8be6 0xaa41e7846b018a 0x17c457b8039155a) (w 0xb0c22384d70232 0x316310827d02da 0x20e2f985f10105 0xccc1a980b31335)) (q (w 0x414c18f40b38656 0x1d0c502416d96ba 0x86e3a184d88337 0x1c2c38482fb144d) (w 0x1c3c3498e0c84c7 0x1d0c1bc821b1de2 0xc6c57b828c8587 0xc2c17d85f10056)))) (q (q (q (w 0x386c13f90190dba 0xd363a182628693 0xaa415682f12205 0xdfc6e08a4b00fa) (w 0xcc013803486a7 0x534529899a8067 0x3b3c28b8026806b 0xd5617d802a804f)) (q (w 0x3f6c2048ba91ae5 0xca61de83450652 0xcba1b2c471066d 0xc2c1aa43758b56) (w 0x5a60b48d7e86ab 0x2ae13380ab1a25 0xe2e2a28caf0b91 0xe4e4ff84ef1a6d))) (q (q (w 0x82e105825916bd 0xaa12cc0c9063d 0x5a21cec2f305f2 0x3c7a0b4c88b1132) (w 0xc7a1d0c7351d0e 0x416456543a38636 0x156c69082f48753 0xeee17a8336875f)) (q (w 0x9e21e7c0c30381 0x36a43398a7f144e 0x6f21e9c74304ce 0x99c12381530d26) (w 0x49a0dec3850c5a 0x94419b42479ad6 0x16ac2b0841a87ab 0xcda1ebc8731432)))))) (q (q (q (q (q (w 0x30c18f43d985c6 0xe3413c43ed8056 0x5c3168b9e84f3 0x29fc3a18278871b) (w 0x2c142e3427984ce 0x6f427d43fb8e2e 0x2ccc128802a837b 0x3b1c5db43fd8caa)) (q (w 0xb8412881290072 0x17bc1f8865505c6 0x179430243ff9b12 0xdc2201cba50eb2) (w 0x101e2b9856f0fde 0xd2a204cf3119d5 0x106636d85f50636 0x2e8473482d501a5))) (q (q (w 0x2d12069c62304ce 0x17d432a42d58be6 0x323c587441f85c2 0x12c408b81c0884b) (w 0x99c3688e55149a 0x2ffc18d4117825e 0x341a097c0c3083e 0x75c19944298ace)) (q (w 0x17dc2fa83c883af 0x3b5c7ca43338db6 0x18b400d43c99b4a 0x10420e5c1c90396) (w 0x27fc132866d1d66 0x2bf2179c2f3073a 0x176a200c1390802 0x7b4075837719ba)))) (q (q (q (w 0x13a400689c117fe 0xcdc1f0831e81d7 0x876384870d043a 0xc041f0cc2d066d) (w 0x11562d58b468877 0x4860c1898d0241 0xf8a0c1c38f0d45 0x70c0e481190476)) (q (w 0xcc005418d831a 0xac0b982888393 0xc1c15482a700f2 0x26c13e82c519ea) (w 0xbac459409b811e 0x166c6e3423b924e 0x26e047823b0136 0xa0c6c16f0319))) (q (q (w 0x9fc1b1817900e2 0x96c10c8705170a 0x31cc44a42a78cd2 0x225482782ac871f) (w 0x11965f785ba87c7 0x304a233c5bb0055 0x25d43b68a35103a 0x57c37388731432)) (q (w 0x25843b68d3288d3 0x365a235c97502be 0x11b628a8711083a 0x230c45381250545) (w 0xb7223ec3a71222 0x2cec33c881d1b06 0x21f43cc85ab1222 0x11f216ec8731432))))) (q (q (q (q (w 0x1c6c1cf904b1e0a 0x21cc50c82dd2092 0x412216ec87d0f32 0x2c2fc44838b56) (w 0x121633c902c8017 0xa244c27f1e81 0x9fc7dc800382e6 0xe00182ac8917)) (q (w 0x249440e86a511f9 0x168c45e448d92d6 0x1234503906b1262 0x3cc443985bf1432) (w 0x1c4244815b0dce 0x2e142ad827f0416 0xc040af88930036 0x11b404d808f0b26))) (q (q (w 0x5e431181f280e3 0x113c6d28f9502e2 0x1c4234801b1e7e 0x11b42c98301170a) (w 0x122a038c09b011e 0x56e2cd8b8501a2 0xe15681710005 0xc6d2844f08d1)) (q (w 0x23c04d807102b6 0x11b42c98b850602 0x25ac16e892480e3 0x242c2af801c82b7) (w 0x325c16e904b1152 0x28640af8a350b56 0x56c43e883d10e6 0xc042ad8b5712ea)))) (q (q (q (w 0x303c63486eb03ea 0x164c0af808f170a 0x76038809b08da 0x1c620adc0d104c1) (w 0x24dc492881d08fa 0x120c4ba41f392d6 0x7479f815b03e6 0x21cc50c830100a6)) (q (w 0x31a4375887d0f32 0x57c5c28071181e 0x23c04d846d0b26 0xa342f89046803b) (w 0x9f4156817116ae 0x28646088a3483e7 0x27c45e420b90e6 0x19f410589431262))) (q (q (w 0x21cc50c815f12c2 0x2a04fc87d0f32 0x2d5c146803303e6 0x741568171013e) (w 0x1bac13e859d0602 0x2e140388c0f18d2 0x11b42c9815f011e 0x724146400b8136)) (q (w 0x25d200ec27f1f72 0x1db44398a19146a 0x10e400e89610dca 0xc1c0c18c691322) (w 0x23c04d800b00ee 0x16745c283010b26 0x2e790846d0b36 0x2ff46c284872015))))))))) (q (q (q (q (q (q (q (q (w 0x172200ec5f517a2 0x25845038a3520be 0x21cc43e8a19107a 0x26c153876d0dce) (w 0x57c180855b011e 0x33c236800b0b26 0x11b45c2867104b6 0x22400e40338016)) (q (w 0x167401989910872 0x11b45c2800b0b36 0x5b428a400b9e42 0x32240f0401d866e) (w 0x120c7fd89648067 0x305a04fc97500e3 0x11047ca416d80f2 0x296c15f418381a2))) (q (q (w 0x25d422480711132 0xa0c0b683010306 0x56c04f41838016 0x286413e83010dba) (w 0x5b422483db10e6 0x8340158183181e 0x23c141800b00f2 0x56e28c809f8136)) (q (w 0xab400181711939 0x2e1428d84331b4a 0x27e005809f02b6 0x5c417e415b9b8e) (w 0x385c0ad816d970a 0x2c04f8077053a 0xe6398002813f 0x2e5204fcf21013d)))) (q (q (q (w 0x3e520adc09f1976 0x1c0c12d800b071e 0xc04f815b0432 0xe0ad8b850016) (w 0x864381825b019d 0xe0ad809f0006 0x1dc156816d02b5 0xe001800b053a)) (q (w 0x166c005c01d0a31 0x11ac001837f19ea 0xc1bf808f0136 0xc67a820d1d7a) (w 0x33d42cd8464803b 0x767908003003a 0x244257813d0bad 0x166c00e83910a2a))) (q (q (w 0x229a04fc00319ea 0x16dc092812303ee 0x1c645298d6b0452 0x3c4445e40cf8e36) (w 0xfcc1fa80cf0247 0x21fc3f38a190ed2 0x25d2067c87510e6 0x12441a780cf1822)) (q (w 0x23c04f815f0dce 0xc1bf8cf50136 0x3644091413d924e 0x21fc50c876907ea) (w 0x93c33e412390e6 0x3c1448888a715de 0x1c48258ff9074e 0xd3c0918975073e))))) (q (q (q (q (w 0x21cc50c8a5b06fe 0x23c373887f0ed2 0x10b404d809f02be 0x249c001801d027a) (w 0x3c840018cf5041a 0xc67a859b1b8e 0x764ad831e8007 0x2e5450180250d59)) (q (w 0xe0471586ac80e3 0x14644ad807101f2 0x30a46e5865a80e3 0x27e3958e4a8137) (w 0x3e628e8c290381 0x2f42091d08d0dcd 0x704097c12f0192 0x120432a413d84a2))) (q (q (w 0x3b2421d415b8bea 0x57c091416d8596 0xbfc7aa41839836 0x21cc50c87170306) (w 0x5b460d815f0dce 0x422a0e4c0030596 0x7860e4808b02da 0x14b44b480851275)) (q (w 0x226452d86e70dca 0x306c0e4896103c2 0x72604780030596 0x7240b690ab0305) (w 0x19920b6c0030596 0x1c6c1f5839f0e0a 0x21cc33c8a1907e2 0x60e21f86e5168e)))) (q (q (q (w 0x60c4b4811112d9 0xc60d816d1d92 0x72416586690876 0x24e20b6c975011e) (w 0x226452d86e70a5a 0x306c76489611722 0x286465f89128307 0x258429686e710e6)) (q (w 0xb2c0b6843b1836 0xb440cf41c98006 0x25840e488e1121a 0xb2c0b6843b0306) (w 0x25d404789270006 0x60e165896082db 0x14644e28075182d 0x7428c407594be))) (q (q (w 0x5b4001830100ea 0x67e224906a803b 0x58400f84410bf1 0x67c1428b57068a) (w 0x1c200fc20d138a 0x19e400f866500ea 0xc51a8717073e 0x16ac0b6820d138a)) (q (w 0x42a200ec01d0306 0x5b4459807501a2 0x226452d86e70a62 0xc60d8183003a) (w 0x2e4a00ec975011e 0xd3c33c89131866 0x305c729876d1b0a 0x2f404585f703c6)))))) (q (q (q (q (q (w 0x3e1c4ad8049130a 0x834001831f015e 0x10cc28c801d0016 0x2e0b683010a2a) (w 0x740058ec92005 0x31840ed401f8596 0x339c3c587bf0ea2 0xcac0a480b50446)) (q (w 0x2ba47d489990532 0x244c13783a706a2 0x296c3f3876901aa 0x226444b889f0fa2) (w 0x306c2808961003e 0xb2c00e800b11ce 0x25d404789270006 0x1b9a00ec3270017))) (q (q (w 0xee44b0401f858e 0x3fb447f801f0093 0x7400588e713ee 0x7e00182cb1836) (w 0x21dc3ad879115e1 0x150c058853f0292 0xa647d4832b09fa 0x1f9c62f881915d2)) (q (w 0x1c61a8826f14d2 0x23fc03887db1c25 0x244c4b689611fda 0x306c00f8f53124e) (w 0xc07688e7003a 0x2d9400585010596 0x23c005800f0016 0x2e138864e8007)))) (q (q (q (w 0xd4a00ec0031291 0x15a45a8401f8116 0x1d61698b7480e3 0x2cea00fc27f003d) (w 0x123c0e040af86b2 0x2d6324831e8163 0x364a05ec62301b1 0x37e2068c66905ea)) (q (w 0x1b820b6c3bb1b66 0xbd41dd847316fe 0x75a0c1c7411d7a 0x1e0440c8c530a86) (w 0x2534487868104ea 0x36fc40c419f8fce 0x2ca0cfc19f09ea 0x2524489893901ea))) (q (q (w 0x34743098ebf0c7e 0x67c36986d502ae 0x2e445298c0d0cf2 0x1f9c50c89ad1826) (w 0xb4c2fd887510e6 0x3262059c449124e 0x76405989491a9e 0x60c0018ebd11fe)) (q (w 0x2ce610876d12ea 0x3d63a082f502d9 0x252427a881918f9 0x394c0ec8f530eda) (w 0x3d461080031d7a 0x30d2059c8ff0166 0x195c3a08df7041e 0x2cc33486890bde))))) (q (q (q (q (w 0x60e4d6904082db 0x9341e589691275 0x353c47389131332 0x21cc4a483db0dca) (w 0x23fa0cfc1d90fea 0x1db4729819f0306 0x19a43a080031842 0x5b40598ebd03b2)) (q (w 0x2ce0478975124e 0x1d040b6c2f50439 0x22cc1a88adc833f 0x21d4534891311ce) (w 0x22c60d90990dce 0x3af449384491292 0x72605980031842 0x13443a8c251225))) (q (q (w 0x31020ebc4f51ea6 0x239c0eb81db8a56 0x2cc0018ebd1292 0x249c610819f0392) (w 0x1c641148998833f 0x410c48a88e91d7e 0xd444ee8ae883af 0x78e47381e184de)) (q (w 0x266c3e08913074e 0x30340eb8b3d1902 0x1f9c50c876901a2 0x21d4439887f14d2) (w 0x308475e8633009a 0x76c493819f0392 0x23c4ba80b3003a 0x3461bf870a8167)))) (q (q (q (w 0x24920cfc4492109 0x25820e4c9210a46 0x29e447f41d78166 0x7ce6bc8c4083b7) (w 0xd520fbc2fb07a9 0x2f22105ced51e66 0xd241bf8a7f0186 0x77453c420da032)) (q (w 0x83e48988ff05a6 0xc4a4820d1bfe 0x23fc2a782b4841b 0x7cc6498873135a) (w 0x21f43cc88e70e2a 0x23fa0f9c9491926 0x1c6448983ab05fe 0x21cc50c81f31676))) (q (q (w 0x25241068c1b1926 0x7ce49381d70006 0x2ec447f86990e31 0x244c1cf801e841b) (w 0x21cc50c8b3b0e32 0x25246d5820d022a 0x7e0f981d70006 0x25b408acaab11fd)) (q (w 0x324c4398a1912de 0x22cc02b90d4841b 0x7fc30b808b002a 0x2cf43c0876f1672) (w 0x8346d5896d11ce 0x21cc43e8a190f32 0x306c4a485231926 0x16c42d78003003e))))))) (q (q (q (q (q (q (w 0x249c0f98f5303ae 0x23fa00ac0b31d92 0x244a00fd08b0d32 0x2864656805785fe) (w 0x75c00e801f10e6 0x20c7f841f3802a 0x35464988b31836 0x75c00e801f03e6)) (q (w 0x21ca0f9c927002a 0x76c4b0420da066 0x3ffa0edc949041a 0x76c08e81f3002a) (w 0x7cc00a80b30006 0x2dc67e4015924e 0x25d208ec8110a16 0x23e200ac08f002a))) (q (q (w 0x76e4a389211bf6 0x13d451a855d1621 0x13d4510811c83e7 0x17241f786e6823b) (w 0x1e7c08e883910ea 0x16ac51a86af181a 0x185c22a411d8aba 0x251c46488d31296)) (q (w 0x8662b78988841b 0x3b3c18582fb179d 0x19a4097837f1c36 0x1d44d78b1a8447) (w 0x1d630185fd11fe 0x88c4a4820f12c1 0x249c0598003002a 0xff418583a2841f)))) (q (q (q (w 0x1a242f7841f07e2 0x2392111c0150cd2 0x236a127c911145e 0x2f0411488f31332) (w 0x304c127814d1d7e 0x242a127ce531836 0x1db412788f503ba 0x17bc32b81d50446)) (q (w 0x19a431985fb0d12 0x286443a87e7002a 0x21fc3b48873135a 0x2cc1078c1b0dce) (w 0x27140f2841883ab 0xc2c17d802b07fa 0x19e420f83f10746 0x28645d886690e32))) (q (q (w 0x83c60d86e710e6 0x236a111c927002a 0x1d40f0881909f2 0x1a144cd89130f82) (w 0x304c0a68a5312da 0x286443a87e714d2 0x394c3738873135a 0x25244938c1b12c2)) (q (w 0x83c0ea82230eda 0x5431980b30006 0x3e1400e407592ea 0x23f203ac0b300ea) (w 0xf3a0a6c8f90a46 0xe401582e30616 0xd1c1a583d103ca 0x75634d8285138a))))) (q (q (q (q (w 0x4bc0ea82fb0279 0xe0c20b41d58cd2 0x7dc0dd41e19b9a 0xfdc09289188377) (w 0x294c69288610452 0x21fc50c87691676 0x49631986e710e6 0x9ec17d86690375)) (q (w 0xbac46888b50377 0xe0c48a812505d2 0x148c00a807503aa 0x244a092c01d03ae) (w 0x32b20f0c1d503c2 0x23a448a8351015e 0x29a43f38a1903c2 0x306c373887510e6))) (q (q (w 0x1d40ea80b3024a 0x740eb8523002a 0x107c5f78c9c815f 0x28644898b3b0cf2) (w 0x75433486e710e6 0x6ec45941258a46 0x49417482eb119e 0x740eb801500ea)) (q (w 0xd43e081e2824b 0x1f9c50c89131d32 0x13443a887314d2 0x75c29180af024a) (w 0x1d40ea8633003a 0x1d40ea8c11002a 0x23c4938975002a 0xd40598ec8806b)))) (q (q (q (w 0x29e44b0404d92ea 0x422c125882080eb 0x1340598003015f 0x22640bb9094824b) (w 0x384359908b1c72 0x12ac2fa815b1472 0x3ec0b7833b218e 0x48404b898b0552)) (q (w 0x2cc0018125058a 0x34470d837f006a 0x13413f80150cd2 0x3c409a833a81c3) (w 0x3e4c881834b1a8e 0x28ac45e80531ac2 0x36c27a887705a6 0x24c44a9896b1212))) (q (q (w 0x9fc2ad804d01c2 0x2cc001837f1c36 0x244c01a80150cd2 0x1d44a4404d811e) (w 0x76476480ae81b7 0x48a057c08f12ea 0x60c43940e19d92 0x72413a894900ea)) (q (w 0x144c19180e1029a 0x2bc026808f12ea 0x13601a80b30006 0x472057c11d1cad) (w 0x16ac2ae8e57197e 0x156c43b861c81c3 0x16ac65f890f1c36 0x4864398a19128e)))))) (q (q (q (q (q (w 0x48427a80e103ad 0x1b9c4398a19181a 0x19a431980b30006 0x4c40268035002a) (w 0x38602680b30006 0x21cc1228a19015d 0x2be2ae85ab09ea 0xfbc43084c70715)) (q (w 0x28d46b68717023a 0x15742d584f5181a 0x105440580b6823b 0x151467e811f0b8e) (w 0x20f410c850b0a12 0x225c44e881f1022 0x16ac27a811d1132 0x26ac26f40b78aba))) (q (q (w 0x151420a84bf08f6 0x225c24d84571022 0x32fc26e8f4d03e6 0x16ac2ae80b7074e) (w 0xc4a481d709ea 0x38401a80150c66 0x13405980030262 0x320420a8c18809b)) (q (w 0x86428485451ada 0x204450c8e57107a 0x21cc43e82451442 0x2de2d584f510ea) (w 0x23c4ba804d124d 0x32fc0578948809b 0x1b9c4398a190c66 0x248405680b6815f)))) (q (q (q (w 0x1b9c3198961015e 0x157405b40ad9836 0xd40568014815f 0x25d4001804d0166) (w 0x23c05980030496 0x3f4c0788026802b 0xdfc13f80d114fe 0x6cc0ab40359daa)) (q (w 0x20644d68f530d22 0x9d453c887510e6 0x252447f84f505a6 0x3fb4489892712c2) (w 0x3b40018729006a 0x545b28ebd002a 0x52026c015001e 0x134047409f813e))) (q (q (w 0x3e7c1468fce809b 0x1ca475040ad9912 0x3465a680148167 0x3d4c40c80b31ca5) (w 0x13d460d86e710ea 0x3b402680d1003a 0x21d406d40b3802a 0x7240688f531032)) (q (w 0x27c059814d04da 0x3cbc02688e70006 0x3c00a80ed0006 0x338c62040b3802a) (w 0x21d44b080ed1442 0x7405988e70dce 0x5404f804d1836 0x23c04f80030496))))) (q (q (q (q (w 0x326200acc1f0007 0x43a4467401d8a4e 0x27e6398dd0809b 0x244c059c1dd11fd) (w 0xc7c064803881a3 0xb840db40db87b2 0x244c65088fe81c3 0x13d42ae8d10823b)) (q (w 0x29440e181f0823f 0xa145ce8d290cc2 0xbdc1bc83bd0fe6 0xef469441218006) (w 0x199c32341238006 0xdc40a484790042 0x1fb442b8759101a 0x13dc3be87810ebe))) (q (q (w 0x31c464b85110da6 0xfa437b840718b2 0x8140308ce30006 0x22cc2ae8ae08043) (w 0x4292092c9611292 0x19a426c41358186 0x52600187430d12 0x2b52055c1650155)) (q (w 0x55e17b808b0036 0x33fc4f582050b79 0x21d42b4856514d2 0x56e27a86e915c2) (w 0x2ae67f817b0155 0x208c4d687d71c66 0x2720c1c6231036 0xec40c1850d08b2)))) (q (q (q (w 0x18427a80030442 0x6ce094840c813b 0xc13c830f01a5 0x17ac04e815a81a7) (w 0x1f5c055409d834e 0x27431186d919e2 0xec4001822109ea 0x244c0c183af043a)) (q (w 0x239c49c80611842 0x23fc4b788b30a9e 0x524396874312ea 0x99c311815703b2) (w 0x8840699099011e 0x27616589490006 0x19d453f83551585 0x1ec47340ab84c6))) (q (q (w 0x1ee0ec89611166 0x2ae00187430155 0x99c311815700f6 0x3424489407b8006) (w 0x34e4ba896111fe 0x86c26689f3022e 0x1ec13c83d30586 0x55c0ec872d0e86)) (q (w 0x421400182670c46 0x11244a4809d011e 0x103a03dc0031486 0xf7204ec133078e) (w 0x1ba443a894909ea 0x3d4c84c80f503b2 0x88400a808f02ee 0x24e207ac07b0006)))))))) (q (q (q (q (q (q (w 0x25b445988e71e76 0x13d47a9881910ea 0xc1bc8328822f 0x1d0c17b826b105a) (w 0x23c11081170006 0x1ec00a89490006 0xc3a1816d01ea 0x3d65678002802b)) (q (w 0x9e4187828f08fd 0x5208bc0030276 0x5600181171486 0x5dc27a812511cd) (w 0x1ec28280151292 0x1d0c3348263022f 0x268c01041258006 0x33fc4f58d35030a))) (q (q (w 0x25bc459854f1eaa 0x544b0896d11fe 0x212c4288a691442 0x21cc4d68a1910f6) (w 0x1ba443a887d107a 0x8603d817703b2 0x844748e6b0c09 0x764374887b1096)) (q (w 0x8603d81771ea6 0xcdc0db830b00b5 0x252202dc1211bf2 0x45c047805b0042) (w 0x540d0807b024a 0xa7a010c0f512ea 0x99c31687431502 0x153c0a1405b8006)))) (q (q (q (w 0x3d4c47389611166 0x157459b8a34822f 0x46c1cf89610b56 0x45c17b8411156e) (w 0x5400182670e86 0x540d0894900f6 0x18b43a18a81144e 0x8402d800304ce)) (q (w 0x3cac12480cc822f 0x289c27d82c90e1e 0x99c31687431502 0x1a546f240cd8006) (w 0x1c32090c8ff1eaa 0x2a04513811706aa 0xc133862d0e86 0x8402d80cd0cea))) (q (q (w 0x25d407a807b002a 0x2bc371402181ea 0x3360bb908512c2 0x45e00182790699) (w 0x141431980cd1291 0x54010811700b6 0x16e07a897500f6 0xcb2066c08b0379)) (q (w 0xc7aa834d02ee 0x23c03d805b210a 0x1d0c0108279019a 0x3d44ba80150006) (w 0x28c200ac0031486 0xc3a1838914ce 0x2d947b38015802a 0x16e00184db0043))))) (q (q (q (q (w 0x25844ba811f0419 0x114475c86e910e6 0x5845d480911ee2 0x4274206826503e2) (w 0x2e745d581a1009a 0x48c04580ab1486 0xde41de87f3050a 0x23c5b2805b0042)) (q (w 0x860018743002a 0x1d0c7ac8c050d3d 0xcea02dc0030712 0x2a1c0cd80fb0972) (w 0x16c00187430416 0xc010827d05de 0xf423b899c8043 0x33f42a2824513a6))) (q (q (w 0x157427a85ad0862 0x35b451a88751022 0x21cc50c87170cfe 0xfa44a485ab0dce) (w 0x253202dc1d90006 0x764373805b015e 0x19a45d6891280b7 0x8400a841700b6)) (q (w 0x258407a80030e86 0x258464180f512ea 0x3ae47a9899480b7 0x2be7a9859680f7) (w 0x3362d7867f168d 0xc521805b0155 0x1d0c01a405b811e 0x421201ac003046a)))) (q (q (q (w 0x34a07dc1a10146 0x5446788ff05ae 0x16c07d80350156 0x23c07a80030042) (w 0x244c0e28dbc8043 0x25d44b088ff0b56 0x845218002806b 0xa6c0228cd68043)) (q (w 0x21d443e8a6918c2 0x2b8437485690aca 0x9bc030852b09ea 0x16e2248c68808b) (w 0x9bc03d8045808a 0x252448984f50a56 0x308400a804d11ce 0x233c4b788b30042))) (q (q (w 0x170a03dcc77002a 0x18841198b8303be 0x4ec3a285a909e2 0x11445940d38006) (w 0x7743744045802a 0x34c63489390a4e 0x5411e896d008a 0x4a45e140458042)) (q (w 0x114610891281a7 0x84473896f1292 0x233c03d82b103b2 0x3d44ba4015802a) (w 0x307c04780ab002a 0xc52180030042 0x2b5a001c0211d7a 0x25ca00ac2670c46)))))) (q (q (q (q (w 0x2740da40218006 0x1163a6826705ee 0xc493852112e5 0x2ae1bb81b280f7) (w 0x641728d1f00ad 0x15e00189731166 0xc489800112e5 0x31a437488750062)) (q (w 0x112402b8dcd009a 0xc6224909911ce 0x1f1438b8547092d 0xb343bc8ae71a72) (w 0x18246248cff1922 0x29a44288a19135a 0x21cc1b5836d147a 0x347c5ee8a7d10ea))) (q (q (w 0x6429580610dce 0x25bc4ba88b311fe 0x239c01881d912e6 0xb841d1404d8006) (w 0xcd41ce8057866e 0x28843178b331ab6 0x249c1ae88751226 0x1840fc8d230dce)) (q (w 0x42644b988b30a9e 0x1342f786890892 0xc473803103b2 0x2d2a018c08f1292) (w 0xc6018804d8e6a 0x306c0ec80450205 0x3d67448874808b 0x347c042c0851225)))) (w 0x11401880210032 0x249a081c01d11ce 0xb543614117984e 0x8fc6890c46)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,253),(2,1801489334609272867),(3,4464472393944639283225),(4,140203437547703),(5,218257487732787),(7,2089195),(9,1013427027637010588),(10,1040437629076971656),(12,15704498285),(14,127001713909845),(15,475423985896396474798473650241),(16,124),(17,224855228514332),(19,70729097265500169579045018),(23,31608652914097814383393942218866687913352927346709),(24,1040455223209263256),(25,6936818044912278986904),(26,628941246665880133005677912120),(29,13020446739),(31,959376684813295778),(33,117582129842008784969932846),(34,8523409170934138347573),(35,64079857656643871738970264),(36,127008626384985),(37,8744711555226547888280),(38,17114652897),(39,100067571908760),(40,9445804951658791977133),(42,12885893177),(43,1058466871261806682),(44,7859177766046473199769),(45,127004868288617),(46,8671005645374336860327),(47,1873567268337016885),(49,110513872101557),(50,4686035980413466746918),(52,8781708627814798188713),(53,126458602782810),(54,8781713157805590405275),(55,990909029500158114),(56,299608995816468067364255277081),(57,67707705116723724418359449),(58,13872960416272272072759),(61,208922914324533),(62,116558635663509),(63,71032730740510171787002023),(64,70126220946830974633975961),(65,127008828219545),(66,15503401018),(70,1711506411899158619),(71,120),(73,14093884488297558581339),(75,105565331324985),(77,8707921660866949849258),(78,77379554359465331914047647),(79,7859231820238124654761),(80,1711436585058967629),(81,7416460412427028340857),(82,2089024),(83,869297544567791780),(84,13909853954454651879549),(85,77378853383192179748634781),(86,579414578224627323080579235992),(87,108208232855467524445503592),(88,70730277942701925367758938),(89,1697957123600113720),(90,990897481943547994),(91,933445176927096135124158971989),(92,8670816494189718904986),(93,128108541313192),(94,42540123662981708562307768712525512878),(95,8523413686083470680233),(96,1157564759124213952),(97,102814874558554),(98,69822882538654761886326950),(99,8301976191606438830216),(100,102815008776282),(101,13872987476909075267705),(102,38387859366772655251906616),(103,513188016849361684836823841906203453521976),(104,1697959326314913848),(105,633893309792395880102490472622),(106,1693419986854879257),(107,1013416030708678809),(108,5192886189328821814446990990622888),(109,1058466871261904986),(110,579425761673960989393551065144),(111,299612622741500858894458986521),(112,129205703753818),(113,22971952030670855738851349),(116,1153045213960568988),(117,633897239871364909556301258915),(118,2089050),(119,60149757574452521456090038366347034652),(121,1053958874459881561),(122,13909408031564108570648),(123,9445746386169253576856),(124,8117526769114331381850),(125,67707668187201282421760089),(126,1040448625334198434),(127,4543804502870746586786549281783956),(128,127007888834741),(129,70730683856644337004650581),(130,113943656845655149616971807),(131,7859231816389833957545),(133,7018411948854286449054533474811925),(134,7748766872050925800996781045530665),(135,8670929080880995778709),(136,15772475579),(138,14094132197272448720961),(139,126944295181286248085381173),(142,1396218151281090616),(143,129208119795865),(144,579425459885146893555803824187),(147,23576414872910430543773720),(148,113262651236539),(149,115463041669793476415594524),(151,1062978717226328154),(152,123159530889305),(154,61662338099345284744323162),(155,13490307225),(158,8707921669663378333786),(159,314474552194252843708808880181),(160,1157554312018534575),(165,1315111021220003877),(166,8265096208206560698422),(167,53175367128029112304420964251843616821),(168,869298094457921684),(169,4706088541220902511881684694409369),(170,1396218151280582712),(171,70126220834236586574348457),(174,864792845495894168),(175,123158725328985),(177,1058448727910678691),(179,314474551308705530535108558868),(180,69787045954245099477025600059384274988),(187,126457259958377),(188,527420492111709025672134721700),(190,15906545869),(191,497709930947489960241403314340),(195,17114603707),(196,1032282),(197,873794546320072857),(198,5152207464524449711865793783029896),(200,574471885933533171827502031001),(201,15772475573),(203,905329640255955102),(204,17114292320),(206,1062973220608024745),(207,1040454673452965977),(208,123159530635353),(209,127007821332569),(212,628941246924170595880886648891),(213,1044962115263864905),(214,1040456320841867433),(216,15503573150),(218,1040432681274646686),(219,13557252186),(220,6166585411447797499450269177774088),(223,8301904131263621832864),(224,120959836307546),(225,855785096552456355),(226,15033630809),(227,7822320312739561152576),(228,8265096213704118837312),(229,6789194545579406164120),(231,8265100722255575720089),(233,8560118012050081652872),(236,12215287865),(237,945853897682213227702101172308),(243,1715994615545528441),(244,1925246),(247,71939794188730202393526444),(254,4612231011160864235561),(255,126451958227017),(257,126941897095516477280682037),(265,1058473471284469929),(266,7527140876318724554900),(267,8707921657017383936172),(274,129206173687981),(275,14020088499305101828141),(277,9445800440359965671608),(278,869299193969549478),(279,9445746381770938720409),(280,4827797863493861211727622019834024),(284,1013424828076974261),(285,105563317805113),(287,70730720777161778232909986),(289,1148541613528064169),(290,13909417042062166655007),(291,945824576286783625665051852824),(293,123159530381401),(296,129206375243866),(297,117582129842010983993188398),(299,990909029634605204),(300,120958829715546),(303,869297544567799967),(315,8154023897060476420152),(320,1013427027100213401),(323,314473343563617153160065802296),(324,864783497633407033),(325,869295345343258793),(326,842272647731691668),(329,633897239908258405401644105921),(336,309508586679025420711510655004),(337,84629271813875194875027476),(341,89464975092337560468635673),(348,114859316620743559686299693),(349,105565398179897),(350,38387859321730609516609591),(351,206723219898520),(358,115463853326546462927396911),(359,1878069770197835836),(362,1071984270166532259),(365,38388006810105460289937467),(367,77379960358976687502172329),(368,129206240960602),(369,129206509461594),(371,123709890928730),(377,633896332808047295014534291546),(380,123709890469978),(387,959370087005331609),(390,121510330343514),(392,15495828021902727290906),(393,121510330736730),(394,115464222261397151128420383),(395,113813078171738),(396,490950638130667548),(397,873801142919979098),(398,1711436583984865309),(399,14765211738),(400,15772115107),(402,4612231004565740724277),(407,8518926508086191019344079694069812),(408,8301994199407677218969),(409,8670992148869508694197),(411,14765604954),(412,927853687049044059),(414,9298167940975871361115),(415,11364329362076512714772),(416,140203504967873),(417,9445746392767397363895),(429,4259935082890376304497749079219058487576592412),(433,1058448728917385385),(434,14764687435),(439,22971952030670855738851356),(442,8518926508086191010336330683514932),(446,112162871140533),(450,905329639316308121),(451,869294245160394905),(454,71636271232045709136306329),(457,1013416031715500185),(458,1153045213960806572),(459,14228742341),(460,1013427027905618080),(461,633901471185425953764293410992),(462,123709890592858),(464,17114603703),(465,990898583200088154),(466,959376683940855961),(468,8523323608043005337778),(470,1720444884026400815),(473,7647102304213958635494433285324908),(475,1720444883556556847),(476,127001713975385),(484,64382458077957500022628501),(486,5152316418058797682647630043562154),(490,129207381893210),(491,933445177628072409375164596248),(492,129207381909594),(493,1693479915003781176),(495,1711473424000327788),(496,120960574881882),(497,8670929084730360348836),(502,990904080758308954),(504,1071986469458370723),(508,633897239908258390006736224430),(509,63477776791288041053209079236419879000),(510,71939794188743396600021082),(511,71939794188746145781997658),(512,71939757250209357705502881),(513,119999095960961862156607506),(516,569508035374402786927337349256),(523,1144037462735388731),(525,63478283581624862100347901476275224600),(527,1071986469458436186),(528,1711496509650378811),(530,71939794188746146251808937),(532,4612172461069321281586),(534,15772082357),(554,38387859380283454134116408),(557,71939757146614470708412578),(558,99135754527523827859398681),(560,1878069769794920477),(561,869298094457921700),(563,8117526758670178992284),(570,140752589652175),(578,1720514711672799414),(582,5152311464787409479628646175801440),(585,9371765736944067092537),(588,8707921676262193103024),(590,29017651170518961557438492),(595,1058473471284715696),(608,37783396443447942565027896),(614,123159329726664),(618,4787230567800429794666843515183266),(620,9445804952208480411817),(627,9445804952208547635401),(629,563009881905659932),(639,14757800629119163580434),(647,114859316620719919984951341),(649,105565331071033),(651,846779546229661850),(660,38387859353258007676518462),(668,905329640121507961),(677,8301904131263823159449),(679,12215287859),(696,554655475281256294368719102104),(716,990909028694925477),(724,1013430875927879833),(731,3542202753600092225566),(733,990909029768667298),(736,309521583406484639259858272312),(737,9445795942808658911405),(738,8301994206005082628265),(743,1747465382212231196),(744,1693479915003781208),(751,9445602264933595521193),(753,990909029500231842),(756,7121285485099551572116),(758,12544200351321898524740),(771,9408708775136439107737),(772,208922913775708),(773,13909408017268712341533),(775,69519433296866425078251576),(794,29017651170518961222033452),(795,7527113854721564467354),(796,869297544567824553),(797,869297544567791779),(798,933445177628117448670375747614),(802,7951638009809082923635990128345118),(804,105563922063512),(817,107213927809189),(835,140203236073635),(845,1058448729051619482),(850,4686017990757257322551),(851,824258248953847956),(852,139642339319867),(853,309521583406349527972099579929),(856,1693459025222377560),(862,130307229188256),(865,15503474841),(892,869299194237984938),(914,933445177037821636662268747858),(936,213859441066002),(938,216058464321554),(939,216059135492124),(942,220457182003228),(944,229256563884124),(946,3481897),(948,3547457),(949,38388006954229444257472567),(950,1144019870952112191),(953,940872817863847750216039440414),(954,217708402933788),(955,220457316237342),(956,222656205258780),(958,213860246470686),(960,217708537167902),(962,227055728476210),(966,3219733),(972,3514649),(983,3219749),(986,873802793664045225),(990,1711436584052072507),(1000,3449141),(1001,12175328522440708546626),(1006,3449143),(1024,4612231011163078885432),(1026,3481929),(1032,3416411),(1036,229254751731762),(1047,528169410950154573952685046749119635488793),(1049,1071985919098699949),(1050,7121298999747328417952),(1054,3514721),(1058,15237474515781641756713),(1061,3481959),(1064,3416427),(1065,1693419985244192809),(1066,3481963),(1068,9445804952206936760491),(1072,4095654622004349616158),(1078,123155503849561),(1091,207266331328572),(1098,15772180658),(1117,93694038668630720015310857),(1130,855785096552505507),(1131,93091752596224042141425684),(1155,9298167936026592124982),(1191,123709353795741),(1204,109959283810407),(1216,89464975092337560468619289),(1217,9372081013107238641757),(1222,864791195288543289),(1224,117111143178393),(1228,96718529974004236287385648),(1229,215509513912350),(1231,31132717844420014532444178),(1232,1711436585125814325),(1233,1720444884026351671),(1238,3383607),(1243,2878034374362090684444),(1245,84119552073767),(1246,9371900854832250650687),(1248,13020651699),(1261,36573843348960916988665881),(1263,1044945626616635545),(1266,905329640121639065),(1273,16040911006),(1277,767561212363858469187100270645),(1281,1058449279075770522),(1292,3383679),(1295,8781695141208057634979),(1296,3416405),(1298,131405465313438),(1304,9445602263833614033056),(1305,140752589496480),(1306,1720444883154198590),(1307,1148524020402397338),(1310,3416445),(1311,3121529),(1312,15571148953),(1315,574474001295427046650863141000),(1319,1157554312488698058),(1321,210015244378174),(1324,8744797139563191902377),(1325,3449209),(1327,120960574922953),(1330,544975689837912084),(1332,3416373),(1338,113262516822174),(1339,442392),(1346,873804443334140073),(1349,11363446581224343371796),(1350,126457663258821),(1351,71939794188723605458084010),(1353,869297544769216676),(1356,9445602264933125660832),(1360,4686036005156035461182),(1361,58639839042330630196314265),(1373,1153027620096835743),(1379,9298113881829974696000),(1380,121510263562434),(1381,13825925294),(1383,2089153),(1389,9445746396615688069279),(1391,1711436584052072501),(1392,36573843380487764587225113),(1395,213310356422684),(1396,11363739320698083385380),(1398,623979815249778180857485541525),(1402,13208440772759567261734),(1414,1693419986049572889),(1417,70730646814520908402647144),(1420,93090424309049696622772249),(1424,855787295844262058),(1425,11363757335096324431908),(1426,4612231013362907709496),(1428,4686036005155095937084),(1430,855787295844245658),(1433,1071985919098577069),(1437,1720444884026400827),(1438,1720444883556638767),(1439,36573843380489414056230980),(1440,14020534418896909189245),(1443,4686017990757257560120),(1451,15168135351),(1455,628931575333132726761755623594),(1456,7121289988698977624212),(1472,38387859321729511347200025),(1475,4464580473187998277668),(1476,1076488965346123938),(1477,1071980419862765737),(1479,14020088496006164389941),(1484,574472489105044779997573963912),(1485,8781695137907845111984),(1486,123156108107928),(1489,1720444883825385566),(1491,1711436585126076507),(1495,71335294344894647226482863),(1503,1720444883153903647),(1507,1711436584387518493),(1510,15906726044),(1512,16040943774),(1513,490950638600290332),(1517,209465085984824),(1518,4612231013361833705528),(1524,8523251548799699968169),(1527,15772065955),(1528,1720444882952609847),(1531,93696437038120666986373161),(1534,1071985919098699932),(1535,1071985916481134748),(1536,67707225415796216883257401),(1537,819747501359702073),(1542,1720444882751332383),(1544,105565599555647),(1545,14094177265709348806766),(1549,105565196853305),(1550,15772082339),(1555,126941897095547263807578165),(1556,13624737989),(1560,38386272807148185243189276),(1563,123159329734856),(1567,113262651236535),(1568,1499160),(1582,6166585411447797499451368689418248),(1583,1878057675569782834),(1588,109962438058089),(1593,13490364595),(1594,213860716535842),(1600,1720444883556851791),(1602,13020446879),(1604,12215083160),(1608,11437553349376742957087),(1609,1693419986855043128),(1611,115465402853035462873514063),(1614,13020618914),(1615,127006546583735),(1617,37783396411918896480059445),(1619,37783396443445744883900445),(1620,1711436585058607149),(1622,1720444882952659003),(1625,1711436584387567645),(1628,14295400541),(1630,1396182409099534389),(1634,13208440771110232670287),(1650,1153045214430503065),(1654,13490307230),(1672,8377100688286760867958216534483026),(1674,116556621914203),(1676,12544920927262277804052),(1677,1062978719843836079),(1678,115463853326510728799469615),(1679,37783396461460141648576565),(1682,1720444883153936415),(1685,4464580494080934035506),(1688,4612231013362437890104),(1690,11437553313642615029791),(1691,123709018349721),(1692,1751970081485447198),(1695,140203236270267),(1696,13355938164705535516714),(1697,115457101678586854822494238),(1705,8301953673608906080437),(1708,123708548587673),(1709,12544348970109601751060),(1711,1711436583985127484),(1716,9445602264932588757152),(1717,210015244001311),(1718,210015244501039),(1719,1376313),(1725,1013431426489000113),(1727,1720444883825385534),(1732,1062978720179380399),(1734,1040437629345521833),(1744,490950638130528284),(1746,13020602547),(1749,139653682085999),(1753,140752589652169),(1754,123153691680859),(1756,15906611389),(1763,120960574726297),(1765,124808261599429),(1766,129208119910569),(1767,77378779596215884910428319),(1768,7859231815839272812713),(1769,11806407135271785529389),(1770,126459072594120),(1775,1711436585125814331),(1778,1693476617408675961),(1780,11437526296993122934822),(1782,102763306749625409194270793),(1784,1711436583582310429),(1786,8301904132363133493417),(1788,15436701896),(1789,14093884482799194873911),(1791,15503646901),(1792,12986998773583127879712),(1796,878300893853974677),(1799,69822587354719135307448483),(1802,83571004612693),(1810,1720444883556900943),(1815,106390158162085375443140688),(1816,9371765728147974070329),(1817,11437553315291949621286),(1822,1044962122311131302),(1826,842274297670394025),(1830,1135030266232471725),(1831,14093884482799194824759),(1837,864788446912536744),(1839,1153045214430503071),(1840,105563384913977),(1844,8781713156156255903913),(1849,1711436585126027349),(1853,8301953673608906055849),(1854,140203706294465),(1858,815249400968618132),(1860,15385147557460872699928),(1861,71335294344902343740719266),(1863,123709890928812),(1866,100066162573461),(1867,1035932929870848162),(1868,1720444883556589615),(1874,8744752085973725454484),(1876,17114603710),(1881,71335294340409189943607457),(1882,71335294173754012357468323),(1884,126455112474729),(1887,115457101723629448165965854),(1891,112163139592379),(1893,12080586809),(1895,846779546430947482),(1896,520004628351200906427196130107838102470712),(1897,7748821399743546596121815091208248),(1901,1067482319404376277),(1914,846777347407683748),(1915,8707921676260649328809),(1927,869298094726373530),(1930,96718677547956825762471968),(1931,900803496478711893),(1938,13825851545),(1941,1144045712696983711),(1952,1040448624059105429),(1955,123159530414173),(1961,15705358435),(1962,128658296529007),(1963,1720503715952058430),(1965,1711491017931202668),(1967,918840439138066596),(1972,8781713152306824356016),(1974,13872816334623797616744),(1983,105565196886077),(1987,102265185853589),(1989,7121267470700773654676),(1994,959373385405841557),(1996,100616992211102),(2006,100065759666233),(2008,14094370921041806483550),(2012,918837140468826260),(2017,1144028117624897718),(2023,70729097265500169176367258),(2024,824258248953856148),(2030,7416419876181554569379),(2034,8486457146986680074329),(2038,105565600006207),(2040,15168102581),(2051,113262651121822),(2057,1013430875927879839),(2060,15503630499),(2070,1720514708115996782),(2077,633893007081312119729128022171),(2078,120960574529689),(2087,1058463023441027221),(2096,8634085149369223168093),(2098,959372836052836505),(2102,1693437030895910965),(2111,1711491017931202620),(2112,116561655308377),(2114,1008922878186299481),(2117,1720480622986649694),(2124,116561655562329),(2126,9445602263834016735392),(2129,4612231011163079114812),(2133,15772115127),(2159,15385080012813586153546),(2161,918840439406518426),(2162,11544002637),(2172,756688308402659385),(2177,11476992165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d401080010109 0x112408f8c690dd2 0x239c02281030062 0x760478949003a) (w 0xeca018c0f50dc5 0x2f3433c8bd1025a 0x6741338b8b0cbe 0xd3c13b40458e9a)) (q (w 0x1d3409d822f0bb2 0x3d66ac8c1a810b 0x175c18f874d0c91 0x3682081c4f11b66) (w 0x182428881f50c66 0x40c2ad839d164a 0x22cc17280611ab6 0x21d451e8a21194e))) (q (q (w 0x47e00189730dc6 0x22c6ac811711fd 0x1b8c52d811f022f 0x45a08fc00312e6) (w 0x22cc07a86e514b6 0xc4b9811f0a56 0x18240228926822f 0x356c081855b064a)) (q (w 0x18443a8a21147a 0xc4b988b320da 0x244c09e807a808b 0x474485a9096e) (w 0x21d4564843d147a 0x5c373846f0882 0x25cc022809501ea 0x45c75c861309e2)))) (q (q (q (w 0xc00e88e712ea 0x244c77b80da808b 0x28f4000807b171e 0x3d6001892712e6) (w 0x22c47f813f13f5 0x12dc49380f50fb6 0x1104564843d0b52 0x14ac459801708de)) (q (w 0x45c3098eb9008a 0x744b688e709e2 0x116001897312ea 0x1dd41b5882f17b9) (w 0x9c4139800b0ea2 0x2b844ed8d2b0856 0x29a45108ca71bda 0xb9429386e310ea))) (q (q (w 0x15e421780de81eb 0x2c942ad805681bf 0x51c57a896f17a6 0xdac5738c75028a) (w 0x25cc36b88d71632 0x15e001806105ca 0x30e0618bcd025d 0x156c7a98117863e)) (q (w 0x37c02b8ae101ea 0x25b42dc80611a32 0x212c5348a21194e 0x21d4000891310f6) (w 0x5dc49c85270dc6 0x87a02bc00312e6 0x2f340f282651ad2 0x2bc17c839d1d8e))))) (q (q (q (q (w 0x2141cf85d909de 0x350c3a6813b1a6e 0x309c1db8c91124e 0xc404581d911fe) (w 0x26b448980571166 0x296c000884b1432 0x1b8c43a887b10e6 0x1140bb89390a4e)) (q (w 0x239c4b9897512da 0x116001801d0b72 0x153c13780091225 0x64214805791ce) (w 0x3b40078f5312e6 0x2524001801d008a 0x159c0458102803b 0xc3c1c640458ab6))) (q (q (w 0x37e0ce808584ce 0x23a027c04f0689 0x1a241ff401d803a 0x49c1db88fe81eb) (w 0x11240308f0f12da 0x91464b8511025e 0x25d42518e011c5e 0x29432f8bd3093e)) (q (w 0x1bec1a7836b0c66 0x20f449386ff0c12 0x288451e84611432 0x21d4439887d064a) (w 0x328c64985231226 0x239c4b98f4712c2 0x2964a48003003a 0x29205fc1ad017d)))) (q (q (q (w 0xb3447f40a59d96 0x4bc0308f0f024e 0x91464b80b70a22 0x2f4c4ba842f1c02) (w 0x3c1a7836b0cbe 0x182437f86fb0c66 0x118450c89ad107a 0x249c4898a21147a)) (q (w 0x328c43a887310fa 0x239c49c86e7064a 0x42144b98f4712c2 0x76001801d014a) (w 0x5400d80870369 0x2524765801c802b 0x18617b80be803b 0x52043c5711e1d))) (q (q (w 0x74047401585ee 0x13c431086c6803b 0x111c8038b9a814b 0x188480980bf93e6) (w 0x560308014823f 0x18627886210461 0x2ae27481390155 0x11bc21b903d0055)) (q (w 0xb9c31180170102 0x170c747408189e2 0x1d34310811f09e2 0x94c69c83ac8247) (w 0x397c01c4125981a 0x49e747874d08a2 0x124425e844f0671 0x35b45e9810910c2)))))) (q (q (q (q (q (w 0x11541138a350a92 0x49c4b085610b56 0x286440886330bf6 0xc745998d8910e6) (w 0x11c43728875147a 0x233c0fe89130caa 0x642f7865f0d12 0x95a084c00312e6)) (q (w 0x2584142806115da 0x156c2b0839f11fe 0x249c56f8203184e 0x1b432b86550212) (w 0x21d452d8913147a 0x233c00e86e503fa 0x6434485ef0cbe 0x18602d800312e6))) (q (q (w 0x1d3409d909d1e49 0xa8c14a81b880db 0x114403688b30022 0x1d5c3e587a90256) (w 0xd3c1b589390ef2 0x1e644b086fd023e 0x15b451e87651432 0x244c2ad85610ad6)) (q (w 0x21d443d887310fa 0x25cc37281fd164a 0x1b600183e9119e 0x9945cd8abb13e5) (w 0x47c0918e8f1b72 0x1b602d806c8213 0x222c52d805b0dc9 0x18403689271342)))) (q (q (q (w 0xc473897312ea 0x643448e6880c3 0xfea036c6230cbe 0x28f45d385610cbe) (w 0x20f44398a1910ea 0x129c61b412390fa 0x49e32f80190932 0x84c16a8c850361)) (q (w 0x4ae311844f0d12 0x26dc2d9867f0e2d 0x32a41668c910ad6 0x28644d6831d0df6) (w 0x25cc43a8873147a 0x6ac373412d8006 0x4ac49c896f025a 0x188c4b9806d0892))) (q (q (w 0x1b6001801511fe 0x24e429681230dcd 0x1b44b085ab0892 0x25d44b988e704ce) (w 0x1b600180610c46 0x28f4299805f14ed 0x24e400c807b17ba 0x3dfc49384490256)) (q (w 0x25d4036800312e6 0x36a02fc8e700c2 0x7ac09a40619b12 0x36c3358bcd077e) (w 0x18400c406d81ea 0x3394459412d8cbe 0x18d424e84a1000e 0x2c9437e836b06da))))) (q (q (q (q (w 0x21d44898a3d025a 0x24e4634885303fa 0x16e4173874d023e 0xc46789730a02) (w 0x197c07a8018800f 0x32441518a7681eb 0xd6c4db411f9ad6 0x15d4066863d0ee6)) (q (w 0x28644288b250aee 0x28f437e836b10e6 0xc4b986e510ea 0xa544c08c40819b) (w 0x324408f825511fe 0x1b44b780cd005a 0x1de43e584491272 0x26b43cc86fd06d6))) (q (q (w 0x15dc51e87651432 0x21cc43e855b0aea 0x1b94592887510f6 0x25cc07a896107d2) (w 0x105c489805b0006 0x17c47388cf000e 0x13bc0584007803a 0x113c52085d51912)) (q (w 0x1972016c4510256 0x1d34016405b85c2 0x54311801d05ce 0x1d5c322896e805b) (w 0xb342ad857500da 0x28644d686fb177e 0x21d44398913147a 0x1b9c68f836b06da)))) (q (q (q (w 0x24e4093852d17ba 0x23fc01689610892 0x25cc3118267002a 0xc02f88e7000e) (w 0x1b2c0a08e5a800f 0x195c31084f1014a 0x287a016c5ef0d12 0x32418d89f30be6)) (q (w 0xc3406d406d863e 0x1a246c483fd014b 0x8dc13440b18bde 0x14632b80510d92) (w 0x1884266885901b1 0x1a2432b865500a2 0x14632f80190bde 0x18463481fd1225))) (q (q (w 0x197c46782e7005a 0xb600189730032 0x25cc01680c100a1 0x6bc574402d8006) (w 0x249c4898c111332 0x1b6173806c81b3 0x1b207ac3ab029d 0x22c0e2406d8886)) (q (w 0x3d447f806d023f 0x1b943098c6901b2 0x22443e88a5b0ed2 0xb44d08bdd1116) (w 0x25cc46789271efe 0x17c47385fb003a 0x175a016c003000e 0x20427882e7016a))))))) (q (q (q (q (q (q (w 0x133432a406d803a 0x188c0d540818d8e 0x40308912816b 0x2f7443a865f0032) (w 0x1b449c80b50dce 0x3dfc473801d05ce 0x244a030c00312e6 0x197c00c82870162)) (q (w 0x24e42968bdd064a 0x3dfc03089610892 0x1c0168973124e 0xc02f88e7003a) (w 0x6ac49c400792ea 0x21d437286130892 0x61c48980011a3e 0x239c00c800312e6))) (q (q (w 0x3c0018973000e 0xee4373402d800e 0x1584304888b14b6 0x3b44b9802d12c2) (w 0x1c0078003000e 0xb63108108800f 0x17e27882931b65 0x17c7598dcf17a1)) (q (w 0x3a3c2c8866d04ca 0x13a4803405f9b66 0x1d345e886c70d92 0x672036c0bb00c3) (w 0x2c63a68db31db6 0x2f342ca81390d79 0x7ac7638a8e816b 0x3667b483f909de)))) (q (q (q (w 0x32f207ac39f1979 0x38401d41098e2a 0x3860c581528077 0x49e06d80c30d35) (w 0x4a4095c2e3036d 0x4f2096c0c3068e 0xada097c3130cd6 0x42430241358302)) (q (w 0x10403385310b8e 0x127c09a816b1516 0x29a44db85750df6 0x21f441e887b1096) (w 0x1ebc3c68a3d178e 0x34d43bb80051336 0x286471283b7135a 0x1b9443a881910e6))) (q (q (w 0x2e1a033c00312e6 0x19c1b586fd040e 0x7428088ff0a9e 0x28f4003896d11ce) (w 0xc4b986e510ea 0x4bc06190e280cf 0x2d1c2d880cc8213 0x25d46d5896f0032)) (q (w 0x1d52066c00312e6 0x17942f3899b0076 0x153c03383b71a6a 0x4247638a0311fe) (w 0x74066812f0186 0x21d40008913135a 0x21cc50c8e2511ce 0x25cc003896d0dca))))) (q (q (q (q (w 0x91a01dc00312ea 0x127c71785cb0a62 0x89c049868517a6 0x11542d58561174e) (w 0x20f45e38e250076 0x21cc43e8a3d1432 0x25b447386e510ea 0xfa44b98975000e)) (q (w 0x3d41a3403b8006 0x10427f84131382 0x1ebc002816b1516 0xedc69a899b0eee) (w 0x21cc50c89ad1c4a 0x21420484d4800b 0x99c00b830f070a 0xafc28780048083))) (q (q (w 0x23fc2a788190082 0x30c0848ec71406 0x29a40008913025e 0x239c00e8501147a) (w 0x25844b9800712da 0x110407040058006 0x10613383850322 0x32a42d880ef136d)) (q (w 0x6438b87190142 0x21446d5896f0c12 0x389443a8a3d178e 0x25cc4b688731432) (w 0x23fa033c00312ea 0x42436a85ff056e 0x26b430b8067000a 0x239c43a80011226)))) (q (q (q (w 0x1040e286e710e6 0xec3098eb912d2 0x1c4b68961003a 0x16001897512e6) (w 0x1b9c00285ab0245 0x25a41338041038a 0x7401d86131d72 0x25cc4ba800712da)) (q (w 0x23fa002c00312c2 0x244c2ad82bd024e 0x25cc51e800115be 0xeac2e0403b8006) (w 0x71404588ff2116 0x25cc43a88970dce 0x19e001892712c2 0x19c51e803b00f5))) (q (q (w 0x239c493896112ea 0xc4b980051efe 0x2b7c51e80668077 0x249c7bf803b0ac2) (w 0x25d44738961000a 0x147a002c00312e6 0x13a454684531c12 0x17546728db30272)) (q (w 0x74173874d0bb2 0x2ea01dc005000e 0x2447cc806100d2 0x1863a6805f016a) (w 0x22ca033c74d01b1 0x3a3c67281810556 0x9341338265119e 0xe7c03088ff00ce)))))) (q (q (q (q (q (w 0x2d1c7d8871b0cf2 0x286443d876512da 0x24e405a86e510e6 0x182033c74d00be) (w 0x2d40488bd107e2 0x100c38a82b280c3 0x21140a54069933e 0xc4437d803d0536)) (q (w 0x206415c89b70ad6 0x1e043d7806909fa 0x153c1db8c5f1336 0x19c2da806111fe) (w 0x244c640805f1272 0x212c50c89ad063a 0x296c51e8a690002 0x1b9443a887b10e6))) (q (q (w 0x1c4b688e7003a 0x143a6897312ea 0x25a201ec0030076 0x7401e8eb90162) (w 0xf6002800712da 0x2c9443a853b21bd 0x2062030c6e5168e 0x1dd423b853d0016)) (q (w 0x182465486410ad6 0x6451e8851063a 0x36e4108804e80cf 0x2a146d98395205a) (w 0x19c44b8d7f073e 0x67406f8f2b0882 0x18475c89691716 0x36ac7a9896f0032)))) (q (q (q (w 0x25b4473801d007a 0x1d344b98975000e 0xee001803b000a 0x2c8c072820717a5) (w 0x129485588ff067e 0x456f89a11226 0x239c4b98a3d14d2 0xc319803b124e)) (q (w 0xc7c0618c108003 0xf62dc82e71a86 0x9bc0b380991e29 0x249c4b989131822) (w 0x180438c404f8006 0x42ac47f83ab00ca 0x10c4128535009e 0x2cf418a81ff007a))) (q (q (w 0x21d444b86e50dce 0x239c28080010fee 0x16e44ba800712da 0xec7bf8927000a) (w 0x6001801d12e6 0x11dc2a0800b0f09 0xc5426287810b6e 0x1da43208b3d1746)) (q (w 0x221444888551432 0x25bc00c807b111a 0x239c0008dab1ea6 0x16e44ba800712da) (w 0xec7bf8927000a 0xcda000c00312e6 0x2b3c000400585ce 0xee001808c8017))))) (q (q (q (q (w 0x22c12e818b02fd 0x32c0e281370882 0x249c4d0888b14b6 0x3c47389730032) (w 0xd0c0aa403d8006 0xf439a84f1030e 0xa5c372816512d2 0x222c3e887dd14b6)) (q (w 0x249c7bf89a117ba 0x3c02b80190016 0x239c4b9801d0002 0x6001800712da) (w 0x3932003c0030181 0xc1cd400b8006 0xf60018906803b 0x2b1a021c0031305))) (q (q (w 0xc19e404f8006 0xa141458aca8007 0x20426680bc80af 0x1a242f78d890caa) (w 0x6000808e80cb 0x2f32033c5b50e35 0x188c26c86cf0156 0x1a6344874d04ce)) (q (w 0xfe203dc3bd1641 0x2a12040c0370d1a 0x15e1de80570896 0x22c19b81031bf1) (w 0xc4c015408585ce 0x2864086408d861a 0x24e43d88731096 0x35fa04cc30d0055)))) (q (q (q (w 0x22c04340a19862 0x15ac37d4087877a 0x231a055c5cf15ce 0x350a058c6170c2a) (w 0x21cc0828a191d32 0x35fc5e940b5874e 0x24c37240bb9ba6 0x24e464894d0c2e)) (q (w 0x1bec320855b06c9 0x377a05eca3d10a2 0x28f450c87690176 0x4cc3a68a328177) (w 0x17646bd8dce8183 0x32e099874d0732 0x3aa2066cbdb0dfd 0x13c407b85dd0226))) (q (q (w 0x404581d881b3 0x417288b281bf 0x2a12000c8e701be 0x37e2208445187e) (w 0xe72000c001011d 0x159c4a340e183ca 0x23e2072cba70df6 0xba077c8f70a4e)) (q (w 0xed4033402f8fa6 0xe741ea83ec80cf 0x3de148800081eb 0x2f72082c42d0001) (w 0x73c082801910da 0x2002084c00106ae 0x42448941139b6a 0x282084c0df124e)))))))) (q (q (q (q (q (q (q (w 0x25bc1b0835f198a 0x3d4c37e896d12ea 0x124418983d50032 0x451e827d1ba2) (w 0x43a091c913124e 0xea09ac00102de 0x3bd415481350032 0x9f40918113069e)) (q (w 0x21ec4258a3d05e2 0x1b9443a88731432 0x48e000810902ee 0x244c6ef81050031) (w 0x1b9443a8a3d0246 0x3e2a084c10902ee 0x48e60e88951f2a 0x2474461810d122e))) (q (q (w 0x413e890b122a 0x413e8122821b 0x33142ba80a08247 0x25844b7836106be) (w 0x182437e896d12ea 0x28f409180191ea6 0x43608680a19d72 0x714091c56106e9)) (q (w 0x4d607b897512c2 0x21ec425810d124d 0xf6c43a88731432 0x1aa4067410d8212) (w 0x28f46ef84a506ae 0x21d404589130982 0x4340848eb907b6 0x43448983570226)))) (q (q (q (w 0xf52084c1091d72 0x424010410d8626 0xc3418982148213 0x4de00080771b8e) (w 0x4f64ba80b30dc9 0x4f2090c12112e9 0xc4c52f413d8212 0x4f40bb809f027f)) (q (w 0x393c47f409f8002 0x21cc50c897512c2 0x10401a413d8dca 0x27c09e861302ee) (w 0xd60848913124e 0x371c6ef84a5019d 0x130443a855b147a 0x4241f4876d0dca))) (q (q (w 0x22ca020c00106ae 0x73c4b088ff0d56 0x10204fc00102ee 0x244c1ab809f0226) (w 0x23fa01ac109006a 0x26b44b688cf17ee 0x244c0c483db10e6 0x10409e89128083)) (q (w 0x42401080351d72 0x2447c3831e806b 0xb8408389268083 0x4173800507aa) (w 0x23fc7aa89a2800b 0x132411485b6813f 0xc5459d83a707e6 0x27c0028357195a))))) (q (q (q (q (w 0x28643b481890b72 0x16372887310fe 0x104002810302ed 0xb9c6e385191226) (w 0x249a002c001006a 0x3b4204fc0010b8a 0x27a067cddf074e 0x286443a8a3d1da6)) (q (w 0x25d443f876910e6 0x3f747ca409f8dca 0x5cc22080391fa2 0x27c0bb8013088a) (w 0x144a7809105e2 0x27e00080351226 0x1b9443989ad023a 0x15ac275410992ea))) (q (q (w 0x44e3de8ddf0ada 0x286471986011825 0x44c44588850fba 0x25d4493896d11fe) (w 0x7d40148441020e 0x253c08481770026 0x27c01a8913000a 0x28940e540058002)) (q (w 0x166409984751ed2 0x2a64277859102fa 0xa041818e7b0bbe 0x119a04fc00104ce) (w 0x40b9816f1d1e 0x1600280208213 0x10617380410a31 0x317400980111271)))) (q (q (q (w 0x8b46a9817b0052 0x4600082ef07d2 0x19e47aa84010bb9 0x1f1c008839f0e32) (w 0x22cc3be874d0472 0x253c74c8c81119e 0x19c045887b0eca 0x3ae437288731432)) (q (w 0x14489896d0002 0x1302008c0350082 0x244c4938357019e 0x21cc50c8a3d0022) (w 0x1b9443a887f0ed2 0xd402080051d72 0x344372401192ea 0x25d400880051d72))) (q (q (w 0x354c01480e8800b 0x4600082ef129e 0x3a42c881711ebd 0x30fc1e284751f32) (w 0x44a780910022 0x1401040118e9a 0x14440298150800b 0xd3c1af87570946)) (q (w 0x349471288011336 0x3a6469885231966 0x25b44b089491e8e 0x21cc50c8a3d1442) (w 0x1448986e510ea 0x5da01ac9750002 0xd601a804181be 0xd409880a90dcd)))))) (q (q (q (q (q (w 0x30fc0d44035800a 0x195432b82e302b2 0x9f420f8c9d0bee 0x2445e840a98002) (w 0x182432f85ab0152 0x3d1c6988523065e 0x25d44b089131292 0x28f452d800507d2)) (q (w 0x3dc01a83db10ea 0xf6c43a8a3d1682 0xd60108005006a 0xbbc00c82f300d5) (w 0x36ca067c0010e9a 0xbbc3a680cf05e6 0x2067c0010032 0x2f44366406380c6))) (q (q (w 0x274068c65f0032 0x411c874d05de 0xa2c0608cec81bf 0x413e8eb902ee) (w 0xf646bf896e81d3 0x12f42ad857905b6 0xe45928e730dfa 0x1d34133809d01be)) (q (w 0x286443a8a3d05de 0x9f414586e510e6 0x128c4db41138002 0x159c1b0835f0a12) (w 0x357c64084f500ce 0x1172033c96d019e 0x24e408d82a30a0e 0x2c942ad80630bb6)))) (q (q (q (w 0x8e4459852b00ce 0x28f4510808b0e9a 0x1e6443d880510ea 0x21cc50c8e9910fa) (w 0x25b408988cf0dca 0x25d448989490002 0x19e01a800501d2 0x11629580450199)) (q (w 0x21fc30585790175 0x1b94260887510e6 0x22c02288b28177 0x25241ab80bb02ee) (w 0x25d449389131822 0xd4002806712da 0x34d42db40358042 0x357c0718d5a808b))) (q (q (w 0x2b6c068406781ee 0xc0c13380c705e6 0x336000874d0032 0x2fc468e8a530089) (w 0xec413a8a19135a 0x5dc05188b2808b 0x437386e50a56 0x25d448989490166)) (q (w 0x7a059c035000a 0x22ca067c9270b82 0x44a48b0d13be 0x21d416780b481c7) (w 0x3ae40bb80cf01c6 0xd5c05d82750c26 0x249c48988ff1292 0x2cc3b6896d12ea))))) (q (q (q (q (w 0x1601a80050042 0x36cc0ce804b0739 0xd600083030146 0x48a025c5e30001) (w 0x16ac47e40b381ee 0x24ec30d88d0816b 0x28f407240b18162 0x2b3c00240bb90ea)) (q (w 0x24942108910819f 0x2c9443a8561147a 0x2522071c0190dca 0x148c0e2811380e6) (w 0x2584493835717ba 0x3ae40bb80011226 0x6400280ed01c6 0x4762ad8b2481c7))) (q (q (w 0x28f4007801907bd 0x1b9400280cf10ea 0x36639a80d88247 0x46c1fa83a11fd9) (w 0xd5c44887690bba 0x6448989271bbe 0x5dc2788735001e 0x3c06780e30246)) (q (w 0xc44564005800a 0x160028020819f 0x12071c5390001 0x28f401d41238892) (w 0x2ec373403b90ea 0x2fe31080be8263 0x40ca82f10189 0x4f66ff8000818b)))) (q (q (q (w 0x18220a0cf470c11 0x28f41ef41439a2a 0x51e0c98000828b 0xec468e8d351d7d) (w 0x51c002414984ea 0x52e3448424828f 0x240a0a7ca5b0269 0x15d44db41498292)) (q (w 0x1145df867f0d02 0x17ec0a488ff205a 0x26b450c80e7000a 0xd7c0a386e510e6) (w 0x5263118a40808b 0x409181010009 0x4cc7e18a468203 0x152c0df85df0036))) (q (q (w 0x290484c41518e9a 0x5447a341538c46 0x21d41a78a3d0c12 0x55c0a986e717ba) (w 0x4040a380190246 0x99c00286230606 0x421409841518002 0x55669c87188263)) (q (w 0xbbc64f84510751 0x1bf20abc00104fa 0x1b9443a8a3d008a 0x3740ab81470032) (w 0x544634891312ea 0x1409181470202 0x1408080dd1a2a 0x3f2022c1470246))))))) (q (q (q (q (q (q (w 0xd9c05540fd8246 0x640a240ab824a 0x1b9c0a98c68828b 0x4040a288750dca) (w 0x51c0918005008a 0x4067f88000808b 0x24e446782a31165 0x1120a8c51900a6)) (q (w 0x1a1c07e4153959e 0x3f60008005008a 0x51c372814510e9 0x134098414582a6) (w 0x64091800501fa 0x1602280ed028e 0x140918c690289 0xb63a6802c800b))) (q (q (w 0x1165738c3102a9 0x15743738725016d 0x13627a85230b56 0x3272002c0050041) (w 0x22c227801b031a 0x205bc00105e2 0x2d459440fd98e6 0x156c1e4834f0ed6)) (q (w 0x1b2c28a851b0cf2 0x13b421b817d0882 0x38c407e8dd1027e 0x99c16280a30c5a) (w 0x107408340b58002 0x57c6e38991096a 0x407d8005016a 0x300c0518c0081f7)))) (q (q (q (w 0x244c002811f01f6 0x349402240fb8002 0x10c830857506be 0x6465986090dfa) (w 0xb040b781ca8087 0x22c22587b5193a 0xa2c5658267058a 0x116000800504fa)) (q (w 0x37446e384b51321 0x235402340fd8002 0x22c208fcc3f1596 0x2f32091c8cd05da) (w 0x2a41ec81b701e2 0x12f4021868d05c6 0x212c50c80a1023e 0x21d443d8873147a))) (q (q (w 0x48c000827d0ba2 0x244c00282c50116 0x1b8a050c04501f6 0x251a054ceb9029e) (w 0x22c054411f8a52 0x3ec1f480450142 0x40868dd0808b 0x7435b81d08143)) (q (w 0x20cc03f82410cd6 0x99c22d805b0caa 0x46d282e10db6 0x4840508bef090a) (w 0x21cc50c80b50036 0x1416281371bca 0x7600080451226 0x2c0788bcd03dd))))) (q (q (q (q (w 0xdc17181b707b2 0x106c5f8803c806f 0x2ff201ec8731432 0x16e0db833701e2) (w 0x3a2c36d85f51545 0x3c437f8bcd069e 0x6dc19b855b0016 0x114a005c0011bf2)) (q (w 0x2c242800d006e 0x21cc50c8a3d003a 0x5dc07d86e310ea 0x10c00080450146) (w 0xfa44ba803d0b5e 0x28f404a801d1226 0x1b8c4398a1910ea 0x3ec02280a302ee))) (q (q (w 0x23fa005c9610002 0x197c10b401d85b2 0x182437d8bd11066 0x1b6c2ad80891852) (w 0x407e8dc71322 0x25d44de811e80ff 0x21d451e803100fe 0x28c00581770dc6)) (q (w 0x3ec0028fad012a 0x20ca005c001008a 0x372c015860917a2 0x2242ad83131852) (w 0x46e38991070e 0x37e46ea805a80ff 0x10c8168679006e 0xfa44ba803d0b5e)))) (q (q (q (w 0x21cc50c80951226 0x1b8c43a8a3d00fe 0x300c05180b101f6 0x40058045000a) (w 0xb5c47e403792c2 0xf5c01b403d919a 0x2c43718493007a 0x2c60180950146)) (q (w 0xfa400280fb008a 0xbb4467400b8002 0xe7c7ab40379166 0x156c1a783d90bbe) (w 0x28f450c86fb0dfa 0x4264371887510e6 0x37c045874d00c6 0x2b2c00880e904ce))) (q (q (w 0xf6000827d0516 0x21d451e8e731291 0x3a406f803d0dc6 0x2741458ced2132) (w 0xb1413e82670e9a 0x2c008808b000a 0x152a01ec9750002 0x1452021c0010726)) (q (w 0xb9c6d98475151a 0x1d3401a40458e9a 0x9242008daa806b 0x4cc1cf83e70e32) (w 0x156c1a785db0bbe 0x28f450c86fb0dfa 0x1d34371887510e6 0x6c063909902ee)))))) (q (q (q (q (q (w 0x33471880010016 0x10c02280350036 0xf40058005058a 0x4cc1cc8106806b) (w 0x3f0c74b8a75001a 0x253c084809f0396 0x402182670e9a 0x23e416c88ac801b)) (q (w 0xe7c1158db2808b 0x67406886791542 0x1d342788b8b0182 0x33a02dc56704ce) (w 0x16c78b8177003a 0x10c718800d008a 0x14162803d006a 0x3040cb400b8016))) (q (q (w 0x35bc002400d8002 0x2005c0210016 0xaec002401d80b2 0x22c14440358016) (w 0x10e2898004807b 0x116000862d13bd 0x1140e382d301dd 0x10a02cc097131a)) (q (w 0xda005c00b006a 0x1400580150116 0xd60598946802b 0x3a244a440379d12) (w 0x2da021c6e310ea 0x2c002803d018a 0x63c7074015802a 0x524005403d8002)))) (q (q (q (w 0x1a4c27286ca80b7 0x5402d8fac80ff 0x4064361405b800a 0x2c00080051806) (w 0x502005c01500b6 0x221c3714015947a 0x232417688ac80b7 0x27605d86e28113)) (q (w 0x3984005cacf0015 0x36484c409f800a 0x27c11d40a18342 0x4b2002c0050016) (w 0x4005c37304fe 0x40058004813f 0x5600a88748017 0x28dc1e187372075))) (q (q (w 0x28e000826706e6 0x2c018803712a5 0xde51e83e90282 0x427420583c101ad) (w 0xda054c13b0e9a 0x4214371887514b6 0x5dc3098a40806f 0x152c05180370163)) (q (w 0x279404a9065060a 0x2ce000800506e6 0x344432f88851ce5 0xdcc13f81e90296) (w 0x2d600084f5000a 0xda059c0b30041 0x2540718c690152 0x181c182906506e6))))) (q (q (q (q (w 0x8400080050166 0x288451e8066806f 0x28f41a7907e80cf 0xe2054c6e310ea) (w 0x2cb41e880b38256 0x2de00080050186 0x140618251036d 0x2ee000800506fa)) (q (w 0x31600080370225 0x2cb4063c11907c9 0x9fc05d80cd8a2e 0x2ee00080050186) (w 0x18244458a5b0d61 0x92c05d80cf9e8e 0x4045803700e6 0xc7c21a831a80e7))) (q (q (w 0x1a9c1be83130a3a 0x35e0008077060e 0x30c34d80a9016d 0x37340bb80d9800a) (w 0x5437140dfa10a 0x38f2071d085002b 0x5dc5f481950106 0x418480050c26)) (q (w 0x20c06f80e28107 0x35e039800501ae 0xdc002827f0039 0x2a406640df8002) (w 0x400280c304fe 0x21d432f87608153 0x3d1c0bb86e700ca 0x1c00280a90a26)))) (q (q (q (w 0x28fc3044065a10a 0x19406740cd8dce 0x1cc06b80df210a 0xe5c19b4073806e) (w 0x13c40e9846f073a 0xcc418480170c5a 0x4002827f00e6 0x36c1288636802f)) (q (w 0x30c1ce80d78382 0x38e000827f06c6 0x1b9433d80bd10e9 0x16602c8fe501e6) (w 0x28f4304855b00d5 0x3d4c02c86e310ea 0x6413f8331006e 0x524000800501c6))) (q (q (w 0x1640a4817680b3 0x1cc045801712ea 0x16ac00f40178042 0x31400fc92712c2) (w 0x5c0458975006e 0x1ae842804280b3 0x5c04a808301be 0x254021405980b2)) (q (w 0x25240268d308087 0xdc06f851312c2 0x1364ba8059002e 0x1413f83312101) (w 0x9fc19880430002 0x1140588001000a 0x5e0108017009a 0x3ee40b8831b0519))))))))) (q (q (q (q (q (q (q (q (w 0xc3418984330056 0x403b8dc70a36 0x28f406c81408087 0x1232022c6e310ea) (w 0x252405480191a62 0x1364c68eb90496 0x1b9c43a8a3d1eb5 0x26340268051033e)) (q (w 0x5c00280430116 0x5d2021c037000e 0x3ee401280f11406 0x10dc304837d0006) (w 0x1dc28c89910ab6 0xf6c43a8a3d0002 0x112401b898d000a 0x7c0ed40518116))) (q (q (w 0x26341ed88731432 0x22c0288449006e 0x10e4ba80170086 0x146c1898dcb0db9) (w 0x4002827f0a32 0x146000804300ee 0x14463490850089 0x372022c0170086)) (q (w 0x1344c680651e8e 0x10c01b8051008a 0x943314045802e 0x12d40018fb90872) (w 0x1dc00285191322 0x5c02180450002 0x10c634804500d6 0x3b3a001c017012a)))) (q (q (q (w 0x30c06b402581c2 0x413f855b1626 0xd9c66281688087 0x3d4c493896d12de) (w 0x6402d89490af2 0x296c002855b024e 0x3ae4371887b1096 0x30c34d80b6808b)) (q (w 0x1148518609069e 0x1b8c43a8a3d000a 0x10c00240459d72 0x9408b40439d72) (w 0x96304834f0186 0x1475c80432146 0x26343738875147a 0xeac6f440438002))) (q (q (w 0x233c4b688ff1376 0xf6c43989ad124e 0x25d42248037131a 0x2028c0170116) (w 0x109c11240599b8e 0x3ad45af83cd007e 0xdec7528e8503ca 0x9fc2ad8e8f0c12)) (q (w 0x1403b80590002 0x1b9443a8a3d0006 0x144634808b131a 0x1660008037002e) (w 0x35ac22f88bb07ed 0x294c40b8d3909c2 0xeac352802315ce 0x23fc49c896f06ce))))) (q (q (q (q (w 0x15e48408927119e 0x6437e80e71292 0x16e4002855b022e 0x21ec4028875147a) (w 0x1da443989ad1432 0xdc4c686e510fe 0x94400406598d2 0x21d451e800500ca)) (q (w 0x31a401b898d0dca 0x420401840258002 0xc01280951292 0x5c0288c690116) (w 0xe010897500b2 0x33c0e480750299 0x3944458a5b1292 0x156c30740178032))) (q (q (w 0x9fc00e8519131a 0x403b8037000a 0x1400480ed002e 0xc0078019006e) (w 0xe942898130802f 0x3b401b827f0892 0x3c00c80050012 0x8400080170006)) (q (w 0xe0018005030e 0x6400bcd150c1d 0x961788000803b 0x2018c3030001) (w 0x5cc000403782de 0x166152800080a3 0x2032c3730001 0x9fc000406b86f6)))) (q (q (q (w 0x1d6154800080e7 0x203bc2af0001 0x28c4000407980f2 0x22e41a80008107) (w 0x204aca930001 0xdf400040b1965a 0x3160bc8000816f 0x2067cfb90001)) (q (w 0xd8c00040d79f9e 0x37e6fa800081bb 0x2070c0f706dd 0xa3400040e596c2) (w 0x11e023800081d3 0x2077c6390001 0x296400040f39ba2 0x3ee767800081ef))) (q (q (w 0x207ec94f0001 0x28dc00041079f2a 0x44e12f8000821b 0x208bc4630001) (w 0x1be400040a7814e 0x47e80c80008233 0x2090c63b0001 0x17a4000412385be)) (q (w 0x4ae8278000824f 0x2096c5df0001 0x43c00041318b76 0xfe01f8000821f) (w 0x2099c3c90001 0xf8c00041378666 0x9e01380008277 0x20a0cf410001)))))) (q (q (q (q (q (w 0x1cc36e4001815a 0x3a404680f8815b 0xac28b80a4811b 0x37409780c3016e) (w 0xc3407f40a580e6 0x3cc015834700f2 0x37409780c3016e 0x14001807301c6)) (q (w 0x74207cc01901d3 0x4a400d812d149e 0x12040d2844b0882 0x4dc0998b571a36) (w 0x99c09080f3024e 0xc03980650062 0x439207fc00501ba 0x374c4b08bd301fa))) (q (q (w 0x23fc1d58dfb0c16 0x21cc50c80190c66 0x249c4ba887f0ed2 0x6485586e501ba) (w 0x3e432f80ff000a 0x2e7404540f98032 0x29c08781268117 0x6400280dd0242)) (q (w 0x3c00180f90476 0x156c09840a78032 0x3cc02b8fad164a 0xc00280730242) (w 0x2cf415040f9814e 0x25d44938c81181a 0x15ac2b686fd12da 0x21cc5928a3d1432)))) (q (q (q (w 0x2947b6809710ea 0x29c00180052156 0x3d5405e40a581f2 0x21d40c480bd92de) (w 0xe4222815f0dc6 0x9404880851c8a 0x147a980a70006 0x249c08a896e810b)) (q (w 0x28644b6818901ff 0xc0428f6d10e6 0x8ec030408581f2 0xc4ba896f1eaa) (w 0x294042810f9ea6 0x2c92042c0a701f2 0x17d404b812b1972 0x1cc36e80032156))) (q (q (w 0x15840cc40a5800a 0x2404b80ed164a 0x2b3c0528003000a 0x25d2042c0a7010a) (w 0x21cc50c896d01fe 0x29e0018f6d014b 0x21d410484a300cd 0xc8c37190a3167e)) (q (w 0x19e27a8567000a 0xfa4001800b1c2a 0x46207cc0851292 0x47207fc3bf03d6) (w 0x3fc00180db1f5a 0x3eb45924115800a 0xc07c81150ace 0x1402b80851292))))) (q (q (q (q (w 0x4e45e6808080af 0x206041826701a6 0x39140e180df03e1 0x1941de807b010e) (w 0x3d546a040838062 0x7ec4b6897512de 0x214437e80d381c2 0x21d42bd8579147a)) (q (w 0x1419186e5164a 0x20c7d640df8032 0x15c06f80050006 0x15e1f480851292) (w 0x28f42b380670df5 0x34a033c6e310ea 0x2144304857b0af2 0x1b8c02d8875147a))) (q (q (w 0x20e00c80050646 0x2a4048869b0165 0xc06180e30342 0x2a60028057010a) (w 0x2440018ced2131 0x2ce00280251c8a 0x19c2f68df11b41 0x14c1a7807481bf)) (q (w 0x28f44a48d5b1abe 0x2cc37188751442 0x2140028073004a 0xc70a40538152) (w 0x37c07cc94901c7 0x159c6af86fb0412 0x21d45108a3d1292 0xc05480531eda)))) (q (q (q (w 0x14e3198057010a 0x1f418d803700ed 0x159c19b831f062e 0x28f430489490ab6) (w 0x1b8c02d8875069e 0x2440598e450072 0x2140018005004a 0x29a01bc0530032)) (q (w 0xde01b805300ae 0xc1a081a100cd 0x272029c3e901da 0x645c48e7d0342) (w 0x39403b805100a6 0x4341e1807d0232 0xc03280311292 0x2522028c00501da))) (q (q (w 0x10540174053810a 0x1d7440687a30216 0x356c37d84a30046 0xd9c5108a3d1022) (w 0x428c59f887506d2 0x1419186e300ce 0x38c011c4f50ace 0xdc076863300a6)) (q (w 0x21d451e8142805f 0x25c07680a10dd2 0xc002802f0012 0xbe042803700a2) (w 0x12c01581e50135 0x44c5e840378262 0x2f3401b8bff03da 0x1428a851900f2))))))) (q (q (q (q (q (q (w 0x1ec88181168097 0x1d3402f405180ca 0x12a029c0cb00da 0x14c09a404b8ab6) (w 0x27c025860f0cbe 0x300c1ed8a5b07d2 0xbc001800500a2 0x36c0f280988097)) (q (w 0x30c05b851701f6 0x12029c073025e 0x440c0624057a156 0xd3c09b8baf16be) (w 0x1cc30788010cbe 0xc0ae8289000a 0x15c6da805f805e 0x14e00280530096))) (q (q (w 0x7b468d805916bd 0x145401b85f702c6 0x17402f855b0a32 0x14c07e8bcd020a) (w 0x12c002802f00e6 0x3ec881813a806f 0x1cc09780c3016e 0x1468a809e8097)) (q (w 0x296c01a895280a7 0xc0d086e30046 0x15e0118948806b 0x18cc01b80032132) (w 0x3ac202804680b3 0x2f4401c80d10bba 0x1bec02c80c109e2 0xc0398875147a)))) (q (q (q (w 0xd43a6805301fe 0x18cc01b83e9013e 0x4262023c005005e 0xf6c2e88c03001a) (w 0xbc01a80470006 0x27c1f480370c66 0x364026400d800a 0xc01b81a1005e)) (q (w 0x79407d400d801a 0x30c00680f500d6 0x3e402b400d800a 0x3601b8633001a) (w 0xf8201ac0030389 0xc01a82e70206 0x21ec42580ae806f 0xc0288c030dd2))) (q (q (w 0x11e002800d005e 0x2f44ba404d806e 0x1ba443a8f530032 0xc01b804d0512) (w 0x300a01bc00d005e 0x156c307828900c6 0xc0d090990206 0x254c049894a809b)) (q (w 0xc00283230112 0xdc02683e90106 0x146017800d0032 0x3400c8f470c1d) (w 0x14e01780030512 0x13402980450085 0xbc0068019006e 0x18201bc97500a2))))) (q (q (q (q (w 0x44601896f1eaa 0x640178003006a 0x25d401b800d1ea6 0xdc0068019021e) (w 0x15ac2b680d2806b 0x21d451e88510c12 0x1419186e300b6 0x11a021c00d0032)) (q (w 0x3400c810f006a 0x11607c8035806e 0x10e0228043006d 0xd402190f9002d) (w 0x640178003006e 0x3224013400d801a 0xd3c0398acf018a 0xf6c43a8a3d0dfa))) (q (q (w 0xc00280091806 0x340078019005e 0x3c0048c03003a 0x3b40178003000a) (w 0x14088800d801a 0x1d340458346802f 0x3dc03f81230252 0x1cc31180f304ce)) (q (w 0x7600280650006 0x47c2f8831b0119 0xbe03980ad0282 0x1b8c52d8449026a) (w 0xfa400180050092 0x1e640a84035801a 0x427443e855b0236 0x300c01c86e5164a)))) (q (q (q (w 0xc00880cb08a2 0x7400c800500ca 0xd4006802d0e9a 0x8c04f4011802e) (w 0x440d180051292 0x8e3198003001a 0x18442268a750231 0xc6c4f985f1047e)) (q (w 0x3840fa80d70192 0x252401e80670af2 0xfa419186230062 0x1824073800500ca) (w 0x16c3718875147a 0xc00681a30032 0x340d18014805b 0x5600880230006))) (q (q (w 0x22cc46789811271 0x3841008205017e 0x5412c89490af2 0x1d941f480050646) (w 0x1824073855b10f6 0x16c3718875147a 0xb400681a30032 0x5600180110046)) (q (w 0x68c00a80671291 0x3400183e90022 0x14074804a8023 0x8e0888004802b) (w 0x1401784490019 0x2ac4b5402d801a 0x2e9c2b68965124a 0x21cc51e8a190c12)))))) (q (q (q (q (q (w 0x57c371805b10ea 0x4400680030892 0xb601680170032 0x3a3c35986b50ba9) (w 0x17cc16a8b99039a 0x3f401f8109031e 0x6c01ac623089e 0x14039802d0892)) (q (w 0xe8a016c00d0006 0xde080811f0be2 0xdc0ae814100e9 0x156c006800500e6) (w 0x28f437e834f164a 0xb414486e510ea 0x5c00c80110006 0x2b9c092896e806f))) (q (q (w 0x28644ba892706ce 0x28f437e80e710e6 0xdc2b586e510ea 0xc0168289164a) (w 0xb600b80190022 0x108c4f982d50745 0xde311833704b2 0x28f4304855b000a)) (q (w 0xb40d186e310ea 0xf600b8003001a 0x24e422e850714c9 0x201422488b3119e) (w 0x18244a4803d10f6 0x68c3718875147a 0x5c001800d005a 0x25340928ae6807b)))) (q (q (q (w 0x13c2b3836712a6 0x1824073803d0ad6 0x21d44398a3d1432 0xb40d186e300b6) (w 0xc00880170032 0x2dc0004011801a 0x2b409e813f0be2 0x14001802f023e)) (q (w 0x2401d8f6c8003 0x3c0c38d3f0032 0x3b40068003000a 0x3d2006c0210022) (w 0x4603980c30172 0x3fc03280310101 0x1ac00840178e9a 0x14ac038401181ea))) (q (q (w 0x1104083402d89ea 0x3bc0908127005f 0x3475c800502ee 0x10dc017851a807b) (w 0x145c06380b0805f 0xbc05b802b01e2 0xc84002807300de 0x3ae400280dd2156)) (q (w 0xae01e800d02ee 0x940488e4519d9 0xc15f402f800a 0xca021c0a5007f) (w 0x41c002806b0006 0x4c0848029019e 0xbc02180fd0882 0x340bb8eb9000a))))) (q (q (q (q (w 0xfa009c02b007a 0x2400c81870076 0x1400980ed001e 0x21c0a78de48027) (w 0x5c03283e9013e 0x84002800d1d72 0x10475c40178006 0x79c3044029801a)) (q (w 0x8400980031e8e 0x30474a80748057 0xc03980290056 0xc4002806502ee) (w 0x5e00b800d1d72 0x1400b82430145 0x5e00681771d72 0x39145e884e70071))) (q (q (w 0x184c00280250122 0x7c05d4025801a 0x28f437d865f004a 0x1c0d086e710ea) (w 0x3ae40bb80031e8e 0x3401080131292 0x1e4ba801700aa 0x7e010801301f1)) (q (w 0x4c7a380070c11 0x843738875147a 0x1e00f801700aa 0x357c739802d0631) (w 0x442b38e890bda 0x28f451080050c66 0x40a008c6e710ea 0x643048e730ab6)))) (q (q (q (w 0x21d451e80070022 0x25240bb80030dce 0x15400680210026 0x332003c01f002e) (w 0x1c076800f0ace 0x252400b8055003e 0x74003c0210026 0x1c00a80008027)) (q (w 0x5622480068003 0x6c00bc03512c1 0x140398561002a 0x600080070006) (w 0x22ca00cc023000d 0x35400b401d8006 0x18244458a5b003a 0x5400d89270032))) (q (q (w 0x1403980130002 0x9a000c0070006 0x1cc04a807500fa 0x2c00280650006) (w 0x2d44b0400b8062 0x159c003800500d2 0x3340018fac8027 0x5400585670026)) (q (w 0x68c00289491b1a 0x2e00180070002 0x2c0038dcd0175 0x3342ad80368027) (w 0x4c493801d05d6 0x1c00081a3000a 0x2582009c00b0006 0x252400e8b810022)))))))) (q (q (w 0x7a46e68097124e 0xc00380010346 0x332008c0130016 0x252400e856705d6) (w 0x2c0098011124e 0x1c00180010346 0x57c2b080cc8003 0x2404b801512c2)) (q (w 0x3b469f8187001e 0x1c00180050002 0x3400a8c688003 0x4780210002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h105 h107 h108 h111 h114 h120 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u99 := (R (R (R (R u107 (R Z2217 u105 105) 107) u108 108) u111 111) u123 123)
  have u75 := (R (R (R (R u107 (R Z2219 u105 105) 107) u108 108) u111 111) u123 123)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u11 := (R u75 Z474 75)
  have u35 := (R u99 Z1746 99)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),Z1621,Z2601⟩,⟨⟨(R u75 Z501 75),Z3866,(R u75 Z501 75),(R u75 Z501 75)⟩,(R u121 Z1251 121),Z1884,Z2821⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,Z1411,Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,Z1516,Z2357,Z3385⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3713,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,(R u65 Z1676 65),(R u120 Z2679 120)⟩,⟨⟨Z553,Z4015,Z553,Z553⟩,Z1298,(R u6 Z1923 6),Z2847⟩,⟨⟨Z752,Z4091,Z752,Z752⟩,Z1427,Z2234,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z948 u67 67),Z1535,Z2377,Z3445⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3767,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u107 (R u99 Z1774 99) 107),(R Z2721 u61 61)⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,(R u75 Z1365 75),(R u7 Z1967 7),(R u120 Z2902 120)⟩,⟨⟨(R Z789 u72 72),Z4111,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,Z2287,(R u120 Z3304 120)⟩,⟨Z988,Z1563,Z2442,Z3519⟩⟩,⟨⟨⟨Z437,Z3824,Z437,Z437⟩,Z1200,Z1825,Z2761⟩,⟨⟨(R u6 Z648 6),Z4051,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R (R Z2035 u8 8) u56 56),Z3072⟩,⟨⟨(R u65 Z837 65),(R (R Z4140 u50 50) u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,Z2332,Z3331⟩,⟨Z1035,Z1583,Z2488,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1635,(R (R Z2618 u35 35) u59 59)⟩,⟨⟨(R u107 (R u75 Z507 75) 107),Z3875,(R u107 (R u75 Z507 75) 107),(R u107 (R u75 Z507 75) 107)⟩,(R u121 Z1258 121),Z1892,(R u120 Z2833 120)⟩,⟨⟨(R u7 Z700 7),Z4076,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R Z2138 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z924 u3 3),Z1520,Z2361,Z3408⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1693,(R u120 Z2690 120)⟩,⟨⟨(R u75 Z561 75),Z4019,(R u75 Z561 75),(R u75 Z561 75)⟩,(R Z1318 u122 122),(R u70 Z1938 70),(R u120 Z2887 120)⟩,⟨⟨(R Z761 u8 8),Z4096,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1442,Z2238,(R u120 Z3292 120)⟩,⟨Z952,Z1540,Z2384,Z3470⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u107 (R u99 Z1780 99) 107),(R Z2726 u61 61)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1377,(R u7 Z1978 7),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z798 1),(R (R Z4116 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R Z2300 u61 61),(R u120 Z3308 120)⟩,⟨Z998,Z1567,(R Z2458 u64 64),Z3546⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3835,(R Z446 u2 2),(R Z446 u2 2)⟩,(R Z1210 u72 72),(R u99 Z1831 99),(R u120 Z2781 120)⟩,⟨⟨Z656,Z4057,Z656,Z656⟩,Z1393,(R u120 Z2045 120),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z856,Z4145,Z856,Z856⟩,Z1497,Z2336,Z3339⟩,⟨Z1043,Z1587,(R u57 Z2505 57),Z3593⟩⟩⟩,⟨⟨⟨⟨Z161,Z3686,Z161,Z161⟩,(R u70 Z1093 70),Z1639,(R Z2642 u123 123)⟩,⟨⟨(R u107 (R u75 Z519 75) 107),Z3879,(R u107 (R u75 Z519 75) 107),(R u107 (R u75 Z519 75) 107)⟩,Z1269,Z1905,(R u120 Z2837 120)⟩,⟨⟨(R u75 (R u71 Z717 71) 75),Z4082,(R u75 (R u71 Z717 71) 75),(R u75 (R u71 Z717 71) 75)⟩,Z1419,(R Z2143 u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨Z929,Z1526,Z2366,Z3417⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3746,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),(R (R Z1716 u2 2) u50 50),(R Z2697 u114 114)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,Z1322,(R u70 Z1946 70),(R u120 Z2893 120)⟩,⟨⟨Z772,Z4101,Z772,Z772⟩,(R Z1453 u61 61),Z2242,Z3296⟩,⟨Z972,Z1547,Z2392,Z3491⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3803,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1174,(R u107 (R u99 Z1789 99) 107),Z2739⟩,⟨⟨(R Z631 u69 69),Z4042,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1381,(R u71 Z1994 71),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z811 1),Z4121,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3317⟩,⟨Z1002,Z1572,Z2476,Z3566⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,(R u57 Z1225 57),Z1852,Z2788⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R u120 Z2054 120),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z876,(R (R Z4150 u50 50) u114 114),Z876,Z876⟩,Z1505,Z2341,Z3372⟩,⟨(R Z1053 u69 69),Z1601,(R u121 Z2528 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3703,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u1 Z1658 1),Z2657⟩,⟨⟨Z540,Z3883,Z540,Z540⟩,(R Z1292 u58 58),(R u6 Z1915 6),(R u120 Z2841 120)⟩,⟨⟨(R u75 (R u71 Z729 71) 75),Z4087,(R u75 (R u71 Z729 71) 75),(R u75 (R u71 Z729 71) 75)⟩,Z1423,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z937,Z1531,Z2371,Z3437⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3759,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),(R (R Z1742 u66 66) u114 114),Z2706⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u11 11) u59 59),(R u70 Z1951 70),(R u120 Z2897 120)⟩,⟨⟨Z781,(R (R Z4106 u50 50) u114 114),Z781,Z781⟩,Z1457,Z2277,Z3300⟩,⟨Z977,Z1553,Z2435,Z3509⟩⟩,⟨⟨⟨Z428,Z3811,Z428,Z428⟩,(R u120 Z1193 120),Z1815,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4047,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4134,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3321⟩,⟨(R Z1025 u5 5),Z1578,(R (R Z2484 u108 108) u111 111),Z3572⟩⟩,⟨⟨⟨Z466,Z3861,Z466,Z466⟩,(R u57 Z1232 57),(R Z1874 u5 5),Z2806⟩,⟨⟨(R u70 Z676 70),Z4066,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R u57 Z2074 57),Z3178⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4157,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1511,Z2346,Z3378⟩,⟨(R u6 Z1063 6),(R Z1613 u64 64),(R Z2537 u114 114),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3653,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),Z1628,Z2607⟩,⟨⟨(R u75 Z503 75),Z3868,(R u75 Z503 75),(R u75 Z503 75)⟩,(R u121 Z1252 121),Z1886,Z2823⟩,⟨⟨(R u7 Z688 7),Z4072,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,Z2121,Z3198⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,Z1517,Z2358,Z3386⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3715,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1113 7),(R u99 (R u65 Z1679 65) 99),(R u120 Z2680 120)⟩,⟨⟨(R u75 Z554 75),Z4016,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1303,(R u6 Z1924 6),Z2849⟩,⟨⟨Z755,Z4093,Z755,Z755⟩,Z1428,Z2235,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R Z949 u67 67),Z1536,Z2378,Z3446⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3773,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R u99 Z1775 99),(R Z2722 u61 61)⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,(R Z1370 u123 123),(R u7 Z1968 7),(R u120 Z2903 120)⟩,⟨⟨(R Z790 u72 72),Z4112,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1471,Z2289,(R u120 Z3305 120)⟩,⟨Z990,Z1564,Z2446,Z3522⟩⟩,⟨⟨⟨Z440,Z3825,Z440,Z440⟩,(R u120 Z1202 120),(R u99 Z1826 99),Z2762⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2038,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z4141,Z840,Z840⟩,Z1492,Z2333,Z3333⟩,⟨Z1037,Z1584,(R u57 Z2499 57),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),Z1636,(R (R Z2619 u35 35) u59 59)⟩,⟨⟨(R u107 (R u75 Z510 75) 107),Z3876,(R u107 (R u75 Z510 75) 107),(R u107 (R u75 Z510 75) 107)⟩,(R u121 Z1260 121),Z1895,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z701 7),Z4077,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R Z2140 u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨Z925,Z1522,Z2362,Z3412⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3737,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1122 7),Z1695,(R u120 Z2691 120)⟩,⟨⟨Z570,Z4020,Z570,Z570⟩,(R Z1319 u122 122),(R u70 Z1940 70),(R u120 Z2888 120)⟩,⟨⟨(R Z763 u8 8),Z4097,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1450 u61 61),Z2239,Z3293⟩,⟨Z957,Z1541,Z2385,Z3472⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3789,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R u107 (R u99 Z1783 99) 107),Z2727⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1378,(R Z1979 u35 35),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z802 1),Z4117,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),(R Z2301 u61 61),Z3309⟩,⟨Z999,Z1569,(R Z2459 u64 64),Z3550⟩⟩,⟨⟨⟨Z450,Z3837,Z450,Z450⟩,Z1216,(R u99 Z1832 99),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2048,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4146,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1499,Z2337,Z3341⟩,⟨Z1045,Z1589,(R u57 Z2506 57),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3689,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1640,Z2647⟩,⟨⟨(R u75 (R Z521 u67 67) 75),Z3880,(R u75 (R Z521 u67 67) 75),(R u75 (R Z521 u67 67) 75)⟩,Z1275,(R u6 Z1909 6),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z720 71),(R (R Z4083 u50 50) u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,Z2161,Z3211⟩,⟨Z931,Z1528,Z2367,Z3432⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),Z1721,Z2700⟩,⟨⟨Z596,(R (R Z4025 u50 50) u114 114),Z596,Z596⟩,(R Z1344 u59 59),(R u70 Z1947 70),(R u120 Z2894 120)⟩,⟨⟨Z775,Z4102,Z775,Z775⟩,(R Z1454 u61 61),Z2243,Z3297⟩,⟨Z973,Z1549,Z2396,Z3498⟩⟩,⟨⟨⟨Z421,Z3805,Z421,Z421⟩,(R (R Z1186 u8 8) u56 56),(R u99 (R Z1795 u67 67) 99),Z2745⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,Z1382,(R u99 (R u71 Z1997 71) 99),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4122,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3318⟩,⟨Z1003,Z1573,Z2477,Z3568⟩⟩,⟨⟨⟨Z459,Z3858,Z459,Z459⟩,(R u57 Z1226 57),Z1858,(R u120 Z2793 120)⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R Z2059 u72 72),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z882,(R (R Z4151 u50 50) u114 114),Z882,Z882⟩,Z1508,Z2342,Z3373⟩,⟨(R Z1055 u69 69),(R Z1609 u64 64),(R u121 Z2529 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3707,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R u1 Z1659 1),Z2667⟩,⟨⟨(R Z550 u11 11),Z3884,(R Z550 u11 11),(R Z550 u11 11)⟩,(R Z1293 u58 58),(R u6 Z1918 6),Z2843⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1424,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z939,Z1532,Z2372,Z3439⟩⟩,⟨⟨⟨Z368,Z3760,Z368,Z368⟩,(R u71 Z1144 71),(R (R Z1743 u66 66) u114 114),Z2707⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,(R (R Z1348 u11 11) u59 59),Z1952,(R u120 Z2898 120)⟩,⟨⟨Z784,Z4107,Z784,Z784⟩,Z1460,Z2278,(R u120 Z3301 120)⟩,⟨Z978,Z1555,Z2436,Z3510⟩⟩,⟨⟨⟨Z431,Z3816,Z431,Z431⟩,Z1194,(R Z1820 u35 35),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4048,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1386,Z2016,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z4137,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2329,Z3323⟩,⟨(R Z1027 u5 5),Z1579,(R Z2485 u111 111),Z3574⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3862,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1235 57),(R Z1875 u5 5),Z2817⟩,⟨⟨(R u70 Z677 70),Z4068,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1512,Z2348,Z3380⟩,⟨(R u6 Z1065 6),Z1614,Z2594,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),Z1630,(R (R Z2615 u35 35) u59 59)⟩,⟨⟨(R u107 (R u75 Z504 75) 107),Z3873,(R u107 (R u75 Z504 75) 107),(R u107 (R u75 Z504 75) 107)⟩,(R u121 Z1255 121),Z1889,Z2824⟩,⟨⟨(R u7 Z694 7),Z4074,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,Z2124,Z3200⟩,⟨Z916,Z1518,Z2359,Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3725,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u99 (R u65 Z1682 65) 99),Z2682⟩,⟨⟨(R u75 Z556 75),Z4017,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1312,(R u6 Z1925 6),Z2850⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,Z1431,Z2236,(R (R Z3261 u111 111) u125 125)⟩,⟨(R Z950 u67 67),Z1537,Z2379,Z3458⟩⟩,⟨⟨⟨(R Z391 u11 11),Z3784,(R Z391 u11 11),(R Z391 u11 11)⟩,(R u71 Z1153 71),(R u107 (R u99 Z1777 99) 107),(R Z2724 u61 61)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1375,(R u7 Z1973 7),(R u120 Z2904 120)⟩,⟨⟨Z792,Z4114,Z792,Z792⟩,(R Z1476 u125 125),(R Z2297 u61 61),Z3306⟩,⟨Z992,Z1565,Z2448,Z3524⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3830,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u120 Z1204 120),(R u99 Z1828 99),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u120 Z2040 120),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4142,Z845,Z845⟩,Z1494,Z2334,Z3335⟩,⟨Z1039,Z1585,(R u57 Z2502 57),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1637,(R (R Z2620 u35 35) u59 59)⟩,⟨⟨(R u107 (R u75 Z513 75) 107),Z3877,(R u107 (R u75 Z513 75) 107),(R u107 (R u75 Z513 75) 107)⟩,(R u121 Z1261 121),(R Z1900 u69 69),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z706 7),Z4078,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R Z2141 u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨Z926,Z1523,Z2363,Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3739,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1698,(R u120 Z2692 120)⟩,⟨⟨(R Z579 u108 108),Z4021,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1320 u122 122),(R u70 Z1941 70),(R u120 Z2890 120)⟩,⟨⟨Z768,Z4099,Z768,Z768⟩,(R Z1451 u61 61),Z2240,Z3294⟩,⟨Z958,Z1543,Z2386,Z3488⟩⟩,⟨⟨⟨(R u75 (R u65 Z405 65) 75),Z3792,(R u75 (R u65 Z405 65) 75),(R u75 (R u65 Z405 65) 75)⟩,Z1163,(R u99 Z1784 99),Z2730⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u71 Z1988 71),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z804 1),Z4118,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),(R Z2302 u61 61),(R u120 Z3310 120)⟩,⟨Z1000,Z1570,(R Z2460 u64 64),Z3563⟩⟩,⟨⟨⟨Z451,Z3840,Z451,Z451⟩,(R u57 Z1220 57),Z1841,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u120 Z2049 120),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z872,(R (R Z4147 u50 50) u114 114),Z872,Z872⟩,Z1500,Z2339,Z3351⟩,⟨Z1048,Z1590,(R Z2511 u50 50),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3690,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),(R u1 Z1647 1),Z2655⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,Z1286,(R u6 Z1912 6),(R u120 Z2839 120)⟩,⟨⟨(R u75 (R u71 Z723 71) 75),Z4084,(R u75 (R u71 Z723 71) 75),(R u75 (R u71 Z723 71) 75)⟩,Z1421,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3231⟩,⟨Z933,Z1529,Z2368,Z3433⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1724,Z2703⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,(R (R Z1345 u11 11) u59 59),(R u70 Z1949 70),(R u120 Z2895 120)⟩,⟨⟨Z777,Z4104,Z777,Z777⟩,Z1455,(R Z2245 u43 43),(R u120 Z3298 120)⟩,⟨Z975,Z1550,Z2398,Z3505⟩⟩,⟨⟨⟨Z424,Z3806,Z424,Z424⟩,(R (R Z1187 u8 8) u56 56),Z1799,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4045,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4132,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R (R Z2326 u111 111) u125 125),Z3319⟩,⟨Z1004,Z1575,(R (R Z2482 u108 108) u111 111),Z3569⟩⟩,⟨⟨⟨Z460,Z3859,Z460,Z460⟩,(R u57 Z1229 57),Z1860,(R u120 Z2794 120)⟩,⟨⟨(R u70 Z673 70),Z4064,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R u57 Z2070 57),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z894 u66 66) u114 114),(R (R Z4152 u50 50) u114 114),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1509,Z2343,Z3375⟩,⟨Z1057,(R Z1610 u64 64),(R u121 Z2531 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3708,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u99 (R u65 Z1670 65) 99),(R (R Z2668 u50 50) u56 56)⟩,⟨⟨(R Z551 u11 11),Z3885,(R Z551 u11 11),(R Z551 u11 11)⟩,(R Z1294 u58 58),(R u6 Z1920 6),Z2845⟩,⟨⟨Z746,Z4089,Z746,Z746⟩,Z1425,(R (R Z2168 u105 105) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨Z942,Z1533,Z2374,Z3441⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R (R Z1744 u66 66) u114 114),Z2712⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,(R u75 Z1351 75),Z1958,(R u120 Z2899 120)⟩,⟨⟨(R Z786 u72 72),Z4108,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1465,Z2281,Z3302⟩,⟨Z979,Z1561,Z2437,Z3512⟩⟩,⟨⟨⟨Z433,Z3817,Z433,Z433⟩,(R u120 Z1196 120),(R Z1823 u35 35),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4049,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,Z2022,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4138,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,Z2330,Z3325⟩,⟨Z1032,Z1581,(R (R Z2486 u108 108) u111 111),Z3575⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3863,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1246 121),Z1880,Z2819⟩,⟨⟨(R u70 Z679 70),Z4069,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,Z1513,Z2351,Z3382⟩,⟨(R u6 Z1067 6),Z1617,Z2595,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3661,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1076 6),Z1634,(R Z2616 u59 59)⟩,⟨⟨(R u75 Z506 75),Z3874,(R u75 Z506 75),(R u75 Z506 75)⟩,(R u121 Z1257 121),Z1890,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z695 7),Z4075,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,Z2135,Z3204⟩,⟨(R Z921 u3 3),Z1519,Z2360,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u65 Z1685 65),Z2683⟩,⟨⟨(R u75 Z559 75),Z4018,(R u75 Z559 75),(R u75 Z559 75)⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2858⟩,⟨⟨(R Z760 u8 8),(R (R Z4095 u50 50) u114 114),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1440,Z2237,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z951,Z1538,Z2381,Z3469⟩⟩,⟨⟨⟨(R u75 (R u65 Z396 65) 75),Z3786,(R u75 (R u65 Z396 65) 75),(R u75 (R u65 Z396 65) 75)⟩,(R u71 Z1155 71),(R u99 Z1778 99),(R Z2725 u61 61)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1376,(R u7 Z1974 7),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),(R Z2299 u61 61),(R u120 Z3307 120)⟩,⟨Z995,Z1566,(R Z2456 u64 64),Z3545⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3833,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u120 Z1207 120),(R u99 Z1829 99),(R (R Z2779 u50 50) u56 56)⟩,⟨⟨(R u6 Z653 6),(R (R Z4056 u50 50) u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,(R u120 Z2043 120),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z4144,Z847,Z847⟩,Z1496,Z2335,Z3337⟩,⟨Z1041,Z1586,(R u57 Z2503 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3680,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),Z1638,(R u99 Z2623 99)⟩,⟨⟨(R u107 (R u75 Z516 75) 107),Z3878,(R u107 (R u75 Z516 75) 107),(R u107 (R u75 Z516 75) 107)⟩,Z1263,(R Z1901 u69 69),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z714 71),Z4079,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R Z2142 u58 58),(R Z3208 u125 125)⟩,⟨Z928,Z1525,Z2365,Z3415⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3742,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),Z1704,Z2693⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,(R Z1321 u122 122),(R u70 Z1944 70),(R u120 Z2891 120)⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,(R Z1452 u61 61),Z2241,(R u120 Z3295 120)⟩,⟨Z964,Z1544,Z2390,Z3489⟩⟩,⟨⟨⟨(R u75 (R u65 Z408 65) 75),Z3799,(R u75 (R u65 Z408 65) 75),(R u75 (R u65 Z408 65) 75)⟩,Z1168,(R u107 (R u99 Z1786 99) 107),Z2736⟩,⟨⟨(R Z628 u69 69),(R (R Z4041 u50 50) u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u99 (R u71 Z1991 71) 99),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2311,Z3313⟩,⟨Z1001,Z1571,(R Z2461 u64 64),Z3564⟩⟩,⟨⟨⟨Z454,Z3841,Z454,Z454⟩,(R u57 Z1223 57),(R Z1851 u108 108),Z2787⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,(R u120 Z2051 120),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z873,(R (R Z4148 u50 50) u114 114),Z873,Z873⟩,Z1502,Z2340,Z3353⟩,⟨(R Z1051 u69 69),Z1593,(R u121 Z2525 121),Z3602⟩⟩⟩,⟨⟨⟨⟨Z187,Z3696,Z187,Z187⟩,(R u70 Z1099 70),(R u1 Z1650 1),Z2656⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,(R Z1291 u58 58),(R u6 Z1914 6),(R u120 Z2840 120)⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1422,(R (R Z2165 u105 105) u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z935,Z1530,Z2369,Z3434⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),Z1730,Z2704⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u11 11) u59 59),(R u70 Z1950 70),(R u120 Z2896 120)⟩,⟨⟨Z778,Z4105,Z778,Z778⟩,Z1456,Z2276,(R u120 Z3299 120)⟩,⟨Z976,Z1552,(R Z2404 u43 43),Z3508⟩⟩,⟨⟨⟨Z425,Z3810,Z425,Z425⟩,Z1191,Z1811,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4046,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R u99 (R u71 Z2003 71) 99),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),(R (R Z4133 u50 50) u114 114),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1485,(R (R Z2327 u105 105) u125 125),Z3320⟩,⟨Z1022,Z1576,(R (R Z2483 u108 108) u111 111),Z3570⟩⟩,⟨⟨⟨Z463,Z3860,Z463,Z463⟩,(R u57 Z1231 57),Z1869,(R Z2804 u114 114)⟩,⟨⟨(R u70 Z674 70),Z4065,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1406,(R u57 Z2072 57),Z3158⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4156,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1510,Z2345,Z3376⟩,⟨(R u6 Z1060 6),(R Z1612 u64 64),(R u121 Z2532 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3710,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,(R u65 Z1673 65),(R u120 Z2678 120)⟩,⟨⟨(R Z552 u11 11),Z3886,(R Z552 u11 11),(R Z552 u11 11)⟩,(R Z1295 u58 58),(R u6 Z1921 6),Z2846⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,Z1426,(R (R Z2169 u108 108) u122 122),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R Z945 u67 67),Z1534,Z2376,Z3443⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u99 Z1773 99),Z2713⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R u75 Z1354 75),(R u7 Z1962 7),(R u120 Z2900 120)⟩,⟨⟨(R Z787 u72 72),Z4110,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1466,Z2283,Z3303⟩,⟨Z986,Z1562,Z2439,Z3517⟩⟩,⟨⟨⟨Z434,Z3823,Z434,Z434⟩,(R u120 Z1198 120),(R Z1824 u35 35),Z2753⟩,⟨⟨(R u6 Z647 6),Z4050,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,(R (R Z2034 u8 8) u56 56),Z3052⟩,⟨⟨(R u65 Z835 65),Z4139,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2331,Z3328⟩,⟨Z1034,Z1582,(R Z2487 u108 108),Z3577⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3864,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1249 121),Z1881,Z2820⟩,⟨⟨Z682,(R (R Z4070 u50 50) u114 114),Z682,Z682⟩,Z1410,(R Z2086 u43 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z905,Z4165,Z905,Z905⟩,Z1514,Z2356,Z3384⟩,⟨(R u6 Z1069 6),Z1619,Z2598,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
