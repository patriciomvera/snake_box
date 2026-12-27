import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446959) (lf 6107586579) (lf 3178785)) (node (lf 10134659219) (lf 136901614280857) (lf 1153045214162190496) (lf 3375461)) (node (lf 6241361941) (lf 106115691405495) (lf 139104396091597) (lf 12080021511)) (node (lf 8486322024707295297670) (lf 128107668971721) (lf 2072701) (lf 138550545711156))) (node (node (lf 303109) (lf 8855301943827497320592) (lf 188021991850006) (lf 3391797)) (node (lf 117108525703317) (lf 103916399583387) (lf 1612349146651181126) (lf 3285391)) (node (lf 10671579287) (lf 106115691323553) (lf 132507192090855) (lf 16912539772)) (node (lf 10994736874783114616866) (lf 1053955576194228418) (lf 17114718399) (lf 116560715481146))) (node (node (lf 110512261243017) (lf 11363464596172608782372) (lf 1794202) (lf 3522881)) (node (lf 84122774184073) (lf 68723839311925) (lf 1117020816129196200) (lf 3375485)) (node (lf 2886000675) (lf 42336097181763) (lf 132507192074449) (lf 92369177608216)) (node (lf 7315267629) (lf 663631) (lf 3162371) (lf 138551887888456))) (node (node (lf 1695879) (lf 31339638497305) (lf 1040481) (lf 3178833)) (node (lf 120407060603027) (lf 139101174472885) (lf 62129722712141) (lf 1490949)) (node (lf 95119098552483) (lf 56630151028807) (lf 203416228479026) (lf 119858042454056)) (node (lf 4228259887) (lf 123709085573321) (lf 3260685) (lf 139653010145376)))) (node (node (node (lf 1204357) (lf 62126769446953) (lf 46734814781461) (lf 3211559)) (node (lf 29138736029715) (lf 136901614182553) (lf 811043) (lf 3506533)) (node (lf 12684861595) (lf 106115691372719) (lf 1957999) (lf 12482723847)) (node (lf 10920724719606218129416) (lf 8560262142083443753096) (lf 208915598639164) (lf 13423263816))) (node (node (lf 1351813) (lf 3557187603) (lf 136903762026697) (lf 3522869)) (node (lf 7822122132367603810436) (lf 103366643761306) (lf 136905372803303) (lf 3457393)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 131407411994799) (lf 12080783412)) (node (lf 129204227498147) (lf 6241787981) (lf 141304358904033) (lf 109964048269376))) (node (node (lf 368645) (lf 11363464596172608667668) (lf 68725987057755) (lf 3424579)) (node (lf 101715631349909) (lf 68723570810909) (lf 13355938164705535475786) (lf 3473789)) (node (lf 11476967587) (lf 46734412161093) (lf 141303419314385) (lf 116558433779736)) (node (lf 11611234469) (lf 909391) (lf 3227907) (lf 131955623329876))) (node (node (lf 927837191354318982) (lf 101717107974313) (lf 8523571279) (lf 3391829)) (node (lf 120409073868947) (lf 139100905971869) (lf 8389533805) (lf 14227767301)) (node (lf 774711505958748292) (lf 1035937878814244998) (lf 2089191) (lf 16644374568)) (node (lf 7449468971) (lf 132506252353741) (lf 3211535) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 91882494649641645356941328) (lf 1531270608053633044) (lf 3162411)) (node (lf 46732801155093) (lf 34638710399019) (lf 7315677221) (lf 3424615)) (node (lf 1302559) (lf 140200551866551) (lf 62129856897071) (lf 14630469639)) (node (lf 8560118009301034123428) (lf 12175328519692063703115) (lf 140754468831420) (lf 15436529766))) (node (node (lf 319495) (lf 1482805) (lf 123709622395033) (lf 3391803)) (node (lf 100615582834835) (lf 68723839311931) (lf 128108608430249) (lf 3424627)) (node (lf 123705863938201) (lf 5033746499) (lf 9372022478413690945710) (lf 13422362641)) (node (lf 129205167055019) (lf 13758980293) (lf 141304224686305) (lf 128655746220096))) (node (node (lf 1417373) (lf 101167217803412) (lf 68725987057749) (lf 3424585)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 131407411765419) (lf 3383707)) (node (lf 29139809902627) (lf 117111478853827) (lf 9445818464107210014896) (lf 131951596797976)) (node (lf 12685025453) (lf 16040714443) (lf 3482023) (lf 126458467762266))) (node (node (lf 663569) (lf 136902151184567) (lf 1843297) (lf 3359063)) (node (lf 2214830107) (lf 9298023808193998979228) (lf 68727060930605) (lf 16107044869)) (node (lf 56628003282983) (lf 1477224663142154308) (lf 17249018089) (lf 105565196386356)) (node (lf 11879702695) (lf 696403) (lf 3326223) (lf 139653681234026)))) (node (node (node (lf 1597603) (lf 132504104607919) (lf 14497259668) (lf 3178801)) (node (lf 117108257235091) (lf 11584834534455803985946) (lf 195719646969892) (lf 3391851)) (node (lf 516127) (lf 11806208975238779568160) (lf 69826438324303) (lf 16107233392)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 2089087) (lf 16912924796))) (node (node (lf 1368199) (lf 33538661834789) (lf 1794139) (lf 3350935)) (node (lf 819742003734659206) (lf 68723570860077) (lf 136904835670185) (lf 3252619)) (node (lf 8265006124671624773776) (lf 13624713411) (lf 1657386792661942320) (lf 16107044881)) (node (lf 1417261) (lf 15906480325) (lf 141303956250817) (lf 116561655005256))) (node (node (lf 385055) (lf 855785096552431766) (lf 68725718556701) (lf 3195211)) (node (lf 50031738740763) (lf 139100906021037) (lf 129758144315562) (lf 3539327)) (node (lf 3020234789) (lf 954875284410613892) (lf 9445818463007429755056) (lf 12215189544)) (node (lf 15906349229) (lf 62128917192777) (lf 3211529) (lf 128657893703776))) (node (node (lf 1712273) (lf 106115288703129) (lf 123709555343520) (lf 3277149)) (node (lf 2214830101) (lf 69823350956063) (lf 132507057873101) (lf 16912523388)) (node (lf 100617059377319) (lf 128106595147973) (lf 16712016057) (lf 123157382692916)) (node (lf 12819226791) (lf 745555) (lf 3490073) (lf 16913465468))))) (node (node (node (node (lf 548883) (lf 35737416605737) (lf 1744981) (lf 3178789)) (node (lf 10403094675) (lf 106115288604825) (lf 843875) (lf 3391845)) (node (lf 6241624093) (lf 106115691405487) (lf 139104396091565) (lf 12080701492)) (node (lf 1384489) (lf 7969930299079227113608) (lf 68726792364093) (lf 139650057355316))) (node (node (lf 565253) (lf 8855301943827497287824) (lf 123709622493385) (lf 3424565)) (node (lf 117110136316053) (lf 105015911211163) (lf 1612349146651181094) (lf 3375473)) (node (lf 12819095707) (lf 106115557105825) (lf 132507192090831) (lf 17046757502)) (node (lf 102816082665643) (lf 5167996997) (lf 141304359002361) (lf 123157785346106))) (node (node (lf 6198790635083801870468) (lf 11363464596172608782356) (lf 14698496154) (lf 3547567)) (node (lf 101715094462613) (lf 68723839311917) (lf 1925227) (lf 3391869)) (node (lf 3422904355) (lf 4899512387) (lf 141303419347177) (lf 98966247473176)) (node (lf 4094009381) (lf 5302214727) (lf 3187075) (lf 119860995244116))) (node (node (lf 1433759) (lf 35737953443865) (lf 8523620431) (lf 3244369)) (node (lf 120409073885339) (lf 139101174472877) (lf 8389501035) (lf 1491077)) (node (lf 99517145063587) (lf 6912811079) (lf 2089209) (lf 123156577386536)) (node (lf 7449485359) (lf 132506252353743) (lf 3293453) (lf 128658296356966)))) (node (node (node (lf 1335429) (lf 91880723694654925561987088) (lf 51132995510293) (lf 3227943)) (node (lf 29139004465171) (lf 9150449853405433594024) (lf 7181492323) (lf 3539301)) (node (lf 10805813397) (lf 106115691372703) (lf 62129856929895) (lf 13422878792)) (node (lf 128104984289447) (lf 1663051) (lf 1711436585126035516) (lf 14228570196))) (node (node (lf 1613957) (lf 3959840803) (lf 119311307448473) (lf 3211577)) (node (lf 7822230220957683957892) (lf 104466155389082) (lf 132506789404873) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 9445602264933327044768) (lf 9372026984762366017742) (lf 1490961)) (node (lf 129205167038635) (lf 7315529805) (lf 141304224751857) (lf 116561118134336))) (node (node (lf 368669) (lf 103915996881045) (lf 68725718605909) (lf 3457347)) (node (lf 119309428007061) (lf 106115557187765) (lf 13355938164705535475754) (lf 3506557)) (node (lf 11476983971) (lf 5167980613) (lf 141303419314353) (lf 119856968712216)) (node (lf 12684992683) (lf 14027448523) (lf 3293443) (lf 16644735060))) (node (node (lf 139273) (lf 101717107974297) (lf 8523571231) (lf 3424597)) (node (lf 837756402579759250) (lf 7084401006900703232156) (lf 7584194637) (lf 14228168788)) (node (lf 810742502000967812) (lf 1035941177416278150) (lf 2089143) (lf 138549740404776)) (node (lf 4228243495) (lf 132506252353737) (lf 3244303) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 106114751783085) (lf 1531274456545656852) (lf 3195179)) (node (lf 46732801187861) (lf 33539064487979) (lf 7315431461) (lf 3457383)) (node (lf 270367) (lf 9371810785588483047582) (lf 69826572574767) (lf 15435874311)) (node (lf 8560081976655523119240) (lf 120410416455883) (lf 17181941948) (lf 15704965226))) (node (node (lf 581639) (lf 33538930286643) (lf 136904298930329) (lf 3440955)) (node (lf 100615985504407) (lf 33539064504365) (lf 136905372803273) (lf 3473779)) (node (lf 123708011454621) (lf 5570617411) (lf 1974385) (lf 14227767313)) (node (lf 129205167022243) (lf 15906480331) (lf 141304224686273) (lf 131954281152576))) (node (node (lf 1679517) (lf 103366241058964) (lf 68725987057741) (lf 3490121)) (node (lf 1269787) (lf 103916399665325) (lf 130857723322570) (lf 3408255)) (node (lf 2751766563) (lf 117111747322053) (lf 8892402629997261095088) (lf 16644243480)) (node (lf 15906250925) (lf 1071971074416656582) (lf 3514795) (lf 16644784218))) (node (node (lf 1187977) (lf 101717107875993) (lf 6510321745) (lf 3408215)) (node (lf 1946378261) (lf 1564735) (lf 8389501005) (lf 16107217008)) (node (lf 10846892702916925472774) (lf 1477220814650114056) (lf 17249018073) (lf 109963242962996)) (node (lf 12819243183) (lf 6107603027) (lf 3277077) (lf 16644964464)))) (node (node (node (lf 873787397950718084) (lf 132503030833321) (lf 14295793812) (lf 3211569)) (node (lf 99516339626131) (lf 11584825526706189451290) (lf 1603340847549022244) (lf 3441003)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 69826438324271) (lf 2031623)) (node (lf 1400875) (lf 129207314800843) (lf 8523735103) (lf 17047142526))) (node (node (lf 1630343) (lf 33538661834773) (lf 6241869851) (lf 3375425)) (node (lf 1253401) (lf 68723570860061) (lf 1117024664621465800) (lf 3449251)) (node (lf 1335331) (lf 13624729795) (lf 1657386792527724592) (lf 2031633)) (node (lf 3020251173) (lf 1062963875027697860) (lf 141303956119745) (lf 126457259802696))) (node (node (lf 9961593105864873607174) (lf 1515577) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 50031738707987) (lf 139100906021021) (lf 130857655943338) (lf 10201636888)) (node (lf 3557105701) (lf 954875284611965060) (lf 811091) (lf 102265856147496)) (node (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 3178765) (lf 131956428636256))) (node (node (lf 1812111379) (lf 136902151184565) (lf 140752589619360) (lf 3342685)) (node (lf 4093911069) (lf 69823216705583) (lf 132507057873069) (lf 17046741118)) (node (lf 127005338427555) (lf 128107132035269) (lf 16711884985) (lf 126455917625396)) (node (lf 16040452263) (lf 680003) (lf 3162395) (lf 17047683198))))) (node (node (node (node (lf 548899) (lf 62125695672361) (lf 51132995625029) (lf 3227941)) (node (lf 10403111059) (lf 136902151184553) (lf 876643) (lf 3424613)) (node (lf 10805813403) (lf 106115691405471) (lf 1080994218401956012) (lf 1490951)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 208915598770268) (lf 12483739706))) (node (node (lf 1122437) (lf 3959857203) (lf 136904298930389) (lf 3473717)) (node (lf 117110136348821) (lf 104466222637226) (lf 1612345298024710182) (lf 3408241)) (node (lf 12819095703) (lf 9445602264933595545776) (lf 132507192090799) (lf 10201735192)) (node (lf 129204361732267) (lf 7315497035) (lf 141304359002337) (lf 126456320278586))) (node (node (lf 7379382255801213173892) (lf 11363446580124630417428) (lf 14698496154) (lf 3359043)) (node (lf 119307280507029) (lf 68723839311901) (lf 59930565173291) (lf 3416479)) (node (lf 6644129827) (lf 5167947843) (lf 132507057856721) (lf 12215058456)) (node (lf 7315234853) (lf 647243) (lf 3195139) (lf 126458065109076))) (node (node (lf 1695903) (lf 1405158271937216536) (lf 8523620383) (lf 3342673)) (node (lf 120407194820755) (lf 139101174472861) (lf 7315742797) (lf 12482723845)) (node (lf 99517413499043) (lf 6912794691) (lf 2040039) (lf 126455112319016)) (node (lf 3154468903) (lf 123709085556937) (lf 3326221) (lf 131956831289446)))) (node (node (node (lf 1597573) (lf 91882494582086001678942224) (lf 1531274456545771588) (lf 3309863)) (node (lf 46732801122323) (lf 9150449853405433495704) (lf 6913024067) (lf 3359079)) (node (lf 12684894365) (lf 105015911309487) (lf 69826572574827) (lf 14227767303)) (node (lf 128105521160359) (lf 58829979639883) (lf 141304224653501) (lf 14631223386))) (node (node (lf 73735) (lf 3959840787) (lf 136903762026649) (lf 3277113)) (node (lf 1237015) (lf 1548349) (lf 132506789404841) (lf 3359091)) (node (lf 123705863954585) (lf 9445602263833815416992) (lf 9372026984762366017710) (lf 1491089)) (node (lf 102816082649251) (lf 6241755205) (lf 141304224751841) (lf 119859653066816))) (node (node (lf 630829) (lf 103366442524836) (lf 68725718605901) (lf 3375433)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 13355929156955920744490) (lf 3539325)) (node (lf 93469629776035) (lf 5704851525) (lf 132506789224625) (lf 126454038577176)) (node (lf 15906218155) (lf 14027448519) (lf 3350935) (lf 138552693194836))) (node (node (lf 270353) (lf 106115288719529) (lf 1040463) (lf 3473749)) (node (lf 981871590655615122) (lf 9298023808194401632412) (lf 7584194605) (lf 15435874309)) (node (lf 1368103) (lf 1035941177349128326) (lf 1892535) (lf 12215287860)) (node (lf 7449468967) (lf 8855378520966094717072) (lf 3260687) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 14497259716) (lf 3244331)) (node (lf 83418980732527781374738436) (lf 11584834534455804051498) (lf 195720318304324) (lf 3506535)) (node (lf 4228112411) (lf 1581121) (lf 69826438324327) (lf 15436144742)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 140754468831420) (lf 16107618416))) (node (node (lf 1122439) (lf 31339638579237) (lf 136903761928345) (lf 3522875)) (node (lf 711652314142883974) (lf 33539064504349) (lf 136905372803241) (lf 3506547)) (node (lf 123708011454617) (lf 97322144410151951708749891) (lf 1657386792662171728) (lf 14630469649)) (node (lf 837765199746654370) (lf 14027432133) (lf 141304224555201) (lf 16644571200))) (node (node (lf 1679533) (lf 846777897163456660) (lf 68725987057693) (lf 3539273)) (node (lf 32437673631771) (lf 103916399665309) (lf 130857723322538) (lf 3441023)) (node (lf 3557072931) (lf 918844288368394372) (lf 9445818464107209818288) (lf 138548666662936)) (node (lf 12684992677) (lf 1712209) (lf 3547567) (lf 139652607492186))) (node (node (lf 1319057) (lf 136901614297241) (lf 123709622460577) (lf 3424599)) (node (lf 4093878299) (lf 69823350956091) (lf 8389500973) (lf 2031621)) (node (lf 96218610196643) (lf 1477224663142154248) (lf 17249018041) (lf 116560312827956)) (node (lf 12819226795) (lf 5704933443) (lf 3277079) (lf 138554572243056)))) (node (node (node (lf 73733) (lf 132504104607917) (lf 680007) (lf 3195187)) (node (lf 117108525670547) (lf 11584834533905444192282) (lf 195720318058532) (lf 3457387)) (node (lf 10805829783) (lf 11806208974138999439392) (lf 69826438291535) (lf 2031751)) (node (lf 58827831894059) (lf 129207314768067) (lf 210015244632126) (lf 105565599039546))) (node (node (lf 40134926082057) (lf 29140480991253) (lf 51133398278171) (lf 3408193)) (node (lf 10330428900450345598996) (lf 35738221977645) (lf 1117024664621465768) (lf 3187075)) (node (lf 2617548835) (lf 111063963566275) (lf 132507192107241) (lf 2031761)) (node (lf 7315234859) (lf 1695823) (lf 141303419248833) (lf 128656283091016))) (node (node (lf 1302663) (lf 35737953542185) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 10404368998033204142098) (lf 106115557138605) (lf 1941613) (lf 11275378728)) (node (lf 3557138469) (lf 1630279) (lf 811059) (lf 109962437656616)) (node (lf 1433647) (lf 101553901350691461298487312) (lf 3195149) (lf 16644833376))) (node (node (lf 5570207763) (lf 101716973658265) (lf 140752589553824) (lf 3318163)) (node (lf 6241394717) (lf 69823216705567) (lf 139104127639757) (lf 10201653272)) (node (lf 8486322021408760414342) (lf 128107668906181) (lf 141303956185305) (lf 128654940913716)) (node (lf 16040583343) (lf 679955) (lf 3195163) (lf 139654889193596))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446957) (lf 51132995624981) (lf 3309861)) (node (lf 1220629) (lf 136902151184537) (lf 811075) (lf 3457381)) (node (lf 10537361557) (lf 140200686117051) (lf 1135037413930401964) (lf 1491079)) (node (lf 10920688686960707141640) (lf 8560262142083443769480) (lf 208915598770236) (lf 12886392896))) (node (node (lf 1220741) (lf 3557187619) (lf 123709622493337) (lf 3506485)) (node (lf 6641530511650192507012) (lf 104466222637210) (lf 15638257831) (lf 3441009)) (node (lf 855771900802187414) (lf 9445602264933595545760) (lf 131407411994831) (lf 12080021521)) (node (lf 102815948431523) (lf 5436448837) (lf 141304358969585) (lf 16644522042))) (node (node (lf 7379454313395251101828) (lf 11363464594523139899412) (lf 14698496154) (lf 3391811)) (node (lf 88520954912905) (lf 68723570810925) (lf 61030076801067) (lf 3441021)) (node (lf 11208532131) (lf 5704818755) (lf 141303419347153) (lf 102264782405656)) (node (lf 11879686315) (lf 647239) (lf 3219847) (lf 128657088397396))) (node (node (lf 1695919) (lf 106115288719541) (lf 1040475) (lf 3375445)) (node (lf 120409073901723) (lf 139100905971885) (lf 7315742765) (lf 13422862408)) (node (lf 99517413531813) (lf 6912860231) (lf 2039991) (lf 128654135607336)) (node (lf 4228243499) (lf 132505178579145) (lf 3162383) (lf 16644882534)))) (node (node (node (lf 1204359) (lf 91882494649641645491191824) (lf 1531274456545771540) (lf 3408169)) (node (lf 29139004497941) (lf 1531963) (lf 6913024035) (lf 3408231)) (node (lf 12684861589) (lf 105015911309471) (lf 69826572574823) (lf 14228185172)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 17181941996) (lf 15033876576))) (node (node (lf 188423) (lf 11289668610479358230546) (lf 136904298930377) (lf 3359035)) (node (lf 10256524826167014998022) (lf 35738222026805) (lf 136904835915977) (lf 3391859)) (node (lf 123708011454623) (lf 5033730115) (lf 9372026984762097385646) (lf 12482723857)) (node (lf 129204361715875) (lf 7315628109) (lf 141304224751809) (lf 126456722931776))) (node (node (lf 9887797121271134814212) (lf 103366442524820) (lf 68725718605853) (lf 3408201)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 13355938164155175485482) (lf 3359103)) (node (lf 1351717) (lf 5704884293) (lf 9445818464107210014928) (lf 128653061865496)) (node (lf 11879686309) (lf 13893198023) (lf 3449251) (lf 123159932829786))) (node (node (lf 401425) (lf 106115288719513) (lf 1040415) (lf 3490133)) (node (lf 1286173) (lf 9298010295745849426076) (lf 68727060930637) (lf 15436128358)) (node (lf 56627600613411) (lf 1646665) (lf 139654621610166) (lf 102266661453876)) (node (lf 11879702699) (lf 8855446076609906966672) (lf 3293455) (lf 16644915306)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 118761551593620) (lf 3309867)) (node (lf 99516071190675) (lf 11584834534455804051482) (lf 195720318304292) (lf 3359083)) (node (lf 253979) (lf 11806208975238779568176) (lf 61030076833839) (lf 16107044871)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 16980476092) (lf 2031798))) (node (node (lf 1237127) (lf 31339638579221) (lf 1117012018828214424) (lf 3277119)) (node (lf 819738705199775878) (lf 68723570860085) (lf 132506789159081) (lf 3539315)) (node (lf 7084274890716363292816) (lf 13356277955) (lf 1657386792662171696) (lf 15435874321)) (node (lf 1053937981860438178) (lf 15906513101) (lf 141303956250849) (lf 138551351017536))) (node (node (lf 918828892453732484) (lf 12819308727) (lf 68725718556749) (lf 3162443)) (node (lf 50031738724379) (lf 139100906021045) (lf 1071986469458493610) (lf 3473791)) (node (lf 29140078370853) (lf 954873085387358340) (lf 9445818464106941382832) (lf 98967321215016)) (node (lf 15906218149) (lf 62127843418185) (lf 3383707) (lf 126458870415456))) (node (node (lf 1450129) (lf 106115288703145) (lf 140752589619408) (lf 3490135)) (node (lf 6241361947) (lf 69823350956079) (lf 139104396091627) (lf 2031749)) (node (lf 100616656707747) (lf 1477224663142137864) (lf 16712016089) (lf 119858847760436)) (node (lf 16040452267) (lf 5704933395) (lf 3408153) (lf 139654083887216)))) (node (node (node (lf 172037) (lf 132504104607913) (lf 679959) (lf 3375413)) (node (lf 117110136283283) (lf 105016045559963) (lf 1892455) (lf 3539307)) (node (lf 12819112095) (lf 106115691389105) (lf 69826438291503) (lf 16912449543)) (node (lf 10994520702001000833058) (lf 981897982156300482) (lf 17249067247) (lf 109963645616186))) (node (node (lf 79791760533807327459983364) (lf 31339638464533) (lf 1794250) (lf 3440961)) (node (lf 10330428900450345582600) (lf 35738221977629) (lf 1080992019110232232) (lf 3219847)) (node (lf 2885984291) (lf 1613893) (lf 141303419363561) (lf 16912449553)) (node (lf 3288703013) (lf 5436465227) (lf 9482770504547611443392) (lf 16644636744))) (node (node (lf 1433735) (lf 35737953542169) (lf 794715) (lf 3342667)) (node (lf 120407194837147) (lf 106115557138589) (lf 7584194667) (lf 12080685108)) (node (lf 88253503491431971867082756) (lf 56629748359235) (lf 679987) (lf 116559507521576)) (node (lf 3288719399) (lf 114912858317001) (lf 3244301) (lf 138553498501216))) (node (node (lf 5570256915) (lf 136901614280873) (lf 1153045214162190496) (lf 3514795)) (node (lf 4093878293) (lf 11732417495893935505438) (lf 139104127639725) (lf 11275395112)) (node (lf 8486322024707362447494) (lf 128106595131529) (lf 1153058409375531192) (lf 16644472884)) (node (lf 8781505959783715651750) (lf 6107586627) (lf 3277083) (lf 8781505959783715651750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16142e7c5cf0d8d 0x20062f4805a8fff 0x16c2e286bf0bd1 0xb042c34803800e) (w 0xa9a403c4e9100b 0x13f402b48098596 0x53c24b480b89fe 0x170435e85da901b)) (q (w 0x2046003880f809e 0x170400348138126 0x205628584a28b83 0x177602785c70bb9) (w 0xecc02b45e98bd2 0x136e26a84db03b2 0x203a40bc2db1015 0x1a1a407c00702ba))) (q (q (w 0xd1c24a48198ba2 0x207607484409037 0x163a349c6ab0d25 0xecc222481f8766) (w 0xecc0e680569043 0x1a5e36886969047 0x201426488258d82 0x1322413c48509c6)) (q (w 0x132a414c48509c6 0x1a415c48509be 0x171e2e385c5090e 0x1262416c483092d) (w 0x1b44346482f869a 0x89415b82409063 0x20d635d86d49067 0x18ba329c5d30ca5)))) (q (q (q (w 0x20de14a862f8bae 0x1262305c6b90c15 0xd8425048398906 0x112622485889077) (w 0x189241ec6d10d9d 0x1b14334483f9032 0x19bc33f86268cd3 0x1a1c355866c9083)) (q (w 0x211624c88438822 0x15a2e9c5d30cdd 0x175431442e385c6 0x175c367859c8c53) (w 0x211e10f832c8cdf 0x1ab2361c6c50d85 0x21262b0861f0da2 0x1042425c2b10b11))) (q (q (w 0x8c00f884d87e2 0x214610f832a909f 0x16722fec6bf0bf9 0x1af42fd48538792) (w 0x21561a984148bf7 0x17e241ac8350b39 0x140c02b45f98cfe 0x1a0e362868290af)) (q (w 0x128242cc6c50c41 0x21642fb485b86ba 0x120c28784a28bef 0x217e24184a490bb) (w 0x143c430c4830941 0x21962e7862290c7 0x20e242bc50110ad 0x93241cc0230042))))) (q (q (q (q (w 0x210c417486785c2 0x175c340849890d3 0x20f4340486b8d9e 0x21be170859290db) (w 0x1bb2438c5670dc1 0xadc14b46ed9072 0x16c2e685f090e7 0x17c6165824c8b9b)) (q (w 0x161a423c277108d 0xd8c250487589d2 0x18da43cc48b10ef 0x16c17f85ed0d42) (w 0x18de43886f485ff 0x1a02376c4a90dd9 0x1b44338487b9062 0x19d635d86748ce3))) (q (q (w 0x1b0243ec6c50c1d 0x1a1c24c487f907a 0x18822e8c66d0ba2 0xb84127462190fa) (w 0x1a1e17285928cdb 0x163c281850100ae 0xb8e17282e290fb 0xd622d9c5b310f9)) (q (w 0x195a43ec3390762 0x1ffc34246578d7a 0x22061a684950fff 0x1622441c0910485) (w 0x174c20748858582 0x138c2c246cb8d96 0x17062e185c0910f 0x12522e1c8430929)))) (q (q (q (w 0x2442074889869a 0x176c027488b87e2 0x2136048884c8bb7 0xe3a446c08f0485) (w 0x223e26784cb074a 0x17122f4c5e900b5 0x1c30485c58d7e 0x224e2b3872c9123)) (q (w 0x161a44ac5ab0b1d 0xd3c24a489789c6 0x1612272c48509ca 0x224c39e489988a2) (w 0x226e2d8858e9127 0x12522c5c4e30b15 0x99c196489d8696 0x228628a84a2913f))) (q (q (w 0x14da2e7c5cf0d09 0x173c44b48a3830a 0x229e28a84a0914b 0x1902454c681092d) (w 0xd3442145d58baa 0x121424b46419112 0x22ae1f8840e9113 0x14da456c3f10819)) (q (w 0x1ab42b048af8412 0xabc14b46ad8bae 0x22ce35d86909163 0x137424a48b58daa) (w 0x22e60ad882c916f 0xa2e14580a30519 0x134a146c15b0481 0x1b4435148bb8a5e)))))) (q (q (q (q (q (w 0x1612367c6cf0d47 0x175e34685d70d82 0x132a45ec2b70b11 0x17ac02d4825904a) (w 0x22fe26f88888bd7 0x1672460c36310c1 0x1aac35448c385ea 0x23161a684128d53)) (q (w 0x1942463c4e90a69 0x232636386518d76 0x175e27485d710c5 0x19aa342c6bb0d09) (w 0x1744206466b8d76 0x233611282409197 0x2bc2f686a10be9 0xac20d40af80b6))) (q (q (w 0x43c42b45f5804e 0x21ec24a48cf804e 0xce41d048d18942 0x20fe41f824091a7) (w 0x1f8a2f3c6bd0bcd 0x22e246ac483090a 0x1e1241fc15b107e 0xd3446548d7844a)) (q (w 0x1abe357856091b3 0x236e029805505d5 0x15a348c8350d21 0x10fc0ec8109103e) (w 0x23762c988358882 0x237e02980510a09 0x1674470c2f50f0d 0xa9408484da91c7)))) (q (q (q (w 0x1b0c35248e58556 0x23a629b88e78b0e 0x155a475c4830945 0x1f0a476c5bd07d6) (w 0x1a8c34648ef87f2 0x1a8e2b387ca8d1b 0x49a478c19b1055 0x642093c12f01ce)) (q (w 0x33a479c14f02da 0xa9247ac041086a 0x1a8c3c5414b8296 0x23de0a4816a8d47) (w 0x1a47cc1b10549 0xedc2ab45c58b8a 0x11d42ac48fb8aa2 0x13c33e85e291fb))) (q (q (w 0x23fe08082428bc7 0x240604782c90485 0x240e22a82c90b11 0x16a482c1cd036d) (w 0x6ac15245e78bce 0x13e427d8056920f 0x1a6636286989213 0x904311c6bb0c45)) (q (w 0x1a76355869c9217 0x134a486c041070d 0x1672487c39b0a4e 0xb442c946cf8d9e) (w 0x24461cd843e85a3 0x244e094825f0631 0x21f2110c1c70441 0xec4469487d8056))))) (q (q (q (q (w 0x5a6014816891a7 0xd6a0b5c02902d5 0xac1aa435b8056 0xd66015835886ab) (w 0x5f20c0c0390301 0x1d409c417d8072 0x2e601b80b88273 0x2da0bfc03902fd)) (q (w 0xdc05a40b7806e 0x11601a8044816b 0x4da021c0350085 0x1dc111413780ea) (w 0x2ae01380aa8447 0x29a054c0270151 0x1e41f64027804e 0xfb603c83ee814f))) (q (q (w 0xd5a01ac035008d 0xec1b5402b8056 0xd5e01d8368808f 0x8821b4c03b06d9) (w 0x9ec2f8407780ee 0xdae0e488f68443 0xfa1b6c07107b9 0x1c41ed401d803a)) (q (w 0x5ce0188172807f 0x82a0afc02102bd 0x7c04a420b80de 0x1b6036812a812b) (w 0x832095c06f0421 0x1bc107420d80de 0x84614488f4841f 0x1a1edc48311a1)))) (q (q (q (w 0x172c00343dd8b92 0xfbe2f0804e800f 0x13a2e4c5df009d 0x17b402d404f8bca) (w 0x16e2f7805a8b97 0xcd2117c61d045d 0x192419a45df8c8a 0x179632383348bc3)) (q (w 0x158219ac64b0669 0x1ac42b045ed8d66 0x187635a85608bdf 0xcd22b0c6b70ac1) (w 0x19fc33b43358d56 0x18d632186348c8b 0x18c22efc6d10bbd 0x1b142f246318d8a))) (q (q (w 0x190e36286ae8bcb 0x17ba2f0c6bb0bc1 0x1af430845ef8d76 0x184e35f86128c23) (w 0x8ba323c6bf0cb1 0x1ae4302422f8d7e 0xf7635c83dc8c0b 0x172a1f7c6a107dd)) (q (w 0x19f432e45cb8d42 0x1e33e80068c93 0x13a02dc67d00b5 0xdc00d404f8c72) (w 0x186030801a806f 0x6a01cc0390035 0x17400d403b8076 0x17e02f801a80bb))))))) (q (q (q (q (q (q (w 0x6a31cc6ff0035 0x1bf400d464b8e2a 0x1976381801a8cb3 0x6a33bc70b0035) (w 0x1c7400d467d8e46 0x1a86390801a8cff 0x6a355c7070035 0x1c6400d46af8e1e)) (q (w 0x3e00780688037 0x1a2008c01100d1 0xb400e40138026 0x94022401d80d6) (w 0x10e0128042805b 0x1da012c0250069 0xa41b5403583de 0x11636e86388053))) (q (q (w 0x1962034c6ef0c95 0x1b7c32e40778db6 0xdae373867683df 0x19fa31cc6fb0cf9) (w 0x1be4350464b8dee 0x197637186aa8cb3 0x6a33bc6eb0d5d 0x564416401b8de6)) (q (w 0xcf61ce833c8cfb 0xa36112825d0519 0xe741cb83550829 0x93c0ea81688cff) (w 0x20ca350c09f04a2 0x9d43b646ab82b6 0x21942c342758e86 0x1abe15b84e90d56)))) (q (q (q (w 0x1352350c0150d41 0x1abc3bf41c7838e 0x1d12357c7690f4e 0x92131c75904c6) (w 0x138c3f6402580e6 0x121424a407389d2 0x235427184948d63 0x1ad624588a08d67)) (q (w 0x1ade0d9890909a9 0x1ae60fb81fb0299 0x93a35dc4e30f25 0x239235ec0a505be) (w 0x117c3ea46bf8366 0x119c3e7445f8fc2 0xa3222fc45f08c2 0x15ac3cb428d855e))) (q (q (w 0x1b461a7840c8d8b 0x1e3a36ec5670f19 0x159c3ac46df8ace 0x1bce2b3878a8ddf) (w 0x163c2c982e51015 0x1bee2b3876c8df3 0x190a37ec56308bd 0x187c14646ff844a)) (q (w 0x36e06d88108e07 0x1c1e17e82fb0bd1 0xc5a385c2870afd 0x902387c20904ba) (w 0xace159871582ae 0x1fca38cc209062d 0x200a38ec7690e1e 0x190a390c17102de))))) (q (q (q (q (w 0x10041ee472387fe 0xfd41fb85c08803 0x156c20484988fab 0x89415947e1848a) (w 0x228631a86d88567 0x17d62c785f511b9 0x163a450c8a1052d 0x1e6241ac593106a)) (q (w 0x56c46648d18ace 0x23960ad849c91bb 0x3721bbc03d06ed 0x184c0d0829b00f6) (w 0x3c01c48f58bfa 0x24c12140398026 0x245611282b511ef 0x135248bc3f10bdd))) (q (q (w 0xab446e49198352 0x9c43a248dd8b26 0x159c371491b850e 0xa5c0698440923b) (w 0x1e1a490c2ad123f 0x159c3c949238ace 0x121448e880b124b 0x1a1e26e8687092e)) (q (w 0x1ed2493c08d0821 0x56c3b4492985ea 0x165649085949257 0x1042490c4850fdd) (w 0x1ab4454492d869a 0x24be2b3879a9153 0x23443fc49318ff6 0xfd41fb85c49267)))) (q (q (q (w 0x22ac1d68410926b 0x1b406e809107fa 0x200430085db0bfa 0xf2407882030bce) (w 0xc6418b811703d2 0x18f414b82950b3a 0x2164317883d0ba6 0xbd4112861f0c4e)) (q (w 0x171a036c25d055e 0xd341b940f18912 0x171e37d877e8407 0x24d22fec4610fb9) (w 0x1a4c2f6460182aa 0x24de23086de8df7 0x23420749398bfa 0x23406e493b87ee))) (q (q (w 0x24f611289150486 0xa5a49fc093048d 0x1b04311862f127a 0x187a4a0c2250d8e) (w 0x20de15981bd106e 0x161c22b84590bb6 0x179c2ff8941117a 0x250611282b70b96)) (q (w 0x115c49e85fb0bb5 0x245415988bd052e 0x1b4c31186c30c62 0xadc4a088530daa) (w 0x234123493d844a 0x12c0ab80dd1287 0xa540a284c70342 0x188c2f7862f052e)))))) (q (q (q (q (q (w 0x131e11286c70d82 0x3724a2c6df0fb9 0xfbc03d89478bfe 0x252611282b30486) (w 0x1e424a5c5670e09 0x6824a6c5670aca 0x159c39544c5898a 0x254628a87e6929f)) (q (w 0x1da24a9c5cf0b0d 0x20da4aac7590ace 0x443254837844a 0x116008804492af) (w 0xacc0e086210311 0xfbc33c415782ae 0x17dc05f418988b6 0x62407e81011202))) (q (q (w 0x22f42c383af02ae 0x18ca05fc225056e 0x40414b82430c46 0xebc41b818901ee) (w 0x89415b88bd0b0e 0x17de49c893082af 0x18863c685670fa5 0x3c009801103dd)) (q (w 0x13d42c341ef8e52 0x19f627a867c8e53 0x20de17e82fb1001 0x223611282b51119) (w 0x1772480c6130341 0xad447f4959875e 0x20c01342b5844a 0x138429a48ff820e)))) (q (q (q (w 0x15b43cb44e187ae 0xbd4157891292b7 0xf3e1e783a092bb 0x1772387c2af0e1d) (w 0x257e130888d0566 0x1e424b0c5670f29 0xadc43a49638ace 0x7c010824692cb)) (q (w 0x814278853692cf 0x25ae130888292d3 0x24fa432c8651179 0xfdc49a80dd02a2) (w 0x200430b85ff098e 0x188c4b3805b0b96 0xa540f482970d8e 0x131e11286c10c5e))) (q (q (w 0x7a4400850d1201 0x214c2ce8151022e 0x1c1c27088f483d3 0x138617d82fd106e) (w 0x24060ad894301e1 0x115c22c89690e0d 0x24c1a48706927f 0x25b631182429287)) (q (w 0xdc2262c1450989 0xec41aa496f86c6 0x5bc25149718672 0x228c416448f891e) (w 0x161a451c85d09d2 0x1622278c2b909e2 0x25d622a89738576 0x1c724bbc5b50ff1))))) (q (q (q (q (w 0x1c6238ec7b5055e 0x7a414a4719855e 0x20f415988cd052e 0x18f431d86230c62) (w 0xa343da41e98c7e 0x25ee12e87b492f3 0x25e442c863d0e39 0x1c762fb89771252)) (q (w 0x16724bbc48b0c85 0xbc21049798a1a 0x20d43e9497d8066 0x1fe439e86f708ce) (w 0x1e423e471d8e3a 0x144c2ce407580ea 0x14e24bfc2fb00f3 0x17b24c0c07100de))) (q (q (w 0x7a438c49839032 0x1c7638e876883d3 0x22fa4c2c8410821 0xedc17148bf82b6) (w 0x1b8c2c7859308ee 0x1b8e2dd85671126 0x24b61f880911259 0x1b9a4c3c7c70f7a)) (q (w 0x261c37c86eb125a 0x1d3c36d86f88dcf 0x237431385d30dce 0xa4434b882a8dcf) (w 0x56c45f88cd0d02 0x22fa148c50d0b3a 0xa4614886d50d0a 0xa443128819117d)))) (q (q (q (w 0x12144c142918dce 0xfc42c7874f0d0e 0x1b6c3a4815b0df2 0x89403a829104c2) (w 0x10bc21284330b76 0x80a03ac9610dc6 0x1d44684203807a 0x4340ec82ea80eb)) (q (w 0xa3c23d858f0b26 0x119c03642918b5a 0x10943a887c912d6 0x1ecc15782910866) (w 0x11c438b86f10e72 0x143447a406d844a 0x16740a880f31002 0x90c159829712fe))) (q (q (w 0x188c318883d119a 0x1c6431f863d0c76 0x1cd417a82af04ba 0x11b423387ad0e22) (w 0x29a079c22508de 0x110c23e86258796 0x7641758109021a 0x3cc2c7859311b6)) (q (w 0x16b40368291085e 0x9740f4406d851e 0x1fd43db82f5055e 0x1d4036871f0e7e) (w 0x1b638e82250bee 0x187203ac25f1105 0x7a620880f38ba6 0x1b638e806d0ddd)))))))) (q (q (q (q (q (q (q (w 0x1b32148c28f0d5d 0x115c38342af8c6a 0x18ee45e84f108b2 0x1a1e31486cd10e9) (w 0xd042c388c906ed 0x257c1ee84ef07ae 0x109c3df87530112 0x1c6c37a82b70846)) (q (w 0x20dc1a0c5eb0e76 0xbec17e873b0e36 0xa4614887f285f7 0x166c23c83d5118d) (w 0x1aa417a87b5026a 0x9843a989650d92 0x2502148c2910fe6 0xa5c4bf8853022e))) (q (q (w 0xadc112862f107a 0x2524450897e86ef 0xf5e15b8225127a 0x18d440086d912fd) (w 0x113422782970bba 0x89445e84f10876 0x10ee2358469056e 0x2594360862f123d)) (q (w 0x1fcc15b82250fa6 0x2fa148c29108ce 0x109c3df8753007a 0x1bd423887cb0846) (w 0x11b431d40bf8e76 0x1cec38d86f5017e 0xbee23682fa817f 0x10c43df846d09c1)))) (q (q (q (w 0x1f2c4b589150ea6 0x90c159815105f6 0x188c354862f1066 0x2fc36386c90d82) (w 0x1c6c37a82b7044a 0x22aa05fc59b0e76 0x25a449f88ad1286 0x1b1c364866b0d52)) (q (w 0x1efc3e5846d0c76 0x9843a98431084e 0x1bd42cd8467017e 0xf5a05fc73b0e36) (w 0x115c1bb861f08de 0x11c445e815708b2 0x2fc39d871b0dea 0x45c1a0880082af))) (q (q (w 0x25fc42987cb02a2 0xddc4198243052e 0x1b04311862f107a 0xadc11281570d8e) (w 0x2fc39d871b0dea 0x1b04263866e82a3 0x1f2c237846d12ca 0x5441308753084e)) (q (w 0x1cec14880bf08ce 0xadc2fb87f30e36 0x22c07840bf80da 0xf041d388370bba) (w 0x23944b382470a6a 0x1a1431186a9092e 0x23a436386c9040a 0x8940ad84e90b0e))))) (q (q (q (q (w 0x253c4a5859b056e 0x1b3c4c0408b92c2 0x3dc0c441518a1e 0x13c421d829709de) (w 0x1b0c31888bd0b0e 0x200a0abc2b7044a 0x514243811700f6 0x125c1238295052e)) (q (w 0x1b0434286230c5e 0x56c27485870d8e 0x55c369897f10a6 0x252c15b822508e2) (w 0x5140a8894c828b 0x2404400414590e2 0x214c204811712fa 0x125c123829712fe))) (q (q (w 0x19d4317883d093a 0x1b1c36086850c46 0x8940ad84e90b0e 0x259a0a2c145056e) (w 0x239c29d41518d0e 0x514038806f09d2 0x22c15b822502a2 0x1b42fb80bf12c2)) (q (w 0x4fc0dd81a080db 0x22e2d8859280df 0x120205fc21d0aa9 0x1bdc2d9414587d2) (w 0x11da0a8c7b50e7a 0x4c01b415787d6 0x122c40a42058022 0x22411482428523)))) (q (q (q (w 0xf1c08c88008567 0x90c420840e85f7 0x217434685368683 0x143c27481eb03c2) (w 0xf5e2ee82fa86ef 0x181c105880502bd 0x40c2ee85e30c36 0x70c09e83ad03be)) (q (w 0x16142c389810a6e 0x125441c885d1146 0x22cc36186a9105a 0x1b5436986d70d0a) (w 0x1026287848309d2 0xf1c1d38461007d 0xea4239803e881f 0x125440c86c90b0a))) (q (q (w 0x14d42f38661081e 0x46424184e91302 0xd8c019859d06ee 0x103e2878409078e) (w 0x1cea1ebc03307ad 0x70c1eb843b929e 0x16142c383ad0206 0x1b0c41684951072)) (q (w 0x103c35386a50d0a 0x16741bb848309d2 0x1c6a1ebc50f0812 0x11362f3840f9296) (w 0x40c0e185db0782 0x20b42c389810a6a 0xeb434186c30d4e 0x175c34788b30046)))))) (q (q (q (q (q (w 0xddc1eb84a107b6 0x143c204859d0232 0x190a1bbc4e90906 0x1ca21ebc489044e) (w 0x5544074409858e 0x122411385ee88d3 0x131e4c1849488e7 0x125c120c55d0481)) (q (w 0x1a92270c6850c46 0x1254277c8af0d06 0x1382278c4850a1a 0x14ee160825d02b6) (w 0xa9c15481f51209 0x7940a0819e8baf 0x18ee08d84788c6b 0x19be15381cb0555))) (q (q (w 0x125233ac1cd0551 0x1202343c6c70d0a 0xcdc1b4468d87d6 0x1b6e1f583868d5f) (w 0x1b8e17382e900ad 0x1b9e1b283671005 0x141a375c4b30711 0x93a377c05300a2)) (q (w 0x1bde14086f18146 0x1b02388c15d1111 0xd1c40847178d5a 0x1b1c2c34719869e) (w 0x9142ad89848e3b 0x9160ad834d105e 0x121e24384890b81 0x1c7e3ea860302bd)))) (q (q (q (w 0x962394c1b109a9 0x189239ac1790612 0x4d423d847d0862 0x40c07f88aa8c4b) (w 0x3f407c88aa81ff 0x22b207cc0ff0632 0xc5a07fc3a70752 0xe3a07dc31b01f6)) (q (w 0x12cc2bf431b865e 0x47405c43a98b72 0x1ce615f88f6823b 0xc4a39ec2c1062d) (w 0x6c4155473f83fa 0x1ece22888bc8ea3 0x162238ac2bd0e29 0xd1c20647b78896))) (q (q (w 0x7ac0ef83168f93 0xbfe08c82fe862f 0x1fd61cd852309a5 0x2c004891d0c95) (w 0xbe42f44009801a 0x3628a859c8017 0x56c122855d105d 0x6e1bb801a848b)) (q (w 0x922101c3630405 0x91215ec2bd02ba 0x2d2122c34d1086 0xb0c2c341218242) (w 0x2194419455d89ea 0x205625a857e901f 0xfc4419c0910489 0x21062da86f89073))))) (q (q (q (q (w 0x11a61a7834708d1 0x1972420c0091081 0xca2421c64b0ace 0xec41cf48658216) (w 0x21c61dc8354873f 0x202a40bc009102d 0x2426d480b8012 0x15e004805689b7)) (q (w 0x16ca411c0091045 0x2417145b38012 0x215e004885685c7 0xea43ac0091211) (w 0x24030403b8012 0xde004803680c3 0x17a02ec00900b9 0x2435f405f8012))) (q (q (w 0x1ade00486b68d7f 0x1be201cc0090071 0x2441a46f98012 0x8160048204906b) (w 0x17a2004c0090dc5 0x43c01346e3840e 0x4c00780769107 0x127203bc7250022)) (q (w 0x1202392c0230042 0x2002444c3eb0b7a 0x1674429811303c6 0x3c009865c9143) (w 0x227232ec72d0022 0x108c23b472d89e6 0x90424c489d87d6 0x164a120c6850c46)))) (q (q (q (w 0x215a451c80b05d2 0x22ae2c9858f05b6 0x10a1ffc3ff0801 0x1e2200c27f0502) (w 0xb5402b407983c2 0x231e12682d585a6 0x1322464c1b309b1 0xb5c15248dd89be)) (q (w 0x239e306817291cb 0x1abe1c386af0711 0x2e2474c0a30831 0x2e606880cf0102) (w 0x125a440c4511101 0x3a415448f589c6 0x16962d2859291ef 0x14d2480c39d087d))) (q (q (w 0x161a1e0c3c10792 0x14ec36349098562 0x804371453b900a 0x115c1a4840c8dc7) (w 0x245622c85888693 0x54075491d858a 0x24f627b858e925b 0x1b3e28686cf115d)) (q (w 0x93249fc4ed0bb5 0x225c24b82ad029e 0x1bc24a0c4e3090a 0x7ac475427984f2) (w 0x250e28f86f18b3a 0x125a448c89102e5 0x8324a4c489027a 0x252e18c831d03c2))))))) (q (q (q (q (q (q (w 0x165a42dc85b0705 0x5240b4494f85ae 0x2206241888092bf 0x9a4b3c2b70b0d) (w 0x4401c4969802a 0x21604281208073 0x44007801300d1 0xf341c440699126)) (q (w 0x6f42624121870a 0xe162b1892e837b 0xbea1e6c26d0e69 0x122c45342fb8066) (w 0x1c5612e8714898b 0x1c8239ac48511b9 0xcc37347218062 0x11a601084688dcf))) (q (q (w 0x14b2036c59900d9 0x15a295c52b00ce 0x1c42296c893020e 0x130c359471189ce) (w 0x13c626f84f08d67 0xe2036c18300d9 0x196201cc1fb1126 0x224c0088013001e)) (q (w 0x229e43e843e8cb3 0x204e1fa81551025 0x81246ec65106e1 0x1d62102c893001e) (w 0x56c3ad496b84ba 0x260e1b183da92ff 0x10bc23b4985869a 0x50c0d0498787d6)))) (q (q (q (w 0x262e1c588289313 0x2636461887f1211 0x263e26e83d50a9d 0x11022acc4b70ab1) (w 0xfac23c49918246 0x14543be49938846 0x265e07182a8932b 0x2004232846b08b5)) (q (w 0x70c1f785dd0cf2 0x146c24b872d0206 0x121444b84e3110e 0x11ec2a384788207) (w 0x116e00b80b48387 0x205228dc0df0881 0x1be22a3c2850b72 0x163a33cc8930b5e))) (q (q (w 0x6d237cc8931146 0x6d626c84d303ee 0x106420d842306a9 0x224c0098044902b) (w 0x224c40584d4808b 0xb5644982d49147 0x17142ee82270e29 0x224c00989568e2b)) (q (w 0x26660eb825292af 0x5aa159c25f0565 0x121447a499b83aa 0x172406a85ea91eb) (w 0x205e449881681ab 0x136a405c8931015 0x224c02b44db9126 0xb6449802c80af))))) (q (q (q (q (w 0x208a021c8930085 0x224c2d948239126 0xb8e44982e28b67 0x233a42bc89310ad) (w 0x224c43a48cf9126 0x4e449801290eb 0x42007c893001d 0x224c35f40119126)) (q (w 0x1ade44986b68d7f 0x20d22fac8930be9 0x224c00448359126 0x210644988408013) (w 0x231a455c8931155 0x224c20048c79126 0x148c292800e8803 0x26760d382a49127))) (q (q (w 0x121444b84e31049 0x267e2d888aa904b 0x2686126828b04a5 0x268e16d82d900ad) (w 0xb3e16782cd00ad 0x422a4c54908f5 0x120c42449a5835e 0x14040044849851a)) (q (w 0x269e2c9858f0a03 0x20424d4c1630499 0x8ac11682bb0572 0x256215cc29d0532) (w 0x22140e088a101fa 0x1b5439e8319100a 0x706160863f0d8e 0x10fc071839700ad)))) (q (q (q (w 0xb7402b42bb8882 0x85c2a942dd85be 0x5a412a42df8a4a 0x6d61ce81b48aa7) (w 0x125a302c6050b91 0x18e231fc4df09de 0x22a31cc00f0026 0x1552280c58f0a02)) (q (w 0xc04153481183e6 0x25661ce84d29143 0x31620d80c50829 0xadc4b382af052d) (w 0x22fc26f84ee855f 0x36e06b80da89df 0x24ec20988130819 0x16f40a24413905e))) (q (q (w 0x18e60088638828b 0x5c4251c5170945 0x14c02a82ee9027 0xdc4329861c9277) (w 0xc4a4d5c36307e2 0xb544cb49ad83f2 0x135427c8875132f 0x76c0c5814c935f)) (q (w 0x38c02b89b182c2 0x229c22083530546 0x15a62b484bd0976 0x15a62b4829f0881) (w 0x15a24d9c9a30b2d 0x25e43fd45698ac6 0x1274340883d0fde 0xbcc253814d029e)))))) (q (q (q (q (q (w 0x1ce3fc80730fe6 0xcfc03989b10979 0x38c02b839b0b2e 0xa8c14f843f0726) (w 0xf4a039c5690882 0xde425788c90a56 0xd6443e802b076a 0xae03985690032)) (q (w 0x5fe2b3817f0299 0xc0411080b9004d 0x76c111831f0642 0x1f6a111c06700ca) (w 0x1f5a18fc7f708c2 0xde63cd837708c2 0xde43fe84610fbd 0x15c41898625063e))) (q (q (w 0x88c0b280270ace 0xdf41bf84b90832 0x10fc1c9835500ae 0x19c0328019002a) (w 0x165c07182a30ad2 0xac2b28441053e 0x594463402b80e6 0x106414580b911fe)) (q (w 0xc4402b83070272 0x1cc2d4847680e7 0xd541be837f096e 0x6421f83930796) (w 0x1ce22080e300ca 0x1aca111c9510fdd 0x1f9c3fc800d10da 0xbcc145c7fb0fde)))) (q (q (q (w 0xd54255833f0b2e 0x6421f83930736 0x229c220829f00e6 0x56c3b340738056) (w 0xc1e24c86b30efa 0xec421f431191aa 0x6403984b306aa 0x3ac222402b8056)) (q (w 0x5400c835900a6 0x1ce015806510fa 0x93218fc3f10f41 0xde616e835984ce) (w 0x10621bfc22510e5 0x3ac22043cb86fa 0x6400a835500a6 0x3aa222c0650056))) (q (q (w 0x59402b40eb820e 0x10621bcc379014a 0x19400a844101d6 0xac039844506fa) (w 0x1ce2de85548057 0x1352036c06d0efd 0x532222c1fd03ea 0x5940ed449d835a)) (q (w 0xac469843e82cb 0xac4c88011088a 0x14c02a82ec8057 0xdec1da835a888b) (w 0xed61bb87f286b7 0x255a075c08301d5 0xf2c1aa44a7801e 0x3ac21f83b10672))))) (q (q (q (q (w 0x229c22081230797 0x1b2448487b48957 0x15a64b8843e8a57 0x26543bd45a986fa) (w 0x1f5e4bf876e8c4b 0x1821e5c3cb0881 0x3a421f88d30672 0xac25587db8882)) (q (w 0x1ec400687ae8fbf 0x21b611288b08f63 0x341b188b50989 0x1fec3f787bf0fce) (w 0x1dfc112829690e7 0x3cc45648b18f4e 0x1fec03687689193 0x22d4006406d8f4e))) (q (q (w 0x1fe41da87e6916b 0x244400743b58ff6 0x12cc257852e92a3 0x6ac2d084d4895f) (w 0x16863ef84ab0576 0x17c03084af12ad 0x6ac4b885a109aa 0x240440e82bb087e)) (q (w 0x264425587df0056 0x12ae2dc80be8057 0x1dc22d0c1fd1021 0x17a2dcc2b70562) (w 0x16243fc4771829a 0xa8e15184468fbf 0x111e0fa81f303b5 0x1fb21aac4b306a9)))) (q (q (q (w 0x1f8a3f2c7e50a2a 0x1f963f2850f0a1a 0x10fc1e5806511a5 0x1aec35847ed914e) (w 0xdec23b48118f26 0x474066497986fa 0x1db208ec0d10d42 0x246402e46a191ae)) (q (w 0xf2c296808311af 0x1484269497f8882 0x17da4c8c9710982 0x10644bf853f12f2) (w 0x26441be88a706a6 0x15a4bcc6c50fda 0x235e06f80e511ae 0x25e64bc84b70ad1))) (q (q (w 0xa6a4c8c9a509a9 0x256c25e4995856e 0xddc3ca49b192f2 0x26de0b3824c936b) (w 0x15a24dcc5cf12cd 0x1a4c29544b18962 0x1f9c3f988eb09d2 0x62c19587a70ff2)) (q (w 0x167c0a6816d031a 0x1424268805d02c2 0x25fc29680830236 0xd4c01584190796) (w 0x25e425d837d114e 0x110421f89b10962 0x39402e418b8fda 0x13460d284d4831b))))))))) (q (q (q (q (q (q (q (q (w 0xed20a6c1610299 0x25e44d884b10316 0x4400d86388317 0x6e007865900d2) (w 0x1a621f83cb10f9 0xf2e26981f709b1 0x25fa040c081006d 0x19446983970b3e)) (q (w 0x25c41be84190b1e 0x62c034843f10fa 0x16fc31d84408963 0xdf41bd858f0962) (w 0xe5c4b8859705c6 0x1a4032843f11a6 0x57a034c18b12f2 0x43c432418b8c0a))) (q (q (w 0x1e244b7879086fb 0x13a638a88008963 0x1e243c783d90961 0xa5c0f381a087b3) (w 0x1dc429741a18536 0xbba14dc4d50072 0x9a412644b183a2 0xa6e4d2829a8a57)) (q (w 0x6960d2821303b5 0x11f2109c0a10831 0x235c08d853f0a82 0x11843d1452f8882) (w 0x18162fe87fa8b3f 0x18e63d3892910e5 0xcaa31dc42711d1 0x21fc46146598a9a)))) (q (q (q (w 0xa0405447159096 0x1dea3b8c253049a 0x1e8e3b287af051a 0x22ea3d7c56300d1) (w 0x3aa1e5c3cb1222 0x10fc22088d300ca 0x1d6438787868fdb 0x15c423b470f8f2a)) (q (w 0x1a4453842506f6 0x1a63d785f70ad2 0x17c030805d0035 0x18624e80108037) (w 0x110a1bdc50d0f29 0x2294359449d81ce 0x219628588ae8f5f 0x15c15281a70c95))) (q (q (w 0x27c052835305aa 0x1a445385690832 0x6a2d4c5a90056 0x12cc16a8057133a) (w 0x27c052856306a6 0x16a44a7802b0ad2 0x1594453841900d2 0x6e2d485770b52)) (q (w 0x422d4c1b30555 0x165a030c06102f6 0x38c02b417b85b2 0x21ce21f84410762) (w 0x1fe243fc7db00d1 0x209a3d7c7ef0f5e 0x1fe43da87e70a2a 0xb343fd877f0fde))))) (q (q (q (q (w 0xe2c0d382a505b2 0x6c015843f10e6 0x256c362806910fe 0x21fe0ba81fe8037) (w 0x192c35f86b90021 0xac152881d03aa 0x1104073843f0736 0x6c03482bb0356)) (q (w 0x12be25789708037 0x1a401589070575 0x17c25784d48d73 0x18414d44af8736) (w 0xd541cd8069095e 0xa840ea85630762 0x10fc22082bb01ce 0x6c03486b9103a))) (q (q (w 0xa6e28a879280c3 0xac3ed899d10e5 0x5fa015c06100d2 0x75403385690972) (w 0x21cc46982a10aca 0xac21f84410fb6 0x6e00d806900c2 0x1d7a015c1a30549)) (q (w 0x11e2030c77502b6 0xce421f40698a92 0xb3c152401b8036 0x1f1c41c874e82ff) (w 0xa863de87670efa 0x1a21aac9b50f31 0xf8c1e944af884a 0x1ae616a87708a93)))) (q (q (q (w 0x11ea3a7c8e10f35 0x1dfa2bbc5770ae2 0x1ebc3b3c7b50582 0x1274009477d8ff2) (w 0x1f9c26287ee8f5f 0x1f1e0ea82f08f7b 0xa9c15481f5036d 0x20e628f85e68fb7)) (q (w 0x11ea394c5250e51 0x15a1c0c47d0702 0x110421f80e3072a 0x22961f8878a90e7) (w 0xdcc1ba83a706d9 0xadc112829486e7 0x17343328372874f 0x229e070844086e7))) (q (q (w 0x131245dc0a50835 0xf041e386a71166 0x234e24684a08783 0x1b5a01bc0b1006d) (w 0x262c21f48d78d3a 0xe0c063841691d3 0x46c082801b026e 0x108c44e80690a86)) (q (w 0x23a2483c44107d6 0xc0415248e98d32 0x8e4149876f1253 0x132c202819b0c86) (w 0x221c44b8061055a 0x1b0c34c830711ea 0x2272149c4e30d06 0x139c31a43078b7a)))))) (q (q (q (q (q (w 0xc1c784c9099e 0x41409b4003845e 0x184c001422f8236 0x1b0c4a040038c8e) (w 0xf1418d438f8d06 0x133e2d88500880b 0x139e1a784f30929 0x257a005c91d0015)) (q (w 0x22dc00d45018392 0x108c20a4635867e 0x24561648914916f 0x24f24a0c3970775) (w 0xc4252493d8b62 0x13e44a040318066 0x257e0d580568067 0x25be02b81330701))) (q (q (w 0x16f44b784fb017d 0xebc24a40bf87d6 0x5c428f88ea92f3 0x25fe27385dc82e3) (w 0x262e27c801b0065 0xa9c15280e312bd 0x25ce22c897292bf 0x1c1a47cc2cf11f1)) (q (w 0x242cb499d92ea 0x1160078044934b 0x264420b80990075 0x46c00d8907026e) (w 0x150c29f85bd020a 0x227403489111202 0x257a01dc4230882 0x22ec02b495f859e)))) (q (q (q (w 0x5960d481649177 0x1ca415480e712ad 0x10fc325839b0366 0x255e16a881d1202) (w 0x171437383470bc1 0x191c116822b0722 0x11bc1f888010d5a 0xf2428f868509ce)) (q (w 0x162438a86c70d82 0x1cec38d86f50872 0x1e9c15884c30906 0xa644c482968bc3) (w 0x177430b8801022e 0x1a0c318867d0bc6 0x19f42e7855c8533 0x262623788008cfb))) (q (q (w 0x1c6c429859d0a3e 0xa624d8c2f50e76 0x1b4c459817108da 0x115c2ee89b10daa) (w 0xbd415885e108b2 0x1c6c37a89570f4e 0x255e33e84c30e76 0x13cc27385cf1131)) (q (w 0x1fe44ab87ca9133 0x255c1f3898a92af 0x1e5a1f3c7690f6a 0x1494253812f113e) (w 0x25bc05f821d0a46 0xfac4c582dd0b7a 0x1f9c26083e70c0a 0x227e45b860487cf))))) (q (q (q (q (w 0xd9e28e83670941 0x6c260889f07cd 0x227e31181c087cf 0x1b1c0e082f70015) (w 0x8a404984e88017 0x17bc1248171068e 0x2c31188b30482 0x92633e815b0906)) (q (w 0x115c27385cf0fbd 0x11b423783f10492 0x1bd43da876712f6 0x1fe4241873b0e36) (w 0xe02124c7cb0efe 0x148c29284a7025e 0x262c12485bd017e 0x1304302876907d6))) (q (q (w 0x1812124c3e70fce 0xa8c26b43e78076 0xc34253839b0a46 0x256432542a3861e) (w 0x39c22044d78d7e 0x148c29284a709d3 0xa8e151881d09ae 0x92626083e70491)) (q (w 0x204c24780031001 0x22cc2f786990d6a 0x341a786d50da6 0x120c39d871b0516) (w 0xe3f387ef0a2a 0x1a6c162868512fd 0xa2e27184cb104a 0x123c0a189770d1d)))) (q (q (q (w 0x2004309828b033e 0x11bc1f8800305ee 0x1cec38d86f508da 0x14543fc867d0906) (w 0x10e414787e70fde 0x22e42e788048007 0x14544c687a70006 0x1fe43f784e30fce)) (q (w 0x341e382fe8007 0x1a3c36987bd1026 0x1fbc3f3873b0e36 0xa4c133838e8287) (w 0x1454241828f0286 0x1f9c3b487ef0f2e 0x1a6c414428b8f6a 0x131c2f7834f080a))) (q (q (w 0x191c3738293845a 0x3417d89350232 0x1b4c3de8813091e 0x10e4133838f0d1e) (w 0x1e5c27185150906 0x1c6c39d87e70fde 0x26e445c41198dea 0xa2c3d381190efe)) (q (w 0x1da43f380030f6a 0x1f2c3fc87ef09c6 0x17f41ae89068007 0x1454474868f0f7a) (w 0x50a08cc7ef0fce 0x1454241828f11d2 0x17da0a1c7e70fde 0x9240018119060e))))))) (q (q (q (q (q (q (w 0x1812124c4c10ff2 0x1812145c249127a 0x267c30242c5899e 0xb143bf42fb8492) (w 0x230c36a8623051a 0x5443f387ef0a2a 0xbec162c7a70ed2 0xaea124c2490516)) (q (w 0xbee124828b89f6 0xc08c83150285 0x1fe43b484c105f6 0x20f42ee89b08233) (w 0x24242f086c108ae 0x1bd405f87b50cfa 0x1f2c2fe87a70e76 0xec2fb40bf8ff2))) (q (q (w 0x13e40778769017e 0x13743f384c110ea 0xee08c82490a7a 0xec001889d0c09) (w 0xe12485430982 0x13dc2a188ab0589 0x76a001c0030492 0xb4c10d81ab02ce)) (q (w 0xce1f480328077 0x1eba05fc99700ad 0x4661ce87f50e52 0x211a0a1c10d08f9) (w 0xcb2124c5bd025e 0x1342162c283026a 0x2444072800f1126 0x254405440e58882)))) (q (q (q (w 0x92416281a504aa 0x15413b85bd05ba 0x6960b3821b00a2 0x5860b081a903b5) (w 0x240429780eb1029 0x26420d4c0550882 0x640da41db8a4a 0x1fd40ed8010836b)) (q (w 0x176a124c51b03b7 0x3d44a342558812 0x147c14e82950b96 0x4f409f88eb0b36) (w 0x3d62af83f70e3e 0x41623e81050881 0x1eea14ec9710835 0x146439b87130206))) (q (q (w 0x138c47487250a2a 0x40e36186830806 0x26da17dc3b3087d 0xf141c842d385a6) (w 0x8a42e0835f0bbe 0x176c3ea86570d5a 0xd34241891502aa 0x924453864a85ff)) (q (w 0x192a019c03300ae 0x5860d588f702c2 0x26742ed88390b39 0x926231846512ea) (w 0xee15d84fb0075 0x47c33743078006 0x14fc2a080e708fa 0x1f74325891903b6))))) (q (q (q (q (w 0x47e08c8451103a 0x1a14335872d0825 0x1ed408f88850d8e 0x6e410d8161059a) (w 0x120c39d871b0dea 0x12dc3df834d0fce 0x46608c877f0006 0xd3434186690825)) (q (w 0x1a3c36986f0823f 0x176c2f3851f023e 0x47e2418409122a 0x1b1c342866b0825) (w 0x1144440811f09ea 0x120c23184651132 0x46415d411f869a 0x151408288748233))) (q (q (w 0x1f7408c81058a86 0x1bd4183877f023e 0x1efc3f3873b0e36 0x1f2c3fc8003096e) (w 0x57c43588c28233 0x4ec48c86070a12 0x247432584f30bc6 0x6943da80e51212)) (q (w 0x1cec37a81831202 0x12dc3df87cb069a 0x3960dc82310f4e 0xf2415c811701e9) (w 0x4f409f88eb0b36 0x62a07ac71f07ea 0x10342f784590456 0x18bc396882f01ea)))) (q (q (q (w 0x1b04342866b1166 0x60c21c80e50d8e 0x120c39d871b0dea 0x1efc3e5834d0fce) (w 0x8c43d38003096e 0x4643fc86050372 0xce00d803281cb 0x3d641780f50819)) (q (w 0x1a1433588b30c62 0xd3424186d50da6 0x22cc31780f4823f 0x1b1c36086850cd6) (w 0x220427a811f0492 0xd34241889908a2 0x3940da803281eb 0x1e9c11880f50fba))) (q (q (w 0x1efc3fc87cb0232 0x1c6c39d87e7096e 0x10e400181830dea 0x8c407a87dd020a) (w 0x1c6c37a81830872 0x12dc3df87e70e76 0x1e9c3e587f90006 0x249c06e40338232)) (q (w 0x17bc31981a1022e 0xbfc0aa86670faa 0x130c241871b0872 0x17ec11282b7069a) (w 0x245437a85db0c22 0x101c12340e58e76 0x1a0434586ad0c52 0x162422b80e50932)))))) (q (q (q (q (q (w 0x89415b834d0906 0x24c46240e58f4e 0x5541ee85c908b2 0x1cb441783f707ea) (w 0x1b1c342866b0bde 0x1e9c112848301ca 0x39637a871b0e76 0x39420484f50d0d)) (q (w 0xd3408c80330efe 0xc25b87bf0f96 0xce3fc87e70906 0xec27d81a90c09) (w 0x22ea01dc0030066 0xec21f8569072e 0xee0198003096e 0xaec27d82a30f2d))) (q (q (w 0x13ec0d485fc81cb 0xbcc26e82ae81eb 0x85c0d7887f03b6 0x384253864b0a4a) (w 0xe5c1cd805701be 0x1104480843f01a6 0x3943d3822501ea 0xc019803b0efe)) (q (w 0x138c4c240338ff2 0x1f9c3f785150ff2 0x40c34788788077 0x1f9c28a87f90f7e) (w 0x1c442e7840881bf 0xec06f87ca81c3 0x12dc3df80330fde 0xfa44c540338006)))) (q (q (q (w 0x37e11e84108077 0x8a41ee835f0bc9 0x195c3ea83910c86 0x24540aa85db0b92) (w 0x1b0c41784e70812 0x3961a684830d06 0x1c4035836306e9 0x190c300849880d7)) (q (w 0x24f42fe40718d06 0x267c01940f58066 0x230c0a841038c0a 0x20dc2ca41058a2a) (w 0x1ac43de84dd06c2 0x1a14459863100e2 0x89408286d50da6 0x1bd42d884cf0efe))) (q (q (w 0x1fbc3f3873b0e36 0x18143df87cb069a 0x3d446a81030f4e 0x1c600184b70066) (w 0x129c3cb817504b1 0xe4c06280cb0c96 0x268c14f88ff10e6 0x10fc4a780e705b2)) (q (w 0x106c0418597082a 0x25c42a186390882 0xc25b843f106a 0xcc03885b301ea) (w 0xce00a80a88007 0x1a0c42c87e10c85 0x215c084844080e3 0xf4a062c5930b1e))))) (q (q (q (q (w 0x32e1c983bb0a7a 0xa9a07ac2250d59 0x50c42b410383ea 0xc3fd41058a8a) (w 0x1f603e80948007 0x45e136830104b1 0x11da08cc8cf0b1d 0x19ec22e411f87ca)) (q (w 0x26dc02b413d809e 0x54600183b48287 0x16340b0c3e51281 0x6c2cb86f90012) (w 0xe541b441a59016 0x14415d41a98726 0xba42958796835f 0x10fc1ce8842836b))) (q (q (w 0xb842cb880b0136 0x9dc43381630cda 0x59c17d80568137 0x92646f824d03b7) (w 0x1a1424b814f0369 0x1e9c26e88c30daa 0x69402981af134a 0x12ec25e86f90b7e)) (q (w 0x1fcc287848302a2 0x6963da87e70006 0x165c46f81db0979 0x12f4295800302a2) (w 0xe2c21f41af8006 0x230c36986990992 0x120c0d782d70f4e 0x137c3da87e70a1e)))) (q (q (q (w 0x6943cb81510fde 0x220d2c0030fe6 0x6be2c9858f05f6 0x9dc2cb809b0491) (w 0xc25e81a505c2 0x202c2cb409b82a2 0x143c31a885a834b 0x6d629a83d50906)) (q (w 0x6d20edc59702a1 0x1b5c34288b30d52 0x1e9c46181b58daa 0x76c26e84ff0576) (w 0x12f402081510862 0x1fcc3f3850f0976 0x16fc2c941db8006 0xc3da815103b6))) (q (q (w 0x230c48b86d483b7 0x268c3e587a7044a 0x120c00d8161116e 0x9cc3cb42498a1e) (w 0x202c098810f01a2 0x92602084310492 0x1fc0a081e51121 0x218c19988b1052a)) (q (w 0x22cc2f7863110ba 0x89446186d50da6 0x1c6c37a87a705ea 0x79628784830efe) (w 0x16fc0f288170b1d 0x1ed40ed82ad0492 0x12ec3f387f30efe 0x54400184bd0306)))))))) (q (q (q (q (q (q (q (w 0x5dc0c741db8136 0x5b445986b48493 0xa4415818f0d36 0xe0a14ac19b006a) (w 0x163400d83bb0352 0xa944d183e5023e 0xbcc3cb8273052a 0x6d4461800d0f4e)) (q (w 0x10404d81510862 0x1f9c3f284bb097a 0x76c3f784df0f6a 0x6a630280030fe6) (w 0x17f42da81350701 0xc25d81510352 0x6d60f586e68353 0x10640edc8ff0881))) (q (q (w 0x7943da41eb8846 0x165c42082ad1346 0x60c25d801b02c2 0xc3f9809b097a) (w 0x4f20b0c1510fce 0x19a442c888b057a 0x179a0f2c25f0122 0x77c10385db06ce)) (q (w 0x1a94237885d0a6e 0xd3c28781e50d1e 0x24424183f10b86 0x79442087b483cb) (w 0x1bd42c084390f96 0x11c43a9873b0e36 0x7ac40580ef09ba 0x6a40a884bb02c2)))) (q (q (q (w 0xc3f9809b0efe 0x11a424a41618fce 0x17f2103c483105a 0x6d442e416182c2) (w 0x175407c82b30f7a 0x19ac31188b308e6 0xe2c39a869b0d3e 0x1cec37a846f087e)) (q (w 0x97c3f787e70a1e 0x1ed40f282bf07e2 0x1c6c37a85810872 0x1fbc26f87e70e76) (w 0x11c400181610fe6 0x26c3bf87cb02a2 0x20d20b0c1a90ea6 0x7ac0a881610b6a))) (q (q (w 0x6a404d80030976 0x77c29b40038bfa 0x1a4c354851111d6 0xe00187fa8137) (w 0x1ee20a8c40b0931 0x3d20b0c7c51182 0x3d63dc877307e2 0x1ae39b806b0e61)) (q (w 0x3aa001c6c50005 0x72c176411b8236 0x4c423c41a989b6 0x72e0b3852a836b) (w 0x15a0efc3ad12f1 0x165a0f2c1d50212 0x158c00141eb91be 0xa8e3128782852b))))) (q (q (q (q (w 0x1e2a157c69110ed 0x1a3c3418811069a 0xa6c3c4879910ee 0x159c14dc8d50f36) (w 0x12bc08d84188573 0x258a08dc441084a 0xc259811b0572 0xd3418842b9852a)) (q (w 0xa5415c85f6857b 0x1cac28e85e8852b 0x5c41b180310942 0x11843c740318906) (w 0xafe49b80028573 0x934043814f10d1 0x1e2c166c34d049e 0xc9a170c8a50906))) (q (q (w 0x10cc06780b9024a 0xb843c442ed826a 0xbee13d82dd0ace 0xbfe09a843300d1) (w 0x23c07e841f0179 0x189c0c486ad0bf2 0x203c27a84f30c3e 0xadc130883f119a)) (q (w 0x1dd40308749044a 0x120c37487330ebe 0x1ab4340882e811f 0x1d0c3a0822502b6) (w 0x160c2cd8298817b 0x1c9c460817108b2 0x1cb424a88ad0e02 0x19a437f88310dda)))) (q (q (q (w 0x80c327864d0d06 0x3f61f8834d0906 0x1d5c11280f31099 0xfc423680bd01fa) (w 0x120c25a808f069a 0x23e238843905fe 0x11fc05c81250cb1 0xa1c09a8433019e)) (q (w 0x16dc25984b5004a 0x199c426875681e7 0x11b405e86ad01fa 0x12d43c5834d07e2) (w 0x54412340bd8906 0x89415b815b117a 0x1dcc34086c10c3e 0x23c3ae87b901ea))) (q (q (w 0xec26184b505f6 0x23e24180030966 0x3f613d82dd0599 0x246c09a8433019d) (w 0x80c2108747015a 0x1dbc072864f0ce6 0x1e7c1b1846d01fa 0x1d6c3d0831f0e12)) (q (w 0x10e404786e50e5e 0xec26184b5004a 0x23e24180030966 0xb840d4813108f5) (w 0xc2056c2810866 0x19f439680f908de 0x19a441885d504c6 0x195437087870d06)))))) (q (q (q (q (q (w 0x1d14101864f0c9a 0xc63ac88e10906 0x1e2c1578509015a 0x1e2447084830b6e) (w 0xafc2598567011e 0x1e1400184b5052a 0x227a056c0030ace 0x1eac146825d05ea)) (q (w 0x1ccc386875f0eea 0xf5423b40e58dd2 0x1a8405e89ab0866 0x16dc261834d0ace) (w 0x2f625a80e50906 0x1ea407a87030ee5 0x12d425980bd0eba 0x115c00540bd8906))) (q (q (w 0xb04465846d0482 0x1f5c1a6867d04ba 0x1c243cf879d0ede 0x1cbc3ad87a1063e) (w 0x23c05680bd0dca 0xa5415f84b50906 0x17da047c0030966 0x23c08d80ad8ac6)) (q (w 0x159c3c2408f8006 0xa04216811c817b 0x234400140a38146 0x158c497808f01cb) (w 0x258c001408f8006 0x1e6a047c08f01eb 0xc0478567136a 0x10fa047c0030ac6)))) (q (q (q (w 0xddc3cd40f9872e 0x46e2b3800281fb 0x1052047c08f01c9 0x142c3f840e5884a) (w 0xddc3cc411d8fca 0x4c61308744824b 0x269a047c08f01e9 0x11843cd40f58b56)) (q (w 0x1b3a101c78f02a3 0x137c457425d89be 0xa562d7886e84c7 0x10bc2c9811f0011) (w 0x12fc08d82030b5a 0xa66001808f01ea 0x1e52157c5ad1069 0xd341ec42bf81ea))) (q (q (w 0x22cc0b087890ca2 0x167c28788e30daa 0x16b40d741618f36 0xc15f808e835f) (w 0xa540b042bf8236 0xafc14c84b90f22 0x23c00181af0236 0xb8c40f843e8237)) (q (w 0xe0405341618b26 0x434221847d0736 0x236c17585050212 0x163c08281d902c2) (w 0x46c2fb85ad0b26 0xc2b18003011e 0x4161a688c8814f 0x41c00d880b0fd9))))) (q (q (q (q (w 0x15f420c8441082a 0xc04780a70bea 0x29e2418104811f 0x20e04181070151) (w 0x26ac24a8509131d 0x17b440c834d1182 0x792054c3f10906 0x20c1278251088a)) (q (w 0x2444b681c0820b 0x1cac38288e104be 0x1e6c3a287870dc2 0x1a842b1876d0b72) (w 0x41e2db857f0866 0x10cc08381050881 0x23c3c585b70afe 0x1bec0544105815a))) (q (q (w 0x4162b38104820f 0x1a3c054c0a90f11 0x46e24183f10c86 0x7e42ab84750655) (w 0x6640a3818103f6 0xbea0b0c21f032e 0x1e2c08d86a101f2 0x15fc21785630536)) (q (w 0x1e4404780ad0b6e 0xcb40eb88fc81f3 0x6640a3899b02d6 0x91a0a3c21f032e) (w 0x159c07c41af8926 0x98441940f9820a 0x3e405e410587e2 0x9fc018878881f3)))) (q (q (q (w 0xc63cd811b0d42 0x16dc21784330ac6 0x2b407c86f3011e 0x55e2db815683cb) (w 0x16dc04785630062 0x1a3c0ab80a88063 0xc414086a10c86 0x1bcc2db808f07e2)) (q (w 0x2b407c81e50906 0x2a62b187ea8063 0x159c3c280310f21 0x1d3408287ba8063) (w 0x46c0f2c77b0eca 0x9ec14282870d42 0x1bcc0188271130e 0x2b404785b701f2))) (q (q (w 0x1e542b180fc8063 0xc64a685670062 0x23e2dd84330e15 0x41a07cc42f02ad) (w 0x234207ec3f10906 0xa242bf40318062 0x20d208dc433020f 0xecc28241578b56)) (q (w 0xc415780ac83f3 0x1ee03d81a08063 0xe7a0fdc6c50c09 0xe8c18d42518672) (w 0xa561d1840484e3 0x47214cc2251329 0x3cc047411d893e 0x51e2de814681e7))))))) (q (q (q (q (q (q (w 0x20b208ec5330239 0x243214dc4ed02ba 0x1542157c43107d6 0x4433b42bf896a) (w 0xb8612f8744859b 0x3c009801106d5 0x3c00982cc85c7 0xa1c21a83a8801f)) (q (w 0xafe10b82be8027 0x51e14281470a8d 0x2ac10c830906f9 0x34406780b1040a) (w 0x4c25a80250172 0x23c09a82870866 0x10bc34640ab8b76 0x41e25a81068163))) (q (q (w 0x6640ca81f10301 0x14e4275803e8303 0x8162d588aa83e3 0xaaa166c39d0f5d) (w 0xd9446942fb81c6 0xc1e33781b685ff 0xc4629281b1135d 0x1fa43fe856706a9)) (q (w 0x1e6c4da87908637 0xb4218dc31b0ace 0x764178431f8b5e 0x1e54277875885e3) (w 0xcb63b687930f0e 0x1ad2199c8b50989 0x5ac0c0433990f6 0x40e08182a882d7)))) (q (q (q (w 0x60610b8179032d 0x4da1a7c68f0989 0x11f423b849d0866 0xb6c4d183b7103e) (w 0x16b42c9858f05a2 0x18c03282cc826f 0x20742d4805c859b 0x1e4202ec2cd01ce)) (q (w 0xc6a166c79b06aa 0xc6209bc0ad026e 0xb40cc41138226 0x16ec14382ec85a3) (w 0x4de09b8030850f 0x68c16dc87300bd 0x11020d1c81d035a 0x23720d6c47d045e))) (q (q (w 0x1db40e08363069a 0x1cac38286e10f12 0x1e643c587870f22 0x19741f181ac85db) (w 0x12d408d856709d2 0xc6605681370b6e 0xa940c980e30f8d 0x19c0fb80390556)) (q (w 0xbc4015435580c6 0x23ec22080e300ae 0x85c25a8355057e 0x12d408d802d133e) (w 0x4dc18c80ad0b6e 0x75c15d85068057 0x26b415f88fb0326 0x159c4cf802b0e7e))))) (q (q (q (q (w 0x16dc25a811b005a 0xc6410b8063015a 0x207416d402b826e 0x65c0cc817502ce) (w 0xc6410b802b04fe 0x16dc25a811b005a 0x14c2015c0ad026e 0x7ba0b3c06500ba)) (q (w 0x114171800f020a 0x4143aa400f80ee 0x1f343e087810ed6 0x1de1ab8548808b) (w 0x241441180190022 0x6b421984768023 0x5d60eb86b8820b 0x19720c9c5b70209))) (q (q (w 0x159c0c983e309d2 0x17a0d6c0ad026e 0x5f202fc6bf067a 0x15440ff82f10296) (w 0x11040718057042a 0x159c4cf85b70346 0x52e056819307d2 0x1b1c40282a30b39)) (q (w 0x25ac17641ef8daa 0xbcc10ac7870eda 0x1e6c0c983d50296 0x4dc056899f0ace) (w 0xaf20a5c1ad0056 0xe8421f42178d0a 0x68c0ff817d0032 0xd6c02f856700ce)))) (q (q (q (w 0x20740c9854d07d2 0x11c0158137015a 0x11e0a581ad00ce 0x1e2c10b81ef0f0d) (w 0x168426e828b0f12 0x17e186879b05e6 0x1e6c02f83d50429 0x11c179830d0f32)) (q (w 0x4dc056899f0b6e 0x21d2023c1ad0056 0x17e0d884d505f6 0x26120a5c2170f11) (w 0x1e243c587910d76 0x142429285670f32 0x4dc056899f008e 0x14043b84047835a))) (q (q (w 0xa9c15280e301d2 0xb541f4819282fb 0x5d20bec0ad02fa 0xb5405f88f700a2) (w 0x20820bac8fb0aa2 0x8ba0c9c2d5053e 0x40c23b847d0866 0x16dc0be85a10326)) (q (w 0x2b40d680470056 0xd242f44193826e 0x24744be884f00d6 0x1ec442983f108de) (w 0x19c42e986530d92 0x1a043448819107a 0x23543c4878b105e 0x111c0a787990f36)))))) (q (q (q (q (q (w 0x151416a80bf0372 0x5d4188819307d2 0x5f417981f303ea 0x159c0d681dd133e) (w 0x4dc2db802b008e 0xfa4082402b815a 0x7dc0fe82a505aa 0x16dc0d680470056)) (q (w 0x151a015c137015a 0x11e2db828502c2 0x12d40a3811b0059 0xa2c2a7406b8b6e) (w 0x17602e800f07c6 0x1de439839300ed 0x155c2a7821d0a0e 0x2dc093800f07c6))) (q (q (w 0x23c2b3881d00ba 0x2b4035899f0b6e 0xee01d895e80bb 0xd5c09980cb00ad) (w 0x12ac00d887308fa 0x1da05fc3e30b6e 0x1bbc008817f00aa 0x2dc093800f017e)) (q (w 0x159c01d80f3103a 0x267c015806b00ba 0x10fa008c137015a 0x3cc0b3800f07a2) (w 0x44015806b0ace 0x132a008c137015a 0x23540a5869b09c6 0xb3c0d182a48077)))) (q (q (q (w 0x17610c807307d2 0x1c7203bc9850fc5 0xce415e40b78296 0x1de3c4807703ca) (w 0x2de26e82ad016d 0x7fa065c51503c9 0x1dc01d816d0336 0xc9412d82a10196)) (q (w 0x17426e879b016e 0x11410c85b700be 0x2ac4cf85670f16 0x2b4035806700c6) (w 0xee09b802b0022 0xaf4340883110ed 0x17646a878903ca 0x1e2c01d85090a4a))) (q (q (w 0x2ac03580450ace 0xac008806700c6 0x4609b80ad133e 0xf8c2ab832108f9) (w 0x17406587928077 0x2fc01d40458f36 0x1e2c02285230516 0x1ac3cc80f3001e)) (q (w 0x4418283010606 0x4dc056899f0b6e 0x4d4041400f8056 0x461658809064e) (w 0x23c14384b50049 0x140425a80468077 0xec01680830552 0x9ec12780110602))))) (q (q (q (q (w 0xac00782210596 0xc405681370b6e 0x164c08f89a2801f 0x159c166842f0b5a) (w 0x132a008c00f015a 0xb5c2c9402b8916 0x3c07c80108077 0x46a007c031015a)) (q (w 0xc9a008c5b7096a 0x158c0074031859e 0x132446b859c808b 0x1761bd832c808f) (w 0x11202fc1a70551 0xc1c15540678aca 0x1de3d187a480d7 0x2ae3f784e30ff1))) (q (q (w 0x2b619384b10655 0x5ea05bc5630d89 0x244cc40bf89fe 0x10435740cb934a) (w 0x1de445f876281e7 0x43417740f98fb2 0xcac16782dd03b2 0xbc0574105864a)) (q (w 0x2be158891e805f 0x133208fc34d0f7d 0x3fc3714127833e 0x260442785370a6a) (w 0x4de0e481b681ff 0x14d20a3c6450841 0x71c2a8414b807e 0x47c3e5416189f6)))) (w 0x2cf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136355080093915),(3,14942159955973048942596),(4,139101912670389),(5,38365834247411616387556796457662162761443849584644),(6,1720444883825385534),(7,1144051209986597076),(8,1121528813467279513),(9,1121528811856863385),(13,129758010237125),(14,145140366901257),(18,13423149193),(19,810733705035423890),(20,12080996517),(21,13355938164705535516714),(22,13423018121),(23,23575750718061234689818640),(24,77378779596217534916264096),(25,954852741670437013),(26,131954281685163),(27,873798943896707223),(28,131405465313438),(29,140754468430005),(31,12396644407632502292552),(33,11275534473),(34,136904634491092),(35,38387453542908282603651134),(39,15089778950057228369924),(43,13691617436),(45,14942214005766452543494),(46,594281948101799466162271019115),(47,846779545894019226),(48,954862088324022309),(51,16711901396),(52,1085495618402189472),(53,8633932013241286017178),(54,9372063014105919160488),(55,1342130966160039973),(56,126034132639500296744484900),(57,72846562344933714600403120),(58,93090424349585941761245209),(59,93095774477393747963609190),(60,1720444884227596335),(61,52178243255081260601996605983754985491),(62,10182981076687983411221),(64,106663500767381),(65,116558635663509),(66,10403119255),(69,139104395993276),(71,1121523865665151129),(74,10182981046451145187346),(77,1914091971288031279),(81,75263491403740715653734536),(83,3800443657084633423922),(84,136904633729126),(85,138555110015085),(86,5192920838652308857113610638590108),(87,94908757076638366708490290),(88,9445854494552757969056),(90,86871620378770),(91,255),(92,65288783480752204265234568),(94,16711630906),(95,139103993028781),(98,140754468872411),(101,1139522868058890388),(106,65798368007487139863547262943834980356),(109,15121510078609214046209153087049875460),(111,102761830983068566870712357),(112,68726657818669),(114,136904298897604),(117,102265185853589),(120,1769969080590188548),(121,574473699432974590558946533529),(122,139104932995253),(124,107603032030833776471711840),(125,11806208975238511067165),(126,77380144830871539288711218),(127,500952138589626941808100802910167341694982),(129,103366643802266),(130,633901471185425953764293410992),(131,9445854494552153727129),(137,11806208975238779568159),(139,7121285486198861906070),(140,1153060609002545301),(141,9445854489604955381913),(142,1144042955796766823),(143,136352864313413),(144,8560262141533687939208),(146,1135007170179244135),(147,60153611234756722313895573175625154594),(149,11216124835161333661736),(152,819738698890780713),(155,1053937981793280162),(156,1008911880453079196),(158,2515256503451195987853398637674500),(161,7527118359970660556956),(162,8892344072205176938656),(163,235850747658262),(165,7464758664006427665808352520798280),(166,779216205366214819),(168,17047142497),(171,139104932995291),(175,10773132750418941878306),(176,9445818464107142906029),(178,71335294173754012357468323),(179,136353670561861),(180,94569275629730),(181,4706088536082561941140490478174344),(184,1612358492499599401),(185,1324083581899038754),(192,72846340749794557503545480),(196,1947341606001797778061369811271684),(197,1541591888941272553707278082113540),(198,986394981894971547),(208,6369414459848786694579663816376346),(210,139103993036956),(212,76171108344352201986490524),(215,93091309811315878329204756),(218,1013428677374091417),(222,1342132618984276011),(224,69787045954232404243156014271750520836),(225,1085497817425445024),(229,846777347407716521),(237,120408604082325),(239,195719647174733),(244,3615944689499939160084),(245,1139542662825083037),(248,7464758664006427670311952148135984),(252,1080994218401947820),(253,2031840),(257,17047486646),(258,139104932995259),(259,7220805245081456353340006162628614),(261,11215908654132681343016),(262,11216124826914795126824),(263,11216124835161333678124),(264,9187383865151929393302),(265,118761551274137),(273,1117021365884412015),(279,105563922063512),(288,15532464787827211018276),(290,25692699261632521009700884),(292,55617340003330373889319048),(296,119860593516741),(298,960756323050346804231322861572),(302,4685981960308353646633),(305,13577312605488443564073),(312,1486237360290619461),(314,1121498024120844312),(316,959372836119945369),(326,1387144423317872681),(328,1612350796187099174),(329,449193495754405394874719634469305478242323),(330,181425458995269),(332,11585118260682169860122),(333,1603343596663513133),(334,117111613096084),(343,72846340934452039373889689),(345,11363487116369768685587),(346,11363613216609780801565),(348,15033876607),(354,77379554359467530467483801),(358,1144052859925217462),(359,112163139592379),(360,70125077064037075755761816),(361,842274297536159913),(362,112162871140533),(366,112163139592373),(367,72846488553457668425375913),(368,819738699427684405),(383,196819964190787),(395,11806208974138999431207),(397,1144052860529279206),(399,139104932602043),(409,572015983460925502),(410,128451984265228652957433923),(416,227806659927713056307292815380),(423,1873567271155982406),(428,869298094457921700),(435,1612358492500017231),(438,12396716473473078771788),(441,446469076539516715548335977590522587971590),(444,64382827035356422594650261),(447,11585118262331840045082),(450,2039934),(455,1878102211830980715),(467,11585118262331840045098),(474,1144052860462170342),(480,4685981960860928368719),(485,76775645045663053291151562),(486,869295345141883030),(487,1053954476615459010),(491,229253677752355),(493,495455339551440964),(494,14647012050793696116740),(502,1080987069898670284),(503,14794631044877875544068),(511,14647124667723489001476),(512,136901614280841),(516,208915598319661),(519,7),(541,17),(548,1711436584387829820),(550,1751943139087859728),(557,107212988154007),(559,17047486682),(569,231452701007907),(579,1751954682080706564),(583,1612349146650714147),(593,13208350698567593484326),(595,136353267695774),(610,1612358492768493638),(611,486442641329258546),(615,139104395993269),(624,15532644931812305838116),(626,195720251088973),(627,1603350193397997645),(628,14698373279),(631,4169459615445604016169),(632,4685981960308554997801),(640,11476992165),(661,846777347407683748),(662,112161730027669),(669,563009331411722281),(675,1121528812863496361),(681,56826302738952798155849876),(684,77380144848943669944123561),(686,208915598417965),(688,237501088940082),(692,14698479813),(699,136904835866784),(709,1711436585058926652),(722,140204712927420),(729,16980517057),(736,14351864145614343290884),(738,14499438098204019703812),(739,1474612),(740,14610163604140780027908),(742,15089787958356128956422),(744,187473309761572),(746,3547457),(747,8744810636617775857818),(749,14315015698961427202052),(750,14499483139698522718212),(753,14942204997467551956996),(754,126034132625999394608021571),(755,14351918195407746891782),(756,1582216129875072045039775274549252),(757,14610172612439680614406),(758,233103042428978),(759,231453774987314),(760,869297544769216676),(762,140754468692181),(763,2080992),(773,3252519),(776,3186987),(777,3219755),(782,235302065684530),(784,1785946),(785,3449141),(788,3547445),(791,3383611),(792,3416379),(795,5),(797,123709353795737),(799,34156213169748530847621156),(800,3984938119419493163028),(801,229254751731762),(803,3219787),(804,3318091),(809,3514697),(814,113261912899742),(820,3416405),(821,3449173),(826,1067456478330593434),(828,139104932946113),(830,563006582632587305),(831,8670956121723435049160),(833,3416421),(834,3449189),(840,197370860912702),(841,3481959),(843,3383659),(844,3416427),(846,3481963),(848,102266796671027),(849,1736788),(852,3481969),(853,11363757331797856657449),(854,227055728476210),(855,70126184012814281074090120),(856,195720318378052),(857,1603407919570575428),(858,1612358492768493606),(859,8892402629444485013660),(861,128655075287149),(862,959372835851509917),(865,3416445),(869,1715922041267961876),(872,1531274456545771597),(877,72846340934460285912662152),(878,16711893082),(879,16711942240),(883,255037108223340089959562477572),(885,75264524574546076341141640),(891,1121513417821560985),(892,140754468823221),(894,16711942362),(895,1878054926186668085),(899,21103076649220553042591711637287256068),(903,792354167776189725485709090869),(904,195720250826797),(906,4686036005154961498171),(907,209463542431794),(908,1724175665335251888982071854546948),(910,230905831325756),(912,2089281327771039405301756061679620),(913,1878054926790713394),(918,1603350193397932105),(922,1630365194897940554),(924,93090424349583742737989661),(926,96718677547956825762471984),(935,1144019870682701883),(936,1058450378587496602),(947,1116998272784769085),(958,76171477274750967472357444),(985,14020088499304699224117),(987,1711436583985127484),(996,1531274456545771587),(1005,8633923006041897058458),(1010,1080992568865448047),(1014,1053962722549907605),(1023,196271215050844),(1024,14462598659850004201478),(1025,1582191371073917402547305542893572),(1026,1711436585125814325),(1027,1711436585461358645),(1029,139104127639708),(1030,195724143591522),(1031,4612100382032457539620),(1034,1013427027838517396),(1036,3481957),(1037,1603340847549161539),(1038,14698373267),(1042,563010433741979690),(1043,4612181473215237333045),(1044,1630371791967707210),(1045,1630365194897940522),(1046,195720318345252),(1047,1603335349118509092),(1053,13208364209366475857993),(1056,139103993340097),(1057,13020446866),(1058,3615944689499939045396),(1060,31132865413871204544430121),(1061,1711436584052072507),(1062,1531270607113986073),(1064,77380144655278989221634208),(1066,118761551667401),(1067,139104396091548),(1068,3416373),(1070,1612358493171146790),(1071,196819494158374),(1072,196819964190790),(1074,111225344855154132972478505),(1078,11584848046354197815322),(1080,130305551278274),(1082,132507057873052),(1084,1612349146919657545),(1085,2941285),(1086,14228742341),(1089,851279295821291666),(1090,1711436584052072501),(1091,208915598762076),(1092,8892344072204908503200),(1094,11363460092572981239833),(1095,7343049350197241128486661276581930),(1098,139104932995308),(1099,208915598762044),(1101,139104396083425),(1102,1153054010859233481),(1104,869298094726373530),(1105,1139541563380416668),(1108,486442641329111076),(1109,140754468872379),(1110,186923151433796),(1111,13577312605488510672937),(1112,94909827262577441050689562),(1113,3449191),(1119,1603343596931948585),(1120,196819964190793),(1121,1720444884026400827),(1123,918837140670292132),(1127,1139543212782231701),(1130,15705358435),(1132,3615976216347537907748),(1135,131957302050973),(1137,14094177263506634424379),(1138,1139515171880214698),(1139,1819479540909793314),(1141,196819964190758),(1142,72846562326919315621159088),(1143,119860995194963),(1144,1630397080936497259),(1145,8560118009301033082917),(1146,195721459228708),(1148,8670888555083097137327),(1151,98966449619093),(1153,1711436584387518493),(1157,15532428756830967447588),(1159,1062978720179642575),(1161,96717644530288698296016921),(1162,1711436583582212125),(1163,231453775011890),(1164,1071986469458256035),(1168,16644915299),(1169,16711680064),(1170,16712024170),(1172,869298094726373546),(1173,136350716567589),(1174,837759151493054619),(1175,17047691390),(1176,2080894),(1177,2064508),(1180,1835135),(1181,1135019818724311220),(1182,139104396075233),(1183,117269973957713831009583108),(1185,1720571878760570927),(1186,1835104),(1188,195720317820963),(1189,6491123774564741343056225133461536),(1190,2039910),(1191,139104060137653),(1193,196271215050812),(1194,1376296),(1197,2031847),(1198,96718751479049958145302553),(1200,16712073328),(1202,1711436585461309493),(1203,1711436585125765173),(1204,810737553594581141),(1208,13624737989),(1209,1711436583582261277),(1213,1116998264529788969),(1217,495455339551465540),(1218,495455339551563849),(1219,1153058409979584713),(1220,14462819353825005142022),(1222,4686036005156035239995),(1225,1085491219550249120),(1229,103915929772194),(1231,139104395993275),(1232,614082641869839596455638401188),(1233,139101912670395),(1234,139104060276917),(1235,140754468872373),(1236,846777897163497635),(1241,139104060276923),(1243,846777897163530409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a0bac50d0e69 0x93c46380a503ae 0x17241ff818882f7 0x77c11c82c90c86) (w 0x1b0c2428887112e 0x1a0c47a81550e22 0x58c0bb819482fb 0x1f9c14887ee82ff)) (q (w 0x6140c541938fe6 0x20b429b8949037e 0x68e275893e830b 0x1d143c3895d0f09) (w 0x23ba0d6c78f0eda 0x1aec3cc41b187e2 0x6e62128418836f 0x1e6a0dfc4e10e39))) (q (q (w 0x15da0e3c461016e 0x63a047c08f026a 0x228a014c029006a 0x1b6a01ac0510356) (w 0x19720d5c42f0966 0x89442441c98ace 0x7260e484a683bb 0x77e10f84b711d9)) (q (w 0x10620f2c03d06e5 0xee429641ef814a 0x10520f9c4150832 0x15d40bd83b90ae6) (w 0x5ee01d894f05ae 0x1e320fac3b90829 0x19c3cd81f788ce 0x168c0bd856703fb)))) (q (q (q (w 0x154065403b8076 0x5ee1a884148197 0x7d602b81f50b2d 0x1aba0ffc44108bd) (w 0x1541f684010af2 0x127c20c80a503ea 0x16442b886ae842b 0x9344db81d70086)) (q (w 0x15437b83ed042a 0x127c20c80a503ea 0x19407581fe80ab 0x158c01d841900aa) (w 0x1eb4146876080ab 0x7d603a878681d7 0x7fe13d85bb0afd 0x214210ac4670f35))) (q (q (w 0x29402b42178506 0x11ec1f584368443 0xc14194423988fa 0xfa42a7427b859e) (w 0xb740a1428389f2 0x256a0a1c2770d7a 0x14343f942878aca 0x1fec23387d28517)) (q (w 0xa4618281c8851b 0x1e9a14fc3050549 0x1fe43fd87b50e2a 0xa8e24687228543) (w 0xa9a0d9c1b30551 0x27442142ab859e 0xa940918312813b 0x13b40c242bb8552))))) (q (q (q (q (w 0xc343a841858536 0x17141a285dc857b 0x148c29281c8857f 0x51e0a3861c85b7) (w 0x104208dc5ad0235 0x1a04333882f047e 0x121431f42e38d5a 0x16c235829485db)) (q (w 0xf140cf86170c92 0x39423080f885df 0x3e6261818300ce 0xbb40ac8153033d) (w 0x1cd41c688010c26 0x22bc35286991056 0xbe4380872709be 0x566277825d05ee))) (q (q (w 0x1ddc07c833f09e1 0x1a14277877f02b2 0x3e626f88af0d4e 0x1d120acc1ad0f35) (w 0x1a843c5876d03ea 0x21c400c816a833f 0x106c2bd842d005a 0x5ae2b284190852)) (q (w 0x215c17282ad033d 0x3c0d885610c52 0x233c0b5856511aa 0x159c35085030b26) (w 0x16ac4558563134e 0x1bf20cfc89509ee 0x1594007819f0236 0x140c2c988cf02d6)))) (q (q (q (w 0x16ac2b189a70ace 0x3f4030411b912a 0x1bf40588789092e 0x17b4314881900ee) (w 0x158c00781b10ac2 0x159c350856511aa 0x106421286fc801f 0x13dc26e800f018a)) (q (w 0x233c17289a71156 0x215c2d58593021a 0x1062007c11b112a 0x1e32030c5930232) (w 0x1de2b3815707f2 0x1db40ee85b30f0d 0x3c25a87590f0a 0x3c254879100ee))) (q (q (w 0x3e2b380f5040a 0x2e203bc5f500cd 0xc7c07181390ace 0x30c03b85ad01ce) (w 0xec22088ff0182 0x8442b440b18832 0x4e4058856700ba 0x110407180e711fe)) (q (w 0xec00784150832 0xe1403b85ad063e 0x1de214856880bb 0x220c0f540b180ba) (w 0x2c420d881d004e 0xec007805d085a 0x15cc20c4027924a 0x9e01385f50fda)))))) (q (q (q (q (q (w 0x43c0ea824b05d5 0x10542b985f48077 0x2692013c067004e 0x6e202ec05311be) (w 0x71c3c740b183b6 0x2dc2b2831a8173 0x9fc05840c1804e 0x16dc2bf80670512)) (q (w 0x30425a8067084a 0x704160890a8163 0x106405081a48183 0x1fda061c42d004e) (w 0x3642f440c58ac6 0x28e01280a281b3 0x1d5207ac9610fe5 0x3f63a4874b0f6e))) (q (q (w 0x3b205ac0150169 0x5c0764015802a 0x3a60748842802f 0x210a04bc0971085) (w 0x27c42140998132 0x3b633c8026813f 0x612086c0b70795 0x55415f404d809a)) (q (w 0x3c60788497092a 0x1c62ad855f00e1 0x46628982f70b39 0x46e1e481e30bcd) (w 0x4e609a826f0655 0x1c60aa807107ad 0x7440cc804112e1 0x202c01d82eb0036)))) (q (q (q (w 0x30c20a8419087e 0x10b41098289004e 0x4d42de82168077 0x55e28e883a8187) (w 0x15a0b5c0bd0f4d 0xc9c1928133043a 0x6da0c2c5bd05ba 0x722055c0ab0ace)) (q (w 0x22220ccc3090616 0xfac2ac419f8862 0x3320d6c5bd043e 0x11b40f241b78132) (w 0x6c07241b98ca6 0x44e17c81128037 0x70625281ed0941 0xcdc04b80370199))) (q (q (w 0xfac21882af0712 0x2aa04bc04102fe 0x23c10140cd8b02 0x14ec3b6417f8ac6) (w 0x33408380a30eb2 0x159c0bf8787085a 0x169c2db82028147 0x9d2051c5670146)) (q (w 0x15fc3ac82810a76 0x41e21680bb020e 0x41c0bfc5b70571 0x4c3c385630f36) (w 0x3342b380a30966 0x1e6c0bf857e8027 0x28e25985630852 0x158c3cd838f069d))))) (q (q (q (q (w 0x1e443c4879306c6 0x28c3c3853b0eda 0x15fa051c7590aca 0x542083c5b7084a) (w 0x41c0a8c78f0ac6 0x28e06680a3096a 0x3c4197888d024d 0x186c0f086110b82)) (q (w 0x244c4a5831d0c32 0x175424a82b302aa 0x1a1431184e10d3a 0x201436386c90d9a) (w 0xb04242812901c2 0x1e342b1821481c3 0x3843c780b101e3 0x3340c1827f0eda))) (q (q (w 0x1b8439587930a66 0x1e1c00987450e0a 0x1e22051c0a304b6 0x131443c835d0356) (w 0x79c17740b18a2a 0x1324015800d02a6 0x1a6436b88f5092a 0x2c434786930d06)) (q (w 0x1e6c28a867d131a 0x1214382872b0ac6 0x10c3c385650f22 0x33405181510eb2) (w 0x392051c7930026 0x1e4428a8983067e 0xf6a058c1510aca 0x6ac375835d067e)))) (q (q (q (w 0x1454058878907d6 0x151c02185630f36 0x5442b284250f22 0x4c06687930146) (w 0x28e098876c8027 0x1ee04a800100f5 0x31204ac52109a9 0x158c08e40b18fca)) (q (w 0x3143f280a8818b 0x722054c5650162 0x2c6152830f061a 0x9ea062c5f50089) (w 0xfa423b40e1825e 0x13cc3ff84e681cb 0x147c17b8690823b 0x8ac356412782e2))) (q (q (w 0x12b400141298912 0x54621e86428263 0xb420a9c6c312c9 0xa1410f842d0852) (w 0x25820bfc547096a 0x3f20d5c6c3100e 0x160407587cf0022 0x4642c86c3056e)) (q (w 0x1edc00880950089 0x89420187b300ea 0xc5442c86c3056e 0x21c17082428023) (w 0x94420a841b085a 0x159c26a84d90a46 0x6ac0668859056e 0x18c417a83a70336))))))) (q (q (q (q (q (q (w 0x894361880509ba 0x1d411280ae80eb 0x1f0a03ac2f50c62 0x1f14022848302a2) (w 0x334008809500ea 0xe9c1bf819b0356 0x201417a888509ba 0x4631886c3044a)) (q (w 0x89424181b10c85 0x1f143db87d080eb 0x159436182b700ea 0x16406e406780ce) (w 0x1b0c4b2896080eb 0x1e1c0bf8758812b 0x440a7815b0ace 0x1dc20c40af80ce))) (q (q (w 0x2bc12380870836 0x2540338859044a 0xadc22486dd056e 0x1d6203bc6df0d86) (w 0x1d62043c2310146 0x151c04780870d56 0x19c21288590ace 0x46008892300ee)) (q (w 0x16642c085650599 0x461c285670022 0xdfc0ce80d701b1 0x1c6c21d8631074e) (w 0x200a033c0110dea 0x41203bc71b0dea 0xe9a043c3251276 0x1d40de406f80de)))) (q (q (q (w 0x37408a83a706fe 0x894203808d0c86 0xadc2c489670c62 0x68422586c3122a) (w 0x17fc2f9861700f6 0x10241eb83ef0bc6 0x7c21d8631044a 0x16240808967075e)) (q (w 0xadc12386c3056e 0x259c06684c310b2 0x95203ac2250d86 0x1d4044871b090e) (w 0x7c008843b0c86 0x16240808967075e 0x89415b82470d86 0x11043e9407590b2))) (q (q (w 0x62203dc0d3087a 0x10e4146408988c6 0x1ec14b87070112 0x101c38d87fb0812) (w 0x4421d863100ea 0x259c1d7801f016e 0x91c36185890202 0x7e42c8225056e)) (q (w 0x6b40e4802d0301 0x6641958087025e 0x148c0664075843e 0x1b0c4b384dd0a9e) (w 0x332043c3e30b7a 0xe26e8003121e 0x56c2aa821f0ed1 0x1c1c03387ef05b6))))) (q (q (q (q (w 0x71400187d3089e 0x259c2c484dd075e 0x8421d86c3056e 0x1c6c1de8065003e) (w 0x16f41f180870022 0x19e098892a8007 0x162a043c15b003d 0x18542e481a1089e)) (q (w 0x190c39683ff01b6 0x5740aa82a30906 0x12dc25687bf0fce 0x19c3e980870ed2) (w 0x1a0c15b82250e36 0x4421d86310d86 0x1d2033c01f0042 0x1da43cb85bd04da))) (q (q (w 0xc2c08231051e 0x7c0ad801100ce 0x225c03d81a08007 0x185c248864302aa) (w 0x8943ee89030bc6 0x714010843b0c62 0xadc2c483af003e 0x1b0c008800312ce)) (q (w 0xe0a980110fe6 0x37402c811500dd 0x89444b81a100fe 0x185c1f785ff0c62) (w 0xebc21d80210bc6 0x259c0e282b70b12 0x2b202cc01f0d86 0x96c2de813505e6)))) (q (q (q (w 0x3dc15a87dd052e 0x8c414780ef08aa 0x216415b8581044a 0x440a987f30c62) (w 0x190c203807c80cf 0x56c24882650486 0x2ec18a8859044a 0x19c1f7862d0be6)) (q (w 0xebc0e2843b0006 0x1b0c4b382b70b12 0x162001c01f0042 0x3dc2488643087a) (w 0xbd41d3837f027e 0x7c31882250f6a 0xc4b382b70b12 0x2dc3fd86c30022))) (q (q (w 0x38c22040038022 0x7e42a80568023 0x82a010c2770be1 0x7340f9405980f2) (w 0x1be1f181c880cf 0x1b4203ac3e308ed 0x2c415d407b88ae 0x11a03ec06300ca)) (q (w 0x11e28a83330662 0x67a03fc5ad0189 0x88440a4087826a 0x23e27481f68113) (w 0x2562b3856303f9 0x25342b18125125d 0x1a52051c5810ace 0xb6c43081110372)))))) (q (q (q (q (q (w 0x49c1b181610a12 0x3943ac878900ae 0x7fc13f8787130e 0x158c497894d020e) (w 0x16dc31d874508e2 0x25421281ef0026 0x103c2b380a30f2a 0x6c0fb40ad8876)) (q (w 0x4c43a80ad0037 0x10942b1892f03de 0x159c0518795012a 0x158c00d892e815b) (w 0x11ea00dc567012a 0x2be21284190216 0x1a3c001808f0179 0x24bc28482db10c2))) (q (q (w 0xd8c056876d0ac6 0x25405187950026 0x15a047c94d0ace 0x2bc047828302c2) (w 0x1e542db80950026 0x159c3c4801b0146 0x28c3ca85b7130e 0x42c0e1401b8ace)) (q (w 0x109400988750832 0x159c0518795012a 0x4e2b380b90036 0x9c1cb80bf00ad) (w 0x1e642b1892f03ee 0x43200dc5670026 0x3c2b280271016 0x158c497801b03ee)))) (q (q (q (w 0x6e2b380130f32 0x159c00d801103ed 0x152008c563125e 0x2154004401b8852) (w 0x3c4a6801b0852 0x6e2b380130f32 0x1c3a02ac56701e1 0x3c3b681590076)) (q (w 0xee05e80ed0e9e 0x175401d801b0cfd 0x238c2b986d9087e 0x3b4013807f0bea) (w 0x4405e8055008a 0x1e6400787950a1e 0x159c2b2894d0026 0x2302007c563125e))) (q (q (w 0x1c82008c6d51166 0x10ec2ed40138876 0x9e21d85dc8037 0x16a01dc43b009d) (w 0x1732022c40f0876 0x1132027c40f0876 0x10ec2f540558876 0x10ec400405b881e)) (q (w 0x103c2e0407f881e 0x25620783dc811f 0x1a051c40f0b89 0x10ec0c44007881e) (w 0x2be21d86e6815b 0x2e621d840f01a9 0x2e207843b0015 0x2f621d840f040d))))) (q (q (q (q (w 0xba05fc43b0279 0x103c07f402f8876 0x35621d818a818b 0x35e21d840f02f9) (w 0x366207843b0e31 0x36e21d840f1311 0x13206ec43b0345 0x10ec177404d8876)) (q (w 0x103c06040e5881e 0x103c08d40c18876 0x10ec03b40eb8876 0x3b6167832480ef) (w 0x20bc24a81c501a9 0xa2c3f740d5869a 0x336066858481df 0x82078c2d50205))) (q (q (w 0x2a4077402182c6 0xf0c1df83748153 0x3f6109880a81df 0x5ca07fc09f0831) (w 0x722081c05b0c16 0x1cc1f183e901c2 0x25e25b809681c3 0x4161a983df0711)) (q (w 0x41e0ca81cf032d 0x41c0bb8037036d 0x41402b812106a2 0x199201bc04104e6) (w 0x3ec082c03f0076 0x4b405980ce820f 0x33e04a865a8167 0x612085c21f0589)))) (q (q (q (w 0x99c1f483e30332 0x44600787e6821b 0x120c42f81c10205 0x46e0078796822b) (w 0x10641a9809d00ad 0x1864106409d882a 0x51416e82788243 0xc92092c135084e)) (q (w 0xa42096c21f04ee 0xff432141318606 0x3fe0bd80fe827b 0x25204ec17b0139) (w 0x14447413f8452 0x4f2002c1730282 0x14aa09ec0af0452 0xec420d4151901a))) (q (q (w 0x4de0a4813682a7 0x3c3fc88250fdd 0x566007877c8293 0x7ea079c4b701e5) (w 0x3c2604161801e 0x5f600784bc82f7 0x1d4a0bfc00f0add 0x3c21b4189801e)) (q (w 0x65600787be8317 0x16fa0cbc00f0fdd 0x3c3da419b801e 0x68e007897a833f) (w 0x2682036c00f00d9 0x3c45841ab801e 0x6de00783b48363 0x47a0dcc00f0ecd)))))))) (q (q (q (q (q (q (q (w 0x3c0b3411f801e 0x64e007819282cf 0xa820dec00f0471 0x3c49041c3801e) (w 0x1de0078076838b 0x962007c00f0445 0x110c31041c782ee 0x73e21f8620839b)) (q (w 0x24c20e8c00711cd 0x8c06c41d5816e 0x25e13580968047 0x7a03ec29f00f9) (w 0x16c4030401f8846 0xde215803680c3 0x13206cc50d01f1 0xe5c31040498092))) (q (q (w 0x3e61ce8620809b 0x18820edc3930c41 0x39c31041dd8736 0x38e071862081cf) (w 0x18820f0c3990c41 0x63431040e981d2 0x7962208620831b 0x5200bc439002d)) (q (w 0x12c02440158872 0x12e02c812a8093 0xf8401489a30161 0x10c4020838307ca) (w 0x40c000802e80b3 0x182000c4a50382 0xeac29c4061884e 0x1c5c3db412b8a6e)))) (q (q (q (w 0xc5c25141c187e6 0x137c07a41e78916 0x10ac42a41eb832e 0x18c09b807c83db) (w 0x4de143811080c7 0xf3a0f9c38b039d 0xf8c23e41f58676 0x7ee07381e483ef)) (q (w 0x58426e889b0155 0x2fe08080be8157 0x198a080c0e903c9 0x2ac0f541fd812a) (w 0x7ae02681ce8157 0x73a0ffc1dd039d 0x33c138420383b6 0x7760ee8130819f))) (q (q (w 0x81627a815d092d 0x3a2103c0f909a5 0x81e07182070d6e 0xb2105c9a9013d) (w 0x63e0c78191096e 0x15c20c810f0b2d 0x109c0a241918a0a 0x23040884145826a)) (q (w 0xecc0e7420d801e 0x294169894f00ae 0x72e17381ca8423 0x24c2109c4671261) (w 0x1a140a842158ad6 0x5820a8c6d512aa 0x5c1084217899e 0x93c10587db00c6))))) (q (q (q (q (w 0x9a40e5852b02c6 0x23c447240178b4a 0x18e35282f30d32 0x5c4aa826304ba) (w 0x2a40cb80f500ba 0x54200bc5a51262 0x5ac17a88c304ba 0x3d40558197002e)) (q (w 0x7142d289310152 0x22cc2b6820c802f 0x24c405488c30daa 0x5ac0ca856b033e) (w 0x58410b801705ae 0xba400f819f0236 0x67c10b801705ce 0x165a00bc1610236))) (q (q (w 0x15ac0cd405d89ee 0x6440a41518df2 0x94c127826902d2 0x69427f84fd014a) (w 0x5c02e81510b2e 0x119c0f540198236 0x64004856b1262 0x73a004c11b002e)) (q (w 0x1f400a401783c2 0xa7200ac1a700be 0x27200cc1cf11fe 0x1460d281b300a2) (w 0x43c16c89690139 0x165a028c8ff00a2 0x1764d181910cea 0x17e0f680fd1365)))) (q (q (q (w 0x66004801903c9 0x19e2cb80670161 0x73a00cc4670031 0x10544b8807d88ce) (w 0x664988019084e 0xd4c02888ff00b9 0x9240be4051882a 0x7d406480c7070e)) (q (w 0x74c1f081cf08f2 0x644033801503ae 0x28404c856d00ba 0x268c2cb805100be) (w 0x10541a883530832 0x119c0f240158846 0xa40a6405191fe 0x104139801f02ee))) (q (q (w 0x24c402880a10132 0x10541a8801500da 0x6421180090832 0x140c17540158236) (w 0x734045889b0212 0x106c4b8899f0012 0x54498805108ce 0x16c444e40098012)) (q (w 0x5403080150012 0x260b0811b0ad6 0x5610380e705b5 0x4fa00cc04d039a) (w 0x20c2eb4051844e 0x38c0d940338066 0x3e44d180570202 0x72202ec1cf009a)))))) (q (q (q (q (q (w 0x17e294852703f6 0xd602f803500b9 0x31202fc1050a71 0xaf40e4406181ba) (w 0x22b405f841080cf 0x1a3c27684eb0cd2 0x143c23388c1130a 0x11c42c082870222)) (q (w 0x47c07a89310c6e 0x24351819507e2 0x190c06f882e80db 0xca045c6830cd2) (w 0x75c065824d04fa 0x7e403e403385ae 0x2192019c8df0066 0x253a031c25d00c6))) (q (q (w 0x44403189550066 0x65c49880f50152 0x24143819f0156 0x1ac41a380508067) (w 0x1a6a031c6830c86 0x64c081800508e6 0x191c30680630d1e 0x46403f804500b6)) (q (w 0xf0431b846708de 0xfc407a80a90222 0x198c0a54005832e 0x1a1403186a909ca) (w 0x1436a86d30dae 0x171c06c83c107e2 0x3d435180a90222 0x18dc0cf81971262)))) (q (q (q (w 0xa3c1b7828711aa 0x24238806d0156 0x8b40e840058066 0x245c04d81930456) (w 0x11c36a86d71166 0x5ac17a88c304ba 0x65c07a86a30222 0x1f9431b819f0156)) (q (w 0x14004828711aa 0x13fc02e40059262 0x4ac0834033929e 0x143c09b40458a72) (w 0x119c019404781ea 0xe941c84033800a 0x1441a385e5092a 0x1a0c1eb8643027a))) (q (q (w 0x191c02d848307e2 0x1ce4030405d80fe 0x14435686670c3e 0x17434786a505fe) (w 0x464236805500b6 0x120c237846707e2 0x16e095805e80a3 0x44431b84c300a1)) (q (w 0x172028c467006a 0x11bc23384c30232 0x16443e81ce80bf 0x218442e835d02da) (w 0x46c004805f0d1e 0x1b4002846704b6 0x68c0c4895508da 0xd4088805104be))))) (q (q (q (q (w 0x67c31b800508ce 0x171c00486a301ea 0x14dc276805a806b 0x14617b820101f6) (w 0x18240b982090089 0x245c17c82290146 0xa6c1f883d700ba 0x14417f885d0d0a)) (q (w 0x22cc088848306ce 0x130c1b784710c6e 0x171c07a80090d46 0x137426c4045833e) (w 0xa419f887d092a 0x6244aa804100b2 0x2412d825f0346 0x112014c5c7033e))) (q (q (w 0x5b408d802908ce 0x120c430885d06ba 0x1aa42ea82870222 0x1b5c36c86851166) (w 0xcc01a86d50da6 0x1403680f5008e 0x20b410081f0800b 0x1984306815f02e6)) (q (w 0x8b404780070c06 0xd9c32186ff0456 0x120c42e82ff0092 0xdbc0c1856d0222) (w 0x22cc34286d30c6e 0x230c36b86a90daa 0x8b40fe400781ea 0x123c1b38643007e)))) (q (q (q (w 0x15b4088848305fe 0x255410485390256 0x22cc354811b000e 0x230c36a86d30dae) (w 0x1a8c0b583f1008e 0x1431b819f01ea 0x1b41b784710012 0x1e4cf80059262)) (q (w 0x8a401180df0931 0x34c1c581cc8053 0x18cc34d886d0992 0x44424582f5122e) (w 0x2ac26785c7044a 0xa1c2338197001e 0x1a8c0cf800702d6 0x24f449880050012))) (q (q (w 0x223a002c5f7000a 0x2540ce85170cb6 0x12003c365015e 0x7e40e74005816e) (w 0x21042c7859303b2 0x5d2004c0050b6a 0xc2c195403383e6 0x16cc0024035825e)) (q (w 0x119c0048160800b 0x16002811b042a 0xb6c0bc806f00e5 0x87c1368035031e) (w 0x21d400a40098b7a 0xd7c1b8401581c6 0x1994047836d0686 0xa201dc03b0036))))))) (q (q (q (q (q (q (w 0x1c43218409122a 0xa634186690d86 0xbc0ad85d11099 0x1dc2108115068e) (w 0x18dc1138229015e 0x6a017c3f10906 0x1a04204891509ce 0xbc48b86ad0d8e)) (q (w 0x1b4c237894300aa 0x11b401486730d1e 0x44424189330c6e 0x6e00283f11262) (w 0xb2422c80930681 0x245422c86ca8053 0xb1c0ae81be805f 0x10622b811c807f))) (q (q (w 0xa1c351801b0b8d 0x8dc01789328037 0x2f2017c0050abe 0xbc01184f512a6) (w 0x120c3518933108a 0x8d411482270abe 0x4440028233046e 0x5bc1078186805f)) (q (w 0x74442826502e2 0x186c315840b0046 0x8fc01384990bb2 0x18dc0498091011a) (w 0x7600284831266 0x142424b88f311d5 0x6b40ef821f09ba 0x6241308955096e)))) (q (q (q (w 0x8e12d8483010e 0x8c0dc81af0b0d 0x171c299801d03d2 0x190c347860f06de) (w 0x1ec30f86c10d02 0x1a8c24186ad0cce 0x1a0410280051266 0x120c2e389330d5a)) (q (w 0x6c01783f1000a 0x44435185c71262 0xea00dc0b7050e 0x90422b86c70812) (w 0x24c11e823b11b2 0x1a8c499863708e2 0x8a4113855f0906 0x30c004401d800a))) (q (q (w 0x53c005819f0602 0x2ac27a84f30cd6 0x1044422895509ba 0x14cc00e82450c82) (w 0x8940b589330c6e 0x1a3c0ab864f0236 0x120c351855f0116 0x8dc4224009800a)) (q (w 0x752005c55f046a 0x120c351800b0012 0x20bc0aa803a8013 0x1a0427a808d02ae) (w 0x7a4327868f08ae 0x29c01486ad098e 0x24c41f884830116 0x14cc23886371266))))) (q (q (q (q (w 0xb8a005c111000a 0x2405b800b07e2 0x171c00d819502ce 0xa1c08884830d46) (w 0x24cc4a9849a8013 0x240b0400b800a 0xa1c05b81b68013 0x722004c0050012)) (q (w 0x26420b401b8432 0x15441f1801a803b 0x6e2de82db0a9e 0x16f40858145059d) (w 0x3841f488f88047 0x13e400c402980e6 0xbe00a82ab0033 0x5401781dd0399))) (q (q (w 0xa62de8028805f 0x6da01dc0051265 0x140d44045800a 0x12600281c2808f) (w 0x562028c0050291 0xa1c0224005800a 0x50417e807680b3 0xa640d883fb07fa)) (q (w 0x3dc30f862f0d5a 0x89431b80ad056a 0xec2e3816b056e 0x203c249837080b7) (w 0x129403983d500b6 0x65446083630a12 0x11c4201821f035a 0x193c27984f509ba)))) (q (q (q (w 0x1b4c4a1848306ce 0xbc0b580030d1e 0xec2e3800902c2 0x1ab420e84a480bb) (w 0x1aac407861f00b6 0x250c02e895502b6 0xc34786d306ce 0x100c017816b044a)) (q (w 0x58423885c70012 0xec27984f50906 0x68202dc11108ce 0xd2c04a86150172) (w 0x12541fd83fd032a 0x1a142f7862f113a 0x1b041b3894302aa 0x1a3c36981bf0d8e))) (q (q (w 0x89400182b712ce 0xec01f84830c6e 0x5ac233802e80bb 0x24088805b00ba) (w 0x5842de84c30b8e 0xbe4988059050e 0xa1c106889d0329 0xec0cb80d70d1e)) (q (w 0x100c2e3863708e2 0x16e0b085bd0012 0x22fc34086970065 0x1e402a86190096) (w 0x119c236853708de 0x1b4c02d80f50152 0x65c01f80d70d4a 0x24201802f0156)))))) (q (q (q (q (q (w 0x11c42e3803b0c6e 0xbe18a893102c2 0xd4019c0b51335 0x4e40c78259064a) (w 0x12e10f826d0332 0x724035801701d1 0x1560fd817902ee 0x15408b8033031d)) (q (w 0x87c180826d064a 0x8e004802303f6 0x4d40a2826f0061 0x57409040318602) (w 0x44c07581e302b6 0x1b4c39e859d0182 0x89400182f50c7a 0x540ff80668067))) (q (q (w 0x79c072405583f6 0x1440aa863d0d1e 0xfc0df80d7104e 0x2ac0cb800f000a) (w 0x171c31b80090806 0x6e40cf816108e2 0x152002c1110076 0x6d401b403f8426)) (q (w 0xde1f584b701e6 0x140b5846700a9 0x67c0dc85330066 0xbc31b803b0b8e) (w 0x46c2b6811b1262 0xe4025400580b2 0x1605b8004805f 0xce34c81f30991)))) (q (q (q (w 0xf8c00484270901 0x46c06181350332 0xc0407640398b7a 0xde213803680ab) (w 0x34400d80a110e9 0x940bd820d0166 0xc3478087032a 0x24213803102d6)) (q (w 0xec002811b04b6 0xe42de89310b8e 0x7200dc161026a 0x4544b880f90276) (w 0x1a3c237846d039e 0x76213800308ce 0x24c400e803f02d5 0xdc0ca83630076))) (q (q (w 0x6c0d189550012 0x1408d81610b8e 0x35c347401d8222 0x65400e8197041a) (w 0x46c0048403006e 0x18dc01d816108e2 0x6c0d189551262 0xba00dc5c7000a)) (q (w 0x16f408d821f006a 0x108c03a800504b6 0x16f4130895503be 0x140c4825f033e) (w 0x12a004c0090b8e 0x119c42f816d03fe 0xd8c2de811b0d1e 0x15427c8028803b))))) (q (q (q (q (w 0x74001816b0602 0xd42e3803b05b6 0x96c2de811b043e 0xc0b5401d800a) (w 0x834233868f0046 0x46c0048195003a 0x255408889310076 0x97c0cf85bd04c2)) (q (w 0x171c002801b0312 0xe14380b702c2 0x160fd81ff0391 0x46c001856b0089) (w 0x8c4001c11b0ada 0x99c0f581848013 0x6e00181ff0332 0x76001842301fd))) (q (q (w 0x11dc357853f008d 0xfac211801f02ca 0x27a011c003003a 0x22440a84fb1232) (w 0xc0e780f9009a 0x6140fb8198804b 0x16f413380530266 0x24b40e640298006)) (q (w 0x18ec001402f80ca 0x16f409781bc8063 0xe63618972806f 0x4342de813508f9) (w 0xd4c1bc403f8006 0x108c00e84150832 0x20c2a9401d8006 0x7240ed81cd005e)))) (q (q (q (w 0x15c0de80370646 0xa42de8219043a 0x33a017c003007e 0x1254264822d0456) (w 0x206c34186990c86 0x1a5c00340478d06 0x20b4116822b0d02 0x5b40c7814f1152)) (q (w 0x11c347886111d6 0x1e241846d08de 0x116c04081530399 0x722025c0b5010a) (w 0xd402583cd0406 0xc0a1821f0b7a 0xb6c43a8554806b 0x7c10d818e8097))) (q (q (w 0x3fc0f7817702c6 0x7e001863b0846 0x3c2000c6930001 0x540e68005009a) (w 0x9a400140058006 0x14e1658002809b 0xa02ac24f0005 0x99c0014057849a)) (q (w 0x16e16a800280b3 0xa02ec1ab0005 0x7bc001405f871e 0x18e04b800280c3) (w 0x352032c3590005 0x8400140098012 0x19e09280028043 0xa035c10d0005))))))))) (q (q (q (q (q (w 0x14040324003825a 0x15a032c0531252 0xa9c280805d04ae 0x6400a805b0552) (w 0x660418054802b 0x4c202bc2710991 0x8400180e9002e 0x36a001c05303ca)) (q (w 0x67407782710c8e 0x1a64329802b1052 0x8344c1868f0d2a 0x6c0cb80ab001e) (w 0x744aa8195007a 0x6240888059006a 0x5fc01d816b00ce 0x46a00bc1611262))) (q (q (w 0x16f400b800300ca 0x87c017400382c2 0xa42de80370096 0x5e02c803f00d6) (w 0x1a8c10f83f1000d 0x18dc02c803f02d6 0x4c3238292800f 0x5c435a82ff01b6)) (q (w 0x11bc23680470d1e 0x3c003895507e2 0x24c400b81970156 0x1a8c0b081110906) (w 0x18dc01d816b0006 0xfc00c40078236 0x46c02980591142 0x84c0b08003000e)))) (q (q (q (w 0x2ac007898c8007 0x230a003c03b1262 0x65401285090022 0x5fc026801e8023) (w 0x58449881110022 0xc0cf816b000e 0x452009c93108ce 0x18dc241800910f6)) (q (w 0x17b400081468013 0xe434740018906 0x411581150012 0xd8c020846d08de) (w 0x60c2418063032a 0x46c01d83f10176 0x584498816b0222 0x1da000c0130d46))) (q (q (w 0x147c235866b0f92 0x8ac02486c70a3a 0x112c1f987b7045a 0x5ac15884830382) (w 0xec3518931033e 0x48c0e3818c8013 0x42402a4017809a 0x5c0e482df10ea)) (q (w 0x79407c8083010a 0xfac02681ff039e 0x6040e44019896e 0x8bc0428069002e) (w 0x7fc0e781e501f2 0x64016818b009a 0x5840cf816b000e 0xc00980010012))))) (q (q (q (q (w 0x1fa000c11b0222 0x1164013846f08da 0x24c402081270cfa 0xec31b81110906) (w 0xe441a383348013 0x197c11680af00ee 0x1b0402789170252 0x147423786c70d92)) (q (w 0x130c00480491096 0x67c093816b000e 0x44424189310082 0x2601d863707e2) (w 0x24c401886a308ce 0x44aa81610006 0x11dc2a580228027 0x108c357806110ea))) (q (q (w 0x1a8c00881ff07d6 0x1c49881110012 0x584001819f02d6 0x4009804312aa) (w 0x1b4a000c93108ce 0x1fa003c00d0066 0x1154229802708c6 0x9c2004c03b0c6e)) (q (w 0x1fc35984c90c8e 0x1b2423186850d3a 0x120c00480cd0d8e 0x3c05581970222) (w 0x24c4232803b1262 0x3601889388013 0x654460805f0d1d 0x46c01d804d003e)))) (q (q (q (w 0x5840028197001e 0x4600081111262 0x8bc10689930329 0x120c01981e50d1e) (w 0x3c05581970222 0x19f40938009128a 0x340088955002a 0xc0cf81111262)) (q (w 0x1a004c03b0002 0xa54005400785ee 0x14434e81bb0992 0x120c2ae82c30d92) (w 0xec0558197033e 0x115c22c80268017 0x22b2006c03b0c6e 0x1b24335869d00ae))) (q (q (w 0x2c00680cd0d8e 0x2ac0cb84830c8e 0x2e01d86a308da 0x11b4005800700fd) (w 0x2ac007848308de 0x67c0008005032e 0x44449880030012 0x15b405b893108ce)) (w 0x46c2b580450236 0x50e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h47 h50 h52 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1172,(R u57 Z2083 57),Z3469⟩,⟨(R u65 Z396 65),Z1417,(R Z2487 u110 110),Z3775⟩,⟨(R u6 Z651 6),Z1561,Z2793,Z3947⟩,⟨Z950,Z1842,Z3158,Z4061⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1213,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3564⟩,⟨Z460,Z1462,(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨(R u71 Z723 71),Z1621,Z2833,Z3976⟩,⟨(R Z1027 u5 5),(R Z1901 u69 69),(R u123 Z3255 123),Z4079⟩⟩,⟨⟨Z187,(R Z1291 u58 58),(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3619⟩,⟨Z555,Z1494,(R Z2697 u114 114),Z3873⟩,⟨(R u1 Z804 1),Z1694,Z2891,Z4015⟩,⟨(R u6 Z1073 6),(R u47 (R u7 Z1967 7) 47),Z3317,Z4111⟩⟩,⟨⟨(R u71 Z310 71),Z1389,(R u47 (R u43 Z2388 43) 47),Z3689⟩,⟨Z613,Z1520,Z2756,(R Z3909 u27 27)⟩,⟨Z872,Z1752,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4039⟩,⟨(R u7 Z1118 7),Z2042,Z3376,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1181,Z2126,Z3500⟩,⟨Z424,Z1421,(R u57 (R u50 Z2497 50) 57),Z3782⟩,⟨(R u70 Z667 70),Z1565,Z2806,Z3951⟩,⟨(R Z977 u52 52),Z1851,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4065 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1226 57),Z2263,Z3570⟩,⟨Z469,(R (R Z1479 u89 89) u125 125),Z2678,Z3829⟩,⟨Z758,Z1637,Z2845,Z3984⟩,⟨Z1037,(R u6 Z1920 6),Z3298,Z4090⟩⟩,⟨⟨(R u6 Z259 6),(R Z1295 u58 58),Z2332,Z3625⟩,⟨Z565,Z1500,(R Z2721 u61 61),Z3877⟩,⟨(R u65 Z824 65),Z1704,Z2902,Z4021⟩,⟨(R u70 Z1089 70),(R u47 (R u7 Z1978 7) 47),Z3321,Z4119⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1403,(R u47 Z2396 47),Z3708⟩,⟨Z625,Z1526,(R u50 Z2764 50),Z3917⟩,⟨(R Z894 u114 114),(R Z1796 u107 107),(R u123 (R u121 Z3036 121) 123),(R Z4045 u60 60)⟩,⟨(R u7 Z1126 7),Z2051,Z3384,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R (R Z2141 u44 44) u58 58),Z3517⟩,⟨Z437,Z1430,(R u50 Z2548 50),Z3787⟩,⟨Z686,Z1573,Z2813,Z3961⟩,⟨Z999,(R Z1876 u5 5),(R (R Z3206 u122 122) u125 125),(R Z4071 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1269,Z2267,Z3591⟩,⟨Z503,Z1485,Z2683,Z3837⟩,⟨Z778,(R u1 Z1653 1),Z2858,Z3991⟩,⟨Z1045,(R u70 Z1938 70),Z3304,Z4097⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1319 u89 89) u122 122),Z2341,Z3654⟩,⟨Z579,Z1511,Z2742,Z3881⟩,⟨Z847,Z1721,Z2907,Z4028⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z3335,Z4134⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1408,Z2435,Z3716⟩,⟨(R u6 Z635 6),Z1533,Z2768,Z3931⟩,⟨Z905,(R (R Z1820 u44 44) u52 52),(R u123 Z3083 123),Z4050⟩,⟨(R u71 Z1142 71),(R u57 (R u43 Z2067 43) 57),Z3390,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1198,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3545⟩,⟨Z451,(R Z1452 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3803⟩,⟨(R u47 (R u7 Z706 7) 47),(R Z1610 u64 64),Z2820,Z3972⟩,⟨Z1003,Z1889,Z3211,(R Z4075 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1274,Z2276,Z3613⟩,⟨(R Z526 u107 107),Z1490,Z2693,Z3854⟩,⟨Z789,(R u65 Z1673 65),(R (R Z2884 u52 52) u64 64),Z4007⟩,⟨Z1057,(R u70 Z1950 70),Z3308,Z4102⟩⟩,⟨⟨(R u7 Z295 7),(R Z1369 u89 89),Z2348,Z3663⟩,⟨Z596,Z1516,(R (R Z2751 u113 113) u125 125),Z3886⟩,⟨(R u50 Z858 50),(R Z1744 u114 114),Z2911,(R Z4033 u27 27)⟩,⟨(R u70 Z1103 70),Z2028,Z3352,Z4142⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1413,(R (R Z2483 u110 110) u111 111),Z3746⟩,⟨(R u6 Z644 6),Z1544,Z2782,Z3936⟩,⟨Z929,Z1828,(R u123 Z3087 123),Z4055⟩,⟨(R u71 Z1153 71),(R u57 (R u43 Z2076 43) 57),Z3437,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1174,Z2117,Z3488⟩,⟨(R u65 Z399 65),Z1418,(R u57 (R u50 Z2490 50) 57),Z3776⟩,⟨(R u6 Z653 6),Z1562,Z2794,Z3948⟩,⟨Z951,Z1847,Z3178,Z4062⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1214,Z2260,Z3566⟩,⟨Z463,Z1468,(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨(R u71 Z726 71),Z1627,Z2835,Z3978⟩,⟨Z1032,(R u6 Z1912 6),Z3291,Z4082⟩⟩,⟨⟨Z188,(R Z1292 u58 58),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3620⟩,⟨Z556,Z1496,Z2700,Z3874⟩,⟨(R u1 Z809 1),(R u50 Z1696 50),Z2896,Z4016⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),Z3318,Z4114⟩⟩,⟨⟨(R u71 Z311 71),Z1392,(R u47 Z2390 47),Z3691⟩,⟨Z616,Z1522,(R u50 Z2758 50),(R Z3910 u27 27)⟩,⟨Z873,(R u43 Z1754 43),(R u123 (R u121 Z3026 121) 123),Z4040⟩,⟨(R u7 Z1120 7),Z2045,Z3378,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1184,Z2135,Z3501⟩,⟨Z427,Z1423,(R u57 Z2499 57),Z3783⟩,⟨(R u70 Z670 70),Z1566,Z2807,Z3956⟩,⟨Z984,Z1852,(R (R Z3183 u58 58) u61 61),(R Z4066 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1234 57),Z2264,Z3582⟩,⟨Z472,(R (R Z1480 u89 89) u125 125),Z2679,Z3830⟩,⟨Z761,Z1638,Z2853,(R Z3985 u27 27)⟩,⟨Z1039,(R u6 Z1921 6),Z3301,Z4091⟩⟩,⟨⟨(R u6 Z261 6),Z1312,Z2335,Z3627⟩,⟨Z569,Z1508,(R Z2722 u61 61),Z3878⟩,⟨(R u65 Z830 65),(R u50 Z1705 50),Z2903,Z4023⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z3325,(R Z4120 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1404,(R u47 Z2398 47),Z3710⟩,⟨(R Z627 u69 69),Z1528,(R u50 Z2765 50),Z3918⟩,⟨(R Z896 u114 114),(R Z1797 u107 107),(R u123 (R u121 Z3038 121) 123),Z4046⟩,⟨(R u7 Z1127 7),Z2054,Z3385,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R (R Z2143 u44 44) u58 58),Z3519⟩,⟨Z440,Z1433,(R u50 Z2560 50),Z3789⟩,⟨(R u47 (R u7 Z695 7) 47),Z1585,Z2815,Z3967⟩,⟨Z1000,Z1880,(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4072 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1270,Z2268,Z3593⟩,⟨Z506,Z1486,Z2690,Z3839⟩,⟨Z781,(R u1 Z1655 1),Z2859,Z3993⟩,⟨Z1048,(R u70 Z1941 70),Z3305,Z4098⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1320 u89 89) u122 122),Z2343,Z3658⟩,⟨Z580,Z1512,(R (R Z2747 u113 113) u125 125),Z3882⟩,⟨(R u50 Z849 50),Z1730,Z2908,(R Z4029 u60 60)⟩,⟨(R u70 Z1099 70),(R Z2005 u111 111),Z3337,(R Z4137 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1409,(R u47 Z2437 47),Z3718⟩,⟨(R u6 Z638 6),Z1534,(R u50 Z2770 50),Z3932⟩,⟨(R Z919 u27 27),(R (R Z1823 u44 44) u52 52),(R u123 Z3084 123),Z4051⟩,⟨(R u71 Z1144 71),(R u57 Z2070 57),Z3417,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1202,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3546⟩,⟨Z453,(R Z1453 u61 61),(R (R u50 Z2566 50) u58 58),Z3805⟩,⟨(R u71 Z714 71),(R Z1612 u64 64),Z2821,(R Z3973 u60 60)⟩,⟨Z1004,Z1892,(R u47 Z3231 47),(R Z4076 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1275,(R u47 Z2280 47),Z3614⟩,⟨Z527,Z1491,(R Z2694 u114 114),Z3861⟩,⟨Z792,(R u65 Z1679 65),(R (R Z2885 u52 52) u64 64),(R Z4009 u60 60)⟩,⟨(R u6 Z1063 6),(R Z1952 u110 110),Z3309,Z4107⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1375,Z2351,Z3665⟩,⟨Z599,Z1517,(R (R Z2752 u113 113) u125 125),Z3904⟩,⟨(R u50 Z860 50),(R Z1745 u114 114),(R u57 Z2926 57),Z4034⟩,⟨Z1105,Z2033,Z3372,Z4143⟩⟩,⟨⟨(R u1 Z373 1),Z1414,(R (R Z2484 u110 110) u111 111),Z3749⟩,⟨(R u6 Z647 6),Z1549,Z2783,Z3938⟩,⟨Z937,Z1837,(R u123 Z3088 123),Z4057⟩,⟨(R u71 Z1155 71),(R u57 (R u43 Z2078 43) 57),Z3441,(R Z4166 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1176,Z2122,Z3491⟩,⟨(R u65 Z405 65),Z1419,(R u57 (R u50 Z2493 50) 57),Z3778⟩,⟨(R u70 Z661 70),Z1563,(R Z2802 u114 114),(R Z3949 u27 27)⟩,⟨Z952,Z1849,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4063 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1223 57),Z2261,Z3568⟩,⟨Z466,(R (R Z1476 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨(R u71 Z729 71),Z1635,Z2836,Z3980⟩,⟨Z1034,(R u6 Z1915 6),Z3293,Z4084⟩⟩,⟨⟨Z189,(R Z1293 u58 58),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3621⟩,⟨Z557,Z1497,Z2707,Z3875⟩,⟨(R u1 Z811 1),(R u50 Z1699 50),Z2897,(R Z4017 u27 27)⟩,⟨(R u6 Z1076 6),(R u47 (R u7 Z1973 7) 47),Z3319,Z4117⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1400 u27 27) u60 60),(R u47 Z2392 47),Z3696⟩,⟨Z619,Z1523,(R u50 Z2759 50),Z3911⟩,⟨Z876,(R u43 Z1760 43),(R u123 (R u121 Z3027 121) 123),Z4042⟩,⟨(R u7 Z1122 7),Z2048,Z3380,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1186,(R (R Z2138 u44 44) u58 58),Z3505⟩,⟨Z431,Z1426,(R u57 Z2502 57),Z3784⟩,⟨(R u70 Z673 70),Z1571,Z2808,Z3957⟩,⟨Z986,Z1866,Z3199,(R Z4068 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1235 57),Z2265,Z3585⟩,⟨Z474,Z1481,Z2680,Z3833⟩,⟨Z772,Z1639,Z2854,(R Z3986 u27 27)⟩,⟨Z1041,(R u6 Z1923 6),Z3302,Z4093⟩⟩,⟨⟨(R u6 Z263 6),(R (R Z1317 u89 89) u122 122),Z2337,Z3652⟩,⟨Z577,Z1509,(R Z2725 u61 61),Z3879⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1707 50),Z2904,Z4026⟩,⟨(R u70 Z1093 70),(R u71 Z1991 71),Z3328,Z4121⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1406,(R u47 (R u43 Z2399 43) 47),Z3712⟩,⟨(R Z628 u69 69),Z1531,(R u50 Z2766 50),Z3927⟩,⟨Z898,(R Z1798 u107 107),(R u123 (R u121 Z3040 121) 123),(R Z4048 u27 27)⟩,⟨(R u7 Z1129 7),Z2060,Z3386,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1193,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3521⟩,⟨Z443,(R Z1450 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3791⟩,⟨(R u7 Z700 7),Z1587,Z2817,Z3968⟩,⟨Z1001,Z1883,(R (R Z3208 u110 110) u125 125),(R Z4073 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1271,Z2269,Z3596⟩,⟨(R Z522 u107 107),Z1487,Z2691,Z3840⟩,⟨Z784,Z1661,(R (R Z2880 u52 52) u64 64),Z3997⟩,⟨(R Z1051 u69 69),(R u70 Z1944 70),Z3306,(R Z4099 u60 60)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1321 u122 122),Z2345,Z3660⟩,⟨Z583,Z1513,(R (R Z2748 u113 113) u125 125),Z3883⟩,⟨(R u50 Z854 50),(R Z1742 u114 114),Z2909,Z4030⟩,⟨(R u70 Z1100 70),Z2011,Z3339,Z4139⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1411,Z2479,Z3719⟩,⟨(R u6 Z641 6),Z1538,(R u50 Z2771 50),(R Z3933 u60 60)⟩,⟨Z925,(R (R Z1824 u44 44) u52 52),(R u123 Z3085 123),Z4052⟩,⟨(R u71 Z1150 71),(R u57 Z2072 57),Z3427,Z4163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1204,(R u47 (R u43 Z2181 43) 47),Z3555⟩,⟨Z454,(R Z1454 u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3806⟩,⟨(R u71 Z717 71),(R Z1613 u64 64),Z2823,(R Z3974 u60 60)⟩,⟨Z1019,Z1895,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4077⟩⟩,⟨⟨Z161,Z1277,Z2283,Z3615⟩,⟨(R Z550 u44 44),Z1492,(R Z2695 u114 114),Z3866⟩,⟨(R u1 Z795 1),(R (R Z1687 u105 105) u113 113),Z2886,(R Z4010 u60 60)⟩,⟨(R u6 Z1067 6),Z1958,Z3310,Z4108⟩⟩,⟨⟨(R u71 Z308 71),Z1386,Z2353,Z3668⟩,⟨(R Z602 u5 5),Z1518,Z2753,Z3906⟩,⟨(R u50 Z863 50),Z1746,(R u57 Z2927 57),Z4036⟩,⟨Z1110,Z2035,Z3373,(R Z4144 u60 60)⟩⟩,⟨⟨(R u1 Z377 1),Z1415,(R (R Z2485 u110 110) u111 111),Z3756⟩,⟨(R u6 Z648 6),Z1550,Z2787,Z3944⟩,⟨Z948,Z1839,Z3095,Z4058⟩,⟨(R u71 Z1156 71),(R u57 (R u43 Z2080 43) 57),Z3443,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1178,Z2124,Z3495⟩,⟨Z421,Z1420,(R u57 (R u50 Z2496 50) 57),Z3780⟩,⟨(R u70 Z664 70),Z1564,(R Z2804 u114 114),(R Z3950 u27 27)⟩,⟨(R Z974 u52 52),Z1850,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4064 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1225 57),Z2262,Z3569⟩,⟨Z468,(R (R Z1477 u89 89) u125 125),(R u123 Z2629 123),Z3828⟩,⟨(R Z735 u111 111),Z1636,Z2844,Z3983⟩,⟨Z1035,(R u6 Z1918 6),Z3295,(R Z4087 u60 60)⟩⟩,⟨⟨Z190,(R Z1294 u58 58),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3623⟩,⟨Z564,Z1499,Z2713,Z3876⟩,⟨(R u65 Z821 65),(R u50 Z1701 50),Z2899,Z4018⟩,⟨(R u70 Z1086 70),(R u47 (R u7 Z1976 7) 47),Z3320,Z4118⟩⟩,⟨⟨(R u71 Z313 71),Z1402,(R u47 (R u43 Z2394 43) 47),Z3707⟩,⟨Z622,Z1525,(R u50 Z2760 50),Z3916⟩,⟨Z882,(R u43 Z1763 43),(R u123 (R u121 Z3029 121) 123),Z4043⟩,⟨(R u7 Z1124 7),Z2049,Z3382,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,(R (R Z2140 u44 44) u58 58),Z3509⟩,⟨Z433,Z1428,(R u57 Z2503 57),Z3786⟩,⟨(R u70 Z676 70),Z1572,Z2811,Z3958⟩,⟨Z998,(R Z1874 u5 5),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4069 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1237 u27 27),Z2266,Z3589⟩,⟨(R Z495 u27 27),Z1482,Z2681,Z3835⟩,⟨Z775,(R u1 Z1647 1),Z2857,Z3987⟩,⟨Z1043,(R u6 Z1925 6),Z3303,Z4096⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1318 u89 89) u122 122),Z2339,Z3653⟩,⟨Z578,Z1510,(R Z2726 u61 61),Z3880⟩,⟨Z845,(R u50 Z1710 50),Z2906,Z4027⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),Z3333,Z4132⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1407,(R u47 (R u43 Z2401 43) 47),Z3713⟩,⟨Z633,Z1532,Z2767,Z3928⟩,⟨Z902,Z1799,(R u123 (R Z3050 u107 107) 123),Z4049⟩,⟨(R u71 Z1139 71),Z2061,Z3388,(R Z4159 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R (R Z2165 u105 105) u110 110),Z3524⟩,⟨Z450,(R Z1451 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3801⟩,⟨(R u47 (R u7 Z701 7) 47),(R Z1609 u64 64),Z2819,Z3971⟩,⟨Z1002,Z1886,(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4074 u27 27) u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1272,(R Z2273 u107 107),Z3610⟩,⟨(R Z524 u107 107),Z1488,Z2692,Z3841⟩,⟨Z786,(R u65 Z1670 65),(R (R Z2881 u52 52) u64 64),Z4003⟩,⟨(R Z1053 u69 69),(R u70 Z1947 70),Z3307,Z4100⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 Z1355 123),Z2346,Z3661⟩,⟨Z590,Z1514,(R Z2750 u125 125),Z3884⟩,⟨Z856,(R Z1743 u114 114),Z2910,Z4032⟩,⟨(R u70 Z1102 70),Z2023,Z3341,Z4141⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1412,(R (R Z2482 u110 110) u111 111),Z3722⟩,⟨(R u6 Z642 6),Z1543,Z2781,(R Z3934 u60 60)⟩,⟨Z926,(R (R Z1825 u44 44) u52 52),(R u123 Z3086 123),Z4054⟩,⟨(R u71 Z1152 71),(R u57 Z2074 57),Z3433,Z4164⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1207,(R u47 (R u43 Z2183 43) 47),Z3563⟩,⟨Z457,Z1457,Z2594,Z3809⟩,⟨(R u71 Z720 71),Z1618,Z2824,Z3975⟩,⟨(R Z1025 u5 5),(R Z1900 u69 69),(R u123 Z3242 123),Z4078⟩⟩,⟨⟨Z163,Z1283,(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3616⟩,⟨(R Z553 u44 44),Z1493,(R Z2696 u114 114),Z3868⟩,⟨(R u1 Z798 1),Z1693,Z2890,Z4011⟩,⟨(R u6 Z1069 6),(R u7 Z1962 7),Z3315,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 Z309 71),Z1387,(R u47 (R u43 Z2383 43) 47),Z3670⟩,⟨Z610,Z1519,(R u50 Z2754 50),Z3908⟩,⟨Z866,Z1749,(R u57 Z2928 57),Z4037⟩,⟨(R u7 Z1116 7),Z2038,Z3375,Z4145⟩⟩,⟨⟨(R u1 Z386 1),Z1416,(R Z2486 u111 111),Z3763⟩,⟨(R u6 Z650 6),(R Z1555 u27 27),Z2788,Z3946⟩,⟨Z949,Z1841,(R Z3104 u122 122),(R Z4060 u60 60)⟩,⟨Z1158,(R u57 Z2081 57),Z3446,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
