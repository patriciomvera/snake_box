import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2737666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 13289160840) (lf 1007733)) (node (node (lf 86321394720901) (lf 16644333688) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 15101206673) (lf 140754468946156)) (node (node (lf 3691175943) (lf 15435874390) (lf 3691175943) (lf 3691175943)) (lf 11437260579116744491030) (lf 6510338141) (lf 3490079)) (node (lf 2214846493) (lf 4228341791) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 7315497029) (lf 2056371)) (node (node (lf 96217938911367) (lf 136350717116456) (lf 96217938911367) (lf 96217938911367)) (lf 7583703085) (lf 6376054867) (lf 140203773386943)) (node (node (lf 172041) (lf 15301697636) (lf 172041) (lf 172041)) (lf 136901614297257) (lf 8634112179769926238370) (lf 3260715)) (node (lf 123705863938193) (lf 140200551833775) (lf 9298240007368016167116) (lf 3359079))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (lf 1433773) (lf 7449862223) (lf 8523800663)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 1126021967331868826) (lf 1157564759124410608)) (node (node (lf 120409073901723) (lf 16913358972) (lf 120409073901723) (lf 120409073901723)) (lf 16845856923) (lf 108203214782563847118569510) (lf 3506487)) (node (lf 55528088969221) (lf 680003) (lf 132507192058063) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 548899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 62127843418129) (lf 8523833435)) (node (node (lf 3556941843) (lf 15301640259) (lf 3556941843) (lf 3556941843)) (lf 33538661720085) (lf 69825364451415) (lf 3293455)) (node (lf 846764701413228684) (lf 68723570810909) (lf 62129454227497) (lf 3293511)) (node (lf 8412490009117514285188) (lf 1630279) (lf 13577312605488242360368) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 9664380944) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 745549) (lf 974947)) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 6107619411) (lf 140754468831420)) (node (node (lf 47832447049751) (lf 16643981398) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503480342) (lf 141302345490641) (lf 3309861)) (node (lf 2214846481) (lf 8523341879) (lf 110016824881924623630434348) (lf 3211615))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 14027432077) (lf 137454121795762)) (node (node (lf 927837191354310790) (lf 12080144436) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703057) (lf 52232641470535) (lf 1153061708313116862)) (node (node (lf 17044376608787) (lf 138553766936676) (lf 17044376608787) (lf 17044376608787)) (lf 136351858475176) (lf 107598678076773038304280612) (lf 3211569)) (node (lf 319523) (lf 1144019321196232862) (lf 1957999) (lf 3506535))) (node (node (node (lf 4764917767) (lf 125354929586206) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 16040730831) (lf 7986667575)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 68725987057693) (lf 3252619)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 130857387704518) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 140203773452495) (lf 3252619))) (node (node (node (lf 1140924421) (lf 1335382) (lf 1140924421) (lf 1140924421)) (lf 11611185293) (lf 12396716465226540220432) (lf 16980599003)) (node (node (lf 99516339626131) (lf 876611) (lf 99516339626131) (lf 99516339626131)) (lf 11363716796102272647188) (lf 69825364418591) (lf 3375385)) (node (lf 52229017165847) (lf 139100906021045) (lf 909419) (lf 3244363)) (node (lf 30239724216359) (lf 12027664488512300269574) (lf 141303419363537) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 1794253) (lf 1007699)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 1728659) (lf 14093884496544902529086)) (node (node (lf 86871553228934) (lf 126458870415456) (lf 86871553228934) (lf 86871553228934)) (lf 105015642742935) (lf 123709957996704) (lf 3408169)) (node (lf 2214830097) (lf 69823216705591) (lf 132507057823917) (lf 3473761))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 1062963875027648652) (lf 8389566565)) (node (node (lf 82209907429036952849055752) (lf 125356405981236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030849681) (lf 991329) (lf 141304359002337)) (node (node (lf 10404369013426366930962) (lf 136354877866086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124083) (lf 129757741859012) (lf 3424565)) (node (lf 1368227) (lf 175926021685296) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 13893165199) (lf 17181909176)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 12839492374438441861148) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 139654889193596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 1071983720075411622) (lf 3522881)) (node (lf 125905692598437) (lf 1679557) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 15302156388) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 132506252353743) (lf 16846119099)) (node (node (lf 10537312389) (lf 16643981379) (lf 10537312389) (lf 10537312389)) (lf 101716973625493) (lf 140202833862875) (lf 3490073)) (node (lf 105014032031887) (lf 139100905971869) (lf 1958123) (lf 3211601)) (node (lf 56627600613383) (lf 15503777927) (lf 141303419117745) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 1679437) (lf 679987)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 1720468) (lf 141304358985967)) (node (node (lf 188437) (lf 136354475212896) (lf 188437) (lf 188437)) (lf 855785096552431766) (lf 140752589553824) (lf 3522857)) (node (lf 6509830161) (lf 105015911309471) (lf 139104127590605) (lf 3391845))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (lf 828759099802173576) (lf 7449747535) (lf 8121147495)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 14967070931) (lf 141304224751857)) (node (node (lf 120407194837147) (lf 16108052592) (lf 120407194837147) (lf 120407194837147)) (lf 16845873339) (lf 1892455) (lf 3359031)) (node (lf 29140078370853) (lf 175925887369248) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 1712209) (lf 2056315)) (node (node (lf 14161240211) (lf 704579) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 69825498701915) (lf 3547567)) (node (lf 103914654638229) (lf 4094009373) (lf 66528037642343) (lf 3293509)) (node (lf 99517413499013) (lf 1613957) (lf 62129722695729) (lf 3219847))) (node (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 14027432081) (lf 14020088513050675347516)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 140202833862815) (lf 3293467)) (node (lf 8191210140627843104910) (lf 1135011022429847708) (lf 68727060930661) (lf 3424599)) (node (lf 88859811084653856798556166) (lf 13356277897) (lf 9445818464107209818288) (lf 86871082516496))))) (node (node (node (node (node (lf 548883) (lf 100065222246416) (lf 548883) (lf 548883)) (lf 100616656707719) (lf 13960265864) (lf 958547)) (node (node (lf 95117487743109) (lf 16912449571) (lf 95117487743109) (lf 95117487743109)) (lf 7449468943) (lf 16174948497) (lf 1153060609606910140)) (node (node (lf 5838659591) (lf 876630) (lf 5838659591) (lf 5838659591)) (lf 11437512784544503578662) (lf 6510321745) (lf 3522847)) (node (lf 2214846493) (lf 8523341883) (lf 68726792429645) (lf 3195229))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 7315628109) (lf 1859795)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 3288670225) (lf 6376054855) (lf 1153061709118554334)) (node (node (lf 270345) (lf 15772450916) (lf 270345) (lf 270345)) (lf 136901614280873) (lf 1876069) (lf 3309867)) (node (lf 88521290514576) (lf 140200551833759) (lf 8855504637150434525356) (lf 3408231))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 7449731087) (lf 8523800631)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 68725987057755) (lf 1157564759124345056)) (node (node (lf 837756402579759250) (lf 17046683755) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150620029082) (lf 108203214782563297027211302) (lf 3522871)) (node (lf 55528894341157) (lf 811075) (lf 132507192058031) (lf 3359091))) (node (node (node (lf 1122313) (lf 1335363) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 62128917192721) (lf 8523833403)) (node (node (lf 1946329093) (lf 15302418532) (lf 1946329093) (lf 1946329093)) (lf 11363464594523139899412) (lf 69825364451359) (lf 3457297)) (node (lf 846763051944411276) (lf 68723570745373) (lf 66527500738601) (lf 3342663)) (node (lf 8412526037914533249156) (lf 56630687948871) (lf 13577312604388730732592) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 745551) (lf 974931)) (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 5839151123) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 16912449622) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107957927) (lf 141302345490593) (lf 3211559)) (node (lf 6509830175) (lf 4228243487) (lf 110016824868412175078228012) (lf 3244383))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 15906480325) (lf 8389599349)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 103367511432038389123694614) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 136351858458792) (lf 107598678058756990325784612) (lf 3227955)) (node (lf 417827) (lf 4228358193) (lf 69826572574823) (lf 3539303))) (node (node (node (lf 4765048839) (lf 126454441230366) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14027448463) (lf 2039929)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 68725718491165) (lf 3293443)) (node (node (lf 51131384602653) (lf 139654083887216) (lf 51131384602653) (lf 51131384602653)) (lf 8389107771) (lf 130857387704486) (lf 3440961)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 140203773452463) (lf 3375481))) (node (node (node (lf 2751537157) (lf 15033172003) (lf 2751537157) (lf 2751537157)) (lf 15906218149) (lf 15101206735) (lf 16980598971)) (node (node (lf 10537312403) (lf 1925187) (lf 10537312403) (lf 10537312403)) (lf 93091568025196665124454420) (lf 69825364353055) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 139100906021021) (lf 876643) (lf 3260747)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 141303419363505) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1794255) (lf 1007667)) (node (node (lf 1171471) (lf 11274993704) (lf 1171471) (lf 1171471)) (lf 16040452239) (lf 14698569875) (lf 14093884496544902398014)) (node (node (lf 100066162565266) (lf 15033262176) (lf 100066162565266) (lf 100066162565266)) (lf 855785096552530086) (lf 140752589668512) (lf 3424553)) (node (lf 6509830173) (lf 69823216705567) (lf 139104396091597) (lf 3490145))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (lf 828759099802173604) (lf 1695823) (lf 8389566517)) (node (node (lf 114910844559503) (lf 126455917625396) (lf 114910844559503) (lf 114910844559503)) (lf 97318390276241) (lf 189124053827670) (lf 141304358969585)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254906427) (lf 129757741858980) (lf 3473717)) (node (lf 1466531) (lf 175926021685280) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 16040845519) (lf 17181909176)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 12839492372788972978204) (lf 3416479)) (node (lf 85837127663781805736230924) (lf 4094074925) (lf 62129454243941) (lf 3547567)) (node (lf 99517145063557) (lf 15369609413) (lf 1974385) (lf 3473785))) (node (node (node (lf 9731907719) (lf 15435874339) (lf 9731907719) (lf 9731907719)) (lf 8707709976289488437388) (lf 123709085573265) (lf 9372081034554964132026)) (node (node (lf 12147990677) (lf 16644595832) (lf 12147990677) (lf 12147990677)) (lf 103915996881045) (lf 123710025195679) (lf 3522841)) (node (lf 7010483411371519295630) (lf 139100905906333) (lf 1925347) (lf 3293521)) (node (lf 56628540203047) (lf 127007486173319) (lf 1153054011731837136) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 6241787981) (lf 111830139851395718072385586)) (node (node (lf 113809185431687) (lf 11275165736) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 14094467220) (lf 141304358985951)) (node (node (lf 188425) (lf 138553498501216) (lf 188425) (lf 188425)) (lf 855784546461073558) (lf 1859683) (lf 3162411)) (node (lf 88521357631633) (lf 140200551866551) (lf 139104127590573) (lf 3424613))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 5436465167) (lf 8121147479)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328744) (lf 16846151899) (lf 141304224751841)) (node (node (lf 102814874558611) (lf 16643981419) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 108203214782563847118798918) (lf 3408183)) (node (lf 55528357437477) (lf 1597507) (lf 110621361578709332567638062) (lf 3441009))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 62128917192783) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 1597526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 69825498701911) (lf 3383707)) (node (lf 6936696433977169445004) (lf 8389107757) (lf 62129454243881) (lf 3342661)) (node (lf 125906229502117) (lf 15369543813) (lf 13577312605488510992464) (lf 3375485))) (node (node (node (lf 11342520453) (lf 16107044899) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 132506252353741) (lf 14020088513050675216444)) (node (node (lf 3691175955) (lf 17047249022) (lf 3691175955) (lf 3691175955)) (lf 846776247694688404) (lf 140202699612319) (lf 3440925)) (node (lf 8191210140627843072142) (lf 1135011022027194524) (lf 62129722662989) (lf 3490135)) (node (lf 88859811120685952352403462) (lf 14027366537) (lf 1153054011731607728) (lf 9663963152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 13960249480) (lf 958515)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 132506252353681) (lf 140754468946108)) (node (node (lf 5838921751) (lf 1925206) (lf 5838921751) (lf 5838921751)) (lf 11437512784544503578646) (lf 6510321697) (lf 3178789)) (node (lf 2214846481) (lf 4228309039) (lf 68726792429613) (lf 3277149))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 14027432133) (lf 1859763)) (node (node (lf 113811198828687) (lf 139649252048936) (lf 113811198828687) (lf 113811198828687)) (lf 7583703081) (lf 6376054807) (lf 1153061709118554302)) (node (node (lf 1261025489326342152) (lf 131956697071716) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 101717040857256) (lf 59930430971941) (lf 3326251)) (node (lf 123156108116112) (lf 140200551768223) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 4764803079) (lf 10603905054) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 14027448519) (lf 7986798679)) (node (node (lf 1543675923) (lf 12214517814) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 68725718605853) (lf 3195139)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 127008828350631) (lf 3277117)) (node (lf 55528894275589) (lf 1614019) (lf 140203907735759) (lf 3391859))) (node (node (node (lf 1140924423) (lf 1597603) (lf 1140924423) (lf 1140924423)) (lf 15906250925) (lf 12396716473473078771788) (lf 8255135803)) (node (node (lf 3557007381) (lf 15435874371) (lf 3557007381) (lf 3557007381)) (lf 11363716799950764785700) (lf 69825364418639) (lf 3490067)) (node (lf 846764701413179532) (lf 95509714816837451367415836) (lf 66528037642281) (lf 3162443)) (node (lf 8412526040113556504708) (lf 47834057990151) (lf 141303419363565) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 125353990062096) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 918820095555379332) (lf 100066832859176) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745419407) (lf 6107586579) (lf 69826438225983)) (node (node (lf 100615985488019) (lf 17046683734) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091751) (lf 141302345375905) (lf 3227943)) (node (lf 270365) (lf 8523341871) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 13758931085) (lf 8121131109)) (node (node (lf 26939175854089) (lf 12080300084) (lf 26939175854089) (lf 26939175854089)) (lf 97318524493969) (lf 794711) (lf 141304359002361)) (node (node (lf 50029859676187) (lf 15772467302) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 107598678076771388835266596) (lf 3375413)) (node (lf 811043) (lf 4228358177) (lf 62129856897103) (lf 3309933))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 14966972615) (lf 1693419988264583272)) (node (node (lf 10403094675) (lf 12214689846) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 12839492374438441861196) (lf 3318163)) (node (node (lf 51129237020685) (lf 138555109113976) (lf 51129237020685) (lf 51129237020685)) (lf 33539064504349) (lf 127008761233574) (lf 3473729)) (node (lf 99517413531813) (lf 1613893) (lf 131407143362735) (lf 3408249))) (node (node (node (lf 2751602697) (lf 15033720928) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 16174948559) (lf 17114816731)) (node (node (lf 12147925139) (lf 16107044931) (lf 12147925139) (lf 12147925139)) (lf 11363716799950764670996) (lf 105784551419033653416149022) (lf 3424537)) (node (lf 86441664369572614550765582) (lf 103915996946589) (lf 1007723) (lf 3293515)) (node (lf 30239321546759) (lf 15503843527) (lf 141303419347153) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 1925327) (lf 811091)) (node (node (lf 9961593105863934074886) (lf 123156577386536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 14161584277) (lf 14093884496544365527102)) (node (node (lf 100065692762246) (lf 15772418144) (lf 100065692762246) (lf 100065692762246)) (lf 855785096552530070) (lf 1153045214564843680) (lf 3457321)) (node (lf 270353) (lf 69823216672815) (lf 139104396091565) (lf 3514795))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 5436465223) (lf 7852564533)) (node (node (lf 114910844559501) (lf 12080472116) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833321) (lf 6376104027) (lf 141304358969569)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 125909249589412) (lf 3506485)) (node (lf 1859747) (lf 1441185969645944864) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 16040714383) (lf 2039992)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 12839492374438441746460) (lf 3449251)) (node (lf 103914386186381) (lf 4094074909) (lf 66527500755045) (lf 3178821)) (node (lf 125906229469349) (lf 13758931077) (lf 62129856946281) (lf 3539321))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 15101206733) (lf 2072701)) (node (node (lf 12147925125) (lf 16912449603) (lf 12147925125) (lf 12147925125)) (lf 846777897163571364) (lf 140202833862863) (lf 3244315)) (node (lf 8191075032088930599054) (lf 851282596235411612) (lf 2056427) (lf 3359063)) (node (lf 56628540137479) (lf 1035941177349128326) (lf 1153054011731837104) (lf 3539327)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 10920688686960707141640) (lf 7315529805) (lf 2056419)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 3288703017) (lf 14094467220) (lf 141304358887647)) (node (node (lf 2214764553) (lf 139653010145376) (lf 2214764553) (lf 2214764553)) (lf 101717107974313) (lf 6913040483) (lf 3195179)) (node (lf 123705863954589) (lf 140200551866527) (lf 130307497500845) (lf 3457381))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 6375989319) (lf 8121147447)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080961229026295952) (lf 14698569883) (lf 141304224686305)) (node (node (lf 102815008776339) (lf 16644923512) (lf 102815008776339) (lf 102815008776339)) (lf 16845889723) (lf 108203214782563847118798886) (lf 3424567)) (node (lf 29139809902597) (lf 565315) (lf 110621361574202983892762670) (lf 3457393))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 62127843434513) (lf 8389615707)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 69825498701903) (lf 3227913)) (node (lf 720662262378037388) (lf 8389107741) (lf 66527500754985) (lf 3211591)) (node (lf 125906229436549) (lf 15369609413) (lf 13577312605488510992432) (lf 3391869))) (node (node (node (lf 11342585993) (lf 16107462768) (lf 11342585993) (lf 11342585993)) (lf 3154436111) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 3691241495) (lf 15033172054) (lf 3691241495) (lf 3691241495)) (lf 846777897163456660) (lf 1144036915530023070) (lf 3490077)) (node (lf 8191210140077751713934) (lf 1564735) (lf 62129722662957) (lf 3539287)) (node (lf 100617059377319) (lf 13960265924) (lf 1153054011597390000) (lf 10939924496))))) (node (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 647245) (lf 1007735)) (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 8855446076609906966672) (lf 139105000063164)) (node (node (lf 47832446984211) (lf 16107044950) (lf 47832446984211) (lf 47832446984211)) (lf 11437512780695877238806) (lf 12986944728738600452128) (lf 3227941)) (node (lf 270367) (lf 4228309023) (lf 110016382146554406048989228) (lf 3293533))) (node (node (node (lf 4630683653) (lf 10469687324) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 15906513101) (lf 1728691)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 5839052823) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (lf 136351858475188) (lf 107598678076773038304280644) (lf 3178801)) (node (lf 303139) (lf 1144019321196298414) (lf 9298226494919463764140) (lf 3457383))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 14966989007) (lf 7986798647)) (node (node (lf 3422773267) (lf 123157516910646) (lf 3422773267) (lf 3422773267)) (lf 3557187603) (lf 68725987057741) (lf 3227907)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124085) (lf 131407143297191) (lf 3375425)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 140203907735727) (lf 3539315))) (node (node (node (lf 2751537159) (lf 704547) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 12396644407632502292496) (lf 17114833147)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 11363716799950764785684) (lf 52232641437727) (lf 3293463)) (node (lf 1302559) (lf 103916399665309) (lf 893035) (lf 3195211)) (node (lf 1368103) (lf 56630687883271) (lf 132507192107217) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1695949) (lf 1007715)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 1794259) (lf 14093884496544902529118)) (node (node (lf 100615985488007) (lf 125359358771296) (lf 100615985488007) (lf 100615985488007)) (lf 101717107859607) (lf 140752589668560) (lf 3375401)) (node (lf 6509830173) (lf 8523341855) (lf 132507057823949) (lf 3342687))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 15906480269) (lf 8121131061)) (node (node (lf 82209907429036952849072136) (lf 123157382692916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 991319) (lf 141304359002353)) (node (node (lf 10404369013426501156891) (lf 131956831289446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228358203) (lf 130307497435301) (lf 3391797)) (node (lf 1351843) (lf 1441185969645944864) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 16040714439) (lf 2097401)) (node (node (lf 12013707411) (lf 15772074038) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 12839366271999406604316) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 139654620758136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860085) (lf 130857387475110) (lf 3506497)) (node (lf 95119098552453) (lf 1459208065340948484) (lf 8855513644349823500462) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 15301640227) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 14027448465) (lf 17114816699)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447573) (lf 105785658223678075989245982) (lf 3473689)) (node (lf 122606352326807) (lf 139100905971885) (lf 1941739) (lf 3342667)) (node (lf 56628540153895) (lf 13893165191) (lf 141303419347121) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 139647641436176) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 1053962173398220994) (lf 811059)) (node (node (lf 87420906365063) (lf 125355600674856) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 1720516) (lf 14093884494345342271550)) (node (node (lf 100066162565254) (lf 131956428636256) (lf 100066162565254) (lf 100066162565254)) (lf 828762948696850582) (lf 1153045214564843680) (lf 3506473)) (node (lf 794657) (lf 69823216672799) (lf 132507057627309) (lf 3375461))) (node (node (node (lf 13221601413) (lf 10603487262) (lf 13221601413) (lf 13221601413)) (lf 828755251310133384) (lf 6376005711) (lf 8523817079)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 6241869907) (lf 141304358904033)) (node (node (lf 102815008792731) (lf 16107044971) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 129757741613220) (lf 3522869)) (node (lf 1351717) (lf 175926021586976) (lf 69826438291503) (lf 3375473))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 8781650092566125265038) (lf 17181909176)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 1826911) (lf 3514795)) (node (lf 88521223348365) (lf 8389107765) (lf 57731273498665) (lf 3227973)) (node (lf 125905424130181) (lf 1876165) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 16174948557) (lf 14020088513050675347548)) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571348) (lf 123710025097375) (lf 3277083)) (node (lf 8191210140627843104918) (lf 1135011022429913244) (lf 1941613) (lf 3408215)) (node (lf 88858040197222780681601030) (lf 14027382981) (lf 1085498367919390896) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929636) (lf 6241755205) (lf 2056403)) (node (node (lf 113810124972175) (lf 131952670539816) (lf 113810124972175) (lf 113810124972175)) (lf 3288702993) (lf 1605780) (lf 140204578824383)) (node (node (lf 270357) (lf 126459138850916) (lf 270357) (lf 270357)) (lf 136901614297269) (lf 15504023779) (lf 3244331)) (node (lf 123705863954577) (lf 105015642808479) (lf 139104127393965) (lf 3539301))) (node (node (node (lf 1105927) (lf 100066161770526) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 7449731143) (lf 8523800679)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961228892078224) (lf 16846119067) (lf 141303956250849)) (node (node (lf 120407194820755) (lf 16912449643) (lf 120407194820755) (lf 120407194820755)) (lf 12550824091) (lf 108203214755541699262988326) (lf 3473719)) (node (lf 55528894308389) (lf 581699) (lf 140203907735783) (lf 3482023))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 62128917192781) (lf 8389615675)) (node (node (lf 1946329107) (lf 15033983072) (lf 1946329107) (lf 1946329107)) (lf 33538661834789) (lf 69825498701855) (lf 3293449)) (node (lf 846764701413228692) (lf 68723570810925) (lf 66528037642341) (lf 3227975)) (node (lf 6641602578041397330052) (lf 15369543813) (lf 13577312605488510795824) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 16643981347) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 16175079633) (lf 14020088509751603462204)) (node (node (lf 5838725143) (lf 15301640278) (lf 5838725143) (lf 5838725143)) (lf 1499191) (lf 1843297) (lf 3359007)) (node (lf 1318945) (lf 4228341815) (lf 68727060930637) (lf 3227993)) (node (lf 96218610196615) (lf 114362498449544) (lf 974965) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254e0c183870765 0xbf24aac3450d0d 0x255e07781d906da 0xbf24acc2cf0629) (w 0x1a4a4adc0ef03a6 0x190c1cb895d8cb6 0x182c308869292bf 0x1e663ef879892c3)) (q (w 0x10b404749638f72 0x25963f58774811f 0x257a4b3c7eb0e71 0x1f7c3ee496989be) (w 0x29e14980a692d7 0x2ea4b6c5ab0d21 0x25be20b80910136 0x51a4b8c61f0d45))) (q (q (w 0x51e0ae8165066e 0x25ce34986130609 0x1b5436b87ef0e82 0x105a4bac7790ef6) (w 0x624bbc4f709e6 0x125c24c803b01d6 0x25e630f84988077 0xb0c182497b8d02)) (q (w 0x1a024bfc10912fb 0x1fac3f449818cce 0x1a4c4c2c7db1307 0x196c32084e90cf6) (w 0x4d4074815a930f 0x3d41ec849a82b7 0x262e4b587b89313 0xd544c6c0e505cd)))) (q (q (q (w 0x19524c7c6190c06 0x147429d49918646 0x1fa43f587ca9327 0x1cc43e886fa932b) (w 0x265e3ef87488df7 0x1a124ccc7d90ecd 0x1f0c30d499b8cce 0xdbc34247c38db6)) (q (w 0x9424cec6b10cce 0x1ab4327499f874a 0x247448d89191343 0x26963e887309347) (w 0x1cb24d3c5590bc1 0x16fc35249a992ce 0x26b61d183149357 0xbae0a986fb05d5))) (q (q (w 0x1e4a37dc2050a99 0x265c39747938f2a 0x26c61e88496935f 0x1d1a4d9c3890d25) (w 0x1ac44cd49b58fd6 0x26de3f587da9337 0xc0c4dcc9670e8d 0xf4424f49bb876e)) (q (w 0x26fe39c8302937b 0xb8a4e0c47f0a31 0x1eda171c2ed0c0a 0x270e3d082ed8fd6) (w 0x1b9a4e2c58d0d11 0x1b5c37e46cd8d9a 0x1b9e4b185e28daf 0x1034391878d0ed9))))) (q (q (q (q (w 0xb4c17b46fd847e 0x624e4c0ed138f 0x73417e49cb81da 0x8fc3688724939b) (w 0x273e30b852a8e4b 0x253a4e8c3710d09 0x109420149d38c82 0x97c12849d58802)) (q (w 0x27663ef872e93af 0x23ce44088f30031 0x127a4edc5930d11 0x277e1e889dd81d6) (w 0x9424f0c37105ed 0x26d43f449e38736 0xee24f3c3b713cb 0x142c34249e9935e))) (q (q (w 0x27b62bb868893d7 0x1d2c4f7c7d10f9d 0xedc4f9c64d13e3 0x27de3f587a093eb) (w 0xc5a4fcc6610d25 0x1c8c11f49fb8c4e 0xbb617687e88e47 0x81c11c47e98d22)) (q (w 0x27fe21585f293fb 0x280631f89e512d9 0x210e41c88430031 0xeca4f0c2cf13c1) (w 0x26943f04a039372 0x1f82502c2e7134b 0x269433d4a078fa2 0x3d44e54a0985c6)))) (q (q (q (w 0xa944f482e29397 0x15e433f4a0b837e 0x1acc48589070992 0xecc1c4890d0d5a) (w 0x1b4c36a87490fc2 0xb0c173872f0e62 0x283631a8205118a 0x196c507c4c90cf5)) (q (w 0x1acc35c890d1216 0x284450589069423 0xb8c39886d50fc2 0x18d45068893037e) (w 0x1cc601c849e8dab 0x14d4113826b03be 0x1b5447f83d70a62 0x6c445680e506aa))) (q (q (w 0x1b560c7864f0caa 0x126424789bd082d 0x6c436a89cb9396 0x3c424f46d5920a) (w 0x124420b801907a2 0x209c01dc03b091e 0xf1c1f689050daa 0x1b562a2805f0362)) (q (w 0x2022506c9af05cd 0x18c2024a118546 0x28564b387da9427 0x1f6c1d985050cf5) (w 0xc0c39c87eb0e8e 0x141632d83890c86 0xeca50bc3890605 0x280c1814a198e8e)))))) (q (q (q (q (q (w 0x1f7250dc6430712 0x28761d98997932e 0x287e39787df0e21 0xa942b082e5043e) (w 0x1f443a54a21837e 0x1b643be4a238e26 0x14123bec7430956 0x14d2282c3570c66)) (q (w 0x19c43144a2587ae 0x28a636c87e6944f 0x272a36ac4ad0da9 0x26643d849cb8362) (w 0x1f443bc4a2b881a 0x1d0c51486788ef3 0x28b633386a29453 0x1cf63f787d10e79))) (q (q (w 0x1438f87c90d8d 0x14d413585a4945f 0xdbc1284a318a62 0x1c4e3e887129467) (w 0xb92519c3691465 0x1f7433c4a358586 0x28e63078528946f 0x26fa51dc2cf05f1)) (q (w 0xe244dd46db8db6 0x4e426049bb8c86 0x285e3218a16937f 0xeda51ec5990a61) (w 0x185c1814a3f8712 0x290e16183029483 0xdcc1284a458c86 0xcec1d3436b86d6)))) (q (q (q (w 0x1b3a1b9c17b02ea 0xb4c06d43a78da2 0xe6413382508d9f 0xb3c4ac82f905ee) (w 0x291e16a86288da3 0x10123bdc7950ef5 0x3a44e34a4980f2 0x292e0df821e938f)) (q (w 0x3bc4f04a4d8ac2 0x29161c48a4493c3 0x293e464857911a1 0xeca528ca1d0cf5) (w 0x29561738a53935e 0x17d42228597082d 0x17ca52bc3c70bf6 0x25fa132c5fb04ca))) (q (q (w 0x9942d3497f8c92 0x8a410845f38be6 0x19bc1284229850a 0x296e4cb867894b3) (w 0x29761ab86330772 0xd5c52fc5810cf1 0x28de3698a3694c3 0x1bca531c5d70cf1)) (q (w 0x1b1c00246f38db2 0x4dc0bb46c78d92 0xd2c39287b48d93 0x15dc2fb4a6586b6) (w 0x29a6210867694cf 0xbd2535c295076d 0x1b6438c4a6d859e 0x1d0e36c87428e33))))) (q (q (q (q (w 0x1cda537c20104a1 0x28bc11f47378db2 0x28ee18f8a3a945f 0x1aaa38fc71f047d) (w 0x183c2934a7186fa 0x1da63b4840c94e7 0xd9e1b6836704a1 0x1ef253ac9970cfd)) (q (w 0x1e463c887bd8f7e 0x29de35686b31291 0x29dc4a886b91295 0x19b427d89be94ef) (w 0x29ee1528a4c94f3 0x1d442f186d90f81 0x29f601c82f68db3 0xb6a53fc26705ed))) (q (q (w 0xc7c53640d781ae 0x2a0618f895885b7 0xc22541c59b0a65 0x1a4a542c64301fa) (w 0xe5c5424a878c26 0x2a263a483b8950b 0x2962545c7bf0e29 0x4e420b4a598aea)) (q (w 0x1bb63e886ec951b 0x8a2547c6670d49 0x183418042298362 0x9bc1ba43018612) (w 0x1dd64da87748613 0x272a4dac0dd0931 0x272e02f83c707da 0x19e2548c3df0a69)))) (q (q (q (w 0x1aaa549c63306ae 0x4d40af4a958746 0x6c41e3803a952f 0x184c33d4a9980be) (w 0x1cbc3ee8a9b85ce 0xa5453346d38da6 0x1f7615b80bc8e5f 0x18a2533c3df093d)) (q (w 0x36a54ec49105ae 0xb5c06dc0eb026a 0xe743554a9f8922 0x1f9439a8a9a9543) (w 0x1fac38747e58c66 0x57a551c7391537 0x3340ba4aa58272 0x294e52982e4954f))) (q (q (w 0x19da554c38f0d25 0xcfc3144aab8af2 0x26643c443418682 0xe6c3554789881a) (w 0x6c4125866f0422 0x2a863378aa09333 0x1f8a556c2a30771 0x184c38a86790f7e)) (q (w 0xd5c3198a2114f6 0x99c1bc47158af2 0xddc122837a9443 0x1a3c17685dc86ef) (w 0x26a64d482e686f7 0x2abe1db89b90601 0x1942502ca050cf1 0x11445464651863e))))))) (q (q (q (q (q (q (w 0xf1c4bb817b02ee 0xbc2ce81de951b 0xf4c20285310a6a 0xf5c5184ab188ea) (w 0x1c544958ab11567 0x15140d881e7114a 0xb7435f894b128a 0x1b5448e86bb12a2)) (q (w 0xec41a4ab18c9e 0x1fac39682e701ca 0x192408283070e72 0x6c40f383ed121a) (w 0x18cc4a2805f078e 0x247435d895106ae 0x235c161864f0daa 0x14ca01dcab1040a))) (q (q (w 0x127a39cc5350856 0x25144e54ab1879a 0x87a01dc03b117e 0xf4c2984ab58e32) (w 0x19b420b859d156f 0x6c44cc86ab04a2 0x151c2a2805f078e 0x193c01d86b5122a)) (q (w 0x82c1f682150daa 0x167601784048a8f 0x24540728a991051 0x167400c49998daa) (w 0x14d42988a9d084e 0x18a425c841707a6 0x1c5448785470d36 0xc7c185830d115e)))) (q (q (q (w 0xf1c0d881e70caa 0x1acc48b854500be 0x1ad4356891b122a 0xfb436a864f0076) (w 0xc3619286548617 0xc2e10a830b05ba 0x15161ae818d0771 0x245418589cb115d)) (q (w 0x193c01d86b50daa 0x26644d483068617 0x79c31983570586 0x81446386ad1236) (w 0x1ad436a830b112a 0x22ba2a3c64f0076 0x192408285471322 0xc2c44a8205118e))) (q (q (w 0x193c01d86b50daa 0xec35a88fd07da 0x149a01dc6d50c9e 0x4f40be430b8c12) (w 0x2aa22a3c399021a 0x185c294459d89d2 0x177234dc2e90c13 0x27405f47158fd2)) (q (w 0x26662d5868e8fd3 0x17824e5c48107fd 0x1f443f74a9985da 0x90412283a89553) (w 0x2aee28f854c9573 0x2600480070221 0x19e455eca070f35 0xb3c53e82da957f))))) (q (q (q (q (w 0x2b0627c86a694fb 0x14f433c89b70f41 0x26de318851d0af2 0x2b0e02e805f062d) (w 0x1bf2562c44f0ba1 0x14ea563c5b50b6e 0x152a4e1c5dd1386 0x1f443dd4ac98a3e)) (q (w 0x1eee29e87a50bba 0x26de32d85ab136d 0x14742d585790f75 0x2b36274895e9597) (w 0x14ea567c9630bb9 0x11d428c4ad18c1e 0x1e6e3e8879a95a7 0x20f2554caa90f49))) (q (q (w 0x25de45588b712ee 0x1e823d3c7bf0f4d 0x15e433c47a19536 0x254427488509537) (w 0x1efc3ce4ad59216 0x2b5e35f86568f3b 0xbe417b83351441 0xdf407c83149443)) (q (w 0x2b6e105831295b3 0x15023e7ca070f9d 0xd0a2a0c68f0946 0x4dc0af4a07826e) (w 0x275e14389d695bb 0x178a56fc0530a99 0xbd2570c6771316 0x109c28c4ae38c4a)))) (q (q (q (w 0x2b9e217809095cb 0x2fa1d3c3a70009 0x2740bd4ae98902 0x2bb604b80be95d7) (w 0xea2577c6410b39 0xe3c4c343a9866a 0x278e1d089e2930f 0xbe2578c24b06f1)) (q (w 0x116428b4af383ba 0x1a94147831295eb 0xc5a57bc6670742 0x2be616789590516) (w 0x16ac1da89e50d2d 0x2bf628e853c95f7 0xea64ac8af90751 0xbe257fc3f10805))) (q (q (w 0x1dec2554a7f94fe 0xdf418c4b018fe6 0x16ac2ee4b0383ce 0xa941518810960b) (w 0x1d463a98750960f 0x2562584c7f5076a 0xd40b24b0b93c6 0x2c3e28e853e961b)) (q (w 0xbdc57c86d10751 0xa8c40943a9859e 0x2c4e32d867a9623 0x2bde1678af71465) (w 0x2da58ac47f0805 0x44a58bc05100ae 0x1e92089c117001e 0x163c55b41178fa2)))))) (q (q (q (q (q (w 0x1f4628f85488f4b 0x274a381c7530e05 0xfc458a47538c76 0x167632d859c93a7) (w 0x2ade46a835d1041 0x1aa435385c714b1 0x24cc1ae882c9633 0x2c763a883b69637)) (q (w 0x2c7e2ce838f13cd 0x16fc550899f1631 0x2c66274895c933f 0x2c8601a826903c1) (w 0x23a053c455014d 0x6bc590408f806e 0x15d62ba86729643 0x173a1fac3c707e9))) (q (q (w 0xf2c29045cf8ae2 0x8460d882108a43 0x1742109c1b10425 0x15bc2d045d18ae2) (w 0x168e2b785a28b43 0x169a2d2c56f0b49 0x6bc0f045a78ade 0x77e0d781de83c3)) (q (w 0x7920f1c1af03c5 0xcfc06b41e5835e 0xcfe0d789d681af 0x162a339c5711589) (w 0x159c2c4458b8ace 0x161e2b385868b13 0x7ea0fbc1a903ed 0x6a40fc41fb8352)))) (q (q (q (w 0xb360d582cc83f3 0xfaa1f4c3bf07d1 0x69c0e343eb877e 0x16ee2b485ba838f) (w 0x16f21e7c3bd079d 0x15a42dc45bd8ad2 0x7260d381c88b73 0x27f20e5c1a70395)) (q (w 0xc7c53e49d780ea 0x29f631f896c93fb 0x26ca562c6370d25 0xc8432a49b38c86) (w 0x1676320859c9647 0x25d258cc6411631 0x91c52b49758c86 0x2a360ce8a8c94af))) (q (q (w 0x26da565c5531595 0x18fc57d49b78aa6 0x2c7e3208b1e95f7 0x1b42563c569158d) (w 0x4c4b746d195f2 0x1506322854092df 0x12365c6cb0009 0x1b9406440058d8a)) (q (w 0x1b1638d823e8193 0x8fa372c71d047d 0x1cac166423f8e42 0x1c6e3b2840c859b) (w 0x103238ec7670819 0x1db420647218ed6 0x10363b7840c8e57 0x186a3b2c7c50c35))))) (q (q (q (q (w 0x1fac37f461b8f8e 0x1d963ef87648dff 0x1bc2371c7bf0dc5 0x1e5438046f18f2a) (w 0x3263ca80c88e03 0x1c6a362c7d70d89 0x1f643c1471b8fae 0x163ec80048ecf)) (q (w 0x1c72372c7d90dc9 0x1f2436e471d8fb2 0x1c1e3e487068dbb 0x1d5a386c7c90e19) (w 0x1f243af47578f92 0x1dae3e4877e8ebf 0x8fa166c7c90599 0x1ecc390423f8f66))) (q (q (w 0x1b7e3c686de8e43 0x1be2370c78d0dc1 0x1e343ac46f98f1a 0x1d863c687608eb3) (w 0x1e1a3b6c78d0ee5 0x1e34365476f8f1a 0x1cae3c6872a8d97 0x621e4c3c90031)) (q (w 0xeec00c43c5878a 0xf1e1e380188777 0x621e5c3cb0031 0x238c00c47739122) (w 0x1e0e47b80188eff 0x623c3c8fb0031 0x236c00c478d91de 0x1ece46180188f2b)))) (q (q (q (w 0x623dfc8e70031 0x22ac00c47c591be 0x1f2640380188f8f 0x105a00cc8250031) (w 0x219420b4017802e 0x3600684168faf 0x1f5a009c013082d 0x6d4290441790f2)) (q (w 0x35e0d980d68a43 0xf2a1ddc8630775 0x215c3b943cb836a 0x1dfe438877e8ee7) (w 0x1e1a3c1c8850f05 0x21f43c647879112 0x1e5643487948f1b 0x1efa3d9c85f0f65))) (q (q (w 0x21b43e247bf90ea 0x1f1e42d87c68f8b 0x623e4c7fd0f91 0x18fc56540199036) (w 0x1f6631f89b68faf 0x1a6a3efc00712dd 0x341e4469b837e 0x25c42e287eb8026)) (q (w 0x27cc1dc47fd8922 0x6fc4e782e4900f 0x1ff427a87ea904b 0x1244247856f0b26) (w 0x27d23f5c49912f6 0xf641e447fd871e 0x219624c849f0922 0x21d61aa83571065)))))))) (q (q (q (q (q (q (q (w 0x21e616382c5145d 0x2092448c3d70809 0x209631a89d90f32 0x34009801711e5) (w 0x182417248ab927a 0x1f9c3f087370f36 0x6fc2b085790cf2 0x42418246098c66)) (q (w 0x18c454d48c3870e 0x13c427a801291b7 0x238e137868491bf 0x10ac30f88e78b46) (w 0x23be4bd8499093e 0x275c11b825f03c9 0xde417b425f840e 0x19be310866f14fe))) (q (q (w 0xc52169c2d305f1 0x27c41d948f793c6 0x25be1aa880691f7 0xe3c47dc8fb0c99) (w 0x22e42d588b292e3 0xe3c1c388d692f7 0x273e15489f4936f 0x207a4f8c9f312a5)) (q (w 0x1a024f9c35706ba 0x18b449448e791ce 0x11c428749f58c56 0x10ac4734a9b89ea) (w 0x2b2e4c08667092e 0x16fc592c2050a95 0x1ccc3ce8528964f 0x158430482e50c1e)))) (q (q (q (w 0x2ca62bc81bf0c6a 0x2ca24f4c9e905c9 0x1a42304c6090c26 0x19642a88b298b52) (w 0xe417a4b2b8c3a 0x7043aa83ce965b 0x116c29485270e36 0x178c307865d098e)) (q (w 0x25ac3de88db0cfe 0xee43a4874d0f32 0xa942bc86310ac2 0x14a43078676965f) (w 0x2cc6318879912d6 0x2cba599c26b0b45 0x7c45174b35832e 0x199c3534b3783d6))) (q (q (w 0x2cee07d86c69673 0x14f259eca390d21 0x2cfe28e85ab03de 0x10325a0c4d913f1) (w 0x1a1a5a1c45b08be 0x15ec2ed4b458c42 0x2d260f78afc968f 0xee2168c2d1140d)) (q (w 0x15a42ee4b4b854a 0x69c10f4b4d8ace 0x19c1d34b4f8352 0x16c42064b5180d6) (w 0x2d4e2f185e10af6 0xe9c16480fb0609 0x6ec0f681e90e4a 0x2d5611282230382))))) (q (q (q (q (w 0x2d5e07d82cb0609 0x2d465ab8b5116a9 0x249a5aaca8b0fa5 0x1a125acc5650ac2) (w 0x8fc3a24b5b8cd6 0x2d0c5a9436586ca 0x2423a2cb511682 0x7bc29f442d885a)) (q (w 0xeea5a9c51d16a3 0x2cfa5aec0ed01ea 0x3cc24c4b3f8c86 0x37e06f86ca96bf) (w 0xc0a5b0c4b11211 0x4c3c34b638c26 0x3025b2c945001a 0x2bb25b3c08100f2))) (q (q (w 0x16ac29d4aed80e6 0x11bc0604b698a3a 0xe4e1c9869296d7 0x69c0d6852910dd) (w 0x4060808b3a96db 0x2cee3fa870302d5 0x149a4b9c98312e5 0x238447a8b6f8af2)) (q (w 0x236a5b8c3bd0786 0x15b433b4b738cb6 0x2dde32f867a96eb 0x2bb4479435186a2) (w 0x9e43484aed96ce 0x9e434b4b7984ee 0xb3c1944b7b84ee 0x16225bec2fd05f6)))) (q (q (q (w 0xe9c3ad458984b2 0xef40138b7f879e 0x2e0e1d18b389703 0x2dd22b5c56b0a51) (w 0xd2c5bb4b758ace 0x126024853e96ef 0x2e1613c827515f9 0x1225c3c79d0fa5)) (q (w 0x16fc2fd4049808e 0x2e2e28e85269713 0x159c2c487250f5d 0xe0c3318ac48b13) (w 0x2e36098816a958b 0x15aa587c639161d 0x95c33c456b8ace 0xe0c1d94b8f8b0a))) (q (q (w 0x2e4e53986789723 0x2e561a583810765 0x2e3e2c28a39171d 0x3400b80130efd) (w 0x70403582248eff 0x2e5e31c8afc8383 0x1a4a5aacb550449 0x198c3484b9989ba)) (q (w 0x2e762e28a2c9737 0xc6a5cfc7a70fa5 0x1eb42c34ba183ce 0x1ed42dc45878e56) (w 0x2e461a58b908f5b 0x2e8e14b829d0e45 0x2e962e1820b0a95 0x5c00680130f29)))))) (q (q (q (q (q (w 0x66c5764ba7920a 0x2ddc4cb8b9095db 0xedc511822296ef 0x2ea60f483851447) (w 0xeca5d5c0ed0931 0x181c34a4bad8ea2 0xedc4f286958d2e 0x2ebe33586868d2f)) (q (w 0x100a5d8caa90d29 0x2ed62418bb380e6 0x2d224b9c96712e5 0x260c3494bb78c8e) (w 0x2af655e85269773 0x155c5a4843f0a7d 0x2d260f786470a3a 0x25a6542873d12d1))) (q (q (w 0xe2450eca1d1625 0x1a8c30e85489777 0x2efe3a187aa977b 0x2946264835d14a1) (w 0x1caa52dca5b0765 0x2ea25e0c4dd09b2 0x13643b44ba9852e 0xfb42a744d989ba)) (q (w 0x1c3a5e2c5c11787 0x5c5b246db8db6 0x190c3484b65928a 0x2f26359864e978f) (w 0x4925e5c98312b9 0x6bc17a4bcd8de2 0x3d400c4bcf8366 0x191c5a84bd181e6)))) (q (q (q (w 0x2cd61ae8b3496a3 0x1c8a5e9c2b10179 0x161421d84690eda 0x19dc28382c90b06) (w 0x1e4c182816d16ea 0x1fcc3a1870312d6 0x6a40f487f50fda 0x18c432d896912be)) (q (w 0x190c1cb80fd09be 0x5c009878c8877 0x29942de44699272 0x7bc0f48b2f08b6) (w 0x2db45a685e30bba 0x1e643de830116e2 0x1d1c3a4874d12ce 0x15841528579076e))) (q (q (w 0x259c18247938c62 0x190c4b9495f8e8e 0x25ce07683c692d3 0x141e2f187910a0d) (w 0x10123c8c2410b45 0x299623c83d587aa 0xd6c2c08a750771 0x2d364cb83b894eb)) (q (w 0x25a25b6c0ed17a1 0xa3c10849698712 0x29925bac54d0a92 0x27542434a6580f2) (w 0x15cc2904bd18806 0x2f560f78aae8a43 0xbda5ebc0ed0935 0x260c3484b2d965a))))) (q (q (q (q (w 0x2f6e14885ce97b3 0x1e4e07e83870f25 0x280632d8a01076d 0x17725eecbbf0601) (w 0x1ef42948afd042e 0x2f8632d868e97bf 0x26025f1c5c50be5 0x27405e4be58b26)) (q (w 0xe7c56d4be78562 0x3cc1b382f695b7 0x137c1c7869697d3 0x2fb618f865497d7) (w 0x1e4a5f7cb61118a 0x189c17d4793832e 0x3cc0b284991642 0xf442198ba69643))) (q (q (w 0x126424f840d091e 0x240c46c84c70986 0xf241f78ba68987 0x2fc64348491091e) (w 0x149437e81e90439 0x28441db4bf38b06 0x1e545f88751176a 0x12441e883d90fea)) (q (w 0x140424c849f1366 0x2fc424c45018712 0x100c20283d107b2 0x18c03688090906) (w 0x18c4528882701e6 0x243432d838911fe 0x65c5f7890b1792 0x66c5904a1196c2)))) (q (q (q (w 0x202421d88451643 0x209c2e982150546 0x28741a2865b14a2 0x23fc3188bef0712) (w 0x1b1a21dc1971216 0x1c7c51181ed0382 0xedc3a587131752 0x2d045cc867717e6)) (q (w 0x260c4b5871316ae 0x1d1c3a4874b12ce 0x28741ad843b076e 0x3cc2808b771422) (w 0x190c1c48a51104e 0x2d845e4890d0cb6 0x65c48188d910ce 0x23fc485863117de))) (q (q (w 0x1f041c28b1c8877 0x140c26185e30e4a 0x2022261c90310ce 0x209c10a806d1642) (w 0x65c5978345166a 0x1e4c42288d91206 0x23fc5f7890b0d16 0x17740f785bc8a03)) (q (w 0x1f8c38c87bd0446 0x2b8433b845b0fce 0x7041e7852688b7 0x1ee420387190f32) (w 0x141c2f184ef0f82 0x116c307865d1686 0x1c943ad878f0f6a 0x1a2c3c985011752))))))) (q (q (q (q (q (q (w 0x3cc261863110ce 0xd2c1ad8b35104e 0x15e446c8903165e 0x242c47f8561054a) (w 0xeda203c19717de 0x196c1c48677132e 0x3cc2618407121a 0x2cbc413834b06b6)) (q (w 0x15841528579166a 0x2fbc0cb890311b2 0x101e47f890b0c62 0x101e203843b120d) (w 0x193a21dc3e10805 0x2d84203845b8d72 0x101c4d08b608987 0x1c4c3de8744880f))) (q (q (w 0x1d2c3a689671306 0x190c1c483b70e8e 0x15841528407121a 0x236443384c3120e) (w 0x2fbc0cb88ff1206 0x130e07e8844880f 0xeda277c4490ba1 0xe1c1824501970a)) (q (w 0x12c1f4450381fa 0x3f41c3816c8a0f 0xe140f983028b7b 0x7d418346778c8e) (w 0x1c7c36581010e8b 0x10d429d478f8e46 0xac05e47938872 0xa7c1dc402b817e)))) (q (q (q (w 0x3f41c38300853f 0x1e3e323878e8f6b 0xee2a4803b0a95 0xf5c0f04a118d16) (w 0x2c763b287ec95c3 0x18fc2d5865b06f5 0x194e35d865286f7 0xfd2590c96b11b5)) (q (w 0x196c38a4b2f889a 0x1af434047158af2 0x2b7e0288ade966b 0x19fa5a1c02f1521) (w 0x18d41ab8579157a 0x2d5e2bb8526957b 0x178a5b0c0530ee5 0x16ac34a446388c6))) (q (q (w 0x2b861ec8ae096ef 0x152a5ccc6010d25 0x14ca36ac5490daa 0x147c2984ba98a3e) (w 0x27414280b697df 0x2b86570849e97e3 0x84a5f9caa90a79 0x147c36a4bf580b6)) (q (w 0x266631f899897ef 0x2dbe28e863116dd 0x125a5fcc2ed0bb5 0xf5c24b4bfb879a) (w 0x2ffe142821297fb 0x1a42600c47f0bf9 0x154c2944c039552 0x6ac1814c058a3a))))) (q (q (q (q (w 0xf6424b43038352 0x30261ab8608980f 0x12aa605c387076d 0xeea606c4e912ea) (w 0x12f46038499019a 0x303e25688dc897b 0x1f6c1d88a630d21 0x1d943e187490fda)) (q (w 0xf0c1e082c306ae 0x2c02531c3890cb6 0xefc084859d09d2 0x143a580c6490782) (w 0xf6424f4c1188fe 0x2e1c2934c1381e2 0x305635e8c10970f 0x14425c3cb870c99))) (q (q (w 0x30660d08c178902 0x145260dc19f182d 0x1f0c50c4c1d890a 0x1adc47c865b0712) (w 0xf04288850f02fe 0x28661ab82c30786 0x172460fc3ed0a91 0x308e052817a9843)) (q (w 0x3032612c5bf0d45 0x303608483c1077e 0x17162e284f50d51 0x309e00b800d0775) (w 0xf5c24d4c2988e2 0x30ae3e6864c8937 0x77a616c65b0eca 0x17242a84c2f84d6)))) (q (q (q (w 0x30a623d8c289863 0xeea611c4f71845 0x1262619c0cd01e2 0x12bc46c40d981b2) (w 0x30de28f8a24986b 0x236206cc0cd01b1 0x30cc4324c39895a 0x187c3428337028a)) (q (w 0xeec43186bb180e 0x30ce61c88dc866f 0x2ad43cf4337866e 0x23c425e8336956b) (w 0x11cc28b4337986a 0x30f639b879e9877 0xb9a61dc4f71875 0x193a61fc7c30e5a))) (q (q (w 0x36419b4c418d76 0xcde14a823481b3 0xeca621c1e7036e 0xa8c1db4c4592be) (w 0x30a64758c28988f 0x28624d9c65b1365 0x18cc53188ed1852 0x19243be4a198c86)) (q (w 0x23641c3810912fe 0xf041df84f91082 0x2c744d9477d89ae 0x1df447c86430cb6) (w 0xb0c1e183c109ae 0x2aa429d477d8c66 0xf0c1df85ab14fa 0x30a635f864e92ff)))))) (q (q (q (q (q (w 0x144257ac17f15e9 0xedc2f1817f08b2 0x1e7c3cc87510f72 0x2384318857916e2) (w 0x7745484b7191ea 0x210409a83bb1893 0xedc1ae81871046 0xeee1c487510762)) (q (w 0x210409a811502f5 0xd740bf81871046 0x36447a83b1076e 0xc0408288d8822b) (w 0x4543a389671897 0x79c108828d0516 0x1fd434885a90a96 0xa945b8851f0776))) (q (q (w 0x22a44728323111e 0x19541c48a1912fe 0x12f46198c2911da 0x36432188f50cb6) (w 0x4564608c3511e2 0x2364145c1050955 0xefc4d987ef0ef2 0x1de647a86430782)) (q (w 0x230408a8c4d89ae 0x147c1dd411581b2 0x156c2b088e511c2 0x1fd4191888f054a) (w 0x135c3be89b31152 0xefc14543bb8caa 0x30a4476428b8782 0xf5c24f43bb8776)))) (q (q (q (w 0x15844708b5d0efb 0xc8c614888f11da 0x30d44788c33022a 0x2d7661a88f10caa) (w 0xeec5ae8a191151 0x23c425e88c1022a 0x30cc06c88f5186a 0x45635a864e81b3)) (q (w 0x23c461980d911f2 0x67c28b40d9986a 0x12f621585a28777 0x22a24bfc55b12fd) (w 0x16342994a199322 0x149c4b185da96bb 0x30ce08a8c328bb7 0x136c1c4810512e9))) (q (q (w 0xa2e32484db0516 0x2dc24bac63314c5 0xe244708561189a 0x13bc2014a63854a) (w 0x2aec56f8549041a 0xc8c4478a630a3e 0x23b447c83f10caa 0x23b44ba88a916e3)) (q (w 0x237435d86bf11ea 0xa2e47c86490516 0x193a626c19d0a25 0x3644608c330516) (w 0xe2418240d991b2 0x16ac47c428b8586 0x1a8c5ed86a69867 0x25fc4c8888e97b7))))) (q (q (q (q (w 0x25d41c488a9189f 0x23e447a88ed0cb6 0x314635a86bb0d7e 0x314e3d58743142d) (w 0x16ac4bf85430c26 0xe240f783c3077e 0x2374628864e8a87 0x236432480d911ca)) (q (w 0xf5c29840d99182 0x36661c80d892ff 0x30e6161863305cd 0xb9a628c0dd05cd) (w 0x11b42024c5586aa 0x36425788f098af 0x19345cf853a81b3 0x36606c88d8973f))) (q (q (w 0xd7462cc18d0765 0x31760c383b298b7 0x124424c4c5f870e 0x23ac0098c2698c3) (w 0x318e28f8534984f 0xec2632c4f70a21 0x19b42604c678712 0x27641734c6989e2)) (q (w 0xf0c1e08c2c98d7 0xf0e2358c268783 0x25d2616c61f0d01 0x23d447689758c86) (w 0x1ad435d86bf11f2 0x1aec3bc88f898db 0x1de626b864f0d6a 0x684637c08702c1)))) (q (q (q (w 0xd741548823100a 0x36462f83b7068a 0x1afc47686bb11ea 0x230435a88f90712) (w 0x201661a88f1030e 0x218438f876b0965 0xd6c52f44b391d2 0xb2413f84b30ed7)) (q (w 0x140c3da86910c0a 0x1d244b3898312d6 0x13fc58088050e8e 0xe2432186bf11da) (w 0x23e435d88f50cb6 0x230461a88f10d6a 0x20160ce85108967 0x147c2a581e71895))) (q (q (w 0x236c47285a911c2 0x259c4b58a7d0d22 0xecc3a387491306 0x2014411835d031a) (w 0xe2432d84b31082 0x23e447a88ed0c86 0x1de435a86bb0d7e 0x193c4608c3511e2)) (q (w 0x23c2259cc3511e2 0xeea3bccc350c9e 0x313c47643bb89f2 0x2aca411c8f50cb6) (w 0x223c53188eb0a3e 0x239447686550646 0x22a432183891046 0x1afc35a88f918da))))))))) (q (q (q (q (q (q (q (q (w 0x1de435d88c10966 0x2362259cc3511e2 0xfdc5ba48238c92 0x298c4728a3116e2) (w 0x1ad447c83250a86 0x23b4411864f0caa 0x23c446088eb08fe 0x19d410a84b3186a)) (q (w 0x187431184c08a87 0x12cc1e180d90a86 0x36462088f481b3 0x303206ccc3511e2) (w 0x13cc47c8841072e 0x2364613864909e2 0x12cc46080d9088e 0x1de46368a1881b3))) (q (q (w 0x223c61a88f11182 0x366259847501b2 0x303a1e1c4ad080d 0xa942f040d981b2) (w 0x150e1ab867e8967 0x23623bcc35705c9 0x21c06040d981b2 0x21060f382329047)) (q (w 0x100a430c3d707f9 0xdf418d48c187da 0x23a6311853091cb 0x188c29a8c2f0a61) (w 0x297e23f84049433 0x26024e2c6bd1389 0x13d45ce4a638d62 0x2c0638681fa9567)))) (q (q (q (w 0xeca5b8c3a30635 0x11c45f14b9d86ae 0xb42207c6b7081e 0x21c0ae42d1873a) (w 0x2f8e14485d0873b 0xdac2e182af0be9 0xf40ef4c0d8d12 0x309e2988267181f)) (q (w 0x14ec29f827f03ed 0x312e1908656985f 0xbe2627c51f0df5 0x31b6167831f01e6) (w 0x31c630285ff0609 0x2ebe128836b175d 0x31ce24880ed0d9d 0x512553c0cb154d))) (q (q (w 0x1ac456041458676 0x11d4009433b8c3e 0x278c5474c7588d6 0x9bc19a825098ef) (w 0x11a263cc6850d02 0xb9a234c939001a 0xd84507487990f2 0xacc11a4a0f8cb6)) (q (w 0x26c20e7c077039e 0x11542e74c7b8c46 0x2a8c5a74c7d8526 0x221c1528561142e) (w 0x6a435f86b510f6 0xf0c4354aa38356 0xc7c42e85231546 0x1de2551c32310aa))))) (q (q (q (q (w 0x1de631981a70356 0x18043a3898315dd 0x3206256886a98ff 0x23ea641c4af10cd) (w 0x21fa642c35d0306 0x12bc43f4c878962 0x322e0c183b29913 0x21aa564c20b1591)) (q (w 0x14ac4374c8d8962 0x180c20283cd07ae 0x21fa301c1ad034e 0x32465f68c8f9906) (w 0x323a649c62705f1 0x320c43f864f0d76 0x323e08283069907 0x2892194c2150651))) (q (q (w 0x16fc5474c958c46 0x21fc6418c8c992f 0x2fca64cc64f191b 0x6b40d48a7d0b56) (w 0xedc4dc830297e7 0x321e1918c868607 0x21ac64386551919 0x65c1814c879906)) (q (w 0x221c43d8389054a 0x12c443f86ad0d72 0x324442e8c8710aa 0xc0e64c8c8310d6) (w 0x221a5d8cbb10a79 0x18f4321887f0d5a 0x324442e8c990606 0x217432488668607)))) (q (q (q (w 0x156c5f94c839922 0x221c43d865b0712 0x324442e86b50d7e 0x215464183031106) (w 0x1cf43484bf38646 0x6a432d8a170712 0x220c648885d0356 0x2745744a178606)) (q (w 0x17c3fd82110452 0x1524031806d02fe 0x16a410e89bb0a96 0x2b3450b82a5106e) (w 0x21cc443887b0a3e 0x2fcc35a86bf10de 0xc0c44181a71546 0x1cfc545832310aa))) (q (q (w 0x41418387430fea 0x2174641865510ce 0x193c0d581a91922 0x1a3a181c8671902) (w 0x322241bc65b09b6 0x1de2181c8670606 0x21be181885913b2 0x21ce10383f10a99)) (q (w 0x65c32786b510d5 0x21ea50bc2a50772 0x285e50b8aa39792 0x1fec43d84830c05) (w 0x88415182a500c6 0x1c440d381a9169e 0x6ac3e187330f3a 0x1de432d872d035a)))))) (q (q (q (q (q (w 0x180e18188590c66 0x1a3c35f85d510f5 0x12b4250864f10d6 0x196c3e186790c06) (w 0x6b40d58a17110e 0xd5c3f687490c66 0x1de439b87e70e5a 0x216443784af10fe)) (q (w 0x21fc19088550606 0x323c42e41ad895e 0x1cec0d581a9035a 0x159432641ab90de) (w 0x180e2138404835b 0x19523e1c4270a61 0x6ae257887f0356 0x27b23fdc5bf1421))) (q (q (w 0x9c42d1486b868a 0x3104441486f885e 0x37455841ab8356 0x6ae0d58c8090f7) (w 0x14623f4c2ad0fd1 0x106c26949ed888e 0x2b3616a8a06942f 0x21fa0d5c1ab1911)) (q (w 0x2d3e0d5863b0caa 0x1d2410e81230771 0x1de439989d91516 0x21640d381a906ae) (w 0xc8442a82a50606 0x21fc324885d169e 0x220a0d3c1ab0c76 0x190444381a71342)))) (q (q (q (w 0x2a8c0d5863b10fe 0x18ec43f8641110e 0x19320d3c8670356 0x2aa44cc41a98ab2) (w 0x6842408b668357 0x1de63578c968607 0x2c3a42ac6b71535 0x15545cb48598aaa)) (q (w 0xe760d0839c90bb 0x2da2433c55b167d 0x1924461487f8aa6 0x19be333866e9107) (w 0x103a2dec1870b79 0x18cc507440f882a 0x1fae35b87ea882b 0x2b2a12fc00704bd))) (q (q (w 0x64c52848878d62 0x283e0c58bea9187 0x25ba1e0c6370781 0x18dc4b8496f8c5e) (w 0x27c631e89f092e3 0x1ff234dc6350d35 0x18c45c947fd8c6e 0x2a6e12a8b8e94a3)) (q (w 0xafa53ac2a114e9 0x2eda15ec2bd0482 0x18fc43f42bf8aae 0x20de320883690ff) (w 0xf0212fc07504bd 0x18c454d43c18c56 0x228403e88129537 0x228403a88f29547))))) (q (q (q (q (w 0x2c3e31f8bb09597 0x14740df86350a55 0x69c07180de967f 0x3cc4bc89d081bf) (w 0x2d3e437816481c7 0xcbc0628049145d 0x87c17482e504ee 0x1c6439b8a43060e)) (q (w 0x7bc32382c30e86 0x95c1724a2f834e 0x1c6439b8a2f043e 0x87a517c1ef0586) (w 0x155c5c282810db6 0x1b6e15f81ef0c8e 0x9c02480c50d95 0x259c174852b060e))) (q (q (w 0x1c4438789d90f32 0xbfc06c82c30c6a 0x155c0df86470a3a 0xba2013c1a703de) (w 0xb0c39b8a2f003e 0xf3a517c2ff01b2 0x14ac29480230842 0x9c1108a2f0f3e)) (q (w 0x155c31a87230eb2 0xb0c36d851d03de 0x69c15f8569037e 0x1994246861a804f) (w 0x1da43ab83ce891b 0x2dfa332c4210c37 0x9640138665091a 0x1e7c29585290842)))) (q (q (q (w 0xbfc06c8635145e 0x87c15f85691692 0x155c29f8221008a 0x69c28e864703de) (w 0x12360e282e8804f 0x19960f880670441 0x307236dc6b11459 0x120428c47578d6e)) (q (w 0xba461e852a945f 0x290429e4b698c6a 0x18ec32289309483 0x2e3e14484ee96ff) (w 0x1a223bfc9230efd 0x7da5c9c59506de 0x3d44b94b978086 0x18a25d8c49912e7))) (q (q (w 0x18f44624bb78d32 0x19244844beb8c76 0x236a5f5cbeb11a6 0xb0c2824a399472) (w 0x27b64f685128a0b 0x17825f9c47b0a29 0x1a6a60ec27504fe 0x65414f4c3d8f32)) (q (w 0x257e4af83b0853f 0x32061c486430586 0x1a524cac9950c99 0x15f437e4a999532) (w 0x69c29585290842 0xe5c08483009907 0x1984270868e8213 0x1d8e3b183ea990f))))))) (q (q (q (q (q (q (w 0x69c27084e50df9 0x1f9c3a883b09913 0x2e0e3588b82991b 0x2cda563c1a7158d) (w 0x69c0024b37834e 0xe9e0d383a6800b 0x1b2a363c1a70d8d 0x69c39146cb834e)) (q (w 0x1c960d387248e47 0x1b1238fc1a70e3d 0x69c37246c5834e 0x8fe0d3823e8dcb) (w 0x2e8a37ec1a70df9 0x69c1b24ba3834e 0x2e060d38b8086cb 0x4022c4c1a70b11))) (q (q (w 0x69c3c74101834e 0x69e0d388788f1f 0x224a43cc38f18b9 0x18345434c5d895a) (w 0x323e1ec8400950f 0x1804543818b14a9 0x32461c784df0d26 0x285c390c7210f09)) (q (w 0x127c1eb88fe8f0b 0xa0c37b823f0386 0x4640b5816d0262 0xe3c07080e5095a) (w 0x3742b4818b09be 0x62c1d987470dfe 0x1a4c3318b410d2a 0x294c648838f09be)))) (q (q (q (w 0x1a4c3008a870316 0x2c92098c38f09be 0x26d452a423f8a3e 0x232a141c6d50c46) (w 0x242414186f79646 0x190431f86370c86 0x1a542d481310bfe 0xe3c0c584df150e)) (q (w 0x23fc0df88928507 0x294c4808bf7142f 0x18fc31b89090506 0x16a409885ff0c82) (w 0x137c1c78695150e 0x2eb43fa41318316 0x62c1c781310507 0x16ac2a98b0e8263))) (q (q (w 0x1b2c384418b8a3a 0x1c340fb41c98392 0x139434a44df8e3e 0x3400987c48e13) (w 0x1032587c915002e 0x185c29e4b41874e 0x32460df82e8975b 0x325e11c802f0465)) (q (w 0x133a537c1b114dd 0x72238dc71b0f02 0x72617282e7004a 0x184c32d82e7117d) (w 0x92c1ba47818cf6 0x9e42dc4c998482 0x326e4f186aa8b73 0xc1464ec9b912a5))))) (q (q (q (q (w 0x1c4c3f74c9f870e 0x156c0f78691043e 0x328632d86430b56 0xb0c32481050609) (w 0x152c02f85489947 0x290a652c5730ae2 0x3f41804ca783de 0x196c4b64ca983de)) (q (w 0x32ae2d5871492db 0x1a444ae84e3158d 0x32be2c086fc995b 0xc561898bf50629) (w 0x1d8a55acab50a51 0x303c2984763874e 0x15bc1238bf58a66 0x122c3b242478ae6))) (q (q (w 0x32c60c387fc981f 0x2c962b985711649 0x32ce1c78187076d 0x241265ac2cf0625) (w 0x32e648a8cb7895a 0x32aa65dc9af0761 0xb1c59b4cab8aa6 0x65c1db4cbd858a)) (q (w 0x3306316864c997f 0x1c1e0e387070e3d 0x87a49ec4af1279 0xdf41da4b37966e) (w 0x33162d786fc9987 0x15be2b9856f0a65 0x1e8652587a115f9 0x15c42a58ca50421)))) (q (q (q (w 0x328a126c573049a 0x196c33c4a039406 0x1aec2568914994b 0x722663c9050c9e) (w 0x329c1738305018a 0x1dac46d81f50586 0x196c3198357148a 0x25ac3fa87370e86)) (q (w 0x3161c4896d0fda 0x152c46781e71489 0x2c962b98571164a 0x32e632786b51971) (w 0xe2449682a51955 0x233c126889d0c86 0x331c4a0831f0646 0x24e465c89450caa))) (q (q (w 0x193c65b89150d7e 0x190c062892c9993 0x1d0c4678b251997 0x236c44e87e70642) (w 0x332445b83570c12 0x251432d865511d6 0x24e466389411972 0x193c65b89150d7e)) (q (w 0x24b41528ca0964b 0x233c126889d0712 0x331c4a0831f0646 0x24e465c89450caa) (w 0x193c65b89150d7e 0x2c94491856f036e 0x233c2a58cca849b 0x22dc1238321044e)))))) (q (q (q (q (q (w 0x2c94491856f049a 0x32dc48a86bf1272 0x250432a8cb9128a 0x15cc2b8864f198e) (w 0x1e6c5ef424791d6 0x1f6c3f087e313ee 0xeac53e424d8a3a 0x1edc3f888db0bba)) (q (w 0x1e8c4fb87a712d6 0x15be32d85ab0af2 0x15c62be857b0df9 0x15ce0df863505c9) (w 0x236a062c63f0189 0x27941d8489d991a 0x1e3a45bc63f12da 0x16d434748cf81c2))) (q (q (w 0x43406d48eb89ba 0x2e6a06dc49105ae 0x7b436349158706 0xa942f149238e3e) (w 0x24e615283b0925b 0x91e48282471279 0x2662482c31d12b1 0x26544ae493d8cb6)) (q (w 0x1c7a4a0c62b0c6e 0x2e724a2c06f0dba 0x1b943854b25832e 0xe0c39141f983f2) (w 0x2b4453e4b9d871a 0x299e0788a6697bf 0x2664646c60f0a79 0x85c5214ca18b56)))) (q (q (q (w 0xa0429e4cb78762 0xb045d0428184f6 0x32e60f282349743 0x10de22084370bc1) (w 0x2e0a4e7c195139d 0xa341094b8389f2 0x2dc41d1817b00ae 0x2dc440c4cc7833a)) (q (w 0x16ea664c821106a 0x331a21fc859087e 0x67c28c485989f2 0x332e27c8756998f) (w 0x33361d186b70d51 0x892667c5850cf1 0x19643474cd180da 0x197c33c4cd38d0e))) (q (q (w 0x6fc1aa82e299ab 0xd4c0e182e299af 0x333e1ad8cce99b3 0x1f1210bc21715f9) (w 0xd2c66a4cdb841e 0x337e580871e99bb 0x892670c20f0a99 0xb8a00fc01f004a)) (q (w 0xe4a671c1b906a6 0x16cc34a43938cc6 0x339e04b806099cb 0x2cde1a98347166d) (w 0x33a61c0838b0e3d 0xc4a675c0570425 0x88a676c1b30362 0x41c0644cef80c6))))) (q (q (q (q (w 0x41e2e586da8193 0x942678c59b03bd 0x91c3ef4251848e 0x1b4612386d08fbf) (w 0xd9a1b5c24706d5 0x91c5184367848e 0x2a361238a8c9463 0x267a2f9c2470be5)) (q (w 0x91c19f499f848e 0x278e12389e2867f 0xea2519c2471465 0x91c57b43a9848e) (w 0x2c2e1238b0a95ef 0x3247bc24711ed 0x91c009400d848e 0x5e12380168027))) (q (q (w 0x2fa246fc24711bd 0x91c63c4be9848e 0x31de1238c7698f3 0x31d2606c2471819) (w 0x91c5d74c75848e 0x326e1238c9a975f 0x1f1a123c24714dd 0x43c18c4a6f801a)) (q (w 0x33d61c2872299e7 0x1a0423f84750b45 0x1ac4333899d0a1e 0x3400b87b299ef) (w 0x33ee00b878299f3 0x11d42358c75001a 0x11d42358b6499fb 0x340603e83fe99ff)))) (q (q (q (w 0x29be00b801314dd 0x340e0e885910a65 0x341600680170ee5 0xb92683c51d0a51) (w 0x4c67d4d098c26 0xd4c3914cfb801a 0xd7440e4d0b868e 0x343e0ca87f69a1b)) (q (w 0x34460d981af05f1 0x105a689c51d0a55 0x273268ac46b08ea 0x27361d089e306ce) (w 0x345e15782b504a1 0x94268ccc170ffd 0x30ba68dc39f0732 0x2840304d1d8a3a))) (q (q (w 0x4c00c40a183fe 0xed268fc00d002e 0x11fc2fd43b5970a 0xd4c0e182e4970b) (w 0x348e14d83b09a43 0x34962df82b50be9 0x33e2682c0131a09 0x2b741284cf98026)) (q (w 0x43c3e24add86d6 0x16cc3484d27821a 0x30413481e49a53 0x8fa695c23516ce) (w 0x8d211fcc4f0ce6 0x16e41d84d2d8bd6 0x120469545b98d22 0x1b241284d2b80fa)))))))) (q (q (q (q (q (q (q (w 0x2de41d846c99a36 0x34c62d985dc9a5f 0x23ca699c399067d 0x152a69ac10f021a) (w 0x43400c4d378ce6 0xbdc5198a208033 0x34ee63e81789a73 0x236a541c1d11505)) (q (w 0x170c2a5498b9316 0x11cc23e88aa8b87 0x94452c82d09a7b 0x34fe27b88aa85a3) (w 0x2aaa568c5ab15a1 0x1d443e04a7394e6 0x1a442d4854a9a83 0x24743e28389040e))) (q (q (w 0xa540db88409a87 0xb2458e8b9a9083 0x184c3484b1d8cc6 0x2efc57e4d45860a) (w 0x16bc0f9853c9a8f 0x32be2bf8cae9a93 0x320a6a5c5851911 0x4e44554d4d8c1e)) (q (w 0x178c21c85dc9a9f 0xa5455182349aa3 0x8541d983b1032a 0x355623a88e69aa7) (w 0x22aa6abc5c90db5 0x170a6acc4f109ea 0x34ba6adc251048e 0xa6c6984d2f871a)))) (q (q (q (w 0x101422283f49a63 0x4d44794d5d8802 0x11ac23a88aa9abf 0x358e1c684de9ac3) (w 0x2bf219bc1e7066d 0x43c3c14d659806 0x11c44554d67821a 0x35ae1cf831a9ad3)) (q (w 0x22aa11fc205047e 0x19244654d6d89e2 0x13e46264d6f8c8a 0xf9c1f18b40989b) (w 0xa6614c86969683 0x266a67ac37f19e9 0xe3c5bb4d7186d6 0x2bee1548afa9ae7))) (q (q (w 0x189416a85c304a1 0x137a2e1cd1b0636 0x35d61c1838d0542 0x21f26bbc36b0d09) (w 0x14ea5aec1af16ba 0x114c59c4d798c2e 0x1a6a6bdc6670d4a 0x94234dc2e310d6)) (q (w 0x16c46a6486b940e 0xe4c34a86930b66 0x14c467885348727 0x33c62e5854a940f) (w 0xf6e1ed81d718c5 0x21ae18d820b10d5 0x34926a6c06307fd 0x91c6784d258b2a))))) (q (q (q (q (w 0xf4c51e424784a2 0x21ae68d886a947b 0x1a24678c59504a1 0x1a1430e866b174a) (w 0x165413085f49afb 0x307e2e08c1e8beb 0x9426bfca8705d1 0x171c63b4acd959a)) (q (w 0x341e2ab8d068b8f 0xecc6c0c9e5150d 0x77a6c1c3891436 0x19a43434d85800e) (w 0x19ac5d282509b0f 0x1ee42ee4d898c3a 0x36362e58c769b17 0x239a547c5cf151d))) (q (q (w 0x3012572c68115ca 0x13dc2874acf959e 0x342a6c8c46b1b1f 0x36560f48d938d96) (w 0x1a1c2cd8d1b1599 0x2b362cc86808b37 0x31aa6cbc73d16ed 0x109c4734d998c1a)) (q (w 0x36760d080be9b37 0xdd2547cd7b151d 0x366c3404d9f866a 0x35ae1058d6a9b37) (w 0x33a26d0c29b1a15 0x3312580c38b1602 0x11d42024cc58b5a 0x2ce46bd84f11156)))) (q (q (q (w 0x10c5804ce98d62 0xedc53d822506a6 0xa943a887190772 0x2cda580c561037e) (w 0x6345054b3785c2 0x36066c08a549b47 0x31e43538d7b1ad9 0x266c3408c990b32)) (q (w 0x35b635886671102 0xb0c1c48cbb05cd 0x10b601b842c9b4b 0x2cfa559c6b11565) (w 0x19046434b3f8aae 0x369e31b8be0990f 0xa2a665c19f1995 0x6d45ae428b8c86))) (q (q (w 0x162612c858896bb 0x12326d4c62b0359 0x1564582448d8c6a 0x32ae31f8caa9b57) (w 0x25b22b7c5530add 0x191c653496d8c7e 0x1d8e1df8762994f 0x322530c63314c1)) (q (w 0x18fc47540c98596 0x348631a8d2091d7 0x150a168c36705a1 0x18c455545438c66) (w 0x35263238d489557 0x2732368cd110da1 0x159c65749cd863a 0x15c62b38570995f)))))) (q (q (q (q (q (w 0x33121dfc3bf1681 0x34441d44b418ad2 0x1e862ab87a08753 0x34e2650c63f1941) (w 0xe4458e4cc59a22 0x2b3e2a98ace8723 0x932013c1bf004d 0x684695424d8ab6)) (q (w 0x320e2b58c82963b 0x271a00fc01f166d 0x189c24c49c786e2 0xdc407982f7166f) (w 0x32624580c89a57 0x166a1c8c6430721 0x41c63c448b86d6 0x13cc28741079672))) (q (q (w 0x2ce62398d048b37 0x1a14344866b19e1 0x2a0c1284cf186d6 0x122e245861d0cd6) (w 0xc6a69cc4e91ae5 0x13cc69f46218c42 0x5dc0528d4e9a7f 0x1a1c2cc8d3f02f6)) (q (w 0x122c0fe839f0c42 0xd141aa8831033a 0x112c2e840a59102 0x18405084030a9e) (w 0x1772050c3f1040e 0x2bac364425d84ba 0x156c10f448b9a36 0x1fd44ec8d7e95d7)))) (q (q (q (w 0xa941db8b010e92 0xba2580c1bf071e 0x36041d94d4f837a 0xa2c253887e9aff) (w 0x1fd43f78743022e 0x14ec5df828a9b03 0x36045bb84a3094a 0xe2428e85ab0aa6)) (q (w 0x7bc5ee8866977f 0x2f761f08d4c90cf 0x24c26a6c5b30d2d 0x34fc28a4d818a3a) (w 0x168c5d74515833a 0x16542fa86829b5b 0x1abc3bc85bf13c6 0x13cc28945f58cce))) (q (q (w 0x31962358c648d07 0x2ea628f8c271751 0x278a613c3f1078d 0x349635787791a4a) (w 0x2c9e69281b5164d 0x174c5ae858d1819 0x2d6c1284b5d8d7a 0x5c4214b5b9466)) (q (w 0x5c00683ca9a4b 0x18743424daf8026 0x35566aa84049b63 0x91e31282d5048d) (w 0x193a1f5c76107d5 0x204a6d9c94f14ee 0xd1c2c44db580da 0x253c35e864e8b13))))) (q (q (q (q (w 0x1e6434d4db7923a 0x1c8a34dc1bf13b2 0xd1c1a98b9d1a9a 0xb8c0e281a69a9b) (w 0x35326dcc63519b2 0x2e746bf4d4d9b42 0x30f64ec8c3c9b77 0xedc20687490af6)) (q (w 0x35345ce84e109ca 0x237448e86cb074e 0xd4c2b082a51226 0x31044874dbd9416) (w 0x30f46c54dbf924e 0xd144cd4d8b8ac2 0x251c62089169b83 0x1a4c6948c889b87))) (q (q (w 0x15ec30982c5075a 0x260c67182e905c6 0x1c4438789d9187a 0x167c15d43ad844a) (w 0x12442188adb15da 0xf444d880870c4e 0x144442788311a7e 0x12040bf8187031a)) (q (w 0x10e02181fa8b3f 0xd4c13d86e50e16 0xa9450583b7068e 0x9ee33488e683f7) (w 0x213c1dc819f1621 0x35fc4ec838f0e92 0x36dc6be834505c6 0x36fc31a81bf0bea)))) (q (q (q (w 0x5fc48c86bd1102 0x146428784d711a6 0x116c48c86bd08fe 0x1d240fd8a7a95b7) (w 0xba439989d91516 0x19c0358dbd058e 0x7ee48981bf0c6a 0x1a1c295861f17f5)) (q (w 0x30f417485770c2e 0x89438889d90f32 0xa94505834503f6 0x7ee2b081bf0c6a) (w 0x19040fd81230759 0x1aec48e891311ba 0xa9431a81bf0ac2 0x370c6df864f1342))) (q (q (w 0x7ee2568adb0a72 0xeb60ca859f1025 0x127c1ff80f1184d 0x1b2c69f80c307a2) (w 0x135c5808d4d109e 0x204c24081a10a22 0x18c033806d00d6 0x2204478893b0a72)) (q (w 0x282c1aa88310c6a 0xedc1608ad88b3f 0x1bc43a682e9024a 0x1c4438b8a8b13b2) (w 0x37044a7859f044a 0x6fc15283ad1416 0x251c5ac89190c6a 0x2b6c0fd832b124e))))))) (q (q (q (q (q (q (w 0x7ec46943ad895a 0x310444a41fb875a 0x310445743ad9142 0x12b41d681fb1176) (w 0x9ac01c8ae083f7 0xf5c5128531140e 0x7ec2cfc51f075b 0x16345d489c483f7)) (q (w 0x1c5e23985108b1b 0x339a4e2c0eb18c1 0x83c1f8810f00e6 0xf7c3988a90940f) (w 0x199c471898095b3 0x6cc0d8831691c7 0x2b6e2408cc69303 0x2e741d98da1076d))) (q (q (w 0x2bb61c68d2895c3 0x592580c0f110c9 0x7ea588c08101e2 0x27c0bd41fb895e) (w 0x9ac0f2409f89ee 0x2fee1198c971753 0x2dc41be8d7f129d 0xa1c1284c978636)) (q (w 0x12b45918918850f 0x12b44634cc783f6 0x1aec6254cc7998e 0x19a44d888aa99cf) (w 0x2a341ba4da18c3e 0x189c16a86fb1362 0x9bc68d831b0c4a 0x36446d086850d02)))) (q (q (q (w 0xdd66738881040a 0x5be4e0816f1821 0xf641ed807b1aa9 0xdd46c88d351b42) (w 0x21e44a74a8d99ce 0x22046be8b27068a 0x1964577894e9aab 0x2a326dbc6851336)) (q (w 0x35fa0b7c37502de 0x135c1c789831732 0x36cc1a287530e8e 0x35f45938d551822) (w 0x339c44086750ba6 0xfb437d4375830e 0x2a363428db11b42 0xe3c43c8c7f1afd))) (q (q (w 0x3da593c18709d2 0x23bc54e8ce9005a 0x22ac6b68c7b07a2 0x1a9c2e584f11ae2) (w 0x238c4f18c771af6 0xd14593894f0cce 0x5bc4278375151a 0x5be67388bb1102)) (q (w 0x3c44798acb0141 0x36844aa80a1969e 0x20c40ce8a9f18ca 0x339c10a8355014a) (w 0x36840508686814b 0x8540ce8a9f18ca 0x301c61340a199ce 0x189431382d70df6))))) (q (q (q (q (w 0x27646948db886eb 0x1d1c3a486131306 0x20c40c683b314aa 0x249c050837d0c6a) (w 0x40c052823f0636 0x23c449d820501f2 0xdd44a38753129e 0x34d22e5cce71102)) (q (w 0x294418810f1602 0x296673888106aa 0x2f8c546c2411971 0x8d41598812953f) (w 0x36e40db806300ca 0x1bb469482e3024a 0x1d2c309898313b2 0xecc52a87470e92))) (q (q (w 0x346c4188635031a 0xc6c050892706fa 0x23c449d8205047e 0x339c4a3894f1102) (w 0x123c6b040a1814a 0xf6403d8c07080a 0x1d4c2e580a0814b 0x129409240a199ce)) (q (w 0x1d2c64b86ed0b97 0x8d46a9818d00c6 0xdac13082671062 0x346c31a80a1068a) (w 0xc6c6b5892706fa 0xdd40528d35047e 0x339c45d8881040a 0x2552050c6bd0d62)))) (q (q (q (w 0x100c30e84ef0f22 0x313c37d854f13aa 0x2944798acb07e2 0x20c44e28205042a) (w 0x213c5938ce706aa 0x1ac435e894f0142 0x28667388bb02de 0x331c0508c4111a5)) (q (w 0xa845ce40a183f6 0xf2c1e386fa82df 0x35c44718d8c83f7 0x12bc050423f8d62) (w 0xd241ac87228143 0xecc0b783b884cf 0x26c430f8b3482df 0x13e408343598b26))) (q (q (w 0x342a083c6670d62 0x8ee570816f0476 0xe3c6bf43758d96 0x1e4616282e68b27) (w 0xf5c565c4810809 0x4dc63785a295c3 0xacc1568251175e 0xace0758a96826f)) (q (w 0x3ac4794a9791e6 0x147c69b8aba9603 0xae411a82ad026e 0xacc3e28207046a) (w 0xba41a281b71622 0x253a09bc86d05ce 0xace440884f020e 0x9541dc4b359882)))))) (q (q (q (q (q (w 0x34fa5a7c35305c6 0x14442028b9987a2 0x310442788130902 0x8540bf81951546) (w 0x67454b4baf9232 0xd5414a883113ae 0x2ebc50183b7068a 0x29417f8327109e)) (q (w 0x1d1c1c484ad1232 0x414257828b12ce 0xfac68540a58142 0x2dec02084430956) (w 0x4941db869512c2 0x61c59384e902da 0x1dec3a387f5014a 0x259c3a186f10e02))) (q (q (w 0x14e414583890e82 0x24ec05081050c92 0x61c50140a5895e 0x2cd46e083eb870e) (w 0x28448c80a5129e 0x350a052c4ad095e 0x18d46df851f07b6 0x1f409b89c50c02)) (q (w 0x6540c6880b1052 0x1aec4d082c302fe 0x147c6df49d78c9e 0x2c4430086351a86) (w 0x202c4e2819b026e 0xd5403182a91052 0x280c09283b7068a 0x370c161864913ae)))) (q (q (q (w 0x1cec4ec838908b6 0x259c3a387410de2 0x247414587430fea 0x41432789a10d76) (w 0x2b43708094826f 0x1a545bd80410886 0x5b409283b70476 0x4dc423818709d2)) (q (w 0x1bc438087470fea 0xe243a089670e86 0x1aec48e89130516 0x116c4d0864f1b86) (w 0x12bc0828649014a 0x22ba020c4ad0142 0x22ec04acc41095a 0x3242020c4af0082))) (q (q (w 0x167c49380a58c6a 0xa2c44182b2815b 0x276405641378586 0xb0c08281370e76) (w 0x12b448c40ad9142 0xbfc1928655015a 0x2b602084af0142 0x22ec09bc2ff0619)) (q (w 0x28402080ad095e 0x80467888208083 0x2462050c1b1040a 0x37447740ad895e) (w 0xace02080dd0efa 0x13f2370c4af1061 0x2f1424c819d091e 0x1b843458c111382))))) (q (q (q (q (w 0x39406e82b30142 0x23ba050c0ad0082 0xf12159c0dd0b3e 0xf7420b8013002e) (w 0x2e9467843df87be 0x126446988810c46 0x37415986e1095e 0xdd2159c04101ca)) (q (w 0x384073811d00ce 0x28605082b280cf 0x282159c2af17f5 0x188c37d40a1895a) (w 0xdd6432849907e2 0x97e3be825f10c9 0x12bc469888106e9 0x36b21bac04101ba))) (q (q (w 0xc4c08785cd1572 0x123c4fd85511156 0xfc41e886270c46 0x219424f8499041e) (w 0x234c44088310b3e 0x3741ba832b095e 0xdd602080e50d16 0x2841ba86bd0159)) (q (w 0x3e458140a1895a 0xdd625788ba815b 0x123c4df40a18142 0x97a2cfc66909fb) (w 0x365212fc4af1102 0xb84033821d03da 0x259c6408a8b0e8e 0x228414582a50e7e)))) (q (q (q (w 0x97c257893b128e 0xbfc06c810501ba 0xaca033c0e101ce 0x2d746788c0d0402) (w 0x35a428a41ed8d7a 0x1a144ed884f0cd2 0x6fc17283451b6e 0x22842c689270c6a)) (q (w 0x12b448c86bd03da 0x1cec3a189d90fea 0x12bc44088310516 0x41416180e500ce) (w 0xbfc020832706ea 0x105c1e340678142 0xf641e88491091e 0x101424c83ed07e2))) (q (q (w 0x6c41e440a18806 0x188c248854d15be 0x126424f803107f2 0x336c2a640318142) (w 0x127c31183f707b2 0x20a44e284990062 0x3742568c41118e 0x28602080e500ce)) (q (w 0xfdc2a682070f89 0xc4311832507b2 0x20a44e28499093e 0xbfc2568c410caa) (w 0x10406e80e50142 0xe0c5d140a180ce 0x2520f6c3b90766 0x23ba033c0670142)))))))))) (q (q (q (q (q (q (w 0x1ac43f580a18efa 0x12b4440894f1232 0x10403380dd095e 0x12b462089a28083) (w 0x19c33a80410c96 0xe540f48a428083 0xa9415487fe80cf 0x804583889e8403)) (q (w 0x1a0416a8308843b 0x97e310831b0d0a 0x4a159c0970171 0xb8a170c4250892) (w 0x1eb2184c82510f6 0x287c17143278e4a 0x2e845264375844a 0x32ec2b944258ae6))) (q (q (w 0xb8c1638b808b1b 0x1bee24784968d03 0x18a23d6c6270625 0x6cc0da8417091e) (w 0xf2407b849c8fd7 0x105c00b800d0026 0x31e24ebc59907be 0x125a1d2c667074a)) (q (w 0x13c461249db8c3e 0x1fac2e38b5a943f 0x2f943338b931566 0x26604c80ba8b8f) (w 0x1542526c2b100e6 0x15462e6820d07e6 0x3da54bc46b0a1d 0x11d42874b278196)))) (q (q (q (w 0x26a64d48ca2966b 0x125a238c4711b1d 0x275e1ef89d7185a 0x4c20bc4170791) (w 0x2714533861f159a 0x275e1ef89d7092e 0x2d6a566c4f51aad 0xa5c1db4b5d9726)) (q (w 0xac41284b7b871a 0x231c693831a9703 0x87a5d0c37d0712 0x276c3424baf8086) (w 0x2f3e5e7885a97f7 0x33d2606c18d1051 0x30961dc83b30542 0x2092269c72109a5))) (q (q (w 0x1a060df85730d02 0x16b62d683e31325 0x321a613c20f0a9d 0x11bc4604c2d8b56) (w 0x1854254853a9183 0x185614d84de8953 0x2892627c00d0791 0xa2a637c1af036a)) (q (w 0x37c1334c77820a 0x1ac41d2833a84cf 0xe962478a788677 0x1a6e316869b1855) (w 0x29e6202805307f9 0x322a63fc10f0635 0x128c5bb4c8b86aa 0x32464fb898310fe))))) (q (q (q (q (w 0x325e23684770019 0x2ff2651c2a10bb9 0xa9c6684cb9992a 0x21ce3118872854f) (w 0x2cce3438b3305f5 0x32d263fc20f18fd 0x1c9a65ac205063a 0xe4a65dc2ab0d8a)) (q (w 0x10ac599439393f2 0x127c30f86270d0e 0x27e6079837116be 0x296a412c8251511) (w 0x1f3c3264a8986ae 0x159c2b68a928f9f 0x2e7e2ae8b9e9667 0x2a260c3838f1511))) (q (q (w 0x270e152855b1385 0x2a4a491c1e91245 0x1afc4a44cc78aee 0x175c54949499236) (w 0x1cdc4c187e70d22 0xb0c1738da50e5a 0x3346321865b0c66 0x1c5a66dc4f30a21)) (q (w 0x146c2994ce789ee 0x1e9c10f853d036e 0x15842ee421f9516 0x7cc6b24ce98af2) (w 0x366a1cac643072a 0x123c334847f17fa 0x177e6a085de99e3 0x143a69bc35512e1)))) (q (q (q (w 0x61c3fc4cf199e2 0x17c18d4d41832a 0x354e25788689a87 0x1a426aac7991715) (w 0x158c47f4d57991a 0x19fa6b0c8931212 0x1a5233ec67d0c02 0x14da26ec4dd0b62)) (q (w 0x26e4638467f87ae 0x35961c48a1d0766 0x35a61ad834b1911 0x14a24afccf512bd) (w 0x1fbc3cc8117042e 0x24f42d5837b0fda 0x85e2bc86310a3a 0x227209ec13d06f1))) (q (q (w 0x19321bdc3890cb6 0x18b44f7879b0616 0x1e643038c2a8617 0x1f843168a510cf2) (w 0x13cc678430b8616 0x1c943d7858a913b 0x117e22f8b468b17 0x18043d7cbb90e8d)) (q (w 0xd5c09849ef8766 0x22de15288b68263 0x2ab2088c0cb0221 0x331c29b4b47832a) (w 0xb8c17381b70c26 0xb0c4d44bb986ae 0x30ae20388929353 0x331e0d881b50a99)))))) (q (q (q (w 0x1a426b6c4af1159 0x18ac32d8637132a 0x35c6211871a932b 0x1faa3c4c78909d9) (w 0xa942c447eb8cda 0x35ee21e86fc8b13 0x85a20ac9a50829 0x6bc39c42178aae)) (q (w 0x1ce629985a5036a 0x440d98b6d05f1 0x90c39c4b6d835e 0x1faa39cc1b5035e) (w 0x1e523f5c4130822 0x2c00a8d7d895a 0x141c29d4d8d8022 0x1d6c1e745078a7a))) (q (w 0x363e26387250eb7 0xd7441c819d1035 0x5fc1db83b9070e 0x1ad43398cc69b2b) (w 0x363443682490ba6 0x2498c9e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(4,10604437637),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,55314223014629288371585052),(15,402911936814960925253344788205450859552786),(19,7261835529744121302002566739337220),(21,7674638256168252850309),(24,15503851668),(29,1121527164602957950),(32,139103724535895),(33,10847144912193109417993),(36,108203214755541699262603271),(51,93696437024583479422476329),(71,108313439240333),(74,1139547607002701876),(76,62870636662084321626095751),(79,68009715161141307633746065),(80,140754468864148),(82,11363649242107862130708),(83,131401304367238),(86,828762940978290711),(98,38388006967746290856157237),(100,15827698258648691277843),(107,100067639189659),(108,1491011),(109,100615985537171),(111,1823994134915096582),(113,140754468380829),(128,1787965339640979460),(131,9408979015306289889439),(132,11437553330685045162015),(136,86871553253510),(137,12215107735),(138,17114800353),(139,3449191),(152,572025878662783007),(155,136901278629943),(158,76169300279688057769386131),(162,981889732597473426),(163,65892360838755939798630540),(173,56826191963905616159858828),(183,122113314269304002955411488),(197,38387564200851427920691238),(211,419247152002633912475140212974032112369668),(212,13872496543863466238055),(213,13245334269153927553118),(214,13872496543863466237993),(224,10920940921525859852293),(227,10773132750418941878276),(228,419247151880939454853230208444748456411142),(229,10773348927599370608644),(231,779215655408902277),(239,810742502202318980),(240,1026915284316102788),(241,1026919682362613892),(242,1026919682631049348),(246,122113314269300151577550880),(251,10846928735012546469894),(252,262474118076930293647676858374),(253,69822218352273219801628804),(256,92368641335345),(264,819750800968704134),(265,1035923583082487942),(267,314474553264290111771061764137),(270,131952670801969),(271,70620024491752322905369726298567811110),(276,833265998501306502),(285,122113314269304002955354144),(287,77078356093389128183595165),(291,77077544220451813343961250),(292,1121527714358255729),(294,7727890247903576009709022910128169),(296,102266259734690),(302,111225344864159680141066285),(303,633901771682792331752278032534),(306,1153054011731607725),(307,32038969464750270773895174),(317,9445872508401713111244),(320,108203214755541699262930991),(321,210560637960224),(323,860289795288826018),(325,1396185707164639254),(332,38387453479833145385943057),(335,175925887344657),(339,10920981455571303825425),(345,62870046294216368882516103),(350,131953274978448),(351,13208364209366676987945),(358,14646976032994075500562),(360,77075699505508196780597405),(361,828761848245551251),(365,1121499673590669476),(368,1076480171736342663),(369,1387141674136010772),(373,19275672069133640936976286897315938316),(374,3137905),(384,1396149973036613654),(385,1013406683718885509),(388,1032535083889495139595179073572),(389,37783396461468940560269372),(390,136901412946088),(394,69520245219352135872135336),(403,277332120402588641210264829996),(404,136351858475049),(411,761198506106298407),(413,9408979012006815482015),(415,105015844151461),(416,124258908332187),(424,14020088509750529450013),(428,139104395993293),(434,307041168527758110209454997532),(435,851279847053607069),(437,1139514621251829917),(441,628940642055360348704992313486),(442,257509664014224383754369138696),(443,138551150149788),(445,38388006967745190941876272),(456,38387674912839417496821815),(457,285878856063415881603858892392999180880836598174089247),(458,314473646274736963223181254703),(462,8301958157414907936913),(466,140202430685341),(467,1842008532686258180),(468,9371774752393350267028),(470,1139536614974193832),(474,59489443474633438990124931138112053280),(477,9445881507353287975057),(479,262474421489161483201370275844),(480,4686036011203080773682),(481,125356473065513),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,178125984538628),(490,114362967720069),(493,127008962322565),(495,125908712800453),(500,1468220762757849094),(501,391846156621488159),(506,126457663250566),(515,1026920227353051177),(518,15053020595190753755202),(519,9408974517204422500559),(522,11400659863431165681693),(523,65894242622850078675615876),(530,419277061336551184961258441553563313635369),(534,108313439338637),(539,13577312602189103489072),(541,13959757895),(543,60819442221795472521890746632105213990),(557,16980582641),(559,111225344864159682825822285),(561,111225344855152483302244369),(564,1080983771162443888),(568,1153054010859184287),(581,4503148070054836992469201363058833),(582,11363649242107861958661),(589,15369650324),(596,886400735498763035596999549011),(601,13577312605488242360361),(606,1080994217999245484),(609,86867190407191),(617,307041169708493860410606764060),(620,119688342092277903713206338),(622,14093884491595690663998),(623,262460819745340580137078677510),(631,1144046262788169902),(638,1126021967331451037),(640,7261894955399589720474234757963808),(641,1396180759362289695),(642,4686035998005652791334),(643,7261909810680282510471119617310798),(650,633900261816902501809832304760),(656,15436906723),(672,7748766872050962707996279720042534),(673,1711436585126035509),(674,175930249445405),(675,8191196642473344655502),(680,1040455772629491847),(693,13134604256868827963428),(695,13245334270803194994789),(696,279807395833728110513388732462),(697,11363649245956354228265),(698,1144052860663316666),(707,2271899778577775274351287710793772),(708,307042075775538654741461844009),(709,307042076882518952194490089516),(710,30527664611779644701933609),(713,314471832295513545044687839252),(717,1153045214363517087),(718,1720444885033213983),(719,1139532766213562525),(720,1135039063399366860),(721,1080994217999302828),(722,1135039063399170220),(723,1135037413527748780),(726,886400735609443500039659511887),(732,520012275326686678888326205888518318178364),(733,13503584177088541343790),(734,1288081174165708814),(737,596756921153919078720158818454),(738,9445881516150522241214),(739,77380661434357071029395637),(741,10330604571072852557832),(743,1080995317645164718),(744,1144046262788145326),(749,2353039321721917269672125079879748),(751,11843318662559812943920),(761,77380550699847784177729740),(762,9408979020804250853538),(769,130305886814344),(772,4612194980714644938793),(778,2292174746032384111996975356108806),(781,32039854985043497856811012),(784,1130507972356915350),(808,140754199961781),(809,139104932864184),(818,10920940922624901677063),(823,9408969982265559056532),(825,1144046262788087982),(827,1396172513025081391),(830,1711436585126035516),(831,15839568036),(832,8458527407222744255625150104674310),(833,1153045214363123871),(842,1720444884026638398),(843,4685968442362444513312),(845,5192923292769065974323413415960596),(866,1751958533056086060),(867,1787965337157812228),(868,4503148070659668846165739286274198),(869,1823994134176776196),(870,3318039),(871,7748447747163028619411),(872,6789226077373397647508),(873,126035128903311657187844116),(874,1121527164602957921),(875,3514653),(876,11843318661460032880688),(877,1148557009174143198),(878,3252489),(879,3318025),(880,136349911539740),(881,3481873),(882,1769972931565568044),(883,13171484234767120597040),(886,3449113),(888,3514649),(889,3547417),(891,1121522762394681398),(892,3318043),(893,1794244),(894,262470492037476332793191841836),(895,3383583),(896,3514655),(897,3547423),(899,262460819671553603842240454660),(900,14093884489945752133694),(902,3252519),(905,3449129),(906,2576175540341064627155385100779568),(907,1013431975841890449),(908,3547433),(909,262472305979671133941301526556),(910,14499618272979467206722),(911,1783483730447679532),(912,12876304794493026664514),(913,1819512527466643500),(914,1842030525603495980),(917,14942340130748496445506),(919,1085498366039531569),(920,13154689157),(923,3547445),(924,138554573103267),(926,3137847),(929,3547447),(930,93696104915636158038458375),(936,3547457),(937,139654620700759),(939,9408924968812025217169),(940,3318085),(941,224305472905220),(943,3252551),(944,3318087),(945,3763487110841554223108),(946,126035018231867610875183154),(947,3219805),(948,14610298737421724516418),(949,14020088513050675388461),(950,3318097),(951,3318109),(953,756685010740740136),(954,2810177),(956,1148557009375518910),(957,3514711),(958,1876116),(959,1026940575633997924),(960,7708078297225265491758512651862036),(961,1134987379439861884),(962,2515281262251981717995589676318748),(963,1143994578694602878),(964,2150173131189928875084353894891550),(966,1080944183911415920),(967,421967749342159459622661963987299036446724),(968,11363716799951167463444),(969,108203214755541699263078479),(970,80273342496854),(972,3416421),(973,3449189),(974,3481957),(976,292187098531873319065309487142),(978,132506520928461),(979,3481959),(982,950363987329343654),(983,11843381719552337100862),(985,819735405523927094),(986,170427993604127),(989,2393604140929220610521119093817382),(990,3481969),(991,1035908187637710950),(993,1031448573509214404),(994,1008886589873487968),(995,810728206269186100),(996,657604719426961424),(999,1715937986401435752),(1000,130857387729094),(1003,38388006967746293204910118),(1004,38388006967746293205008422),(1006,72845455256526777146785932),(1007,4422080338314117699579800034803847),(1010,15790975927630359339028),(1012,62870599741582824055120008),(1013,17114554531),(1021,1148554810352263394),(1022,38387859407305048609521695),(1026,1013431975908991133),(1027,36574359997418663395590176),(1041,62871706577752443885592712),(1042,257522056057331805708100116512),(1051,14093884498193632993367),(1056,828755243457372197),(1057,711649014467035166),(1066,140203907621071),(1068,5172583969358076896419974768468118),(1070,13208413752811003355174),(1072,15369633990),(1074,10872848518),(1075,314470925933374879933646839830),(1077,41543060570417834259477853543242899606),(1079,131957302001805),(1081,127007754363015),(1082,138548934582325),(1084,175930383761439),(1085,565269),(1087,13208440776058035019846),(1089,1396163716932059167),(1091,9408979020254294057170),(1096,15369633928),(1102,1153060607929049247),(1109,1117012568181407864),(1115,38388006967746290587762729),(1120,127007485730952),(1121,4612235521360111583261),(1127,3456759802610970293228846919682433648594952196),(1133,14020088513050473963580),(1135,1148541615004549255),(1137,140754603188397),(1138,824256599484973119),(1139,9445872513900076630220),(1140,129757741736132),(1141,14093884496543895789647),(1143,1153060608935755924),(1145,1116972980930379896),(1147,77075810226508334890238102),(1149,36574359997418663529906208),(1154,855784546662424726),(1162,1720444884563640379),(1169,2150098843603716459575852614696964),(1174,13577312604388730732585),(1180,1441214007326769193),(1182,14093884498193834369118),(1184,4686036011203080994878),(1186,2150079032935904588249800676261892),(1188,9482761497890326970464),(1193,1441184869798633501),(1194,139105000063037),(1195,828761848849604741),(1196,855785096552554646),(1197,6936804533563372576901),(1198,14093884498194169839678),(1199,8194385665763294277821554506432534),(1200,1720444882952806462),(1201,3023205),(1202,3383639),(1203,3383607),(1204,1860056471401062422),(1205,3416445),(1206,14093884498193834369086),(1207,36574359943347429515198493),(1208,38387859407305049414828063),(1209,896315842521899142),(1210,4686036006802551136309),(1211,8302039248048467902494),(1212,2056340),(1213,8855473082259450224692),(1214,11437512784544503603222),(1215,15839568098),(1216,101167352012950),(1217,3383679),(1218,3137917),(1219,38388006981251043833643039),(1220,14094344325),(1221,13614260143428863828028),(1222,11363716799950764785693),(1223,169330361147421),(1224,16711590057),(1225,108203214782563847118823494),(1226,4686036011203483729982),(1227,3121473),(1228,14093884496544566927454),(1229,140204712927420),(1230,1148557008301367469),(1231,633902378027486230457500319903),(1232,17114833145),(1233,1008875594086023264),(1234,3121461),(1235,111225640025578959729721392),(1236,35062058781549237465686036),(1237,9445881521099398504638),(1238,9408668240540568117398),(1239,2629941),(1240,1720525),(1241,1720444885033271351),(1242,1720341),(1243,139650191056927),(1244,2629943),(1245,4685720720192743718944),(1246,1679508),(1247,9224371956382669463709),(1248,140753663434912),(1249,292188005484523999757662208041),(1250,1286291),(1251,1139511872942481555),(1252,103366442524819),(1253,1013418780964036744),(1254,631407152995754114171500994708),(1255,36574359997423614150819857),(1256,1153060609606459549),(1257,1085494518889906311),(1258,13758939272),(1259,9445872502353727963316),(1260,3416373),(1261,2056388),(1262,13154623635),(1263,13758603411),(1264,9334881264245931221125),(1265,1148522920622260386),(1266,3137857),(1267,210560637861920),(1268,35061062616831362475524128),(1269,9335178524913900683425),(1270,140752589545632),(1271,38387748731338709361197088),(1272,36574286156374983437443101),(1273,98966516506685),(1274,138553766912117),(1275,3383655),(1276,1139542662422372509),(1277,950360688727212182),(1278,1121499673590669445),(1279,9445818464105330745541),(1280,38388006967746290587664416),(1281,3210012724991399206944),(1282,309521886338974361763887595540),(1283,1040432129908023431),(1284,309521886338902304169849552916),(1285,34155880916661280966967316),(1286,11843332145867213127700),(1287,572017632325533727),(1288,1148554810150936802),(1289,13960249353),(1290,3121463),(1291,1026913079789002789),(1292,8449559153044570308740),(1293,4685743240939793858592),(1294,38388006981251042155921440),(1295,77380661420846272550281435),(1296,76169374120719644240347284),(1297,31434358922440823179313160),(1298,15369781412),(1299,1017933926403367090),(1300,11474437830878757224508),(1301,13540387581146570522690),(1302,1153061709319880926),(1303,140752589160593),(1304,9298240002969432588484),(1305,1139514621721690274),(1306,11363716799950899028004),(1307,15385147574505182167100),(1308,63145550647122476797166260155119534116),(1309,1121496924677243028),(1310,139103590695117),(1311,1441221703438303264),(1312,7261870196599025378302320429162534),(1313,11437512784544503603238),(1314,1396185707164639270),(1315,1126024165750956215),(1316,114362363814021),(1317,89464348029142593159110694),(1318,8892267488467496304775),(1319,8855464076159572877366),(1320,940942028867007175288410374204),(1321,35061136435334504106983456),(1322,35061136435334504106950676),(1323,77380144857956366622785709),(1324,1148555905367113890),(1325,37783433390988081404280864),(1326,4612235516959112167456),(1327,132506252247176),(1328,14020088513050473570349),(1329,140204713017569),(1330,13758505093),(1331,15369216133),(1332,114852565098911131373248581),(1333,175933739221024),(1334,846777897297813668),(1335,981897982156111924),(1336,1148555359906676799),(1337,63145550647122476797166260155119796292),(1338,4612208498112744235040),(1339,1157562001888608368),(1340,13960249479),(1341,10920981453922841731110),(1342,14093884496544566927422),(1343,828761849185280148),(1344,1121500773102297238),(1345,1139536614974136489),(1346,1396185707164516383),(1347,1720444882952634419),(1348,38388007008285837146628127),(1349,3481897),(1350,564555066070058200467288162436),(1351,77380661434356521609183406),(1352,125909249327237),(1353,1711436586065690677),(1354,9408965508355497320607),(1355,140752589668559),(1356,314470926191642825358326612016),(1357,114861087508177387602190381),(1358,137454121574547),(1359,345766766479607484551960406334024570699908),(1360,1148548761762881695),(1361,1116968032187777040),(1362,8080520668986331078804),(1363,8191075032088595030158),(1364,3137895),(1365,14020088513050473963612),(1366,1441184868859117585),(1367,2287643989510319243286),(1368,1212485),(1369,1148557009375469775),(1370,2353026940507877404979661744947236),(1371,1135007172124975158),(1372,139650795937950),(1373,127008962560166),(1374,309519165813126866775161995317),(1375,13171538285660035973180),(1376,9445881521098324426911),(1377,896317493198864519),(1378,1720444884764835899),(1379,314470321470415540720478142508),(1380,1071983720276615343),(1381,123708212650120),(1382,1148557008704381135),(1383,287236245327382478658266857508),(1384,886403456061535570322036416582),(1385,140752589529248),(1386,1144052854421422175),(1387,136905372737720),(1388,15369781381),(1389,140752589152401),(1390,626450254497965287935378170004),(1391,127008760733831),(1392,125909182062728),(1393,1022420481855627428),(1394,77380587633869427754934432),(1395,1067447680156934276),(1396,8301827554674377605256),(1397,89464680079540369936924708),(1398,14093884496544902553647),(1399,1720444884831887391),(1400,1135011021691650204),(1401,8449437547608159715461),(1402,1153045214563803169),(1403,633902378470018916152197423266),(1404,828762948898250902),(1405,314470925933343354736590716945),(1406,108203214782563847118823462),(1407,127007552766087),(1408,9150292207624044707960),(1409,828762946816958503),(1410,111225861386506744800010288),(1411,131951059410985),(1412,1724912746170286112),(1413,77075810226509984157679766),(1414,6936718953624775065733),(1415,1008926177124515936),(1416,846764701413154949),(1417,14020097521899197399100),(1418,132506252263560),(1419,6494006103054195196039),(1420,14093884498192089202719),(1421,1135033560404377661),(1422,564568666633107321234807562385),(1423,4686035992507624718367),(1424,15385147574504980783164),(1425,16711606441),(1426,1441220606745362485),(1427,810733704968315012),(1428,14094388902452215595070),(1429,945862058632498914051664822334),(1430,846777897163571333),(1431,126458804101254),(1432,126035128867289459990429732),(1433,208915598762037),(1434,140752589668557),(1435,1466516),(1436,68010121075103512023670824),(1437,115758115495227372037423126),(1438,520010609877164609504321652122504716075044),(1439,13134545706772720951337),(1440,279808000370424893023302664236),(1441,125909249106053),(1442,139104060145843),(1443,175925887311889),(1444,13208332683068297371689),(1445,1441214007192395808),(1446,209460992016416),(1447,11807303344999421444116),(1448,108202698242201285109932073),(1449,886400735277397602011667947561),(1450,13909313432329279275016),(1451,107603142224867673034735684),(1452,1117018059497611305),(1453,9445872475962495828130),(1454,9445872508948314439842),(1455,14094344349),(1456,7342560826347343609896),(1457,11437535333329435811878),(1458,1144034165945630846),(1459,7674638256169058181253),(1460,257522057164172478927826354196),(1461,7637744768020833730696),(1462,101167217795100),(1463,107599010140684363347304516),(1464,9408663734191356371094),(1465,14020097521898996146236),(1466,8523413684433464918150),(1467,14093884491596093440062),(1468,14093884496544902029359),(1469,1441221702901375008),(1470,9150431836806961201300),(1471,136354877857879),(1472,8892168410377017901201),(1473,1148557008301383839),(1474,1153054011731746992),(1475,299617157098871729127997325380),(1476,9445881516150924902576),(1477,107598678076773038438522948),(1478,389329884951174371177438968872876080545810),(1479,1144046262788169905),(1480,1441221708136013856),(1481,1153060609002479789),(1482,1441220604194979871),(1483,10846928735012546469897),(1484,9150598493084864209016),(1485,14093884494345342009403),(1486,1819524075560099884),(1487,299617157098880735777294696489),(1488,554650940923858391541696167999),(1489,1819512527466668073),(1490,1085494518957400239),(1491,119860593524822),(1492,1067478468093321348),(1493,14094344339),(1494,108203214782563847118413862),(1495,49187399129987718660769329979488239625),(1496,945865335302799494),(1497,114362498031751),(1498,132504439890055),(1499,9482775003198496850098),(1500,940927525594490895382987841556),(1501,38388006981251042021662752),(1502,9445881514501657575622),(1503,314472437459593308336185335861),(1504,122408425186410819356295234),(1505,130857387548838),(1506,132506654990502),(1507,14093884496544365264951),(1508,17114800369),(1509,15237582630764162039870),(1510,1932061833804546056),(1511,103366442377268),(1512,8855446074960102162568),(1513,72845455265533976401526924),(1514,31132127499066211769253910),(1515,115461875736723),(1516,15237582629114894729278),(1517,77380661420845722727334094),(1518,114362363207689),(1519,63477898215840277688793395428265082942),(1520,14093884498194169970782),(1521,1144046262788145329),(1522,1153061709319905485),(1523,72845455265533977341075596),(1524,6789217068525882196125),(1525,16644489335),(1526,16711606453),(1527,129757876101316),(1528,52896666541324006669254792),(1529,9445818456959444689056),(1530,8707894651362471149736),(1531,1121527164602982497),(1532,14130714927699797540944),(1533,140754468503740),(1534,1876178),(1535,1035925232349929606),(1536,1153054011597529264),(1537,13245334269154263154750),(1538,107598678099293235598630948),(1539,1720453),(1540,563012082606710825),(1541,1441182120549810207),(1542,123155772080161),(1543,1032478869355459468289835941907),(1544,140753663434974),(1545,1286277),(1546,139104395993310),(1547,123709957603473),(1548,123709957578897),(1549,123709957595281),(1550,13577312602188096593959),(1551,132506655146191),(1552,140203236540623),(1553,68009715161149554038136982),(1554,122113314206249756794478624),(1555,1071983718196240519),(1556,16712081633),(1557,1026920232117870678),(1558,14093884491596093415511),(1559,59488916131983744046680402108340305926),(1560,9408879933364501004454),(1561,1143976435209003075),(1562,991299),(1563,15504023716),(1564,11363757332347545362452),(1565,9445746389465640984721),(1566,126034501659974902867107860),(1567,2474746160557239841457292339200020),(1568,16980582625),(1569,761183107104956453),(1570,35665599345142918205931542),(1571,1441185968370745361),(1572,125909249466501),(1573,140754199961769),(1574,1153061707440185501),(1575,65894242622850079749456006),(1576,11363865449525263376434),(1577,1616862088905768998),(1578,11363716796102272589844),(1579,132505044287624),(1580,175926021685277),(1581,175930249560093),(1582,11275083816),(1583,175925887426591),(1584,1212563),(1585,127008962543780),(1586,123708950970527),(1587,1441221703773904944),(1588,1148541614736162970),(1589,15385107008019447037972),(1590,1121496924677243037),(1591,1876131),(1592,1396180210076278806),(1593,99516138307731),(1594,123709689569415),(1595,1396185709312139317),(1596,9445872513896787853474),(1597,1859789),(1598,131957436235919),(1599,8523251546600273862791),(1600,4685743240939995267094),(1601,3969690555134157295794631275832246199942234148),(1602,309521584181342487388310724637),(1603,1720444884026613847),(1604,2576128491667288936085707345477676),(1605,1441185969176043549),(1606,108203399286036679835312166),(1607,13288669317),(1608,124826276857168574034927678),(1609,950360688592978068),(1610,15369658532),(1611,132505782591621),(1612,103915929854108),(1613,77078245444448234050519202),(1614,1400652473152299037),(1615,35665525535645875176710166),(1616,945894393560867997995703713830),(1617,13577312605488510992429),(1618,14020097521899197530172),(1619,11437445230550093045801),(1620,11437445230550092947487),(1621,38388006967746293205024816),(1622,4259615217133407037068699517697311712884391967),(1623,309519165997544756919495245870),(1624,4686017994055792066591),(1625,175930383663135),(1626,1040435979809628329),(1627,6491138631658490816576476275875877),(1628,1876132),(1629,277330607474187983474303238160),(1630,2150190453584401461496005454520324),(1631,175928370511920),(1632,1693419988264484965),(1633,1441256888145936416),(1634,57732997103667068974366868),(1635,15503769763),(1636,440756830163169145189180882972),(1637,1148550411231420561),(1638,77077913403056559163367583),(1639,14020088513050675290157),(1640,314474553079592963810383011860),(1641,945862663279831104665993199710),(1642,14020088509751603200059),(1643,11363649242107258052628),(1644,1387164214124453908),(1645,1013430326641557663),(1646,1711436585663037499),(1647,262474118076966323544475885574),(1648,1040455772025577607),(1649,1387137825308483604),(1650,14093884491595489198127),(1651,1013423726350557329),(1652,111225787599531549271654441),(1653,1035923583082487951),(1654,104465954168995),(1655,10921089541962830520358),(1656,1153060607929073883),(1657,7010591510957521100935),(1658,1819512527802261548),(1659,9408979013657022939317),(1660,981897982156128310),(1661,1135026966690889852),(1662,1135030815786934396),(1663,1144038015041675390),(1664,936857587298934929),(1665,1085493419445690537),(1666,981897982156013608),(1667,107598678076772488547999780),(1668,11363748355934951743524),(1669,1819512527668027438),(1670,756690507694317608),(1671,85771570913308),(1672,101167217795220),(1673,107598678058758090038738980),(1674,123709689569443),(1675,1085469776657326242),(1676,8302034724656288956432),(1677,860288145685758111),(1678,59488916131983744046693912907222417414),(1679,981897982155915292),(1680,1387164214124494893),(1681,1441214007326769199),(1682,65894058146376852752597022),(1683,8264965591174996852832),(1684,115457101795695841719599151),(1685,139100570427549),(1686,77682376317336683294261384),(1687,115464222261428491102158895),(1688,13577375657532561621039),(1689,860288146021327007),(1690,9150409306713055330424),(1691,314473344264642960957980794909),(1692,14093884491596093382687),(1693,594283460661206683532781674650),(1694,9150598490336890331256),(1695,9150598493085333971064),(1696,10604380193),(1697,7342659925882862485639),(1698,945879886451055143739527192598),(1699,93998336402091954316025894),(1700,108203030288100962167349295),(1701,172884213794315999365151217887529065201710),(1702,1000293939306801620494789812256),(1703,93091567993669817861308421),(1704,13577312604388730724400),(1705,1335417),(1706,126034796825896133352792132),(1707,7748766872050815134043690043424806),(1708,9408956494009484279928),(1709,72846304045459243500118178),(1710,126456991645830),(1711,74959267587872811111186552),(1712,1117018063188598870),(1713,2576128481994812368921111155761158),(1714,38388006873147058442993686),(1715,9297983259302731743356),(1716,2576175536713622981926657091674158),(1717,8523220018653901873302),(1718,12080586804),(1719,126456051982423),(1720,269902968640626434001976442908),(1721,14093884491596093440031),(1722,2576145826151499392545709246177286),(1723,9445872513895646904477),(1724,108203214782563847118569523),(1725,2150170653798176453410861072367660),(1726,80273342496865),(1727,314471832295522556093642571796),(1728,1117019159478968419),(1729,4685896366076239069216),(1730,810742502202318983),(1731,139104060399804),(1732,76473819441644813566705826),(1733,279807698323486957053413761044),(1734,1335393),(1735,2535563673064669834444415701450756),(1736,140752589545631),(1737,262463237855265752722788368388),(1738,96722367338178761611206704),(1739,11474446833129337110590),(1740,15385120549605124513812),(1741,9445872513900076630225),(1742,68009751991577410062631048),(1743,860291444757594268),(1744,1139548711078707320),(1745,34155880916661280966942740),(1746,38387674687635794682052628),(1747,14093884498194371297374),(1748,13872514559911377379369),(1749,111225861422538290866479152),(1751,124809201172684),(1752,140754468757692),(1754,1116971880478482441),(1756,6247244631740855176926266120110086),(1757,67128589940392044460472240269846380564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737666,get4 s2737666 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737666 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3c17c80f306f1 0x93c0d781b30486 0x9242a541b390b6 0x1ed2121c1b50362) (w 0x13e43a3884312ce 0x5428c850f1b2a 0x1fac68a80110016 0x7bc3eb88890d6a)) (q (w 0xc7c3b987b3054a 0x363443681b30646 0x2c00a82430f7e 0x6ce16e88850022) (w 0x1772124c66d17b5 0x154c2d5865b1316 0xdf45cd424f8af2 0xc8467684df1306))) (q (q (w 0x9d4150804b0fb6 0x93c4c988db0f66 0x18fc32d80c50fb2 0x21dc431856f0b56) (w 0xd5c12187bf0aa6 0x2c00a8c0910ae 0x45444442438022 0x1f1c6c6886d0486)) (q (w 0x2c00a88850366 0x3e409241b38022 0x6cc39c887081f3 0x36344368c410ba6) (w 0x6cc25788f28367 0x6ce00880150016 0x90e1e685790615 0xde615481950771)))) (q (q (q (w 0x2c00881b30f29 0xd5c62241b3802a 0xf1424b47398586 0x34023b9c1b30792) (w 0xa3c2e847b38902 0x141a3dfc54d0a92 0x70c68447d78ebe 0x1fae31a8a6106be)) (q (w 0x2c7a42dc189163d 0x1ac46784863830e 0x1f0e3e18a3090e3 0x21de21b85b11b4d) (w 0x262e5ce8ce50e45 0x1c9465783630cf1 0x16070800486c7 0x1d4428e82810769))) (q (q (w 0xed63e589f70faa 0x140628e82810a01 0x1dca5e7c6b51899 0x5c5edc469001a) (w 0x13c4626c47518ea 0x1ad428989ed0a32 0x342603982b29a03 0x34563a4896b0cf9)) (q (w 0x63433e89971695 0x30a44a54d8d86ba 0x6645564d958ac2 0x11cc23e8b648333) (w 0x369e256891c955b 0x22fa6d6c4cb0df9 0x24326d9c94f1322 0x147455a4db7895a))))) (q (q (q (q (w 0x123c67f4ab583de 0x2ad449a84990062 0xa946ca86310af2 0x2ad43be892a956b) (w 0x193c4a886bf1296 0xc7c17888d71882 0x247432a88a5036e 0x253c45f8db31b6e)) (q (w 0x1df401e81e2956b 0x28645fe4d95893e 0xe40f18db387ae 0x2d2c53b41e39b2a) (w 0xf601e87309b2b 0x2baa398c2dd03c5 0xd5c5294aeb854a 0x235c4db82c30c66))) (q (q (w 0x247457081e4936f 0x123c09f84c09b7b 0x142455686590f0e 0x2dc06088db012e) (w 0x36f40e882691256 0x1f9c1bc8817033e 0x28d44ec87370e92 0xc84117822d11ae)) (q (w 0x1afc4a582dd036e 0x1aec4a883570c66 0x236a116c64f123a 0x1cdc3f182e50c26) (w 0x15e4602879f0f3a 0x1f9c2a14aad8c66 0x195401e822c9b7b 0x253c55a87311b6e)))) (q (q (q (w 0x243435d8da6845b 0x26da6d3c94f0c9e 0x369c4a881871646 0x214c398894f036e) (w 0xb8a116cab5045a 0x14745b44731936a 0x3941b082e2936b 0x2ad62488bd6936f)) (q (w 0x8b611684af1219 0xee25aacb550c99 0x26d25b4c35d0322 0x25ac5dc49b5837e) (w 0x1f543e687371773 0x369e02f840297af 0x28946dfc623092d 0x370e1eb822d1b83))) (q (q (w 0x14d22f6c5ed0809 0x37161eb849b0c46 0xf1a5d5c4911755 0x295201cc039019e) (w 0x371e161818d01ca 0x37261ae86330712 0x2e226e5c189188d 0x55c07b4b898d6e)) (q (w 0x125c24f84910066 0x12b445640338862 0x22c461b88b282af 0x127a6e6c5610ab6) (w 0x1cf40844dcf87ba 0x2a614980a88213 0x300e31f8c03057d 0x287268acd1516d1)))))) (q (q (q (q (q (w 0x374e1ae8dd1871e 0x21fa42dc2a310b5 0x17242a74dd58ade 0x37661c4818a9baf) (w 0x26626edc29104a1 0x1d7c38e84d90cc2 0x1f5c38f4ddd8eba 0x190c5b18c028faf)) (q (w 0xafc3d5874303de 0x17740f5857096c7 0x260c3de8afd1736 0x1d3427184eb13ee) (w 0xe3c1db86970e8e 0x300e152863f030e 0x25645680951179 0x229a6efc00701ed))) (q (q (w 0x45c5204de18712 0x9bc6ed4a418e86 0x376e19a85fd0bf6 0x15f46d582551809) (w 0x154c5c54dab8c5a 0x248e16489229bc7 0x1a443fa8a410fdd 0x37742834a418c86)) (q (w 0x29be09c8a6e9bbb 0x15242a5805f0451 0x2c26584895c8453 0x2a26f2c58f17dd) (w 0x147c51840a988aa 0x34ec3554de787ae 0x2f1e1c48bc69a77 0x126c1eb86231461)))) (q (q (q (w 0x27dc4c18bde9bd3 0x1f3c5894bdf8b56 0x1d126f5c62b0c6e 0x147c45947458092) (w 0x35b66b688ba9bdb 0x27726f7c675012a 0x35543dc49dd87ae 0x377e0078dde9aab)) (q (w 0x2c0e5bb8b031941 0x2f92650c62b1949 0xa445164ca58d5e 0x28b633386a718f2) (w 0x1eea63cc1a10a21 0xe242d58a410c1e 0x25ac5284df18c8e 0xa442e84a518f32))) (q (q (w 0x154c6aa85dc9be7 0x147c5414d558b56 0x35cc554887e9507 0x15341fc8c629553) (w 0x35ce28f822b045e 0x13945ce84230e55 0x2f8434886790cf6 0x1cdc4c187e7190e)) (q (w 0x37d632d86410e5a 0xa1a002c0e70009 0x3422143c33504c2 0x394413433588f2) (w 0x33ea6fcc8ad1bef 0x28ba67dcc6509e6 0x10242684a2f8342 0xfc467044d189aa))))) (q (q (q (q (w 0x289e2498a2689ab 0xb3c17b830f0d9d 0x2b24148831a8d9f 0x307c00b42918416) (w 0x14d4299842b0b4a 0x19cc3d280168857 0x19c42a6854b089e 0xb3c248862914b2)) (q (w 0x91412580150a3e 0x2564178842a9593 0xcf456486cf0196 0xd0433583390ce2) (w 0x147c12284910c52 0x3b417d4245859e 0x9440ed853304de 0x54167851f0416))) (q (q (w 0x16446f9433d848a 0x944178869f0a66 0xa4418d83170c52 0x5416780cb01a2) (w 0x152c2a6844f048a 0xbea065c51f067a 0x3460ed853304de 0x94414880d51761)) (q (w 0xcf42a680cb01a2 0x147c0078015048a 0x147c26a40cb859e 0x14d454883c4848b) (w 0x83c1e381dd067b 0x32c28f854b0a92 0x1dcc3c6434198de 0x77619e81dd0857)))) (q (q (q (w 0x76c06884950a69 0x19cc34f89e30c52 0x153402e82910636 0xb3c28f81dd041e) (w 0x3461a08c6f0196 0xf1c29885e707f9 0x34426a8c4907ae 0x32c28f8c6f0682)) (q (w 0x3460d9887c8197 0xbea0d9c47d1b39 0x20420edc1db06de 0x1a5a148c89f168e) (w 0x61c40c433d89d2 0x29fc47b83a88683 0x3bc2154495859e 0xf7c29845e781d2))) (q (q (w 0x83c1f98c3087bf 0x194635a865087e7 0x100234fc2a316d1 0x1012367c3c7078a) (w 0x37b23c6c3d108ee 0xf5c33f853103aa 0x16e42118a2a83ab 0x18dc3158deb0cf2)) (q (w 0x196c33d84b50cb6 0x1f344b587d50ea2 0x18dc32687cb1306 0x26544a084410c56) (w 0x11fc35b850e8b73 0x1d5e0d087568cff 0xe2438c4f110e1 0x67c04f4039835e))))))) (q (q (q (q (q (q (w 0x3164ba80c4813f 0x16b20d7c6af0b8d 0x182c25445ad8c8a 0x162e2b3858a8953) (w 0xc9a2e3c2871bb5 0xb0c01343278ad2 0x122e0cd848a804f 0x2f7a305c5571369)) (q (w 0x344424a46af8c7e 0x1e1620d8784892b 0x345243ec639173d 0x191c3a248f786ba) (w 0x25d63228bbe8e8b 0x1a024dac6331511 0x15ac1c9468193b2 0x15ae1e984048727))) (q (q (w 0x1442515c47f1711 0xf4c6f24a8999f6 0x1adc3368a1e9593 0x2e7e6a989e2943f) (w 0x152a2f9c9ff0be5 0x27fe30e8a59050a 0x21e252cc24115e1 0x2efe2ce8af193ca)) (q (w 0x14b25efc2550a51 0xdc40b2452d8af2 0x2aae32d8aaa9863 0x263631983611319) (w 0xcbe198832f0609 0xcd2198c38910cd 0xe245204335810e 0x338635e868890cf)))) (q (q (q (w 0x15dc4c18b290bed 0x196c1d98a5b0e8e 0xa0c5e34b298c56 0x311a67dc18d0712) (w 0x375446441918322 0x2f4a623c8d511ae 0xdac3434bd3890a 0xcf61c7833c86d7)) (q (w 0x100a688cc771215 0x153c2848d158456 0x16a425583e10c9e 0x2ddc34a89611266) (w 0x1dec26b87430fea 0x25243274ddb8e82 0xe2432a8ddb1bcb 0xc34321810509fe))) (q (q (w 0x344417f84af129a 0x4544a84d11917a 0x2f365e687349bb7 0x1e9c3a187f11a89) (w 0x8ca6a2c3890f56 0x320c2ee81b7052a 0xb0c52a4ded8ae2 0x6541548a3e9be7)) (q (w 0x311460c88749bf7 0x41419188bd0586 0xc8446a890b0c92 0x305a6fec8a30caa) (w 0x37ec40a8dfd02fe 0x22f463b89670e8e 0xe2448583231a22 0x228c32a832111aa))))) (q (q (q (q (w 0x13fc6f24d119bb6 0x87a688cd111bfb 0x190c1528df10aee 0x87e2ad85ab03de) (w 0xc424c848f19f9 0xb2410c8c829be3 0x10dc27081250a36 0x1ef42a6830518e2)) (q (w 0x259c4b487990dda 0x1d2c3a681e703d2 0x2abc2b087470e92 0xfc40c68929076e) (w 0xbc43c18833186e 0x37c406e80f501e6 0xbfc19288f51756 0xa941c48643042a))) (q (q (w 0x1cfa10cc1051a22 0xcc41808929043e 0x41410c893303de 0x376c48583891a22) (w 0x86627f8de50caa 0x9a10fc5ab16c5 0x1cec4ec80a501ce 0x9e39f87a71516)) (q (w 0x1e0a198c31f0929 0x36c5888a89066a 0x335c1718833068a 0x86446a8d11037e) (w 0x359a24ac19f0902 0x21d41be831b1826 0x23541528b4b076e 0x37966888dfd0432)))) (q (q (q (w 0x37944288cb31bb5 0x29ec11281e70246 0x6fc2b087490e22 0x29ee6888dfd054a) (w 0x1a9c019c03311bd 0xe3c4a886b51a02 0x33f46fe85d306fa 0x379624b861f0df6)) (q (w 0x1ad468080330a1d 0x32cc4f283928067 0x23d44288de515aa 0x254468882a50ac2) (w 0x174c37d8cfd0066 0x266449943939bfa 0x22c387886b1306 0x205421884d7054e))) (q (q (w 0x12545448d670a22 0xcc4a88393033a 0x125c3c18cfd0c3e 0xf3460989c50df6) (w 0x185c41983450a56 0xb8c2bb860d0c26 0x1e6461e80a519ae 0x174c4428a7b13b2)) (q (w 0x6fc6fe856105ba 0x86446a86351a22 0x21440cf8a888067 0x34446fe82a51966) (w 0xa9c40a8ddb0902 0x1ccc4ec8a8b0e92 0xb0431382e91362 0x15840df86350066)))))) (q (q (q (q (q (w 0x2c12019cdfd1a22 0x24cc2bb808b8ab6 0xb8c0db8c370a6e 0x1d243a689d90f7a) (w 0x20cc43a818d1696 0x2862052c3d7054a 0xf5c05284971826 0xb746fe8d11042a)) (q (w 0xcc494811512a2 0xcc5f680948067 0x20ca019c21911aa 0xcc45e80e51826) (w 0x29401e8a3a814b 0xcc06e821911aa 0x20546ca8a2e814b 0x1c6465982a7003e))) (q (q (w 0x6fc59f879f0ea2 0xa940c38929079a 0x394419877d093e 0x21445f688bd01c2) (w 0x23d449f80a51ace 0xcc06e821911aa 0x2966fe8d110ab6 0x7c212811d1985)) (q (w 0x1d4438c8737044a 0xf340df8b3f0f3e 0x1df424f82a51252 0x23d449f88bd01c2) (w 0xcc06e821911aa 0xcc46fe8d110ab6 0x37410c88d5014a 0x3746f8401f8066)))) (q (q (q (w 0x7c49940338066 0x123c5fe401f8066 0x1d0c3a88cb68067 0x47614980ba814b) (w 0xa4e33681391a75 0xcc633684fb0d4d 0x100a1c9c1b7186d 0x14745c3442587de)) (q (w 0x169a218c62d0aaa 0x2da2217c271085e 0x32bc52d44958552 0x16c426286050592) (w 0x33ec6b28c450b66 0x190432d8389020a 0x34a22d3c18d06ba 0x25ac3b58363173a))) (q (q (w 0x5bc3a387491306 0xd7432d872b081a 0x22c20b7c4c50996 0x1d244b588db1972) (w 0x2c8c44581e31696 0xd740c685a7114e 0x37bc45e865b1152 0x1e0e6098db286c7)) (q (w 0x1d4450383791001 0x2dcc12787e71166 0x309a435cdef117a 0x21d62d4897b07e2) (w 0x135c20c8a6f02ed 0x2aac6438be1099e 0x2e744b589830ede 0x1c543dc87b706fa))))) (q (q (q (q (w 0x21ac1ad887519d2 0x373408787831162 0x78c60987c718ca 0x22d440f80db033a) (w 0x218c41e864109fe 0x193c35f88b9054a 0x37bc45e8b231116 0x22ec08a88bf115a)) (q (w 0x22fc45c88ad06c6 0xd8e32781150d7e 0x258c29344cf9176 0x21ae1f88bb28f07) (w 0x16be2d781eb0a79 0xc320abc157115d 0xb246224875842a 0x75445848858696))) (q (q (w 0x260c2bb857912da 0xecc302874714b6 0x75604a865b188a 0xc04694896d03f1) (w 0x22c632d89671306 0x2b84201805f1639 0x37ec14a88010902 0xd6c4588747076e)) (q (w 0x10ac01f807503aa 0x169c40f89c51826 0x22d44428115117e 0x192408285d31152) (w 0x25443a888b114e 0x144204ac4ad115e 0x20f4240833512ee 0x75453287c683ab)))) (q (q (q (w 0x207c4e28c1712ee 0x6540c3818d1002 0x12b4457809502fe 0x2543258362812b) (w 0x4546f088be812b 0x25604a864b099e 0x25604a8c291171 0x22b20eac2b71701)) (q (w 0x1ec1ea4095812a 0x55a15bc00d192e 0x78c64a4095812a 0x2d0c50c4157892e) (w 0x2d3466741e38c46 0xd8e318835b053a 0x2fa1eac0850fb9 0x2546b644cf833e))) (q (q (w 0x169e04380bc812b 0x2b9a3e3c3850d89 0x340c6ad427184e2 0x20123eec51f0ce2) (w 0x104c124480189f2 0x109c2228ba68493 0x207e21e853a884f 0x29a241ec55f11fd)) (q (w 0x13d45d34875883e 0x5545f3488b89e2 0x55604e819b02f2 0x1dfa0bcc5bf1999) (w 0x23fa3bfc4f309ee 0x1dfc48788a7895a 0x12b460b890e8eff 0x21c0cd877f11fe)))))))) (q (q (q (q (q (q (q (w 0x1bf469485868eff 0x161e4ae86910882 0x29639b80a51469 0x252454cad11331) (w 0xb2c491466f8cde 0xb0c0138ca68597 0x136608084d8804f 0x26da0c2c1850249)) (q (w 0x31942344415882a 0x22be27989be915b 0x303a458c3ef07f9 0x1f3c65048b3858e) (w 0x22d631783610f9f 0x22e631d86391201 0x22ee028804f0631 0x328412dc25b05c5))) (q (q (w 0xf41e448bd86be 0x240245fc4991756 0x12bc47e48f5895e 0x24a625788fe9247) (w 0x74628f81d11449 0x318c29983dd0b49 0x180c2d243dd8a3e 0xf74117897f0a5e)) (q (w 0x74432a851f1342 0x1dac6fa88c48a5f 0x37417187370fce 0x233406c848f0932) (w 0x152c2d481b711a2 0xd5c31982270a3e 0x196c32a8323012a 0x169629788d711aa)))) (q (q (q (w 0x37454989a505c5 0x33e41ef8dcf0aee 0x23541ab865b0b4a 0x14bc46b8323012a) (w 0x152c55d844f036e 0x14be28f8655044e 0x14bc2d2c0411189 0xf72297c6550646)) (q (w 0x1954191852f0b4a 0x20dc46241d183a2 0xb04172872d1306 0x6dc3ee848f0c52) (w 0x17942e0853307be 0x18cc1ab86d50b52 0x1afc46b88d5118e 0x2540e886b30d72))) (q (q (w 0x193c42f851f0646 0x127a0e8c30d0caa 0x195461b83d705e2 0xee20e8c1d1061b) (w 0x342c0f643dd8bbe 0x18345ec41ed96f6 0x14be513801687bf 0x1b5432785e512fd)) (q (w 0x147c56c45338a3e 0x1a6454e82450856 0x193c361851f0daa 0x722122c4ff0a66) (w 0xeb20e4c2e701c2 0x91428f80cb1646 0x184c635424583a2 0x2a4a1d6ca5d0e92))))) (q (q (q (q (w 0x180c51845338c26 0x9ac0ef802f0a3e 0x169663180cb17de 0x170602086bb11f9) (w 0x193c2e083d70b49 0x7c48d45a58196 0x74412285a48bbf 0x1dae32d89b48b4b)) (q (w 0xd0c25c848b06ed 0x346c0a08671148e 0x2b643e2414185aa 0x2c3c22684510a8e) (w 0x1d445a3880b0282 0x152463f87e7061e 0x179416a8a930a96 0x94468d85770b1e))) (q (q (w 0x21b428f8ba517ea 0x32c04a8357112a 0x5042c8897e8283 0x211c32d864f0caa) (w 0x1fec48e88fd177e 0x116c2ef83570a3e 0x169461480cb012a 0x744591824503a2)) (q (w 0x74625688c48283 0xf1a122cb23118e 0x101406080370922 0x21cc03e84810806) (w 0x100c3398228806f 0x1f424080370fd2 0x1d441bc8803033e 0x2a4c4da87e7107e)))) (q (q (q (w 0x235432d857906ae 0xc8c35d88d7012a 0x188c32a864f022a 0x23440a088c901a2) (w 0x33e201bc2451646 0x100c1f689b119b6 0x200c0cf807d0902 0x1f9c41f875106f2)) (q (w 0xdc32d8b73136a 0x23440a088c90af2 0x2354191809506ae 0xde59182451882) (w 0x91401b811511ad 0x151201bc6551646 0x2adc41088db132e 0x304c4e287728453))) (q (q (w 0xb561e18324848b 0xc3e0a08037111a 0x1264018848f18e9 0x196c11480f3048a) (w 0x45419288d7054a 0x232433a830f118e 0xdc44688d10282 0x310416a88c68453)) (q (w 0x23540a08037111a 0x11f428c42298452 0xc3e16e832485ab 0x2812114c2290ca9) (w 0xd5c31986190c22 0xdde29982e68687 0x21aa1e1c1151149 0x1ffc228c2450902)))))) (q (q (q (q (q (w 0x2dcc3f3875106f2 0xd5c6048115114a 0x22bc63280128973 0x23fc5df8849033a) (w 0x24ac30e862318f6 0xd5c122811509aa 0x8a401b81410972 0x14ce5f680948973)) (q (w 0x8a225cc2290972 0xf44682454797da 0x18c201840507da 0x224c66d8103024a) (w 0x1bcc39b84811b72 0x1f9c100829b033e 0x26d45b98a5d1076 0x63408a88a50cb6))) (q (q (w 0x20742bc80e506c2 0x163e44d888f112e 0x16c45f084e511fd 0x1e0430682c502de) (w 0x260c4ec896b05ce 0x6342a287470e92 0x248408a892b054a 0x3941b08c0911c2)) (q (w 0x20aa2c8c0950c66 0x2542c885a59812 0x12e401b81410b1e 0x7a25cc547012a) (w 0x12e625c85479882 0x12040cf8cdb1159 0xb8c4ec87490522 0x163e4d8849901ba)))) (q (q (q (w 0x10143a484810521 0x127c4db802d13b2 0x10ac60983d9105e 0x163c311849109aa) (w 0x252c4838bbf109a 0xc222c7c357022a 0x7a184c1bf13b2 0x2540df8c410b1e)) (q (w 0x12e45f6889f124a 0x12e611480370282 0x241a2c7c62309a9 0x12e42c8c917095a) (w 0x1866256890a8bcb 0x1262338c03718b9 0x12b46fc82450b1e 0x362a339c31f01ba))) (q (q (w 0x18742d486870aee 0x83c1f884d50a9e 0xd141aa8827048a 0x23fc6048a0b1216) (w 0xa940cb8673095a 0xc7c04a85e50282 0x252338c6710452 0x19c432a4407880e)) (q (w 0xd1c1c1858c8ce3 0x30244854673858a 0x1e644b58a388ee7 0x368a3c0c5790c62) (w 0x23f23eec35501ca 0x254604891b0082 0x243c44a8655063e 0x8a425c85e50ce2))))) (q (q (q (q (w 0x1cc201bc141006e 0xd5c1dc874913b2 0x116c2478949032a 0x2c3c15185d30c9e) (w 0x11b424184771016 0x2a4c2d4872e8453 0x1f9c6fa84b98a8a 0x276439b83630e92)) (q (w 0x18d40728cd7031a 0x29222f2c65b06ae 0x19c643587c507b2 0x276417180dd0061) (w 0x19c44058b470e92 0x211c2f2882901b6 0x252448e8357177e 0x8a4327845b1792))) (q (q (w 0x237446380370ba6 0x50448781bf1226 0x2c8c463422991fa 0x231c2998229112a) (w 0x8a461480368453 0x17961ab8bbe8453 0x5922c9c1870b25 0x744114472f86ce)) (q (w 0x100c2f4854e83a3 0x742398c075040e 0xf7c2c647e997da 0x16a45a382a30e8e) (w 0xfc45da854f1012 0x13543128c7f06fa 0x36c6098795041e 0xd5c4228415104e)))) (q (q (q (w 0x224c50b865b0262 0x8a40a0890b11fe 0x1fa404a864f0d72 0x74401b86550642) (w 0x50425682288283 0x5046db82288283 0xde01b864f0d66 0x5ca0a0c2a519d1)) (q (w 0x130459384f3034a 0x124409f8499138a 0x2d94229817c827f 0x27141e88b27019a) (w 0x4fc24884970932 0x15342a7861d014e 0x1ec03a87870456 0x280c1c3885306fa))) (q (q (w 0xd5c03e8817032a 0x254486804112a2 0x29e01b86551322 0x124405383f9092d) (w 0x29e03a807b0f0e 0x101415b8cff0d85 0xfb436783d90df6 0x104327888907e2)) (q (w 0x4fe0538991121a 0x8d42a785f1171d 0x10041ec86cf040e 0x8b4444813f0806) (w 0xee209fc0a70c9e 0x259c3a48307066e 0x6344c6872d13b2 0x29c09f89c5106a))))))) (q (q (q (q (q (q (w 0x104082895106ae 0x254161890d0c92 0x29e11680371322 0x29c17f8bab0649) (w 0x1e1a09fc0370caa 0xc920b9c07900e6 0x24720bec49f01ea 0x5f436741d19b6e)) (q (w 0x8a6444840107e2 0x15e428d87831259 0x252c3df86310ac2 0x3104614846b0432) (w 0xfc4201845903a2 0x8a41e683d90d9e 0x1954444803705fe 0x22941168c371256))) (q (q (w 0x33fa0e8c13f014e 0x2b7c1e442198df6 0xbfc24b817d0c46 0xfec114c655006e) (w 0x29c09f81d11112 0x29c4448228856f 0x2472114c13f03a2 0x15dc23143379852)) (q (w 0x31043438561123a 0x1d3c2a2895114ee 0x20d437786f10f7a 0x37417780f3024a) (w 0x65448681050062 0x1e1c56f83250c3a 0xa8c15b822907b2 0x7440318173102e)))) (q (q (q (w 0x24ac05388a5027e 0xbfc3278655186e 0x29ca053c22d006e 0x15e4318879912d6) (w 0x5ce1ab8c38827f 0x100a0e8c37f1109 0x8a6200854f05c2 0x9141f88075040e)) (q (w 0xf7e4d28542856f 0x33421fcc3871889 0x260c5e343fb8712 0x2d2c528874888c7) (w 0xc1416583008b1b 0xec2165c2ff01b2 0x123c24c45f18402 0x15e45588a508ddf))) (q (q (w 0x1fa656f8afe8f07 0x1fee39b84c91b79 0x130a41bc4790809 0x1bcc09284c3820a) (w 0x153c2d48be10fea 0x336c03180511a82 0xfc443580130806 0x2eac24c842b01ba)) (q (w 0x190c26b85090a16 0x2aba285c9891362 0x130c10ec389043a 0x14420184811a82) (w 0x92c2e8854f03ce 0x50e1f8800f0286 0x15c201850d06e5 0xfc402d8051041a))))) (q (q (q (q (w 0x37ec2a287f6841b 0xd74148424b8402 0x1fd43a8824b105e 0x92e32d8481178e) (w 0x118e32d84630dd1 0xe2458385610e29 0x414449890711fe 0x5fc0318463024a)) (q (w 0x92c288886b0806 0x50c106854f0b52 0x126426080dd01e6 0xfc400987bf0c3a) (w 0x26c4321830d05fe 0x45405389910a16 0x193c6148c41003e 0x10aa0a1c037012a))) (q (q (w 0x30a40a1820d9756 0x24e20a1c0951312 0x2aac44b882b06ba 0x1fd43f6875112d6) (w 0x20bc1ae8cfa8497 0x196c1c48bc70496 0x836614820c8497 0xcb4125863102dd)) (q (w 0x240c48388ff104e 0x494139810504a2 0xbbc079817f011a 0x126428880dd05e2) (w 0x16a42e6845308c6 0x21ac02882bd0a9e 0xfb42018063041a 0x16840a1843308d6)))) (q (q (q (w 0xbfc06c89b11312 0x3104186801f0caa 0x29c3218c2901a2 0x2544c88037022a) (w 0xc407a83c88287 0xc624886230fd2 0x11d42358c75189d 0x123c2488031041b)) (q (w 0x25461480d10286 0x50e30c85de8063 0x92e1f88adf0801 0x1f12186c00d082d) (w 0x12b4615432d9afa 0x23f2231c991082f 0x343445144c3820a 0x2abc53880a68a17))) (q (q (w 0x1bb408281248b43 0x18c34f874b11fa 0xdc43584031016 0x23f230cc3f1112a) (w 0x79c5848aaf094a 0x29c2a786430712 0x202c35985e90546 0x1632243c037090e)) (q (w 0x2ed448b85610af2 0x22541ae8619090e 0x18144dd448787e2 0x1e642a7852703ce) (w 0x28fc12087490ba2 0x158428d85770b46 0x245c3df8687054a 0x268c22d89a10cd2)))))) (q (q (q (q (q (w 0xfc441484870bbe 0x37417780f3121e 0x12641e683d7078a 0x104424786fb1312) (w 0x193c01b864b0826 0x225432a886d1756 0x130c01b44879322 0x13c02d82288987)) (q (w 0x29c19e884680b7 0x11540d28b0706e6 0x114c5e285cd0b92 0xb84079801310d6) (w 0x16a424b849907a2 0xbfc2a6854f0c46 0x264447e8895006e 0x168202dc48700b6))) (q (q (w 0x152410e8b070c3a 0xb8423684471182 0x100c4ea84010026 0xdc02d81e700a2) (w 0x121c4c884c3112a 0x1f14311898880b7 0xdc17f805b16ea 0x5f202dcbab1322)) (q (w 0x1bbc009417d87b2 0x26f4338846f043b 0x654414880b01e6 0x1f141f8805b031a) (w 0x264432a817d1756 0x152202dc03705fe 0x127c311848f05c2 0x30dc20b42298932)))) (q (q (q (w 0x19544c8822905e2 0x8a443084628453 0xf2c5ba405b80b6 0x19540be8bab00b6) (w 0x16e01b82ff1322 0x5f402d83f10659 0xbfc32a80311756 0xc604a8991006e)) (q (w 0x1fd43a885f10521 0x151202dcbc70712 0xf4649417d854a 0x209a01ec98901ea) (w 0x98c048422986ba 0x2f6a131c0bf0172 0x30ac47e42918026 0xa4600b829085c3))) (q (q (w 0x31e216ac1a105a9 0x19843c4437388fa 0x105e39e8bc68797 0xc32229c4cb1911) (w 0xe24461430d8026 0x242c413865b0c62 0xd546e3445591fe 0x89c6c2821088c7)) (q (w 0xbfc22785cd1576 0x84601882dd006e 0x81c11a8ba91b0d 0x304c122807d056e) (w 0xa9415488931012 0x26ec1a28295120e 0xb0c35680a71436 0xc416e8041006e))))) (q (q (q (q (w 0x89e327852308b6 0x2a32227c34714a9 0x100c2a784ef0512 0xc94215807507e2) (w 0x89c0f386551826 0xc416e803705fe 0x193c35689c508b6 0x118a113c1970a46)) (q (w 0x1ab405388270712 0x10431a82270c9e 0x89e01b803105ba 0x89c243c5c10c9d) (w 0x121a113c03105ba 0x23fa243c03105ba 0x130e01882dd0082 0x28f410886fb174d))) (q (q (w 0xb740208c3707ae 0x2a0c32a851f0062 0x130c32a8bf7064a 0xb7401b82ff090e) (w 0x28c2108c2270062 0x89e28f821107ae 0x89c1e9860317dd 0xdc17f83251ae6)) (q (w 0x89e32a803105ba 0x35cc32785ed17dd 0xb7401b82ff064a 0x1f421e9c6550062) (w 0x14ba1fbc3f70bd2 0xcb400a8d5b05b2 0x340c1e983f70fd2 0x2b2460f832507b6)))) (q (q (q (w 0x147c32a864f044e 0xdc01882dd05fe 0xb662568454844f 0x177c1e9cdc91051) (w 0xc424c80eb05b2 0x124c1138211006e 0xfaa1edcbc9014e 0x177c47e884713e6)) (q (w 0x84401882dd006e 0x26344d2867c87ef 0x23fc41389f30af2 0x115616e890b120e) (w 0x2edc34e80d70981 0xbfc3618a110d32 0x84401b803105ba 0x3ac37740d78926))) (q (q (w 0x193c1ed80d6890f 0x123c60340d7802e 0x35c1f8832d001a 0x8ac64786ce87b7) (w 0xf6c663854d040e 0xdc17f80d7064a 0x35e32a803105ba 0x35c60f8c210d85)) (q (w 0x34b206bc2110c9e 0x6dc19286c300ea 0x2f843fa873705d2 0xb7417f854f0b52) (w 0xc431982110586 0xdc321868b07e2 0xf6c103832487b7 0xdc01882dd05fe))))))))) (q (q (q (q (q (q (q (q (w 0x81c2a743db89ae 0xf6c053869d064a 0xdc17f849901ba 0x193c311803105ba) (w 0xf6e1f880d70caa 0x124e47f852d120d 0x12b4487852d122d 0xba4399879d0926)) (q (w 0x8d40db849901ba 0x100c0308bd10166 0x2f24192820700ea 0x188c01b82c305fe) (w 0x18cc11386550a36 0x36bc37d83cd07e2 0x2ce06b803105ba 0xfc419287310d85))) (q (q (w 0x84401b82ff0166 0xc416e864f0caa 0x15e41ef898c8167 0x12b448789171052) (w 0x3dc24c43df88aa 0xf6c059811309fa 0xb7417f800f000e 0x188c30e80370062)) (q (w 0xf7a059c0d71b5e 0x84401b80310586 0x130406683c487b7 0x125c24c80cd980e) (w 0x209a1efc0a709f6 0xf6c22ac4ad0992 0x301c1e2848707ee 0x29c5e483df092e)))) (q (q (q (w 0x336066849687bf 0xf1424382d907a5 0xdc0188497180e 0x36bc05983df0422) (w 0x35c31181b50c3a 0x81c6eb40b3844e 0x174c12283250d86 0xc416e803705fe)) (q (w 0xfb432a864f0422 0x11b468a41b58166 0xc942c883ed178a 0xc416e803705fe) (w 0xfda1e9c0b30caa 0x112c0d28aa708aa 0x8ac20188c1088e 0x1b0c2e483db0a9e))) (q (q (w 0x195401b82ff064a 0x174c1f682270c9e 0x6d4603849901ee 0x188c059821107a6) (w 0x50c01882dd01ae 0x35e4d880b38422 0x29a0d2c2110285 0x3ac06782d9176e)) (q (w 0x1ec19684910932 0x193c1138211006e 0x2cc1e8824b0daa 0xaa42bc83dc819f) (w 0x2024483819706ae 0x116423b8479095a 0x16a41e880cf080a 0x69405980310daa))))) (q (q (q (q (w 0x35e31180d6819f 0x89c06b80cf114d 0x196c20b828a819f 0x6d603e883681af) (w 0x27644b587eb0df9 0xf743a4865d08ba 0x15e4154837914ba 0x35c0538bc9122e)) (q (w 0x244c01b82ff01b2 0x8ae0ca803106ae 0x8ac1c485a90075 0x65462281d1070a) (w 0xf441ab81b51016 0x2cc20c80310586 0x1924113890f034a 0xdc06788fd020a))) (q (q (w 0xda01dc0b318f6 0xec01882dd026e 0x153c54f85d08077 0x81c03a84130066) (w 0x304c12282b707e2 0x20ac4b58b728167 0x31dc4de8de90e76 0x2cc668882701ba)) (q (w 0x118c1ab8c2905ba 0x18cc08a80a70712 0xc4108803b003e 0x21cc21540b3806e) (w 0x304c4e280dd0932 0x2cc483882f1352 0x29c1ab838908c6 0x19546148115064a)))) (q (q (q (w 0x18cc16e803705fe 0xc4108803b003e 0xde1ab83fa8063 0x18cc33c89a51871) (w 0x35c2eb8a288077 0x4141ab8c8118ee 0xa42053c65b0c66 0xb5428989ed09e2)) (q (w 0x33e19180948167 0x15dc1eb88e917f9 0x26643f6896b1526 0x232c46888d70cb6) (w 0xc44c88b23012a 0x23241ae8b7281af 0x2c8c46b41379646 0x205a09bc137034b))) (q (q (w 0xf34202807d06f2 0x18c42bc85091bc6 0x235c4958c4b06ba 0x1bda0dac031126a) (w 0x260c3cd81b5127a 0x1f9c3ed87e10ea2 0x135c00f80d7026e 0x234209bc031022a)) (q (w 0x4de09b81b59646 0x24f4108c98516e5 0x20d45f689f3044f 0x2084417882d1056) (w 0x45401880d7026e 0x20b206bc01f09ae 0x3141c489f31b8e 0x7c04a86330062)))))) (q (q (q (q (q (w 0xde209bc0d71322 0x1f440b898d135e 0x254c429422b86ba 0x2944148874909e6) (w 0x100c1e683d1089a 0x193a125c35d080a 0xb0c115824b0a12 0x154c2bc8991012a)) (q (w 0x33fa125c031126a 0xb0c11588910066 0x92c4958991012a 0x7c08a8137106a) (w 0x1d4462c413781ae 0xe244d9835d0fea 0x35c09b894b105e 0x35e00f84d7022a))) (q (q (w 0x11a4240807d1045 0x65427b84f31022 0xecc426829502fe 0x25209bcc5f0762) (w 0x92e1ab822b9322 0x26cc3fa8751026e 0x252c0da84d70712 0x4de06b801f022a)) (q (w 0x120403e856b19f1 0x200c46484f709e6 0x21e41bc8b73107e 0x1fd43f6875112d6) (w 0xc8446588d7127a 0x4dc26b80310caa 0x7c125801f022a 0x30144208caa836b)))) (q (q (q (w 0xe2431885791bb2 0x92e49e87ed0f32 0x378a15bc2111365 0x1cdc3cd82e710f6) (w 0x367216cc7e70fc2 0x8d440b80570902 0xc9603a82950552 0x17742f1841b1681)) (q (w 0x1cdc6288782865b 0xc9419687c10f72 0x2a4c33e8cdd0cba 0x6dc0e1824505b2) (w 0xadc49a8553155a 0xbfc06c80310af2 0xade1ab82c30c66 0x8ac15b8dc31255))) (q (q (w 0x135c00f8137036a 0x1df216cc0d7022a 0x334448f832581ba 0xadc16c80c50712) (w 0x454018822b06ae 0x4dc06b801f09ae 0x26c447340d7836a 0x365c63b413797fa)) (q (w 0x310406b41b58712 0xade32d8a5c81af 0x37b206bcc2901ad 0x92c25484e10722) (w 0x2bf40f386310a3a 0x154c2d683950c7e 0x1ef43f687990ade 0x196c2d58bc70fe2))))) (q (q (q (q (w 0x864202424b8646 0x1afc6084219822a 0x106c32e871a85b3 0x15142f18abd1526) (w 0x8d41918295012a 0x14fc2d681e7046e 0x1d444fb87b90fc6 0x1e7c3cb87990f3a)) (q (w 0x191c31885791bc6 0x143a1c8c5530a3a 0xf841c885df0d76 0xc449a84ff0806) (w 0x252c116894311f2 0xe5635d8cf08723 0x18c42bc86e71bc5 0x205c1548395003e))) (q (q (w 0x154c22c848119fe 0xf4e01889351296 0xb641e983911219 0x8641e683d71256) (w 0xb4a10cc11501ae 0x2432169c32301da 0x2ff44954323820a 0x1bac4ec82e70c6a)) (q (w 0xd540728323024a 0x25416189c5106a 0x654116849105a6 0x1f403a88170f0e) (w 0x45410c806300f6 0x25b20d2c115034a 0x8661c7887913ca 0x247c49280c51191)))) (q (q (q (w 0xc8e1c4873885a7 0x29521c8c18d1a1d 0x93a1e9c2c30712 0x234446588030552) (w 0xd5c169839107a6 0x12645fe863301ba 0x10ac5d58491012a 0xf6e03d807d00ea)) (q (w 0x93c52d83e71ae9 0x293c62386310fb2 0x234432d86751192 0x124410643df919a) (w 0xf5c0198bfd080a 0x2adc0c683de87db 0x19d446588c51042 0x22142298d6487bf))) (q (q (w 0x24940828631199e 0x29f42db8907105e 0x190c4ae874912d6 0x1d1c4c18bc70ad2) (w 0xfde32d83890766 0xfdc49788db123d 0x196c1d9874912d6 0x305c1c843f78712)) (q (w 0x92c41543fb82fe 0xd744f98229105e 0xf7c1fd83f71636 0x19d406c82150062) (w 0x2c8c01883db07da 0x47c4d4424b81a2 0x18cc4838a0307b7 0x24021efc38906ae))))))) (q (q (q (q (q (q (w 0x29e1ef80c5014e 0x1f641278c431559 0xb4c05388d11196 0xfb44c8809506ae) (w 0x304c4e2842b00ea 0x45401880d10496 0x30a406b8b23034a 0x2a5c6088290814f)) (q (w 0x177c35d8395166a 0x29e06b84ff014e 0x35e1488c750849 0xa842be81c3159d) (w 0x137422f8ddc834b 0x1ccc4fb89830f7a 0x14742d5863f0e5a 0x351c522424b8aa6))) (q (q (w 0x137428342d38c7e 0x16ac31f87ab0fea 0xfde0f78aea87bf 0x15d21fdc37f0f8d) (w 0x104413d43398672 0x104e2a98b6e84f7 0x2d8220bcb2d0129 0x188c1fe840515b2)) (q (w 0x111e1eb84970922 0xfa2225c6ef1671 0x12bc449444d8866 0x1156079809488a7) (w 0x117e33a850b06ae 0x1b042d580311131 0x1b4a231c8a5113e 0x2f2c3a344698c66)))) (q (q (q (w 0x124e5408094890f 0x1f8c1508cdd0df9 0x1e8c3ce83b90a02 0x15e43c18b8b0e92) (w 0x252254c6310aa6 0x3cc39744c393fa 0x12bc32788a081e7 0xe8c19844dd9126)) (q (w 0x137c5d681c889df 0x6340728b4e8393 0xdb61b6809489f7 0x2520ecc1d90129) (w 0xbd404a41cd839a 0xbe617c809485eb 0x25227ec9570129 0xbdc04a452392b2))) (q (q (w 0xc7e18f809485ef 0x25217dc2fb0129 0x56c04a42fd85fa 0x149e4ad809482b7) (w 0x25207bc2dd01ed 0x3a404a40ef81de 0x3b6076809481d3 0x252177c2ef0129)) (q (w 0xbc404a40f581ea 0x74e0e9809485e3 0x25218ec31d0129 0xda404a42cf859e) (w 0xcae16e832a86d3 0x7920efc2dd03bd 0xbcc04a41e585ba 0xdc61b8809485e7))))) (q (q (q (q (w 0x2521b7c36f0129 0x29b404a452d933a 0xb6e16d80948a5f 0x2522a4c6d10129) (w 0xd9c04a456993c2 0x15ae53f809486cf 0x2522baca210129 0xea404a457d9466)) (q (w 0x163657b80948753 0x2522d0cb0b0129 0x2bcc04a45a395f2 0x173657180948b83) (w 0x2522f4cb5f0129 0x262404a45ed96fa 0x180e5f480948be3 0x25230cc9d10129))) (q (q (w 0xb7450c467198e6 0x1a7663680948d33 0x252356cb930129 0x38c04a46b39762) (w 0x1b464b9809481c7 0x252369c2dd1931 0x33dc04a46d5920a 0xb4616880948dcf)) (q (w 0x25237bccc50129 0x34ac04a4715939a 0x1cc64e380948e5f 0x252399cc490129) (w 0xb7402041af835e 0x97e16e825e8083 0x367a39ccb5b0129 0x32d404a473d85ba)))) (q (q (q (w 0x1e2616e89d68f0f 0x2523cbcb5d0129 0xb74593479b96da 0x1f1e4fc80948f7f) (w 0x2523e8cbab0129 0x272404a47db956a 0x194632880948fc3 0x2520eec1dd0129)) (q (w 0x179c04a41db83b6 0x1fae16e8dde8bcf 0x252065c0cb0129 0xb740ab47f79862) (w 0x78e16e81e282af 0x25216ec8bf0129 0xb8404a403d807a 0x256079809485c3))) (q (q (w 0xb5c12381cf03f5 0x21cc1e440f3840a 0x260c43b41cf8922 0x7ee3e987bd0f96) (w 0x1e520dcc1b905c5 0x353a123c10f021a 0xa6c4dd480381ce 0x379c47f482383e6)) (q (w 0x174c2ac855f1202 0x20fe3178d36906f 0x3492420c07d1181 0x2f5242fc013001a) (w 0x1ac40504873854a 0x37a2050c547129a 0x21de4de80a10cea 0x125243dcb4b1141)))))) (q (q (q (q (q (w 0x20c41ae87830e92 0xfc463086ce910b 0x1014201893107b2 0x1b3e40988850aa6) (w 0xf640e7c1cf0931 0x22265ac84051142 0x1acc06988e51915 0x123c26083d911e6)) (q (w 0x21ac10280f30cda 0x234c45584050806 0x1d2443d8c5f1082 0x26f46ac88890f06) (w 0x3ce0c6835d124e 0x26f4260c6ef1155 0x131430384a88d67 0x1f8c33e86790996))) (q (q (w 0x15e43188de30f3a 0x10cc558818d06ba 0x213c07989310d66 0x34428886cf033e) (w 0x35644a388f11276 0x20c443b8927137a 0x1e0c3a440f38142 0x1f4551887b16b2)) (q (w 0x1f42254c9270156 0x25ac33c8613131a 0x23cc24a874913b2 0x2d64450807b00ea) (w 0x18c42548813110a 0x6341ae89270af2 0x11ac26044a99062 0x21dc4de84a901e6)))) (q (q (q (w 0x24c2079c0a1128e 0x1d243cc8de3039e 0x18c430483791142 0x127c1e68c130af2) (w 0x378c3f48930839f 0x12a62bc86310f32 0x834254874906f1 0x126412286ef0c46)) (q (w 0x127c1e681cf0fa2 0x26f46ac8c191026 0x17245678930839f 0x13406b44a98b52) (w 0xfbc0db84a908ae 0x189c106801305f6 0x1f4424c82450dde 0xaa40e7834506ae))) (q (q (w 0x3440798c191026 0x15e431889bd1ab2 0x2844a38877124e 0x2d2c23487488143) (w 0x28608a80a081e7 0x73e33a850b08d1 0xde2235c46b1899 0xd5c0ca82a9075a)) (q (w 0x12a64dc87b4875b 0x1b440ee86230935 0x1f6c1fe840500a6 0x13063038c8c83bb) (w 0x15141a2899b1299 0x2284152818d10f6 0x70c5564609928e 0x12b448446b386be))))) (q (q (q (q (w 0x1b4650981248d9f 0xdda3c1cc131601 0x1fa631989d912d6 0x12ac55184810875) (w 0x242440984e701fe 0xde41508b4b0dfa 0x151413b87770686 0x3943f487490766)) (q (w 0x19742b68607031a 0x246447884cb0cbe 0x1cdc3f3867d0992 0x10ee3098355131a) (w 0x10ec4a386b71355 0x1fa43a483b306fa 0x246432c818d01ca 0x1cdc3f3867d0992))) (q (q (w 0x253c1aa8613131a 0xf445ee443b8cb6 0x11ec07f81250956 0x1a9c26b8d591212) (w 0x139e30386590d6e 0x356459783d10f65 0x10b41fa83fe8d4f 0x31f42e780bb0482)) (q (w 0x2a8c3f586a70d56 0x1bf421980a10902 0xde41508b4b1026 0x10ec27389470c12) (w 0x1ddc37583430292 0x151413b829506fa 0x3943f487490766 0x19742b68659031a)))) (q (q (q (w 0x253c47884cb0cbe 0x19f426489190cb6 0xd544c687370fce 0x305c48c42778c26) (w 0x251c1bc8813033e 0xecc1be8ac10d6e 0x63407287e90e92 0x9dc42784f90cb2)) (q (w 0x132448c865b129e 0x263439b87e70cfa 0xf1a13bc3550c26 0x8341fe87eb005a) (w 0xf5c1f6877d0922 0x241a1a1c03317fa 0x15542af89011456 0x12bc434834311fe))) (q (q (w 0x193425788fd121a 0x1f34319814904ee 0x1fa43a48545052a 0x132432d860701ca) (w 0x263439b87e70cfa 0x213a13bc3550c26 0x20fa1e3c94f0b26 0x301c3df442d8302)) (q (w 0x139e32d8cac8877 0x2fca1ddc6b70775 0x4d4215456d833a 0x96612c8bde8b9f) (w 0x4fc1a880290e0d 0x4fe2bc896b1662 0x34a20a5c14b09a1 0xcbc1b243518c6e)))))))) (q (q (q (q (q (q (w 0x1d443a183b30516 0x31121b2c3890c86 0xa42268c2c306aa 0x1ae42228623147a) (w 0x2fec2028401092e 0x241a222c3d70df6 0x9ac12586890d72 0x111447f81e5091a)) (q (w 0x39c48589a1121a 0x240c11a83ab06ae 0x240400d829511b2 0xb0c05388fd0062) (w 0x209a125cb23118a 0x1d43ca8355138a 0x23fa00dc01b0496 0x6dc3c78dc51a42))) (q (q (w 0xf4c17280dd01ce 0x16ac53e89150c02 0x286c0f988d91206 0x191c1618c4501f6) (w 0x260c4b380311202 0xecc3a489d90e8e 0x116c48341f38712 0x2684486819703e6)) (q (w 0x2c8c46280a711fa 0x19541788dc08497 0x14c2172c3d70efa 0x188c2028401084e) (w 0x55c37d8497045e 0xb941eb86551972 0x87e1c4821e82af 0x45435f890d120e)))) (q (q (q (w 0x14cc44988c505c2 0x193c0188901019e 0x241a170c8ff0caa 0xb9635d86bf0ee6) (w 0x37430f89551415 0x1a1a1d5c49f092e 0x209412383450c42 0xdf41d583cd07b2)) (q (w 0x15ec3918bc10d2e 0x79c0f588450aee 0x1e840d28a0f159e 0x243431f86730b56) (w 0x240c15287731342 0x155c50b863511b2 0x65c18780311202 0xb8444982e511fa))) (q (q (w 0x1954327815711fe 0x17dc2178d088757 0x141c5b385a90f2a 0x20243b084830336) (w 0x2d1c0f688eb052a 0x1e8c3f680db0772 0x211418488270e92 0x196c0988357082a)) (q (w 0x1ae4486890b0c7e 0x65c1d589071792 0x285c28e8903061e 0x23f401889010aae) (w 0x23fc170889305ca 0x7b6327865502ae 0x241a170c1ef0a09 0x8444b642e58b56))))) (q (q (q (q (w 0x184c62984c08423 0x109e1c483ab9482 0x23f2222c1ef10cd 0x3da246c4b108fe) (w 0x127c311849115b2 0x4a282c3d7092e 0xf243d2807518ae 0x2714311848f0d32)) (q (w 0xf5c637849714ce 0x11b445845058a0a 0xf2424b45f78026 0xf5c28287db18de) (w 0x17dc23b8a788c13 0x1ccc31185f088ef 0xf5c23b86088bef 0x1232282c5050bee))) (q (q (w 0xcc282448d895e 0x1244247830c8a0b 0x17de02e8d42861b 0x78a304c9e30d49) (w 0xf5c24b824500ea 0x127a0f1c505128e 0x78e1eb81e308aa 0x31bc01680f703b9)) (q (w 0xcc23581e307ae 0x127c36789190a0a 0x124424b41e387ae 0x7720f1c3d703c6) (w 0xf5c637803308d6 0x1b3c1f689188067 0x2ee20f1c1e318de 0x144232fc63313b2)))) (q (q (q (w 0x1adc2e2467d833e 0x7660ec82fa8b8b 0x4ca34cc62f18a9 0x54437c82e7018e) (w 0x2e746fa8383185a 0x29d450e87ed0dae 0x223c44d81cf0fca 0xc444c85ab1126)) (q (w 0x18cc40e84531142 0xb9c2ec8d78818f 0x1cdc3f481170772 0x1fd43f687ef0ea2) (w 0x191427283e31332 0x54631985ab0cb6 0x8f41628df51319 0x394063815102de))) (q (q (w 0x33ec44685330c66 0x223c44d881d031a 0x16ac32d88930c8a 0x114c45080311132) (w 0xe341f381c8818f 0xee45b985d90a76 0x25ac3f481170766 0x1fd43f687ef0ea2)) (q (w 0xb1430b85ab0c8a 0x8020b7c63305ce 0x72632d8a5d1832 0x15fc0b78c2d0e35) (w 0x223c44d81c90b02 0x224c0a8814909fe 0x114c45080311132 0x37d43f38a6082df)))))) (q (q (q (q (q (w 0x73e319865b0e6e 0xe340e48c2d195d 0x11a450e82c50fda 0x18cc0a8816f05ce) (w 0xc444c85ab039e 0x223c22988a11126 0x1bbc10641519136 0x5be4e288570932)) (q (w 0x5440ca8c190ffd 0xbfc299816f01ba 0x59c063819d0a22 0xc320a8c4531142) (w 0x16c2f4837319ce 0x6740a8888d061e 0x196c0b38655018e 0xc444c85ab0ba6))) (q (q (w 0x228202dc4531142 0x2282063c45305b2 0x16c44f84531852 0x17a4106851080b7) (w 0xd5c37789c5033a 0x215c02d845f0a16 0x924235405b8cea 0xf0c45041518a1e)) (q (w 0x143a02dc05b08a6 0xe54063816788d6 0x228402d801f0d76 0xe540b3405b88a6) (w 0x31e22988a10d76 0x143c10c86b51149 0x226460c84810a16 0x5420b3c8a30062)))) (q (q (q (w 0x80458f88a50d6a 0x227c06388a302ce 0x114c45088930062 0xb640bf805b1076) (w 0x112a063c4531142 0xecc100845f08fa 0x1fd43a8838f067a 0x54645188930b3a)) (q (w 0x227c0a881891a31 0x1ad435f8463114a 0x31c28885130d76 0x16c41d84531142) (w 0x16741c7828280b7 0x54662e8894818f 0x31040a8405b80b6 0xc8a0a8c4531142))) (q (q (w 0x1424223416787b6 0x16c62e889509ba 0x104c22f8ab082df 0x1fb43cc889f044e) (w 0x229435f846317c2 0x317444a84dd0d6a 0x544451805b09ae 0xc444c88930c8a)) (q (w 0x225a02dc4531142 0x137a02dc05b02de 0xd1c3c8404b8096 0x5be1c68ce482a3) (w 0x62604080ef02c9 0x141a0e4c2551469 0x1a44372860f0eba 0x1302100c63f1736))))) (q (q (w 0x83631f8b7904ea 0x89e521804712f9 0x1a1a051c0a300c1 0x8f632c860f16ae) (w 0x92635e83710d11 0x199c54786d30d09 0xa0e1d3875a84ab 0x14ac29480230af6)) (w 0x6ae0d5887e8047 0xb6616787150625 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950940997263366),(4,10604437637),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,55314223014629288371585052),(13,5050785507847277823639888459079685),(15,138555177050236),(17,484581366593525060521805467553631968501766),(19,3800484176835083935785),(21,7674638256168252850309),(24,2040039),(25,131956765106228),(27,4686036006801745813524),(28,896314743211597958),(29,37783433354932895636430868),(30,12349120564),(32,139103723774005),(33,10847144912193109417993),(36,108203214755541699262603271),(37,262464748901864310168371920935),(45,1376296),(51,93696437024583479422476329),(69,111225861386506744732450857),(71,108313439240333),(74,6420196608762025443380),(76,62870636662084321626095751),(79,8301967182756440096913),(80,1148549861475516536),(81,62569216823395208158838919),(82,1072091741612741830889848610857),(83,16711950505),(84,131402243891334),(86,828762940978290711),(89,77380661375801475418267793),(98,4686036006804967055413),(99,4686035992508430024735),(100,15827698258648691277843),(101,127008962437172),(102,75566055066686828447965318),(103,136901614182452),(104,1966243),(107,8855450585157201887367),(108,1491011),(109,100615985537171),(111,1823994134915096582),(113,140754468184116),(116,86321663205428),(118,10000425012),(119,86321663090740),(121,309519165370220336678976094228),(122,10000310324),(123,702643465285042229),(124,1261090910939283464),(128,1787965339640979460),(131,9408979015306289889439),(132,14130777965446639697951),(136,86871553253510),(137,12215107735),(138,17114800353),(139,3449191),(142,72240992360238507778736264),(152,572025878662783007),(155,1153060609606942930),(158,76169300279688057769386131),(159,38091780377421361216578730962790555272452992466973),(160,13577366650333441073193),(161,16913473660),(162,981889732597473426),(163,65892360838755939798630540),(165,12839492374438441623585),(168,1387172460864380948),(170,4888610422728648514998616997470353),(171,16711983190),(173,56825417196149820548546612),(179,21104030026474907271282224602020225046),(183,1720444884227964975),(185,1387177408398270484),(188,77077913371531361771774111),(190,1441220607818932253),(194,10330316304961767612424),(196,6936696433976565342260),(197,38387564200851427920691238),(200,1441185968370720785),(204,1441205211099373585),(210,35063018228437495063158829),(211,419247152002633912475140212974032112369668),(212,13872496543863466238055),(213,38387896287281850947977286),(214,13872496543863466237993),(215,9408979020803848200244),(217,68009641311112967805321352),(218,38387564200847579160174645),(220,11363464594522804396052),(224,10920940921525859852293),(227,10773132750418941878276),(228,93091568025197764837515309),(229,10773348927599370608644),(230,95119098552372),(231,51344007512731205387563696612996251701),(232,4612217475622701891606),(233,92919806599220),(234,1085469776657268881),(236,6936777507566152359988),(237,9335083923479846879284),(238,8855468594057616572468),(239,774711505958502453),(240,1026915284316102788),(241,16644874360),(242,1026915284114505781),(246,16711483478),(249,616532527128243644591413567520),(251,10846928735012546469894),(252,262474118076930293647676858374),(253,933445177628180507861923258416),(256,4259929638372505564529667108835480893705797676),(262,945894393560854487196821233711),(264,38388006967746293205024828),(265,1035923583082487942),(267,314474553264290111771061764137),(268,4686036006804967096351),(270,113263389081735),(271,4685981958111746252841),(275,11437512784544503603207),(276,85770296279101),(277,16711491636),(278,17047003262),(285,122113314269304002955354144),(286,881489779465811159271089152068),(287,77078356093389128183595165),(289,59544208847036598541131836),(290,10537189489),(291,824246153117728854),(292,9335137998564702265396),(293,9335173990518752772149),(294,7727890247903576009709022910128169),(295,38388006967746293205008432),(296,102266259734690),(298,633902378470248625022430314549),(300,107598678058756990325628973),(301,11363685274753373151252),(302,111225344864159680141066285),(303,633901771682792324055025500213),(305,515044717463179285298995593348),(306,1153054011731607725),(307,32038969464750270773895174),(312,130302598029444),(315,9150148078140572213277),(317,1153060608935755995),(320,108203214755541699262930991),(321,2804215883863232135172),(323,105016045478050),(325,1396185707164639254),(328,131956026753228),(329,5172608729671458909241187981582493),(332,38387453479833145385943057),(335,175925887344657),(339,10920981455571303825425),(345,62870046294216368882516103),(347,4686036004052832485408),(350,131953274978448),(351,13208364209366676987945),(357,6287839163020111044943508718927876),(358,14646976032994075500562),(359,12282388532),(360,77075441242078467832651828),(361,314470019275912685748916494374),(362,1153045213423575185),(364,5172470066180224972600519649558580),(365,1121499673590530100),(366,743183008891191348),(368,38388006922706995309355049),(369,1387141674136010772),(370,1080933737007210582),(373,19275672069133640936976286897315938316),(374,3137905),(375,103916265185332),(376,101715899752500),(377,103914923008052),(378,846777896962129972),(379,846777896961998900),(380,828760198978109492),(381,846774597487591476),(382,846777896022474804),(384,1396149973036613654),(385,1013406683718885509),(388,15385052987364376748073),(389,37783396461468940560269372),(390,14161658060),(391,101717040758837),(394,69520245219352135872135336),(398,101717107875892),(399,136901614297140),(401,38388006990237899841339414),(402,1875989),(403,33854018585804027250196524),(404,136351858475049),(405,136351858360373),(406,500914421643819640010615308132436888911916),(407,11437512783995016241174),(408,1153061707037786271),(410,7563885733583007129735),(411,1144051210724032608),(412,1144052860663316669),(413,9408979012006815482015),(414,4685968438513214160927),(415,105015844151461),(416,86871887847452),(417,1031448020598882357),(424,115457101795697490987040815),(428,139104395993293),(433,4612235513110284541984),(434,71947041444919403689405532169012740118),(435,851275997957562420),(436,139100906020916),(437,9335178530957926088861),(438,103915459944500),(439,139100905906228),(440,139100905775156),(442,257509664014224383754369138696),(443,940927521757207830731604533268),(444,175929444237329),(445,38388006967745190941876272),(456,10470162465),(457,15504023589),(462,8301958157414907936913),(466,140202430685341),(467,1842008532686258180),(468,9371774752391269875764),(469,38387453524891682654838822),(470,37783212016548397403242513),(474,933442456770242052457163513888),(477,9408924968811085684881),(479,262474421489161483201370275844),(480,4686036011203080773682),(482,887298196832829572),(483,5152346105344007452123732333994004),(484,950348591616016516),(485,21103989431939094691250178431488901150),(487,178125984538628),(489,38387674687635794681921556),(490,72845455256526777952116878),(494,34156213174242234534854688),(495,71784924152387173551641183133406773310),(500,1468220762757849094),(501,391846156621488159),(502,125909182201992),(505,9408879933364500881543),(506,126457663250566),(507,10920981455022487576612),(508,35665525535645875243835414),(509,1751958533391704108),(515,1026874047126208553),(518,15053020595190753755202),(519,9408974517204422500559),(521,13134644792563942072388),(522,4686035998005518434333),(523,846777896961876020),(530,114363101937799),(531,4685968447862754172966),(533,131951194325124),(534,4686017987455299608605),(535,138554371768461),(536,4464643549974282149956),(539,13577312602189103489072),(541,945841693789429813),(543,60819442221795472521890746632105213990),(546,38387896273771601955577897),(550,1468287283748200454),(551,35061136430830904479580180),(552,1040455219517988977),(554,10537312308),(557,16980582641),(564,15385147558008749203476),(565,131956496613585),(568,1153054010859184287),(571,132505782485127),(579,11843381721201604542526),(581,549700692145365843257385468049),(582,16174948473),(585,1121500773102043188),(586,1441220607818833937),(589,15369650324),(596,176475307556895),(601,13577312605488242360361),(604,7708108003858232444808992957833245),(606,1080994217999245484),(608,13208422760010325221414),(609,1121499673590276148),(615,68009751991578509574258824),(616,35665599322623819349467158),(617,307041169708493860410606764060),(618,127008761110663),(620,2576128492272046993798201084141572),(623,262460819745340580137078677510),(627,519972560685220443149892958278675641761823),(631,1153061707037728927),(637,1441321209106374685),(638,828757449729155124),(640,886461786547801479550077362208),(641,1396180759362289695),(642,1974501),(643,7261909810680282510471119617310798),(650,633900261816902501809832304760),(656,15436906723),(657,855785096552300596),(659,6936804526965497307188),(662,1148557008301301812),(663,846777897297674292),(665,16711606324),(672,7748766872050962707996279720042534),(673,1711436585126035509),(674,175930249445405),(675,16711950460),(676,6789226065278165745716),(680,1040455772629491847),(692,9334881264244320411700),(693,828760199582089268),(694,77380144799411770892738717),(695,13245334270803194994789),(696,279807395833728110513388732462),(697,11363649245956354228265),(698,76169374120717993496444980),(702,1139514621251829812),(707,285857938298936282707408083334315654616395251412582444),(708,307042075775538654741461844009),(709,37480722248663321169739820),(710,633902378470018916152197267508),(711,127007754477703),(712,16107962480),(713,38387674840760930791579668),(717,1153045214363517087),(718,1720444885033213983),(719,1139532766213562525),(720,77075810226505035684167732),(721,828762948495392820),(722,68914527665196939723743260),(723,62871706577752443885592718),(726,108203030288100962368938063),(727,886400735609443500039457857577),(732,21104030033901339282340340698035241020),(733,13503584177088541343790),(734,1288081174165708814),(736,8449437545956878884916),(737,596756921153919078720158818454),(738,1148550411231813822),(739,9445818447611515347106),(741,10330604571072852557832),(742,1022420481855488052),(743,8855153314043402436740),(744,1144046262788145326),(749,2353039321721917269672125079879748),(751,138555176222816),(754,572025877991694367),(755,1080950232232017972),(756,14094147636),(758,9150431829659867054132),(760,14093951028),(761,77380550699847784177729733),(762,9408979020804250853538),(763,896320791733747847),(769,6789203555527171481652),(772,77380661420844620061180066),(773,31133566403653505653219348),(778,2292174746032384111996975356108806),(780,1153060609606262836),(781,32039854985043497856811012),(784,1130507972356915350),(808,1148554809278128180),(809,139104932864184),(815,15385615989548962455572),(818,10920940922624901677063),(823,9408969982263881269300),(824,84672462872628),(825,4685927890723740713001),(827,1396172513025081391),(830,1013431975908991121),(831,140203907621086),(832,1032473428561901739074327486470),(833,1153045214363123871),(842,1720444884026638398),(843,4685968442362444513312),(844,11363739314100409442324),(845,5192923292769065974323413415960596),(846,1121496923536334900),(847,1441220602986995729),(854,1153060609002414132),(855,124826276857169123924820030),(857,4612194981816908029997),(866,1751958533056086060),(867,1787965337157812228),(868,4503148070659668846165739286274198),(869,1823994134176776196),(870,3318039),(871,16643981409),(872,10331113537754129154068),(874,855784545856962612),(875,3514653),(876,11843318661460032880688),(877,1148557009174143198),(878,3252489),(879,3318025),(880,136349911539740),(881,3481873),(882,1769972931565568044),(883,9408979013657022939188),(886,3449113),(887,1794196),(888,3514649),(889,3547417),(891,57732997090154069860974644),(892,3318043),(893,1794244),(894,262470492037476332793191841836),(895,3383583),(896,3514655),(897,3547423),(900,14093884489945752133694),(902,3252519),(905,3449129),(906,631407152995700067127346233396),(907,1013431975841890449),(908,3547433),(909,262472305979671133941301526556),(910,14499618272979467206722),(911,1783483730447679532),(912,12876304794493026664514),(913,1819512527466643500),(914,1842030525603495980),(917,14942340130748496445506),(919,139100570230836),(920,1139511871331786804),(923,3547445),(924,9445872472114070831156),(926,860291444220592181),(929,3547447),(930,886458763716739102561779728391),(936,3547457),(937,139654620700759),(939,9408924968812025192593),(940,3318085),(943,3252551),(944,3318087),(945,3763487110841554223108),(946,126035018231867610875183154),(947,3219805),(948,14610298737421724516418),(949,572025879400980511),(950,3318097),(951,3318109),(953,9297667975438615879721),(954,2810177),(956,1148557009375518910),(957,3514711),(958,1876116),(959,8412431456273702166628),(960,126035128889807458127020068),(961,1116979029250982008),(962,307041169708493862060008423452),(963,1040435979809529908),(964,9445872502353727963189),(966,16174915720),(967,421967749342159459622661963987299036446724),(968,11363716799951167463444),(969,108203214755541699263078479),(970,80273342496854),(971,9445872508947844579380),(972,3416421),(973,101166008926236),(974,3481957),(976,292187098531873319065309487142),(979,3481959),(982,950363987329343654),(983,11843381719552337100862),(986,170427993604127),(989,2393604140929220610521119093817382),(990,3481969),(993,9298240002969432629444),(994,1008886589873487968),(995,1139542662422175796),(996,657604719426961424),(999,314474553374993101358751350844),(1000,1204276),(1003,3991994022093203360272890240274414771796033580),(1004,38388006967746293205008422),(1006,508962286787174429),(1007,4422080338314117699579800034803847),(1008,103366442246196),(1010,15790975927630359339028),(1012,15385147566804842225684),(1013,85771907293237),(1019,9334773163559008436276),(1021,11400650846886062104605),(1022,38387859407305048609521695),(1024,1148541613997547677),(1025,11363716796102272688133),(1026,1013431975908991133),(1027,36574359997418663395590176),(1039,886400735498763035597200941135),(1041,38387564200826136200339488),(1051,9298077814001635237974),(1054,1026887243078115414),(1057,711649014467035166),(1066,140203907621071),(1068,5172583969358076896419974768468118),(1069,4686035992507154948113),(1070,13208413752811003355174),(1071,981897982155931678),(1072,15369633990),(1073,572025877991653407),(1074,10872848518),(1077,127007552839815),(1079,131957302001805),(1080,140204712927451),(1081,34155954712645874571542550),(1082,14020088513050675093573),(1084,175930383761439),(1086,36574286183420223587663913),(1087,13208440776058035019846),(1089,1396163716932059167),(1091,9408979020254294057170),(1093,1148541615004549206),(1102,1153060607929049247),(1108,7748766872050815147554488925798470),(1111,9224385467181551575197),(1113,1032478869355459468289835966483),(1114,314474553374993096960435986461),(1115,38388006967746290587762729),(1116,15436030071),(1117,855785096552194183),(1118,940927521831035346569444827156),(1127,3456759802610970293228846919682433648594952196),(1133,14020088513050473963580),(1135,1148541615004549255),(1137,140754603188397),(1138,824256599484973119),(1143,1153060608935755924),(1145,1116972980930379896),(1146,15436030054),(1147,4612172457767900258321),(1149,36574359997418663529906208),(1162,1720444884563640379),(1169,15033376864),(1172,15301812324),(1174,13577312604388730732585),(1180,1441214007326769193),(1184,4686036011203080994878),(1186,2150079032935904588249800676261892),(1193,1441184869798633501),(1194,139105000063037),(1199,8194385665763294277821554506432534),(1200,1720444882952806462),(1202,3383639),(1203,3383607),(1204,1860056471401062422),(1205,3416445),(1207,36574359943347429515198493),(1208,38387859407305049414828063),(1210,38387564200851427450871861),(1212,2056340),(1216,101167352012950),(1217,3383679),(1218,3137917),(1219,38388006981251043833643039),(1221,1000371008844342418965220769836),(1222,1387177408264028189),(1223,169330361147421),(1225,108203214782563847118823494),(1226,4686036011203483729982),(1227,3121473),(1228,14093884496544566927454),(1229,140204712927420),(1231,633902378027486230457500319903),(1232,17114833145),(1235,111225640025578959729721392),(1236,35062058781549237465686036),(1237,9445881521099398504638),(1238,9408668240540568117398),(1241,1720444885033271351),(1246,1679508),(1248,140753663434912),(1249,292188005484523999757662208041),(1250,1286291),(1253,1013418780964036744),(1255,36574359997423614150819857),(1257,1085494518889906311),(1258,13758939272),(1260,3416373),(1261,2056388),(1262,15369216147),(1263,13758603411),(1265,1148522920622260386),(1267,210560637861920),(1268,35061062616831362475524128),(1269,9335178524913900683425),(1271,38387748731338709361197088),(1272,36574286156374983437443101),(1274,138553766912117),(1275,3383655),(1277,950360688727212182),(1279,77078282337941328869294242),(1280,38388006967746290587664416),(1281,3210012724991399206944),(1283,1040432129908023431),(1284,309521886338902304169849552916),(1285,34155880916661280966967316),(1286,11843332145867213127700),(1290,3121463),(1294,38388006981251042155921440),(1295,1148550411634614491),(1297,31434358922440823179313160),(1301,1148550411634614448),(1302,1153061709319749794),(1303,140752589136017),(1306,11363716799950899028004),(1307,15385147574505182167100),(1311,1441221703438303264),(1314,1396185707164639270),(1317,89464348029142593159110694),(1318,8892267488467496304775),(1320,126035128867289459990233148),(1321,35061136435334504106983456),(1323,77380144857956366622785709),(1324,138551150108828),(1325,37783433390988081404280864),(1326,4612235516959112167456),(1327,132506252247176),(1329,140204713017569),(1333,175933739221024),(1340,13960249479),(1342,14093884496544566927422),(1346,1396185707164516383),(1347,1720444882952634419),(1352,125909249327237),(1354,9408965508355497320607),(1356,314470926191642825358326612016),(1357,114861087508177387602190381),(1358,137454121574547),(1360,1148548761762881695),(1361,1116968032187777040),(1362,8080520668986331078804),(1364,38387564200851427920756767),(1365,14020097521898996146268),(1366,37783101291044111051563044),(1367,2287643989510319243286),(1369,1148557009375469775),(1372,139650795937950),(1375,13171538285660035973180),(1377,896317493198864519),(1378,1720444884764835899),(1379,314470321470415540720478142508),(1381,123708212650120),(1382,1148557008704381135),(1383,287236245327382478658266857508),(1385,140752589529248),(1387,136905372737720),(1389,140752589152401),(1390,626450254497965287935378170004),(1394,77380587633869427754934432),(1396,8301827554674377605256),(1398,14093884496544902553647),(1399,1720444884831887391),(1400,210565000036383),(1402,1153045214563803169),(1405,314470925933343354736590716945),(1406,108203214782563847118823462),(1409,63477898356985088577031112086896042078),(1414,6936718953624775065733),(1415,1008926177124515936),(1416,846764701413154949),(1417,14020097521899197399100),(1418,132506252263560),(1419,6494006103054195196039),(1420,14093884498192089202719),(1421,1135033560404377661),(1424,15385147574504980783164),(1425,16711606441),(1426,1441220606745362485),(1428,40047212550011432054133008817648533536),(1429,945862058632498914051664822334),(1433,208915598762037),(1434,140752589668557),(1435,1466516),(1437,115758115495227372037423126),(1438,520010609877164609504321652122504716075044),(1439,13134545706772720951337),(1442,139104060145843),(1443,175925887311889),(1444,13208332683068297371689),(1445,1441214007192395808),(1448,108202698242201285109932073),(1449,886400735277397602011667947561),(1450,299617157098853683939135225864),(1452,1117018059497611305),(1457,38387453520386983515840553),(1459,7674638256169058181253),(1461,7637744768020833730696),(1464,9408663734191356371094),(1465,14020097521898996146236),(1467,14093884491596093440062),(1468,14093884496544902029359),(1471,136354877857879),(1473,1148557008301383839),(1474,1153054011731746992),(1476,9408924972110761820336),(1477,107598678076773038438522948),(1478,389329884951174371177438968872876080545810),(1479,1144046262788169905),(1480,1441221708136013856),(1482,1441220604194979871),(1483,10846928735012546469897),(1484,9150598493084864209016),(1486,1819524075560099884),(1487,1148522920622260345),(1488,554650940923858391541696167999),(1489,1819512527466668073),(1491,119860593524822),(1495,49187399129987718660769329979488239625),(1498,132504439890055),(1501,38388006981251042021662752),(1502,9445881514501657575622),(1503,572025877991751711),(1505,130857387548838),(1506,132506654990502),(1507,1720444884832075831),(1508,17114800369),(1510,1391629878520086536),(1511,1148554809277931677),(1513,72846082454832482526281868),(1514,31132127499066211769253910),(1515,113949707990238812917112852),(1520,14093884498194169970782),(1521,1144046262788145329),(1522,1153061709319905485),(1523,72845455265533977341075596),(1525,16644489335),(1528,52896666541324006669254792),(1532,14130714927699797540944),(1533,140754468503740),(1535,1035925232349929606),(1536,1153054011597529264),(1537,2576145827361938065879353392439327),(1538,107598678099293235598630948),(1540,563012082606710825),(1541,1441182120549810207),(1542,123155772080161),(1544,140753663434974),(1545,1286277),(1546,139104395993310),(1548,123709957578897),(1549,123709957595281),(1550,13577312602188096593959),(1551,132506655146191),(1553,68009715161149554038136982),(1554,122113314206249756794478624),(1556,16712081633),(1558,14093884491596093415511),(1559,59488916131983744046680402108340305926),(1561,1143976435209003075),(1562,991299),(1564,11363757332347545362452),(1565,9445746389465640984721),(1567,2474746160557239841457292339200020),(1568,16980582625),(1570,35665599345142918205931542),(1571,628949710696143916159818317878),(1580,175926021685277),(1581,175930249560093),(1583,175925887426591),(1586,123708950970527),(1587,1441221703773904944),(1588,1148541614736162970),(1591,1876131),(1592,1396180210076278806),(1595,1396185709312139317),(1597,1859789),(1599,8523251546600273862791),(1601,3969690555134157295794631275832246199942234148),(1602,309521584181342487388310724637),(1604,2576128491667288936085707345477676),(1608,124826276857168574034927678),(1613,77078245444448234050519202),(1614,1400652473152299037),(1615,35665525535645875176710166),(1617,13577312605488510992429),(1618,140204713058509),(1620,11437445230550092947487),(1621,38388006967746293205024816),(1623,309519165997544756919495245870),(1624,4686017994055792066591),(1625,175930383663135),(1629,277330607474187983474303238160),(1630,2150190453584401461496005454520324),(1631,175928370511920),(1632,1693419988264484965),(1636,440756830163169145189180882972),(1637,1148550411231420561),(1639,14020088513050675290157),(1641,945862663279831104665993199710),(1642,14020088509751603200059),(1643,11363649242107258052628),(1644,1387164214124453908),(1645,1013430326641557663),(1646,1711436585663037499),(1647,262474118076966323544475885574),(1648,1139543212715417788),(1649,1387137825308483604),(1651,1013423726350557329),(1653,1035923583082487951),(1654,104465954168995),(1655,10921089541962830520358),(1657,7010591510957521100935),(1658,1819512527802261548),(1661,4686022494353931821085),(1667,107598678076772488547999780),(1669,1819512527668027438),(1673,107598678058758090038738980),(1675,1085469776657326242),(1677,860288145685758111),(1678,59488916131983744046693912907222417414),(1679,981897982155915292),(1680,1387164214124494893),(1681,1441214007326769199),(1683,8264965591174996852832),(1687,115464222261428491102158895),(1688,13577375657532561621039),(1689,860288146021327007),(1690,9150409306713055330424),(1692,14093884491596093382687),(1694,9150598490336890331256),(1695,9150598493085333971064),(1696,10604380193),(1698,13245334266954702577686),(1700,108203030288100962167349295),(1701,172884213794315999365151217887529065201710),(1702,1000293939306801620494789812256),(1704,13577312604388730724400),(1705,1335417),(1706,314471832996706020120186093616),(1707,7748766872050815134043690043424806),(1708,9408956494009484279928),(1710,126456991645830),(1711,74959267587872811111186552),(1712,1117018063188598870),(1713,2576128481994812368921111155761158),(1716,2576175536713622981926657091674158),(1717,8523220018653901873302),(1719,126456051982423),(1720,269902968640626434001976442908),(1723,9445872513895646904477),(1725,2150170653798176453410861072367660),(1727,314471832295522556093642571796),(1728,1117019159478968419),(1729,4685896366076239069216),(1732,76473819441644813566705826),(1733,279807698323486957053413761044),(1734,4612194984565083021341),(1735,2535563673064669834444415701450756),(1736,140752589545631),(1737,262463237855265752722788368388),(1740,15385120549605124513812),(1741,9445872513900076630225),(1744,1139548711078707320),(1746,38387674687635794682052628),(1747,114360417583239),(1748,13872514559911377379369),(1749,911231467998003576728762228781),(1750,20771337599841348607198328976205774877),(1751,124809201172684),(1752,140754468757692),(1754,1116971880478482441),(1755,17046683745),(1756,6247244631740855176926266120110086),(1757,67128589940392044460472240269846380564),(1759,1859780),(1762,15369273492),(1764,572025875844210717),(1765,1441185968370737169),(1768,38388006981251042021474335),(1769,38388006981251040142417949),(1770,4686036006804967432262),(1777,107598678099293235598630980),(1780,1135039062862299284),(1781,4686036011203080978492),(1785,35061136435335603819905044),(1786,51344007512732112081928407584877281324),(1787,85767678763029),(1789,1441221707330674705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737666 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdce5b989850b39 0x27dc4c184c114f9 0x36a402d43958b56 0x14ec14d804a8787) (w 0x18ac64243db8a7a 0xb0c0728698888f 0x114e6cc87488897 0x282a1cac3950e1d)) (q (w 0xb54148445f81ba 0x118e5fc869085ab 0x7b2115c22b03d9 0x92e1a2822b0496) (w 0xd9451f801b0201 0x1d841ef81e70ea2 0x14742a982d30e3e 0xd541a383531a16))) (q (q (w 0x208c0ab81f311fe 0x240c33a82c30712 0xc448085ab11b2 0x29c47e81970496) (w 0x7b44d0890d0456 0x231200dc45b120e 0x6e0f6801b1646 0x19fa080cb3b0d25)) (q (w 0x7b665281579116 0x7e468b8d2106d1 0x11c2d4827f170a 0x27645628a870d2a) (w 0x15546b0898312d2 0x360c3a387490ac6 0x240c1a283b311f6 0xe2435e864b10d2)))) (q (q (q (w 0x23d2023c8ff0c5a 0xf345d38431183e 0x1a145fd85770cd2 0x135c0238ce11b62) (w 0x27041ac8c1102fe 0x192c5f586bd11fe 0x141446281ed121a 0x7b60f48aae808f)) (q (w 0x1d243028613146d 0x249a0f9c3b3188a 0x8dc02d422b83c6 0x92e32e872a846f) (w 0x5ec0bb80971abd 0xc9e220832685a7 0xd963098a87178e 0x2d521b4c41d0795))) (q (q (w 0x18bc0df8a4b0086 0xf2e5d78b548087 0x2fac1efc0311201 0xd9a26ec2ff0c8e) (w 0xb3c676831303fa 0x296418a4509863a 0x169a18ac2cf082e 0x11cc10e450b88fa)) (q (w 0x326a0d9c1b3017e 0x237c1208289097e 0x11f404a815d028e 0x2d622a800f016a) (w 0x115c64d866d0025 0x237c3ab82bb0512 0x2d405c8085010e 0x33aa05ac4550366))))) (q (q (q (q (w 0xe8c0bd86d5013a 0xe4440c8cc909f2 0x1a2c0bf82cf05fe 0x2ba205cc18d030e) (w 0xa9438c822300c6 0x18ac326884d0faa 0x1b6c35488510d6e 0x13d4285885e828f)) (q (w 0x157431c814709e2 0xa341478493109e 0x79c1098bff0742 0xb3c42c884b00b6) (w 0xe840bf8094828f 0x61c41c89e3010a 0x5fc0a3831b1a82 0xb3c05c88591a82))) (q (q (w 0x21404a4147830e 0x20e404ac9e30742 0x2d20aec2cf10b2 0xc6c2fb805100ae) (w 0x350441c814702ba 0x61c0bf82cf10b2 0x3a442140578172 0x168438a820309fa)) (q (w 0x1b544d68981062e 0xb3c05c8057063a 0x248c48c4057830e 0x211c1d184930173) (w 0x15e0c3819700ae 0x84c04e8079016d 0x349c040810f17fe 0x51e18f80b8816f)))) (q (q (q (w 0xe8c16780b70626 0xc742848526816f 0x211c69383a3016e 0x10aa05bc8291016) (w 0x320aec7c91996 0x1adc2e2856d0662 0x11ac288417b89f2 0x4340ae817b0526)) (q (w 0x15c05b84f9021e 0x6540cb8187031a 0x1c5a0aec3a302fe 0xe74634885f09ea) (w 0x210c08880d301aa 0x13c05a40098012 0x20e4004805500ba 0x180c0fe82d88013))) (q (q (w 0xb3c004831d08aa 0x2dc0ae8d411072 0x65c0c3818d00ae 0x1b82004c17f032a) (w 0x2dc00488270ca2 0x65c0c3818d00ae 0x17c2004c17f032a 0x5042d48a950c3e)) (q (w 0x18ec1e187d30f7a 0x20ac4198827105e 0x10ac065818d1062 0x13e40bc82cf18fe) (w 0x1e1c02d80311706 0x10ac60980090746 0xe8c63f810d02f2 0x15600482cf09f2)))))) (q (q (q (q (q (w 0x213c02bc4af1089 0x2401880b5830e 0x6341a0405580aa 0x65c0c38846816f) (w 0xc40cb80b881a7 0x303202ac00900aa 0x12bc41340d5832e 0x2401888310283)) (q (w 0x764215415d831a 0x1b241b385e7026a 0x13e40d8817902ee 0xe8c63f8d6b16e2) (w 0x4ec4214177859e 0x59404282510312 0x82c2f3836702be 0x59209dc839041e))) (q (q (w 0xc6a0bcc08508aa 0x3504167813b012a 0x5fc02a81771072 0x28ba04ac009030e) (w 0x5dc6a080950d6e 0x5740bf800900aa 0x56c0c487c4812b 0x6540cb880b010a)) (q (w 0x2dc40d882d106ce 0x34c1d18c7f1ad6 0x5fc167815d012a 0x15a004c00900aa) (w 0x1441594055830e 0x152408782dc80af 0xb3c22a879b05f2 0x202a02ac0550292)))) (q (q (q (w 0xcfc58b4095832e 0xd9c04287c505b6 0x346c1cc80ef01d2 0x124c1d483170b46) (w 0x65c167886d1232 0x34c02a800902fe 0xc4a09dc195012a 0x346c1b3802f17e2)) (q (w 0x15ac17b82f90102 0x65c4368d2701de 0x34c0ca80950276 0xaa069c17f059e) (w 0x10aa015c09d0902 0xa140158d3515ae 0xe7c189810d021e 0xb3c301413b859e))) (q (q (w 0x34456b888082b7 0x213a068c13b02b6 0x34432a813b830e 0x34602a817f01a6) (w 0x79c3ec8ad71021 0x7c68d83450626 0x15a427e8417101a 0x203c00580ef0b82)) (q (w 0x43c08680310f92 0x6546a08813102e 0x15400482cf01a2 0x11541d4405581a6) (w 0x20c202ac0550012 0xcfc29740d1831a 0x13dc68f8089017a 0x43c007814502ea))))) (q (q (q (q (w 0x25c1cc80111a36 0x98c0288316801f 0x1c167800f0822 0x2f2007c097021e) (w 0x1204007826104da 0x5fc0c68391012e 0x2dc0088d1b01aa 0x2dc087852300aa)) (q (w 0x6340a0400f80aa 0x20ba069c0550113 0x20c01680c1090a 0x346c37b8287116e) (w 0xc541a28a5906fa 0x20b440d82cf082e 0x168c109408380b6 0x7a086c2cf062e))) (q (q (w 0x43400c80310106 0x20d432980a70062 0x34c068818d0722 0x15405b80d5001e) (w 0x342007c00902fe 0x66007831f0112 0x1f1a02ac5950491 0xb3c02a845503b6)) (q (w 0x166434340558032 0x308c10482910c42 0xdc422a8aa515ba 0x20e3e38d1b021e) (w 0x17b40af80350b9d 0x20c1b885e70fee 0xd435e80e2806b 0xc7c18e817f00aa)))) (q (q (q (w 0x220201ac019001e 0xc7c01a80559aa6 0xdb40c44035801e 0x23ca041c2d30916) (w 0x2f9c1b3818900ae 0xc6c0418d3f010e 0x58202bc485059e 0xd9c04283d502e2)) (q (w 0x20e242839f1a36 0x20c0c48d3500ad 0x2f4c0438d3e80af 0x12141b38155013a) (w 0x4d4074815e8113 0x20c0448057014f 0x11540af40579026 0x43c04f80128107))) (q (q (w 0xf141e4849c8113 0x11540b280870112 0x29c0c480830272 0x20c0bc8d1a8107) (w 0x5c1e486288107 0x21c0098daf0672 0x2f4c01584f709e6 0x346c1588155013a)) (q (w 0x1214167836d06ce 0x5fc00c80350106 0x12bc404402b8012 0xc7c0bf80570056) (w 0x1540ca8019001e 0xb52015c00f063e 0x640bf8c3b0d06 0xd401580090d82))))))) (q (q (q (q (q (q (w 0x26f202ac00f063e 0x144c279829108aa 0x203c065880c80af 0x640bf80568107) (w 0x2401580350d82 0x20a00cc00f063e 0x12cc49685ab0af2 0x1ef400c84f715ea)) (q (w 0x18ac31b864d0fa6 0x204440b88150aca 0xac36080551026 0x16c18f8009006a) (w 0x260ca800f063a 0x65c0048147001d 0x26007831f016a 0x211a007cb2300b5))) (q (q (w 0x213c18f8653095a 0x664288845095e 0x1c6a015c4af1189 0x12b43e240358836) (w 0x15e32484dc80ab 0x252041c47f08d5 0x190c0334089832a 0x2562a985ac80cf)) (q (w 0x339a04ec19b0669 0x18fc10b409f833e 0x2d62828de8814f 0x10c205bc631199d) (w 0x156c2d740cb8c72 0x3a631e822681a7 0x3512086c1871815 0xef430d41358c86)))) (q (q (q (w 0x51631b88b48273 0x2ca0a3c6370f9d 0x31bc1f640b38342 0x56e31a81a482ab) (w 0x1fa20aec2790419 0x196c697415f86ae 0x5c631f88a882c3 0x15020bac6010479)) (q (w 0x18cc5eb41778982 0x33624780cc82f3 0x300a0bdc2c312bd 0x18dc59441898b56) (w 0x6c615a805a834b 0x16a0d9c1cd00b5 0xae402d41cd8642 0x76e157805a83b3))) (q (q (w 0x16a105c2ad00b5 0x1dc02d407d80fa 0x1c6038805a80ef 0x16a03ac07500b5) (w 0xc7402d41d383a6 0x7f60fe805a841b 0x16a0ffc1ff00b5 0x81402d4207840e)) (q (w 0x75e0eb805a840b 0x16a03dc07b00b5 0x80c02d4213845e 0x33e067805a8407) (w 0x16a10bc23300b5 0x8e402d421d8462 0x16e11a805a844f 0x77a0f0c21503c1))))) (q (q (q (q (w 0x85415e41df842a 0x8c610a832a845f 0x139a10ac215061d 0x18c409f42338c7e) (w 0x8d62b38586827f 0x14c429a826b03bd 0x1f341ab830883bf 0x30a447942399982)) (q (w 0x1543ca842b095e 0x33c32a40558f2a 0x9265bc8cba847b 0xc04164827f06c9) (w 0xe245e380b7060a 0x12bc48542618cb6 0x6c40ed825084c7 0x1fcc3d4817084d7))) (q (q (w 0x9e65068c2484db 0xa164a68357078d 0xa261c486430609 0x136060804d0179) (w 0x2f62b181c10505 0xa0e07082c705d1 0x11544de86ef161d 0x8e62b18238851b)) (q (w 0x245a147c3871be5 0xfec5ea42939792 0x72c08d81230e0a 0x7bc1fb82230042) (w 0x177a08dc2a50ab6 0x4bc06441239342 0x1cd40e2878f0df2 0xccc32e838519ea)))) (q (q (q (w 0x26a40b98aad0e76 0x57c1f582c30076 0x73446386b306ae 0x23742bc8c090caa) (w 0x245c01889111226 0x1f0a064c6331792 0xf5c53c812f9b7e 0x3ac02a80c9121e)) (q (w 0x52406e845501e2 0x3c633a89191792 0x11640f78cef0805 0xc7c152892d118e) (w 0x72e0188911019e 0xecc3658cf5118d 0x384073811f039a 0x32460486b306ae))) (q (q (w 0x237401f83ef0396 0x1d442a981491226 0x1e643dc879f0e32 0x195424f83cd1bc6) (w 0xc448886ef161e 0x18c45e489170af2 0x19d44de80b5121e 0x23f448c812301e2)) (q (w 0x2f2448b82451246 0x153a05ac9231232 0x2a42064c3f1040e 0x1d22078c51f03ae) (w 0xf5c0c68b4b0cbe 0x2f2448b8c09121e 0x4ca091c36101ca 0x74175814f098a)))))) (q (q (q (q (q (w 0x7d403780010042 0x1d241838125092a 0x1be44b386f10dae 0x1cb439a89d90dbe) (w 0xb0c0b9837f04f2 0x231c1f58a03020a 0x48c32a81cd031a 0x191448983610c66)) (q (w 0x2f2448b80311222 0x1f74487400181ca 0x44d0891a803b 0x6ec196400191fa) (w 0x1e046c68cd50cba 0x156c318857911b6 0x1ef43a4896b054a 0xd740c68b4b0e9a))) (q (q (w 0x46c2c0892c8043 0x14cc0ee88c708b2 0x1ef4010890f07ae 0x2d2c3a5874d0e26) (w 0x21b446e818d06ba 0x44d0891b1226 0x245c2ad80b51052 0x246401889111792)) (q (w 0x411e88fd095e 0x20a447e84af1232 0x260c1304001816a 0x1f343e5874312d6) (w 0x32443a340b58faa 0x21cc11e411b876e 0xc448889170712 0x231c0828001123a)))) (q (q (q (w 0x1b0c32b41238a66 0x1112099c0cf0e5e 0x4cc2ad81ef0982 0x16ac09a812301aa) (w 0x2444000891d122e 0x14cc46381050062 0x202c0c888288247 0x100c2368483051a)) (q (w 0x1e9c3a38b5107c2 0x155c180873f12ce 0x448e838903de 0x147429988c7020a) (w 0x23f40918505121e 0x48e11e80311222 0x243c32785050d85 0x2e609180b88267))) (q (q (w 0x32f2091c9e70d21 0xb8c2b980b701ce 0x1e7c3ce87370fc6 0xf341f08b3f0a7e) (w 0x202c24184050806 0xc243a487a3168e 0xd5c28e81bf0aae 0x141448d890f0cb6)) (q (w 0x2e448988dd08b6 0x2444000891d0c82 0x12bc48c800f0062 0xd14669414f91fa) (w 0x1c4438783091306 0xf3c090860a8323 0x6440e08225197a 0x15ec3628c890eaa))))) (q (q (q (q (w 0x246c56781eb0aee 0x6fc0ad87a10ce6 0x244c46e86351812 0x24742d586410172) (w 0x245c2ad82a50002 0xc4488800f029e 0x48647e84af1232 0x53e24b862303bd)) (q (w 0x243c1eb8d5d000e 0xc405c800f0242 0x48647e84af1232 0xfbc4058479161d) (w 0x100420286fb1bf6 0x14141eb89171aba 0x1d1c25789190062 0x4844638c7712ce))) (q (q (w 0x2e447e8001123a 0x2ec13481e48323 0x76402c805f00b6 0x1660038483176a) (w 0x1904191845b1235 0x243c4ba8917020a 0x247409088c70322 0x246401889110002)) (q (w 0x17e05c88fd095e 0x1645b389c50f89 0x22406a848303b2 0x9c48b805f02fe) (w 0xe240c8890f12ea 0xc44888121118e 0x247447e84af1232 0x311202cc0b90002)))) (q (q (q (w 0xb0c1c483d30232 0x156c1ca822280bf 0x129c09240b9854a 0x27dc376851b0a76) (w 0x1d1c3a583d703be 0x3943ee83b9121e 0x18c41480d506aa 0x16ac152864100b2)) (q (w 0x24442ad8001123a 0x23f425789190062 0x12cc22c88608243 0x1d3418487bd121e) (w 0x24742d58b470e92 0xc4488855b0002 0x64647e84af1232 0x7ac0df84610b15))) (q (q (w 0x5dc11285dd0966 0x27dc4c187130f7a 0xa943a3874b0e9a 0x243a0bbc55b0b56) (w 0x15dc06e83d71b16 0x189c3438499092e 0xedc1be8ba10c42 0xd141a9834702ee)) (q (w 0x22419e88470322 0x14c02880731016 0x4844e28055009e 0x16ac152805900c6) (w 0x247448d845b122e 0x246401889110002 0x20a2028c8fd095e 0xb46098dc5003a)))))))) (q (q (q (q (q (q (q (w 0x116c48b8051005e 0x23f4257891900b2 0x141448b401d9236 0x7bc01380b9121e) (w 0x247400e88c70712 0x244402c80630002 0x23f425789190062 0x4941f38266803b)) (q (w 0x3545a885b718b2 0x14742ab8b631052 0x141435c890f01c6 0x245c3d386f10e8e) (w 0x2e439f874112ce 0xe2408281ef0602 0x246c00e8533118e 0x448e891311ba))) (q (q (w 0xc4488805900c6 0x7647e84af1232 0x128c28e85570a7d 0x1fd428289b3121e) (w 0x1cfc3a189170f4e 0x4140f783010172 0x190402c80630712 0xc44888001123a)) (q (w 0x7447e84af1232 0x2e8406a83b2804f 0x1e43e282d701b6 0x88440581e700e6) (w 0xc243a48711168e 0x1640318557037e 0x2efc42380311222 0x9c463853306ae)))) (q (q (q (w 0x7447e84af1232 0x19d40998001123a 0x42578919003a 0x1f402c401d91fa) (w 0x13443e84027803a 0x1ec3e289c51052 0xe24044810500ea 0x247447e864100b2)) (q (w 0x6013801d0002 0x23f4257800f1231 0x600088c7003a 0x1e4200ec5ab039d) (w 0xa1c10b4027869e 0x6f41ba402d8626 0x304c02a402f80d6 0xf5c0a74051812e))) (q (q (w 0x2f841408d7a80a7 0x147456386911326 0x14a202cc65b0c7e 0x2afc31985850386) (w 0x1ae319835f0b0a 0x165c13984290bf1 0x2e2413289fe8113 0x4c00680548173)) (q (w 0x165c2fc400d802e 0x3dc59b401388f6 0x13dc006401785ae 0x6ec16540d58d06) (w 0x13d4278800c81ef 0x14ba090cad30a26 0x4ce106836f0366 0xa420a7cbe50019))))) (q (q (q (q (w 0x13405f80870136 0x11f42398290809b 0x6743fc404d809a 0x199c30c409b8342) (w 0xc44143821c82ef 0x18e431e88ca8323 0x6f641e89068377 0x182444581b10025)) (q (w 0x8142a5861d0d46 0x16a009c6b70b7e 0x2acc0a741c3840e 0x9ac52b414f8d6e) (w 0x13e4550899f177a 0x72e35b8a1f0b7e 0x119a0e6c59914c5 0x2c3417d41cf9aa2))) (q (q (w 0x1ac40bb40ef81de 0x20c445851682ef 0x75e358887115a6 0x26aa0efc2a50219) (w 0x11fc35b85bf0172 0x7d603980548173 0x1c603880770855 0x54005801100a9)) (q (w 0x2940748d928017 0x19c31e862f0712 0xb1422740118e86 0x126024810a802b) (w 0xa3c07e85ff193d 0x19e07283550586 0x1de49885530455 0x2c92052c0fd07f1)))) (q (q (q (w 0x39c26c410b890e 0x190c1e983230216 0x65c31983570712 0x85e06d80548217) (w 0xdfc1508025119d 0xee433b8a3502e6 0x1d443a18737164a 0x96161863306ae)) (q (w 0x5ce16186470149 0x2662110c1ef1489 0xeca115c08b05da 0x20402a42618f5e) (w 0x1c40d08b6b009a 0x304043800c809b 0x1c40d08d3d009a 0x25343198284809b))) (q (q (w 0x20655c873c80e3 0xe3c2c985ff13dd 0x30621d8498810f 0x99631f85ab08c5) (w 0x1620dcc35f0371 0x1bf202cc9f71306 0x35243eb426789d6 0x18cc5dd426b8c8e)) (q (w 0x2f3461c427986ae 0x942140c36101ca 0x2c4f142518016 0xa1e005857c850b) (w 0x2192146c00b0b19 0x2c30142ad8016 0xad60058d1a855f 0x362215cc00b0b85)))))) (q (q (q (q (q (w 0x2c08342bb8016 0x8fe005823e820f 0x35da15ec00b0e71 0x2c19d42cb8016) (w 0xb4e005879685a3 0x28b216ac00b0b8d 0x2c0ea42d78016 0xb66005836a83ab)) (q (w 0xd0a066c00b0199 0x2c0ee42db8016 0xb7600585f483bb 0xb20c8c00b0321) (w 0x2c009402d8016 0x72e00581ca8027 0x612005c00b0171 0x1f456540b980da))) (q (q (w 0x2632174c3cd030b 0x6140d142eb8ff6 0x108c20f85da85db 0x176a183c4d30f0a) (w 0x1332187c41f0836 0x108c18743118e42 0x12d426d8310861f 0xd540728dba862b)) (q (w 0xc1c39583110326 0x1dc20c9c635061e 0x654233814b0ece 0x140460e8cbf0762) (w 0x2bf426f838d0536 0x1d9408b87bd058a 0x1fbc3f883e70ea2 0x30b40d587f50fda)))) (q (q (q (w 0x6d40c98661096e 0x1474187815b062a 0x13320a5c5ab0c6a 0x1fc44c584ad0ede) (w 0x13940d587a70cc6 0xc1e20583e3012a 0x1e6445980230449 0x1fd43f681f10e32)) (q (w 0x6fc3308c2d0f42 0xc540a58193054a 0x14740ad830f060e 0x16ac0f189270c6a) (w 0x2534020893100ee 0x24243a9893b11e2 0x2b6c48c4023929e 0xde4409814b895a))) (q (q (w 0x249c5b987e70ea2 0xd5c5df884f03c6 0x19d43608909129e 0x213a011c9470046) (w 0x136c27489191836 0x167c041419389ae 0x2464427819d0a22 0x89626b84db09d2)) (q (w 0x654154846107b9 0xc3e69f867c860f 0x1eec34b81bf1ac5 0x18d40ca82a9159e) (w 0xc462d5815b0a3a 0x62419e86150315 0xc3c427813b071e 0xc5618888130902))))) (q (q (q (q (w 0x3445ce82a90235 0x64c112872b1026 0x249c49d88f109ca 0x25437e419383c6) (w 0x1d1c1c6838313ee 0xc760ca837915f6 0x45c0fb83e710fd 0x2a643f782a50536)) (q (w 0x2e742338b770316 0x1c74395870d0ee2 0xb9a0fbc5ab0ed2 0x184439b84ab0232) (w 0x6ac3d5877b0c26 0x7dc1f1809504da 0x24ec4788193063a 0x56c31a80770ea6))) (q (q (w 0x253c4ba84ad0b56 0x10449881e3124e 0x2bc469c40959212 0x204c240830f109e) (w 0x25420c857b060e 0x253c02089310b56 0x12b400081e3124e 0x10cc6d040959212)) (q (w 0x35342bb872b12aa 0x24ec47881950622 0xd1c0f189270ea6 0x253c1aa8831044a) (w 0x27418741199212 0x12041f18aa9109e 0x23c408c881303ee 0x78c493815b1276)))) (q (q (q (w 0xd5441882250b56 0x46601f8909129e 0x46420c857b0629 0x20c41128245007e) (w 0x404a834706aa 0x249c0ad84ad12ea 0x1d4c49d88f103c6 0x10449885ab00ee)) (q (w 0x253c4a38909129a 0x137c1c68d22812b 0x276c4aa41198d02 0x30146898577079a) (w 0xf9c162811905be 0x56c0d58afd0eca 0x78c49386350a3a 0x1fbc3a88799022e))) (q (q (w 0x30b40da87f50fda 0x102433084e10912 0x24c403b85ab012a 0x251c49d894d0082) (w 0x2564848753129e 0x242208bc0290271 0x1d441bc88130296 0x1b044c387e7109e)) (q (w 0x19d431983571626 0x24244a78023012a 0x20c4004023928e 0x204c60c8830812b) (w 0x15e401d83ad04ee 0x78c050892701ba 0xd5c1f5884f09f2 0x4da01dc94d0c66))))))) (q (q (q (q (q (q (w 0xd141f5884f05a2 0x242433386b11336 0x251c48488d30076 0xee36789190046) (w 0x734572815911dd 0xb5c1428d5904aa 0x199c358899b11c6 0x1b3c48c89090082)) (q (w 0x204a08cc0230076 0x251c14a82a9009a 0x52e36c83b8809b 0xc6a0adc4f90cf9) (w 0x100c02d81110072 0x1ba01cc20510d6 0x2ab429f81c507ce 0x24c45bf80770a3a))) (q (q (w 0x1b743868b970072 0xe2c14a82a10e3e 0xecc1dc812506fa 0x213c09d80ff172a) (w 0x1bac3d1848102b6 0x57c4098aa30e92 0x3746048579075a 0xd5c0f180a1124e)) (q (w 0xbfc08c894d0c66 0x251c484893b0076 0x8e36789190046 0x2c4c0b084fb1b59) (w 0x25ac1ab84e109ca 0x1bc43a786e91306 0x183431980e5004e 0x9e37589d9131a)))) (q (q (q (w 0x132c3f286d702a5 0xd5c27084e50ed2 0x2c4c6b886788073 0x1fc01c403b8cb6) (w 0x204a01cc6c7081a 0x81415c406f861e 0x13841d3803880ff 0x274c6c0403989ca)) (q (w 0x30c16388f3187e 0x30e07283550046 0x172c03280690071 0x30c03780e5004e) (w 0xf5c1e883d9124e 0x213c32084a114be 0x196c319847f09d2 0x253401385cb00c6))) (q (q (w 0x135c26d8919182a 0x394478893b0046 0x9e48480d11062 0x12b401cc67f1231) (w 0x8c4848027129e 0x11fc402402789ae 0x136c2748919109e 0x8c01384d71212)) (q (w 0x253c3678038804f 0x9e01184d7004e 0x253c42786350b25 0x14146ac8d3f124e) (w 0x9c0118c1506b2 0x246441880e506aa 0xf9425540398d9e 0x160c26281030dfa))))) (q (q (q (q (w 0x1d3c4c784fb1b72 0x27640af846912ca 0xd5437586e90de2 0x12e45f0406381ca) (w 0x1cdc4c187490fce 0x246423f872d13b2 0x24243a980230d9e 0xe44a6894f0cb6)) (q (w 0x1512037c0271062 0x11415584ab0eea 0x40c393812500ca 0x336466b8db90d8a) (w 0xe0c031806f131e 0x253c3a98d7f071a 0x9c2e9893b11e2 0x20c4072835501a2))) (q (q (w 0x249c01c894d0c66 0xe601189090a0a 0x335c39a86f10da1 0x68c1e880ff030a) (w 0x304427c8d59109e 0x249c01c86b70242 0x1b3c48c847f0a0a 0x242441880d101ca)) (q (w 0x16dc14c40398046 0x1b1c365871f173a 0x22cc092804580d2 0x2bbc3fa87ed0de6) (w 0xd4c1a386850cb2 0xfc07f8593068a 0x204c6a0894f109e 0x28bc6ac851500aa)))) (q (q (q (w 0x1af41ac8c13138a 0x1b3c48c847f182a 0x141449386350a3a 0x2534020893116fe) (w 0x8c484893b11e2 0x11da031c039004e 0x336c4798d3f07a2 0x234c60980db0a22)) (q (w 0x11fc1ab863307a6 0x1c40ce894f0046 0xe40318675004e 0x85a034c6cf1232) (w 0x1e0c4de406f9826 0x654409830f013a 0xe4013807100d2 0x246423f80630cea))) (q (q (w 0x1e0a031c0230d9e 0x35641e889bd14f2 0x246423f80630cfe 0x18e01c80230d9e) (w 0x2e72034c3ef0145 0x112038c3b3053e 0x198c5c6404580ca 0x1d1c13086ff0cc2)) (q (w 0x1bd403880ff071e 0x1b2c4278813068a 0x34fc51786850d8e 0xab460a86bd007e) (w 0x524484893b11e2 0x1442032c979137a 0x2532038c19d1a7e 0x213c09d80650bca)))))) (q (q (q (q (q (w 0x246423f89bd00e2 0x24244a787530d9e 0x37401c80270046 0x9e03180e101ce) (w 0x26f401ccd590cfd 0x9c367891900cb 0x8e011806301ba 0x9e2018b8f044d)) (q (w 0x1364e286ef0099 0x18e5b98a150511 0x31a038c5c91785 0x1fac24d40a38306) (w 0x14c410986231aba 0x19541eb82150a6e 0xbac2bb857911fe 0x242c01888c50586))) (q (q (w 0x3a061c0230036 0x8c00d890b01e6 0x63c1b084c90186 0x241c6fb801b1216) (w 0x2c0a061c4ad0046 0x209a063c9f71306 0x30e00080c3095a 0x27dc4c18c8902e1)) (q (w 0x29743a385810afe 0xe0c32d82a51696 0x8a081c8b7071a 0x30c27f85df1882) (w 0xdc48641198046 0x24d201bcdf7118a 0x24aa0a9c8cb1b92 0xa020b0c8c9018a)))) (q (q (q (w 0xdfc3a28943128a 0x63416180c5020a 0x741f381a682e3 0x5c446688d7188e) (w 0x1cec3d183b30a02 0xeb40af81c50e92 0x154c2bc8aad0d66 0x54c16d81610a3a)) (q (w 0x18cc33a80e5031a 0xdc6b780d906c2 0x8c0618031022a 0x37244a5401d8232) (w 0x30c00e88d1022a 0x8a00ec0230232 0x23fa00ec01d001e 0x54e604803785b6))) (q (q (w 0x302401882db123d 0x14ec6198cbc82e3 0x185c16383bf0a7e 0x25ac4c681b91666) (w 0x131426589f713b2 0xbc07987470e92 0xd84072818d0a8a 0x5c42ad8645054a)) (q (w 0x30c0118153022a 0x2b1a017c01d0232 0x131426587491722 0xd8c50483091bea) (w 0x24940df855719ae 0x18cc4a5865b05b6 0x23b4018892f06c2 0x4540c680e5126e))))) (q (q (q (q (w 0x46400e802f120e 0x20d200ec0c30046 0x3c08a8821018a 0x4640118031105a) (w 0xbe00e882f0186 0x46406182db0b49 0x7600e882f005e 0x200dc01b1215)) (q (w 0x12b400d402f895a 0x1012061c0010046 0x14a079c3d7025e 0x151c06140539826) (w 0x1d402a40c38046 0x2774079811980f6 0x34237842481e7 0x43c02a4153813a))) (q (q (w 0x104c6a48d8e82e3 0x1f9c66e8543038a 0x2ab4359879f0f56 0x9428e85530af2) (w 0x240c48088c511fe 0xd5c31980230062 0x3cc25680d9032e 0x19d400e8023001e)) (q (w 0x962c880010186 0x743b9805311fd 0x9425680c30cea 0x912012c5910002) (w 0x54e00e807d02a6 0x2cc4228d4102e5 0x31448686b5179e 0x9401180311202)))) (q (q (q (w 0x5ce0618357003a 0x60e1c683830095 0x18e48f80631269 0x5ec230845d0495) (w 0x654154814b14ba 0x336c0a9417b86ae 0x6740bd88170902 0x214c2a985790d66)) (q (w 0x18c06281611286 0x15c0b9810507d6 0xd5c06c80310586 0x3c33a80f3022a) (w 0x30c011801d004a 0x1f64359818280af 0x232446b8c470422 0xd5c02b88cb119a))) (q (q (w 0xc400780f3022a 0x940618675003a 0x260c61640578046 0xadc3a383e3195e) (w 0xa940ca83790206 0x22dc1c1838d0ab6 0x1dfc159406386ae 0x18c406848100e6)) (q (w 0xd5c10c8849033a 0x18e60488e11242 0x247c03181151255 0x15c0298c0911fe) (w 0x8c12280c30062 0x59a02bc01d004a 0x23444a581050712 0x1914319800f022a))))))))) (q (q (q (q (q (q (q (q (w 0x18e1ab8031125e 0x274062ccdb0019 0x204404d8c650902 0x26e5df8b47109a) (w 0x37440880ff0171 0x2f3c05080b3109a 0x15404d894b0d6a 0x1d2437589c51826)) (q (w 0x14c49285570612 0x24bc483835700c6 0x8c018802500ae 0x231200ec0c3003a) (w 0x131c13c400f801e 0x236400781970216 0x3e011801b1206 0x3c012cc2911f9))) (q (q (w 0x2432007c023003a 0x7400780539792 0x141447f400f8046 0x7d405f4057803a) (w 0x120c028819b16ce 0x6641dc8809052a 0x209c06d83090e92 0x15c0df8557082a)) (q (w 0xb8409888c5108a 0x3c0188901003a 0x8c00d819706ae 0x94011801d00a6) (w 0x32007c023003a 0x79402d40258b36 0x15412081db03fe 0x304c4e282cb0232)))) (q (q (q (w 0x11c400640518a0a 0x193c35f802e80a7 0x3e0078023003a 0x762828c29121d) (w 0x329455988710019 0xff453c83f48047 0x18e07481f880af 0x4204dc25704b9)) (q (w 0x1d0c007828b01f6 0x14ec025853c8023 0x2ce0fe8312813b 0x2e6007862f06ed) (w 0x184c30b8aed0139 0x42061c5ab0c72 0x96c05c40119006 0x18bc0a840b986be))) (q (q (w 0x72463340e9801e 0x3ce1a9800f0c5e 0x178a035c51d00d5 0xb9a07dc58b039e) (w 0x3c31782c5069a 0xe240318a448207 0x277402a4063801e 0x12c41b4410b81e2)) (q (w 0x32c42f0843706a2 0x34c42d9816f071a 0x4c614d800f0c5e 0x2024102807d00b5) (w 0xb8c14a81b7118a 0x1d441aa896f06f2 0x18bc32687d50e6e 0x35ac2e8405b801e))))) (q (q (q (q (w 0x43c06480690c4a 0x1bc10284d500ea 0x1a64138845118a 0x174c034818d00b5) (w 0x16e00786370d16 0x441384511011 0x16c658842d0552 0x16e00784b10c5e)) (q (w 0x1cdc3a180e900c6 0x18bc31b864d0faa 0xfc1564063801e 0x38408f823b0d96) (w 0x4c403180dd01ce 0x1f4c3a889830f7a 0x18dc32687d50f96 0x1012031c00f0c5e))) (q (q (w 0x20c24884bd0232 0x2b3409b88e30f12 0x199c53186b110e2 0x23d44858063121a) (w 0x3c2e984b10002 0x204060825e80c7 0x19a42cd89eb00a2 0x8145e2830d001a)) (q (w 0xd6402389c10a1e 0x1a2c483848d0d7a 0x14600784b10002 0x24344838013008d) (w 0x447a890b00a2 0x240c00780630962 0x147c26a810a80a3 0x1be258800e80c7)))) (q (q (q (w 0xfc40aa8b150379 0x304c4e280550232 0x21c44e88448103 0xd645e284d7001a) (w 0x241c10286bd1822 0x23fc02f855f118a 0x37dc16d8355031a 0x1bc47e80810282)) (q (w 0x144007862f0c6e 0x21e485890111b2 0x3c426a8a9d00a9 0x241c2af88ff0a3e) (w 0x386486866705ba 0xd144228df7051d 0x266c083808102fe 0x2314258800103ae))) (q (q (w 0x242c043890d01c2 0x18bc46c80511202 0xe9404a4051801e 0x3c2578050810f) (w 0x17c08f8da480a3 0x17e007863d0c5e 0x41c0bf80a51089 0xa8402f890d03ae)) (q (w 0x40238353120e 0xbfc161863d0962 0x3c47a804100a2 0x123435e802480bf) (w 0x12c40008359178a 0x5242af8036804b 0x94483806900b6 0x1044628205108a)))))) (q (q (q (q (q (w 0x3c25880010d16 0xb6c66c88fe804b 0x25c43a4808113b2 0x18bc012818710f2) (w 0x12c4000804106a6 0x163c1564025801e 0x231401280dd0932 0x12f417640258082)) (q (w 0x298c0eb810705b6 0x1de42588001047e 0x2314012890d050a 0x144129804100be) (w 0x3c131800f11ea 0x18bc39b8010804b 0xbfc06c82c3001e 0x1461c988fe8023))) (q (q (w 0x11c3ea81ad120d 0x240c31782ff0022 0x142008c00f0c6e 0x1c7c38683cb0086) (w 0x1ef40748ce30262 0x1f4c38c87371306 0xa9432687d50f96 0x240c46c862f0aca)) (q (w 0x1a6a021c00f0c6e 0x141435e88ff0ac6 0x3c31b8043120e 0x12f416c40438022) (w 0x91c55c8c1f0aa2 0x188c4fd87ad061a 0x127c4bc8c13041e 0x1df41568499137a)))) (q (q (q (w 0x231402180dd1bee 0x12c400082310022 0x104012864b0d16 0x23ba008c00f11ea) (w 0x241c1a288ff08be 0x2b344cd878902fe 0x21c40eb80230d62 0x4448684b10002)) (q (w 0x3c47a80250082 0x240a008c00f04c6 0xe346ab4023895e 0x157431c85b703d6) (w 0x1140248124804b 0x92404e86cd0d1a 0xb1c061815d173a 0x25bc1d986130c2e))) (q (q (w 0x13ec34c842d0206 0x3941aa818d0896 0x1f5439b86f30ea2 0x1f2c4c1890313ee) (w 0x3c31c862f0c9a 0x1a54307881e8083 0xe244818bc70402 0x30bc2da83e88087)) (q (w 0x1c2c3918761013a 0x1d7c3c540458dca 0x14ec21e850709da 0x1a54658860f0cc2) (w 0x16dc0ae838d0d22 0x19343e5898313ee 0x12600786390c5e 0xb92022ccd90089))))) (q (q (q (q (w 0x31dc0798043008e 0x1cdc3a1875105fe 0x1f2c4c189f70faa 0x3c31c862f0c9a) (w 0x1cdc07480448087 0x19343e589f70faa 0x147400786390c5e 0xc342268d1c808b)) (q (w 0x12644de870b0eba 0x23fc02280dd000a 0x46402a803f02aa 0x10441389c51826) (w 0x18bc32687cb13ee 0x248c02180230c72 0x1600784af001e 0x3c00284af0091))) (q (q (w 0x241a002c01100de 0x24a4020c4af0a0a 0x3c00285550ab2 0x30d400740058022) (w 0x269c20e80fa8087 0x157415285ab0116 0xeda020c9290082 0xa8c0928223015a)) (q (w 0x1db4020806d032a 0x1d4467180e90e46 0x1ef439b87190de6 0x260c01280230fa6) (w 0x88401587cb13ee 0x157432687d50e86 0xc9400786390c5e 0x2f2011c00f1252)))) (q (q (q (w 0x341c21086810b12 0x6fc59f86650506 0x1cdc38c80430046 0x943e687990faa) (w 0x19343e589f71306 0x3c31c862f0aba 0x10c32580050462 0x16007801100de)) (q (w 0x26f40ac873d04a9 0x20c287888b194a 0x21c435881d704de 0x12bc4868a631336) (w 0x1bc002800f1246 0x352002c0110a72 0x3a008c51315a6 0x2e2002c00504c6))) (q (q (w 0x1f344b587d50e6e 0xc34457800c8047 0x964de8c6512f2 0xae43a85831715) (w 0x3c2bc855f0289 0x960ce80248083 0x3a021c37d0015 0x17640914045895e)) (q (w 0x1dac1c789710baa 0x18dc1ab862f030e 0x37da024c65b001e 0x14606e8845004a) (w 0x127c41b824311fd 0x19d400789bd0efa 0x374022800506ae 0x138c275803a80b7))))))) (q (q (q (q (q (q (w 0x1d242b3826112d6 0x61c43c876b071e 0x18dc07283570c5e 0x55a02fc65b001e) (w 0x17c483890d137a 0x1446c805b00a2 0x406e804500de 0x236401d405b80de)) (q (w 0x159c27184eb12d6 0x21e43b585930e92 0xee1ab800f0c5e 0x1b0423f878d0189) (w 0x3ac0088c650232 0x209c4228025033a 0x17e34586750c96 0x8d201dc00f0076))) (q (q (w 0x25ac17188bd0a4a 0x54271898313b2 0x37443a387490846 0x1dac1c78593085a) (w 0x18dc1ab862f10f2 0x560c6865b001e 0x1262034c045006d 0x332040c9bd061a)) (q (w 0xdf40d2408b8c42 0x30403f808b0362 0x1fac102800d061a 0xec1ab818d0292) (w 0x14037804500b6 0x23940d2407f801e 0x1ec2f58247002e 0x1fc63d878d0a96)))) (q (q (q (w 0x11fc5e280810a1e 0x5240348041120e 0x544228901040a 0x18bc0c683d3118a) (w 0x16c01d88d906ae 0x114007800500de 0x91c00b831a80ff 0x341be878d00f6)) (q (w 0x18dc26b84f304c2 0x241c5e2807f001e 0x240410280690082 0xf4c46281490cb6) (w 0xd5c007862f031a 0x1bc01d8015108a 0x1402d804511b2 0x1f2c1c18058802b))) (q (q (w 0x23ec03584c50996 0x18bc2aa8deb0c9a 0x196c007863706ae 0x241c0bc81a8802f) (w 0x5c47f850507ae 0x240c46c8637002a 0x18bc037803b031a 0x114002805b001e)) (q (w 0x202200ac06f0002 0x157c1d6830b05d2 0xd5c007862f0af2 0x16c0028037002f) (w 0x11403788fd120e 0x211427c867f006f 0x5403788fd121a 0xf44445403b808a))))) (q (q (q (q (w 0x103c33f801300ae 0x272009c47f0a0a 0x4c01b40418c2e 0x243401d8067118a) (w 0x5447e80050cea 0x6340a4806f008a 0x18c00b88fe806f 0xa3c4628013120e)) (q (w 0x18bc0438845030e 0x19d4486800f06ae 0xb9c2eb8040802f 0xe0439b815f13ee) (w 0x1f343e580230536 0x193440388fb0faa 0x5c48088b90ab2 0xa3c4628013120e))) (q (q (w 0x24340438845030e 0x240c1ab86750c5e 0x23f401b8827001e 0x1bc022805b002a) (w 0x5fc0084013800a 0xa940248807108a 0x141448386c10aca 0x192c1ab823911fe)) (q (w 0x18dc34586750c5e 0x460098005001e 0x4400ac4b10001 0x32008c045001e) (w 0x13bc1d18b350b8a 0x243400bc6b709f2 0x24341dd88088047 0x8e447f403788fe)))) (q (q (q (w 0x192c0118beb0a0a 0x4c002800f108a 0x294a011c011120e 0x8e430688b90086) (w 0xd5c0c388ff037e 0x241c317890d0a0a 0x4c0028023001e 0x114c4b740238022)) (q (w 0xa944138545031a 0x18bc486808706ae 0x14400788450aca 0x4c0118011000a) (w 0x22e41c989e88023 0x302440388ff0c1a 0x18bc1ab8187054a 0x4c002800f0aca))) (q (q (w 0x3c00a80110046 0x152002c00f095e 0x46452f89d307b2 0x7644ef81a2801f) (w 0x3c207800d0242 0x287c35b81cb1456 0x1742a640118a0a 0x34cc1134013840e)) (q (w 0x1a1a011c319046e 0xbea01dc00506e2 0x11541b885e90c4e 0x25e401d4041800a) (w 0x23f428280328077 0xce00284af0962 0x78a021c0050479 0x115401d40338066)))))) (q (q (q (q (q (w 0x50c019403b800a 0x3104017801a808b 0x1ed2019c0450066 0x11540124045993a) (w 0x14422882711fa 0xf5c09781dc8093 0x141400280330cea 0x14600285e88067)) (q (w 0xe3c24982471089 0x24044868a0106fa 0x16600280090062 0x16e039807900a9) (w 0xbe202ec00505e9 0x1417b4063800a 0x1a600282fa80cf 0x1152035c00505f9))) (q (q (w 0x14076406f800a 0x1ee00282ee80f3 0xbc203fc00501e9 0x140e34081800a) (w 0x22e00282ce810f 0x14b204ac00505e5 0x1429740ad800a 0x2f600285488173)) (q (w 0x15aa060c0050985 0x142ba40c3800a 0x3360028286818b 0x173206ac0050519) (w 0x1433740e1800a 0x39e00282cc81cb 0xaba074c005080d 0x1420b40eb800a)))) (q (q (q (w 0x3c6002867081db 0x1ab2079c0050d39 0x1407140f5800a 0x3ee00283a881c7) (w 0x6ba081c0050e61 0x1415e410b800a 0x48e00282d2823f 0x1f42097c0050f8d)) (q (w 0x143f04131800a 0x50e0028650826f 0x1cba0a2c0050a65 0x143734149800a) (w 0x54e002831e82a3 0x4fa01ec0050079 0x14067413f800a 0x660028018819f))) (q (q (w 0x220aac00503a5 0x141064009800a 0x56600281b282af 0x3ba099c0050265) (w 0x140bb40ef800a 0x4260848b18800b 0x26541a5835b064d 0x251a0aec5b91282)) (q (w 0x1ef404d415f822a 0x29441182010e7e 0x2ddc30984eb0a06 0x61c1c4864314fa) (w 0x26e2d580fd026a 0x2422052c5df1299 0x12a40ef416187be 0x5be1528cb282cf))))) (q (q (q (q (w 0xe00180e70781 0x15408c80810385 0x2422073c1310932 0x3b402a4173802a) (w 0x1fc02a40ed826e 0x554031417780f2 0x334076417980fe 0xad418c81fd0406)) (q (w 0x3b60ab808b0266 0x15403f815500d5 0x80c0bb407f826e 0x91c05e8137862e) (w 0x5ca05ec08b02f2 0x7bc21341558086 0x3a40aa41738b56 0xc62000c0010066))) (q (q (w 0x5560ab81fd073e 0x5ee0ab820319e5 0x1a1c03a85ef044d 0x60e066812300fe) (w 0x7f410180cd00fd 0x19ac0c1418f82ae 0x4c408c418384a2 0x60e0c181db044e)) (q (w 0xec020859503c1 0x98201dc0331826 0x782020c6630692 0xbc00041938186) (w 0x23c13480688003 0x1bc028849f0c4e 0xcc4948926811f 0x22c09b80fa832b)))) (q (q (q (w 0x4de2658d4a81f7 0x920cbc03311fd 0x5c40aa402580de 0x22c0bc80eb01b6) (w 0x556257819681b7 0x249c00084ff0039 0x76019892502aa 0xae2aa862d0055)) (q (w 0x55600086bd0bf9 0x138c0ae802b0df9 0x26544a08b790882 0x260c3cc838f0ffa) (w 0x1f543a88b910f96 0x19343e6896b016e 0x7432d86370c5a 0xac164823282bb))) (q (q (w 0x5740b480b5060a 0x2dc3cc87d50e86 0xe2432d87cd12d6 0x19343e589831366) (w 0xae31b801d0c5a 0x5745bc80030e3d 0x1d440c38cb1172a 0x2dc3e589830faa)) (q (w 0x18b432687cd12d6 0xe00e865b0c6e 0xbfc00080471215 0x209c1148c58816b) (w 0x1f544228751004a 0x18dc000864d0056 0x240c46c801d0c5a 0x4c4007402b8712)))))))) (q (q (q (q (q (w 0x15542b18901016f 0x2d400e80010056 0x16a40db8b3c8057 0x30042fd80b90aee) (w 0x32c443c8295068a 0x423f86bd071e 0x1f343cc87d50ea2 0x18b432687cb1306)) (q (w 0xab205ac1570c6e 0xad40bd815d82ee 0x2d609980b5108a 0x5a600086bd01c5) (w 0x1a1403984bb0fbd 0xd640ae85951822 0xa541a2880902aa 0xe3c65888791b96))) (q (q (w 0x1d44000847f0d7a 0x18b432681690faa 0x14a0aac90b0c6e 0x211435e889d06b2) (w 0x242c46280b502aa 0xb5434240538002 0x55c10282bb0626 0x15542b188f50266)) (q (w 0x2314045847f00a6 0x74000890b0d7a 0x17c00040538056 0x4c40bd805480bf) (w 0xd7447d817906fa 0x18b431b815700be 0x211446280090116 0x2114012800080bf)))) (q (q (q (w 0xac02989030006 0x3402d878c816b 0x67c04f813119b6 0x2d4413869f1012) (w 0x1f54422875100be 0x18b431b864d0006 0x14c0158903003a 0x3a001c00108fe)) (q (w 0x1e4062405f938a 0x814189800f00be 0x15542b1890102ae 0x22c00e80010006) (w 0x14c33a802b118a 0x78402e4003920e 0x161413f8266801f 0x33ec13084cb098a))) (q (q (w 0x374c0e88a5b008a 0x604318865b06ba 0x2422015c39701fa 0xe00080031852) (w 0x241a022cc290001 0xd7405140038006 0x1e6257800280a7 0x34fc0d182710239)) (q (w 0x30042fd800700ea 0xd640ae8c151382 0x48c07181db08fe 0x2ac047409f8d7a) (w 0x1ca403782ab02c6 0xd6c41886e5024e 0x7440808275068a 0x218c5df802b0212))))) (q (q (q (q (w 0x74427813b09d2 0x414478893b0c82 0x23e32d83890006 0x2eec52d813704c1) (w 0x20c4068835d03a2 0x23c449d80030c82 0x74318865b0712 0x24c405b80008147)) (q (w 0xd742db8cfa8157 0x401288310146 0x2ac32d8003020a 0x404f894d011e) (w 0x1e40ab88d3011f 0x5740ff81828157 0x2d635e80f50246 0x29205bcd3501d9))) (q (q (w 0x2d600084ff016a 0x20c2047c079011d 0xd141ae806700de 0x80c03a802281db) (w 0x30c09e80f08047 0x5e403f817700aa 0x213c69a80fa80ff 0x22c0bc80ed177e)) (q (w 0x2d4345808f11a6 0x23e00180790156 0x3bc034826903c1 0x2ae019806f02ca) (w 0x34fc0d180911499 0x57460a89c1007a 0x3d4071847f06b2 0x15201ec6bd0246)))) (q (q (q (w 0x121449880f110d6 0x20c40f781270606 0x42408082951026 0x13a4431885b0056) (w 0x74427813b0226 0x414478893b0c82 0xf44a6865b0712 0xc469808f0652)) (q (w 0x7b2015c0790002 0xe2406880a3052e 0xf44a6802b004a 0x41404780010652) (w 0xae001807911a6 0x2aa051c6270155 0x216c1a288130342 0x401d894d177e))) (w 0x24402d80988077 0x4c400381a30562 0x57428c812301ea 0x24623f86bd06b2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224),(1,8523743318),(2,140204712927389),(4,1499169),(5,1148550411634614462),(6,14631420108),(7,68915708522565777264508969),(8,9408974517204623826984),(9,1040455768871067688),(10,1835129),(11,1148550411231617183),(12,100615918157854),(13,16711123030),(14,917604),(15,138555177050236),(16,37783101291044111454117917),(17,6789226065278165639208),(18,15100797085),(19,628946084324585538524833447976),(21,1117025210953883760),(22,57128534202866953104949288),(23,1835095),(24,2040039),(25,229),(26,262472305979671135590703185948),(27,8892344040863793070096),(28,9408956502805711519864),(29,5030634322607541640944691982966815),(30,9335169526510873149560),(32,38387748627738325544075293),(33,2039848),(34,2040049),(35,9335137992514502336598),(36,52782329741340),(37,262464748901864310168371920935),(38,614090803336467473783157301288),(40,1720477),(41,572025877991514141),(42,9798992004),(43,126457797525700),(44,628948802341347065170450104368),(45,9799082121),(46,103366442500260),(47,1085494518890078248),(49,101167016476820),(50,9408956502805711061112),(51,103366442500244),(52,103366039732372),(53,103366442385556),(55,1286293),(56,140203236384934),(58,9195020328),(59,1117019159479066729),(60,8523817072),(61,12685090965),(62,9731907624),(63,623977396955290979844521771048),(64,12416491669),(65,15101280465),(67,1315075283132653572),(68,633898146676320002531390759076),(69,1499315),(71,1117025207262773288),(72,1139543211976671388),(74,12684927125),(77,7748194939520982170825566846378015),(78,3991994022093203360272890240148300787284803624),(79,9335169526510872625192),(80,1148549861475516536),(81,950362886206890025),(82,138546787582048),(83,38388006967746293205286953),(84,131402243891334),(85,846774597219229737),(86,140204712927405),(89,7010591510958326538280),(91,76473708499932007080329256),(92,103366442541220),(94,828762947421126696),(96,136901815623813),(98,9298019301845458190484),(99,8377090783556487747642057330319454),(100,130857386958888),(101,544994935452770372),(102,16980091054),(103,16711622696),(104,136349911810081),(105,108203214796074095909134377),(106,9445881522745175900343),(107,8855450585157201887367),(108,1491011),(109,828762947421708328),(111,1823994134915096582),(112,124807187726500),(114,1148555906038071444),(115,8523341619692198461480),(116,125350835830825),(117,101167016558749),(118,9150413820756298235965),(121,136901479923869),(123,51509978423472536965222422688752123908),(124,1261090910939283464),(129,139100570230931),(131,1148557008704381087),(132,38388006850630159817818143),(133,1148557009375469751),(134,175925551824927),(136,86871553253510),(137,12215107735),(138,17114800353),(139,3911115110478942609445),(140,9799016488),(141,314470925933374893678012006432),(143,140754468323500),(144,140754602959008),(151,139104328908957),(152,147),(153,139100503253032),(154,1616862092596797462),(156,3911115110478942609412),(157,136350046027809),(159,567611759503734256304188192345529577177117),(160,10469974044),(161,140204444491959),(162,2039991),(163,38388007003782237519675452),(164,16980050077),(165,34156139369251541187166240),(167,1148557009375469786),(168,1148557008503054558),(169,16711622839),(171,12416639016),(172,11611185192),(173,1148541613997547665),(174,134),(175,1148549861475287152),(176,8053899350),(179,508936997214404639),(183,1441221707330560031),(185,4685981958661636284457),(186,107603732844947650472878148),(187,1220742),(188,101167016222760),(190,1441220607818932253),(194,123708212650024),(196,314470925970277396721535623199),(197,38387564200851427920691238),(199,139100503203880),(200,472950223541218124266982146088),(201,68915560921584441387679785),(202,2031716),(221,126456051998839),(224,10920940921525859852293),(234,132503634845841),(236,132503030603816),(249,309520677117799676372635090966),(252,262474118076930293647676858374),(253,933445177628180507861923258416),(255,96218475716648),(257,100616522227752),(258,127005875298344),(259,127004801294376),(261,97318524297256),(264,38388006967746293205024828),(270,6789194543930004275240),(271,4685981958111746252841),(275,828759099600601128),(276,85770296279101),(277,314473646385435442063478226985),(278,17047003262),(279,131953274781737),(290,10537189489),(294,7727890247903576009709022910128169),(295,38388006967746293205008432),(296,12483674284),(300,107598678058756990325628973),(304,38387896309794898664980512),(306,314473646385435442613838282814),(309,3991987216445864941503620972782266136431878188),(317,1153060608935755995),(322,140200551833772),(324,1396185707164614678),(328,131956026753228),(329,1148554809210437728),(339,10920981455571303825425),(345,62870046294216368882516103),(346,105015642783903),(351,13208364209366676987945),(360,1148557008301613215),(384,1396149973036613654),(390,14161658060),(391,74961702787801061480603768),(404,136351858475049),(407,11437512783995016241174),(411,1144051210724032608),(414,4685968438513214160927),(428,139104395993293),(433,4612235513110284541984),(441,38388006967745192753856543),(444,175929444237329),(445,38388006967745190941876272),(469,38387453524891682654838822),(474,933442456770242052457163513888),(487,178125984538628),(493,32702415033071574984971967466806770913572894900264),(494,34156213174242234534854688),(505,9408879933364500881543),(518,15053020595190753755202),(521,13134644792563942072388),(535,138554371768461),(543,60819442221795472521890746632105213990),(547,37783396506504934216425501),(601,13577312605488242360361),(606,1080994217999245484),(615,68009751991578509574258824),(640,886461786547801479550077362208),(643,7261909810680282510471119617310798),(656,15436906723),(674,175930249445405),(675,16711950460),(695,13245334270803194994789),(696,279807395833728110513388732462),(733,13503584177088541343790),(734,1288081174165708814),(741,10330604571072852557832),(761,77380550699847784177729733),(763,896320791733747847),(784,1130507972356915350),(809,139104932864184),(831,140203907621086),(843,4685968442362444513312),(847,1441220602986995729),(855,124826276857169123924820030),(866,1751958533056086060),(881,3481873),(882,1769972931565568044),(886,3449113),(887,1794196),(889,3547417),(893,1794244),(895,3383583),(896,3514655),(897,3547423),(900,14093884489945752133694),(905,3449129),(910,14499618272979467206722),(914,1842030525603495980),(929,3547447),(936,3547457),(940,3318085),(944,3318087),(945,3763487110841554223108),(960,126035128889807458127020068),(969,108203214755541699263078479),(972,3416421),(979,3481959),(990,3481969),(1022,38387859407305048609521695),(1027,36574359997418663395590176),(1066,140203907621071),(1070,13208413752811003355174),(1073,572025877991653407),(1077,127007552839815),(1079,131957302001805),(1082,14020088513050675093573),(1086,36574286183420223587663913),(1089,1396163716932059167),(1091,9408979020254294057170),(1116,15436030071),(1117,855785096552194183),(1135,1148541615004549255),(1147,4612172457767900258321),(1149,36574359997418663529906208),(1162,1720444884563640379),(1174,13577312604388730732585),(1180,1441214007326769193),(1184,4686036011203080994878),(1193,1441184869798633501),(1200,1720444882952806462),(1202,3383639),(1203,3383607),(1204,1860056471401062422),(1205,3416445),(1208,38387859407305049414828063),(1212,2056340),(1217,3383679),(1227,3121473),(1228,14093884496544566927454),(1229,140204712927420),(1235,111225640025578959729721392),(1246,1679508),(1249,292188005484523999757662208041),(1250,1286291),(1253,1013418780964036744),(1255,36574359997423614150819857),(1258,13758939272),(1272,36574286156374983437443101),(1274,138553766912117),(1275,3383655),(1283,1040432129908023431),(1294,38388006981251042155921440),(1295,1148550411634614491),(1297,31434358922440823179313160),(1301,1148550411634614448),(1311,1441221703438303264),(1320,126035128867289459990233148),(1325,37783433390988081404280864),(1329,140204713017569),(1333,175933739221024),(1340,13960249479),(1346,1396185707164516383),(1357,114861087508177387602190381),(1358,137454121574547),(1364,38387564200851427920756767),(1365,14020097521898996146268),(1367,2287643989510319243286),(1377,896317493198864519),(1406,108203214782563847118823462),(1416,846764701413154949),(1421,1135033560404377661),(1424,15385147574504980783164),(1429,945862058632498914051664822334),(1442,139104060145843),(1444,13208332683068297371689),(1449,886400735277397602011667947561),(1452,1117018059497611305),(1465,14020097521898996146236),(1471,136354877857879),(1484,9150598493084864209016),(1486,1819524075560099884),(1487,1148522920622260345),(1489,1819512527466668073),(1508,17114800369),(1521,1144046262788145329),(1525,16644489335),(1538,107598678099293235598630948),(1545,1286277),(1546,139104395993310),(1568,16980582625),(1580,175926021685277),(1581,175930249560093),(1583,175925887426591),(1586,123708950970527),(1592,1396180210076278806),(1599,8523251546600273862791),(1601,3969690555134157295794631275832246199942234148),(1604,2576128491667288936085707345477676),(1608,124826276857168574034927678),(1617,13577312605488510992429),(1620,11437445230550092947487),(1621,38388006967746293205024816),(1624,4686017994055792066591),(1632,1693419988264484965),(1647,262474118076966323544475885574),(1658,1819512527802261548),(1688,13577375657532561621039),(1690,9150409306713055330424),(1692,14093884491596093382687),(1695,9150598493085333971064),(1704,13577312604388730724400),(1706,314471832996706020120186093616),(1708,9408956494009484279928),(1716,2576175536713622981926657091674158),(1717,8523220018653901873302),(1734,4612194984565083021341),(1736,140752589545631),(1741,9445872513900076630225),(1747,114360417583239),(1748,13872514559911377379369),(1749,911231467998003576728762228781),(1754,1116971880478482441),(1755,17046683745),(1770,4686036006804967432262),(1789,1441221707330674705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737666 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20c404880531299 0xee42780010076 0x14e019819300c5 0x1e4047803b0005) (w 0x305201dc02b0116 0x492048c3591a7e 0x1b415180b1029a 0x67c3b8881308ca)) (q (w 0x144438e86ed0dc6 0x12942c1874b0e9a 0xecc26b84e509c2 0x13fc1308a5b143a) (w 0x23c449d86410002 0x74318865b0006 0x110c057409986ba 0x1034644868f0872))) (q (q (w 0x1b8c33d84c50996 0x1d243a6898312d6 0x1b4151869f0e8e 0x1c941ae865b0c82) (w 0xffc2fb8176815f 0xc3c02d89bd07a2 0x2bc409808b0262 0x2641be838d0706)) (q (w 0x253432d863106c6 0x11fc01288310122 0x24ec0478003003a 0x401d800911e2) (w 0x76022802b00f2 0x36c69a802300fd 0x251a011c08b02f2 0x74001802b895e)))) (q (q (q (w 0x1160008c410077 0x943a38c5b105d 0x424180884d12ce 0x7c018892f03de) (w 0x41401d8001008a 0x10c1c48003003a 0x1bc03340038076 0xc0a288d0808b)) (q (w 0x5cc001c03b003a 0xcc464891f003b 0x7458d837a8077 0x27200ec003054a) (w 0x14742808dab122a 0x27dc3e687990b56 0x1f4c3de87cb1306 0x1e600186371982))) (q (q (w 0xcbc0fc803f02b9 0x2a1404d829b0542 0x61c4b887fd01fa 0x260c3ea87431206) (w 0x190c2af864d0f96 0x23fc00d89090c5a 0x2fa03fc0330006 0x50404b818d14d6)) (q (w 0x67c240815d004a 0x1f43a8807f108a 0x273c32688090faa 0x6c484862d0abe) (w 0x190c47f80030002 0x144a03fc0330712 0x135c40482290342 0x157c4a089cf028e))))) (q (q (q (q (w 0x434589090d82 0x19d41c486430ba6 0xc03f85790c62 0x9aa047c03311fe) (w 0x994150834b086a 0x37542b78cab0422 0x24042d585530a3a 0x196c2bc808f0062)) (q (w 0x240c47f800300fe 0x3a03fc0330712 0xacc4378085168a 0x120402d8b1100aa) (w 0x67c00185d30206 0xd2007c0330002 0x7ec555892d096a 0x3c48585791282))) (q (q (w 0x28fc1a2818d104e 0x1d444b587bd1272 0x21143ea87cd0fa6 0x32c432683291012) (w 0x584018862d139e 0xa942b0821f1202 0x2314321838900fe 0x2364001800109fe)) (q (w 0x3e019890311fe 0x19c088804f044d 0x23ec1db8345052a 0xc4c18b837d056a) (w 0x1d4403c8901040a 0x18b42af864d0faa 0x242c48481330c6e 0x240c47f80030036)))) (q (q (q (w 0x55c004808b05fe 0x8a201ac033001e 0x157c0a38345008a 0x18c400781570116) (w 0x23fc00180350af2 0xd6c1ed40458066 0xdf452d8cab0696 0x15bc57e81e70626)) (q (w 0x18fc2d585530a3a 0x18c42bc804502c2 0xc0ab80350cb6 0x22c17f890311fe) (w 0xd6019800f0012 0x10d45ce87610a0d 0x147443e89a71b56 0x1f343cc89030b56))) (q (q (w 0x1f4c3de87cb13ee 0x19343ea8751076e 0x242431686370ac2 0xd415288ff0036) (w 0xcc00780090006 0x240463f815c808b 0xdf46588845008a 0x19343ea8751076e)) (q (w 0x18dc004862d0ac2 0xc152801b1212 0xd447f800f0116 0x674055401b8066) (w 0x201c42283450452 0x22c00086371962 0x18c400780090ac2 0xc01a82a511fe)))))) (q (q (q (q (q (w 0x302022c0330036 0x58402c824f068a 0xa9400d80451212 0x1a2c47f800f006a) (w 0x21a007c0330006 0x6e01486c50e0a 0x3c00185b10e11 0x116257800e806b)) (q (w 0x247c001855b0075 0xcc02289270062 0xcc02289270086 0x24c38185bc8077) (w 0x13a469c80610fea 0x3c001884f0226 0x133a02cc04511a6 0xa5440980970902))) (q (q (w 0x128c3a386971bf6 0x11400780011922 0x16400185ab0712 0x4d429d81e707c2) (w 0x19042d5851d0756 0x34408283890076 0x57400185d3025e 0xcc022800f11a6)) (q (w 0xc345f180e680b3 0x32420189d50892 0xc2e9868b07e2 0x16202dc075000e) (w 0x16c02cc93100ee 0x114067815d00ea 0x9c064405b8006 0x174c345820707e2)))) (q (q (q (w 0x164013c0750006 0x16c329815d00ea 0x16602280030002 0x174c000804d10c5) (w 0x1bc0018045001e 0x134012884e809b 0x296a026c0450002 0x13441880d106ba)) (q (w 0x33c026c8d30712 0x2942bc86310cb6 0x427f804500b2 0x13202dc03b0006) (w 0x2942bc86310cb6 0x427f804500b2 0x16c32a803b0006 0x46208328809b))) (q (q (w 0xb2407b8c8280b3 0xd427081c10c2e 0x1e643898c710512 0x7a44b3898312d2) (w 0x2abc3a387490e96 0x3441c48105147e 0x194c0a4893b11a6 0x114007864100b2)) (q (w 0xec2b0800101b2 0xd6001804d054a 0x1441a2819d0145 0x87c00e837b1096) (w 0x29400182a50ac2 0x401884ff008a 0x34c43a8d68803b 0x3554053824f049a))))) (q (q (q (q (w 0x232c2d5851d0ade 0x1904018801d119a 0x15e4318865b01b2 0xd405288630076) (w 0xc15284ff008a 0x76000804d001e 0xd7402cc0251061 0x74469884f06f6)) (q (w 0xa9401a80a510c6 0x427f803b009a 0x76022800f0006 0x9f42b88ca30095) (w 0x5ac0b6812d0256 0x1fc41f187030f7a 0x34e4554818b0fea 0xc49880770b56))) (q (q (w 0x249c478893b05fe 0x13a40a488310012 0x2dc42780ff071e 0x740ab808b02f2) (w 0x11400084ff014a 0x57201ac033001e 0xd400e8157004e 0xa441e88056804f)) (q (w 0x174c13d8d910106 0xd601980010006 0x1ec0ba85cb1331 0x1bcc3cc898301ba) (w 0x1ee43db8499079a 0x12cc18686fb0f82 0x3c22c84750106 0x16ac000801d0012)))) (q (q (q (w 0x2e6453c403b8006 0x62400c815d0a22 0x2d6447889271262 0x400e8003004e) (w 0xea025c033008a 0x319402584811b6a 0x249c49881890032 0xc0138b5911e2)) (q (w 0x427f80a5003a 0x8aa01dc033008a 0x35544e186010946 0x16ac152800f0c82) (w 0x942025c51d0006 0x9cc33586210412 0x136040807b0d0e 0x1a1c06682090635))) (q (q (w 0x74045804d12f2 0xdf408d404d82ba 0x3c0258577009a 0xc152801d0012) (w 0x29e41e8808d079a 0xec0cf850d045e 0x5740878007025e 0x24c40c48019006a)) (q (w 0x745ac88f1124e 0x29400185d3004e 0xcc00084ff008a 0x1bcc2e580c6806b) (w 0x204c3e087b700da 0x2422c84810966 0x62400c810f0b56 0x2d6447889271262))))))) (q (q (q (q (q (q (w 0xd402980dd0006 0x574003801d0116 0x9c0008045001e 0x22ec6d340078066) (w 0x128c357403b8632 0xdf434b83b70e8e 0x43c01a80070076 0x24c42d581890032)) (q (w 0x74004892711e2 0xc0138b59054a 0xcc022800f02ba 0x4a43b184aa800f) (w 0x1c4c0b589610382 0x1d2c37f89651306 0xcf40b785b10e8e 0x1904274838f01fe))) (q (q (w 0xa9400e8009001e 0x172c02040358006 0x1a469880dd19be 0xa9c34381b70aee) (w 0x1c4c37687bd1656 0x1d2c3a68a231306 0xedc129806d0e8e 0xdf415a8813019a)) (q (w 0x43c63f8a071ad6 0x83c1f880350032 0x20c401f80070a72 0x19042e9812f02ba) (w 0x249c49d808b05fe 0x13fc052801d0012 0x402282a5001e 0xcc001802716b2)))) (q (q (q (w 0xdcc011884e800f 0x249c007800301da 0x22c0038675008a 0x66019801d02ae) (w 0x3c00182a510c5 0x2dca007c019000e 0x249c1ae817d132e 0x640018007008a)) (q (w 0x3c42780590066 0x72001c001008a 0x2172001c003028a 0x2432003c003087e) (w 0x317c1a280151336 0xc48588c5108a 0x54200cc4af001f 0x242c486801509f2))) (q (q (w 0x6425780030066 0x6ec66087d50ea2 0x760ca85550a72 0x27c48c40239212) (w 0x12b40114027895a 0x87410581a2806b 0x1d444381ff05a2 0x2b408f809500f6)) (q (w 0x1ac40ae80050242 0xd448c899b0142 0x2534011894f004e 0x160018033003a) (w 0xf3442a8413120d 0x14424f89bd061a 0x76001890d00de 0x4fc20f8029079d))))) (q (q (q (q (w 0x241c2bc8413180a 0x33d427c87590cfe 0x31641da8259108a 0x8a40c6854512a6) (w 0x1474486801d104e 0x1f543a889030c62 0x155466087cd0f32 0x14e40dd80050006)) (q (w 0x12c447e88c5032a 0xd2c1bf83b2803b 0x2a421780ba8047 0x6140ec85f30bfa) (w 0xcc23f81a300fa 0x7600e8908804f 0x15e40f94035895e 0x237c33f403b928e))) (q (q (w 0x1bc02a89bd0142 0x29e201fcc13138a 0x4840138d5907a2 0xec35b847f0cfe) (w 0xd74427813b070e 0x19d44a7803f1062 0x131408b40278006 0x1e0452884610f26)) (q (w 0x1d240a588f713ee 0x14741bc82a90e8e 0xee2bc855306ba 0xec409848102b5) (w 0x34427c867f128e 0xbc01f8831004e 0x14e45bf8005032a 0x234c082894f1276)))) (q (q (q (w 0x16001801d006a 0x7602a80e51539 0x4cc0c782850625 0x55c045890b121a) (w 0x9e00284af0006 0x55c04583a10165 0x760bb801c806b 0x111c1be83130406)) (q (w 0x211401a80eb104e 0x23fc4868555017a 0x5e431c85390a42 0xcc001808b02ae) (w 0x9e0028027095e 0xa140ac81910171 0x80c18b8313009e 0x22c0bc80eb003a))) (q (q (w 0x253c00ec03502ae 0x14e42908005004e 0x2432002c0330006 0x912013c4af0006) (w 0x241c01ac11901ae 0x17c4e286ef137a 0x11c008403b80de 0x1e0400d8a50807f)) (q (w 0x15e41ae8a9b0536 0x1e640c685450046 0x41c007401b92d6 0x1f343a8801b1216) (w 0x241c2af864d0faa 0x23f401d8827007e 0x9c4628beb0962 0x18b400289011206)))))) (q (q (q (q (q (w 0xd2007c03311fe 0x1bc4e286ef137a 0x3e257800e8037 0x42011c4ad1212) (w 0x144988a1f029e 0x3c0118919129e 0xd741ee40118006 0x204c4a682a90af2)) (q (w 0xc3422c8481110e 0x1c44ea84030b52 0x81c1f880750192 0x28441880d102ee) (w 0x24c44a789270036 0x251c0118919000a 0xc019800f0022 0x148400e8934801f))) (q (q (w 0x5da008c0330006 0x1740318191009e 0xc4c0138b9f02b2 0x140088205062e) (w 0x4600781570116 0x1ac07080130221 0x253c14281590746 0x24c410283170626)) (q (w 0x4400781570116 0x5640168003000a 0x24c41028313050a 0x22c0ab8011129e) (w 0x10c0018005001e 0x3e0018db6800b 0x304c194862700a5 0x46002806f00a2)))) (q (q (q (w 0x252c0138337129d 0x3a2007c003001e 0x4e01780050066 0x5400982931231) (w 0x14040034013801e 0x2112003c0050ac6 0x201c4f882a3006e 0x158c316890b06ba)) (q (w 0x242402388ff104e 0x140018beb118a 0x5fc25780158066 0x2f2400886b70242) (w 0x1ec409586e48037 0x2d2425185bb02d6 0x1e9c3808b53057e 0x155c654873f0e82))) (q (q (w 0xa7414b8a2b1262 0x414493893b052a 0xcc0028003070e 0x21ac0bb80c4803b) (w 0x32a416089310016 0xebc3a389671106 0x213c0d18387003a 0x1adc090817f08fe)) (q (w 0x20c401e894d06ba 0x19fa00ec0051792 0x6c469801d09f2 0xca4008817f002a) (w 0x1adc5e4812117d6 0x460028013001e 0x4448384af02bd 0xc32008c013001e))))) (q (q (q (q (w 0x1bc02889bd10aa 0xc6c06f80f8802b 0x1c0f381f10436 0x2c37289010f62) (w 0x2e8c3a886f313ee 0xdf41c58381053a 0x111c40387d50f96 0x2364004808b0c9a)) (q (w 0x1447f85631206 0xe6c0ea40078066 0x1c45c800b1456 0x8a441388450346) (w 0x12bc01989f51216 0x5435b81210216 0x3c0098011002e 0x2e0a18064800f))) (q (q (w 0x22200dc3d10071 0x2046ac86a103aa 0x19fc1cd828500f6 0x6c4e585f71586) (w 0x1c005817700e6 0x48400a80170346 0x440a1808b0d6e 0x241a003c013001e)) (q (w 0x440a180070056 0x247a003c013001e 0x2d642b0855b0062 0x29e2005c033000a) (w 0x199c0568d9b097a 0xcc3588a6302ba 0x24344cd890a801f 0x201c1a284af0006)))) (q (q (q (w 0x640128141031a 0x18b466087d50ea2 0x292008cbeb032a 0xc27f894f001e) (w 0xa9400585d30022 0x242a008c547000a 0x12bc001890d001e 0x3e00080070ba6)) (q (w 0x1ac44cd807b01a9 0x13fc4a780a50142 0x442e9800f0006 0x194a007c0070002) (w 0x44007801f02a6 0x122007c001000e 0x1c15288c5021a 0x5f4257800509fe))) (q (q (w 0x1c6d487d50ea2 0x354409c4011800a 0x29443c087bd0052 0x131426587490e9a) (w 0x20c41ae8d8d02fa 0x249c050857900de 0x444a780139276 0xa9400585d317d6)) (q (w 0x140008007001e 0x214a008c0030066 0x7bc41a8167004a 0x24ac46b89350042) (w 0xcc002800301b2 0x40088031022a 0x253a008c007001e 0x56001890d095e)))))))) (q (q (q (w 0xf341f980cb1201 0x127c1228623001a 0x1bc02886ef137a 0x2c82006c03311fe) (w 0x5f440387490c0e 0x15e400688270452 0x2c48488ff0c56 0x140048015054a)) (q (w 0x12bc00940098066 0x2c2e980150012 0x1c0078001054a 0x2601980050022) (w 0x8b401080f31069 0x50c49a88f91256 0x400880090062 0x140018007001e))) (w 0x66 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h106 h107 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2737666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2915 57)⟩,⟨⟨Z284,Z4012,Z284,Z284⟩,(R u21 Z1144 21),(R u100 Z2055 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u12 Z520 12),(R Z4126 u107 107),(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1362 u28 28),(R u44 Z2436 44),Z3465⟩,⟨(R u12 Z778 12),(R u32 Z1556 32),Z2768,Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1013 u28 28),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨Z343,Z4031,Z343,Z343⟩,(R u32 Z1197 32),(R u44 Z2171 44),Z3257⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4142,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z1429,Z2537,Z3522⟩,⟨Z818,Z1597,Z2800,Z3784⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3967,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z3011 57)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1235,(R Z2325 u110 110),(R Z3312 u96 96)⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,(R u85 Z1493 85),Z2619,Z3578⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),Z2838,Z3832⟩⟩,⟨⟨⟨Z139,Z3989,Z139,Z139⟩,(R u85 Z1104 85),Z2027,(R u57 Z3117 57)⟩,⟨⟨(R u12 Z462 12),Z4087,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1305,Z2394,Z3388⟩,⟨(R Z721 u110 110),Z1519,Z2660,Z3649⟩,⟨Z932,Z1765,(R Z2884 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3908 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u37 Z1875 37),(R u57 Z2920 57)⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z531,(R Z4130 u107 107),Z531,Z531⟩,(R Z1366 u28 28),Z2469,Z3495⟩,⟨(R u32 Z785 32),(R u32 Z1560 32),Z2777,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R u101 Z1935 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z352 u69 69),Z4036,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1202 32),Z2181,(R Z3262 u123 123)⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,(R (R Z1445 u76 76) u96 96),Z2563,Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1603 u96 96),Z2806,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u57 Z3015 57)⟩,⟨⟨Z429,Z4057,Z429,Z429⟩,(R u57 Z1248 57),Z2345,Z3322⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,(R u32 Z1503 32),(R (R Z2641 u116 116) u123 123),Z3615⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),Z2849,Z3854⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3998 u107 107),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1108 85),(R Z2034 u36 36),(R u121 Z3137 121)⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,(R Z1312 u28 28),Z2401,Z3432⟩,⟨Z731,Z1533,(R u37 (R u21 Z2716 21) 37),Z3665⟩,⟨Z941,(R Z1787 u36 36),Z2893,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),(R Z3233 u64 64)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4134,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,Z1384,(R (R Z2483 u108 108) u110 110),Z3509⟩,⟨(R u32 Z791 32),Z1566,Z2792,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R Z1957 u110 110),(R u57 Z2951 57)⟩,⟨⟨Z379,Z4042,Z379,Z379⟩,Z1218,(R u44 (R u12 Z2242 12) 44),Z3293⟩,⟨⟨(R Z643 u5 5),Z4151,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1452 21),(R (R Z2588 u116 116) u122 122),Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2814,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R Z2352 u42 42),Z3328⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,Z1510,(R Z2646 u123 123),Z3619⟩,⟨Z922,(R u106 (R u100 Z1749 100) 106),Z2856,Z3861⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,(R u85 Z1112 85),Z2045,(R u121 Z3150 121)⟩,⟨⟨(R u106 Z503 106),Z4097,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1328,Z2411,Z3437⟩,⟨Z764,Z1545,(R u101 (R u85 Z2742 85) 101),Z3690⟩,⟨Z946,(R u100 Z1801 100),Z2905,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,Z1905,(R u57 Z2928 57)⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u32 Z1190 32),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3239⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4138,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1392 u123 123),(R (R Z2487 u108 108) u110 110),Z3515⟩,⟨(R u32 Z797 32),Z1591,Z2796,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3962,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1040 u116 116),(R u37 Z1961 37),(R u57 Z3001 57)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1227,(R u101 Z2313 101),Z3301⟩,⟨⟨Z648,Z4155,Z648,Z648⟩,(R u85 Z1482 85),Z2594,Z3572⟩,⟨Z894,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2829,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),Z2011,Z3105⟩,⟨⟨(R u65 Z450 65),(R Z4083 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2385,Z3339⟩,⟨Z709,(R u32 Z1514 32),Z2652,Z3639⟩,⟨Z926,(R u106 (R u100 Z1753 100) 106),Z2872,Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4008,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R Z3180 u64 64)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R Z1338 u122 122),Z2418,Z3447⟩,⟨Z774,(R Z1550 u96 96),Z2764,Z3719⟩,⟨Z959,(R u100 Z1848 100),Z2909,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3902,(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2917 57)⟩,⟨⟨Z285,Z4013,Z285,Z285⟩,(R u21 Z1145 21),(R u100 Z2056 100),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z521 12),(R Z4127 u107 107),(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1363 u28 28),(R u44 Z2446 44),Z3467⟩,⟨(R u32 Z780 32),(R u32 Z1557 32),Z2770,Z3743⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1014 u28 28),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,(R u32 Z1199 32),(R u44 Z2175 44),(R Z3258 u123 123)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4143,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1435,Z2541,Z3524⟩,⟨(R (R Z824 u76 76) u96 96),Z1598,Z2802,Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3968,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u57 Z3012 57)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,(R u57 Z1239 57),Z2332,(R Z3314 u96 96)⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1496,Z2620,Z3579⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),Z2839,Z3833⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R u85 Z1105 85),Z2031,(R u57 Z3118 57)⟩,⟨⟨(R u12 Z470 12),Z4088,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1309 u28 28),Z2398,Z3395⟩,⟨(R Z722 u110 110),Z1520,Z2662,Z3651⟩,⟨Z933,Z1782,(R Z2885 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u37 Z1879 37),(R u57 Z2921 57)⟩,⟨⟨Z293,Z4017,Z293,Z293⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3211⟩,⟨⟨Z538,(R Z4131 u107 107),Z538,Z538⟩,Z1369,Z2471,Z3500⟩,⟨(R u32 Z787 32),(R u32 Z1561 32),Z2778,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R u101 Z1937 101),(R u57 Z2947 57)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,Z1205,Z2196,(R Z3263 u123 123)⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,(R (R Z1446 u76 76) u96 96),Z2565,Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1608 32),Z2811,Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3052⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),Z2349,Z3325⟩,⟨⟨Z687,Z4164,Z687,Z687⟩,(R u32 Z1504 32),(R (R Z2642 u116 116) u123 123),Z3616⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),Z2850,Z3858⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3999,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1109 85),(R u100 Z2042 100),(R u121 Z3138 121)⟩,⟨⟨(R u106 Z492 106),Z4092,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1313,Z2402,Z3433⟩,⟨Z747,Z1536,(R u37 (R u21 Z2719 21) 37),Z3666⟩,⟨Z943,(R Z1788 u36 36),Z2894,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨Z300,(R Z4024 u107 107),Z300,Z300⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R Z3234 u64 64)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4135,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,(R Z1389 u123 123),(R (R Z2484 u108 108) u110 110),Z3510⟩,⟨(R u32 Z793 32),Z1569,Z2793,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u116 116),Z1958,(R u57 Z2953 57)⟩,⟨⟨Z389,Z4043,Z389,Z389⟩,Z1220,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3295⟩,⟨⟨(R Z644 u5 5),Z4152,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1462 21),(R (R Z2589 u116 116) u122 122),Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2815,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1998 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R Z2354 u42 42),Z3331⟩,⟨Z697,(R u32 Z1511 32),Z2648,Z3620⟩,⟨Z923,(R u100 Z1750 100),Z2859,Z3862⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4003,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1128,Z2046,Z3155⟩,⟨⟨(R u106 Z504 106),Z4098,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1331,Z2412,Z3439⟩,⟨Z771,Z1546,(R u101 (R u85 Z2745 85) 101),Z3694⟩,⟨Z954,Z1810,(R Z2906 u116 116),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z995,(R u37 Z1907 37),(R u57 Z2929 57)⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,(R u32 Z1191 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3240⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4139,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1393 u123 123),Z2488,Z3517⟩,⟨Z805,Z1592,Z2797,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1962 37),(R u57 Z3002 57)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R Z1230 u96 96),(R u101 Z2316 101),Z3302⟩,⟨⟨Z650,Z4156,Z650,Z650⟩,(R u85 Z1487 85),Z2615,Z3574⟩,⟨Z896,Z1659,Z2830,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),Z2019,(R u57 Z3106 57)⟩,⟨⟨Z455,(R Z4084 u107 107),Z455,Z455⟩,Z1282,Z2388,Z3341⟩,⟨Z718,(R u32 Z1515 32),Z2654,Z3641⟩,⟨Z927,(R u100 Z1754 100),(R Z2880 u64 64),Z3873⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4009,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1140 21),Z2051,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z515 12),Z4102,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1339 u122 122),Z2424,Z3454⟩,⟨Z775,(R Z1552 u96 96),Z2765,Z3722⟩,⟨Z962,(R u100 Z1857 100),(R Z2910 u116 116),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2918 57)⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,(R u85 Z1156 85),Z2057,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u12 Z522 12),(R Z4128 u107 107),(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1364 u28 28),(R u44 Z2448 44),Z3488⟩,⟨(R u12 Z782 12),(R u32 Z1558 32),Z2771,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1015 u28 28),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨Z346,Z4033,Z346,Z346⟩,(R u32 Z1200 32),(R u44 Z2177 44),(R Z3259 u123 123)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4144,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R (R Z1441 u76 76) u96 96),Z2554,Z3525⟩,⟨(R (R Z829 u76 76) u96 96),Z1599,Z2803,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3971 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z408 1),(R Z4055 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2339,Z3319⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2636,Z3602⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),Z2840,Z3835⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3992,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1106 85),(R Z2032 u36 36),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z471 12),Z4089,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1310 u28 28),Z2399,Z3408⟩,⟨(R Z723 u110 110),Z1525,Z2665,Z3661⟩,⟨Z934,Z1783,Z2887,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨(R Z295 u69 69),Z4018,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1167 85),(R u57 Z2083 57),Z3231⟩,⟨⟨Z550,(R Z4132 u107 107),Z550,Z550⟩,Z1372,Z2481,Z3501⟩,⟨(R u32 (R u12 Z789 12) 32),(R u32 Z1562 32),Z2790,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,(R u101 Z1938 101),(R u57 Z2948 57)⟩,⟨⟨Z359,(R Z4040 u107 107),Z359,Z359⟩,Z1214,(R u44 (R u12 Z2230 12) 44),Z3291⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,Z1447,Z2566,Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1609 32),Z2812,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3977,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R Z2350 u42 42),Z3326⟩,⟨⟨Z689,Z4165,Z689,Z689⟩,Z1506,(R (R Z2644 u116 116) u123 123),Z3617⟩,⟨Z920,Z1712,Z2851,Z3859⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4000,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1110 85),(R u100 Z2043 100),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4095,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1314 u28 28),Z2404,Z3434⟩,⟨Z749,Z1543,(R u37 (R u21 Z2720 21) 37),Z3668⟩,⟨Z944,(R u100 Z1797 100),Z2899,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨⟨(R Z323 u5 5),Z4025,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R u106 Z2152 106),(R Z3235 u64 64)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4136,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R Z1390 u123 123),(R Z2485 u110 110),Z3512⟩,⟨(R u32 (R u12 Z794 12) 32),Z1571,Z2794,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1038 u116 116),(R u37 Z1959 37),(R u57 Z2955 57)⟩,⟨⟨Z395,Z4044,Z395,Z395⟩,Z1221,(R u37 Z2278 37),Z3296⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,(R u85 Z1475 85),(R (R Z2591 u116 116) u122 122),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u32 Z1630 32) u64 64),Z2823,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R Z2355 u42 42),Z3333⟩,⟨Z705,(R u32 Z1512 32),Z2649,Z3632⟩,⟨Z924,(R u100 Z1751 100),Z2860,Z3864⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u100 Z2048 100),Z3158⟩,⟨⟨(R u106 Z505 106),Z4099,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1336 u122 122),Z2416,Z3445⟩,⟨Z772,(R Z1547 u96 96),(R u101 (R u85 Z2746 85) 101),Z3716⟩,⟨Z956,(R Z1817 u107 107),(R Z2907 u116 116),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1010 u28 28),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u32 Z1193 32),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3245⟩,⟨⟨(R u12 Z576 12),Z4140,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1422,(R u57 Z2490 57),Z3519⟩,⟨Z807,Z1595,Z2798,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u57 Z3003 57)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R Z1233 u96 96),(R u101 Z2320 101),Z3304⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,(R u85 Z1488 85),Z2616,Z3575⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2832,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),Z2021,(R u57 Z3111 57)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1288,Z2390,Z3353⟩,⟨(R Z719 u110 110),(R u32 Z1516 32),Z2656,Z3644⟩,⟨Z929,(R u106 Z1755 106),(R Z2881 u64 64),Z3874⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4010,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1141 21),Z2052,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z518 12),(R Z4124 u107 107),(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1340 u122 122),(R Z2434 u107 107),Z3456⟩,⟨Z776,Z1553,Z2766,Z3724⟩,⟨Z967,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2911 u116 116),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u37 Z1873 37),(R u57 Z2919 57)⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,(R u85 Z1157 85),Z2061,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z528,(R Z4129 u107 107),Z528,Z528⟩,(R Z1365 u28 28),(R Z2459 u64 64),Z3491⟩,⟨(R u32 (R u12 Z783 12) 32),(R u32 Z1559 32),Z2776,Z3747⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3951 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,(R u44 Z2179 44),(R Z3260 u123 123)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R (R Z1443 u76 76) u96 96),Z2562,Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1601 u96 96),Z2804,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z423 1),Z4056,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u57 Z1245 57),Z2343,Z3321⟩,⟨⟨(R Z670 u69 69),Z4162,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1501 32),Z2639,Z3614⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),Z2841,Z3841⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z3997 u107 107),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1107 85),(R Z2033 u36 36),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z473 12),Z4090,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1311 u28 28),Z2400,Z3428⟩,⟨Z724,Z1532,(R u37 (R u21 Z2710 21) 37),Z3663⟩,⟨Z936,Z1785,Z2888,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),(R Z3232 u64 64)⟩,⟨⟨Z555,Z4133,Z555,Z555⟩,Z1375,(R (R Z2482 u108 108) u110 110),Z3508⟩,⟨(R u12 Z790 12),(R u32 Z1563 32),Z2791,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,(R u101 Z1941 101),(R u57 Z2950 57)⟩,⟨⟨Z378,Z4041,Z378,Z378⟩,Z1215,(R u44 (R u12 Z2233 12) 44),Z3292⟩,⟨⟨(R Z642 u5 5),Z4150,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1449 21),Z2586,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 (R Z1627 u28 28) 32),Z2813,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),(R Z2351 u42 42),Z3327⟩,⟨⟨Z692,Z4166,Z692,Z692⟩,Z1507,(R (R Z2645 u116 116) u123 123),Z3618⟩,⟨Z921,(R (R Z1734 u36 36) u42 42),Z2855,Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4001,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1111 85),(R u100 Z2044 100),(R u121 Z3144 121)⟩,⟨⟨Z502,Z4096,Z502,Z502⟩,Z1326,Z2408,Z3436⟩,⟨Z757,Z1544,(R u101 (R u85 Z2736 85) 101),Z3670⟩,⟨Z945,(R u100 Z1798 100),Z2900,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4026,Z331,Z331⟩,(R u32 Z1187 32),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R Z3236 u64 64)⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4137,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,(R Z1391 u123 123),(R Z2486 u108 108),Z3514⟩,⟨(R u32 (R u12 Z796 12) 32),Z1572,Z2795,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1039 u116 116),(R u37 Z1960 37),(R u57 Z3000 57)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1224,(R u37 Z2281 37),Z3298⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,(R u85 Z1481 85),(R (R Z2593 u116 116) u122 122),Z3570⟩,⟨Z883,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2824,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),Z2009,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),Z2382,Z3337⟩,⟨Z708,(R u32 Z1513 32),Z2651,Z3635⟩,⟨Z925,(R u106 (R u100 Z1752 100) 106),Z2863,Z3866⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,(R u21 Z1131 21),(R u100 Z2049 100),(R Z3179 u64 64)⟩,⟨⟨(R Z506 u76 76),Z4100,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1337 u122 122),Z2417,Z3446⟩,⟨Z773,(R Z1549 u96 96),Z2753,Z3718⟩,⟨Z957,(R u100 Z1845 100),(R Z2908 u116 116),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1011 u28 28),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z335,Z4030,Z335,Z335⟩,(R u32 Z1196 32),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3252⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4141,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1424,(R u121 Z2516 121),Z3521⟩,⟨Z812,Z1596,Z2799,Z3783⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u57 Z3010 57)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R Z1234 u96 96),(R u101 Z2322 101),Z3307⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,(R u85 Z1490 85),Z2618,Z3577⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),Z2837,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2025,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z460 12),Z4086,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1293,Z2392,Z3357⟩,⟨(R Z720 u110 110),Z1518,Z2658,Z3645⟩,⟨Z930,(R u106 Z1758 106),(R Z2883 u64 64),Z3875⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,(R u21 Z1142 21),(R u100 Z2054 100),(R Z3184 u64 64)⟩,⟨⟨(R u12 Z519 12),(R Z4125 u107 107),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1341,Z2435,Z3460⟩,⟨Z777,(R u32 Z1554 32),Z2767,Z3727⟩,⟨Z968,(R (R u100 Z1866 100) u108 108),(R u57 Z2914 57),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
