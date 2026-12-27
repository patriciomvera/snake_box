import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1229428 : Store4 := (node (node (node (node (node (lf 57349) (lf 127007486189767) (lf 3227927) (lf 57349)) (node (lf 51129237069845) (lf 8255152219) (lf 3342667) (lf 51129237069845)) (node (lf 7315234853) (lf 136904835899593) (lf 11274616860) (lf 7315234853)) (node (lf 4094124083) (lf 206716776947816) (lf 876598) (lf 4094124083))) (node (node (lf 11074183301) (lf 745551) (lf 3457321) (lf 11074183301)) (node (lf 29140078370853) (lf 17114587355) (lf 3342687) (lf 29140078370853)) (node (lf 11879702671) (lf 13429734148749316948012) (lf 524318) (lf 11879702671)) (node (lf 139100906021045) (lf 16980598971) (lf 1884355) (lf 139100906021045))) (node (node (lf 13490266249) (lf 14832738501) (lf 3408183) (lf 13490266249)) (node (lf 30239724216359) (lf 130307766132901) (lf 3457393) (lf 30239724216359)) (node (lf 132503030849705) (lf 140203907735759) (lf 13423108168) (lf 132503030849705)) (node (lf 69823216607263) (lf 1148555360443678910) (lf 139653278580836) (lf 69823216607263))) (node (node (lf 3556941829) (lf 16174948559) (lf 3178821) (lf 3556941829)) (node (lf 8560118009301034107016) (lf 57731139051561) (lf 3309947) (lf 8560118009301034107016)) (node (lf 1387141674136010772) (lf 1085498367650955440) (lf 12080037940) (lf 1387141674136010772)) (node (lf 1613893) (lf 3326211) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597573) (lf 40136939708425) (lf 3277083) (lf 1597573)) (node (lf 10478164998020038606860) (lf 6241869853) (lf 3473749) (lf 10478164998020038606860)) (node (lf 12684992677) (lf 136905372803241) (lf 15301640220) (lf 12684992677)) (node (lf 94905178124558541550665754) (lf 136905708339416) (lf 2064438) (lf 94905178124558541550665754))) (node (node (lf 2617319431) (lf 1695949) (lf 3260715) (lf 2617319431)) (node (lf 55528088969221) (lf 1859683) (lf 3309923) (lf 55528088969221)) (node (lf 1450033) (lf 139104396091565) (lf 15301640222) (lf 1450033)) (node (lf 35738356244535) (lf 139105000063196) (lf 125357748158536) (lf 35738356244535))) (node (node (lf 25840603766799) (lf 5436465223) (lf 3522871) (lf 25840603766799)) (node (lf 127005338443943) (lf 1062975421309026468) (lf 3252619) (lf 127005338443943)) (node (lf 3959857203) (lf 140203773452463) (lf 17046986878) (lf 3959857203)) (node (lf 70922862567473) (lf 70927023808577) (lf 2064614) (lf 70922862567473))) (node (node (lf 253971) (lf 6241689621) (lf 3342661) (lf 253971)) (node (lf 483375) (lf 132506789404901) (lf 3383707) (lf 483375)) (node (lf 828761849185206420) (lf 811059) (lf 15436513332) (lf 828761849185206420)) (node (lf 6778626117) (lf 3383707) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 873787397950718084) (lf 12101532530700077023240) (lf 3309861) (lf 873787397950718084)) (node (lf 319523) (lf 16980353229) (lf 3490135) (lf 319523)) (node (lf 4228259887) (lf 9150666052578913616040) (lf 16643981340) (lf 4228259887)) (node (lf 35738222026781) (lf 136904768684216) (lf 1884224) (lf 35738222026781))) (node (node (lf 4765048839) (lf 5436448837) (lf 3244337) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 59930162520133) (lf 3244397) (lf 88255274414894044026257412)) (node (lf 62126769446959) (lf 69826572574799) (lf 16107044894) (lf 62126769446959)) (node (lf 35738356211743) (lf 139104060407996) (lf 16913072200) (lf 35738356211743))) (node (node (lf 10035389090457605750796) (lf 5302181903) (lf 3277117) (lf 10035389090457605750796)) (node (lf 26940786647049) (lf 8781695141208057757862) (lf 3449251) (lf 26940786647049)) (node (lf 12550840499) (lf 111225898279995991999184976) (lf 11274838056) (lf 12550840499)) (node (lf 1441222253865320496) (lf 3162371) (lf 2064491) (lf 1441222253865320496))) (node (node (lf 450567) (lf 778311) (lf 3293511) (lf 450567)) (node (lf 1532079) (lf 132506789404873) (lf 3539327) (lf 1532079)) (node (lf 3691405351) (lf 2023603) (lf 16912908340) (lf 3691405351)) (node (lf 125907840344261) (lf 3244301) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 4630683653) (lf 8560262138234951729288) (lf 3227943) (lf 4630683653)) (node (lf 1368227) (lf 8523604047) (lf 3277149) (lf 1368227)) (node (lf 7449468967) (lf 1007723) (lf 1335326) (lf 7449468967)) (node (lf 35738221912093) (lf 8255135803) (lf 17046683712) (lf 35738221912093))) (node (node (lf 9740061023700435124228) (lf 7315497029) (lf 3391797) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 13134568226422340206660) (lf 3285391) (lf 125906229436549)) (node (lf 62126769446953) (lf 13503584176538449985582) (lf 11275624488) (lf 62126769446953)) (node (lf 69823350956063) (lf 14093889002893577273406) (lf 15772450916) (lf 69823350956063))) (node (node (lf 1946329107) (lf 16040714439) (lf 3408193) (lf 1946329107)) (node (lf 10920940892388331913224) (lf 66528037642341) (lf 3162491) (lf 10920940892388331913224)) (node (lf 33538661720085) (lf 111225898279994892218925104) (lf 131952670539816) (lf 33538661720085)) (node (lf 811075) (lf 3252619) (lf 139654083887216) (lf 811075))) (node (node (lf 50029859676187) (lf 2040025) (lf 3162443) (lf 50029859676187)) (node (lf 3288702989) (lf 128108608430249) (lf 442384) (lf 3288702989)) (node (lf 136901614280873) (lf 17114800375) (lf 1597494) (lf 136901614280873)) (node (lf 1630279) (lf 3326223) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 155653) (lf 927851487757353094) (lf 3277079) (lf 155653)) (node (lf 51131384569883) (lf 8255168603) (lf 3359055) (lf 51131384569883)) (node (lf 4094009357) (lf 136904835899561) (lf 442396) (lf 4094009357)) (node (lf 8254890043) (lf 206716776947816) (lf 1925174) (lf 8254890043))) (node (node (lf 13221666949) (lf 876623) (lf 3522857) (lf 13221666949)) (node (lf 55528357437477) (lf 17114587343) (lf 3514795) (lf 55528357437477)) (node (lf 16040468655) (lf 13429720636300764741676) (lf 548894) (lf 16040468655)) (node (lf 139100905971885) (lf 17114816699) (lf 16107724912) (lf 139100905971885))) (node (node (lf 24740957921293) (lf 15906480325) (lf 3424567) (lf 24740957921293)) (node (lf 10846892702916925472774) (lf 1062977070778040516) (lf 3482023) (lf 10846892702916925472774)) (node (lf 132503030833321) (lf 140203907735727) (lf 15302156388) (lf 132503030833321)) (node (lf 96114251522628260181950494) (lf 1148555360443547838) (lf 1884267) (lf 96114251522628260181950494))) (node (node (lf 10182836931262867980292) (lf 14027432137) (lf 3227973) (lf 10182836931262867980292)) (node (lf 385069) (lf 66528037642313) (lf 3342715) (lf 385069)) (node (lf 103915996881045) (lf 1085497268139327664) (lf 12080119860) (lf 103915996881045)) (node (lf 5167980613) (lf 3350935) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 1335431) (lf 44535120453641) (lf 3522845) (lf 1335431)) (node (lf 4228112411) (lf 6241755165) (lf 3490133) (lf 4228112411)) (node (lf 15906218149) (lf 132506789159081) (lf 1884188) (lf 15906218149)) (node (lf 12819341499) (lf 136905708339384) (lf 17046683702) (lf 12819341499))) (node (node (lf 4764803079) (lf 1794253) (lf 3309867) (lf 4764803079)) (node (lf 55528894341157) (lf 13060772240729089523746) (lf 3342691) (lf 55528894341157)) (node (lf 35737416622121) (lf 139104127590573) (lf 1884190) (lf 35737416622121)) (node (lf 35738356244511) (lf 139105000063164) (lf 15436677192) (lf 35738356244511))) (node (node (lf 9961593105863934074886) (lf 6376005711) (lf 3359035) (lf 9961593105863934074886)) (node (lf 1384489) (lf 1062977070777794724) (lf 3375481) (lf 1384489)) (node (lf 3557187603) (lf 1974385) (lf 98967321215016) (lf 3557187603)) (node (lf 1441187619047702576) (lf 70927023743041) (lf 17047535742) (lf 1441187619047702576))) (node (node (lf 450579) (lf 22817767492) (lf 3162439) (lf 450579)) (node (lf 876603) (lf 136904835916005) (lf 3408255) (lf 876603)) (node (lf 846776247694688404) (lf 203417839222834) (lf 12080472116) (lf 846776247694688404)) (node (lf 5167947781) (lf 3178761) (lf 5167947781) (lf 5167947781)))) (node (node (node (lf 1409359877) (lf 12101532530700077006856) (lf 3326245) (lf 1409359877)) (node (lf 417827) (lf 1826911) (lf 3178845) (lf 417827)) (node (lf 7449485359) (lf 893035) (lf 2064412) (lf 7449485359)) (node (lf 33539064504349) (lf 2056315) (lf 876608) (lf 33539064504349))) (node (node (lf 13355786375) (lf 6241787981) (lf 3277107) (lf 13355786375)) (node (lf 99517413531813) (lf 59930162520101) (lf 3342701) (lf 99517413531813)) (node (lf 35737416605737) (lf 69826572574767) (lf 16643981342) (lf 35737416605737)) (node (lf 69823350956087) (lf 2089087) (lf 139651399532616) (lf 69823350956087))) (node (node (lf 172051) (lf 7449862223) (lf 3162431) (lf 172051)) (node (lf 10920940892388331929636) (lf 9076843046387410583718) (lf 3473785) (lf 10920940892388331929636)) (node (lf 12148170899) (lf 111225898279995991999184944) (lf 109962437656616) (lf 12148170899)) (node (lf 1441222253865304112) (lf 3187075) (lf 17046683755) (lf 1441222253865304112))) (node (node (lf 1252030385236361222) (lf 22952001606) (lf 3342663) (lf 1252030385236361222)) (node (lf 1053944579064430754) (lf 132506789404841) (lf 3342721) (lf 1053944579064430754)) (node (lf 4228309031) (lf 2056419) (lf 139650057355316) (lf 4228309031)) (node (lf 112713432342661) (lf 3293453) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 4630814725) (lf 8560262142083443769480) (lf 3260711) (lf 4630814725)) (node (lf 1466531) (lf 6375989279) (lf 3342685) (lf 1466531)) (node (lf 4228243471) (lf 1941739) (lf 11274616862) (lf 4228243471)) (node (lf 33538661785629) (lf 13946306040904549089338) (lf 13422362691) (lf 33538661785629))) (node (node (lf 9740205138888510980100) (lf 7315628109) (lf 3473717) (lf 9740205138888510980100)) (node (lf 6641602578041397330052) (lf 13134568226422340206628) (lf 3309935) (lf 6641602578041397330052)) (node (lf 62125695639569) (lf 140203907735783) (lf 442403) (lf 62125695639569)) (node (lf 69823216705591) (lf 14093889002892771967038) (lf 131956697071716) (lf 69823216705591))) (node (node (lf 3556941843) (lf 1712209) (lf 3440961) (lf 3556941843)) (node (lf 6789194545579406164104) (lf 62129454227497) (lf 3187075) (lf 6789194545579406164104)) (node (lf 1387141674136125476) (lf 1085498367919587536) (lf 136350717116456) (lf 1387141674136125476)) (node (lf 1614019) (lf 3260675) (lf 17047715966) (lf 1614019))) (node (node (lf 10404368998033204142098) (lf 16711885001) (lf 3195211) (lf 10404368998033204142098)) (node (lf 7315267629) (lf 136905372803301) (lf 13422362640) (lf 7315267629)) (node (lf 16711622837) (lf 16712130791) (lf 13422362678) (lf 16711622837)) (node (lf 5302198343) (lf 3522833) (lf 5302198343) (lf 5302198343))))) (node (node (node (node (lf 155655) (lf 1646665) (lf 3293463) (lf 155655)) (node (lf 51129237020685) (lf 8255135771) (lf 3375445) (lf 51129237020685)) (node (lf 7315365933) (lf 128108474212521) (lf 524316) (lf 7315365933)) (node (lf 8254906427) (lf 25233981561) (lf 16107044918) (lf 8254906427))) (node (node (lf 13221798021) (lf 876635) (lf 3195179) (lf 13221798021)) (node (lf 29139809902597) (lf 139652943790286) (lf 3162467) (lf 29139809902597)) (node (lf 16040452263) (lf 139104396091621) (lf 1597470) (lf 16040452263)) (node (lf 103916332548268) (lf 139105067049149) (lf 17046683715) (lf 103916332548268))) (node (node (lf 9887797121270329483268) (lf 15906611405) (lf 3473719) (lf 9887797121270329483268)) (node (lf 10846928735012479320070) (lf 1062977070778040484) (lf 3359091) (lf 10846928735012479320070)) (node (lf 1466419) (lf 132507191861423) (lf 1884323) (lf 1466419)) (node (lf 12819316910) (lf 1148553160883421374) (lf 16108011632) (lf 12819316910))) (node (node (lf 12147925139) (lf 16174948557) (lf 3260741) (lf 12147925139)) (node (lf 483373) (lf 66528037642281) (lf 3416479) (lf 483373)) (node (lf 846777897163571364) (lf 1007715) (lf 109963242962996) (lf 846777897163571364)) (node (lf 6778593349) (lf 3514795) (lf 6778593349) (lf 6778593349)))) (node (node (node (lf 1597575) (lf 12101532530700077023300) (lf 3522847) (lf 1597575)) (node (lf 10551960982613777399822) (lf 1567303803656044572) (lf 3539285) (lf 10551960982613777399822)) (node (lf 15906349229) (lf 136904835670185) (lf 876572) (lf 15906349229)) (node (lf 1548349) (lf 136905708208312) (lf 13422362688) (lf 1548349))) (node (node (lf 319495) (lf 1053962173398220994) (lf 3326251) (lf 319495)) (node (lf 55528894275589) (lf 15504023779) (lf 3391845) (lf 55528894275589)) (node (lf 62125695688745) (lf 8855504637150434525356) (lf 876574) (lf 62125695688745)) (node (lf 69823350956091) (lf 139104999932092) (lf 131954818023496) (lf 69823350956091))) (node (node (lf 9961593105864873598982) (lf 6375989319) (lf 3178813) (lf 9961593105864873598982)) (node (lf 22542605918217) (lf 9076870068535266394310) (lf 3408249) (lf 22542605918217)) (node (lf 3959873587) (lf 70926084186161) (lf 11274731560) (lf 3959873587)) (node (lf 11806492703664705601584) (lf 70926621089857) (lf 16107044971) (lf 11806492703664705601584))) (node (node (lf 253959) (lf 22817767444) (lf 3211591) (lf 253959)) (node (lf 10994736881380318609442) (lf 128108608659625) (lf 3441023) (lf 10994736881380318609442)) (node (lf 846777897163456660) (lf 2056439) (lf 131953475846196) (lf 846777897163456660)) (node (lf 6778560517) (lf 3211529) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 4630585349) (lf 8560262142083443769540) (lf 3162407) (lf 4630585349)) (node (lf 811043) (lf 8523604059) (lf 3195229) (lf 811043)) (node (lf 4228243495) (lf 909419) (lf 17046683676) (lf 4228243495)) (node (lf 35738221977645) (lf 8523833435) (lf 16107044928) (lf 35738221977645))) (node (node (lf 891803995215036551) (lf 7315529805) (lf 3309875) (lf 891803995215036551)) (node (lf 125906229469349) (lf 55531981545509) (lf 3211631) (lf 125906229469349)) (node (lf 62125695672361) (lf 13503584177088541573198) (lf 2064414) (lf 62125695672361)) (node (lf 35738356146207) (lf 14093889002893577404510) (lf 15436906596) (lf 35738356146207))) (node (node (lf 417811) (lf 100949364644900102929432590) (lf 3350935) (lf 417811)) (node (lf 10920940888539839889416) (lf 9076870068535266164902) (lf 3506553) (lf 10920940888539839889416)) (node (lf 1482805) (lf 111225344864161882050265136) (lf 125355600674856) (lf 1482805)) (node (lf 565315) (lf 3195139) (lf 17047576702) (lf 565315))) (node (node (lf 118759605043336) (lf 16711885001) (lf 3457353) (lf 118759605043336)) (node (lf 3288703013) (lf 136904835915977) (lf 245776) (lf 3288703013)) (node (lf 1396149973036711974) (lf 2056371) (lf 524342) (lf 1396149973036711974)) (node (lf 918844288368394372) (lf 3211535) (lf 918844288368394372) (lf 918844288368394372)))) (node (node (node (lf 11074084997) (lf 8560262142083443753096) (lf 3309863) (lf 11074084997)) (node (lf 1859747) (lf 8523603999) (lf 3211615) (lf 1859747)) (node (lf 91277957943850287122137102) (lf 2056427) (lf 12080021534) (lf 91277957943850287122137102)) (node (lf 11658630518499585654812) (lf 17114833147) (lf 13423370312) (lf 11658630518499585654812))) (node (node (lf 11342520455) (lf 14832771277) (lf 3506485) (lf 11342520455)) (node (lf 8412490009117514285188) (lf 13134550210374361710628) (lf 3342703) (lf 8412490009117514285188)) (node (lf 62126769446929) (lf 132507192058063) (lf 1335350) (lf 62126769446929)) (node (lf 69823216705567) (lf 14093884496544365527102) (lf 136354743648356) (lf 69823216705567))) (node (node (lf 1946329093) (lf 62127843434569) (lf 3522881) (lf 1946329093)) (node (lf 8560118005452542083208) (lf 66527500738633) (lf 3219847) (lf 8560118005452542083208)) (node (lf 1387141674136125460) (lf 1085498367919587504) (lf 16912810024) (lf 1387141674136125460)) (node (lf 1630403) (lf 3293443) (lf 1630403) (lf 1630403))) (node (node (lf 10404369013426501148690) (lf 1794139) (lf 3244363) (lf 10404369013426501148690)) (node (lf 4094009381) (lf 132506789388489) (lf 16107044880) (lf 4094009381)) (node (lf 16711622825) (lf 17114783975) (lf 15301640246) (lf 16711622825)) (node (lf 4899528711) (lf 3178773) (lf 4899528711) (lf 4899528711))))) (node (node (node (node (lf 9518817198302440767492) (lf 44535120453701) (lf 3244315) (lf 9518817198302440767492)) (node (lf 51131384569877) (lf 1810525) (lf 3391829) (lf 51131384569877)) (node (lf 11879686309) (lf 136905372803273) (lf 13422362652) (lf 11879686309)) (node (lf 8254873627) (lf 25233924200) (lf 16643981366) (lf 8254873627))) (node (node (lf 73735) (lf 12175328519692063703106) (lf 3244331) (lf 73735)) (node (lf 55528894308389) (lf 122060556402896) (lf 3228003) (lf 55528894308389)) (node (lf 16040583343) (lf 139104396091597) (lf 13422362654) (lf 16040583343)) (node (lf 1564735) (lf 139104127525053) (lf 17047249022) (lf 1564735))) (node (node (lf 9887797121271134789636) (lf 1695823) (lf 3506487) (lf 9887797121271134789636)) (node (lf 96218610196615) (lf 1044961022799544484) (lf 3391859) (lf 96218610196615)) (node (lf 3691421747) (lf 140203773452495) (lf 16107462768) (lf 3691421747)) (node (lf 35738356260913) (lf 70927023808625) (lf 16644882552) (lf 35738356260913))) (node (node (lf 12147925125) (lf 16174948553) (lf 3293509) (lf 12147925125)) (node (lf 876589) (lf 66527500509225) (lf 3359103) (lf 876589)) (node (lf 846777897163571348) (lf 1007667) (lf 125356405981236) (lf 846777897163571348)) (node (lf 4899512325) (lf 3547567) (lf 4899512325) (lf 4899512325)))) (node (node (node (lf 1597587) (lf 12101532526851584983048) (lf 3178789) (lf 1597587)) (node (lf 303139) (lf 16980353243) (lf 3359063) (lf 303139)) (node (lf 3288719399) (lf 8855486620552901755048) (lf 16107044892) (lf 3288719399)) (node (lf 35738222026805) (lf 1121531562716496056) (lf 15301640256) (lf 35738222026805))) (node (node (lf 581639) (lf 1679437) (lf 3522863) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1876069) (lf 3457381) (lf 88255274378863047984037892)) (node (lf 35737416622097) (lf 1957999) (lf 1925150) (lf 35737416622097)) (node (lf 35738356211759) (lf 1139548160517701820) (lf 136352864600136) (lf 35738356211759))) (node (node (lf 10035389073414974177288) (lf 7449731143) (lf 3244349) (lf 10035389073414974177288)) (node (lf 26940786663433) (lf 9076870068535266394278) (lf 3424633) (lf 26940786663433)) (node (lf 92484965266054652776169490) (lf 62129722499121) (lf 11274813480) (lf 92484965266054652776169490)) (node (lf 1441222253865320508) (lf 1729453183866896448) (lf 16108052592) (lf 1441222253865320508))) (node (node (lf 450591) (lf 22817570836) (lf 3227975) (lf 450591)) (node (lf 1433773) (lf 136905372803303) (lf 3473791) (lf 1433773)) (node (lf 4228309043) (lf 2023651) (lf 136351522422836) (lf 4228309043)) (node (lf 97926681079912863791333380) (lf 3326217) (lf 97926681079912863791333380) (lf 97926681079912863791333380)))) (node (node (node (lf 2483200005) (lf 7969930299079227113608) (lf 3211559) (lf 2483200005)) (node (lf 1351843) (lf 6376087583) (lf 3244381) (lf 1351843)) (node (lf 3154436111) (lf 876643) (lf 286750) (lf 3154436111)) (node (lf 35738221977629) (lf 8523833403) (lf 2064448) (lf 35738221977629))) (node (node (lf 40134925950983) (lf 6241755205) (lf 3375413) (lf 40134925950983)) (node (lf 125905424130181) (lf 59930162274341) (lf 3244399) (lf 125905424130181)) (node (lf 35737416572945) (lf 13503521126143666798638) (lf 17046683678) (lf 35737416572945)) (node (lf 69823350956079) (lf 14093889002893577404478) (lf 15301697636) (lf 69823350956079))) (node (node (lf 1220629) (lf 14966972615) (lf 3375425) (lf 1220629)) (node (lf 10920940892388331929608) (lf 1908841) (lf 3539321) (lf 10920940892388331929608)) (node (lf 29140480991253) (lf 111225898279995991730552880) (lf 15436415016) (lf 29140480991253)) (node (lf 581699) (lf 3227907) (lf 16913399920) (lf 581699))) (node (node (lf 32437673631771) (lf 1777865) (lf 3490121) (lf 32437673631771)) (node (lf 4094042157) (lf 136904835915945) (lf 12080021520) (lf 4094042157)) (node (lf 12416622761) (lf 1859763) (lf 548918) (lf 12416622761)) (node (lf 1026932878448541828) (lf 3293455) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 13221568645) (lf 647245) (lf 3326247) (lf 13221568645)) (node (lf 1351717) (lf 12913288357382577569822) (lf 3318163) (lf 1351717)) (node (lf 11879702695) (lf 1941613) (lf 442398) (lf 11879702695)) (node (lf 11658617006051033448476) (lf 16980599003) (lf 15302418532) (lf 11658617006051033448476))) (node (node (lf 11342520453) (lf 15906513101) (lf 3522869) (lf 11342520453)) (node (lf 1368103) (lf 13134568226422339960868) (lf 3375473) (lf 1368103)) (node (lf 91882494649641645491191824) (lf 132507192058031) (lf 1335360) (lf 91882494649641645491191824)) (node (lf 69823216672815) (lf 1148555360443678942) (lf 16913301604) (lf 69823216672815))) (node (node (lf 3557007381) (lf 62127843418185) (lf 3547567) (lf 3557007381)) (node (lf 8560118009301034123400) (lf 66527500738601) (lf 3277179) (lf 8560118009301034123400)) (node (lf 1387137825643986964) (lf 1085498367919390896) (lf 139649252048936) (lf 1387137825643986964)) (node (lf 1859779) (lf 3318163) (lf 1859779) (lf 1859779))) (node (node (lf 33537051025429) (lf 6376104027) (lf 3293515) (lf 33537051025429)) (node (lf 3020201997) (lf 132506789388457) (lf 245788) (lf 3020201997)) (node (lf 4228358203) (lf 2039929) (lf 1884214) (lf 4228358203)) (node (lf 12027628456416746422278) (lf 3211543) (lf 12027628456416746422278) (lf 12027628456416746422278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a1cdc3190735 0x139425645dd8362 0x177e274848e895b 0x3b40df80c102e9) (w 0xf642078427015e 0x1c1e883d707a6 0x139e27484e68bc3 0x153a20dc4b90835)) (q (w 0x9dc2d7454f82ee 0xe741d645e384f2 0x179e18683908bcb 0x121624784e90909) (w 0xa9a2f4c4e508b1 0x121413745eb84ce 0x13141b5448584e6 0x5ec2ad44c587d2))) (q (q (w 0xf241dc45ed82ee 0xe740d183ac8bdf 0x17ce27284868be3 0x1f22fac5e90871) (w 0x163203ec285030e 0x9dc2d9418784ee 0x17de13b8526850b 0x17b42a5817d0add)) (q (w 0x17b61ce83aa8a97 0x1ca2fcc1b30771 0x45c0ba43ff87fe 0x51c0af411b8236) (w 0x17f619283b08bf7 0x158a1efc3df0809 0x127c23f44058a9e 0x153e07682270856)))) (q (q (q (w 0x9ca2ffc34301e5 0xf8c216460184a2 0x1394266442d81da 0x180e2fd83850872) (w 0x1002302c3690579 0x5dc2a644018992 0x139421c46078ac2 0x122c251843c8873)) (q (w 0x122e137815f087b 0x130c2444609828e 0xaf4137860b895e 0x17d62fa81d28c1b) (w 0x183e04b809901b9 0x133a308c31f0761 0xe0c22dc45b09a2 0x1332267c1d10707))) (q (q (w 0x185613786138be6 0x10ac0764617870a 0x18661bc838c8857 0x146628c85250021) (w 0x29c09c85f502c1 0x186e0bd85608a4b 0x111c1f2849104e5 0x111e1ce83be87cb)) (q (w 0x5d427684d10885 0x68c07944438772 0xfa424782728923 0x123e0d0849087d3) (w 0x5d2248c4c908f9 0xf8c1f044d1828e 0x9ac0f082c287c3 0xb6c05380d287c7))))) (q (q (q (q (w 0x18760d984d089db 0x187e2c781e50b19 0x11da1d1c3a301e5 0x79413544778946) (w 0xf641eb80068947 0x15f40f2857a87af 0x108e1f3842287b3 0x3ca224c3e70891)) (q (w 0xf9c21f46218192 0x27c0f082c687cf 0x109e21380ec887f 0x130223ec47d044d) (w 0x4e427644c18986 0x189608481668c47 0xb1223ac4c308e9 0xd9c1dc432b8656))) (q (q (w 0xf4c1e8800686cf 0xf4e261842087a3 0xf0218ec31d0745 0x17a424343a3873a) (w 0x10860bd838e8783 0xe22243c2790711 0xdec1c445e984ea 0x108613c84208c4f)) (q (w 0xee2314c42301a5 0xaea315c29d0372 0x592316c15f06d2 0xdb41b883ab0582) (w 0x153a317c391071a 0x9ba03cc07700f2 0xa1c153461f8c3e 0x12fe25f83568c63)))) (q (q (q (w 0xae2105c20b06ad 0x130c257460b8c16 0xdec175838e895f 0xe04309826c871f) (w 0x184e17385aa8987 0x592319c3250755 0xddc0b4463586ee 0xf861f0800686ef)) (q (w 0x14c231bc37d059d 0xd8231cc58500de 0x18940b4463b84c2 0x117622f845c8c4b) (w 0x742206c45f0819 0xc7231ec38508b6 0xc761e283c30686 0x7bc113849108c5))) (q (q (w 0xf241e685d8878b 0x175e1e685d68923 0x18fe29a806f0b11 0x19061d483730591) (w 0x190e295806f0afd 0x19162d881e50b7d 0x7da0eec1dd0405 0x76c0fa41f783b6)) (q (w 0x80e18d832c83eb 0x2ea05ec0970179 0xc4c19140bb812e 0xc8618983208637) (w 0x30a062c0910189 0x24c0a740918122 0x30e0ea81ee8127 0xce20a7c1d703fd)))))) (q (q (q (q (q (w 0xc5419a41ef862a 0xc8e18a833683ff 0x2ba155c3170555 0x23c05840af811e) (w 0xcb614c86008163 0x1a047c08f0bc1 0xf54003433587ba 0x1e1ed8006866f)) (q (w 0x3b219cc42501d9 0x10bc08e40ed8852 0xf562198092823b 0x622049c4350125) (w 0x11e411341898896 0xf7623d822687b7 0x89a212c47f044d 0x120c12a42278902))) (q (q (w 0x10a625382aa84ab 0xaaa217c4ab0555 0x129415544338952 0xdae263836a8557) (w 0xe6a21ac4df0735 0x13841cd444b89c6 0xe6e26c839a88f3 0x9520c4c4e90311)) (q (w 0x13941b5425589d2 0x102e22f840a86d7 0x4721fdc45f07f5 0x136c229411d88be) (w 0x105626d841488a7 0xf6a22fc4db08d5 0x136c15543db89b6 0xe6e26d839a8557)))) (q (q (q (w 0xcda235c4dd0929 0x137419c433789ba 0xf7626e83dc8673 0x118a20cc4c90831) (w 0x132423744638992 0x10a6264842888df 0x1a232c4b908c9 0x12e407640078972)) (q (w 0xfce24f83f281db 0x119a1fbc49f07ed 0x127c2384467893e 0xcd624f833488e3) (w 0xfe2212c49f0849 0x115420943f988aa 0x107e22a841e8827 0x421f7c45507dd))) (q (q (w 0x77c00841db83b6 0x11562cf801083bf 0x4223dc59d0021 0x168c008447f8b4e) (w 0x120e2bc80108903 0x8b2008c5a10021 0x24116400f801e 0x36006822c8013)) (q (w 0x10ba0efc09d03bd 0x254219422d812a 0xaae04a82aa885f 0x115204ac0950851) (w 0x150423d44298a86 0x11562a4847e8867 0x120a23dc5470901 0x1514008447f8a7a))))) (q (q (q (q (w 0x1206053862c8023 0xafa241c38303a5 0x18140ad4495814e 0x7405e449f814e) (w 0x127a00ec1690c4a 0x69224fc439095a 0xea41b183a10286 0x129617f83250762)) (q (w 0x129e15082a30019 0x12a6101810d0759 0x6e41c2845b039d 0x65c24144ab8792) (w 0x17c30a83868973 0x99c185821a898f 0x12ae0cb84aa8437 0x712264c33b06b9))) (q (q (w 0xe7422383c3024e 0xf3409e84ce824f 0xe0e1c185dc838b 0x133e2be82d90b09) (w 0x13662d982dd0b81 0x136e29482dd0a4d 0x13762be82dd0af5 0xe12254c4a90751)) (q (w 0x840b2445b88b6 0x91408582028043 0xdc41d583ad02ca 0x17cc137410b86da) (w 0xf0e1ce83c2848b 0xd4a26fc17301ad 0x34a1a9c313062a 0x138e15a84e1818a)))) (q (q (q (w 0xeb2272c2870c21 0x3b422844e98742 0x3422a40ed833e 0xee20cfc5d50012) (w 0x44c1dd41bd837a 0xc541db44518222 0x3ec19044558632 0x151618b82ba81f7)) (q (w 0xafa07dc23501f5 0xeb211ac2370476 0xed21bac16b06ea 0x17ba18ac319062a) (w 0xae22bcc1ad072e 0xc4c2a2459d8476 0x167e01281da8a8b 0x10a205ec3290179))) (q (q (w 0x10a6004800f001a 0x2222cfc0970b3d 0x27c15f45a1808a 0xc4c18b82b88b47) (w 0x17761cb83b68b4f 0x10aa2f0c341088d 0x167a300c12b0266 0x3c0cf459f801a)) (q (w 0x25c0b2419f8baa 0x3423d45d58136 0x59a23dc5cf001e 0xde41c440218042) (w 0x8405e81648713 0x861b683710756 0x2f62f984cd0709 0x1816003840300e5))))))) (q (q (q (q (q (q (w 0x1862308c3250751 0x84085461584f2 0x42e1bb82c68043 0x18661e884610185) (w 0xe2a312c24f029d 0xab4162438b86f6 0x7ec19682548c5b 0xf0a12ac5df0662)) (q (w 0x182c137432d86f2 0x191e13f826c8c17 0x148e2bb806f0a45 0xb322bbc43d02b9) (w 0x2d40b646498402 0xcec1df464b82ee 0x17c0ae43bf86fa 0x193e26683868c9b))) (q (q (w 0xb12328c2eb0c4d 0x48c1ad4653864a 0x19561ce86108247 0x74a32bc2df070d) (w 0xab4163445b88b6 0x193e2f9864e8cb3 0x7322bbc57704dd 0x4e41ab465b8366)) (q (w 0x197e020801c8cbb 0x1d210ec2670439 0x5a200fc01f0046 0x1d2011c0b500ca) (w 0xa8c2f0465f8cbe 0x2d40a881648bc3 0x3240a080de82cb 0x37e1be82cc8193)))) (q (q (q (w 0x198611d827f044d 0x424012c0250175 0x198e16280bb8586 0x199602d806107c1) (w 0x3ca171c2e30b89 0xeb41d4810d0316 0x173c004847a8ccf 0x52c00d860488f7)) (q (w 0x9a40ae8161028e 0x10ac03883348b9f 0x19a6124814e8c0b 0x145a335c64f04d9) (w 0xe3228bc53b00de 0xdf41d1453b84f2 0x9e41c8466d8676 0x19c613a83908cdf))) (q (q (w 0x73a339c37b090d 0xdaa33ac3c90372 0x6342724677872a 0x10be0ec842e89cb) (w 0x8b204ac1d90129 0x764155422d83b2 0x3ee1a780fa83b3 0x1982064c2f30191)) (q (w 0x5dc01142ab8626 0x95614c82548047 0xb46168836f05a9 0x952011c1530045) (w 0x29c301415384ba 0xb56007859e84ab 0x1252179c6130aad 0x12b424f84a309ca))))) (q (q (q (q (w 0xb741c384cd0be6 0x167e056815e869f 0x582301c5170c31 0x6341368613887a) (w 0x18661d483ab050e 0x5d2121c2430761 0x10a20c0c17f0302 0x68c1d844298b72)) (q (w 0xa4421441a38652 0x199c18e4329851e 0xa842238343021a 0x17941d483270852) (w 0x150c2dc85e10652 0x1094217410d873a 0x10a611f82028653 0x16e61ee849d053d))) (q (q (w 0x18a2d2c5a50ba6 0x18e28b83d107fa 0x18a1fec0f50161 0xd5a330c06b00e2) (w 0xed233cc10f0232 0x53a33dc395052a 0x2f4136467d88e6 0xa5414c854e817b)) (q (w 0x145c03c467f8a2e 0xf4628b83d080f3 0xcda003c517000d 0x145c1f043378a2e) (w 0xf5e28b83d687c3 0x10aa19ac5170669 0x145c216442b8a2e 0x109e28b8426885b)))) (q (q (q (w 0x153a19cc5170671 0x145c300454f8a2e 0x3b628b80ec8c03 0x19922e7c5170b9d) (w 0x145c30246658a2e 0xbdc18185b48a2f 0xcd420e80908c0b 0xc2417b85c48d03)) (q (w 0x1a161e883ea8d07 0x1a1e05783350821 0x172a344c2990775 0x89a1bcc37906f6) (w 0xc941b1468b87c2 0x906120824286c7 0x90e16880990c41 0x56c0ae80170d0d))) (q (q (w 0xa640fd827285a3 0x7f4332822c8c43 0xffe19b83fe8d1b 0x1a3e07780f10349) (w 0xc8a031c05300c5 0x65c32641138226 0x1a460f1868a8c9b 0x53a019c03303b9)) (q (w 0x135a237c47d08de 0x14ba314c6570c52 0x1c4345452f80de 0x14be29785828d27) (w 0xb0a2c1c3e10cf9 0x196a012c2c5004a 0xfa4265465b8792 0x139c1b3817487d3)))))) (q (q (q (q (q (w 0x5d626b84cb0892 0xaea1f4c3e90701 0x11ca15dc0fd020a 0x1a1401d467d87c2) (w 0x1a5621684bc8d0b 0xaf234bc09f02c1 0x9ca054c0a903da 0x78430b46998492)) (q (w 0x1a7611983588d37 0x6b60db81ad0855 0x127a34fc24f044d 0x1c41eb46a183ca) (w 0x1a9612783568d47 0xf6c353c4930519 0xac01880d68d53 0x92c1ab402b829e))) (q (q (w 0x6640d6403184a6 0xbc03146ab8906 0xe1c26585df04e6 0xccc27146ad8a46) (w 0x1541ca867b098a 0x11cc19b83dd083e 0x754273802b08da 0x1a643524333805e)) (q (w 0x177c13983530666 0xac33486a48667 0x9cc01783e108e6 0x132c2ef84d70846) (w 0xae1c384d30982 0x19a2236c2210519 0x180c13544e38cfa 0x7a42ce826a8cfb)))) (q (q (q (w 0x3ac1ea84c48b3b 0xdf422340eb8632 0xf3428743d58676 0x1a96110814e8d33) (w 0xa642eec1130bb9 0x109c357c3c9035a 0x3ae18b80ea8d63 0x177625b85dd084d)) (q (w 0x312359c5e50b15 0x1ad606a80d9021e 0x24e05880e50125 0xd8a05fc0bf05a5) (w 0x38c06242d385fa 0x1ad41fe80b101ae 0x3f40e181ca86c7 0xff405880e501c6))) (q (q (w 0x105c20883628387 0x1ad235bc337066a 0x11e426246b9883e 0x3541fe80d68d77) (w 0x5410486028d7b 0x1b0610f85828d7f 0x18f2361c1d70b05 0xf2430086ab8d56)) (q (w 0x105c35a46c58af2 0x1b2608786c78672 0x58235cc6b9044d 0x1a7a055c1950156) (w 0x6b42f783bb0502 0xc8a34fc3350792 0x11c425d86010666 0x19ec2fc81b7029e))))) (q (q (q (q (w 0x139c2bc83c90bde 0x8842ef8273005e 0x132c14082890a0a 0x134c26084d70846) (w 0x7940f68237070e 0x148c21286c48667 0x1b2e03585748cf7 0x15d4366c06f0a41)) (q (w 0xf6c33d86a68d9f 0x6e428f467b8a46 0x19ec12786890366 0x8dc27386cf0792) (w 0xe1c26585df04e6 0x17cc137826d0666 0x160a199c387099a 0xbc291850300d6))) (q (q (w 0x88414485df04e6 0x7940f683870996 0x8dc291846e8cf7 0x9bc0f2802f04da) (w 0x1a261c384cd0be6 0x1a9e17882670429 0xf642c2857f04ee 0x1b4e0f083cd0da3)) (q (w 0x784369865d0da1 0x7e426984c10aea 0xe1c26585df04e6 0xbc429546d1855e) (w 0x18e413b8267042a 0xf341a846d38a4e 0xe741d4831f0da6 0x7940f085210a6e)))) (q (q (q (w 0x1304368806f0c7e 0x9240fc828709a6 0x9bc33d8689049e 0xccc26685f304da) (w 0xe1c26585df04e6 0x19ee1e6865c8667 0x1542c146898ada 0xc641118317098a)) (q (w 0x148c0f681e50666 0xbc26685f304de 0xe1c26585df04e6 0x1a94362828c8667) (w 0x119c231845f092e 0x8dc27380c308c2 0x118e2ef8273005e 0x11f4207841906c5))) (q (q (w 0x1ac1b146a587b6 0x89c209841f07c2 0x1b560fd82090da3 0x1af2365c6cb0c05) (w 0x104436bc4c502e2 0x1ac1f08335045a 0x82436882810aea 0xbc11b86cb03f6)) (q (w 0x103c20f83628d97 0x1314368c1d9045a 0xffc23180550412 0x139c291862b0bf2) (w 0xf242ef8273005e 0xa0436a84628db3 0xbc11b85230db2 0x148c36585df04e6)))))))) (q (q (q (q (q (q (q (w 0x177c13984d70846 0x312231c3870996 0xeea36ac339082e 0x11c436a81b30c4a) (w 0x15e41e481330c02 0x36406a810f0d9e 0x118c0f380150036 0xbc27384d70846)) (q (w 0xe1c26585df04e6 0x70c07484e088c7 0xec26281370736 0x53c1b1842f0442) (w 0x1ac034846700aa 0x114c291802f0c06 0x104c230845f082a 0x8dc061846907de))) (q (q (w 0x131414086a48387 0xd8e35b80550da2 0x8b420882810dad 0x1ac1f08335044e) (w 0x70c0fd820906c6 0xbc11b85230d96 0x159c32a856c8387 0x140a1b1c5710ae6)) (q (w 0x6ac04643ef8512 0xa34039804b00f2 0x153c249840107f2 0x148c1ed847d044e) (w 0x6ac03b808c8097 0xce41ef828d00e6 0x1ad420b841d08d6 0xbc1f7804b04a2)))) (q (q (q (w 0x4cc09b80d5021e 0x11c4217404b81b2 0x884140814f098a 0x1bc09c86d280f3) (w 0x6c06c86cf0096 0x70c00181e7002a 0x135c206842308ba 0x9cc0fc823703c2)) (q (w 0x118c1c384cb0bbe 0x79c0fd868a8097 0x9b4025826e8387 0xccc1c384cd0be6) (w 0xce61e483148097 0xd4e1e6813906a5 0xd4c2e686550ba1 0x130427383390ba6))) (q (q (w 0x17cc136828709a6 0x164c1c384cb099a 0x12e199804b0b6e 0x18a2199c3e10d3d) (w 0x14221efc4270146 0xc7c2d143ef8caa 0x1a2a1fcc3b106ea 0x100602e82890516)) (q (w 0xffa209c3c90d9d 0x634281805d0cea 0xfe420ac0530a46 0x1174134828700ae) (w 0xbc26684ad09ae 0x132c02585df04e6 0xcca1fcc6cf070e 0x167405482bd0146))))) (q (q (q (q (w 0x148c1fc85f906ca 0x12b42f9805304d2 0x177c139802f099a 0x139c0258413062a) (w 0x2a636783870996 0xed419782cd0afd 0xdb41b983930582 0xaf61d683b106ea)) (q (w 0xb06009801701b1 0x15c20a82bd0af9 0x139c26b845d050e 0x177c139802f03f2) (w 0x12c20983870996 0x44a054c0a90d9e 0xb0409c81330d2a 0x93c08c84010d5a))) (q (q (w 0x148c0d983bb02ea 0xbc26b842300a6 0x15e418a85df04e6 0xaf61c384cb09ce) (w 0x1b3c15e80a90b11 0x1b1a054c04b0826 0x5c160812b0266 0xea15ec02f0026)) (q (w 0x31430080d700a2 0x7ec04681b50356 0x3ac200824904a2 0xcd400383ed082e) (w 0x21404083ff066e 0x14c291850300ba 0x135c1fd840d0846 0x132c2ef8273005e)))) (q (q (q (w 0xc5c262403b870e 0x1bc27f42cd8632 0x13d21bac03b062b 0x28c11643b1826e) (w 0xb3406984c5084e 0x6bc0b7817308f2 0xa2404381cb0352 0x17419a83d707c2)) (q (w 0xec21dac02f00a6 0x177c13983b500de 0x132c26b845d0846 0xec1ba8523070e) (w 0x2a602580a90d9e 0x1b142ba43b182aa 0xcd4273815501d6 0x177c139802f000e))) (q (q (w 0xf1c19143ed8a46 0x8841ca83b9077a 0x6cc300863c877b 0xfe619c85790792) (w 0x1482209c1e3044d 0xcd41f6806f07f2 0x9ac00c806300a6 0x148c1d884cd0be6)) (q (w 0x139c2ef8273005e 0x55402583870996 0x2840ca81608763 0x3640e3836687db) (w 0x5400d815f02c2 0x34c08c842687f3 0x7341dd8159032a 0xcd41ff86010372)))))) (q (q (q (q (q (w 0x148c030805b07ae 0x8dc1fc8332882b 0xcce1e4826f07da 0x109c30081950cb5) (w 0x1b121f6c3d7066a 0x148c15e8063066a 0xaf62bc8053005e 0xaf41fcc06f0a39)) (q (w 0xec4025856b0ac6 0x9cc27384d70846 0xaf61c384cb0bbe 0xec605080f702c1) (w 0x109a0dec3970379 0x89a228c3b108a2 0xeec1dc824f072a 0xda415d86be88a7))) (q (q (w 0x2840af816101b2 0x114422981c1084e 0x27c32041bd837a 0x187c10483250d6a) (w 0x16420e0c1e10b1a 0x16540e082770d4e 0x108c19981bd078e 0x139c25684d707ce)) (q (w 0x8dc0f0828703f2 0x13342f9826d04de 0xcdc20b83e107ae 0x132c2ef8273005e) (w 0xce42c941bd870e 0x148c0de83fe8383 0x7042ef8273005e 0x6f61c384cb09ce)))) (q (q (q (w 0x4ac0e3842d08a5 0xe5412786a8838f 0xcce1e485ef0776 0x30c10480c501ad) (w 0x6b421384670832 0x19340e38333036e 0x2842ba85790792 0x52c0af815d014e)) (q (w 0xf9c2118523037a 0x177c139802f09ae 0x8dc26584e70382 0x13342f9826d04de) (w 0x6ec1de41bd870e 0x180c04781c301d2 0xf8405380a1097a 0x11240a3806b0bf6))) (q (q (w 0xbc27384d707ce 0x8dc26585df04e6 0x13342f9826d04de 0x70429181bd070e) (w 0x6f61c384cb09ce 0x3540a480f70d91 0x71e0af816101b2 0x6f405280150bf6)) (q (w 0x135c1f3842304de 0x9cc01784cd0be6 0x132c27381c10bbe 0x4140ce41bd870e) (w 0xafe25682bf093e 0x15d42bc83c90829 0x70426b842308ba 0x177c139802f09ce))))) (q (q (q (q (w 0xce60de83870996 0xfb21dec05f0a09 0xef42bc861d0182 0x135c224845d0a46) (w 0x7042ef8273005e 0x1841c384cb09ce 0x6f419c82bd00b6 0x79435b41bd857a)) (q (w 0xbf410a41c18032 0xc8210ac27704ce 0x29c2408161020a 0x29400a81c6857b) (w 0x1254272849e838f 0x82435a433984d6 0x1056028868487db 0x3dc081841981b2))) (q (q (w 0x28404741038a46 0x1b1a228c0a7028e 0x18fa087c10f0762 0x5fc1dc41bd837a) (w 0x19542c2417f872e 0xee62c583d90763 0x4b406b811906a9 0xcec15680de88bf)) (q (w 0x176c2df85c905d2 0x117c1e783b90bae 0x131418d81490856 0x70c103842f0502) (w 0x28435f8603040a 0x135c21184cb014e 0xa1c1c384d30982 0x12cc19a81f9046e)))) (q (q (q (w 0x23206fc3e109e6 0x67408b81150106 0xf341a684ed0856 0x180c24082bd0576) (w 0x5841f683690292 0x113c20b80df02be 0xf5c19b83350966 0x108c29183ff07c2)) (q (w 0x12b426b83e7081a 0x17cc136826f046e 0x177c139802f099a 0x1622041c3870996) (w 0x52c0ae818d0d66 0x71c04140df850e 0x177c13980df005e 0x17cc136826f0996))) (q (q (w 0x135c21183e7099a 0x19542e64083870e 0x20e2c0808281bf 0x109c22f83b90b11) (w 0xa04262831b0292 0x8140e18207085e 0xcd435f86030966 0x29c05083e107ae)) (q (w 0x8dc1438523014a 0x109c096802a822b 0x180c24082bb0642 0xcdc259841707da) (w 0x12b421183e107ae 0x17cc136826f046e 0x177c139802f099a 0x5241b481610996))))))) (q (q (q (q (q (q (w 0xe1c26b83e702be 0x35408780d88057 0x57c0a4802b002a 0xf9c2118523022a) (w 0x9bc26984c109ae 0xbc26685f304da 0xe1c26585df04e6 0xd641dc402b8106)) (q (w 0xc7c03c8205040e 0x784143857d0592 0x162414084c50552 0x43e09580a7013e) (w 0xf6c23281fb0185 0x8dc14684930932 0x131404a8426822b 0x63c08a8281021e))) (q (q (w 0x28405385230c9a 0x6740ec844c821f 0xca20e3c281098a 0x4fc06b41d983f6) (w 0x7bc062804f06a2 0x107c023804d0636 0xfdc21884b1096e 0x10bc04a822d07e6)) (q (w 0x3a403c8209040e 0x88414081c7098a 0x1e611b8523022a 0x7ec0ec84250d75) (w 0x71e21784c4818b 0x30c23084670736 0x1e41448193018a 0x57405380a1021e)))) (q (q (q (w 0xc0a5806902be 0xf9c21185230056 0x134c26084d707f6 0x17cc136826f046e) (w 0x177c139802f099a 0x160404183870996 0x71a001c1bd0096 0x19542c5402b8502)) (q (w 0xd5203cc57d0a1e 0x3a410981ef01a2 0xa34225823b0466 0x1a342628281079e) (w 0x12f424d805f03f6 0x20e0ab826909e6 0xb2a062c05f0a05 0x180a068c32505fa))) (q (q (w 0x7661f6810f8d82 0xf3c18d845f084d 0x78c23e84c50732 0x7ec10482070d1a) (w 0x1ad20abc1570142 0x31400142bb8d0a 0xa1c05483628637 0x22c0444329837a)) (q (w 0x66407f808b8396 0x10440ec80b107fa 0xffc19b8335082e 0xca4135801900c6) (w 0x14c1e6831b0a46 0x102c211845d0006 0xbc26685f309ae 0xe1c26585df04e6))))) (q (q (q (q (w 0x15a40d3866c83b3 0x15c42b68251011a 0x2a404084010ae6 0x103402981bd0a46) (w 0x177c139802f09ae 0x109a1a6c3870996 0x35a0d5c1ab036a 0x23402481170d0a)) (q (w 0x72c0c8807f084e 0x12629183d70356 0x180409b80770b41 0x128c0f480490392) (w 0xfc4075834d04d6 0xffc1eb8335000e 0x148c00b80a300c6 0xc02983cd0636))) (q (q (w 0x102c206842308ba 0xbc26685f309ae 0xe1c26585df04e6 0x2a42b0407783b2) (w 0x10c045407f8636 0x36402486850332 0xaea021c0530a46 0xcdc20b8043026e)) (q (w 0x128c00c806307fe 0x1dc2a2807f04d6 0x177c139802f03b2 0x103420585f3095a) (w 0x132c029845d0846 0x148c1c384d7099a 0x702021c31b0006 0x10c36740778412)))) (q (q (q (w 0x16440c386a68087 0x11b203fc5950b1a 0x2362c1808b843e 0x4fa054c3650311) (w 0x105406b404f809e 0x18402f808c822f 0x9aa046c6650936 0x148c03b803b8076)) (q (w 0x4fe0c881ce80ef 0xf5c02481ab0c02 0x120a024c523066a 0x3ac02481330332) (w 0x148c35683ff000e 0x1034211845d00a6 0x177c139802f09ae 0xea024c3810996))) (q (q (w 0x14c03b80490032 0x17cc26b84230006 0x177c139802f099a 0xc6c02183810996) (w 0xee29181168007 0x70a001c0030ae9 0x9bc05382370056 0x51c16685fb04da)) (q (w 0x134406682128057 0xa340d482330087 0x1a3426282810896 0x9a424d8147014e) (w 0x34c06084268093 0x7240ca818f00ef 0x472075c14702b6 0x18040d780c10236)))))) (q (q (q (q (q (w 0x78c0e183990a2e 0x124346826b098a 0x11240fd81ff0056 0x135423b84cd0be6) (w 0x12f419a84cb059a 0x135c1f3864d07c2 0x2840538147070e 0x9bc11b8602822f)) (q (w 0x22c33e411b84da 0x7062c18187843e 0x193407580a7022e 0x135c1f38423079a) (w 0x51c16684cd0be6 0x126c1eb83870996 0x29c04140eb87c2 0x7660c1844a8107))) (q (q (w 0xdf405f41ff8502 0xc442ed85c90302 0x1a34157834f057e 0x56c0ff84c50552) (w 0x9a41e7834b0106 0x1124266852306fe 0x135423b84d707ce 0x51c0fc84d30982)) (q (w 0x113c27983870996 0x109a041c05f040a 0x131406080f70306 0x10bc06a80d902b6) (w 0x9ac251820902ae 0xf9c211802b0106 0x130426685f309ae 0x132c0a382cd09a6)))) (q (q (q (w 0x12cc19a83d7070e 0x148c07583e109e6 0x17ec053811a8107 0x55e087826a817f) (w 0x148c1f0849b0381 0x20c1de80be8383 0x1c4035852301d6 0x13342f984d707ce)) (q (w 0x2942fd4083870e 0xac08d40a580c2 0xae052833504aa 0x9ac0e6820909bd) (w 0x45c0ac80490272 0x11dc211844908ba 0x17c05283e109aa 0xf9c26685f30056))) (q (q (w 0x132c035807109ae 0x180403b4049870e 0x51c0ad8195031e 0xb34211804900ef) (w 0x29419a83d7028e 0x1ac03884d707ce 0x1342024c3870996 0x61402140bf819a)) (q (w 0xa04146844b0466 0x10e02f849b04d2 0x304268811101ad 0x78c11383990a2e) (w 0x284021826b0412 0x82406c404383f6 0x7fc0ce826b01ee 0x51c021815b0306))))) (q (q (q (q (w 0x104c135404380be 0x1a3402184c481d7 0x10e2278147059a 0x84a088c20b01b1) (w 0x7bc08880cf01f6 0xafc19080e90302 0x1a8424a8235020a 0x10c05381e50946)) (q (w 0x108c22481fb0092 0x130426a8477095a 0xf8425e84b309a6 0x17c05283d7089e) (w 0xf9c26685f30056 0x132c035807109ae 0x126c0c34043870e 0x17c0e0404987c2))) (q (q (w 0x416291841881f7 0xd4408280cf009d 0x6040c184c50562 0x40c023819d01d2) (w 0x19a40f4824f04a2 0x56c03b826b0b06 0x17cc07d80a7011a 0x11cc19a8147059a)) (q (w 0x113c21883f107c2 0x10c02f852307ae 0x148c05280830056 0x108c224807100d6) (w 0x17cc26b83fb07ce 0x134c26084cb099a 0x72c1e7402b870e 0x81c06b835502e6)))) (q (q (q (w 0x7bc200826b0412 0x38c07380fd0202 0x108c22e80b107fa 0x130426685f309ae) (w 0x13cc25e838709a6 0xcd40fd841107c2 0x1002021c07100d6 0x8240b8826b059a)) (q (w 0x1312023c0d901a6 0x13e0b8808900fa 0x8240f180d5008a 0x72409b832904d6) (w 0xfc4205806f079a 0xcd421783d7080e 0x1ab40fd8043008e 0x9cc0de802b0096))) (q (q (w 0x108c26685f30bbe 0x132c035807109ae 0x1162918003070e 0x78c2628399044d) (w 0x1004213826b029a 0x1141e7812d0b26 0x10bc1f084f307ae 0x7ec0218047066a)) (q (w 0x6f4015804b0d5a 0x13342f985df04e6 0x1ac03884d70846 0x148c00183870996) (w 0x4cc09a83ce808b 0x108c0218047008a 0x1ab426685f309ae 0x13cc0de802b0096))))))))) (q (q (q (q (q (q (q (q (w 0x1ac291807107c2 0x132c2ef827303f6 0x1002021c003070e 0x1160f284a30b4e) (w 0x1ac29181fb0086 0x133425685f300e2 0x9cc015804b0d5a 0x6f41c384cb0bbe)) (q (w 0xed40ab40438006 0x135c211845d0996 0x1ac1c384cd0be6 0xf3a041c52300e2) (w 0xca2046c1370276 0x177c139802b079a 0x6f400183870996 0x87c301826b0d9e))) (q (q (w 0x9cc26685f30b06 0x1ac1c384cb0bbe 0x10c00180710a46 0x5c408e8426819f) (w 0x72a06bc14d02de 0xf8422581850306 0x884035852300e2 0x109c0c881ca81d3)) (q (w 0xad406980c102e6 0xf5c06b80e9098a 0x1b0c128824f0446 0x1ac0388043019e) (w 0x117421183b504d6 0xac02586ad09ae 0x6f426585df04e6 0xe1c26685f30a46)))) (q (q (q (w 0x5cc0e540438006 0x10c051819901a6 0x1ab426b842308ba 0x177c139802b0096) (w 0xc0de83870996 0xea431f4043819e 0x9ac26282870726 0x1a1406c82b70566)) (q (w 0x135c21184cb0a46 0xc7c1c384cd0be6 0x1460428050819f 0x10c06bc6cd0005) (w 0x23403784f48087 0x1c41f084f30086 0x6f4001806b0a46 0x82402786bc8087))) (q (q (w 0x3fc073840104d6 0x101c02380b101fa 0x148c19a841107ae 0x18041cc81c2808f) (w 0x1af40b882cd098a 0xca4135820903c6 0x10bc02384110272 0x1ab40fd8523066a)) (q (w 0x9cc0de802b0096 0x102c26685f30bbe 0x1bc03884d70846 0xc1c384cb00d6) (w 0x3dc07c8088809f 0x131403e8399084e 0x70c35e80c102e2 0x1004135820903c6))))) (q (q (q (q (w 0x10bc023804f0b26 0x102c211806f03f6 0x1ab426685f309ae 0x177c139802b0096) (w 0x101c0de83870996 0x1ac19a841107ae 0x11e00180710a46 0x132c2ef810f04e5)) (q (w 0x1c4291806b070e 0x1314072844a809f 0x41421781710162 0x100412482510076) (w 0x9ac04282890b26 0xfec2118083009e 0x9cc26685f309ae 0x1ab41c384cb0bbe))) (q (q (w 0x1ac19a841107c2 0x55a027c0710a46 0x1ac29181390652 0x13c26685f300e2) (w 0x9cc015804b008e 0xc1c384cb0bbe 0x112023c6cf037a 0x1ab42c1804583f6)) (q (w 0x1c426685f3095a 0xac025852300d6 0xe1c26585df04e6 0x13e02381bd0006) (w 0x5cc0d781a907bd 0x93c1ab807f0c7a 0x78402782230492 0xf5c0fc84d30982)))) (q (q (q (w 0x1ab402380450086 0x9cc0de802b0096 0x17cc25684cb0bbe 0x1ac0388387099a) (w 0xae2027c5230006 0x28c06784270152 0x414060817302e2 0x92412880510076)) (q (w 0x21c04280810802 0x108c027826b0b4e 0x1141eb84d707f6 0xac02586ad008e) (w 0x132c2ef8273037a 0xe1c26685f3095a 0x148c001806b00e2 0x18040d4813e8077))) (q (q (w 0x88c06b8523066a 0x10c26b845d0b06 0x12c3568047008a 0x177c13981bd0056) (w 0x13342f984ad0996 0xc0358071070e 0x1b3a01dc03b0a46 0x64135805d06ea)) (q (w 0x9cc015804b0076 0x17cc0de84cb0bbe 0xe0018387099a 0x1902015c3b10af9) (w 0xc942fe818d0d2e 0x78c0fe81c28077 0x111c0c585fe8087 0x25c084836f063a)))))) (q (q (q (q (q (w 0xc9417e80d10586 0x116297839d0c66 0x11e113806d0cc9 0x12e14d829703c6) (w 0x11e14d8297008d 0x17c29181e909fe 0x12b42f98338809f 0x12b40538545009e)) (q (w 0x352027c387099a 0x13c2c44051804e 0x1460168050809f 0x2840ac81ad039d) (w 0x20602f84fe80fb 0x20e02f829d09fd 0x16242c2803b0af9 0x9b4137828703c2))) (q (q (w 0xf5c258403b818a 0x8d40f6814b057a 0x29c136826f02be 0xec0538051009e) (w 0x17cc25680030846 0xe1c26b83e7099a 0x12e4354403b8a46 0x9b41378647046e)) (q (w 0xf3409c803106a6 0x8c411c8358809f 0xc402583c5010b 0x1a72025c29700c2) (w 0x9ac044c6a90476 0x17c01882970096 0xc413f80888097 0x148c025851e8113)))) (q (q (q (w 0xf341a9804f0272 0x13342f980030a46 0xec1c384d30982 0x12e1be857e8077) (w 0x84201dc03b0ae9 0xa74290404f806e 0x28e0a583e0811b 0x12040af81ed0556)) (q (w 0x2a6053826d04de 0x7b40a5829b07fd 0x148c137815f0152 0x11c1ff40a9814e) (w 0x16c030854503d2 0x13342f984ad0152 0x29c028852307ce 0x11e1c384d70846))) (q (q (w 0x9ac11a827f0519 0x17c332849b008e 0xec05380510152 0xf9c21180030a46) (w 0x133425685f309ae 0x1ac1e8403b870e 0x11e11b828d0926 0xcd42288435038d)) (q (w 0x11240c9806b000e 0x1c426582cd014a 0x17cc0a3815d0c8e 0x135c1f385fb099a) (w 0x9bc3238047070e 0x29426685f304da 0xe1c03884d707ce 0x6a405f8210808f))))) (q (q (q (q (w 0x112c126824b0092 0x2a614184a1053e 0x131405483c900f9 0x11740378077045a) (w 0x13342f984230892 0x132c16684d508ee 0xf5c19a866500be 0x51c038804700b6)) (q (w 0x135c1f380a50a46 0xa0c0e3407d870e 0x61422540a9828e 0x51c268822d098a) (w 0x56c0ec84c48163 0x84405880cd045a 0xa7c126824b0092 0x2a4024c4a1028e))) (q (q (w 0x16c19a866500be 0xe5c0c440a980de 0x2840ac808f0376 0x134081408f828e) (w 0x13140c1819d01c6 0x23c0ad804d845a 0x1ec11381e30462 0x1bc05482950532)) (q (w 0x199402f8147059a 0x1c20483d1089a 0x148c02d833707ea 0x17c03780488143) (w 0x132024c05b0cca 0x23c0ad8271041a 0x8cc024829d00f6 0x9ac13f828d0116)))) (q (q (q (w 0x108c224807d0142 0x11dc26685f307f6 0x17c26582cd09aa 0xf4422686650936) (w 0xcdc1fa80070812 0x294001804700b6 0x51c03884d707ce 0x11e291803b070e)) (q (w 0xcd41eb80770779 0x11c05385fb00b6 0x51c05282cd00e2 0x108c26585230076) (w 0xee1c384d707ce 0x89c201829b00e5 0x1842918665000e 0x1541f0400780b6))) (q (q (w 0x5429186b8808f 0x148c11380470036 0x8dc32384d70846 0x13342f9826d04de) (w 0x106c35a4047870e 0xffc201801b002a 0x11c14d805500e6 0x9bc26b84230a46)) (q (w 0x11e1c384cd0be6 0x13a024c4110125 0x1094061824d0496 0x4028804908ce) (w 0x191c11b8047000a 0x17cc23b826d04de 0x135c26684d50846 0xec0018523070e))))))) (q (q (q (q (q (q (w 0x5435a40058b02 0xa7c03483e10036 0xf74113841d093a 0x222023c237084a) (w 0xfbc01586990272 0x12614385230b16 0xf34026c3b10b15 0x13c32e804c809f)) (q (w 0x92c12985890afa 0x11e1438523008e 0x13e1e481370d55 0xc028c29d0a3d) (w 0xb3426b8423008e 0x134c26080050996 0x9b413780030c8e 0x11e1c384cd0be6))) (q (q (w 0x1af406184670821 0x92c013802d0422 0x1af2013c001049a 0xf142088037005a) (w 0x60008027084a 0x8dc00080470ae9 0x17cc137864704da 0xb3426a8477099a)) (q (w 0x135c21184cb000a 0x148c001803b070e 0x9e0d3863c800b 0x120a016c04d0af9) (w 0x4e41e68049010e 0x134c260802d06a6 0x1a2a016c287070e 0xde14b829b0002)))) (q (q (q (w 0x17642d982850bd5 0x16401b81e30056 0x160400c852300f2 0xda015c2930b12) (w 0x161201bc01900a6 0x1162be857b008a 0x8540cf825906b5 0xa3c19282fd04ce)) (q (w 0x1142e085d90b66 0xac01b822f03c6 0x162414985230b02 0x21401b402b83c2) (w 0xac1a98139079a 0x11dc26b84230a46 0x9ac26984c109aa 0x13342f98589005a))) (q (q (w 0xae2ba851f070e 0x1002016c3730585 0x144015403780b2 0x16002803b0006) (w 0x123c1be8349088d 0x18442a385c50057 0x14bc1ce83ad0a52 0xc9417482c2808b)) (q (w 0x17042e585d9055a 0xf340184047808a 0xc614980470272 0x16e42db835301bd) (w 0x1802023c0310b4a 0x36409981390d5e 0x12ec1f0801b002a 0xa640008425044e))))) (q (q (q (q (w 0x6cc1e4806b08aa 0x139c26b8423008e 0x130426a84770996 0x1642023c1e109a6) (w 0x14bc2f2853f0056 0x12614985370057 0xea42c783250b29 0x540b880d4809b)) (q (w 0x1ac26283e10036 0x5406a4055885e 0x1ce03583e10036 0x5406c81350099) (w 0xe5c1f0867f0036 0x30402a806b0726 0x4212822700e6 0x12429682990a46))) (q (q (w 0x135c21183f9008e 0x191c26a84770996 0x9b41378237050e 0x1bc1c384cd0be6) (w 0x603785350a46 0x5609c83cd0c79 0xcda023c0130425 0xfe4002404980e2)) (q (w 0x5bc00a404d8076 0x1561168045098a 0x14a4164836f024d 0x27c0b581a1074e) (w 0x5340b8860101a6 0x8b402a84c5028a 0xcd41f081e100ae 0xa4c00c852300a6)))) (q (q (q (w 0x1c426b84230006 0xa0c29b83870996 0x12202ac003044a 0x15414f849d00d6) (w 0x15600c80030a46 0x34004800f0a31 0x1ce2978291051e 0x78402a82470062)) (q (w 0x41c384d30982 0xc01d800500de 0x17427f4031809a 0xa7c24e804900ab) (w 0x17cc135805304fe 0xe1c291806f099a 0x11429b40778002 0x1dc12582530cf6))) (q (q (w 0xa4c018826b050e 0x134c26084cd0be6 0xec002806f070e 0xeda018c04d0006) (w 0x4cc08986b10632 0xf5c19a863d0256 0x12425a8071002a 0x132c27385230032)) (q (w 0xf240d9806b0532 0x21c0e74019870e 0xe5c07681ce808b 0xb342ee8095098a) (w 0x354095813302e2 0x198400980170582 0x641358015008a 0x148c14c81b30792)))))) (q (q (q (q (q (w 0x17cc26b842308ba 0xe1c26584e7099a 0xc429a40018002 0xec002806f0002) (w 0xd1c23d40018006 0x561be84470676 0x123a00cc52f01e5 0x14bc00440318a5e)) (q (w 0x36297800c8013 0x129a007c52f001d 0x14bc33340498a5e 0x1de29782d4809b) (w 0x148203cc52f0485 0x32c002806f0002 0x1611980468003 0xd4c2e183d50b99))) (q (q (w 0xa5c23e407b8ba6 0x7a429185210536 0x148c0f6806b0d46 0x195c26685f304d6) (w 0x32c00185750002 0x21601b826e80fb 0x158c2cb802b0b31 0x1f414382930076)) (q (w 0xc04680cb0006 0x98c101402b8196 0x17c415383a904ce 0x3c23f407d873a) (w 0xf3401340878012 0x1b41eb40278272 0x7b4136850300b2 0x9ac0f4829b08fa)))) (q (q (q (w 0x41c384cd0be6 0x32c2918003052e 0x99c34440898a3e 0x12c093408d84b6) (w 0x162c025c5e50342 0x2242c482870526 0xa9a047c0cb0006 0x1582046c277011a)) (q (w 0x23e065803b011e 0xa2c212804f09e9 0x22413f85230a06 0x32c0018299053a) (w 0x16e2027c02b011e 0xa6c29a408980de 0x3c0068010811f 0xa4400a80118012))) (q (q (w 0x1f42934093851e 0xabc14980930bee 0x19ec12384a30c7e 0x7a42dc824b04a6) (w 0x426685f304d6 0x134c26080030a46 0x256065802b070e 0x24c04a808d0ac9)) (q (w 0x92c129867b0a6e 0x148c01d85b9048e 0x134c26080030526 0x9ac0f484a30c7e) (w 0xac1c384cd0be6 0x52046c0010196 0xdf414883c3004e 0x17dc293852b00fa))))) (q (q (q (q (w 0x14dc28e82af0526 0xc01d808d04fa 0x17cc00084a30c7e 0x32c0158387099a) (w 0x13a013c04f00de 0xdf4093407d80de 0x2362f281a10a56 0x9c143807d0a6e)) (q (w 0x32c00182930c7e 0x32c01d807d0a3a 0x7b40f48692804f 0xa6414a80010a46) (w 0x32c013806b0006 0x5c11a407d809e 0x9bc02286a90cc2 0xf240d9807d04d6))) (q (q (w 0x13c01382950532 0x133422e85f3095a 0xc015838709ae 0x406585230076) (w 0x134c260807a8003 0xc1498593070e 0x5e00085d10196 0x400b829d0a59)) (q (w 0x1992000c0cb0006 0xc2c10e400380e2 0x10403a40178082 0xbfc085402784ee) (w 0x25c0b4402b816a 0x544093403b8136 0xdf42c8404586e2 0x1140b3404f824e)))) (q (q (q (w 0x1ec0d0804e80f7 0x158a027c0570526 0x1664335804f077a 0xef4136404f8b2e) (w 0x10141c384cd0be6 0x42a027c001009e 0x16fc2d880b5060a 0x22414b853480fb)) (q (w 0x23e2918589011e 0x7a40f0805700f9 0x15742f9826b03c6 0xe042668001011e) (w 0xbb432c407d8986 0x40bb855c811f 0x9c322407d80fa 0x15c0f081770056))) (q (q (w 0x13342f9826d04d6 0x1f42eb855d070e 0x73203ec04f0002 0x24e0ad82d101ea) (w 0x9b42b8805f0a25 0x1f41c384cd0be6 0x9dc020821a80fb 0xbfc19282ca812b)) (q (w 0xa6c14b80888137 0x148c000854d0a36 0x5dc01383d88143 0x14dc039808c814b) (w 0x1ce14982470536 0x17dc022865f0a4d 0x14dc0bb8057055e 0x2940398089052e)))))))) (q (q (q (q (q (q (w 0x148c03e829300ae 0xabc0f281e90142 0x5e13b801680e7 0x9aa039c0730cd5) (w 0x5a2039c0730c9e 0x372022c0b5008a 0x18cc17f8031018e 0xf34005803d0b0a)) (q (w 0x15c03384c308fe 0xe7405a8023008a 0x162c2a686070afa 0x146a005c1550002) (w 0x286000808980de 0x16d2022c1770089 0xe0c29440a586fa 0x5dc022807b031a))) (q (q (w 0xb1c17685ca80f7 0x1ec2e080b506ee 0x15c14980a102ee 0x542ab407b83c2) (w 0x156432a828f0522 0x43200ac55f0aaa 0x11602285bb014a 0x1142e0802b0921)) (q (w 0x1ec1e6801502ee 0x9b4135805703c2 0x2c1c384cd0be6 0x13c149800100e6) (w 0x3142b0400b80fa 0xe1c26685f304da 0x17c18a40158016 0x2c1fc80148057)))) (q (q (q (w 0xe609e80388017 0x9b400a802b0015 0x2e1c384cd0be6 0x562b9805f0a29) (w 0xa1c149808d0a69 0x2d404740458016 0x2c143804a809f 0x11403785890526)) (q (w 0x15b41df8568808b 0x147427b81b1038a 0xa4c2b8839d0ac6 0x1160228561008a) (w 0x12e0a081430031 0x9bc00d806b07ad 0x1c40a3800302be 0x13342f984d707ce))) (q (q (w 0x1284332826e8007 0x9fc2dc829f046e 0x126c001849680e7 0x17cc03880730116) (w 0x79c0514003899a 0x1b4003826f02ba 0x1e291829b044e 0x6d40e5812f09f1)) (q (w 0x1c1e280ab0a9e 0x52400d851f0536 0xf9c2f9864d02c2 0xe1c26b84cd08ba) (w 0x9fc2ba8197098e 0xa2c022805f0a46 0x1532003c00b0a06 0x1bc00140738002))))) (q (q (q (q (w 0x1c1c385230016 0xad40574003808a 0xf44225840f098a 0x64c0cd806b07c2) (w 0x17ec0ae826f0036 0xf9c2f9800300be 0x148c26b84cd0996 0x1c1c38071028e)) (q (w 0x2c13f8001008a 0x14da003c58b0007 0xc003800b80de 0xad40ff84c48007) (w 0xd0c1af400787c2 0x8f40d080310096 0xe7419383a90756 0x5742cf8006808b))) (q (q (w 0xb1a003c26f02be 0x15fc025c37705da 0x1ee0f083d9016a 0xe0426685f304d6) (w 0xa84024808680fb 0x15fc1be83bf0bc2 0x16242c2839d008a 0x1f4046c3cd0117)) (q (w 0x4303853d004e 0x15c04684c280fb 0x1f629e807300fa 0x23629384a30a51) (w 0x23405a804b0c85 0x78428d8177004e 0x17cc136826b00ae 0x1f40378387099a)))) (q (q (q (w 0x1582025c6cf0002 0x12e025807d87f2 0x236133830b06c1 0x212045c08b00e5) (w 0x177c13981fb00f6 0x1334265806d0be6 0x22c1e683810a3e 0x148c01385030af6)) (q (w 0x1b3c025853d00e6 0x1b600086070006 0xd41e681f907d1 0x36c0a081210b0a) (w 0xc423f803d018e 0x19c2c485e502c6 0x1cc29e806d00ca 0x12c14380010c0e))) (q (q (w 0x21201ac0030d9e 0xa2c14481fb0386 0x9c27f852700cb 0x10a033c1770a46) (w 0x1b627f85270512 0x1ce0f08523002e 0x86410b83050851 0x1cc036804104ee)) (q (w 0x19c02b826f03c2 0x18fc1ce85f10752 0x177c13981f90a36 0x1bc03580710be6) (w 0xd41c384cd0996 0xa1c00185230002 0xfe42b080358096 0x6c08d4035806a)))))) (q (q (q (q (q (w 0x19e1de80348097 0x6c07e80070d0d 0x17ec0ae826d04de 0x132c03583e70be6) (w 0xe1c03884d7099a 0x40338575028e 0x312033c523006a 0xd4036c05f062a)) (q (w 0x13f400b84fa80e7 0x73c0e583cd025e 0x46c055842b0356 0x10c00d833507ae) (w 0x52c0a481610b9e 0x140c32681970512 0x117429180010a9a 0x9b401784d707ce))) (q (q (w 0x13342f9826f03c2 0x340434043870e 0x177c021827280f7 0xe1c03980030996) (w 0x1a1a021c03500ce 0x574003801b032a 0x10c0a3806b0bf6 0xbc039826d04de)) (q (w 0xf9c2f985df04e6 0xe1c26b84cd0996 0x401a852300ce 0x162c00580038006) (w 0xf8407540038006 0x1e02e8059006e 0x83a005c1190121 0x4e0f3826f0026)))) (q (q (q (w 0x146a01ac1e70d21 0x10e0008003053a 0xc8c137825f008d 0x11c425e81eb029e) (w 0x107420f83dd066e 0x93c08c8091082e 0x1ac1dd8175072a 0x17cc00081b30bf2)) (q (w 0x135423b84e7099a 0x132c2ef8273005e 0x11e00183c90702 0x153202cc24f08dd) (w 0x42a88043008e 0x14400140438d9e 0x13342f9801280a3 0x1982009c4d508ee))) (q (q (w 0xd4009826f000e 0xe0403584cd0be6 0x1c436780030792 0x19e01385a88027) (w 0x19c325818d039d 0xdc13581e900cf 0x1541f08661044e 0xde038852302ee)) (q (w 0x89c1f081ed00cd 0xdc261826f046e 0xa7426685f308ba 0x6cc035804302ee) (w 0x1c41e4838109ae 0x14436782710026 0xc14a82990a46 0x14c40e284f4806f))))) (q (q (q (w 0x9bc0f08527002e 0x9c4009803700ae 0xa6429180510366 0x13342f9829d052a) (w 0xc36783c90702 0x17428140138086 0x9cc01781d707fe 0xe0426585df00a6)) (q (w 0x1b3c00980030792 0x18c0028332806f 0xe5401a800704d6 0x17cc01b862b0372) (w 0x135423b84e7099a 0x14c139802f03ae 0xe0426585df0c42 0x1b3c00980030792))) (q (q (w 0x1a40328332800b 0xbc0eb851f0372 0x14261826f046e 0x9cc27384cd0be6) (w 0x4c1c084cb0bbe 0x1600186cf0792 0x10c0bb80270af5 0x1641dd4007800a)) (q (w 0x147c31581b9072a 0x9cc01781d709ce 0xf241c084cb0bbe 0x130c13782370006) (w 0x17cc002800700ae 0xf241c08013099a 0x2c0030d9e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8121024553),(1,69277353590888),(2,6678266348518865551412),(4,119860593524869),(5,1324119316026941446),(6,119860593524871),(7,119860593524883),(8,126458468614348),(9,6678266348518865887284),(10,139650057355285),(11,132504641634473),(12,102266259734690),(14,68915560935102388437680265),(15,118760477753477),(16,76473671809121789301661864),(17,125906229469331),(18,71335183677961894102401192),(21,3691421717),(22,1130533264413204676),(24,1139514621721690274),(25,113263121064073),(26,262470492037462823644113813510),(28,653666495295382326375742488580),(29,101167217795220),(34,77078356138414129206861986),(35,36573917221512201682559031),(36,140202699489415),(37,6896266875012635721200460038815750),(38,9335178522162974015650),(39,1040457421158785193),(40,544993836008202294),(50,6896281736640115295227093331361798),(54,434197),(59,981897982156251301),(60,71939646596761015184359593),(61,119860593524790),(62,1474612),(63,891820485875662912),(64,3557015573),(65,69825364140053),(68,11274739752),(70,1085498365570318505),(73,29233467235619820632305282683280144284232951414790),(74,132504641650857),(77,9335137994714465509540),(93,584377824689863841435209760933),(94,70376865103892),(98,3624312853),(100,8892371076208741654664),(134,9408979023553701380196),(138,2150183034105780180760295616249860),(145,8892393620597372231855),(169,1860056472676327497),(178,8449455565305607004329),(191,14093889002891697954875),(207,1144034165945630846),(209,1139543211641315501),(237,887298196832829572),(238,113263121064070),(239,124804368744580),(250,112163609419908),(251,125358017388676),(275,15053020595190753755202),(278,27381235811),(288,139101979844796),(290,27984953364),(361,9335137994715271078064),(369,1080990362527146057),(377,1035937876733272169),(405,9335097462319832473764),(406,1148557009912316094),(409,4259615216468468461198438954293855456258932764),(411,1769950938648330244),(435,14093889002891697963059),(437,229256362475570),(444,16712130686),(452,140204444549336),(453,136904768807096),(455,1121523316177961144),(465,1148557009711120574),(479,1148555360108077278),(480,2793793),(488,1751936540138848260),(489,3481897),(491,1787965337157812228),(492,125357747904566),(496,1842008532686258180),(497,12544848947193273139292),(498,20871626822),(499,3547445),(508,12080046132),(511,2435213428603421245444),(528,136905708339381),(531,1783483730447679532),(534,1842030525603495980),(537,900800198816596040),(540,3416373),(542,2793781),(543,1044961022798503973),(545,316951037953259041289128001574),(548,3547447),(553,67798375982450341819159346552366448702),(557,576527277119471664),(558,3547457),(570,3481929),(576,881506399244266231986032812052),(578,51681744683028),(579,16712122600),(581,306273915075067924),(594,76473450452714098211061929),(596,9335178533160573698252),(597,4686017966014822866973),(599,3481957),(607,124524082295756912652320816),(608,3481969),(609,576527279736979476),(612,9408924974860010840240),(615,1080989263015518262),(616,1396149973036736550),(620,9371972920119112179817),(621,1026930674324283422),(622,1026930674324283446),(625,24483404498134713598263300),(627,3383679),(628,139102986404027),(652,80273342496798),(657,67),(658,316946805937996533502375698452),(669,16712122552),(677,101712879058984),(699,306277763567206420),(700,14093884495993535733819),(743,762599174271048242202402865158),(746,103366442524835),(751,3383639),(752,1148557009711145167),(753,14563606600),(755,1121515067961442473),(756,136905708339401),(758,140204713017532),(761,3416405),(762,1391682657964228656),(764,115457138711704185023766583),(766,1139543212245614780),(770,136904835407972),(772,306275014788022292),(773,3984965149814424109076),(774,3837377684774584614932),(775,1044936279962443912),(776,1139548160853319900),(777,1535760461839237140),(778,17114800312),(779,70376864907284),(780,9335178530949804883988),(781,136901613240372),(782,11437553318590417379366),(785,89464680070542517336350758),(787,136904768807128),(790,1062977070912282788),(791,76473745600617077198487733),(792,122060287901789),(793,1139548160853319868),(794,1022420481855627428),(795,9408911461862038323366),(796,1966192),(797,1085498367650947248),(799,252),(801,230),(804,74357719601440902302261449),(806,1387144422915194909),(808,136904701681880),(809,9335137996365948010660),(810,1148557009375502556),(817,71335183677961894706446504),(818,1842008535035191302),(823,16712007864),(824,136904768561336),(825,16712007911),(827,1878070870179274802),(828,111225898279992691584786471),(832,19948973304261589440970756),(833,136904835407984),(837,262470492037476332790507159556),(839,12685050031),(845,108310486261780),(871,64)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1229428,get4 s1229428 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1229428 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x12003c22d0ced 0x4c13981d7008e 0xf241c084cb0bbe 0x1584002c0030d9e) (w 0x15fa002c00507f2 0x314137401385f2 0x141c084cd0be6 0xde1e48574804f)) (q (w 0xdaa013c003004e 0x6540a5842d045a 0x6dc1ca85cf07fe 0x75419981150372) (w 0x79c2bc802f046e 0x65c2e7404383ca 0xb2023c1d50956 0x14e30882ff064a))) (q (q (w 0xc021802f008d 0x139c26b83e7099a 0xe0426585df04e6 0x9c2ba800500a2) (w 0xf1c0298584805f 0xc10283d9005e 0x162401381e1050e 0x7e40098218805f)) (q (w 0xe0426585df04e6 0x9dc00b8585078e 0x9c0f080510006 0x4e017857b0082) (w 0x1400980c50985 0x42a68003006e 0x8dc00d868a8003 0x1ac040826f02be)))) (q (q (q (w 0x1c40a382950532 0x13342f983e70a46 0xc1c384d700de 0xeea009c001000a) (w 0x1a005c4d10016 0x79c0f2803507c2 0x9e040826e800f 0xf5c21381bf08a5)) (q (w 0x5fc00d80fd07c2 0x9a411b85cf02be 0x4c139806b004e 0xf9c2918071028e) (w 0x139c2ef84cd0be6 0xe1c26b806f0996 0x6e00080050006 0x17cc00d802b04d9))) (q (q (w 0x140008387099a 0x9e040826c8037 0x1bc26685f30026 0x4e0008005070e) (w 0x148c038806509fd 0x9cc03784cd0be6 0x1ac1c384cb0bbe 0x1fa017c0010026)) (q (w 0x17cc040826f03c2 0x1bc266802f03f2 0xc00d83c70792 0xe1c26585df04e6) (w 0x9c00080050026 0xe1c26685f300de 0x14b2000c0050002 0x42c0800100de))))) (q (q (q (q (w 0xe13a85e68003 0xb3a002c2f70715 0xd141af4013867e 0x6e01883a70282) (w 0x9e2c3806f0a65 0xbfc162402f8002 0xcac00c4037864a 0x95c11582a48087)) (q (w 0x25413382a703ee 0xa440fb4047802e 0x7da023c017008e 0x10a022c017008a) (w 0x47c01881650c6a 0xc14021c0dd01c2 0xe42028c0b50082 0xa9415340558612))) (q (q (w 0xea4114822b047e 0xdec32140598952 0x10a02ec02f0a76 0x15fa021c0b50c1e) (w 0x2cc00c4063800a 0x1960b3816d02a2 0x152a033c0050ad1 0x17602e80010196)) (q (w 0x6a02ac27900a9 0xf2c2e2401b84c2 0x1fe02f851080e7 0x20617b830d0b55) (w 0x15da02ac17d00a9 0x5f4001408583ca 0x21e09881d08007 0x187403580710d02)))) (q (q (q (w 0x2b4246845d0892 0x6cc0f2860904de 0x7e40f084848117 0x1a0422e8086811f) (w 0x6cc2fc844309e2 0x1104275800a810f 0x13bc26086788123 0x6cc30e800b0d02)) (q (w 0xd62005c337082e 0x11d426082130072 0x8ec119800b088a 0x51c003822704d6) (w 0xf441f586650be6 0xf94005403980c2 0x32c01c825d03f6 0x174030806b00e2))) (q (q (w 0x21c20b83950122 0x51c0658061066e 0x6cc035807100ba 0xdcc01b400b8796) (w 0x99403b40398c22 0x1294029839f04c2 0x582029c6110072 0x10e42f982450096)) (q (w 0x1612025c1d308b2 0x5f4337405580aa 0x20e041805c80c3 0xbc031c17d00c5) (w 0xbc0158054810f 0x2c031402b80ba 0xac0418523005e 0x2c00185068017)))))) (q (q (q (q (q (w 0x2e02e805f005e 0xae017868300c1 0x182001c0030b55 0xbc065808b0c0a) (w 0xf2c02e85230016 0xa005c0870056 0xe2f180810c4e 0x2e005802f0002)) (q (w 0xbc1bc817d0a75 0xdc2a3400b8016 0xdec29d402b812e 0x122a02ac557005f) (w 0x17a202ec0a703ca 0x2061bd806385ea 0x16d2041c57f0af6 0x15fa043c2ef05f6))) (q (q (w 0xda402e402f805e 0x842b4405d8c1a 0x5ec29d402186f6 0x29c0f2805c8117) (w 0xd60ea803480bb 0x12241f384af0901 0x7943054091891a 0xcf41ad40a18b6e)) (q (w 0xb7c32985428147 0xb5c04b809d0a72 0x1504020860e812f 0xa1c1b983e28083) (w 0x29619285fd0c66 0x151a054c26705a5 0x25e17280cb012e 0x3c004800d0865)))) (q (q (q (w 0x2b605485b28157 0x67a057c2e100b9 0x184a058c33b067a 0xa1c283826d032e) (w 0x16bc2f186268167 0xbbc17885ae817f 0x2fc04080268183 0xcf432440bf8182)) (q (w 0x49408f835c8183 0x2fe05f86428187 0xdb41b786630c65 0xbec24382fb064a) (w 0x9408382c4818b 0x226044854c804b 0x31e27f806f0a05 0x176170806d00b9))) (q (q (w 0x3361c486270b95 0x16d202ec05d017d 0x17413c80870c4e 0x21e177867280bb) (w 0x176062805d0ad2 0x17602e80870aad 0x171a03fc07f015d 0x58404f82c505d2)) (q (w 0x65c136848d07ce 0xdcc143851100be 0xc9436786330bfa 0x18b2043c07f0b7a) (w 0x33e2e380c585d2 0xc941d28619013e 0x346043807f0b7a 0xe840d28109019d))))) (q (q (q (q (w 0x16f419280d10c22 0x144402f808700fe 0x2fc02e855b0ade 0x17b418f809080bb) (w 0x65c287851505b6 0xf9c0538161031a 0x1a4271407f891a 0x149c014827306aa)) (q (w 0x188c06c8293065e 0xf4c260832d0746 0x10dc21d804d0bbe 0x5840f6868f063e) (w 0x2cc13783ad0752 0x29c03f839d032e 0x16cc283813905b6 0x15042cd85ad0b52))) (q (q (w 0x190c367837b00c6 0x1360cb85248053 0x16b42d485070796 0x142a031c37b00c6) (w 0x1342854069832e 0x16d436785c50796 0x1b3c02e802900c6 0x141c040850a8053)) (q (w 0xa6014804d80be 0x18e2a980810aad 0x91422c40298052 0x12e02581d303aa) (w 0x16aa03fc3010199 0x1fc2d9838905d6 0x1b3a03fc0290bc6 0x12c367406980d2)))) (q (q (q (w 0x21e038857e8097 0x12c0a585f502b9 0x171409c83cb010e 0xc0431380690d9e) (w 0x1bc293404b855e 0x1fc2f1804b0af6 0x134044805d0052 0x159404085688053)) (q (w 0x9e432840298052 0x15f403785288097 0x190c036804b015e 0x15540a380848097) (w 0x65c13c86510a9a 0x12c2ab86cf0a02 0x13402f8500809b 0x51c326404b8096))) (q (q (w 0x12fa026c50b0afe 0x17612e81530662 0xa6014804b00f9 0x302015c09d0055) (w 0x5dc028404b85e2 0x1962ea806480a3 0x1a023c277008d 0x5ec30a400783aa)) (q (w 0x1b61bd808a80d3 0xa202ac17b00a9 0x1a42e5407f80da 0x19c2034c02900fe) (w 0xa4183807f82f6 0x9ec010838c810b 0x732010c15502f6 0x4e41e5826d0782))))))) (q (q (q (q (q (q (w 0xdb402c82870b8a 0x9d4010853b031a 0x1b3c0bd81b30766 0x84180807e8043) (w 0x1a40418081010a 0x1b42d540218052 0x8603180210052 0xbe0aa861b005d)) (q (w 0x190c1bd82ef0841 0xdec187839080b3 0x8140bd853b04f2 0xbac210406380b2) (w 0x9ba036c06306f6 0x139c2f98367000e 0x115c22c807100d6 0xf2c02e85c3039a))) (q (q (w 0x9ba003c1b30b8a 0x1ac03885c3006a 0x1cc0e684590be6 0x6cc00382950532) (w 0x1c09c85c4800f 0xe4431782d7031a 0x18c036817b04f2 0x154367802f00b2)) (q (w 0x1e01480690042 0xc5c05040038006 0xb5c181800b0626 0x1b3c003800300c2) (w 0x1e147819e8007 0x8604a808f002d 0xeba001c003004d 0xb614381e1005a)))) (q (q (q (w 0x9041ad833f0061 0xb0c05c81f504ca 0xc9417482ad018a 0x11400f8016805f) (w 0x5c00f8046806b 0x5dc0288034803f 0xdc400e8074806b 0x15c0bd8279071a)) (q (w 0x190a00ec0290006 0x740bd8279071e 0x2a00ec0270052 0x19c16b805f0a1a) (w 0x5f400186cf00c2 0x18400e4003803a 0xb5c2e1800a8053 0x5e436780050052))) (q (q (w 0x192001c01d0006 0xd400f40058062 0xe00180268017 0x7628d82df0a51) (w 0xb5c30b802d04d9 0xe1426685f30002 0xb9428d401f8006 0x25c29c40278a62)) (q (w 0x157c17380ac8053 0xc00082d7004a 0x67a016c325055a 0xd61b6839f0096) (w 0x99c018834306b5 0x116192839d0c66 0x65c30b843f02c1 0xf9c00082d700be))))) (q (q (q (q (w 0x1612025c38509ae 0x15f202ac54d05ca 0x7202cc54d05be 0xc000805900de) (w 0x94264802c803b 0xc94001800105ae 0x4a012c01d055a 0xa1c061861106da)) (q (w 0x784052826b0062 0x4e19282ad0586 0xa3c14883410021 0x172c133865506b6) (w 0xb619282d705e6 0xd6c1d4828f0161 0x7c41338045006a 0xab401282c3005e))) (q (q (w 0x401482d7005a 0x9600e83250006 0xb615680bb0189 0xbcc054812908b5) (w 0xf2419282d7005a 0x48c054402d831a 0x4c01882f304ce 0x13342f980a5005a)) (q (w 0xc9401283c9070a 0xa436782d7003a 0x9a009c0030002 0x4c000805500de) (w 0x7cc00340138006 0x5c02382a70402 0x841498277012a 0x426c8267002a)))) (q (q (q (w 0x1462003c0030026 0x124004800f00de 0xd6a00ac2a100f6 0x178400a8265064e) (w 0xe7419d83bf06fa 0xc00082d7000e 0xa4c31840078c86 0x7e40f0827304d6)) (q (w 0x99c13b8095002e 0x137403784da802b 0x17cc2ef8001002a 0x4c1c284cd0996) (w 0xc36780070792 0x1dc13380a2800f 0x14c147829103ea 0xab406282c3016e))) (q (q (w 0x4c001800105ae 0x9aa00ac007064a 0x27c0f0815b087a 0x5e19280370586) (w 0x7840b0809f0135 0x4c00f826f031a 0x17cc26b83e7064a 0x760018385099a)) (q (w 0x5c008836f0bc1 0xa1c1478291031a 0x15fc32a85ed028e 0x416b83250b96) (w 0xc00a80070026 0x51c03880928023 0x135c1f3845d0366 0x6342bf83c9070a)))))) (q (q (q (q (w 0x133402d85f3014a 0xf241c28523003a 0x416b86cf0022 0xabc00980cb0006) (w 0x542b48015000e 0xc42748018800f 0x16d416e85aa8023 0x152419d8636802b)) (q (w 0x25200bc099013a 0x6626c819f0402 0x43401082dd0155 0xefc1be82930546) (w 0xa3c1488019073a 0x6600980030002 0xd8401e826103b9 0xcfc0648079011a))) (q (q (w 0x68c00880f10282 0xb5c00b80190023 0x4c0bb80030002 0xa1c05e4017800e) (w 0x32401980788033 0x10200ec0f1067e 0x7e16b854305ba 0x5c1e480190021)) (q (w 0x5dc00f82d70d9e 0xc0008013000e 0x5dc13b800a8023 0xcfc31d801c8017) (w 0x15c00280ef0282 0x7c00580150022 0xc00082d702ee 0x77a002c0070026)))) (q (q (q (w 0x6c006800f0012 0xa3c14883730c66 0x2d40158039006e 0x4c1a58007000a) (w 0x1e1e68638800b 0x1bc29482d90a61 0xc0028001099e 0xab402580c68013)) (q (w 0x1f400186cf0012 0x2c02685688017 0x1b3c1c284d707ce 0xc36780070006) (w 0x1a6c027400b800a 0x4c004800b0006 0xfc01e81da801b 0x8c0bb80430076))) (q (q (w 0xb5c027800d00ae 0x2400980030002 0x1442d5400d8016 0x3417181770082) (w 0x4c001800105ae 0x1c0058009000a 0x18fc00280030d9e 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h80 h91 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u76 Z810 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z816 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z821 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z822 76) 80) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1229428 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1797,Z3425,(R u1 Z3 1)⟩,⟨Z678,(R u37 Z2284 37),Z3670,Z678⟩,⟨(R u21 Z1083 21),Z2687,(R Z3943 u78 78),(R u21 Z1083 21)⟩,⟨(R u21 Z1452 21),(R (R (R Z3073 u44 44) u58 58) u59 59),(R Z4059 u91 91),(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1879 37),Z3512,(R u65 Z69 65)⟩,⟨Z894,(R u112 Z2411 112),Z3757,Z894⟩,⟨(R u85 Z1158 85),(R Z2777 u62 62),(R (R Z3966 u79 79) u96 96),(R u85 Z1158 85)⟩,⟨Z1533,(R u121 Z3138 121),(R Z4090 u51 51),Z1533⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1936 101),Z3574,(R u76 Z187 76)⟩,⟨Z941,Z2580,Z3829,Z941⟩,⟨Z1215,Z2840,Z3994,Z1215⟩,⟨Z1573,(R Z3259 u128 128),Z4147,Z1573⟩⟩,⟨⟨(R u42 Z479 42),(R u112 Z2045 112),Z3632,(R u42 Z479 42)⟩,⟨Z1041,Z2663,Z3871,Z1041⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2910 u128 128),(R Z4034 u91 91),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1712,Z3327,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1822,Z3446,(R u65 Z23 65)⟩,⟨(R Z695 u16 16),(R u42 Z2336 42),Z3712,(R Z695 u16 16)⟩,⟨(R u85 Z1107 85),Z2691,(R Z3953 u78 78),(R u85 Z1107 85)⟩,⟨Z1470,(R (R Z3099 u122 122) u128 128),(R (R Z4063 u62 62) u91 91),Z1470⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1889 101),Z3522,(R u1 Z91 1)⟩,⟨Z899,Z2488,Z3773,Z899⟩,⟨Z1182,Z2794,(R Z3973 u79 79),Z1182⟩,⟨Z1554,(R (R Z3205 u122 122) u128 128),Z4106,Z1554⟩⟩,⟨⟨Z308,(R u37 Z1959 37),Z3579,Z308⟩,⟨Z969,(R Z2592 u122 122),Z3854,Z969⟩,⟨(R u57 Z1242 57),Z2850,Z4016,(R u57 Z1242 57)⟩,⟨Z1621,Z3271,(R (R Z4152 u51 51) u62 62),Z1621⟩⟩,⟨⟨(R u43 (R u11 Z525 11) 43),(R u42 Z2135 42),Z3641,(R u43 (R u11 Z525 11) 43)⟩,⟨(R u21 Z1050 21),Z2674,Z3881,(R u21 Z1050 21)⟩,⟨(R Z1338 u122 122),(R u57 Z2927 57),(R Z4043 u51 51),(R Z1338 u122 122)⟩,⟨(R u42 Z1729 42),Z3341,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1843 u44 44),Z3495,(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2369 112),Z3722,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),Z2699,(R Z3958 u78 78),(R u21 Z1131 21)⟩,⟨Z1503,(R (R Z3104 u122 122) u128 128),(R (R Z4072 u51 51) u96 96),Z1503⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1906 37),Z3547,(R u1 Z104 1)⟩,⟨Z908,Z2547,Z3813,Z908⟩,⟨Z1191,Z2814,(R Z3977 u79 79),Z1191⟩,⟨Z1559,(R (R Z3210 u122 122) u128 128),(R Z4112 u62 62),Z1559⟩⟩,⟨⟨(R Z377 u16 16),(R u37 Z1971 37),Z3602,(R Z377 u16 16)⟩,⟨Z1001,Z2643,Z3861,Z1001⟩,⟨(R u121 Z1268 121),Z2880,Z4020,(R u121 Z1268 121)⟩,⟨(R (R Z1631 u16 16) u28 28),Z3317,(R Z4158 u62 62),(R (R Z1631 u16 16) u28 28)⟩⟩,⟨⟨(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z2188 11) 43),Z3649,(R u43 (R u11 Z532 11) 43)⟩,⟨(R u85 Z1066 85),Z2679,Z3886,(R u85 Z1066 85)⟩,⟨(R u11 Z1355 11),(R u121 Z2938 121),(R Z4048 u62 62),(R u11 Z1355 11)⟩,⟨Z1750,Z3375,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1868,Z3501,(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u43 Z2399 43),Z3746,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1142 21),(R u37 (R u21 Z2720 21) 37),(R Z3962 u79 79),(R u21 Z1142 21)⟩,⟨Z1514,(R u57 Z3124 57),(R Z4078 u96 96),Z1514⟩⟩,⟨⟨(R Z162 u12 12),(R u37 Z1911 37),Z3564,(R Z162 u12 12)⟩,⟨Z929,(R Z2562 u58 58),Z3823,Z929⟩,⟨Z1200,(R Z2832 u51 51),Z3982,Z1200⟩,⟨Z1563,(R Z3234 u59 59),Z4143,Z1563⟩⟩,⟨⟨(R u42 Z466 42),(R u101 Z1996 101),Z3615,(R u42 Z466 42)⟩,⟨(R Z1015 u28 28),Z2658,Z3865,(R Z1015 u28 28)⟩,⟨Z1305,Z2885,Z4030,Z1305⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3322,Z4164,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z622,(R u112 (R u76 Z2268 76) 112),Z3661,Z622⟩,⟨(R u21 Z1079 21),Z2683,(R (R Z3902 u72 72) u91 91),(R u21 Z1079 21)⟩,⟨Z1435,(R u121 Z3026 121),(R Z4052 u91 91),Z1435⟩,⟨Z1765,Z3390,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1813 u107 107),Z3427,(R u1 Z5 1)⟩,⟨Z681,(R u37 Z2290 37),Z3680,Z681⟩,⟨(R u21 Z1084 21),Z2688,(R (R Z3945 u78 78) u91 91),(R u21 Z1084 21)⟩,⟨(R u21 Z1456 21),(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z4060 u91 91),(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1880 37),Z3515,(R u65 Z70 65)⟩,⟨Z896,(R u112 Z2416 112),Z3763,Z896⟩,⟨(R u85 Z1159 85),(R Z2778 u62 62),(R Z3967 u79 79),(R u85 Z1159 85)⟩,⟨Z1544,(R u121 Z3144 121),Z4096,Z1544⟩⟩,⟨⟨Z261,(R u101 Z1937 101),Z3575,Z261⟩,⟨(R Z959 u51 51),(R Z2588 u122 122),Z3830,(R Z959 u51 51)⟩,⟨Z1221,Z2841,Z4002,Z1221⟩,⟨Z1579,(R Z3260 u128 128),(R Z4148 u51 51),Z1579⟩⟩,⟨⟨(R Z480 u12 12),(R u112 Z2048 112),Z3635,(R Z480 u12 12)⟩,⟨(R u21 Z1044 21),Z2664,Z3872,(R u21 Z1044 21)⟩,⟨Z1331,(R Z2911 u128 128),(R Z4035 u96 96),Z1331⟩,⟨(R u42 Z1723 42),Z3328,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1825,Z3458,(R u65 Z26 65)⟩,⟨(R u11 Z736 11),(R u42 Z2347 42),Z3713,(R u11 Z736 11)⟩,⟨(R u85 Z1109 85),Z2692,(R (R Z3954 u51 51) u78 78),(R u85 Z1109 85)⟩,⟨(R u85 Z1475 85),(R (R Z3100 u122 122) u128 128),(R Z4064 u91 91),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1891 101),Z3524,(R u1 Z92 1)⟩,⟨Z901,(R Z2511 u51 51),Z3774,Z901⟩,⟨Z1187,Z2797,(R (R Z3974 u51 51) u79 79),Z1187⟩,⟨Z1556,(R (R Z3206 u122 122) u128 128),(R Z4107 u51 51),Z1556⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1960 37),Z3589,(R Z323 u5 5)⟩,⟨Z989,(R Z2593 u122 122),Z3858,Z989⟩,⟨(R u57 Z1245 57),Z2859,Z4017,(R u57 Z1245 57)⟩,⟨(R (R Z1627 u16 16) u28 28),Z3273,(R Z4153 u51 51),(R (R Z1627 u16 16) u28 28)⟩⟩,⟨⟨(R u43 (R u11 Z528 11) 43),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3642,(R u43 (R u11 Z528 11) 43)⟩,⟨(R u21 Z1057 21),Z2675,Z3882,(R u21 Z1057 21)⟩,⟨(R Z1339 u122 122),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4044,(R Z1339 u122 122)⟩,⟨(R u42 Z1730 42),Z3351,(R u42 Z1730 42),(R u42 Z1730 42)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1844 u44 44),Z3496,(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2382,Z3742,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),(R u37 (R u21 Z2710 21) 37),(R (R Z3959 u62 62) u78 78),(R u21 Z1133 21)⟩,⟨Z1506,Z3105,(R Z4073 u96 96),Z1506⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1907 37),Z3559,(R u65 Z118 65)⟩,⟨Z920,Z2548,Z3817,Z920⟩,⟨Z1193,Z2815,(R Z3978 u79 79),Z1193⟩,⟨Z1560,Z3211,Z4113,Z1560⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R u37 Z1972 37),Z3606,(R u11 (R u1 Z408 1) 11)⟩,⟨(R Z1011 u28 28),Z2644,Z3862,(R Z1011 u28 28)⟩,⟨(R u121 Z1271 121),Z2881,Z4022,(R u121 Z1271 121)⟩,⟨(R (R Z1632 u16 16) u28 28),Z3318,Z4160,(R (R Z1632 u16 16) u28 28)⟩⟩,⟨⟨(R (R u11 Z533 11) u12 12),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3651,(R (R u11 Z533 11) u12 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2680,Z3892,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u11 Z1358 11),(R u121 Z2939 121),Z4049,(R u11 Z1358 11)⟩,⟨Z1751,Z3378,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1869,Z3503,(R u1 Z45 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u43 Z2400 43),Z3749,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1143 21),(R u101 (R u85 Z2736 85) 101),(R Z3963 u79 79),(R u21 Z1143 21)⟩,⟨Z1517,(R Z3129 u62 62),Z4079,Z1517⟩⟩,⟨⟨(R Z163 u12 12),(R u37 Z1913 37),Z3568,(R Z163 u12 12)⟩,⟨Z930,(R Z2563 u58 58),Z3824,Z930⟩,⟨Z1201,Z2837,(R Z3985 u91 91),Z1201⟩,⟨Z1566,(R Z3236 u59 59),Z4144,Z1566⟩⟩,⟨⟨(R u42 Z469 42),Z2011,Z3616,(R u42 Z469 42)⟩,⟨Z1036,Z2660,Z3866,Z1036⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2906 u128 128),Z4031,(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3323,(R Z4167 u62 62),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R Z640 u5 5),(R u76 Z2269 76),Z3663,(R Z640 u5 5)⟩,⟨(R u21 Z1080 21),Z2684,(R Z3906 u72 72),(R u21 Z1080 21)⟩,⟨(R u76 Z1436 76),(R u121 Z3027 121),(R Z4053 u91 91),(R u76 Z1436 76)⟩,⟨(R u43 Z1770 43),Z3399,(R u43 Z1770 43),(R u43 Z1770 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1818,Z3428,(R u1 Z9 1)⟩,⟨Z689,(R u37 Z2296 37),Z3707,Z689⟩,⟨(R u21 Z1085 21),Z2689,(R (R Z3946 u78 78) u96 96),(R u21 Z1085 21)⟩,⟨(R u21 Z1462 21),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),(R Z4061 u91 91),(R u21 Z1462 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1885 37),Z3519,(R u65 Z71 65)⟩,⟨Z897,(R (R Z2434 u79 79) u107 107),Z3765,Z897⟩,⟨(R u85 Z1168 85),Z2790,(R Z3968 u79 79),(R u85 Z1168 85)⟩,⟨(R (R Z1547 u78 78) u96 96),Z3194,Z4101,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1939 101),Z3577,(R Z270 u5 5)⟩,⟨(R Z962 u51 51),(R Z2589 u122 122),Z3833,(R Z962 u51 51)⟩,⟨Z1235,Z2842,(R Z4004 u51 51),Z1235⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z3262 u128 128),(R Z4150 u51 51),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩,⟨⟨(R u76 Z488 76),(R u112 Z2051 112),Z3637,(R u76 Z488 76)⟩,⟨(R u21 Z1046 21),Z2665,Z3875,(R u21 Z1046 21)⟩,⟨(R Z1336 u122 122),(R u57 Z2923 57),Z4038,(R Z1336 u122 122)⟩,⟨(R u42 Z1726 42),Z3337,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1839 u44 44),Z3467,(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R (R Z2353 u48 48) u62 62),Z3715,(R Z748 u16 16)⟩,⟨(R u85 Z1111 85),Z2693,(R Z3955 u78 78),(R u85 Z1111 85)⟩,⟨Z1500,(R (R Z3101 u122 122) u128 128),(R Z4067 u96 96),Z1500⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u101 (R Z1904 u69 69) 101),Z3525,(R u11 (R u1 Z102 1) 11)⟩,⟨Z903,(R u121 Z2516 121),Z3776,Z903⟩,⟨Z1189,Z2802,(R Z3975 u79 79),Z1189⟩,⟨Z1557,(R (R Z3207 u122 122) u128 128),Z4110,Z1557⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1969 37),Z3598,(R Z326 u5 5)⟩,⟨Z992,Z2641,Z3859,Z992⟩,⟨(R u57 Z1248 57),Z2874,(R Z4018 u91 91),(R u57 Z1248 57)⟩,⟨(R Z1628 u28 28),Z3282,Z4154,(R Z1628 u28 28)⟩⟩,⟨⟨(R u43 (R u11 Z530 11) 43),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3644,(R u43 (R u11 Z530 11) 43)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2677,Z3883,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1340 u122 122),(R u121 Z2935 121),Z4046,(R Z1340 u122 122)⟩,⟨(R u42 Z1732 42),Z3352,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1865,Z3498,(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u43 Z2394 43),Z3743,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1140 21),(R u37 (R u21 Z2716 21) 37),(R Z3960 u78 78),(R u21 Z1140 21)⟩,⟨Z1511,(R u57 Z3117 57),(R Z4075 u96 96),Z1511⟩⟩,⟨⟨(R Z139 u75 75),(R u37 Z1908 37),Z3560,(R Z139 u75 75)⟩,⟨Z924,Z2551,Z3820,Z924⟩,⟨Z1195,(R Z2827 u51 51),(R (R Z3979 u62 62) u79 79),Z1195⟩,⟨Z1561,(R Z3232 u59 59),(R Z4141 u51 51),Z1561⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z1983,Z3613,(R u11 (R u1 Z420 1) 11)⟩,⟨(R Z1013 u28 28),Z2645,Z3863,(R Z1013 u28 28)⟩,⟨Z1288,Z2882,Z4026,Z1288⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3319,Z4161,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R u112 Z2266 112),Z3656,(R u76 (R Z615 u75 75) 76)⟩,⟨(R u21 Z1077 21),Z2681,(R (R Z3897 u72 72) u79 79),(R u21 Z1077 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z2941 121),(R (R Z4050 u91 91) u96 96),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z1760 u106 106),Z3384,(R Z1760 u106 106),(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1870,Z3505,(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u43 Z2401 43),Z3752,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1154,(R u101 (R u85 Z2746 85) 101),(R Z3964 u79 79),Z1154⟩,⟨(R Z1524 u62 62),(R u121 Z3132 121),Z4080,(R Z1524 u62 62)⟩⟩,⟨⟨(R u76 Z175 76),(R u101 Z1933 101),Z3569,(R u76 Z175 76)⟩,⟨Z932,(R Z2565 u58 58),Z3825,Z932⟩,⟨Z1202,Z2838,(R Z3986 u91 91),Z1202⟩,⟨Z1569,(R Z3237 u59 59),Z4145,Z1569⟩⟩,⟨⟨(R u42 Z477 42),Z2017,Z3619,(R u42 Z477 42)⟩,⟨Z1039,Z2661,Z3868,Z1039⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2907 u128 128),(R Z4032 u62 62),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3325,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z644 u5 5),Z2276,Z3665,(R Z644 u5 5)⟩,⟨(R u21 Z1081 21),Z2685,(R Z3914 u72 72),(R u21 Z1081 21)⟩,⟨(R u76 Z1440 76),(R u121 Z3036 121),(R Z4057 u91 91),(R u76 Z1440 76)⟩,⟨(R u43 Z1774 43),Z3412,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1819,Z3445,(R (R u1 Z18 1) u5 5)⟩,⟨Z690,Z2329,Z3708,Z690⟩,⟨(R u85 Z1103 85),Z2690,(R Z3949 u78 78),(R u85 Z1103 85)⟩,⟨(R u21 Z1467 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4062 u91 91),(R u21 Z1467 21)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u37 (R Z1888 u5 5) 37),Z3521,(R u11 (R u1 Z90 1) 11)⟩,⟨Z898,(R (R u112 Z2482 112) u128 128),Z3769,Z898⟩,⟨(R u85 Z1170 85),Z2793,(R Z3969 u79 79),(R u85 Z1170 85)⟩,⟨Z1553,Z3204,Z4102,Z1553⟩⟩,⟨⟨(R Z272 u5 5),Z1958,Z3578,(R Z272 u5 5)⟩,⟨Z968,(R Z2591 u122 122),Z3835,Z968⟩,⟨(R u57 Z1239 57),Z2849,Z4010,(R u57 Z1239 57)⟩,⟨Z1608,Z3269,(R Z4151 u51 51),Z1608⟩⟩,⟨⟨(R u76 Z499 76),(R u112 Z2054 112),Z3639,(R u76 Z499 76)⟩,⟨(R u21 Z1048 21),Z2667,Z3880,(R u21 Z1048 21)⟩,⟨(R Z1337 u122 122),(R u57 Z2925 57),Z4042,(R Z1337 u122 122)⟩,⟨(R u42 Z1727 42),Z3339,(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1842 u44 44),Z3488,(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2358 112),Z3716,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2696,(R Z3957 u78 78),(R u21 Z1130 21)⟩,⟨Z1501,(R Z3102 u122 122),(R Z4071 u96 96),Z1501⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1905,Z3543,(R u11 (R u1 Z103 1) 11)⟩,⟨Z906,Z2541,Z3780,Z906⟩,⟨Z1190,Z2806,(R Z3976 u79 79),Z1190⟩,⟨Z1558,(R Z3209 u122 122),Z4111,Z1558⟩⟩,⟨⟨(R Z375 u16 16),(R u37 Z1970 37),Z3601,(R Z375 u16 16)⟩,⟨Z995,Z2642,Z3860,Z995⟩,⟨Z1256,Z2875,(R Z4019 u96 96),Z1256⟩,⟨(R (R Z1629 u16 16) u28 28),(R (R Z3288 u48 48) u62 62),Z4155,(R (R Z1629 u16 16) u28 28)⟩⟩,⟨⟨(R u43 (R u11 Z531 11) 43),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3645,(R u43 (R u11 Z531 11) 43)⟩,⟨(R u85 Z1060 85),Z2678,Z3884,(R u85 Z1060 85)⟩,⟨(R u11 Z1353 11),(R u121 Z2936 121),Z4047,(R u11 Z1353 11)⟩,⟨Z1735,Z3359,Z1735,Z1735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1866,Z3500,(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u43 Z2395 43),Z3745,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1141 21),(R u37 (R u21 Z2719 21) 37),(R Z3961 u79 79),(R u21 Z1141 21)⟩,⟨Z1512,(R u57 Z3118 57),(R (R Z4077 u62 62) u96 96),Z1512⟩⟩,⟨⟨Z151,(R u37 Z1910 37),Z3563,Z151⟩,⟨Z925,Z2560,Z3821,Z925⟩,⟨Z1199,(R Z2829 u51 51),(R Z3980 u79 79),Z1199⟩,⟨Z1562,(R Z3233 u59 59),Z4142,Z1562⟩⟩,⟨⟨Z459,(R u101 Z1995 101),Z3614,Z459⟩,⟨(R Z1014 u28 28),Z2647,Z3864,(R Z1014 u28 28)⟩,⟨Z1296,Z2884,(R Z4027 u51 51),Z1296⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3321,(R Z4163 u62 62),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z621,(R u112 (R u76 Z2267 76) 112),Z3658,Z621⟩,⟨(R u21 Z1078 21),Z2682,(R Z3901 u72 72),(R u21 Z1078 21)⟩,⟨(R u76 Z1434 76),(R u121 Z2943 121),(R Z4051 u91 91),(R u76 Z1434 76)⟩,⟨(R Z1763 u106 106),Z3388,(R Z1763 u106 106),(R Z1763 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1873 37),Z3506,(R u65 Z65 65)⟩,⟨Z883,(R Z2406 u48 48),Z3756,Z883⟩,⟨(R u85 Z1156 85),Z2753,(R (R Z3965 u79 79) u91 91),(R u85 Z1156 85)⟩,⟨(R Z1525 u62 62),(R u121 Z3137 121),Z4088,(R Z1525 u62 62)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1934 101),Z3570,(R u76 Z181 76)⟩,⟨Z936,(R Z2567 u58 58),Z3826,Z936⟩,⟨Z1206,Z2839,(R Z3988 u96 96),Z1206⟩,⟨Z1571,(R Z3258 u128 128),(R Z4146 u62 62),Z1571⟩⟩,⟨⟨(R u42 Z478 42),Z2023,Z3620,(R u42 Z478 42)⟩,⟨Z1040,Z2662,Z3870,Z1040⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2909 u128 128),Z4033,(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3326,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z677,(R u37 Z2278 37),Z3668,Z677⟩,⟨(R u21 Z1082 21),Z2686,(R (R Z3940 u78 78) u79 79),(R u21 Z1082 21)⟩,⟨(R u21 Z1449 21),Z3052,(R (R Z4058 u51 51) u91 91),(R u21 Z1449 21)⟩,⟨(R Z1788 u51 51),Z3424,(R Z1788 u51 51),(R Z1788 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
