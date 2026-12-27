import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 56630687883271) (lf 61029942616135)) (node (node (lf 13490266249) (lf 3441023) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 7449747535) (lf 16040960177)) (node (node (lf 14295408787) (lf 100066832859176) (lf 14295408787) (lf 14295408787)) (lf 34638307680279) (lf 1098999269653250196) (lf 8389615707)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 12819325111) (lf 53332690034719) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 40136939708425) (lf 66527500755045)) (node (node (lf 112711552966797) (lf 136349106503696) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 53331750412361) (lf 2023669)) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 52231030431767) (lf 125358687682646) (lf 52231030431767) (lf 52231030431767)) (lf 9371806279240076607646) (lf 123710025097375) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (lf 92919873962120) (lf 114362699776136) (lf 1925347)) (node (node (lf 792713258540826760) (lf 138548935098396) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691421747) (lf 123709085524113) (lf 16980582645)) (node (node (lf 14429905047) (lf 117659958689846) (lf 14429905047) (lf 14429905047)) (lf 1548349) (lf 68725987057749) (lf 14093884496544365527102)) (node (node (lf 53328528793617) (lf 139653278580836) (lf 53328528793617) (lf 53328528793617)) (lf 1859779) (lf 1585320401457348688) (lf 3522869))) (node (node (node (lf 40134925950981) (lf 3391859) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (lf 11363464596172608782372) (lf 14698569875) (lf 17114783927)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 12685058205) (lf 139103322218701) (lf 3350935)) (node (lf 95119098552453) (lf 117111478853765) (lf 1876069) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 24740152582149) (lf 85771570872336) (lf 24740152582149) (lf 24740152582149)) (lf 12819243183) (lf 14027448519) (lf 15973843120)) (node (node (lf 10537312389) (lf 116559507521576) (lf 10537312389) (lf 10537312389)) (lf 11437260579666835849238) (lf 1540282755446358038) (lf 8255135803)) (node (node (lf 85837127663781805736280076) (lf 136352864600136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819292319) (lf 69825498701903) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (lf 57728186064937) (lf 12101532530700077023300) (lf 66527500754985)) (node (node (lf 25840603766799) (lf 92369446043676) (lf 25840603766799) (lf 25840603766799)) (lf 11879702673) (lf 12396576851988690042896) (lf 2007219)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 4228358203) (lf 14832853147) (lf 139104127525053)) (node (node (lf 122606218076303) (lf 138552827412566) (lf 122606218076303) (lf 122606218076303)) (lf 1556668) (lf 140202699612319) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1794253) (lf 68726792429613)) (node (node (lf 936845489248256136) (lf 98966650126366) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405331) (lf 1728595) (lf 16980549861)) (node (node (lf 100615985488007) (lf 15772074038) (lf 100615985488007) (lf 100615985488007)) (lf 33538661785629) (lf 68725718556749) (lf 1148555360443547838)) (node (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 55531042054213) (lf 1585320401457250336) (lf 3473719))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 29139004465171) (lf 1597475) (lf 29139004465171) (lf 29139004465171)) (lf 11363464596172608667668) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 10404368998033204142098) (lf 1925187) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091037) (lf 121510330736797) (lf 3482023)) (node (lf 125905424130181) (lf 125907840311429) (lf 13134568226422340206660) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 127008023109831) (lf 131407143526567)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 14966972615) (lf 15839396016)) (node (node (lf 14295408773) (lf 126455112319016) (lf 14295408773) (lf 14295408773)) (lf 135801968320663) (lf 122609976533143) (lf 17114816731)) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (lf 17114325151) (lf 69825364418591) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (lf 89464347826474012186542088) (lf 12101532530700077006856) (lf 57731139051561)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 11879686313) (lf 123709085573265) (lf 2023603)) (node (node (lf 10671546515) (lf 15772057652) (lf 10671546515) (lf 10671546515)) (lf 12685107379) (lf 16846119067) (lf 1139548160517701820)) (node (node (lf 855771350710796430) (lf 15772418144) (lf 855771350710796430) (lf 855771350710796430)) (lf 1597507) (lf 140202699514015) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 1925327) (lf 16980484325)) (node (node (lf 1812111379) (lf 109961766567966) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 6107619411) (lf 16443547829)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11658617006051033448476) (lf 139103322218715) (lf 3162371)) (node (node (lf 55528357437477) (lf 16913358972) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021381) (lf 15101313244) (lf 3178813))) (node (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 15906480325) (lf 16040911023)) (node (node (lf 46731190509573) (lf 15033172003) (lf 46731190509573) (lf 46731190509573)) (lf 1098981675319574692) (lf 134705007206597) (lf 8121024568)) (node (node (lf 102814874558611) (lf 16644595832) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 8265136760400524181660) (lf 3522823)) (node (lf 810742502202318980) (lf 8412670172895966150788) (lf 125909316706469) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 8486430125394151096454) (lf 1071983720075411622)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 14966972559) (lf 811091)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 1107986125593821334) (lf 1108003719927611542) (lf 2072701)) (node (node (lf 990895282651824268) (lf 136353669906516) (lf 990895282651824268) (lf 990895282651824268)) (lf 105015642808479) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 936859236700815496) (lf 876643)) (node (node (lf 927837191354310790) (lf 123155772080156) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450153) (lf 15101206733) (lf 1859795)) (node (node (lf 12282224791) (lf 12214362166) (lf 12282224791) (lf 12282224791)) (lf 16845889723) (lf 53332555816989) (lf 1720444884832075870)) (node (node (lf 999903581552427150) (lf 126459138850916) (lf 999903581552427150) (lf 999903581552427150)) (lf 811075) (lf 9371954918371161129118) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 1679437) (lf 16980484269)) (node (node (lf 10403094675) (lf 125354929586206) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 14698586323) (lf 16712130775)) (node (node (lf 1228948) (lf 14362001475) (lf 1228948) (lf 1228948)) (lf 16980091067) (lf 139103053766813) (lf 3252619)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 117111747322053) (lf 1859683) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 15906480269) (lf 140203773452495)) (node (node (lf 10182981046450943836164) (lf 16643981347) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1098981675319459988) (lf 990909030104334484) (lf 2040054)) (node (node (lf 837756402579759250) (lf 17047249022) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672815) (lf 9298167940976408625308) (lf 3178773)) (node (lf 1368103) (lf 56630687899719) (lf 1099004218327990436) (lf 3244363))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 61029942616103)) (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 6375989319) (lf 16040730801)) (node (node (lf 99516339626131) (lf 11274838056) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947558) (lf 1761367) (lf 8389615675)) (node (node (lf 33537051025429) (lf 126457259802696) (lf 33537051025429) (lf 33537051025429)) (lf 12819325087) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 57729796874311) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1369121227842879504) (lf 53331750395977) (lf 2056437)) (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 14967087323) (lf 1711436586065559612)) (node (node (lf 86441664369572614550798358) (lf 126458199326806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341489) (lf 140202833862815) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 96768366002312) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 936828446616682632) (lf 139648446742556) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959857203) (lf 14027399313) (lf 16712114405)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 33539064504349) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 53328528777233) (lf 15435915366) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 12986944728738600452128) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 5167947789) (lf 1957999)) (node (node (lf 14161207443) (lf 11274616867) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608782356) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 16980091061) (lf 123709890863261) (lf 3375365)) (node (lf 125905692598437) (lf 125907571875973) (lf 59930162520133) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 127008023060679) (lf 13208364209916567371846)) (node (node (lf 24740957921293) (lf 86871082516496) (lf 24740957921293) (lf 24740957921293)) (lf 11879702671) (lf 14966989007) (lf 130857723101360)) (node (node (lf 12147990677) (lf 117659019165736) (lf 12147990677) (lf 12147990677)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 85837127663781805736230924) (lf 138551887888456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17114325175) (lf 69825498701855) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (lf 89462576903014139050622984) (lf 12101424440460528091144) (lf 57731273269289)) (node (node (lf 43432789811215) (lf 98966515908636) (lf 43432789811215) (lf 43432789811215)) (lf 1450159) (lf 123709085573321) (lf 2056439)) (node (node (lf 47832446984199) (lf 125356405981236) (lf 47832446984199) (lf 47832446984199)) (lf 4228341787) (lf 14967070931) (lf 1139548161054703836)) (node (node (lf 105014031999119) (lf 139652339056726) (lf 105014031999119) (lf 105014031999119)) (lf 12752224432) (lf 140202699579599) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 1925325) (lf 68726792233005)) (node (node (lf 936845489248239752) (lf 100066161770526) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282405043) (lf 5839167571) (lf 16980549845)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810925) (lf 68725718556701) (lf 1148555359906676926)) (node (node (lf 811043) (lf 139653412798566) (lf 811043) (lf 811043)) (lf 46734143692805) (lf 1585320401323032608) (lf 3506487))) (node (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 15906513101) (lf 13503584176538449985582)) (node (node (lf 46731190509587) (lf 13422362659) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 1531270608053633044) (lf 991336)) (node (node (lf 87421711769747) (lf 1597547) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 139103053717661) (lf 3514795)) (node (lf 99517413499013) (lf 125908377182341) (lf 13134568226422340206628) (lf 3375433)))) (node (node (node (node (lf 106662426886276) (lf 3424599) (lf 106662426886276) (lf 106662426886276)) (lf 127004935774343) (lf 118211393151111) (lf 131407143297191)) (node (node (lf 95117487743109) (lf 100065222246416) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 16040714439) (lf 1007715)) (node (node (lf 14295670933) (lf 11275165736) (lf 14295670933) (lf 14295670933)) (lf 855784546461073558) (lf 1108007568553951430) (lf 17114816699)) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015911309471) (lf 123710025195735) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582280) (lf 110514274869385) (lf 66527500509225)) (node (node (lf 96217938911367) (lf 109961632350236) (lf 96217938911367) (lf 96217938911367)) (lf 11879686289) (lf 14027448465) (lf 2056419)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (lf 12685107355) (lf 9224371956933029675162) (lf 1139544861982818492)) (node (node (lf 999886538786652302) (lf 136354475212896) (lf 999886538786652302) (lf 999886538786652302)) (lf 565315) (lf 9371954918371161194702) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 1794243) (lf 15906676941)) (node (node (lf 1812127763) (lf 116558836432926) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 5839151123) (lf 16443416757)) (node (node (lf 10134659209) (lf 13423370312) (lf 10134659209) (lf 10134659209)) (lf 11658900734477227884572) (lf 123709890977949) (lf 3187075)) (node (node (lf 29139809902597) (lf 17047576702) (lf 29139809902597) (lf 29139809902597)) (lf 97926090784102505085681668) (lf 123709958095056) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 13758931085) (lf 17114718415)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319574676) (lf 121510330671253) (lf 8121024568)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 34638576148511) (lf 9298167940976811344028) (lf 3178765)) (node (lf 1026915284316102788) (lf 1630279) (lf 1099008066820260036) (lf 3539273)))) (node (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (lf 127005875298439) (lf 8486466157489704943750) (lf 1108012517094375590)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 16040714383) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989974220062870) (lf 1108007568553853078) (lf 68727732019261)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3424613) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 936859236700815496) (lf 1007723)) (node (node (lf 1187857) (lf 125354795368476) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 123709085556881) (lf 1859763)) (node (node (lf 14429708439) (lf 13087719478) (lf 14429708439) (lf 14429708439)) (lf 12550824091) (lf 68725718605909) (lf 1720444884832075838)) (node (node (lf 8191210140077751713934) (lf 15772450916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1614019) (lf 9371954918370892693662) (lf 3424565))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 7315529805) (lf 15906480301)) (node (node (lf 12013707411) (lf 126454441230366) (lf 12013707411) (lf 12013707411)) (lf 33538930286629) (lf 14295916691) (lf 16712130743)) (node (node (lf 10067542152) (lf 14362894422) (lf 10067542152) (lf 10067542152)) (lf 139100906021045) (lf 123709890928845) (lf 3260675)) (node (lf 55528894275589) (lf 125907840344261) (lf 6913040483) (lf 3178821))) (node (node (node (lf 11342585993) (lf 3359103) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 1695823) (lf 140203773452463)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 1098999269653364884) (lf 2040052)) (node (node (lf 981886983952629915) (lf 116561655005256) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672799) (lf 1826911) (lf 3227925)) (node (lf 30239724216359) (lf 47833655336967) (lf 1099008066820014244) (lf 3293515))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 57731273252903)) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 7449731143) (lf 15906513073)) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835947542) (lf 47834326425623) (lf 8523833435)) (node (node (lf 33537319477269) (lf 13422649416) (lf 33537319477269) (lf 33537319477269)) (lf 17114325179) (lf 69825498701911) (lf 3326235))) (node (node (node (lf 78582687194285503361908741) (lf 3375457) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 22542605918217) (lf 57729259986953) (lf 57731273498665)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 53331750395921) (lf 2007267)) (node (node (lf 30238650327047) (lf 116560312827956) (lf 30238650327047) (lf 30238650327047)) (lf 66524279119913) (lf 14832853203) (lf 14020088513050138345532)) (node (node (lf 86441664369572614550765582) (lf 15772336214) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12752224432) (lf 140202699612375) (lf 3457321))) (node (node (node (lf 79187223900077411688054791) (lf 3408231) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96768365985928) (lf 1695949) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 10603487262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 15101206673) (lf 16712114389)) (node (node (lf 118208171532435) (lf 125356540198966) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860085) (lf 68725987057741) (lf 1148555360443678942)) (node (node (lf 1297054836638056464) (lf 15772467302) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 46734412161093) (lf 1585320401457348640) (lf 3408183))) (node (node (node (lf 9731907719) (lf 3539315) (lf 9731907719) (lf 9731907719)) (lf 7315234829) (lf 7315496973) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 12080021539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 1744981) (lf 16577781943)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 12684992669) (lf 139103322218653) (lf 3416479)) (node (lf 99517145063557) (lf 125908377247941) (lf 59930162520101) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 118210990497927) (lf 13208364209916567371814)) (node (node (lf 42333143965709) (lf 9663963152) (lf 42333143965709) (lf 42333143965709)) (lf 16040468655) (lf 16040730831) (lf 130857723101360)) (node (node (lf 14295474325) (lf 123156577386536) (lf 14295474325) (lf 14295474325)) (lf 105015642742935) (lf 1540282755446259734) (lf 16980599003)) (node (node (lf 103914386186381) (lf 139651399532616) (lf 103914386186381) (lf 103914386186381)) (lf 12819226783) (lf 69825364451415) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678582308) (lf 12101532526851584983048) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 100066027552796) (lf 87420906365063) (lf 87420906365063)) (lf 11879702673) (lf 14027448521) (lf 2023651)) (node (node (lf 10256632915856606773254) (lf 126455917625396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 94905178124558541550665754) (lf 16846151899) (lf 1139548161054703804)) (node (node (lf 122606218043535) (lf 125359358771296) (lf 122606218043535) (lf 122606218043535)) (lf 1556656) (lf 122609976598687) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 1695939) (lf 13429720636300764741676)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 6107603027) (lf 16980549813)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 68723570810909) (lf 68725718491165) (lf 1148553160883421374)) (node (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 123710025212113) (lf 3522871))) (node (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (lf 12684992677) (lf 14027432077) (lf 17114718439)) (node (node (lf 46732801122323) (lf 14227767331) (lf 46732801122323) (lf 46732801122323)) (lf 134702859460773) (lf 12544200348022960848916) (lf 8121024568)) (node (node (lf 102815008792731) (lf 1925315) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 139103053652125) (lf 3547567)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 13134550210374361710628) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 100617059360903) (lf 127008023044231) (lf 1108016365720846534)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 13893165199) (lf 1007699)) (node (node (lf 99516339626117) (lf 15771959336) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161190) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 990895282651873428) (lf 126458065109076) (lf 990895282651873428) (lf 990895282651873428)) (lf 140200551866551) (lf 140202833862875) (lf 3293473))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678565896) (lf 114912455598217) (lf 893035)) (node (node (lf 927828394321764486) (lf 116558702215196) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450157) (lf 123709085556937) (lf 2056403)) (node (node (lf 14429642899) (lf 138550545711156) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 1810525) (lf 2089087)) (node (node (lf 999903581552459926) (lf 138553498501216) (lf 999903581552459926) (lf 999903581552459926)) (lf 581699) (lf 8265145767599913156766) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 1925339) (lf 15906676909)) (node (node (lf 82814444134824463330082835) (lf 117658348077086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 6107586579) (lf 17114800375)) (node (node (lf 10067542152) (lf 14227767363) (lf 10067542152) (lf 10067542152)) (lf 12685107381) (lf 139103053766869) (lf 3195139)) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 15101313232) (lf 3277119))) (node (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 15906611405) (lf 17114718383)) (node (node (lf 46732801122309) (lf 15435874339) (lf 46732801122309) (lf 46732801122309)) (lf 1098977826827436180) (lf 134705007206549) (lf 16712122612)) (node (node (lf 102815008776339) (lf 16913031292) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705591) (lf 9298167940976811278492) (lf 3522833)) (node (lf 1026919682362613892) (lf 47834058006599) (lf 1099008066820260004) (lf 3162443)))) (node (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (lf 819750800968704134) (lf 1646665) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 125353990062096) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 68726792364093)) (node (node (lf 34636831121431) (lf 139652204838996) (lf 34636831121431) (lf 34636831121431)) (lf 140200551833759) (lf 123710025162911) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3457381) (lf 4764803079) (lf 4764803079)) (lf 792726454291169416) (lf 110514207752328) (lf 1941739)) (node (node (lf 82209907356971112272592904) (lf 126454307012636) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1450129) (lf 14027432081) (lf 1728691)) (node (node (lf 12282159239) (lf 109963377180726) (lf 12282159239) (lf 12282159239)) (lf 16845856923) (lf 68725718605853) (lf 1720444884831944766)) (node (node (lf 18144022470673) (lf 136354743648356) (lf 18144022470673) (lf 18144022470673)) (lf 1630403) (lf 9371950412022486253726) (lf 3473717))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 40133315338247) (lf 40133315338247)) (lf 4094042157) (lf 5436448781) (lf 139104127590605)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (lf 33538930286613) (lf 14698602707) (lf 17114783975)) (node (node (lf 1228936) (lf 15033172035) (lf 1228936) (lf 1228936)) (lf 139100906021021) (lf 139103322218709) (lf 3293443)) (node (lf 88255274378863047984037892) (lf 112713432342661) (lf 106993846205060452603936802) (lf 3227973))) (node (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (lf 3288719399) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 10537312403) (lf 17046683683) (lf 10537312403) (lf 10537312403)) (lf 34638441930791) (lf 1098995421161226388) (lf 2056315)) (node (node (lf 981886983818403986) (lf 117661166649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216607263) (lf 53332690034775) (lf 3277077)) (node (lf 56628003282983) (lf 56629748359175) (lf 1892455) (lf 3342667))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (lf 11879702695) (lf 100949364644900102929432590) (lf 15973843152)) (node (node (lf 117110136283283) (lf 109962437656616) (lf 117110136283283) (lf 117110136283283)) (lf 11437233557518980268054) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 15772221512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819292335) (lf 53332690001951) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (lf 31339370061833) (lf 57729796874309) (lf 66527500755017)) (node (node (lf 17043571204103) (lf 10469269532) (lf 17043571204103) (lf 17043571204103)) (lf 11879702697) (lf 53331750363153) (lf 2007251)) (node (node (lf 47830836371463) (lf 117659824472116) (lf 47830836371463) (lf 47830836371463)) (lf 1531963) (lf 16846135515) (lf 1711436585126035516)) (node (node (lf 105014032031895) (lf 136353804124246) (lf 105014032031895) (lf 105014032031895)) (lf 12752224432) (lf 122610245099679) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 1679555) (lf 68726792429645)) (node (node (lf 936845489248256140) (lf 92369580261406) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959873587) (lf 8265082710607389065360) (lf 16712114357)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 68725987057693) (lf 1148555360443678910)) (node (node (lf 303139) (lf 136354877866086) (lf 303139) (lf 303139)) (lf 55530505183301) (lf 12986944728738600452128) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 14027432133) (lf 69826438291503)) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 16577650871)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 16980091053) (lf 139103053717709) (lf 3449251)) (node (lf 125906229469349) (lf 117111747289221) (lf 59930430971973) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 127007083520135) (lf 13208337187768711561254)) (node (node (lf 9887797121270329483268) (lf 92368640737296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 14027448463) (lf 15973613744)) (node (node (lf 12147925125) (lf 125355600674856) (lf 12147925125) (lf 12147925125)) (lf 135802505322647) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 121508719730829) (lf 117661971955796) (lf 121508719730829) (lf 121508719730829)) (lf 17114325167) (lf 69825364418639) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (lf 89464347790445215167578120) (lf 12101532530700077023240) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 11879686313) (lf 15101206735) (lf 2023635)) (node (node (lf 10256777031044682629126) (lf 12080472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819341499) (lf 14967070875) (lf 1139548161054572732)) (node (node (lf 122608365592727) (lf 126458870415456) (lf 122608365592727) (lf 122608365592727)) (lf 1540272) (lf 140202699579551) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 5704933395) (lf 16443547861)) (node (node (lf 118209782145159) (lf 139650191573046) (lf 118209782145159) (lf 118209782145159)) (lf 68723570745373) (lf 123709890978005) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 16644923512) (lf 29140078370853) (lf 29140078370853)) (lf 55531042086981) (lf 123709958095056) (lf 3391803))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 14832738501) (lf 16040911055)) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 1531274456545656852) (lf 991288)) (node (node (lf 120407194837147) (lf 16643981379) (lf 120407194837147) (lf 120407194837147)) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3383707)) (node (lf 125906229436549) (lf 8412634141899923931268) (lf 13134568226422339960868) (lf 3424585)))) (node (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 7896134315035445444742) (lf 1108016365720846502)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 16040845519) (lf 1007667)) (node (node (lf 117108525670533) (lf 136350717116456) (lf 117108525670533) (lf 117108525670533)) (lf 1107989974220161174) (lf 1108007568553951382) (lf 9372081034554964132026)) (node (node (lf 990895282651873420) (lf 15772319828) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200551866527) (lf 123710025195679) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 114362699792580) (lf 909419)) (node (node (lf 927837190414786694) (lf 117658213859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 14027432137) (lf 2056371)) (node (node (lf 10671546503) (lf 139650057355316) (lf 10671546503) (lf 10671546503)) (lf 12819325083) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 999903581552459918) (lf 139653010145376) (lf 999903581552459918) (lf 999903581552459918)) (lf 680003) (lf 9371954918371161194654) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 128655344124076) (lf 1053962173398220994) (lf 16980484301)) (node (node (lf 10134659219) (lf 123155906297886) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14430150867) (lf 16712130791)) (node (node (lf 10067542152) (lf 14228676692) (lf 10067542152) (lf 10067542152)) (lf 12685107357) (lf 121510733455517) (lf 3227907)) (node (node (lf 55528088969221) (lf 139654620758136) (lf 55528088969221) (lf 55528088969221)) (lf 97926681115943859833552900) (lf 15101296848) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (lf 15906218125) (lf 14832738445) (lf 16040714415)) (node (node (lf 10182836931262867980292) (lf 1925155) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9002857884217955877012) (lf 1098999269653364932) (lf 16712122612)) (node (node (lf 120407194820755) (lf 17046683715) (lf 120407194820755) (lf 120407194820755)) (lf 34638307647519) (lf 9298154428528259072156) (lf 3358995)) (node (lf 1026919682631049348) (lf 56630151028807) (lf 1062975421309026468) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 57729259987013) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 126453501706256) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 1712209) (lf 1666398938913718322)) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (lf 31339772813353) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 34636696838159) (lf 123159664394326) (lf 34636696838159) (lf 34636696838159)) (lf 140200551768223) (lf 140202833862863) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 96768366002340) (lf 114362699792520) (lf 1958123)) (node (node (lf 82209907429036952849072136) (lf 136349911810076) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 15101206729) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 116560447045686) (lf 14429642887) (lf 14429642887)) (lf 9224227824150620029082) (lf 53332555767885) (lf 1720444884026638398)) (node (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 1843297) (lf 3506485))) (node (node (node (lf 40134925950983) (lf 3359091) (lf 40134925950983) (lf 40134925950983)) (lf 7315267629) (lf 6241755205) (lf 139104127590573)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 14430134419) (lf 17114783959)) (node (node (lf 1212552) (lf 15033983072) (lf 1212552) (lf 1212552)) (lf 12685058221) (lf 123709890928797) (lf 3326211)) (node (lf 99517413531813) (lf 125908377215173) (lf 15504023779) (lf 3260741))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 6376005711) (lf 16040960209)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 34638441930775) (lf 9003002017000365523092) (lf 8523849851)) (node (node (lf 981886983952621714) (lf 123158724870216) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732696719070832476190) (lf 69825498701915) (lf 3326229)) (node (lf 30239321546759) (lf 56630687948871) (lf 61029942616163) (lf 3457359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a4edc3f90a0d 0x4a4eec3ff0b06 0xc6a4efc06500e2 0xbe2189c3130d62) (w 0xc5a177c2ef0d52 0x794177431b8596 0x1bfc39e4115822a 0x14224f1c37b13c3)) (q (w 0x9bc0c849e58996 0xe3c12b49e784da 0x1a5439e49e9870a 0x1b403b801293d7) (w 0x20e6439883893db 0xfc24f7c4730145 0x1cc24f8c6d10da6 0xbca398c7330d46))) (q (q (w 0x16ac289473386c2 0x21f440749f38dbe 0x10b428687eb13eb 0xc1a4fbc3f90c56) (w 0x211c3e5860f0d36 0x205440b87690ed6 0xfe431582010a1a 0x27e643e87c28ed3)) (q (w 0x21c24fdc58b13c5 0x27fe41389fd90e6 0x280e2e28a018e3e 0x17ea502c6470a8a) (w 0xc0a2fbc5f70d4a 0x774124837903f6 0x1d4c3ac87990f5a 0x17ee00287510eae)))) (q (q (q (w 0x1e6635886bb0c2d 0x281e35786b50e89 0x13ec328803507dd 0x1b2c386872b09ee) (w 0x3640bc4a0989b2 0x1cf434b83049417 0x1dac44087cb141b 0x283e40988170ece)) (q (w 0x13e2508c69d0a11 0x13ea27cc5010d4e 0x1b2c39585018d6a 0x285616083049427) (w 0x1c2c3954a178252 0x132c2744a198d96 0x4ec36f85169437 0x3fc0878012943b))) (q (q (w 0x288643e887a943f 0x1c8c39e8a2390de 0x289e37f8591144b 0x28a609881370025) (w 0x145628a86af0a35 0xbca515c599080e 0xf8427e4a2d8d42 0x24aa518c119145f)) (q (w 0x2752519c9350ca2 0x1caa51ac6c70d9a 0xe3412b4a378d56 0x1c2c3974a398706) (w 0x28f608984fa9477 0x203c51fc87d1005 0x1eec43487869483 0x27a433a829a9487))))) (q (q (q (q (w 0x1a8437c4a4584ae 0x21b43fb46fb8df6 0x29261c881b0948f 0x21ec525c87d1049) (w 0x13aa527c5c9149b 0x294626585071482 0x217e3b7885f0d3d 0x1eda529c8690f75)) (q (w 0xe741894a5593f2 0x296634c85ec94af 0x296e370839d062d 0x209c52ec8731009) (w 0x298632885f294bf 0x170c525ca4b101d 0x299619082e494c7 0x290e0c58a4305cd))) (q (q (w 0x186a533ca4b0a0d 0x20b44154a698816 0xc5a535c5c71057 0x102c28c4a6d8dce) (w 0x29c636086f494df 0x145a403c869100d 0x1a5439c4a738b3a 0x13bc52f85c294eb)) (q (w 0x29e61ec84f694ef 0x28f253dc70b0e59 0x26ec12b4a3d8da6 0x145253ec1df03ce) (w 0x18844d64a7f881a 0x4b63c0812c9503 0x26723c0c2af04ad 0x13e2541c99713d2)))) (q (q (q (w 0xae41d74a8587b2 0x1f0e3e18302950f 0x2992544c4bf0bad 0x44c47f4a658582) (w 0x44c4914a8b9212 0x44c49f4a8d92f6 0x44c4cc4a8f923a 0x19443984a919266)) (q (w 0x1e263b587889527 0x2a5636086cb1331 0x2a5e49b81131339 0x2a664938a6f1259) (w 0x110c3d888230ff5 0x19d412b4a9b8492 0xd641b38a9d8c7e 0x2a8636c86f4953f))) (q (q (w 0x2a8e36686c11265 0x1bd2552c20f0631 0xae41d34aa78db6 0x2aae20680129553) (w 0x1a22556c1df05dd 0x2ac63288aaf8cea 0x46a559c371062d 0xe441d64ab581b2)) (q (w 0x9243b087b2956f 0x2ae635385188f67 0xc5a55dc4d709f5 0x83c1894abd8dc2) (w 0xc843774abf8712 0x2b0e07e81549583 0x95a562c69b0bd9 0x16bc50e4ac78e1e)))))) (q (q (q (q (q (w 0x2b2616582f2943b 0x2b2e21e8467087d 0x1ee2566c26704ad 0x25c40094acf90e6) (w 0x2b4e353872e95a3 0x2b562b686570e61 0x2b5e405882d0f7d 0x2b6e2758ad985ca)) (q (w 0x2b7641e885d1011 0x172a56fc5ed09d6 0xb4c0094ae194be 0x2b96104831295c7) (w 0x13b2573c39504ad 0x13ba574c2e70d3a 0x20b44054ae195c2 0x2aae1de8aaa95d7))) (q (q (w 0x79c576c2b90489 0x2bc6322873095df 0x2bce2ad854f08ad 0x210a57ac59d0a29) (w 0x2be641b8af790fa 0xc6257dc7050e79 0x183a57ec6af0d7a 0x3640d84af995f2)) (q (w 0x2c06328868895ff 0x922581c2bf0631 0x1b5437a47b18f62 0x2c1e2d185d4960b) (w 0x2c26197828f0741 0x19f2585c2130485 0x2b8c18c4b0d8926 0x2b8e10886e5081e)))) (q (q (q (w 0x1244291846f08ad 0x14ca587c5d50bae 0x9120b9c4e102e6 0x77c12244e18562) (w 0xae41d64b11855e 0x2c564f585089627 0x2c5e3b7880f10f6 0x4a58cc5c9104a)) (q (w 0x57a58dc13f026a 0x233c0094b1d8216 0x4ec09f8135119f 0x2c862a3818a963f) (w 0x1a22591c6e70631 0x2c9e1228b2584e2 0x2ca609e81330025 0x90a58cc5851631))) (q (q (w 0x2ca44a74b2b8572 0xda41d74b2d92f2 0x294e5298874965f 0x1c8a598c86910e9) (w 0x151c3914b3394a6 0x2cde2b48a84966b 0x57259cc07d02ad 0x1b1437b4b3b80fa)) (q (w 0x2cfe29a8722967b 0x1c825a0c3eb09f9 0x27e44374a239446 0x289637f8a249687) (w 0x2d1614782870749 0x1ee63dc88730f41 0x27b45a3c10902bd 0x27b25a4c1331652))))) (q (q (q (q (w 0x2d240ae815901fa 0x2d2e29785b29693 0x2d360dc81b10922 0x1afa5a7c3df0bf1) (w 0x2ccc17047158e2a 0xb8a5a8c34d0a8e 0x291c4294b538d3a 0x204a523c6690886)) (q (w 0x2d5e4408b5590d2 0x20a43f7c8690fdd 0x2d6e2e4842f16b3 0x1f1a5aec70b0e89) (w 0xc0c3e3c88110d2 0x219c3ab4b5f8e7a 0x2d8e00287ad16c3 0x95a5b2c7170d7d))) (q (q (w 0x21a43d14b6786d6 0xd6e1ad8b668f47 0x110c0028b610ff1 0x280650085c096c3) (w 0x2d9e3b288710e45 0x172c5b4c9ff0e45 0x2db616082e096d7 0x141a5b7c6930bd5)) (q (w 0x21cc3f64b718b0a 0x15642994b73900a 0x19742f94b7582de 0x2dde16083028cbb) (w 0xd761ae836d04ad 0x1cf21b6c1d50bd9 0x1d843af4b79949a 0x1d8616780e48ebf)))) (q (q (q (w 0x110c3b9886b0fe9 0x221441585c08ee7 0x205a5bdc9fb0b16 0x2dfe3e58b7d905a) (w 0x95a5c0c1d50459 0x1bfc38f4b8385a2 0x150c07984e8970b 0x2e2637f8722970f)) (q (w 0x1bfc2c5837b16bd 0x2e364ff85ca9717 0x2e3e0ea86310bd9 0x17125c8c3810751) (w 0x297c2e24a6794ce 0x2e561a083aa9727 0x1a24244865b08ad 0x17125cbc3bd0d1e))) (q (q (w 0x9ac3434b9996d2 0x292c2e24b9b8d1e 0x1a1c5cd8660973b 0x2e7e38982569737) (w 0x1a225bfcb7f060d 0xd9451c4ba18c8a 0x139a5d1c3af075a 0x127c2e54ba58792)) (q (w 0x2ea64038874974f 0x202c391869509d1 0x1efc3b3876b10ea 0x1d5c00247678f76) (w 0x1dbc3e147578eb2 0x1dae36185f28eb3 0x132c2748a4116e1 0x1a3c23586608edf))))))) (q (q (q (q (q (q (w 0x137438a47bb8d12 0x1f0e3d9885a8e2b 0xc5a405c49f0d15 0xbc25d5c2171706) (w 0xce435f4bad8596 0x85c12b8bab05a2 0x1e9e3b687a6975f 0x4a3e6c76d0f99)) (q (w 0x83412b4bb1859e 0x65e0b681969767 0xe923b6c76d0f81 0x2d8c12447c1856e) (w 0x2ed6322871e96c7 0xb8a5dbc1ed1759 0x1eb41244bb98ece 0x2eee5d484e88f5b))) (q (q (w 0x1fe42214bbd8e3e 0x2efe1aa82568ff3 0x139c5e0c6950e45 0x1d963b2880510e2) (w 0xbca402c8390f41 0x21743f84bc384da 0x2f1604881988fe3 0x1cf25e3c65f0be9)) (q (w 0x1d440024bc98d2e 0x21743d247518ea6 0x1e962a185c48ea7 0x14325e5cb7f0a15) (w 0x190c5cf4bcd823a 0x16145ce8b70973f 0x2f3e3858746973b 0x22b25e8c4cb16e1)))) (q (q (q (w 0xb041834bd38a86 0x2f5e1f585f897ab 0x8c25ecc37b144d 0x6525edc1d50c62) (w 0xacc0634bdd82d6 0x143452585c897bf 0x2f8e15f831697c3 0x2f9648585851235)) (q (w 0x2f9e082816b01c9 0x7c25f4c5430edd 0x3cc5f44beb8056 0x2fb643e879e97d3) (w 0x13ea5f7c07b0191 0x5bc0ca4bf18ad6 0x1be636b86f897e7 0x2ee61a680f31771))) (q (q (w 0x6625fac76705cd 0x6fc5cc4bf7804e 0x72c3e14bf9869a 0x1204142869f0cd2) (w 0x18d4131834505b2 0x1c8c2e0873913c2 0x209444088630e3e 0x21f4434882d10de)) (q (w 0x1dbc4078813102e 0x150437f84cb17a2 0x203e26b85168f87 0x1afa40bc6d71679) (w 0x1f0a19dc33d0676 0x128c2e0433d8b0a 0x218e02d81548f87 0x57a5fdc291016d))))) (q (q (q (q (w 0xd7c5df4bfd8102 0xaee15d8bee977f 0x1a3a5f7c0e309c5 0x29541714bff8912) (w 0x30061e184f894ab 0x2ee2601c4d709f9 0x2ea43914bb98a96 0xd34079854b1436)) (q (w 0x1a3c2358688980b 0x302614880b8980f 0xeba605c26703e5 0xcc0f98c0d84ce) (w 0x2fbc35f4c0f85e6 0x190c22a864112da 0xea41548bbe97df 0x152c50d4c11875a))) (q (q (w 0xebc15989e89827 0x99c1784c158752 0x305e135872d0d6e 0x2a6a60cc54b09d1) (w 0x10e260dc16502ce 0x2dcc2184c1d897e 0x307e3638aa096e7 0x144a598cb311075)) (q (w 0x164c2894c218b32 0x137c28c4c2389ba 0xbba612c6e7028e 0x1d22613c3af04ce) (w 0x30a6373838b0b36 0x13a2615c59113ad 0x2efa616c9e51482 0x95a617c36313a2)))) (q (q (q (w 0x1d221abc35706ca 0x2eec3914c318b46 0x30ce37f854b1777 0x93416681f305e1) (w 0x303e60782f0986b 0x30de02b80590631 0x30e633286671535 0x185a61dc6990c1d)) (q (w 0xa3c10f4c3d8bbe 0x3106025815c987f 0xc6418b8c37187d 0x142a61fc1410a32) (w 0x132c1fc8a1b1482 0x57c01582f49887 0x16444f14c45821e 0x311e6228a2893c7))) (q (q (w 0x28e4624c2ab0759 0x31361af8c4b977e 0x3cc1a6854b15d1 0xebc1c3835695d3) (w 0xd5c5c84c4f875a 0x313c15a82ab04ae 0x314625a85d69723 0x59c2904c538ac2)) (q (w 0x315e5d4872498ab 0x21a441d4c5989da 0x1c9459885ea9077 0x17a20e8c64903a2) (w 0x28fc43d4c5b95ba 0xebc15a8a3890f7 0x21744234a3f8752 0x317625785d4908f)))))) (q (q (q (q (q (w 0x74262fc59d0ba9 0x16642ea41d1869e 0x158c2eb4c61895e 0x164c2a985d098c7) (w 0x95c1c0831498cb 0x319e15582b5043e 0x87a421cbed1085 0xc5418b8287027a)) (q (w 0x31a603b8b4697db 0x204e43488130a11 0x289a434c0a91835 0x2d8a635c34d0a96) (w 0x5940b180a70152 0x29e0de81a3034a 0x187a409c8131101 0x2ba2636c66307e6))) (q (q (w 0x20a574c8090f7a 0x56418c804b0052 0x217441e4c6f82ba 0x5740148158907b) (w 0x1bde36186f698e3 0x5740ac80ff13bd 0x31ce14383ac93bf 0x31d61af8bbf1472)) (q (w 0xea41d782b31471 0xaa4057829a98ef 0xd7c5df8c751472 0xad412b429b98ee) (w 0xea41d78381070e 0x313c155835698eb 0x31ee1c0825698f3 0x5b419f4c7d83da)))) (q (q (q (w 0x2d5e5ab89e498ff 0x3206370838b0629 0x146c06e8c370025 0xf0c2f6451b8a2e) (w 0xa401582ee9907 0x321e3318614990b 0x13a2644c16d0329 0x152c26589e310f6)) (q (w 0x22fc4a589a711ba 0x39c4ea89d71522 0x322e31486ea90f7 0xc8c4a4821b138a) (w 0x2efc4b689cf143e 0x32361d483ad050e 0xefc1e0845316c9 0x18cc314898296cb))) (q (q (w 0x25b46228b28991f 0x32461658c73177e 0x562649cc8f0dd5 0x31cc5df4c919922) (w 0xc8c6488949192b 0x32444e78c949923 0x872646c3a9191a 0xbcc0aa82cb0096)) (q (w 0x325615a83ae9923 0x87264bcc41143d 0xa3c1868c9980aa 0x326e328872c861b) (w 0x24f464ec6330dd5 0xa3c620821c993f 0x2742650c223061a 0x95c321863d0e5a))))) (q (q (q (q (w 0x30bc5d683af04ce 0x95c4b68c969947 0x32445d683af04ce 0x25b464b81589923) (w 0x268a648cc91177e 0x324264bc9950996 0xa3c1868ca10702 0x2eb2646c223191a)) (q (w 0x273c12b8bbf181a 0x2522606c3870702 0x303a648c9cf0646 0x95c16683391936) (w 0x303e1d78289182e 0x278a566c2891599 0x2d5e094859116ae 0x39c0858c19117d))) (q (q (w 0x3296026861a9943 0xbe2653c3391935 0x32a61af83af04ce 0xbcc17c82cd1599) (w 0xaac5df42f9875e 0x32b61d483ad1957 0x324e4b389ed1925 0xe1c1c087191945)) (q (w 0x3fc6458c929947 0xc640ac815d0dca 0x25b45b24c938596 0x328c6498b29061e) (w 0xb2c6228c810702 0x324e08984fc96cb 0x2ca43728c8b12cd 0x31145b28313062a)))) (q (q (q (w 0x303c1d44b658596 0x32be4a68c0f86c6 0x32bc1918c0f13a9 0x303e37d8c910446) (w 0x2ec61798c851761 0xd840858b1d0092 0x32c652089e4995f 0x1b7430f86b30e8d)) (q (w 0x148c23785769967 0x12fc2ea85d70872 0x1a9435d82f0996b 0x27a433d8cb2996f) (w 0x32d265cc35f177e 0x25c450f80570e32 0x2c740af815d0226 0xebc15a89e89977))) (q (q (w 0x310c4e38cb90752 0x1c6465d898910f6 0x269c45f854b01ce 0x15402b8a291636) (w 0xb5c5488971143e 0x57c0ae811d021e 0x302c177487b963a 0x32e633687449453)) (q (w 0x21ee37d8c9110f5 0x32ee35286bb05e9 0xeb465ec2970f75 0xeb265fc7190556) (w 0x135c6494cc1851a 0xd7c65f4cc38da6 0xa343a34cbf977e 0x331e4f48cc5875a)))))))) (q (q (q (q (q (q (q (w 0x32fc1d78c851451 0x17e2514c1530446 0x1b44015802d1976 0x332625f868e997f) (w 0x31c34684790149 0xa5c6648083098a 0x11e615583ad052a 0x306a3afc75f0009)) (q (w 0x6f40c3818b0116 0x2efc65f84789997 0x1b446578bb11952 0x88c0a980491452) (w 0x21ec37d89711922 0x33362c985149453 0x33344d38b731435 0x127c25784b908ae))) (q (q (w 0xa5c3464ccf92e2 0x2ae2668c2ab075a 0x27a461a85bd0d42 0xebc51f82b504ae) (w 0x11d46688bbf0752 0x175c2918577088a 0x26f41e48ccf0baa 0x88c4de8631199f)) (q (w 0x262445f854b0e32 0x12e43298cd099a7 0x33342cc845699ab 0x4a46584cd78a2a) (w 0x269c658ca1b0b22 0x237466a8cd719b3 0xeb45228a3913ae 0xd541af8bbf0556)))) (q (q (q (w 0x1b8c30d4a4592e2 0x133462a4cd58bbe 0x199c665834f1872 0x207c44087410cca) (w 0xd3e37f854b0f0e 0xd3c31587a3045d 0x116466a89c70402 0x273428a8cd70af6)) (q (w 0x336447c896f12e2 0xb344eb82f1039a 0x237412b89e9064e 0x28fc1b88289056a) (w 0x152c52283a9075e 0x30cc4eb422f8da2 0x26241178cd2869f 0x27b4025804d008e))) (q (q (w 0x2a4450f88a1117e 0x39c08580ff0226 0x28a40ac8c7113be 0x252c4b88c9105ae) (w 0x8be43d805b0df6 0x1baa3c3c0630861 0x207e4a287a38c5e 0x287c02b8cb5193d)) (q (w 0x57458e815f0226 0x312243dc93b0e32 0x11e45df4a2993d2 0x1246578cbf1762) (w 0x24ec11181591952 0x207e40f86d110f6 0x327a5d8c3710751 0x21ec40f80ff13da))))) (q (q (q (q (w 0x324411783231276 0xc8c4a6422f8df6 0x8bc60786cd146a 0xe1c6398314845f) (w 0x31145df86a1103f 0x5640af8b29190a 0x1a84606487b8596 0x27b40258c6f0626)) (q (w 0x287c594815d13be 0xb2c111810f01fe 0x25c44e7887b12e2 0x303611789df8df6) (w 0x8bc350831116c9 0x303e1c08acc8623 0x2efc1d483af05de 0xb2c0ac8311103e))) (q (q (w 0x32345b24311845e 0x258a5b2c22f0df6 0x1742619cb290f46 0x114c28c85770b7a) (w 0x27b422683bd088e 0xacc619815d18de 0xe2c1c4838104ae 0x43c07f83a9075e)) (q (w 0x88c1888bbf0216 0x1b4c36886a70e32 0x30345b286a1103e 0x26ea188c22f0596) (w 0x2d9436883110f46 0x328c1d44311981a 0x30364ea8a3506c6 0x2ca40ae804b0631)))) (q (q (q (w 0x274443d810f143e 0x2d9435086cd12ea 0x8bc1888c0d0596 0x86c18c422f8df6) (w 0x21ee3638aa68623 0xebc1d68387177d 0x8bc11486ea93a3 0x32f45df49df93be)) (q (w 0xd8c36386d1139e 0x287e1d683af06be 0x273c14b8cbf0f75 0x4d455083a115a2) (w 0x2a9e0af80490276 0x28e40a8800908f1 0x1241af8361177e 0x1bd43588c4688f3))) (q (q (w 0x94c4b689cf0742 0xd8c1d68aa708f2 0x57c1d7835f06aa 0x27a458289ce88f3) (w 0xd7c1d68a1f08f2 0x289c46e4479875e 0x277c11184788deb 0x269a23cc22f053a)) (q (w 0x152c4eb88dd144e 0x26644f48a391636 0xdc44e78971117e 0x11e408781130df6) (w 0xebc1af83610682 0x11e6117829d075a 0x11c4c48a45199d 0x27b42a5804d0096)))))) (q (q (q (q (q (w 0x252c45f899915a2 0xd841b189cf12e2 0x3fc0738c7102ba 0x88c37d81590226) (w 0x11e44ef8229044e 0x89e117829d075e 0x89c23cc6fb13a9 0x8bc14e83af06c6)) (q (w 0x277e5ab88dc844f 0x89a50fc0ad0191 0x89e11782290dd6 0xc5433a866d043d) (w 0xe5419a86e10e8e 0x8be1cd8ae68453 0xbd2522c54b0e45 0xc52553c6d103de))) (q (q (w 0xe6c3a38ae78526 0xc6258dc6e10e16 0x2d96165831b051e 0xc6a606c5db0c19) (w 0x2f0c17a4c338dca 0x2400381509787 0x315619a86be988f 0x662637c2870625)) (q (w 0x176c3074c8d805e 0x1b8418d4c9f87f2 0x2e7c3a34ca38716 0x13f41ef81f29953) (w 0x12fc21f4caf85ea 0x12c02880c0996b 0x32fe51c83ac997b 0x3122667c55d09f5)))) (q (q (q (w 0xd9c1ac8257070e 0x89c192893119a7 0x194c1ed85f299af 0x1754291857719b3) (w 0x12fc2ef8b490bae 0x18bc491892d1256 0xc9449086330c52 0x4f418b4b49844e)) (q (w 0xaac12b82d10452 0x2e7a114c2690716 0x2d243754cdb851a 0x17425a4c4e519ae) (w 0x2fac2204cd78af6 0x2d3c1ef826d17d7 0x24b449584bf0bbe 0x18cc314862f1246))) (q (q (w 0x12c0094cdd8446 0x8a611483ac99bf 0x33743754ce18716 0xc941138b49124a) (w 0xd9c1ac82569693 0x1ce41f98c8699bb 0x204443f857b0a0e 0x21c425f88730baa)) (q (w 0x18a43918923125a 0x1bfc375854b0c66 0xd5c4558cdd126a 0x89c1928931103e) (w 0x1aa435286a10682 0x3382438c4cb1692 0x1e8c4954c878d42 0x21c449286cf19c3))))) (q (q (q (q (w 0x88c5a48c87126e 0x21c611383251262 0xb4c28c804d0025 0x31a5a4c6e70d7a) (w 0x17f454c80830976 0x24c412b821f04e6 0x4c06e83870096 0xe8c02584571812)) (q (w 0x16742c985990702 0x2d2428d83170632 0x5040ac815d18e2 0x88c43889270dce) (w 0x89c19289311242 0xc944988c7490e3 0x337a438c871044e 0x2f7a54cc15d18e2))) (q (q (w 0x102c041809b0976 0x309410f84571812 0x12c2c9859904ae 0xe241c083871532) (w 0x2d2418b83190a36 0x5040ac815d18e2 0x334c4ea451b8dce 0x30625a4c871139e)) (q (w 0x9441b74bdf81e6 0x29045ef4c878496 0x31e445f84cb13ca 0x23742c8811d139e) (w 0x2d244998a418272 0x13a25a4c871044e 0x29c3c6887d1006 0x14d42b288bf01e6)))) (q (q (q (w 0x23e44b789cd0e62 0x204c4f04cdf8996 0x9ac4508cdf13aa 0xe1c12b82590566) (w 0xebc1d483710702 0x24cc4e785911692 0x4e446e811d044e 0x21c44b88b29002a)) (q (w 0xa345e748138996 0x8a41d44b4999ba 0x88c40989d70716 0x95a114c871139e) (w 0xeb4346838104ea 0x337e2ef86149027 0xdbc1688c671736 0x124424b881304d2))) (q (q (w 0x273c11184af0baa 0x273c63a8227190e 0x157c2ad854f08ae 0x57c01684f90aba) (w 0x2ca411489990222 0x21c44b889cf027a 0xe1c63783ac8453 0xdc41c486f498cf)) (q (w 0x46c16983170deb 0x22fc1a084e50a96 0x319c66e89d506ae 0x31be6388159139e) (w 0x13dc25c85f507dd 0x125c4094ce38bae 0x338a409c4af0baa 0x273c4b8881315e6))))))) (q (q (q (q (q (q (w 0x204e12b826d04ea 0xe041d186a90d76 0x27b4189831915fa 0x31bc4cc81011532) (w 0x25c40ac815d18e2 0x89c4e7822918ce 0xb441b74af390e2 0x132c6164c6f84d2)) (q (w 0x273c5798c74985b 0x33746374af390e2 0xea41d6831706ae 0x319c57989d70716) (w 0x8a44388227139e 0x2bce331861e8453 0x2754637c2ab19b9 0x1b844eb8a41139e))) (q (q (w 0x8a418783a9075a 0xc3e11388711266 0x57c520c02d09f9 0x1abc350811119c7) (w 0x3394187899899cb 0x21c411489711652 0x87c37a8312861f 0x46c4ea800d0a96)) (q (w 0xd041ab8cdd117e 0x139463389d7139e 0x2ca64e78c748deb 0xc4c1c083a31025) (w 0x26640808a9913da 0x88c6338b290dea 0x1ab43508971139e 0x8a437286e10d5e)))) (q (q (q (w 0xc3c0ae815918e2 0xc4a114c871044e 0x146c4d3430f8712 0x88c4e789710452) (w 0x1e42114c6fb10e2 0x288c4f0451b8fb2 0x1e4609c81588deb 0x204e49983231239)) (q (w 0x21c6192831f1295 0x8a437d88139026 0x14d466b4227844e 0x25c637f873a8453) (w 0x2e7a4f6c40f1969 0x288e3a687490cea 0x2a66165813914b5 0x2ca646f81291299))) (q (q (w 0x27464e88cab18e9 0x1d2264ac35f1929 0xe5e5cf8257072e 0xbe435b863d0e59) (w 0xbe61b183a905e6 0x1d2e3a586ab0e99 0x1d3616582cf02a1 0x7ca655c59113c1)) (q (w 0x27ba137c02f04de 0x14460449ef8062 0x335e0288bfa9813 0x19f238bc6430e2d) (w 0xef420d467d8c7e 0x10661de84188837 0x138a20bc3bd082d 0xeec1f844e3877e))))) (q (q (q (q (w 0x27c61dd89f087e3 0xfba1f6c3bb07d9 0x18f433043ef8776 0x2c3631f8b0c8cc3) (w 0x193a673c10b0e65 0x18d4326464f8c6a 0x28b63588a2c8c9b 0xf521ebc3b307ad)) (q (w 0xed420243d58766 0x100e1da8402880b 0xf4a335c6370cd5 0x18dc33443d38766) (w 0x177631c85dc8cd3 0x2afa0eec1c703b9 0x1bc58541498292 0x2d3e3678b4e957f))) (q (q (w 0x2f5a5e3c6c9178d 0x1b4c6494bd78d9e 0x327e3118c9e9927 0x2c9a60bc36b182d) (w 0xeec5874b278562 0x2eae3728baa961f 0x2822127c24f172d 0xef45714a0988a6)) (q (w 0x2e5e2a38bf895c7 0x2eba5fcc6371871 0x71c2fd4baf8dca 0x1d763ae80048bf7) (w 0x123aac7550009 0x1d8c01240058eb6 0x1163b88044804b 0x92206ac77701a9)))) (q (q (q (w 0x1eac124475b8f52 0x9263d782488ec7 0x110a196c7cf0659 0x1fdc22147718fea) (w 0x1ea63fd84428eef 0x121a221c7fd0885 0x206c29044878ffe 0x1ebe40e85208f57)) (q (w 0x1772290c8210a41 0x20d42ee47cf9062 0x177641985dc8feb 0x1a7a3fbc8610d3d) (w 0x21f43c6469f90ca 0x35643e80d48f1b 0xcb23d5c87d0f55 0x21cc3d7432d90e6))) (q (q (w 0x1fde43987f68f5f 0x1e3a243c85d090d 0x20b4290478f905a 0x1e2e3ec878a8a43) (w 0x1123bac7d90ee9 0x21ac3ad40458fb2 0x1dc643587708eb7 0x1d8a3aac86d0ea9)) (q (w 0x21b43bb476390da 0x1dee433877a8eef 0x1f723cdc8670f35 0x219c3f347d990ce) (w 0x1f3e43387ce8fbb 0x123efc8570fbd 0x215c124400590ae 0x1e5641187948493)))))) (q (q (q (q (q (w 0x1d723f0c8230fc1 0x208c3d4475d9046 0x1e163eb87848f53 0x1e5a3bfc7d70efd) (w 0x25b400947978fae 0x113622680128faf 0x4a1dfc3bf0025 0x23a400943bb8776)) (q (w 0x1fee4b580128fcf 0x4a1d8c3b10025 0xf0400943bd877a 0x111e22380128783) (w 0x4a229c4530025 0x258c00947fd920a 0x206e4a980128fff 0x4a40ec9570025))) (q (q (w 0x25e4009482192ea 0x20b64ad80129047 0x4a418c93b0025 0x257c009483392ce) (w 0x215e4908012906b 0x4a42ec8950025 0x4422b40139162 0x2e00584568023)) (q (w 0x1fd2007c00f08ad 0x72c2ee44578396 0x1f3e0e587ce8bbb 0xc4a3fac6cd182d) (w 0x112450448619756 0x219e31386ea90cb 0x30fa435c3a31691 0x7542f7486d8dce)))) (q (q (q (w 0x75456282e08bdf 0x21f603689ec90e7 0x2256319862f1301 0x74c16282c316c5) (w 0x7ca458c2e905c6 0x23a617a8bc30056 0x21ce567883910e5 0x2c007801115a1)) (q (w 0xf8c2204905939e 0x4cc1dd4921897e 0x4cc568493b827a 0x1b9430d4953827a) (w 0xc124adc21112af 0x258e443895f8f9a 0xb041bd89e30642 0x12e434349678252))) (q (q (w 0x167c007496b8ca6 0x99c0fb496d8b2a 0x25d61098abf0482 0x25e61bd8321142d) (w 0xbd24f6c3210dd9 0x2af2504c1e7059e 0x4443fe4ac5845e 0x118454d4b498202)) (q (w 0x17ac2f6863504be 0x305e33686889757 0x143426983fb0ead 0x79417a4c398a12) (w 0x263431689c0987f 0x236431688d099d3 0x2514316893c99d7 0x264c316897a99db))))) (q (q (q (q (w 0x2bf410783be99df 0x33ce26d83ba99e3 0x33d6491862d1255 0x33de4df862d1315) (w 0x356162816301a9 0x90418a83951599 0x1b8433687990486 0x21a40d24cf98422)) (q (w 0x21a60d280ab0346 0x29561608a55142d 0x33ee09e81330ff9 0x33f609e813310ad) (w 0x185c32a820d173d 0x1b743368c170e8e 0x84430b4b9f8bbe 0x177c680c66d19ff))) (q (q (w 0x9a466d4d038dc2 0x21ac1c783ac99b7 0xacc63d486b99ba 0x34161d783a90552) (w 0xaa4683c3870759 0xea2684cd0519ba 0xa54060486b90d6 0xcc1784d0b8512)) (q (w 0x30d661a82cd1a1b 0xea43fa828904ae 0xf4a687c2f9075e 0x9bc0cc4d118fb6) (w 0x13345b0426f85de 0x27ec4eb4b61899e 0xbbc0e685ec9a27 0x13bc27380e70d32)))) (q (q (q (w 0x345e52e88391a2b 0x1cc4397826b158d 0x7f41018b62958f 0x3466385874883fb) (w 0x343e1b186cd1a1d 0xbcc019827103e5 0x1cc439786b705e2 0xb3461a82f29a37)) (q (w 0xacc1548256986b 0x347e1b883a49a3b 0x5a257dc57f15f5 0x80460640d381a6) (w 0x198c2bd874482d3 0x169c26e8b749a43 0x5140724b758e1a 0x34744504d2389be))) (q (q (w 0x29342e24d25939e 0x5341c483169a4f 0x232a694c6e70596 0x2382695c94f0722) (w 0x34ae69583890716 0x297451089eb09d1 0x34b62e28827104a 0x183a697c5a51209)) (q (w 0x162c39f4d318402 0x101c4f94d3386f6 0x11d42aa89049a6b 0x34de3858a7b0e5e) (w 0x241269cc56714f1 0x32a69dc5ad0b4e 0x7fc1834d3d8122 0x2c00788229a7f))))))))) (q (q (q (q (q (q (q (q (w 0x1a450f4d4193a6 0x287e1c883aa80d3 0x68a53fc14b14fd 0xd426a1c8870a36) (w 0x9243ea43518fa2 0xfba1bfc32906fe 0x1c7a3e8c4730062 0x16b428a47d58c76)) (q (w 0x351e38187229a8b 0x1b4c5184347868e 0x35262b489049463 0x5160a2814b15a1) (w 0x352e1db83b309cd 0x193a6a6c65914f5 0x353e31a8771109a 0xa8e151875b0f69))) (q (q (w 0x12a625487711001 0x1ed6371840b0a25 0x1f8a327c25f0c9d 0xecc01083d30ebe) (w 0x200613f83028fc7 0x183a3eac6350fa9 0x9f46064d518082 0xd8c5644d538502)) (q (w 0xfc6a84d558d9a 0x355e336868e9aa3 0x2eb26acc5db0bd1 0x1ce26adc6cd06c6) (w 0x1d2a31dc63b0c6e 0x102c30a4d5d8cda 0x3586261843a9abf 0x1c822ecc5d90bd5)))) (q (q (q (w 0x10ba6b1c64904ba 0xdc1dd4d658942 0x19245b78d629acf 0x358e32c81f296df) (w 0x1ffa6b4c01f0461 0x35ae0058011001e 0xc6a6b6c4d714dd 0xaf44494d6f8dce)) (q (w 0x35ce42a86689ae3 0x1cea6bac2bd1145 0x11bc2ba4d778e0e 0xdac6a64d7989fa) (w 0x12cc063436b8d9a 0x104424e4d7b8162 0x16b405884b30cde 0x35f600883bc893b))) (q (q (w 0x288c6bfc2b50755 0x213c3264d818722 0x216c334484f8f52 0x36164f487469b07) (w 0x361e33882170c2d 0x44005800f1059 0x2d6421849a5934a 0x41c5e18cae96b3)) (q (w 0x32be51886d3059e 0x1b9c206814f0a31 0x12dc1ec84389b13 0x14642d28049120a) (w 0x135c36f8d350a26 0x13342734d8b881a 0x15b42ac89049b1b 0x51469d85148adb))))) (q (q (q (q (w 0x363e4f48a22828b 0xad415589e91951 0x17b440282309953 0x183a402c5db0402) (w 0x176c3128169090a 0x19b46034d918402 0x1ed26c9c66d1952 0xde43d847b589ae)) (q (w 0x365e24f85c29b2b 0x24126ccc40b087d 0x30d26cdc4ad096e 0x11bc1f74d9d866a) (w 0x41c6cfc4fb09fa 0x1c3c39641078012 0x349e69389e09b43 0x162c6d1c6ff1731))) (q (q (w 0x369e0078d669b4b 0x13f4237800b07dd 0x1f344254da989f6 0x16242bf87a89097) (w 0x1d663ac879e9b57 0x274e4e980111a81 0x2efa6a0c14d14b5 0x31dc14d8c11052e)) (q (w 0xad415582568537 0xdae1b589e898ef 0x14726d6c6b705e9 0x15044a64daf87e6) (w 0x2d665ac85c09b63 0x265c469829b1131 0x101c2068d7c9b67 0x36d61ee84409afb)))) (q (q (q (w 0x10f26dbc16f0321 0x8726dccacb07e2 0x36ee30d86150526 0x36f621f802d086d) (w 0x13a26dfc3f1086d 0xbca6e0c5c514be 0x12421c4d0d9a1a 0x371626f83be9b87)) (q (w 0x371e2e28a4d0e71 0x28626e4c6ff0e71 0x31a50cc6570ace 0xbc2156c2ad015e) (w 0x1ac43968d0d1ac6 0x191c2f44d638d56 0x352c4aa43c7878e 0x373610383069b97))) (q (q (w 0x373e240847d0c15 0x2412335c8530cd5 0x16942894dd188ce 0x375633686149ba7) (w 0x15c2488511082d 0x4dc62287fc9baf 0x11242b94dd98262 0x161c46345738af2)) (q (w 0x376e31086ec8af3 0x19326eec11305e5 0x2926efc75b109a 0x9e06380c9004e) (w 0x16846f0c4ab0ba9 0x6cc14a80b69bc7 0x13c05c4de5836a 0x124420d4de78932)))))) (q (q (q (q (q (w 0x37ae36284fc9bd3 0x24041c38cdd18e9 0x245468788ff0642 0x1ff26f6c6fb122e) (w 0x57407f8def80da 0x329c12b4df182b2 0xd8c1d782890fea 0x17d2653c6c9122a)) (q (w 0x197c133872d0d66 0xe0466e8257075e 0x23fc1908901070e 0x24546f686c9194e) (w 0x37ba6f6c6fb122e 0x33ec0ac815d01fa 0x102c6124def98d2 0x2424635890b10da))) (q (q (w 0x1ff45a482d301ba 0x31c40ac815d00da 0x24226f9cdef1152 0x242c0af8c6b0222) (w 0x37cc67d814100ee 0xe2c48d8def1152 0x31ae1b883211202 0x37ce03b810f02bd)) (q (w 0x27c42fa4df19be2 0x99c65b843d1b72 0xd7c25a83af04d6 0x164448d89e90baa) (w 0x15c4858c2d0af6 0x22a43fe854b027e 0x42c08980ff02a6 0x47448a80e71516)))) (q (q (q (w 0x27c647f8df31be2 0x309e4f4835f184d 0x24246138b571235 0x38c09a8caf1216) (w 0x27c40af806d0ffa 0x37cc6f88cfb1202 0x37b448c8c6b11fe 0x231c37d8917122a)) (q (w 0xbe636682f893e3 0x24041908cad11fd 0x5640af807719f6 0x27c437d8917122a) (w 0xeb41468bbe98d7 0x246c2bd874b0752 0x4fc4858b57185a 0x22a43fe89010a96))) (q (q (w 0x42c07f8cfb023a 0x23fc5458df31be2 0x39c4f888c7122a 0x184c21e428d98d6) (w 0x33ec3a38bed006a 0x2b143708c8102a6 0x152c6164cad922a 0x44448589090b22)) (q (w 0x39c08e8cfb0282 0x2184036821e9bdb 0x246c6f6815d0626 0x95c19a8331195a) (w 0xea41d68c8704d2 0x37bc4548719122a 0xa3416b83211202 0x27c446386fb122e))))) (q (q (q (q (w 0x1b845e7428d98d6 0xea463783ac98d7 0x24544f8828d1232 0x6d424c8bfa851b) (w 0x3641c481b10626 0x574036807d0ffa 0x27c609c8c7102b2 0x37c409881370ff9)) (q (w 0x240419088ff1be6 0x1bec48b828d13e2 0x2fee5458158851b 0x1caa637c04b0ff9) (w 0x37b63648cad8ca2 0x340414df58e1a 0x31c40ac815d0236 0xe2c370886a9bef))) (q (q (w 0x14640268b4890d7 0x50426b815902ba 0x334c63a4df98dce 0xea26fdc91519a7) (w 0x24541b18d0f194e 0x37f637d8916994f 0x329c47f8dff8642 0xc42653cdfb1202)) (q (w 0x14d451343118dca 0x1a4c34c8c589c03 0x380e57584ec98b3 0x1c942f48695107e) (w 0x5040ac483f98b2 0xc8462688fe98b3 0x313648a81391202 0x23fc6028c791151)))) (q (q (q (w 0x231c5ab890113a2 0x1bec48b8915189a 0x31e665389190dfe 0x31d44638b571201) (w 0x246448a8c79147e 0xc341d64c79994e 0x1b743368ca90c2e 0x19fc2fb4e05922a)) (q (w 0xef42ea8033006a 0x186c30b80571bae 0x2a2a703c0d70bbe 0x2404485832116ae) (w 0x231c70386e50dc6 0xeb41d7830d189a 0x245c6538919051a 0x177c702891b0df6))) (q (q (w 0xc8463c8a8a989b 0x1b9437189011216 0x243c2ef8e051236 0x245c31389110c5a) (w 0x382614689070df6 0x24240a08c791215 0x381c02a8b49043a 0x246c62682ab1c12)) (q (w 0x189c48885df1c0a 0x1bec48b862d121e 0x22a2626c28d120e 0x319c1ab88ff180a) (w 0x381648a8c7513a2 0x231c64a8c4b147d 0x24041908b5711fe 0x312e48a86ff1c0a))))))) (q (q (q (q (q (q (w 0x572702c65513d1 0x32a2626c15f189a 0x2402703c6dd0cda 0xcc45f68e099bfe) (w 0xe141d48bbf11fe 0x245470382ab18ee 0x245c19089008663 0x23fc19886d50dc2)) (q (w 0x31dc1c283a9177e 0x1baa198c9150556 0x245a1c2cdfd189a 0x23fa626c6fb0dd6) (w 0xd0459f4e0b8642 0x383e02684189c1b 0x384628b85190b32 0x31ba539c13b14e5))) (q (q (w 0xc5c1898c6f85a6 0xefa709c14118e2 0x56463880dd008e 0x231c09d8a730372) (w 0xdc4709890106f6 0x382e70589009c2b 0xc342fb86850759 0x20c1e18c710056)) (q (w 0x185c1f9804d0856 0x127c2ef805b0c2a 0x21fc1a08b66861b 0x198c341873b075e) (w 0x19142fb4e178dfe 0x27f4015802d0e3e 0xc3402687ed0106 0x14d42628e170c2a)))) (q (q (q (w 0x241c2e885d51c2a 0xc3637185df0dfe 0x12e4007800b0105 0x12c6524e15898a) (w 0x2c32985f6994b 0x1a4270bc02b005a 0xaf40088e198ca6 0x329470b80830ffa)) (q (w 0x318418685931c2a 0xc362ef89150dc6 0xc344858c791895 0x189c3168911121e) (w 0x241c62686fb122e 0x329c48c8385051a 0xe3c5df8e0a861b 0x24541d683af0716))) (q (q (w 0xc3448d83318662 0x3764463430d9bfa 0xc844f188ff17f6 0x2464198891b061a) (w 0x312e35886a1194e 0x28f417989fd1c19 0x312c47f8a8b10fe 0x244437289010642)) (q (w 0x1abc35886eb0c4e 0x242414689070d42 0xcc448d86ff061a 0x242c6538919122e) (w 0x375c62e84169517 0x244448785df1b76 0x1bac48386270c5a 0x24041908bfb0092))))) (q (q (q (q (w 0x312e146830d070a 0x33ec626c02b17ad 0x177c6528b4902b2 0x189c3168911121e) (w 0x241c5458c4b0dd6 0xc344848385051a 0xb43fe428d922e 0x2fec6618049026a)) (q (w 0x37e4480832111fe 0x24241c28917051a 0x1db4173428d861a 0x1bec146430d839a) (w 0x24441fc8b5a851b 0x1b940e184a717ca 0x241c18c888f0dc2 0x16c036804b00ca))) (q (q (w 0x37e467d890b02ba 0x4344548b490222 0x2444579873e870b 0x2d6c41283f91442) (w 0x246a545c5850b92 0x1ac435d8a8b0716 0x16c6fc890b070a 0x12c1898371009a)) (q (w 0x129c08688a90386 0x1b44838065111e 0x37fc4808cfb02ba 0xa344868b490222) (w 0x177c3728ca4870b 0x189c3168911121e 0x2bce36d8b3c9517 0x241c1c28a8b122e)))) (q (q (q (w 0x240467d815d00da 0xe160888b491bfe 0x1b3c48c8a05121d 0x134427e87f90d96) (w 0x14241fa86950992 0x20944fa850d1872 0x129c0e085350b86 0x241c44784f90b0e)) (q (w 0x1dc038802d118e 0x33ec09c890b002a 0x238c19089011bf2 0xa3448689131206) (w 0xe140ac811d02be 0x27fc2e343859bfa 0x171452585088b8f 0x27fe0a085169227))) (q (q (w 0x33741d3868114f5 0x2e5a340cbcf0cea 0x2892502c58b0dfe 0x2e62525c547069a) (w 0x2f7c1a68a8b8d2a 0x15042e2882714ba 0x504709815c9693 0x107c3754b978dce)) (q (w 0x242c265850709ce 0x22a46f78907172e 0x209452e89f51692 0x2fee2a085c5104e) (w 0x13a446380e70f21 0x2e5c48584cb0b0e 0x15e448547918a82 0x241c5cb89f10af3)))))) (q (q (q (q (q (w 0x297441385cb094e 0x24342a08bfb0f22 0x1e461c28909051a 0x24543c88cd31231) (w 0x27c648a8d088f23 0x295c0ae8c7118dd 0x161c463813914b6 0x27c448c8bfb17ca)) (q (w 0x1e444478b971216 0xe14484828d121a 0x27c6038815e8f23 0x704454888f0212) (w 0x33ec09c88c7037e 0x2fee05781b0972f 0x1b94463888f043e 0x22a418b81bf0386))) (q (q (w 0x1ff407e80d901b6 0x56463883130096 0x24343c88b9702ba 0x132c4894791851a) (w 0x37f2625c90b17ca 0xb7469647918f22 0x31be37f85411732 0x223c03280fd0ff9)) (q (w 0x7040ae815918e2 0x281463788a9172e 0x162c1b883851212 0xa344868389118e) (w 0xe163c8838b1236 0xe161c28dfb1231 0x1e460a08afd0a31 0x288428482ff0e79)))) (q (q (q (w 0xb742744c6f93ea 0x31bc43788030e46 0x31e626585410dfe 0xd5a1c2c3851c11) (w 0xefa663c365198e 0x1b440f94cfb80da 0xb3c06f8ce713ce 0x12464282ef0ffa)) (q (w 0x42c58e836102b2 0x132c2c3891293cf 0x4e45cb890b118e 0x23fa5cbc11d0282) (w 0x1062684c38513ce 0x37be28b8dd98922 0x4dc6fcc0710ff9 0x37ee0ac815f0262))) (q (q (w 0x1946ffc13702b9 0x43c07f87fc9c13 0xea26fdce091bf6 0x223a704cc9513d2) (w 0x6fc0e188c71bf6 0x382e09f815c9bf7 0x2442706c58713c9 0x562709c9070c4e)) (q (w 0x31c43fe4e1781fe 0x4d42bc4e1b9c2e 0x2e2448c45798262 0x24425c4c34106c6) (w 0x241c28c86270dc6 0x242c0ae8df1009a 0x13a437584c90996 0x39c3d2882714ba))))) (q (q (q (q (w 0x150c6fd8e1b02b2 0x3876026815c9be3 0x37c42bd8be50a2a 0x1e644884be59c36) (w 0xc2c68681f90c06 0x246433186970d9a 0x27ec699873d0dd6 0x1f344fe8a211712)) (q (w 0x1e944178827104a 0x1ff4463858b06f6 0x312c09f81350276 0x2f9408e8b971202) (w 0x24242a183311236 0x23fc68488a91bf6 0x37f4146890d070a 0x180e09f815a8663))) (q (q (w 0x31140af80490ff9 0x44c35e84db02b2 0x17c40f947a58da6 0x17c617a8bc30d7e) (w 0x2e260ac804902bd 0x44c2f882cf0ffa 0x11bc2ba85270da6 0xa3465389e71926)) (q (w 0x23fc19887a5147a 0xb40af45f1870a 0x1e9464985f1172f 0xe1447f83310226) (w 0x2e6434a89128be3 0x4d42bc890b0f4b 0x37ec08e80490ffa 0x279c454815902be)))) (q (q (q (w 0xbd429a80370682 0x1ac46498a3d05e6 0xa3448685f10d5e 0x23fc19886d30226) (w 0xcc66538919070a 0xfe44ed8d210c15 0x15e609d8158870b 0xf563a887db07a9)) (q (w 0x1baa2f8cb8d0e4d 0x2f0c0f947278c42 0x279e383873c8fb7 0x276a5c6c6d305e5) (w 0x7b42fa4bc39876 0x4a46164be58caa 0x312e0798c2c9877 0x552653c5df0be9))) (q (q (w 0x2b9a684c10900e2 0x135c28c4ae7852e 0x34ce1b586809a43 0x87a6f8c3f90a19) (w 0x15ac51d4dfb80aa 0x2de42e24dfd86d2 0x386e13583a696f3 0xe9270fc4d709ed)) (q (w 0x303c5d64e219a3a 0x388e3f5842e981f 0x3482712c4bf0d21 0xf242774e27829e) (w 0x38ae26889129c53 0x13ea716c4bf0ba9 0x2d1a717c4f7006a 0x15046a54e3180ea)))))))) (q (q (q (q (q (q (q (w 0xbcc1678d669a97 0x2b5c1714e3385de 0x38de33a874a9c6b 0x1baa71ccac1123d) (w 0x6fc4894e3b8c5a 0x38fe0948e3d8b0e 0x390608b83e109f1 0x19e4721c4090c29)) (q (w 0x79c1774e458dba 0x32e636e8cb89c8f 0x357a50ec4d71439 0x8dc30b4e498dc6) (w 0x392e07982e2846f 0x1bc2726c6d11411 0x1462727c3230c5e 0x177c6dd4e518dc6))) (q (q (w 0x7c2729c6e30816 0xda43984e5584e2 0x396615c8b2e9caf 0x56a72dc2b9156d) (w 0x150c6e54e5d8102 0x29be3718a6e9b97 0x294272fc3690e5d 0xf7c27e4e6181ce)) (q (w 0x19cc2d8874a9cc7 0x36fe6de8dbe9ccb 0x1c2c733c3670e59 0x2062734c65f0d92) (w 0x1b2c667495f92be 0x39ae25885d4999f 0x1462736c76d1081 0x145a737c5170922)))) (q (q (q (w 0x1edc1714e718db2 0x1b045504e7390be 0x39de03d81549ceb 0x39e627d846f09f9) (w 0x57a6bccd7909f5 0x10444f94e7b80ea 0x39fe36382f29cfb 0xeb2740c6fb12dd)) (q (w 0x15c28b4e8386e2 0x104c28a4e858a26 0x3a1e3c787ca8827 0x17d20a5c14b0a39) (w 0x15428c4e898ca2 0x3a36035815c9d17 0x37fa747c3df0be5 0x1ac1214dff80da))) (q (q (w 0x398e3678e629d23 0x2fc269cc6cb1a71 0x2fc626b86cb021a 0xe92749c06d02b9) (w 0xd341714e959472 0x3a66086815a9d2f 0x79c4b2862112c1 0xae412182450426)) (q (w 0xc84481891f00d6 0x3a6e37786eb0646 0xcc2569c6b515a5 0x4dc37783231d1a) (w 0x3a7631986f09d1b 0x1ac0aa4e9f92a2 0x3a8e08982f89d43 0x1702752c6730e95))))) (q (q (q (q (w 0x3a1c1824ea7893e 0xb043fb4e878346 0x3aae16082e29d53 0x3a5a756c3231d39) (w 0x1a4274bc2c10642 0xd8c5434eaf8572 0xb3c26f80e49d63 0x1bc2759c13501fe)) (q (w 0x2042204eb58646 0x3ae619186ee9d6f 0xa3c1d64ebb9206 0xa9e153823f1d7b) (w 0x1a326d0c6511b41 0x4fc2094ebf8512 0x3b0603b89208827 0xeba761c4db1cc5))) (q (q (w 0x1b2464d4ec5856e 0x3b1e71a84ea9937 0x1d2a6fec6cb1bf9 0x1caa764c48b091a) (w 0x119c23584f70d6a 0x1dc21c4ecb8d96 0x3b3e26e8e849d9b 0x2f1a768c1010761)) (q (w 0x137c5374ed384ce 0x3b460888ed09dab 0x32a76bc11d0609 0x1a3a76cc4bd0132) (w 0x12343444edb895a 0xf7c21b4edd8d22 0x3b8620384ad1dbf 0x25ba771c6770d11)))) (q (q (q (w 0x2d02772c6fb0dde 0x1b40ab4b418222 0x1ac03a83b09dcf 0x3bae089815e9dd3) (w 0xec2764cec90d19 0x2ff44a84e9b9d36 0x25bc72389610c5a 0x43c74d4eed8df6)) (q (w 0x1bec4b7893901fe 0x3ba2776ceed1d37 0x79c36882451412 0x3bc61068b2a9ddf) (w 0x18844a889650102 0x3a6c77789610c5a 0x25a47768bbf054a 0x25bc75d86fb12de))) (q (q (w 0x25ba74dc9390df6 0x3a6c37d8ebb8dd6 0x3bb615e80ca9d37 0x25bc49c8e9b1c71) (w 0x372c4aa49398df6 0x38e60898aba9b97 0x387a74dc40d1b71 0x5040ae4e1f87be)) (q (w 0x21b2779c9391ddf 0xec416984df14de 0x504779808100da 0x137428b486d9272) (w 0x21b403b815c9deb 0x2b32436c9390282 0x90c18c831305a2 0x259448182110482)))))) (q (q (q (q (q (w 0x24e44b486270c66 0x3be635c85f29def 0x17dc31981e31205 0xe0412b86550dd6) (w 0x3bee49c8969070e 0x12c2fc802b0761 0xc4c35486bb05a6 0x50477d8efd862e)) (q (w 0x24e277dc9390dce 0xb4c18c4efd9dfa 0x240c1088ee91dff 0x24e4313863312ca) (w 0x3c0e1088e109e03 0x21b44a88efb1de5 0x24e437386f712de 0x3bce25f844090db))) (q (q (w 0x161c4bb8a991199 0x15d254cc9390b0a 0x355427c85f308ea 0x324c08986b909b2) (w 0x372c36882cb19ce 0x22bc283881114ba 0xb2c3688ce71532 0x256449c83b7076a)) (q (w 0x57254cc95d10da 0x142c08e8dcb9dfa 0x200c370838b13ea 0xed45f48b8712ee) (w 0x21b44ac8939076e 0x1b8409c8dca9df7 0x161c4bb88cd1a56 0x256449c82fb0b0a)))) (q (q (q (w 0xda45fb48cd90da 0x4cc29a89730762 0x57c2738d4b0092 0x22bc52880e702b2) (w 0x247c49c83b31df6 0x141c4088a5d1532 0x25644ae83b5119a 0x3132436c3b710da)) (q (w 0x4cc27e83b10d72 0x1b3c49c81530092 0x1b41928e9e915f 0x44477483b11206) (w 0x247c45781590202 0x22be43689551532 0x404088813d0761 0x2554457815f02ba))) (q (q (w 0x2542436c93910da 0x8444b286271242 0x89c14681e90482 0x4cc1d886ef0dd6) (w 0x21b40ae8939027a 0x23361138e9e915f 0x3c04490c6e512c9 0xa3404089510c4e)) (q (w 0x24e437786eb044e 0x2332146c8af10da 0x3ba41d8890300ee 0x22bc14680490266) (w 0x902146c86d1272 0x25940f4886d8422 0x24e431986271206 0x23360808ec2915f))))) (q (q (q (q (w 0x1bda4b9c13d1d25 0x24e4146896f0db6 0x1b6e1c58976851b 0x298237bc3250dd9) (w 0x3c0477b49778d92 0x2a66373831c94c3 0x2fde364870b1959 0xe7452d86b70e91)) (q (w 0x31360408b2a94b7 0x18bc4a889030422 0x24e44b286eb0c5a 0x25847408cad8e4e) (w 0xc4a146c28d1a57 0x2040ae4d4b8716 0x3a0625f8eb69b97 0x13da74fc6bd062d))) (q (q (w 0xc62761c55d0d96 0x1b4c17a4ef78422 0xd40ad4efb8226 0x1343c84efd805a) (w 0x1e460ae86e70096 0x3c06016803502bd 0x24e45798cad12dd 0x3c16373880e995b)) (q (w 0x3aee49c8af31d75 0x24e4313892114c1 0x2bcc4b78ebb1243 0x25841ef89511272) (w 0x29ea4b0c28d195a 0x3b445cb4a619c36 0x24e44b0813d1276 0xa5c12b4961851a)))) (q (q (q (w 0x78c18c831305a2 0x2bce49c89690422 0x25bc4a889210dd5 0x31f418d49218df6) (w 0x1bbc192891f0ce2 0x25bc49c86e512d2 0x16147304b978df6 0x102c219895902b6)) (q (w 0xa341d983b51242 0xc5c36d896112aa 0x185c10d83b105a6 0x177c3728b970c2a) (w 0x1b6e14689391276 0x1b6c4ae82271dc9 0x255611386ee8db7 0x1b445d68b65177d))) (q (q (w 0x1b6c7728325123e 0x1b9437d896f12d2 0x1b6e14689391276 0x2bcc1698ee90481) (w 0x240c10886170632 0x1b94146893b0db6 0xa3478085df1272 0xb2c36882f48db7)) (q (w 0x1bec645896e92b3 0x1bac457895092bb 0x4cc49d8ee907c6 0x2574481828d1272) (w 0x1bec4b786db12ca 0x79c07f82f4851b 0x372c49048af8da2 0x25944ae8903051a))))))) (q (q (q (q (q (q (w 0x2562146cd2b0db6 0x284418346db83ce 0x2c008881c9207 0x2072490c997001e) (w 0x371249dc0ff021e 0x1b8c28a8517082a 0x79c16682f092bb 0x1e06152878092c3)) (q (w 0x29c24b2c6e50629 0x13420d46d78dae 0x25a621b84410926 0x150c5c381bf1725) (w 0x29c636e8614932f 0x327c1fc82250859 0x2bce3718d6c844b 0x2e4e33686dd0c39))) (q (q (w 0x2e5e1ba83791535 0x31f62a086ff1405 0x902656c03703e1 0xd6c1758245050e) (w 0x35b62ef895a9a57 0x372e2a086ff1b8d 0x386e07680f50ebd 0x31aa3b2c5410ec9)) (q (w 0xcbc12b4c6b845e 0x1cae397872b04ea 0xc4c02781390169 0x1b3c70f404f99ae) (w 0x1b7c26e8dd2816b 0x1bfc1a68b349ba7 0x387e3d98d82966b 0x1722730c34b0e45)))) (q (q (q (w 0x29e275dc4a70382 0x34fc0ee4a798ab6 0x1eb43ae879b0256 0x1adc40f479b8f62) (w 0xe2c1d48357198e 0x11f4201481f8dc2 0x1f2c5be89e48807 0x1f9a23eca170252)) (q (w 0x282603580751412 0x188447186db11e5 0x43c5534cc78c52 0x4f409987e71da3) (w 0x50428c4ee58596 0x3c1e37588f89dd3 0x1f9a552c14f1549 0x303a784c13d0266))) (q (q (w 0xc4c121824105d6 0x43c3f3820f00d6 0x3c2e35088f701fe 0x3c2c663ccc70dd5) (w 0x1b9447a887b11f2 0x3c240878c3e9e17 0x30fe16586a11e16 0xbbc1208209177d)) (q (w 0x3c2408781e500ea 0x2efc1774f0b91ee 0x30fc7858b6511ee 0x3c340ef8c7a9e1b) (w 0x3c2c18d8b6511ee 0x43c3f34c7b987e 0x83c63d8f0d81fe 0xb2c61f8f0b0632))))) (q (q (q (q (w 0x1b9466388f4987f 0x23ca63dc87b11f2 0x238c5b28ee50f46 0x31ec43d88f9187e) (w 0x30f610b8c3c98f7 0x43c1c38f090625 0x8547864cc798f6 0x215210acc7b198e)) (q (w 0x86c78647dd8fba 0x3b945df8ac90632 0x23d447986e50da2 0xb2c47b86290c5e) (w 0x30fc471887b11f2 0x21ec47c86eb042a 0x150c0df8d2c842b 0x29d653a8508987f))) (q (q (w 0x23ac47a8e5311e5 0x238c31986290c5e 0x79c3288ca698f7 0x18b431388f311ea) (w 0x2046954cc78d9a 0x17d44758cbb196e 0x1b3447b8651198e 0x239a663c8f303ce)) (q (w 0x238a695c2151d5a 0x2f1a696cd2b1d62 0x135c7314e5383da 0x3c2e36e8bce9dcb) (w 0x18846634f0f8cda 0x95c16682f2998f 0x2afc7788b111e1a 0x3c4615c88f70102)))) (q (q (q (w 0xd8c7888d2d11d5 0x1b34377832311c6 0x1bec47c821511ce 0x34b466388f49a5b) (w 0x854473832311c6 0x23e437586fb11f2 0x1bec47c86ef0df6 0x34b637788f8998f)) (q (w 0x8fa6afc5df1abd 0x31bc4124f1383be 0x3c5e3e3873a9e2b 0x183278cc47107d9) (w 0x1b5459e4f1b95ee 0x1ce259ec8fd0dab 0x286a78ec6ff0b0a 0x8345df4a1b8a82))) (q (q (w 0x391c0f38a090482 0x23dc71d88f30da2 0x102c47586fb11f2 0x3ad278fc4151e1a) (w 0x105478f88e318f6 0x1bec47c821511ce 0x85475a88e698f7 0x1bec69588f89e3f)) (q (w 0x3c1e37d8f069a57 0x84c504cf0d1411 0x335436881e7048a 0x3c1c31688f30572) (w 0x1bec47c8d2b11c6 0x37cc3f34c7b98f6 0x23ac537813f026a 0x125c0074c7b98f6)))))) (q (q (q (q (q (w 0x4fc03685151596 0xa4c5df82f31e1a 0x1b8c47b86150c36 0x137435c86bd0d4e) (w 0x3c32695c40b18f6 0x79c11f82f50426 0x3c1c31988e30572 0x34ac4758e3b11e6)) (q (w 0x23e463d86a70d7a 0x258412b4c7b8df6 0x83432a8d2b977e 0x177c0f3823f0bea) (w 0x23cc47182b90da2 0x23e447b862d0c66 0x8346954f078df6 0x23dc15c8655047e))) (q (q (w 0x177c36881e70bea 0x3c360898bfc9a57 0x2047888ef1177d 0x1bec6964f1191ee) (w 0x32be26d8cae9a5b 0x1bec47c8f070dd5 0x3c8633687ba9e0f 0x23f45ab8e951189)) (q (w 0x1b4c5df88ed1e42 0x3c4415c8d2b1de2 0x23bc66388fb11ee 0x23ac0408b1118f6) (w 0x34b419188e31e0e 0x1bec47c821511ce 0x1b441aa8960842b 0x1b440358a0898f7)))) (q (q (q (w 0x79c63d8781048a 0x18a478f4a0991ee 0x85447a8a0911c6 0x2efa504c6fb11f2) (w 0x28a67048c951452 0x23d4504872711e5 0x85637d88f9042a 0x434173834d114d)) (q (w 0x23940e381c901ce 0xc7c4734a09842a 0x5645fe8f0911c6 0x331e10a88e518d2) (w 0x17b42f5864707a5 0x34ae0e581c70002 0x18bc47a881711f1 0x2ff447148178c4a))) (q (q (w 0x1df43ef8d2b102e 0x229c66382e501f2 0xc00081c9069a 0x20e410a88e5038e) (w 0x23ac4768acf1412 0x23e419088e68003 0x13ec1f086c51e12 0x2cfc10a88e509f2)) (q (w 0x28244fe808102b6 0x71c10a88e505c2 0x320a001c1c9159e 0xc9447c8deb102e) (w 0x4170800311c6 0x7244758e6311e6 0x85447281cb038e 0x23b45678a091072))))) (q (q (q (q (w 0xe59f84fa8003 0x2b3c50489fd0d8a 0xe36780028efb 0xc479862d0bd9) (w 0x20e40e581c70786 0xe5678a0913fa 0x13e23efc38b1625 0x14d45678a090006)) (q (w 0x23b43be88f90e46 0x1fdc264800113fa 0x3a82001c1c90396 0xb4c3f3477d827a) (w 0x1df40aa831900ea 0x2caa3bec6e50422 0x219c47a88178422 0x23d43be8f0900ea))) (q (q (w 0xc9447388e310ce 0x85447281c714ca 0x22323becacf1412 0x238c5bd807b094e) (w 0x239c098831f118a 0xb44788f090fce 0x23f402485350abe 0x2c140ac84fb02be)) (q (w 0x1df447c86c51bd6 0xc1a682dd114e 0x44768acf1412 0x85447287f70992) (w 0x669681c90396 0xe5cf8e05182d 0x2ff23bec6731db5 0x19546c2488d9412)))) (q (q (q (w 0x1b3c1ef85df0be6 0x23d447986dd0cda 0x1b5447c86290c5e 0x1bf447b888d11c6) (w 0xa37ec6ff11fa 0x23d447188f31c0e 0x23dc31386330c5a 0xc36a88f88007)) (q (w 0x1bfc47e86fd11d6 0x1b5637f8b3c8007 0x23e456780030dd9 0xe47680010daa) (w 0x1d437ec1e10489 0x8243c087e704ae 0xc4c16982d1041e 0x1f9e1c588f7157a))) (q (q (w 0x23ac3be841b0879 0x84401b88f510ce 0x4f42818243048a 0xae43f38f0900ea) (w 0xc9419088e311ce 0x23f410a88e50006 0x436a88f90dfe 0x32ac462400191da)) (q (w 0xdc41c5838911fa 0x239c15c83ad0007 0x1bbc192832111c6 0x443f821511ca) (w 0x1b5637d88f88003 0x2b0447c40018002 0x223610a88e50df6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68725315895331),(1,14094172760456628461603),(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(18,124521868339641412000743429),(19,62871669684270893469147278),(34,130868802688602808906743815),(39,927845989125062799),(52,7674750854955969683591),(83,3189150858733221330172583010611119795462086660),(90,1031445275377049801),(105,10404368998033204142103),(106,1022563257384520706310814203923),(131,73752887671172173986701459),(138,846776247090651269),(150,14462490564662384541702),(162,74961333834901890245099640),(164,100616656642183),(165,74357129229057803179778183),(180,108202919607636520111366185),(185,9224371956933029240979),(203,8117414171977157157004),(232,2535603289261842429467073706270749),(238,10773348923201055662084),(254,17614360195764927671581866039235985412),(266,1482787),(274,59489605699247644798192750719882567717),(275,15099961385),(276,15100272733),(279,1148546560659218604),(283,74357719596934550607175845),(292,14794766160564486242338),(295,1071976571437711533),(311,68916889132202542184505492),(326,67),(333,128655008456849),(337,32038674262801896899362832),(339,11745435812),(342,936844940431990924),(349,114360551874702),(375,103366241058964),(380,16980025492),(390,15975623494759893843988),(391,100616455315606),(392,1040432131183132807),(393,104465886920854),(397,1107989974220185750),(406,126035017979635242799349786),(408,11274756136),(413,9076897086833086128283),(414,314474552673922235021151223861),(419,1711436584052023325),(423,5152346095370369300684856124219412),(424,14314948152665208881180),(427,128655545450653),(429,1139539361270243502),(430,1139539361270186141),(437,1148557008905429173),(438,107598235323386771133603881),(447,311992928758700115104102629406),(450,487341179100237178136713016829787062812745),(459,77078097852481245260644511),(472,80273342496835),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(483,107599010100150317097787465),(489,11953868503918762827780),(490,2028429149014349121198275170451460),(491,11953940565911115702276),(502,954875284611965060),(503,1026932878649892996),(504,1026937276964839556),(513,12027736547755672788998),(514,12027736550504854511622),(521,122060220784775),(523,963883583378350214),(524,1035941177416278150),(525,1035945575865442438),(545,15053020595190753755202),(547,112709740839044),(550,113809252466820),(553,120406322233476),(555,1837524729771876418),(572,16912449656),(574,232759024658453856363122958367),(579,128452427041132916653998094),(590,1040449725315408017),(596,262470492148165809933201719312),(624,95119098544264),(625,981902380739747986),(636,120960574849172),(640,1130537661654278292),(650,122060220711062),(653,3547423),(656,129661795582611912733114394),(694,9335169515514481582200),(697,1135030266232471708),(700,14429708436),(739,14056855885013754445856),(748,13135104156977221902372),(750,1819510331262394434),(759,107598382910851808959569961),(760,37782916796576829731733536),(763,129757741613220),(765,231981141728482844655400983932343267865469223761395716),(769,118207433212039),(797,210015244607582),(806,1639370194458083372),(807,1639378441399271473),(814,9335151505515361181892),(816,1135037413527748780),(820,1648378493358686254),(821,1765480330611507246),(830,1144045712428351662),(832,9408979023553902756030),(847,1945622115810689074),(874,983075),(875,16980582631),(877,1031424932129874068),(890,38388007008281438160666684),(891,66527433236521),(892,2040039),(893,249),(894,792728653515522181),(906,74357940935341591244529842),(907,1144052860663316666),(915,8121016421),(917,76473782561669116780339374),(920,139104060407996),(921,1098977826827378836),(933,140203706269886),(934,7896021713497137275014),(936,14351864145614343290884),(937,3481897),(938,14499438098204019703812),(939,14647012050793696116740),(940,10957645233750387605542),(941,14352044302795457003554),(942,14942159955973048942596),(943,15089733908562725355524),(944,7748447747163028619411),(945,14499618255385133416482),(946,15385147560759206117436),(947,11400650838089163833364),(948,255044061059611542803102113814),(949,1121526064957112516),(950,3547445),(951,38386973855493776128655380),(952,14352044320389790793794),(953,9924825742699498405954),(954,3547409),(955,14499618272979467206722),(957,3252501),(958,140201625723056),(959,3350805),(960,128655344148649),(962,3350811),(963,99135754491495030840434705),(964,3514653),(965,3547421),(966,3383583),(967,3514655),(968,118209782136967),(970,3318049),(971,3350817),(972,130857387319462),(973,1900373798425918812705989290977632890515336705685357477892),(977,8120999977),(978,309514329740872988338164072470),(979,3547433),(980,14942340130748496445506),(981,124826092304153396034289690),(982,14610298719827390726178),(983,126035018123768025208995866),(984,14905446625006743552034),(985,15089914065743839068194),(986,1040453574143418569),(988,2531625),(989,9298230998519090905260),(992,104466222489745),(993,12986944728738600427593),(995,3137847),(998,3547447),(999,1787985133870800962),(1000,125357748953229),(1002,208915598762076),(1003,129202415255684),(1004,3252549),(1005,604183654621506695800311414916),(1006,3006791),(1007,17114259625),(1008,3318085),(1009,207996898847158477818943389702),(1011,1148518521636044835),(1015,3449161),(1016,3481929),(1018,139100369068205),(1019,1878068121400131634),(1020,14610298737421724516418),(1021,80273342496875),(1022,756685010740740136),(1023,1026900988382969956),(1024,93693817303195487094300710),(1026,2109625644955752467122372967956488),(1027,3449173),(1029,130857722839121),(1031,1108007568553975958),(1033,1116992775226073129),(1035,127005875314824),(1037,900800198816596040),(1038,954843394345042004),(1039,140203437514909),(1040,1134987379439861884),(1041,1143994578694602878),(1045,3514721),(1046,963850593599782998),(1048,819735405523927094),(1049,1035908187637710950),(1050,1008886589873487968),(1052,3416421),(1053,3449189),(1054,3481957),(1055,63140865368410444705342629295335899156),(1057,2941225),(1059,3481959),(1061,2941239),(1063,269902968788186869195566759980),(1067,810728206269186100),(1070,657604719426961424),(1071,1860053722890649650),(1072,8634116662475879710870),(1073,10067542025),(1074,1139531666702377160),(1075,8121016393),(1076,26125523834744210752942738446213621525698821931025),(1077,140204713001143),(1078,1040432130579267720),(1080,1116992766971650089),(1081,1032473428561865710277509947433),(1085,16711606453),(1086,127008694149255),(1094,450595),(1098,1026930674324283433),(1111,1031423832416919699),(1112,3434459051264638490172088500874364156452700166),(1126,125908377215123),(1127,711649014467035166),(1140,73752887527039391577047177),(1153,846844682090599971607034511382),(1154,1117012568181407864),(1161,29319919527919614859411478),(1168,981901280825409620),(1180,1491011),(1181,954862636805177428),(1193,1116993323036344440),(1194,15100485673),(1195,1040455772025577638),(1196,1031424932129833108),(1197,1040455772025577641),(1198,1040453574142902404),(1199,12654745688531666354198),(1200,9003042535651572883625),(1201,14130485214428430483478),(1202,1040435979809603750),(1203,38388007003766291043885087),(1204,8818579612809165349060),(1205,130857253478605),(1206,9408893443614701092999),(1208,1720444885033402430),(1209,13490380935),(1210,571997214337965579348380541060),(1211,139103590695108),(1212,93696437038111870624899103),(1227,29319919496391666742583325),(1234,981902380337037398),(1256,15704973493),(1257,1144034165945630846),(1261,12618036868861838114889),(1262,12618036870511105556559),(1263,614066016741459404854550765623),(1264,1720444885033271358),(1265,14093884498192089145375),(1266,1540282755446382614),(1267,1720444882952634427),(1268,140203437580460),(1269,1720444882952806462),(1270,66527433252917),(1271,108313439240333),(1272,9933299845),(1273,1148536116574019782),(1274,3383639),(1275,255044061059611549399232200712),(1276,3383607),(1277,14093884498192760234015),(1278,3416445),(1279,1108007568553951415),(1280,37783433354953239219109968),(1281,37783433354953239219109920),(1282,4686035998005518393373),(1283,140203706269907),(1285,837756402579759253),(1286,945879886450947030959788580886),(1287,103670074928321627548999702),(1288,1540282755446104086),(1289,1139540462862508180),(1290,11437260579666835972118),(1291,93694961032856553415680031),(1292,140204712829133),(1293,12544348973408069525524),(1294,140202162692255),(1295,140200350449823),(1296,3383679),(1297,1148553159809417388),(1298,4686035996358868451388),(1299,38388006873161902319960095),(1300,17114677429),(1301,1013428127551529110),(1302,135802303979668),(1303,9002970490153102114949),(1304,959382182841196677),(1305,1067452076055625780),(1306,134702322122872),(1307,1139546511787262172),(1308,128655679651999),(1309,1148557009576755388),(1310,120960574963893),(1311,15705014431),(1312,9002970490149545255045),(1313,1866130252360779871084523250941964),(1314,14020088513048594579485),(1315,274854729019115366590001463342),(1316,1148505326489878670),(1317,38388006895683748747452445),(1318,3137889),(1319,1724931989905735712),(1320,3468379745758919294996),(1321,3121461),(1322,215420307399721715249061290004),(1323,1148518521434792086),(1324,13134550210373355077668),(1325,9408947485158277374102),(1326,3416405),(1327,2892117),(1328,9408979022450766872749),(1329,12654903335411828523040),(1330,11363739315200122454036),(1331,29319919527919614859722784),(1332,9076838540038265970854),(1333,15827743316089871400992),(1334,968378385771675798),(1335,1040449725517078678),(1336,1148548762367180998),(1337,1108009217821393055),(1338,115465033918161135642271766),(1339,240188780772708476631948460052),(1340,9003024534998502449353),(1341,1148557009576886460),(1342,6863004042621361627236),(1343,999917328266420359),(1344,8412724170455587283040),(1345,954868135906754644),(1346,990909029768831124),(1347,1540265),(1348,15101296841),(1349,37782510954696409440813088),(1350,900801844728102964),(1351,819737051435286580),(1352,1116974629257904180),(1353,139103590645948),(1354,139104663568468),(1355,1143996227424780340),(1356,7932955736241568268438),(1357,2150158270771006118241827568320546),(1358,140203773083820),(1359,140204713042109),(1360,16712106199),(1361,139104663568436),(1362,9076766458802244755591),(1363,1031423832416747653),(1364,12752224425),(1365,968384434159108228),(1366,846776247359185044),(1367,140203571675311),(1368,1148557008569761967),(1369,1107986125593690175),(1370,7822230220958086635652),(1371,17114202271),(1372,1108020212937572502),(1373,1098999269787607188),(1374,1148522370866495638),(1375,1040442026653720711),(1376,8120623157),(1377,86321730314376),(1378,9408893420521936748694),(1379,76473561155696537263022254),(1380,1098981675453816980),(1381,112713432350856),(1382,1053947328648847525),(1383,3416373),(1384,1116972980930379896),(1385,139102986592444),(1386,139101979771037),(1387,2793781),(1388,12580931688989460824084),(1389,210474592166826171374978236436),(1390,2924885),(1391,257522057164249056065618214932),(1392,29319845709414273399390228),(1393,69822882570179408582328452),(1394,855784546259771542),(1395,1108016912255041711),(1396,128150748948012475185659933),(1397,3514709),(1398,11342741640),(1399,125906229469320),(1400,139102986403949),(1401,1040449725718405270),(1402,1013428126947205270),(1403,3383655),(1404,13171443699621292458022),(1405,1720444883154198590),(1406,116010759012502),(1407,7010478902823754031246),(1408,139104194699440),(1409,1107986124788383795),(1411,140202833739935),(1412,9371806280889343991966),(1413,1040428282288341127),(1414,1144045712428294318),(1415,1053966021823094981),(1416,99517413531784),(1417,1556649),(1418,115465033918152339079282710),(1419,15237582613719651172374),(1420,38386973832971928157290518),(1421,1148557005482770607),(1422,12147990664),(1423,118207634505758),(1424,703187724824897537175839735820),(1425,968374537145335958),(1426,130853696282789),(1427,130853494923400),(1428,9297978755151536250903),(1429,11342758024),(1430,1143997327339405366),(1431,16979984541),(1432,3121509),(1433,1391681012522254396),(1434,14020097521897922011165),(1435,959379434061930644),(1436,110510986133649),(1437,13490110609),(1439,1711489362825265212),(1440,1099004217455689861),(1441,3121463),(1442,12617900199),(1443,10537205893),(1444,37782510954692559136620573),(1445,9371954918370892693659),(1446,628941247698974383220349649038),(1447,1031448573777617060),(1448,309521885637763895933809229853),(1449,11363568181163262910484),(1450,3449175),(1451,4686035992510107934751),(1452,257520848090887012944982867976),(1453,257520848090832965900962103304),(1454,1148557009711120606),(1455,314473645684251975838515740710),(1456,2150145892881844370974053398265860),(1457,2150098843603384418178676142686212),(1458,1107986125795221654),(1459,1878069772278267964),(1460,1589839396126556220),(1461,37783433305410893599178784),(1462,11363464596172743024676),(1463,940942028866989159237143601188),(1464,12618144956902162448454),(1465,12581147876616525348872),(1466,1139531116677685405),(1467,11437260579666835972134),(1468,38387896215219308503482400),(1469,38388006895682650443800607),(1470,3514711),(1471,12654718666383810674710),(1472,732891939054749636707565772838),(1473,1053942930132549804),(1474,1711437685778645084),(1475,12544222866021097578525),(1476,1212551),(1477,314474552489270129104798400543),(1478,959370086871089300),(1479,107598124629397786098835497),(1480,15704973469),(1481,140203236311206),(1482,12752126013),(1483,21103644591356310488466181658901839906),(1484,37783433305411993916112928),(1485,9298230998519091167436),(1486,38386973855493775927328800),(1487,9408879935012627415209),(1488,15973351533),(1489,128654672912541),(1490,12544240884268099321929),(1491,1585381974309830688),(1492,3121493),(1493,3969674219586581375372662935562599130225475618),(1494,1098981675453816996),(1495,4949487369053198098334472266375318),(1496,1540159),(1497,8634116660276118233255),(1498,1711498158918287452),(1499,9003042535651304448173),(1500,4612068855185597153309),(1501,37783433282889047305846804),(1502,37783433354950489835978772),(1503,128655545508014),(1504,1711436584052219964),(1505,7261949420530040974526888299511846),(1506,8117414155483744444549),(1507,1139536614974136484),(1508,1720444882952634419),(1509,215426352397754669868924583958),(1510,1540314091997552710),(1511,1148557009711120574),(1512,12618144956902162473030),(1513,6715317457704702353462),(1514,11437233557519181594646),(1515,1031448573777313925),(1516,38388006873161902185701407),(1517,732891031327367257607480066056),(1518,8117414156583860076691),(1519,12544348966810663952413),(1520,29319919505397767626555414),(1521,1107989974219931699),(1522,1099004218327867565),(1523,64383048328718116948459667),(1524,38386973832974677473402909),(1525,62871559093882842879688869),(1526,74357424264358147099336872),(1527,74357940975871238910394519),(1528,139102651064477),(1529,8117553784115361456276),(1530,309512818251412942844479176724),(1531,140204712960220),(1532,2576140873485644109582156943425570),(1533,7010550965365929853073),(1534,13490266260),(1535,130855776870576),(1536,120960574455877),(1537,1098996520874180756),(1538,4612235505416387600413),(1539,15973589168),(1540,113260906135695),(1541,1026918033095172228),(1542,13208364209916567396390),(1543,73753108933009770930413745),(1544,128655612616849),(1545,12544348967910376710164),(1546,140203437555857),(1547,140203572125872),(1548,12544348966810663755796),(1549,17613853160286055090968586459025743899),(1550,1013420430366113928),(1551,16711868597),(1552,9076811512392852299974),(1553,1108009218089869510),(1554,118210789040275),(1555,1148546560659202196),(1556,1148555359034204343),(1557,9372062948129113825311),(1558,3468402264857574031380),(1559,103915996954748),(1560,9408965512753745215647),(1561,1040435979809628310),(1562,9003038032051945513128),(1563,1107994922022486151),(1564,8052963392049551181626759792738308),(1565,28413151353713248679747604),(1566,9076870067985376010415),(1567,314466089897982970494527447060),(1568,11208409223),(1569,31133234447846165530722324),(1570,134152566751365),(1571,963870386419851397),(1572,1556655),(1573,28413151353713248545513494),(1574,13490266278),(1575,128655142813853),(1576,123709823754441),(1577,139103322087625),(1578,74357940935336641697374386),(1579,12581242475300793319484),(1580,14429905044),(1581,12581165904211053658180),(1582,15101313231),(1583,123709488234655),(1584,15101255887),(1585,123709018448029),(1586,123709756727453),(1587,12282355862),(1588,13490167941),(1589,9408979019155184738476),(1590,9076838540034976899143),(1591,1022576860345925811727336153143),(1592,1228933),(1593,12752117927),(1594,15705014455),(1595,15704998065),(1596,2576175533993502994310541227778101),(1597,125906632220841),(1598,38388006945224996063715360),(1599,75564874335441879278280861),(1600,140200014921894),(1602,103366240837765),(1603,1135011022027219100),(1604,8117414171977157157012),(1605,8121016361),(1606,8117414159882394960005),(1607,1035937873579024425),(1608,1117021912418426921),(1609,117112082825397),(1610,1482925),(1611,1035945576267300947),(1612,819750800968704151),(1613,139105000005820),(1614,8120770601),(1615,13208332683068834390054),(1616,841874186793267153695102640210),(1617,140200014946454),(1618,1108012517093875847),(1619,1099008066954502308),(1620,1148553160883519665),(1621,14093884498192089202719),(1622,887308094182588581),(1623,959377233696587923),(1624,38386789365533939371073556),(1625,9408911461310067622054),(1626,123708548628616),(1627,124807187701924),(1628,140204511650014),(1629,124806717800596),(1630,792725353370058887),(1631,128654673019039),(1632,16040575151),(1633,118211795779765),(1634,1148555360443285679),(1636,130856984846512),(1637,25942836127355921462632720756362311845709443399697),(1638,1013430327111630998),(1639,1139534415078768788),(1640,15839396015),(1641,16980459703),(1642,1040457422433992870),(1643,113260906021007),(1644,1099004218328064201),(1645,1148555909729329329),(1646,139103925936302),(1647,1108016365720871110),(1648,1026919679207571497),(1649,1098995421160833157),(1650,16577634437),(1651,134152566751389),(1652,9371972920119112179817),(1653,8412616104406569263134),(1654,8412616117600708796470),(1655,8412670170691841892436),(1656,7785350250756039655556),(1657,959382732328190084),(1658,8412616116501197168692),(1659,9298185943824139755625),(1660,9408893446910551335048),(1661,950370032092782724),(1662,824257697989820468),(1663,9076870067985174683817),(1664,9408947490108965576873),(1665,1148544913941913769),(1666,128655478415505),(1667,12282364079),(1668,86321730297989),(1669,860283745827127432),(1670,1098981675319574661),(1671,1139539363887489192),(1672,14315051745353585434628),(1673,945862965953724135466091339807),(1674,7221379674952900441184299689615428),(1675,1032498818955718821412696924228),(1676,1148557009710989502),(1677,76473561128674939498832040),(1678,128655344148625),(1679,12617908287),(1680,1108003720128938134),(1681,7932901679850289528979),(1682,1116994974048518160),(1683,38388006895683750760792096),(1684,118209782390943),(1687,77078171589914098054824056),(1688,108202698242201285109932073),(1689,9408979023553902756021),(1690,1148536116574019785),(1691,631425893744318621474683846776),(1692,1139527817807634633),(1693,9150589481488032718968),(1694,7674638254518985359493),(1695,93693817303195486557224967),(1696,1148536114761842847),(1697,115758115495227372037423126),(1698,968387732626989206),(1699,1711436584052031547),(1700,74961555258889419034435704),(1701,140200014823574),(1702,1148557009576493229),(1703,37480722203628425615786028),(1704,13208337187768711176199),(1705,13208337187768912715823),(1706,139100503318676),(1707,140203236393136),(1708,13134568226422474448964),(1709,139100503318692),(1710,140203236507838),(1711,9076870067985376272585),(1712,905332389907144840),(1713,76473671881201373840580776),(1714,99135754568059523376398344),(1715,108312969494662),(1716,732891937394475107831146151941),(1717,8634103167071704154212),(1718,1040457421293019305),(1719,968378385771700374),(1720,100067436838928),(1721,1783486482179801134),(1722,139649856028688),(1723,1720444884026376251),(1724,623995532539951397781544075412),(1725,932341890560434316),(1726,70730204196258027646017668),(1727,12752224429),(1728,1148553159809400991),(1729,1837529677708247086),(1731,1108012517094252719),(1732,968389382095954055),(1733,77078171553884201188122744),(1734,1531274456948449348),(1735,1148553160614985900),(1736,13208332683068297371689),(1737,1148553160615059661),(1738,1000293939048353528887267131426),(1739,12987449133546267705376),(1740,1040449725382860936),(1741,1117012568382709880),(1742,9261364528668149719208),(1743,73752887671172173986431108),(1744,1139544861512794299),(1745,38388006895683750760775712),(1746,38388006895682649101434911),(1747,70730204155725630730969234),(1748,4949487368146208599243965603578004),(1749,122408425186410819356295234),(1750,1130537659036631188),(1751,9076798001593969721415),(1752,9297978721614351212598),(1753,954862632442249232),(1754,936861435924906117),(1755,8080520668436440973452),(1756,8412670171246765342852),(1757,74357461319984127709347974),(1758,114362699792517),(1759,8412670175095459225798),(1760,29319919527918515347783700),(1761,7674750867053080666247),(1762,118211661054084),(1763,38387896273767753061204000),(1764,1720444885033402462),(1765,38388006954232195318456352),(1766,93695551301644764265496583),(1767,13208337187768711651407),(1768,9150566960191495512184),(1769,140202431144134),(1770,1148553160413692102),(1771,122608969900183),(1772,1035950523265114246),(1773,66527366520888),(1774,1098995419684708530),(1775,269902968788123807803653849122),(1776,123709957988553),(1777,123708951306399),(1778,67102983763327300746215558),(1779,1004398385019674767),(1780,1035950524204638342),(1781,1121513419298078868),(1782,139105000005852),(1783,609136020496080754009288392838),(1784,12618036868861838041110),(1785,13490364549),(1786,139103590645979),(1787,64080447947945132453707920),(1788,6198763614035793461288),(1789,1035923583082487959),(1790,140204712829085),(1791,13490184327),(1792,66797837569700770466988063),(1793,15827720793143261036564),(1795,140203437908145),(1797,14429520007),(1798,12618009843415648559126),(1799,1035941177416278153),(1800,609136020865038158979241525385),(1801,8486403086198965608488),(1802,579423948506633073266473107593),(1803,12147933331),(1804,125908041703600),(1805,123615801299355078483943430),(1806,13355892871),(1807,274854729019061312397343293474),(1808,1053946779027325073),(1809,15200585535083281694728),(1810,129757473218736),(1811,9076766475296261464199),(1812,12544240884268099248148),(1813,29319919527921814218211350),(1814,15101313225),(1815,1098999269653364869),(1816,11342684293),(1817,9002898420463094104198),(1818,12580949705037439189012),(1819,140202632265903),(1820,1098999269787607221),(1821,8121000009),(1822,29319845718422569682706454),(1823,29319845718422571293335581),(1824,990909029500035205),(1825,9076870067985174880457),(1826,1148544913740783817),(1827,1031427680908943508),(1828,1071983720075550921),(1829,93090424327065744601137181),(1830,1031423831812767891),(1831,66527231926313),(1832,1040449725517054102),(1833,1139536614974202029),(1834,1067452079008948356),(1835,139104060407965),(1836,16979927197),(1837,17114144927),(1838,110512261218452),(1839,1139548161054572701),(1840,14020088513049064284205),(1841,1031441426750709908),(1842,140201625632927),(1843,1139548161054703789),(1844,140204712960173),(1845,123709957988497),(1846,2924853),(1847,1108003719927685270),(1848,1121518367436062870),(1849,302086991293749620346058063892),(1850,16980582615),(1851,92918800089233),(1852,1098995421161300116),(1853,11342610565),(1854,1148544913002610895),(1855,1121499673456427156),(1856,123708548612265),(1857,1441855),(1858,1108007568553951367),(1859,1906700024235119248655621244010518),(1860,1139544861513105572),(1861,9076766473646993891463),(1862,87420235096119),(1863,9003074083391570354377),(1864,96768366002311),(1865,13490110599),(1866,1053945678710276255),(1867,93091900341310668878880788),(1868,117108525678728),(1869,68916704772859189114495108),(1870,66525352886313),(1871,1108001519562055830),(1873,16980287669),(1874,140202632405182),(1875,1585381974309847132),(1876,15385134050509878386741),(1877,11363464596172743024660),(1878,66525352878121),(1879,15839396009),(1880,16980025513),(1881,118209647952019),(1882,66527433252905),(1883,114362699776169),(1884,8120623145),(1885,12986944728737324982289),(1886,11812593831),(1887,1071986467646464175),(1888,125909182521477),(1889,1139534415078768836),(1890,12617851025),(1891,210474592166844187422956601364),(1892,9408911464059450671280),(1893,1139531666299691213),(1894,936859236700815493),(1895,1108007568822427783),(1896,125906229543045),(1897,1139536614974169261),(1898,1040449724912681107),(1899,11437661403332273954866),(1900,923334691171475592),(1902,15839387824),(1903,1031441426616492230),(1904,1031442526463713481),(1905,129756265054383),(1906,1031442526463664276),(1907,110510986133639),(1908,1108003719927611575),(1909,14295670920),(1910,114358941221000),(1911,14429905032),(1912,127005338443912),(1913,123708548612232),(1914,1108007568822427798),(1915,9076838516396282683542),(1916,1099008066820137156),(1917,117110136520868),(1918,13221675141),(1919,1107986124788383891),(1920,1613957),(1921,40878324944924677595402622609025843337),(1922,999917329071923350),(1925,1148557009174192318),(1926,117111478722729),(1927,140204712976574),(1929,815248301188522150),(1930,874024055631680178739441246263),(1931,1400689311288770622),(1932,1067469673342738564),(1933,15237506058024618049574),(1934,14093884498193632993367),(1936,77078319213415081201500332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb43a487130f01 0x1f9c08e89e50af6 0x238c00088f71022 0x1bbc1c586e1064a) (w 0x2234473821511ca 0x2f7c40f88a68fcf 0x132c47b87e714ba 0x239c10a88e50002)) (q (w 0xd5c55447e7911a 0x231240fc8f70412 0x47409c89e50b22 0x2f7c453881f0626) (w 0x204443f88030006 0x23f437f87f710be 0x132c0e581c90fce 0x239419288e30002))) (q (q (w 0x1bbc44688e7042a 0x3cc2a58bf48003 0x23940e381c9069a 0xadc1214003842a) (w 0x600086d4838f 0x1bba0e4c34115e1 0x334c47341cb864a 0x23ec47b8ac10dab)) (q (w 0x23e410a88e50002 0x1f9e56e8ba48003 0x3002000c6fb0001 0x19d466e481f81ce) (w 0x23ce24585d691d7 0x30f247ac6e519bd 0xc8436a4a098dca 0x2b7656b84e88dab)))) (q (q (q (w 0x19f2578c1351da9 0x2c163448691091a 0x85447288f70da9 0x1bb236ac6fb11f2) (w 0x1b543774b3d8c52 0xfb236ac6fb11f2 0x13142ea4bf5806e 0x30f626b8cce9803)) (q (w 0x2b5236ac6d511f5 0x12e42eb48fb86d2 0x8fc781824495ab 0x9b426b88f11c4a) (w 0xdbc4768a0504ea 0xe241978003118a 0x31d462783ad114e 0x239c15c86e70282))) (q (q (w 0x1bbc192832111c6 0x239400088ef11ee 0x23e436a8719042a 0x1b3c3e840038df6) (w 0x85627d819909f2 0xeb418b82d118ed 0x2234473838b0282 0xc47e86df11ee)) (q (w 0x35e2000c00111de 0x198c40540038222 0x1f461c58abc8dab 0x1f3a2eec3b90bb9) (w 0xee422b47cf8772 0x6b60d68de688af 0x39c2405c6c51575 0x44c49d488d89ae))))) (q (q (q (q (w 0x23163698e38914f 0x3402471c2bd143d 0x11a476548e58dba 0x23b63648da091cf) (w 0x2a92477c6e71c4d 0x1b444b048f18dce 0x21962aa886491ef 0x41a06ac0e901a9)) (q (w 0x1c4ba41078da6 0x23f63658d3691f3 0x385249dc6dd1b25 0x1a846b14961895e) (w 0x2a963668d1a92eb 0x201255dc58518f1 0x96c5b748058c4a 0x16dc22785ba84b7))) (q (q (w 0x1864356861c8b6f 0x186616788ae8b77 0x41a0b4c62502d1 0x1bc47c410789b6) (w 0x22be225893a8c3b 0x34ca47cc4bf12c1 0x18bc4dc493b8d9a 0x33c428c49618c52)) (q (w 0xdb255ecc250dce 0x446d3436d8bb6 0x30966478e1296df 0x204435186a10709) (w 0x35445b14385908a 0xb8413f8329019e 0x2ddc183822d05ca 0xb043e687a70eda)))) (q (q (q (w 0xb825b1c0010402 0x1db45b1822d04ba 0x2d8e10082c10f4e 0x354c14287590459) (w 0x1d660b482010c4a 0x846a880cf0eb9 0x27e417285ed060e 0x1e843cf8acf1072)) (q (w 0x176c17d89390582 0x4100862503aa 0x2d8c00b82e498f3 0xbec49c82c10eda) (w 0x1c04267869e96c7 0x1184327875d07a6 0x17ac5d580190842 0xf45b188410bda))) (q (q (w 0x213463c8231045a 0x24e43d8875b0fc2 0x18943078d9105f6 0xb043ac85db0402) (w 0x40b4863703aa 0x1c2426a869e8c9f 0xf4c5b0869e89ab 0x1fe46a787d90e06)) (q (w 0x34421e9c00108c2 0x135434f8751099a 0x97c32783d30e12 0x17b42f5842108c2) (w 0xbec49c8b631082 0x8b40b486371b22 0x18943078231007a 0x5a600085db0402)))))) (q (q (q (q (q (w 0xca43d68bf90f9d 0x278439c8263050a 0x1ebc44287d50e3e 0x20445be89fd0fee) (w 0xb2409180d113ca 0x426582fb1272 0xa1419487ac81a3 0x1c7c4f0873904c6)) (q (w 0x2df44fe88850faa 0xfec095850b1022 0x24e43bc877b0ea2 0x365212fc00105f6) (w 0x1c7c4f082630652 0x2df44fe88850faa 0x1eb21e9c0011022 0x21bc31d871f04c6))) (q (q (w 0xde43fb885f10fe 0x135600083010652 0x110c07b81830a41 0x27f43fb87d505b2) (w 0x135439e887f110a 0x141c1fa83f908ae 0x1d5c3ae875f07a6 0x97c17d89390256)) (q (w 0xde46ef425f8002 0x1c7c4f082630652 0x2df44fe88850faa 0x34412f89e51022) (w 0xf141e583c90996 0x115c42f40d18002 0xfe409183010ebe 0x141c28489e107f6)))) (q (q (q (w 0xbec49c89f51442 0x344274425f8002 0x97c43788030e46 0x34626583c90796) (w 0xca41bc82631c3d 0x1c7c39183f507f2 0x141c4f087390c76 0x2bac4fa8a2110ee)) (q (w 0x132c06884e71006 0x76c17240d18002 0xb665b984e684bf 0x17b2180c00107a9) (w 0x2bdc3f8883d044a 0x132c5d288031012 0x11c439842258bb6 0x27e44fa890287a7))) (q (q (w 0x115e2378bf487ab 0x13561728e6d0bd9 0x1a743918ba91831 0x1ac1df463b8d2e) (w 0x1c2635e802b11d2 0x182e2ed83f90c15 0x175a3acc9bb1ad5 0x9023bdc4bf0abe)) (q (w 0x208a3d7c06b041e 0x246a3e7c13f026a 0x1c08d47d58c5e 0x137428e47e1801a) (w 0x1de407b48e98dbe 0x27c207bc0010ea2 0x4d470b4903821e 0x1b4c3ed8efa93e3))))) (q (q (q (q (w 0x1bac4d947db8226 0x2c4c1d1824496c7 0x44c03a81e505de 0xeec2ba84fe96e7) (w 0x26aa5d5c44708a6 0x23825fac58b0b0e 0x2fd65fa88d50b0a 0x3a4263cc54717b1)) (q (w 0x1c245d54c838572 0x2c52384c1130da6 0x331e094859106f6 0x26ba678c20b0479) (w 0x18640834d0190ce 0x13f45fe83ee9a23 0x391c17986bd1cf2 0x1c2268dc1130da6))) (q (q (w 0xd8c5b982431d22 0x57a384c1e706c2 0x2040834d2b8476 0x34ac0f382430e12) (w 0x8e40af47098226 0x2dcc68d81130e12 0x1e0467882568e13 0x35e45d5845500d6)) (q (w 0x1c2417a86bd059e 0xd7c1b1835506c2 0x2dcc08986d31a36 0x222c0e188a48e13) (w 0x6fc0e08888914b 0x1a8477b4889914a 0x23cc2e848a58d52 0x12e42b185d291e7)))) (q (q (q (w 0x2dce1c88c308ba7 0xc14181803f025d 0x15402c85149757 0x12402685149863) (w 0x1b8c2058c2299e3 0x16342c78a9a9847 0x1ae427f4d1b8002 0x40534d2b8d4a)) (q (w 0x306e0008c1a814f 0x2fe2665c0011995 0x44584bf98002 0x7f600081fc9163) (w 0x123a8c0010ea1 0x43aa40058002 0x2d860008b608eab 0x1d5a3afc0010ebd))) (q (q (w 0x43ae47578002 0x1ec600087b08ebb 0x1eca434c00110d1 0x43d647b38002) (w 0x1d6e000875a8f5b 0x9223b1c0010ec5 0x461c42498002 0x2a6e0008a9a9873)) (q (w 0x1f8a151c0010545 0x41bf47e38002 0x2e5e0008b9686ff 0x1e6a696c0011c35) (w 0x83c12140018002 0x424568479b80d6 0x18844a34d3381fa 0x148c2dc4d37928a))))))) (q (q (q (q (q (q (w 0x354e3ae87b09a9f 0xc626b1c1110779 0x177c67f4d6b8f32 0x3616696844299ff) (w 0x364613882670d15 0x7760ee875d0f39 0x44005800f1069 0x1d7c221479d9362)) (q (w 0x364e1ab83ae9363 0x2dda6cac3251d39 0x81433383791e2e 0x1b9c0a385168ccf) (w 0x19443484da189be 0x11bc1e94da7897e 0x1cc4386857087a7 0x7541724ddf8e5a))) (q (q (w 0x23ae4758bce9bcf 0x3816121802b047d 0x382660286971771 0x9de13b82750331) (w 0xc5a709cbb30b75 0x385635e86af0282 0x145270bc1411e09 0x77270dc95d0832)) (q (w 0x7e17082e3003e 0x1c468e80930181 0x4b63aa812c83bb 0x1b8c10984150c35) (w 0x387e06780f68eab 0xc4c56282091705 0x389e117874e9707 0xfb271cc3c51361)))) (q (q (q (w 0x1b9477b4e719e02 0xf8408884f89d43 0x1acc35d833e9d97 0x3b6e15c89149dab) (w 0x18cc76d4ef78c5e 0x33fe3728cfe9e03 0xc9419089151292 0x18fc77b89bb0dde)) (q (w 0x273c37586fb139e 0x1b3c7474f038df6 0x105a747c6410c7a 0x75411a4f05809a) (w 0x38cc35e8c929e0f 0x1b4c0898b8905e6 0x190431f82369e13 0x185c02c8614846f))) (q (q (w 0x572788c6410c7e 0x3743eb4f1780ae 0x190c68682f30d7e 0x3bdc37546438c82) (w 0x24c436887591def 0x114422584551e06 0x3c4432186fb139e 0x190e78189310746)) (q (w 0x1bac7808e93130d 0xe8407f87d7026e 0x1b9436e8d0d05e6 0x95412986430d42) (w 0x24c437d89cf0746 0x10540a546439e06 0x190c3588f108297 0x8dc10e86169e23))))) (q (q (q (q (w 0x3c443eb810f05de 0x190c35882cf0596 0x94c31f8f031262 0xc62321c3a30c82) (w 0x161406847d78282 0x18a44f64f038dfe 0x271464589149e23 0x57406b815e9e3f)) (q (w 0x190c15c8f1e9e47 0x190c37d89ce8c87 0x3c7e1928b3c8c87 0x3b6a792c20116ed) (w 0x1bec4e786eb0c52 0x2a863618aa09db7 0xb841ba82630c9d 0x27e456782c11e4a))) (q (q (w 0x20e42f5879f15ee 0x18942ed81d50f42 0xc546fd83169e4f 0x3cae0a083129e53) (w 0xb2c18d8dfb0629 0x3cb651887da9bf7 0x1dc797c11102bd 0x3cce793822c9e63)) (q (w 0xb0411a87b905c1 0x1b743a34f3583aa 0x360e3d98d829e6f 0x2f3618e83f31799) (w 0x1b9449883211291 0x954129823714fa 0x1b441908930846f 0x8dc43685f51292)))) (q (q (q (w 0x26ec320863d0102 0xb2c5f7831a846f 0xc9437289310da2 0x1bbc11b89151922) (w 0x1bac78089871d1e 0x27143218ef71376 0x8de28186e91db6 0x271411b86f9139d)) (q (w 0x357c4c342379db6 0x3bdc37589bb1e02 0x11544d286e30c7e 0x3b6c4e2844b08a2) (w 0x8de11b86fb139e 0x94e2fa8cad0be5 0x55212ac4d30fed 0x48c284444b8212))) (q (q (w 0x1156113833088a3 0x1742320c10102b1 0x15462046438aee 0x21b6080815a8df3) (w 0xb2c3ed4915826a 0x24c616583148fb7 0x3cca4a4c13b02a9 0x261e312820103aa)) (q (w 0x2f0a4ddc3c906d9 0x1ac417849c587f2 0x383c0ab49cf8d42 0x1647454a7d8a32) (w 0x27d457b89c49787 0x2fbe02c8418938b 0x210e5c088431819 0x18f431f82370d11)))))) (q (q (q (q (q (w 0x18f61f784f6846f 0x56231fc5850b81 0x28444b14b81821a 0x2e92620ca0f12c7) (w 0x31c44ae4ba99752 0x7541704c918276 0x3a2e02984189abf 0x1ce2161c2c305c1)) (q (w 0x3632747c5890cca 0x213229dc3c90a76 0x50c5f34d8d8eb6 0x17b25f3c4db05a6) (w 0x1d5a76dc1d707a2 0x1c8277bc7ad03fe 0x105a381c703068a 0xe241d64f0180ae))) (q (q (w 0x3ce601684f89e67 0xb6279dc4330bed 0x13143464f3d893e 0x3d06031842e9e7f) (w 0x112a7a1c2011389 0x1f40644f4580ea 0x3d2609587569e8f 0x1e0a7a5c11102b5)) (q (w 0xfb25d5cbab000a 0xf2452c4f4d805a 0x3d3e07a875694b3 0x163c28384851b91) (w 0x6421083008b1f 0xd4c12487d28843 0x36041b28a228493 0x1f4e25f843686a7)))) (q (q (q (w 0x9ba511c06d1041 0x8c2137c10b06c2 0xfe410083010046 0xd8c1d744218842) (w 0x3d461c583169b03 0x95a7a9c21b0c35 0x8dc18b8381070e 0x35a600b8d689eab)) (q (w 0x279a7abc3890751 0x73c2fd49e786ea 0x1fe27acc1d50582 0x177c5384f5b8e0a) (w 0x1ea42ee4f5d8cda 0x22b22eec3f507f2 0xd141614f5f86d2 0x13ac22f83008587))) (q (q (w 0x2fdc49a430189d2 0x2a2222fc9371256 0xe2c68c4bf78aca 0x7f43064f618dc2) (w 0x2dcc35b8f5083fb 0xba2306c6e10272 0x3cda5b9c1cf0692 0x19b430b4f518cda)) (q (w 0x1d227b1c6dd0bbe 0x20827b2c6e10716 0x1acc2f94f67827a 0x3dae32f81f09ed3) (w 0x1b247b6c5df0be5 0x3dbe495892d1466 0x95a4f4c23713d1 0x8dc5874257846e))))) (q (q (q (q (w 0x28e611b8a38961f 0x2eba430c23710c1 0x8dc5d14baf846e 0x1eee11b87ba9747) (w 0x2efa1aec23706b9 0x8dc1ab4bbf846e 0x2e6e11b8b9a86af 0x28fa627c237189d)) (q (w 0x8dc4e84a3f846e 0x2b3611b8acc93a3 0x31d2117c237045d 0x8dc65f4c75846e) (w 0x337611b8cdc997f 0xe5a1adc23706b5 0x8dc6084397846e 0x2b1611b8ac49823))) (q (q (w 0x2a67cc23719f1 0x8dc687400b846e 0x341611b8d049a1f 0x2b1a60ac2371829) (w 0x8dc68e4ac7846e 0x3e11b800e9a3b 0x25b2008c2370021 0x8dc654496d846e)) (q (w 0x36a611b8da89953 0x309a6c7c2371b1d 0x8dc47c4c27846e 0x24ee11b893a91f3) (w 0xa6a340c2370d01 0x8dc63b429b846e 0x28a611b8a2898ef 0x381a1b5c23706d5)))) (q (q (q (w 0x8dc6694e07846e 0x21ae11b886a99a7 0x35f25c8c2371721 0x8dc7104d7d846e) (w 0x303e11b8c0e9c43 0x31aa395c2370e55 0x8dc3c04c6b846e 0x3a5611b8e948f03)) (q (w 0x3c825b7c23716dd 0x8dc6c94f21846e 0x389e11b8e269b27 0x772709c2371c25) (w 0x8dc5d941dd846e 0x23ae11b88ea9767 0x4b211bc2371705 0x2082096c28d019e))) (q (q (w 0x11543784b838262 0x3dce00588569ee3 0xd42673c6d119cd 0x4441843518eb6) (w 0x444104f758016 0x4400788329eef 0x396c4644f798016 0xae464a8cbe9cb7)) (q (w 0x3df61af89e89ef7 0x27a27bfc9e90751 0x3e061d683af06ca 0x191460b4f838572) (w 0x3e1e1048bbe9f0b 0x3e26008800f1ee5 0xea41d782af13d1 0x78c32a85f49f17)))))))) (q (q (q (q (q (q (q (w 0x305c03582209f1b 0x78c32a8245047e 0xe2c15c892b13d2 0x19542fb4f8f871e) (w 0xa9c5df4f9183c6 0xec2174f9383ce 0xf0c02d8f3c8077 0x3cf67c882450d22)) (q (w 0x296e370813914b5 0x3e561f680750489 0x3e5e51c87810749 0x1ff21b5c36b1551) (w 0xeb27ccc00b0022 0xd9c1ac89e90f02 0xd8c1b54f8b9f16 0xea41c0878086d7))) (q (q (w 0x1e046834f9b875e 0x341e7cd835919ba 0xe7c71b4f9d929e 0x38de2ed85ea873f) (w 0x3dda7cfc4c30195 0x32d27bbc00b001e 0x176c2f64fa18102 0x3e9606f81949f47)) (q (w 0x20d27d3c0af0181 0x2eb27d4c0fd0212 0x3d527d5c6d103ce 0x3eb61778a2d03be) (w 0xe4e1cc839304ad 0x4b21ccc11d1859 0x1aa463f412d81ea 0x3ec60b384429f5f)))) (q (q (q (w 0x16d27d9c4930e89 0x2f3e68c8bcf092e 0x217211bc22f046d 0x1ec03a889d0c32) (w 0x3d9c4a6489d80d6 0x3ed64f689429ecf 0x1a227dbc2d31d41 0x3e62158c66d0562)) (q (w 0x3c7ba4f99801e 0x3ee61c082569eeb 0x3eee75086bb12b5 0x3ef67cd8c6719b9) (w 0x6547cbc16d1f2d 0x3f0606b88569f7f 0xe9423b82b70145 0x3e5c51c8fbf0322))) (q (q (w 0xcfc10482569f2f 0x90a7dfca39061e 0xabc51c4fc38f02 0x32fa7e2c3a9075e) (w 0x3f141b383590f02 0x3ee61c38fb89f8f 0x82e105806b0479 0x3e2271cc3cb1c71)) (q (w 0xb827e4c5970b42 0xae45d14fcb84c2 0x19443648f689f9b 0x2b8c7dd4f699bda) (w 0x262c72c88b295c7 0x3f46256867c9f9f 0xd5a7e9cc770755 0x3e6e7cd8c4f054a))))) (q (q (q (q (w 0x2f7c2a5834d18ad 0xb2c363873298af 0x1cce4a98f548d8f 0x33f21a8c26306a1) (w 0x39c4e881591cf6 0xd8408a89529fab 0xb2c7d64fd78dd6 0x273c0ef8fb89f5b)) (q (w 0x2b4410783190626 0x4547eb8fad0206 0x40e16586eb06c2 0x40e081810b0d8d) (w 0x82437f8c8113ad 0xb2c1a08bbf0e46 0xcfc06f8fac8d8f 0x824107825715a2))) (q (q (w 0x77c0f28fb9062a 0x2b241778a2d0d46 0x306457588770d8e 0xb2c6aa89d50a96) (w 0x4f40878ad08d8f 0x1bac45f86c701ae 0x3ee45724c818996 0x32aa6aac35f177e)) (q (w 0xe2440188dd1442 0x28d418d8c1906e2 0x328c4eb84cb0d42 0xcfc06c8ad08637) (w 0x2b941898257041e 0x77c7aa8fb90d56 0x355418d8d0d175a 0x132c45f86c71902)))) (q (q (q (w 0x40c43d82cb0dd6 0x3c1412140d99faa 0xc6e37d89328207 0x2f1a06cc6eb01b2) (w 0x4dc568433f83c6 0x2ab47cb46c78262 0x237208ac361022a 0x3644a58b571ef6)) (q (w 0x19c430b40d98dd6 0x16542b18904946b 0x4a47064aad8b3e 0x36451489d69833) (w 0x38fc46e40d98dd6 0x32ae26285d69903 0x2b42686c5a11209 0x16a44824d5580d6))) (q (q (w 0x36475889d49c1b 0x2f1c12b40d98dd6 0x3dee23783ec978f 0xd6c47b8cb7178d) (w 0x23de1208245050e 0xea25d4cba90e45 0x1bec06c4bc79472 0x3c0e2a08f0281b3)) (q (w 0x20827cbc06b1045 0x8827d6c07500d6 0x198c30b4fd580b2 0x23de0f388f69faf) (w 0x17e42fa80351e31 0x3f6609888569e33 0x3647edc6eb0635 0x32fc13683ae81b3)))))) (q (q (q (q (q (w 0x316e62d84e69fbb 0x3f7e6348f2310ad 0x24127f0c2830e75 0x16ec4e34fe382de) (w 0x3f9e0f483ec9fcb 0x3a047d084bf161d 0x1d403583c09f43 0x79c30c88f71d12)) (q (w 0x23de6238efc8c33 0x3fa632983db0bed 0x3fae2ca859f1209 0x15c2706c5b11c19) (w 0x32dc78c4fed8a46 0xf2462d4cb79c8e 0x95c5d98a3498b7 0x15442b08f889fdf))) (q (q (w 0x124c3c081029fe3 0x3a847dd82d10f32 0x4dc5c14ff38422 0x1104244841a9707) (w 0x198c2dd4ff5887a 0x7a41f185f69fef 0x1a8435685f89ff3 0x4dc09888229ff7)) (q (w 0x3ffe61b83bc9ffb 0x347a0d3c1a70329 0x363432650018682 0x277e4ef894a9b1b) (w 0xb9c2f28f3d1379 0x2034401885f0eda 0x2f7c2a58c570582 0x22fc4a5827501e6)))) (q (q (q (w 0x3f347998cbf1fba 0x3cf615c83af0682 0xfcc1fc8fbb138d 0x30b44fa811d0a0e) (w 0x3cc5ef854b1006 0x3eee2658b91117e 0x384c34784af1e09 0x1d0430489c71de2)) (q (w 0x1f343fb88850616 0x279440c881116fa 0xb04094824b052e 0x16447dd894b0742) (w 0x275c37f8f3d11ba 0x107437584cb0a06 0xeb41b883af065e 0x310c4e346098572))) (q (q (w 0x4a4079854b0562 0x23744a588bf04ea 0x2adc3ef8f8313d2 0x1bac1d783ad0c12) (w 0x3e6c45f42b18572 0x3c0c602894b0c13 0x312c45f4c058dfe 0x252c1ab81291887)) (q (w 0xebc1d687df071e 0x275c55b88dd0b0e 0xac44d98541180a 0x26ca158c2b90dd6) (w 0x1822602c9891f42 0x182679988dd140a 0x2ee446e8ba3117d 0x252c1608abb16ae))))) (q (q (q (q (w 0x3a0c18546098c12 0x4a44f288190f9a 0x161c3ef894b0582 0x18244eb8ab711ba) (w 0x20459581f9180a 0x1bac15c82b11312 0x13a452f85c08563 0x3a0e14a83ac8c13)) (q (w 0x1bac4ea82b101b1 0x3cf625b86908563 0x252a7ddc5951209 0x4f440d4fcd8272) (w 0x5bc0c950038266 0x401e08e89e4a00b 0x26c2158c6fb0561 0x3fda1ffc40107fe))) (q (q (w 0x8c27549b187e6 0x2b3c52e82e50602 0xc064af89e48047 0xb9a4afcfe30369) (w 0x24127f1cadf0d36 0x24127fbc5510ac2 0x17542a89009891a 0x26cc4c48c530ba2)) (q (w 0x3e2c61588dca017 0x2b5c7f14c2b9f8e 0x15444824ad789d6 0x262462985d11bc6) (w 0x1bac61582b09fc7 0x26cc6298988a01b 0x396672c88bea01f 0xf24602501181e6)))) (q (q (q (w 0x204452e901109d6 0xac406c84cb13ca 0x2412808c6eb201a 0x252a6f1cde30b2e) (w 0x3ef4809c8dd0252 0xac4808811d1f8e 0x2e1c72c50118dd6 0x132c4f2881114ba)) (q (w 0x1bac15880d91cb3 0x252a806d011201a 0x23727dec6eb1f7a 0x4747de81291f8e) (w 0x3ef637582b1201a 0x378a7f1cfe31365 0x26cc4c48fe3201e 0xda41528ac69bc7))) (q (q (w 0xf0c7b44fe3965e 0x3f8c45f80f309d6 0x3ef44de86c90996 0x27944088a5d01b2) (w 0x2374683894b0252 0x1bac1588c2b1f8e 0x14d42b28c4289d7 0x341c4a5812909d6)) (q (w 0x26cc6158fc711ba 0x13ae37582b101b2 0x310e46e81291cb1 0xda44eb8fc50b0a) (w 0x161c61d4fbd9f06 0x3cc2a18fc711ba 0x341c4a58fbd117e 0x1bac15880d909d6))))))) (q (q (q (q (q (q (w 0x16a42d88f748563 0x16c607988c289d7 0x337261dcd07128d 0xebc1d6868f052e) (w 0x5a27dec5c1093e 0x1edc1e8900d95ee 0x176c79382e509aa 0x404618f82c103aa)) (q (w 0x1084575853f09d1 0x132c1718ec70f7e 0x3d62210c31f0582 0xa74116853f83a6) (w 0xdd42108341074e 0x20447928b7106e2 0x4ac01187c50f42 0x80416084cb0246))) (q (q (w 0x1422011d011063e 0xf2456d442196fe 0x8a42744b7f83aa 0x1efc4fa8aeb0a12) (w 0x2e1a114c4cb0f6e 0x4740ac4ec795d6 0x7fc1fd8bca9eb3 0x14e0298416a02b)) (q (w 0x1eaa3c3c4a70f0d 0x4841ff870502ce 0x20dc3d3900c8e0b 0x176c0ea85eb1082) (w 0x39a44f447ab8582 0x14d43f385eea01b 0xf2453d8a3b0c8a 0x1f9e7348f7e8bdf)))) (q (q (q (w 0x3dfe66e89e91989 0x2b5e1e481d515ad 0x3dfe1b3870b1efd 0x1c2c3a384971a31) (w 0xea43fa8a38a02f 0x14d456350199b02 0x3cc56c8b86a037 0x407634d8ade95b3)) (q (w 0x2dfe0ea83c916fe 0xc021d9c3b31c71 0x3ca2180c59106f6 0xc4a71cc315168a) (w 0x2dcc458501f8526 0x2dce33785ba9163 0x27a21f8c3f10875 0x3c3c53d90218cb2))) (q (q (w 0x4096337868ea047 0x1c3c4828d9b18ee 0x31fc63b50278e1a 0x8a417250298756) (w 0x40ae05982568453 0xf6c65690271ccd 0x1b2432885f30bea 0x148c4824e678bbe)) (q (w 0x337453d8a3b08ea 0x346478590170cf6 0x39a63648e6913d2 0xf4a180c1290601) (w 0xdc65683ed06ce 0x1b2432885f30bea 0x7fc2104cad8bbe 0x28fc46e50278256))))) (q (q (q (q (w 0x2b6445f83690602 0x132c18f81d50582 0x381c4eb502d8df6 0x2b6445f8b2f205a) (w 0x271c26582c1063e 0x2b660ea86fb0dd6 0x2b64817ccd31295 0x1bec37582b1122e)) (q (w 0x40c6687893295b3 0x1bec37582b115b2 0x150c45f4ad98bc2 0x3cc5fb88bea067) (w 0x40bc16081290452 0x89c4c48de311ba 0x8a60ea86eb1366 0xea40ca833718ed))) (q (q (w 0x22fc1b48b2f0aca 0x8a45bf80e701e6 0x26cc1138d0f1266 0x245c26585e115b2) (w 0x8a637d86eb0562 0x399a56cc6dd1cd1 0x262411489bd05ae 0x1bec37582b1138e)) (q (w 0x39a67698fb896ff 0x3202769c10b05f1 0xea41d787f51472 0xf6c6ef4c8186c6) (w 0x22fa81ac6c90be6 0x1cca81bced31902 0x252c16586e51da2 0x150c81a865f206e)))) (q (q (q (w 0x24cc1b18ed3117e 0x132c272898916fe 0x271c11489bd0bbe 0x197e2df86eb0df6) (w 0x10745bfc2d71959 0x132c640503589ca 0x40de76988bf0a86 0x1b9476881ed0e65)) (q (w 0x40dc4a582cb1ab6 0xac432f90351266 0x1bac4e38229137a 0xb04180465f8df6) (w 0xea473483ae8603 0x3ee46608a088e67 0x177c399836719ba 0xa2480d8c2c8e67))) (q (q (w 0x360417c83a901ce 0x4a4180893306c6 0x23742c887331296 0x2b644eb86c91bc6) (w 0x26f42728b7e8e67 0x2dfe20e86eb0562 0x2b1c46e85351961 0x303c1448bc71296)) (q (w 0xbe41d487f501ce 0x2dfc49983631b02 0x197c4d982270e66 0x26f43648ad913ae) (w 0xac448b89c70452 0x112a114c6fb0dd6 0x3dac2fc465f80ee 0x4a446e4ac78be6)))))) (q (q (q (q (q (w 0x245c7e38c4295b3 0x40bc2c286fb205a 0x341c8094b7f8df6 0x26f47338fc71cb2) (w 0x262416b89c716fe 0x2b1a5bfc5850df6 0xc044a54ac78d92 0x23746028cd308aa)) (q (w 0x2dfc607c9b31bc6 0x40843444b7f8df6 0x310e703866d1e1e 0x1bec4e38b7f13ae) (w 0x32b431889bc96ff 0x2062658c41d122e 0x279407982a7061a 0x4a445f834119ba))) (q (q (w 0xae446e8b2f075e 0xb046588fc71856 0x139416b8cd31296 0x271c1148b7f0df6) (w 0x32044a5430d8df6 0x22fc2a184cb13a2 0x1ccc6874b7f9da6 0x2dfc4d98c0508aa)) (q (w 0x2dfe0408b108e67 0x17e2602c06d15a1 0x271a615c3e303de 0x1bec18689330e66) (w 0x7bc1e983ec8e67 0x19442fa85f31903 0x107431889bd0bbe 0x330654389169963)))) (q (q (q (w 0x1ccc1b184e51962 0x271c1868aa31266 0xc02186c2290df6 0x1a9430a47338642) (w 0x2dbc25686909963 0x17cc3868c7707b6 0x32b444a4d5b8bea 0x18bc4d64e59920e)) (q (w 0xc941984e67921a 0xc34769c6ef1cd3 0x1a2432881f69e1f 0x2ecc338823f1c0a) (w 0x2a1c1b3835919ba 0x3c3e78782d70572 0x326c47686b31ab5 0x30ea6adc6510d92))) (q (q (w 0x3b4c7e388db0e66 0x270261dc30d1e1e 0x356c62187d58faa 0x19444e04e599cb2) (w 0x246c338862f0d12 0xd6463b8c4319ba 0x3c2e33d8f0a9e1f 0x185a72ccf0f1cb1)) (q (w 0x263436e867b8cf6 0x90c0fb80810bbe 0x1e045d98e05047e 0x2a1c1b3835919ba) (w 0x396616b84e51cb2 0xd6466e8c77155d 0x1c2c4b086511936 0x2abc7c58910955f))))) (q (q (q (q (w 0x8a461d8e591396 0x18bc47f4c3b861a 0x3c3e6878e599256 0x17d42f98c811245) (w 0x1b242ef86511ab6 0xc3411484e51e1e 0x19c43444f0f9876 0x396466e865118ee)) (q (w 0x8a4787835906c6 0x2a1c787cc3b061a 0x1e045d9823e9ed7 0x31ec0f3833f2037) (w 0x2047e150218bbe 0xd641b18bb31246 0x30ec7878f6b06ce 0x3dae6ad89609e1f))) (q (q (w 0xd8c7b58eb11221 0x8a47878983125a 0x244261dcc3b061a 0x3202557c9cb155e) (w 0x32b42fa85f306c6 0x243c36485df0ca2 0x18b45438c81984a 0x3c3e272841d0c66)) (q (w 0x1a3c70984890205 0x2ecc15c8cdd0ce2 0x2182081c35906ce 0x40a7b5cfb90266) (w 0xa5c1d6502d8a06 0x40de3288689206b 0x40b44dc82b919ba 0x18cc3168c811e1e)))) (q (q (q (w 0x8a42728c3b083a 0x4e46194229861a 0x252c4098986861b 0xb5c5978cd3053a) (w 0x3d5c38288dc9877 0x30b44a583d1079e 0x150c8088adf1006 0x22fc0798b8717d2)) (q (w 0x75460785851876 0xac448b828d0996 0xac481885db139a 0x1c164c48d5b137a) (w 0x1d4c4238edb02d1 0x176c3e287c91072 0x3c9261dc2c103aa 0x2ec618f8c3b1762))) (q (q (w 0x1b8471c86a90d01 0x25d449d4c818716 0x32044a58bb11266 0x356c4de870513ae) (w 0xac448b89890bfa 0x161c805874a8e0b 0x24ee09484210af6 0x33043128d5b1379)) (q (w 0x1bec4c482290e0a 0x241c6ad890e8e0b 0x23446ad88d89763 0x18845438bb09903) (w 0x8a438286eb0c52 0x30b4011902e8e0b 0xa3460785850a86 0x2734158891701e6))))))))) (q (q (q (q (q (q (q (q (w 0x2ec609c8c668047 0x23743df8ec71bc5 0xc7c160893b05c6 0x24ee07984cb0402) (w 0x27a449d886b1295 0xac448b802313ae 0x22fc1b383410452 0x1c141b1893306d2)) (q (w 0x31dc81b40238df6 0x3f0a49dc625137a 0x245c3c080811d7a 0x8a401189891276) (w 0x1bec3828cdd06b2 0x3f0c14986888047 0x20466e86511277 0x22a47e788bb0f02))) (q (q (w 0x303e1b483590e32 0x150c5c38a5f1f79 0x243252fc4cb0b0a 0x319e483890f1b4e) (w 0x332434486511359 0x369e0408fc30526 0x23443998d071279 0x297c6338fc71b4e)) (q (w 0x303c1ac8cdd18ee 0x1bac31086290e0a 0x246a399c2290046 0x251252fc90f1562) (w 0x7343448a650ca2 0x3f0c12282930412 0x62c0468cca9563 0x225c4c288d118cf)))) (q (q (q (w 0x2ac403d80811112 0x1db43c589f513ba 0x150c5c3880d1006 0x3cc37586210996) (w 0x3e2c4c649dd84f6 0x297c7e389dd1b4e 0x1bac310862918ee 0xda41ac834119ba)) (q (w 0x1c141468733181e 0x8c37586210c52 0x1e0449d47338452 0x23fc519808119ba) (w 0xd6438c87331246 0x1884314870506c6 0x8e11480230dd6 0x252c409830111b9))) (q (q (w 0xc0616b8c75147e 0x23744a5859108f9 0x1c161b88a391f72 0x26ec2f788390709) (w 0xe1631584cb0bb6 0xe141d4900d1379 0x8a4660830113ae 0x892180c6fb0046)) (q (w 0x17841e48aa50a6a 0x3602112c62b0446 0x8944de88ed18ee 0x188c30c89bc844b) (w 0x24cc112891701b2 0x8c11483011546 0x1c1462442258df6 0xfe45f489b308aa))))) (q (q (q (q (w 0x1ee417143018446 0x80416080630466 0x252c409829d1a4a 0x275c806886b075a) (w 0x18ac56b89bd0602 0x8ce49980f30996 0xeb44de82971601 0x245c15887810c46)) (q (w 0xd8c66e88bf0466 0xd041b3835906d2 0x1bec0118229044a 0x8e114802310ce) (w 0x33741b389e91e15 0x8a636489bc844b 0x1b841c58b1b1bf5 0x28e47e942338596))) (q (q (w 0x2c007881a8563 0x19c466e43018022 0x23b463b43858d12 0x18660f38cb68bdf) (w 0x3aaa382c40916e5 0x2ecc33d47338642 0x197233dc6dd04ae 0x12b4812465d87b6)) (q (w 0x23b60f184e090d7 0x35aa49dc65904ad 0x28448249dd8dca 0x2860ca819902de) (w 0x390a52fc0771809 0xa1c3444aa38cde 0x2ac661d8f24954b 0x2a9256bc6251c6d)))) (q (q (q (w 0x7e44d84aa58526 0x2c6e6c382569363 0x40425b9c6b30e1e 0xe4c4304be98c4a) (w 0x30167dd85d08727 0x2f12607c1cf05c1 0x4ac80a4bc58212 0x23a62d288e8996f)) (q (w 0xdb2660c2cb1da1 0x1b24744436d8c4a 0x30ae3688c2a9997 0x2d82692c6e51b0d) (w 0xa3407b4b61876e 0x35ae3708e2681ef 0x261a4ddc6311375 0xa3470f4987863e))) (q (q (w 0x369e38c8f6e9b0f 0x18ea327c31f0c9d 0xc7c793463b8a96 0x32462ce8c909bc7) (w 0xffa1dcc3b90bb9 0xc7c61d43ff876a 0x186636886188bbb 0x210a068c6ff01a1)) (q (w 0xe441a948438c4a 0x1eae31287aa86a7 0x21a20b4c1d502d1 0xc7c29f4869837a) (w 0x182e311860a8a7f 0xee261dc31f1e49 0x18942ee43b98c72 0x5a618f81688bbb)))))) (q (q (q (q (q (w 0x1cbc398870f1275 0x1a3a1aec35d0c73 0x17da49dc4ad0cee 0x1d4c0b44dfb87da) (w 0x1f1c50b4e1f95ee 0x34362cb8d0c9c4f 0x35b47f984931e01 0x1f743344e3799fe)) (q (w 0x12ac0054e438806 0x19c41ad4e89896a 0xfb425c83d30d0e 0x177c65385f303de) (w 0x183a1e9c6510d9a 0x23cc6024ebd9096 0x3fdc2cf8de0980b 0x26cc4c4900f180a))) (q (q (w 0x3b4607988ac980b 0x175c2e884b91a19 0x25b40088f729db7 0x241a4b6c59f0b2a) (w 0x18844884f01912a 0x243a488c961121e 0x243e44a8f010c5a 0x3c0648d86291395)) (q (w 0x3c2e480862f1289 0x3c3e35686bb062d 0x272a792c40f0779 0x24b2793c9c10c42) (w 0x26ba7b7c92b0c42 0xdc439f4a819502 0x16ec35d8663063a 0x14241f9811d0c36)))) (q (q (q (w 0x1b944fa8a2116e2 0x2042704f738b0a 0x33f4476823689c3 0x1806300850691db) (w 0x3eee31686211305 0x3eec4c086271371 0x3bc47828e129303 0xf027ddc2510ce2)) (q (w 0x3ef600780110016 0x3f0e35986a50e5d 0x259435d82d10cf5 0x3f6233dc211045e) (w 0x159c7cc4fcf826e 0xe2c80b4fd38aaa 0x3fce15583aa9fb3 0x31a1aec36906ba))) (q (q (w 0x45c0cc500b9a3a 0x1584490500d8122 0x177c5a7500f8aa2 0x381413881f6969f) (w 0x159c4825011847e 0xa2412b50158aaa 0x15542b38f748513 0x1c3469c8904a02f)) (q (w 0x7a45eb50258d6a 0x1e645e6502d8bbe 0x1ce41b886630b76 0x16147b9869513d6) (w 0x2f3651089f50dca 0x256e1e083bd12b5 0x3dce1a183490f61 0x2592818c46707dd))))) (q (q (q (q (w 0x198c1b8861f0d76 0x143453a89eb07e6 0x1b944fa8a210a12 0x26c64d88a74a06f) (w 0x2b425eec10517b9 0x441dd5039820a 0x40ee1f583e5001e 0x141a5e6c2111799)) (q (w 0x35ca1dac3b5076e 0x143453a8c39090a 0x142414289ea876f 0x21dbc3b714ea) (w 0xeda000c1d5039e 0x20e7c9f51442 0x617d89390582 0xede22284490b69))) (q (q (w 0x35ce2aa85671f11 0x163481ec4d10a11 0x1d443bc80f88b1b 0x49c61c4751851a) (w 0x134c228503f8eae 0xde40fd8b7688a3 0x31b66368506a083 0x1cfa7dbc1331f6d)) (q (w 0x20d239fc9eb18da 0x3552636c1010222 0xaa41d64d5580ea 0x34fe0958d3ea087) (w 0x441df83bb1d85 0x219425c800f0016 0x157454485d711e6 0x21cc40f82e89d87)))) (q (q (q (w 0x41167dc8860903f 0x1cc438786590561 0x3bc3ae42b18e5e 0x1bbc4d9504781d2) (w 0xc846698942a093 0x412e76189b32092 0x412e8258ec31251 0x39c11a87b905d1)) (q (w 0x1ee60ae815900b6 0x3dca825c6d72095 0x2b0449f4f73a08e 0x41360118d07208f) (w 0x3b4a827c6c9194d 0x412c4928999209a 0x357a36bc6d70046 0x2b3c6f3504d8582))) (q (q (w 0x414674387c50306 0x1a06370838b0d01 0xeb41d7828f19b9 0x3f663708fd8a0a7) (w 0x3cb635786b11e59 0x19441ef8ef91cc5 0xb143f14ef98d96 0x136427b47e385d2)) (q (w 0xf5282ac6cb0aaa 0x3bc0b450578402 0x2b3c3a988471bce 0xc7c16087c50f92) (w 0x8961129022a0b3 0x27b2811c48b0d19 0x27d41ea850d0c0a 0x28ea302c3210f6e))))))) (q (q (q (q (q (q (w 0x2444378505b8aaa 0xc8438583411936 0x309477c8910a0bb 0x417439980e713da) (w 0x161c09486051f16 0x3e2c59e88c69df3 0x1bc2463c3211df2 0x1cd44638f8b155e)) (q (w 0x2a7c3a548c78642 0x3f4c54fc5a91476 0x399450c86cb1f32 0x15543ac4aaf8722) (w 0x1c2c3658a3b1936 0x155454f47599432 0x3f1c5578f111ef2 0xe447328a190d96))) (q (q (w 0x23ac82d48c7918e 0x2c0469b4a9f979e 0x1ca476485b49df3 0x2402764c74b0aaa) (w 0x1a047c58e69167a 0xe2c54f4b3d8d96 0x140c59e89470dc2 0x2a7e46385bf0d96)) (q (w 0x23ac1cf86e109d5 0x3dd2275c39119ba 0x13ac51d85550d02 0xe447328a190d96) (w 0x13ea275c8c7153e 0x1c3426c85331416 0x15ac15846818d96 0x3b8c4e942b18d96)))) (q (q (q (w 0x1ca62aa85670e52 0x13e426d88f7077d 0x734105872909f6 0x181417182e101ce) (w 0xbec16083210252 0x23842818bf50d96 0xae466e8f9d0682 0x4a482b4605950e)) (q (w 0x39a478086f08e53 0x4042302c9cb0c0a 0x231e5d986890ca2 0x6e2475cc770759) (w 0x23aa47bc1b11696 0x3e2c47f48eb9472 0x247422f8a0b9c9e 0x27a433a8c6b1d92))) (q (q (w 0xd9c1ac8c7704ae 0x28ca22fc71906c6 0x117c53d87191416 0x282e28186cb0b7e) (w 0x282c4bac36b12e9 0x1c2c64d89e9179e 0x29ec32c8a3b0aaa 0x1b2c28185bf08be)) (q (w 0x1b844ba891c9417 0x2f3a4bac70b1936 0x1964505897513d2 0x117c51d8a7b0aaa) (w 0x117e2df86cb0a06 0xe7a4bac5bf0e11 0xd647c482570b52 0xe44732836306ce))))) (q (q (q (q (w 0x393c119883086b3 0x44005836b155e 0x1d642aa800f1f12 0x89473283591476) (w 0x8ce1c886cb1432 0xd66125824d0741 0x1e9c3b68d691bcd 0x7543d58ad71082)) (q (w 0xdae10082c10c4a 0xa8a1cfc69d16e1 0x15ac72f427d84fa 0x1c3481d42a38d96) (w 0x3af23accded1ed2 0x1eae5e583070d32 0xba20c1c1831bcd 0x39a43784a0b9cda))) (q (q (w 0x2a7e2ca8cb89477 0x18c40eb83cd0bd9 0x8247dc831c83af 0x25e42848943023a) (w 0x210441b87cd13ea 0x26bc54085db0bd2 0xf0c3ce8677118e 0x1af426486450cae)) (q (w 0x284c27c86810d5e 0x24a415c89ad09f6 0x94412586cb1fc6 0x26dc2c885030b6e) (w 0x16de7e388d71f16 0x82a2f4ccdd0c71 0x16dc636811103ee 0x1b2c2f4824b0572)))) (q (q (q (w 0x3ed2105c7091366 0x19dc4638a811a0e 0x1e7415c824b04a2 0x16de49485670aaa) (w 0x16dc31cccdd150d 0x195e1c88e648b6f 0xcfc3c08ee304ad 0xcfe32886b30e1e)) (q (w 0x1a0615c8ee319b9 0x173a4bcc7091251 0x1abc27f44ab8956 0xf4e1e98cac8b9f) (w 0x117a357c2ab19b9 0xda415842338466 0x393c75188fe8563 0x334c48e445f9da6))) (q (q (w 0x117e769845f1a1e 0x3b4c22f8d0f1255 0x2abe19886ee88bf 0x2c5259ed0170bd1) (w 0xdec0948a0f12c6 0x31c139802692c7 0x2c566698812941f 0x2d2e19886e906c6)) (q (w 0x1adc6ee8b150661 0x1ba43658b4b1936 0x10e2198c45f0dde 0x3ee4821445f80fa) (w 0x66c0df88891ebe 0x2c5666e836706d2 0x13da187c139061d 0x86c4b24b4b87be)))))) (q (q (q (q (q (w 0xe2409c8be296e3 0x30e4090903e9797 0x357c3f18872979f 0x93471047e383aa) (w 0x30e6032815497c7 0x31ae39c82850cd1 0x2f8e1c48be310c1 0x206a4f5c9eb13b5)) (q (w 0xf7c27c4c6d80e2 0x35a627589ca995b 0x377634786710bd1 0x3772727cfc711b5) (w 0x17242e2849f0a6a 0x3f1c27586049bbb 0x414c62646058662 0x3f1c68388ca9cbf))) (q (q (w 0x3b144444b15962a 0x208a58acfc7162a 0x19447574d078202 0x2cbc58a4e65893e) (w 0xf7c75b4b158572 0x1c247e388c89cdb 0x27d451089ea9d47 0x3ade384892293d7)) (q (w 0x270a75ec1231e91 0x19aa4e1c6370c16 0x182c64f87770506 0x641eb42839386) (w 0x19721ebc42f0852 0x13ac119460b8d72 0x19762fe82338e6a 0x18162fe8605126d)))) (q (q (q (w 0xc8458c8e651edd 0xcc44b1837b0252 0x3f52335c6eb0bfa 0x204595843d0526) (w 0x34dc49e8ef907be 0xa4e15c86270bfa 0x33740408aa51655 0x236464088d10ca2)) (q (w 0xcc47e382930cd6 0x181437586270c42 0x1974302466b8cba 0x8ca32ec66b0b0a) (w 0x258a119c6cb044a 0x236c4e5866b8642 0x253a4e1c947125a 0x320649b8b199582))) (q (q (w 0x16fc6638ac11d45 0x159c5b74c9f8662 0x332c2f98865067e 0x177c3288c9b1526) (w 0x1b2c20e8ced0206 0x21ac7788b3c867f 0x327c19f893d0102 0x20944fa8a211902)) (q (w 0x3f1c5fa89c31bba 0x1bac36585030572 0x19ac468433f8662 0x3c9421e466b9d6e) (w 0x40b404088cd07be 0x1974119833e9387 0x11ac23385f2867f 0xcfc4ba83308cbb))))) (q (q (q (q (w 0x2cf615c8e5e867f 0x18147e385850cd5 0x16fc313892309d6 0x393a275c6eb0662) (w 0x35a4190858512c6 0x13aa302c331125a 0x1c241988605167a 0x251a275c3310b7e)) (q (w 0x1bac19884eb0526 0x2fd44b18cea8527 0x140c1198fc719d2 0x33d419086eb0662) (w 0x8ce1988b3d0dd6 0x270c15c8103075d 0xcc44ba85030466 0xcfc1988b150526))) (q (q (w 0x8ce31688ba8207 0x106c007860b1a71 0x39b482a843d0912 0xa4e1ef86cb0102) (w 0x2632081ccd30205 0x248a19fc9cb0c4e 0x82a20dc92d0c4e 0x40c38486e90b6e)) (q (w 0x1ec4200875c8417 0x3b0c10583308803 0x13ae0808f968417 0x2a2dbcc7102ba) (w 0x1d62302c4ad096e 0x19442ae8a930d02 0x40c6698fb48c17 0xcc4305820a8cd7)))) (q (q (q (w 0xa4c4bf466b8cd6 0x25e2149c6270c16 0xcc410582930cd6 0x82c30585030206) (w 0x3b0c4d742938662 0x24c2149c2930206 0x412a305c2110dca 0x40c10582932042)) (q (w 0x82e03588348207 0x357a081c1030661 0x258a149cde71ee6 0x14a42b743318b22) (w 0x1a060a08a6e8cd7 0x349430a824f04ad 0x3cdc35987110e26 0x93e1c5866d1c0e))) (q (q (w 0xf2426a869d15bd 0xc4a389c1d50c62 0x1dc7a5475997de 0x46608c8aa69263) (w 0x145a4b1c4d70a25 0x137c70849759d3e 0x2b7e3378cde92f3 0xeea58ac6a70a25)) (q (w 0x2d4c2744b3d9b7a 0x2dbe1a68b9896a7 0x111425b867d1b21 0x7ec77b4bef8496) (w 0x23e232808e9903 0x3eba230c4610c99 0x16410e44658d46 0x31fa64fc6170c2a)))))))) (q (q (q (q (q (q (q (w 0x1c92663c6ab0d62 0x3cc2a582e314a6 0xd5463b4ccb869a 0x325451f8cbf1a73) (w 0x1c965d087249ad3 0x277e01189df13a9 0x2e860798e3517bd 0x36460e983cb15b5)) (q (w 0x1742639c28f18e5 0x3a1420c4ddd8aa2 0x38d602c831c9c23 0x196632c83670e61) (w 0x1cc64928023124d 0x12aa727c4070a25 0x124c34644ab8b32 0x393e2cc8e4e9cbf))) (q (q (w 0x37821e9c3d31849 0x35f43e94de18b32 0x3c008800b0776 0x3a7e3738ee89ccb) (w 0x3a8e4d280231241 0x3ade08d808302bd 0x4d475b8c610015 0x15942b08df7027e)) (q (w 0x36547cc45658aa2 0x15847fb8ff10602 0x12e44904df78aa2 0x17442c988f30bae) (w 0x3dc41e9890e9d6f 0xf4c25c890487a7 0x164c47985d71cea 0x12e47c443d38ba2)))) (q (q (q (w 0x3b262b283d29d8b 0x37da1e9c4e507a5 0x18cc4f64df78962 0x3fdc1808f991eea) (w 0x39d466985d50b32 0x15922a8c5510ac2 0xf4c2728e751bee 0x15442cc8ff08acb)) (q (w 0xf4e1e985650baa 0x403c2cc8e6b1d91 0x3ada2a8c3d30aba 0xf4e1e985511d86) (w 0x360468783630bdd 0x333400843d387a6 0x1f8408d81530832 0x3ac47618243118e))) (q (q (w 0x2cbc63982510496 0xf4c15283ad052e 0x15463508a368237 0x46e08d856115a9) (w 0x1f140798acf0e65 0x333c1608305103a 0xefc00988570642 0x47409a883115a2)) (q (w 0x334c08d81591712 0xd045978eb11cea 0xa941d68371075e 0xa946398e0507a6) (w 0x164c6ee411b87a6 0xf4c08d86388abb 0xf4e3508b148237 0x8f208dcc610235))))) (q (q (q (q (w 0x37847324561854a 0x46e2ae811b18a6 0x145428c852b0b71 0x19e42088a708a57) (w 0x224403e89228abb 0x222c098885c8acb 0x31b231cc07d00ee 0x18e446888970262)) (q (w 0x18e60af81591712 0x29b233cc3671471 0x1647b147338712 0xd2c60748c79eba) (w 0x2504011893e946f 0x29c6041815494db 0x85c430829713b9 0xb4463b48618496))) (q (q (w 0x256a607c3ad162b 0x84412087af00ea 0x1d41054c539f6e 0x8c08189908417) (w 0x270c4b98ff498db 0x2cf2667c08107be 0x1b8c57884371786 0x40c3984b3d8816)) (q (w 0x39543b54731924e 0x413a361c6c30bf2 0x40ec1f7476b8ca2 0x385c6ec85189a1f) (w 0x376626b86e70282 0x373e6e783f70851 0xb0407680f51755 0x37760768f4e9757)))) (q (q (q (w 0x14546f284950365 0x1bc631386f09bc3 0x1ad433984190a39 0x37de36f87490e96) (w 0x314272ac6df16b9 0x166c2ea4c518ab6 0x35de1ba8d769cd7 0x1ef250ac3211429)) (q (w 0x387e16087b71c3e 0x13e275bcde30461 0x11a42e84ec98abe 0x3ba62a785d09dc7) (w 0x4ec57a4ef78b26 0xea456683ae95eb 0xeb466d83a89df3 0x16647424cdb8e96))) (q (q (w 0x3c962c98e849e23 0x316e34a869318b5 0xf0279bc11109f9 0x145c74281351682) (w 0x2d0635c86a50d5a 0x20b262dcc5b0e3d 0x2e327a4c133027a 0x1a745dd4b8d8226)) (q (w 0x1a5e3b382e70d2e 0x1d9e4a782c109a9 0x27625d0c34d1741 0x3d3e0118bbb8a82) (w 0x297441c8a5909cd 0x19e0338b0a94b3 0x2c12585c41115bd 0x2c16125826704e2)))))) (q (q (q (q (q (w 0x2f527afc6fb13ad 0x123c0604bd58402 0x194c2f940c18196 0x3dc615483569ed3) (w 0x3dce088802b02bd 0x1eaa7bac5a71de9 0x5627bcc20107f2 0x3dcc7fe815d09d6)) (q (w 0x160c2508be089d7 0x37ae26b8dea8b07 0x3dce7aa82d104ad 0x23ba7c5c6ef1ebd) (w 0x2a5c4118b191c3a 0x267401981010f9e 0x1f3c0ac48ef9ebe 0x23bc26b84fd006e))) (q (q (w 0x40ea477c99d0d9e 0x257428c85230922 0x14527cbc6e309ae 0x2a7ccc493092e) (w 0x1bb27cec5690aae 0x5044a74faf8faa 0x10446104fb58646 0x3ed47d74c218dc6)) (q (w 0x218c4024faf9236 0x253c53783231396 0x330c3ed8d9f0786 0x7d416b86d3152e) (w 0x246c4e084d7039a 0x26747af88ef1f5e 0xcc01581568fb7 0x3d7c4778faf0fb6)))) (q (q (q (w 0x397467486ea8fb7 0x341a402c0370f9e 0x135c3718519082a 0x2a5c58184d49a0f) (w 0x14641f9860f03f2 0x201407384d70dce 0x20dc57b899d0fb6 0x7344e585db0bda)) (q (w 0x3d7c47789c10786 0x1f6c54b88048bdb 0x1d9a581cf5f11de 0x7344e585ed0bb6) (w 0x201407383c31382 0x2c0c7af88ef0fb6 0x201401b8d071e4e 0x26747af88ef0fb6))) (q (q (w 0x40470e88228bdb 0x2c0c190894f157a 0x23bc3ed8805006e 0x17b62f6899d1ebe) (w 0x17b23b3c5db09a9 0x34aa2f6c0370f9e 0x208c534852301ae 0xac024823913a6)) (q (w 0x10dc21e84ad096e 0x1b8c579840b0f6a 0x17b43768ce91e4e 0x26747af88ef0fb6) (w 0x20162ad8ad48f9f 0x23be1908cc3126d 0x5042dbc5b702b1 0x17b43e788ef129e))))) (q (q (q (q (w 0x17b67af899d0fb6 0x5fa3e7c5df12ad 0x7b4822417f8a52 0x32023edcf010faa) (w 0xcfc37548ef868a 0x274e0198e7a9383 0x5422dbcb2d0b6d 0x79c0ac8b89020e)) (q (w 0xc8449b8a971e1a 0x13ac4e985b705f6 0x3e2c2f68f5f133a 0x253c3ed86ea820f) (w 0x246c7348323126e 0x13ae7af81070dde 0x1baa2dbcc3518ed 0x253c5968cc10faa))) (q (q (w 0x3e2c7348323126e 0x3d7c083891b09d6 0x13ae0ea8766820f 0x1b243b58fe71ed9) (w 0x1d9e2c98ef48bdb 0x3cda3edc40b0fa5 0x204576491b87c2 0x2af62ab84fa952f)) (q (w 0x176c1b6820115f1 0xf3470f4af98c4a 0x2be61608d5f15f2 0x1862581c10d1d91) (w 0x1b041144b2d9f26 0x1b062ce8e1a8453 0x57c27d802d19e5 0x33ce2af8b031712)))) (q (q (q (w 0x15d2683c65b1e79 0x368a695c445089e 0x101c0054da38b0a 0x11a47c44d7d9afa) (w 0x7da70ec5230916 0xa6405c4e698496 0x3cde19783a09d93 0x16642c98ad51f11)) (q (w 0x4fc09a88569e7b 0x3ebe14b82569f17 0x1742762c4af1d89 0x9d47d74f3d9e7a) (w 0x3ebe19786910d1e 0x1a1e34382ab0cf9 0x37027dac5851859 0x33127e3c5410996))) (q (q (w 0x2da42e04cc5871e 0x32027e9c54116d3 0x16bc1a94fd5858e 0x3f9e58a83a69fc7) (w 0x25d2343c6870d21 0x27824bac389029a 0xaac1ab4c419882 0x34127f8cba3147e)) (q (w 0x1c5a7b8cc4f1ee2 0xcee19d86bf0a62 0x224446482bd1e65 0xd046d181c3037e) (w 0x15045c88c751156 0x93c49b89551252 0x24b401189350dca 0x14c618d86eb0c52))))))) (q (q (q (q (q (q (w 0x1d1a38bc6ef0635 0x1c5a4aac38f0e22 0xc6c37485311026 0x3fde25b8e188a63) (w 0x17be1558cdd0bdd 0x1afa7fec2d501c9 0x35c06d85170a5a 0x3e5c07086be8a5b)) (q (w 0x14b427d84fd0a4e 0x177c37186cf09ae 0x2c2e3718b0a8a5b 0x40ec7cbc6531ed9) (w 0x14b45858f89201f 0x23fc3aa902d10ae 0x248c20d86330bbe 0x387421b47558d9e))) (q (q (w 0x1452808c7b50816 0x387403c806f1f82 0x114a7e0c437087a 0x12dc7c488cd0222) (w 0x2d47e0840d1dc2 0x23fc73683df1dca 0x2d4808892d0c52 0x366205ac75507be)) (q (w 0x3b2c7c547558102 0x1ed453787551c3a 0x2d467a8f6f1cb2 0x2429640b589ae) (w 0x14d401984fe8a5b 0x191432a8b8503e2 0x369c7b685f9126a 0x177c2fe86cf0bc2)))) (q (q (q (w 0x374c76784188eab 0x534373851c9cdb 0x3b2624d8ec89d9f 0x10d41f7c6cf07dd) (w 0x3b8627c84fb08ce 0x337a772c11b0e61 0x1bac20d8cf50dc6 0x1cc42468489095a)) (q (w 0x102c0f48f6e99bf 0x3f0628b85131f16 0x3dbc11086511549 0x9146188fc10dc6) (w 0x23fc15c8081189a 0x1cc437486ef1026 0x27fe37389fe954b 0x14943988e1d154a))) (q (q (w 0x1bac66f84691f12 0x19442f688fe954b 0x248c20d8cf50c66 0x11a43758aa50bdb) (w 0x23fa552ccdf1ae6 0x106c67a86331a06 0x20467c4c319246 0x93a66fcf6f1cb2)) (q (w 0xf8c7fa4cf98dc2 0x23fc04088ed000e 0x337c67c892d0c52 0x30c670e8c3113fe) (w 0x279401080411b0d 0x27d427484e70a0e 0x1704413882514ba 0x249a66fc4cb0b0a))))) (q (q (q (q (w 0x30c449b8cdf13fe 0x24a470e8535093e 0xb5412b49ff8302 0x215c7c880fd01ca) (w 0x2b447f8f4507da 0x248c2638cf50c66 0x14a40da81b3052a 0x337c493813b1c3a)) (q (w 0x127c5bd88c90302 0x24744948535126a 0x15bc227852513fe 0x2a942b9892508d2) (w 0x29fc2618de08367 0x249c464813b0366 0x14d424f8cdf16f6 0x14a449489351c3a))) (q (q (w 0x14944ff891d0302 0x2a942b984690ade 0x19fc3a241b3924a 0x3dbc31488ff1ff2) (w 0x374c7c5840b125a 0x106a4ffc6df0a2e 0x149470e89ff1972 0x2a94234856f0a4e)) (q (w 0x105a292c1b3126e 0x33d42b7cf5d118e 0x3e0c47f49ff8836 0x24dc29289270a62) (w 0x249455285730366 0xcbc7c8836e8367 0xae41d78e71075a 0x18cc762855311fe)))) (q (q (q (w 0x2a94234892319ea 0x6ce0d984bf0366 0x14960d9854f1d89 0x23240b58383036d) (w 0x24dc1098b7b10ae 0x3d742dd8e13123a 0x1234244848f19fe 0x14d424f8f890aea)) (q (w 0x2a9449a84691c3a 0x1b3c7c685251252 0x18cc47f902d0bbe 0x33d420d81b31246) (w 0xd041b887c0836f 0x27f451087230e7a 0x16142e08827104a 0x27fc26389370dfe))) (q (q (w 0x18cc47f81b7089e 0x11a429a849f1246 0x14944948aa5126a 0x6de0d980b5124e) (w 0x13f421e81011ac5 0x24da263c4d90102 0x57a298c8e5179a 0x13d604084c709ea)) (q (w 0x232436e8b7b126d 0x397407081310d7e 0x13d427984f11ace 0x247415c8081048a) (w 0x209429384d90a62 0x22ac44881c30b96 0x38649485350aae 0x9143088b2703ed)))))) (q (q (q (q (q (w 0xf8421a82b91656 0x130c4e1861d01c2 0x2d44938525036e 0x127c55289350366) (w 0x187407086a5098e 0x127c0db84c31386 0x249c2928aa5126a 0x24da070c1b3016a)) (q (w 0xf7c372824f0eaa 0x38447f8e591026 0x172c41389fd0dde 0x127c26188910386) (w 0x149449486e90a6a 0x155c45584d9036e 0x16421e40e18366 0x204263824f989a))) (q (q (w 0x18a447f86cf07be 0x6cc070892d1ede 0x12b47c440e1836e 0x38623481b701c2) (w 0x1baa0d9c6e312c5 0x3cbc7c540e181c2 0x122450389f2836f 0x19547b64435891a)) (q (w 0x386070831a891b 0x2bb2263cd511b99 0x204578843d1ace 0x1bec49987310816) (w 0x356a278ce590c3a 0x13c47b744f599ba 0x3e22278c6fb1266 0x1a4449d80e11bea)))) (q (q (q (w 0x19442f784f51fee 0x16b47c444f189e2 0x4ec0ae44f58b4e 0x1bec77289328a4b) (w 0x14c66be85148a4f 0x33ea2a9cd670879 0x40442b45ad80ee 0x24cc27886ea8c23)) (q (w 0x16ac72a44f18df6 0x31ac39e461d8ce6 0x1ce424284288eab 0x24aa39cc5890942) (w 0x24cc27889231c76 0xf420247c18df6 0x170201ec4290862 0x34f2218c5890942))) (q (q (w 0x1be464148e580e6 0x175407085d09277 0x27ce36f8d8e9387 0xc624ffc4151ca1) (w 0x29fe37382d3028e 0x2902552c2bd1e7d 0x44479c4a418222 0x24cc4098e9c979b)) (q (w 0xb46f588ff1246 0x5040a9807500ee 0x2d43754c319f16 0x148c2198d0e816b) (w 0x4044058deb1cf2 0x1464737804d10ae 0x1b1436c888d1482 0x30c426b80b51266))))) (q (q (q (w 0x5720dbc1b7016b 0x348a05ac1b7016a 0x155c80241b782ea 0x1b161ab83a48867) (w 0xaa468e8357032d 0x1cac14b8b5c832f 0x1b66365870b0e92 0x2dba385c2950171)) (q (w 0xfb2395c6ff0a8e 0x22ca018c03108e6 0x154a239c9230216 0x20722a9caf10816) (w 0xa22405c13d0266 0x3f5a134c32f04d2 0x17f4141428983f2 0x71e03d81c68507))) (w 0x2236372840f1ea5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456759799952352037430425803351889702669139972),(1,623995532539951397781544075397),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,419244492735331102007930362238493387800582),(17,16979255381),(18,124521868339641412000743429),(19,62871669684270893469147278),(24,116561655931021),(29,99135754491495030974504967),(30,6653437518339196800118881595760708),(34,130868802688602808906743815),(39,927845989125062799),(41,963883583378350223),(51,1040428282288414855),(52,7674750854955969683591),(71,9887945740058032709636),(80,5030582337589516297595148469174392),(83,389300641935207681905832873525591345864708),(90,118211795648564),(96,932341889620869256),(104,314474552378751811843661570103),(105,10404368998033204142103),(106,124824616379946375282081811),(108,761165517469425716),(112,121510062096436),(123,1918587496001439842308),(129,139102516093015),(131,139649050722388),(138,815244451958202516),(140,1031441424804364421),(141,16980386007),(150,25691666153878105062809606),(162,74961333834901890245099640),(164,100616656642183),(165,74357461301979076927676551),(180,7261835529744121302002566739337220),(185,9224371956933029240979),(191,995397782834733202),(193,6247232240250835160568904196268059),(203,8117364616987958976652),(211,66497967581804913314947220),(214,122607224676495),(217,1040453574143418566),(219,7932942222692631871635),(227,11342758033),(228,139102985756733),(229,8120606761),(231,8376949633909195151592244694401028),(232,2535603289261842429467073706270749),(235,13134536697924534214661),(238,837764648178663557),(254,3991983132392807325053001755931206494487461892),(261,1008899235062554720),(266,66498779337645890406162580),(274,140204713083111),(275,15099961385),(276,139104663568484),(279,140200551833772),(281,8412417925680925843484),(283,1148518521837527190),(292,37480611392548597035008028),(295,905331288583504007),(297,73753182891143742128226472),(298,15385134050510213890067),(299,12483674284),(301,114861087508177387602190381),(303,93091014604860055328292869),(308,12819341489),(311,1026941673467609245),(315,1067474069576982676),(318,3910970979345800421392),(321,59485508650031222213458178638443257922),(324,1108012517093662759),(326,67),(329,419245490366227132103114929496340761387014),(333,12148007057),(337,139104999874717),(339,11745435812),(342,936844940431990924),(344,139102516404381),(349,114360551874702),(353,11363757331797856657444),(364,257519336601526065335468851208),(375,103366241058964),(380,16980025492),(384,981897982156275784),(390,1040435979809628319),(391,12282282143),(392,1040432131183132807),(393,104465886920854),(397,12080578612),(406,126035017979635242799349786),(408,572004985190408223),(413,628949711360505988119847649435),(414,314474552673922235021151223861),(415,9371981927318366920809),(419,1711436584052023325),(423,5152346095370369300684856124219412),(424,32947139568993738032529436),(425,1148553159809163421),(427,12685000861),(428,1144019320927789214),(429,139100905971886),(430,1139544860908830877),(437,32644797613768524266119209),(438,13134545706772720951337),(447,38085074311364760144543774),(450,1139540463600509104),(457,1040432130780553366),(459,9408947485157673500831),(460,5571340099208631459860),(463,12618144956902162350131),(472,80273342496835),(473,262470492295739760873408970758),(474,188022797295683),(475,1008928926440464542),(476,30226798351064124178899015),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(483,107599010100150317097787465),(489,134705074331846),(490,124825059254940277282226198),(491,6653432566578965862614287772098630),(502,954875284611965060),(503,9039863975001919627396),(504,564564738657337360201624387716),(511,262474421489161483201370275844),(512,17614360247762339142214889415664353284),(513,12027736547755672788998),(514,12027736550504854511622),(521,122060220784775),(523,963883583378350214),(524,1035941177416278150),(525,8486403092796035375156),(528,232759024547746369773009944598),(536,12987079838376689000521),(537,8080633258427125235852),(538,1148539965200277711),(545,15053020595190753755202),(547,112709740839044),(549,86321730224261),(550,113809252466820),(552,1540282755446136851),(553,120406322233476),(554,15100870713),(555,995412079304810661),(559,936859236700815505),(560,1639370194458026028),(562,9039760383413524357277),(569,900801843922632732),(572,16912449656),(574,232759024658453856363122958367),(579,128452427041132916653998094),(582,1099005318040944813),(590,1040449725315408017),(596,262470492148165809933201719312),(597,1013430876867518665),(611,7261870192367526728186649626689543),(618,2109620692288900960889202582781972),(624,110512529809572),(625,981902380739747986),(629,2109625644955752467121274060349460),(632,139101711269940),(634,8228216242956611608628),(636,120960574849172),(640,1130537661654278292),(650,122060220711062),(653,3547423),(656,129661795582611912733114394),(658,14429708424),(659,139103321882676),(661,628947897159989211547749826710),(662,8523427206779434082451),(664,8191336271656999526550),(669,12544348975607361216585),(671,421971238626495623837783361260723659489286),(680,139104798736604),(681,8523364146485690171526),(686,1148544913740849359),(688,788222854663798920),(690,810723254305456144),(694,9335169515514481582200),(695,9408879935014238273736),(697,1135030266232471708),(700,14429708436),(705,29319661214948090383171606),(710,1540300897656692758),(711,115465033918169381509677135),(726,116011966808201),(728,9371648620261259255829),(731,9003038032051542827176),(733,130857387475110),(739,14056855885013754445856),(743,9113790571682171748500),(745,123709957972125),(748,13135104156977221902372),(750,93997782959226897801060393),(756,139104597278894),(758,626461740474014395408354975796),(759,16980418737),(760,37782916796576829731733536),(763,129757741613220),(765,231981141728482844655400983932343267865469223761395716),(768,103367253227169749989515346),(769,118207433212039),(770,119860794826885),(772,29319919527918515348176916),(773,1040435979809628329),(774,140202833535135),(776,7859123705255805616180),(780,8449563658843757912233),(782,140204712845519),(796,81368692539408),(797,4612068857384486019092),(798,604183656060510382628976263300),(799,12987079838376689066064),(800,14295416979),(801,76170628670473785577144476),(806,1639370194458083372),(807,886396201694690895436865437737),(811,17114456223),(812,16980345005),(814,1099004218328096973),(815,110511455912069),(816,1135037413527748780),(819,38387896242220013063675951),(820,1648378493358686254),(821,9298167940976408625307),(828,139101040255135),(829,1148544910854815913),(830,1144045712428351662),(832,1040449725517078711),(835,1144044063160926414),(843,37782326446705681499455508),(847,1945622115810689074),(855,16980091057),(864,557138005042184775737797558404),(865,75264081897717705106325636),(866,104465417224349),(867,1116980128896811128),(874,129754184147025),(875,1139537711398125655),(876,9408979023552426246357),(877,1031424932129874068),(888,66527366291512),(890,38388007008281438160666684),(891,66527433236521),(892,1368199),(893,249),(894,792728653515522181),(897,1711436585125765173),(898,127007486189734),(900,123159597981865),(901,927846537203146886),(905,250093509754502660037707898900),(906,74357940935341591244529842),(907,12080054324),(914,114856734306271119425634364),(915,8121016421),(916,1022569605757958913582919131167),(917,38388006895683748143300637),(920,1139528365549494324),(921,968374537145278614),(924,7748692595648605558154338106941508),(927,63477573991950504935607605853692813374),(933,140203706269886),(934,7896021713497137275014),(936,3099179116718851145732),(937,3481897),(938,115465919361883271307444302),(939,1787965337157812228),(940,69520835587228885514117270),(941,1751958533056086060),(942,1823994134176776196),(943,1842008532686258180),(944,7748447747163028619411),(945,1769972931565568044),(946,15385147560759206117436),(947,1108009218089869462),(948,255044061059611542803102113814),(949,139103724937380),(950,3547445),(951,38386973855493776128655380),(952,14352044320389790793794),(953,9924825742699498405954),(954,3547409),(955,14499618272979467206722),(957,123709353959581),(958,140201625723056),(959,3350805),(960,12483698857),(962,3350811),(963,99135754568056224505733137),(964,3514653),(965,3547421),(966,3383583),(967,3514655),(968,118209782136967),(970,3318049),(971,3350817),(972,130857387319462),(973,100617126486151),(974,1008926177124515936),(977,8120999977),(978,309514329740872988338164072470),(979,3547433),(980,14942340130748496445506),(981,2109625640724585885447466298687510),(982,1783483730447679532),(983,100616656683143),(984,1819512527466643500),(985,1842030525603495980),(986,1040453574143418569),(988,371413446070785582392838266916),(989,1135037963283333292),(992,139103523209268),(993,12986944728738600427593),(995,3137847),(998,3547447),(999,1040457421293019302),(1000,140200014921878),(1001,123708548628676),(1002,9371972902526926135401),(1003,1108003718115508390),(1004,3252549),(1005,1040455223410761924),(1006,3006791),(1007,17114259625),(1008,954862087519248519),(1009,4650124619051694197767958150943807287530430470),(1011,140204712960188),(1015,3449161),(1016,3481929),(1018,139100369068205),(1019,1878068121400131634),(1020,14610298737421724516418),(1021,80273342496875),(1022,756685010740740136),(1023,1026900988382969956),(1024,93693817303195487094300710),(1026,15101239501),(1027,3449173),(1029,954863736451006548),(1031,1108007568553975958),(1033,1116992775226073129),(1035,127005875314824),(1037,900800198816596040),(1038,954843394345042004),(1039,567642167764620583013916529563527876517924),(1040,1134987379439861884),(1041,1143994578694602878),(1045,3514721),(1046,963850593599782998),(1048,819735405523927094),(1049,1035908187637710950),(1050,1008886589873487968),(1052,3416421),(1053,3449189),(1054,3481957),(1055,63140865368410444705342629295335899156),(1057,272377942209133270787797884966),(1059,3481959),(1061,2941239),(1063,269902968788186869195566759980),(1067,810728206269186100),(1070,657604719426961424),(1071,1860053722890649650),(1072,127005875363990),(1073,10067542025),(1074,139102919499976),(1075,8121016393),(1076,389300641935232441916208542080267184160785),(1077,127007486189744),(1078,117108055892104),(1080,1116992766971650089),(1081,1032473428561865710277509947433),(1085,16711606453),(1086,127008694149255),(1092,711654512695975969),(1094,1040455772226904199),(1098,1026930674324283433),(1102,815244450481340432),(1106,1103508914581086358),(1107,99515802632276),(1111,17114652877),(1112,419245489656327940694835022077740082954246),(1122,120960709206197),(1123,140203236565127),(1126,125908377215123),(1127,711649014467035166),(1137,140200350310545),(1138,7674638261116860506245),(1139,139102516814029),(1140,1148538315932745878),(1141,12483657887),(1142,631418637791035949547288297524),(1143,170158797070203461017491916287379673071620),(1144,968374537145360519),(1145,15101296847),(1146,1071983720276738231),(1147,628941247699005908417741242510),(1148,1013429776952918153),(1149,16980222109),(1150,77078356169943726322843768),(1153,12147892357),(1154,1117012568181407864),(1159,1026930677478531177),(1160,1035953269896061033),(1161,29319919527919614859411478),(1162,118211795378312),(1165,1098995421161267333),(1168,981901280825409620),(1176,117111478468741),(1180,1491011),(1181,1384583),(1188,118208171507848),(1193,1116993323036344440),(1194,1148553160883396783),(1195,1040455772025577638),(1196,1031424932129833108),(1197,8523220013704153186436),(1198,1040453574142902404),(1199,5030587289350263811487800436637816),(1200,1035953266741813289),(1201,1108007568553976006),(1202,1040435979809603750),(1203,38388007003766291043885087),(1204,8818579612809165349060),(1205,130857253478605),(1206,9408852910117267865652),(1208,1720444885033402430),(1209,13490380935),(1210,1108007568553730207),(1211,139103590695108),(1212,609136020865038153478327918729),(1216,1035953272043544681),(1219,38387195256937462955900969),(1227,29319919496391666742583325),(1234,981902380337037398),(1240,7748727289401961281181636551303190),(1245,107598198429891477224464425),(1248,1144040762612105337),(1249,123709957767220),(1250,124825428261900238379884582),(1255,135802303979684),(1256,1499317),(1257,11342749829),(1261,12618036868861838114889),(1262,1071983717189468310),(1263,74960116142588407275249749),(1264,1720444885033271358),(1265,14093884498192089145375),(1266,1540282755446382614),(1267,1720444882952609847),(1268,17114325164),(1269,124826276812127629019258942),(1270,66527433252917),(1271,108313439240333),(1272,14429888659),(1273,140202632470700),(1274,3383639),(1275,255044061059611549399232200712),(1276,3383607),(1277,14093884498192760234015),(1278,3416445),(1279,1040449725516660871),(1280,37783433354953239219109968),(1281,37783433354953239219109920),(1282,4686035998005518393373),(1283,140203706269907),(1284,1071983720276615343),(1285,13171245515396144726036),(1286,945879886450947030959788580886),(1287,62871669742819887648219278),(1288,1540282755446104086),(1289,1139540462862508180),(1290,11437526295343385714710),(1291,93694961032856553415680031),(1292,140204712829133),(1293,12544348973408069525524),(1294,140202162692255),(1295,140200350449823),(1296,3383679),(1297,9298064316948259307644),(1298,4686035996358868451388),(1299,38388006873161902319960095),(1300,2089141),(1301,1013428127551529110),(1302,135802303979668),(1303,9002970490153102114949),(1304,959382182841196677),(1305,1067452076055625780),(1306,1108012517094187174),(1307,93091900048575593386975273),(1308,12819202207),(1309,92367097757749),(1310,120960574963893),(1311,1540255),(1312,1098995421160743045),(1313,1866130252360779871084523250941964),(1314,14020088513048594579485),(1315,274854729019115366590001463342),(1316,1148505326489878670),(1317,38388006895683748747452445),(1318,3137889),(1319,1724931989905735712),(1320,3468379745758919294996),(1321,3121461),(1322,215420307399721715249061290004),(1323,1148518521434792086),(1324,1032473428561973810413603160100),(1325,140202632208543),(1326,3416405),(1327,1117003218305491064),(1328,9408979022450766872749),(1329,12654903335411828523040),(1330,11363739315200122454036),(1331,29319919527919614859722784),(1332,9076838540038265970854),(1333,15827743316089871400992),(1334,1139528367697477686),(1335,1040449725517078678),(1336,60452489762361542775455876),(1337,1108009217821393055),(1338,115465033918161135642271766),(1339,240188780772708476631948460052),(1340,9003024534998502449353),(1341,1148557009576886460),(1342,609136020496080757307890385044),(1343,118209782268051),(1344,8486529217774857560160),(1345,954868135906754644),(1346,990909029768831124),(1347,1540265),(1348,15101296841),(1349,37782510954696409440813088),(1350,900801844728102964),(1351,819737051435286580),(1352,1116974629257904180),(1353,139103590645948),(1354,139104663568468),(1355,13490266276),(1356,7932955736241568268438),(1357,262470492037476332793191841836),(1358,140203773083820),(1359,1148555359436939483),(1360,16711983319),(1361,1108012517094449353),(1362,130857723240593),(1363,1031423832416747653),(1364,12752224425),(1365,968384434159108228),(1366,77078171598925696362324088),(1367,11275280424),(1368,2109625644956379683443027552411689),(1369,1107986125593690175),(1370,7822230220958086635652),(1371,17114202271),(1372,1108020212937572502),(1373,314474552489409757186391203893),(1374,9002997513400737833108),(1375,1040442026653720711),(1376,8120623157),(1377,86321730314376),(1378,1148518522240204950),(1379,76473007717332334281031812),(1380,1098981675453816980),(1381,112713432350856),(1382,105015844151461),(1383,3416373),(1384,1116972980930379896),(1385,139102986592444),(1386,15101296845),(1387,13134568225872583925796),(1388,9150296695277598728215),(1389,210474592166826171374978236436),(1390,1391662868097286164),(1391,1108012517295775942),(1392,29319845709414273399390228),(1393,8523301086195570884740),(1394,855784546259771542),(1395,1108016912255041711),(1396,128150748948012475185659933),(1397,3514709),(1398,11342741640),(1399,125906229469320),(1400,127008023060627),(1401,1040449725718405270),(1402,123709488152735),(1403,3383655),(1404,2089338275129536722866165940396073),(1405,1720444883154198590),(1406,116010759012502),(1407,7010478902823754031246),(1408,139104194699440),(1409,123709353918621),(1410,139653413183653),(1411,140202833739935),(1412,9371806280889343991966),(1413,127008962699471),(1414,1144045712428294318),(1415,123709018398917),(1416,99517413531784),(1417,1556649),(1418,12282388657),(1419,15237582613719651172374),(1420,1144014369366941749),(1421,9076838540036319666348),(1422,12147990664),(1423,118207634505758),(1424,703187724824897537175839735820),(1425,968374537145335958),(1426,130853696282789),(1427,130853494923400),(1428,9297978755151536250903),(1429,11342758024),(1430,1031440876323643561),(1431,16979984541),(1432,3121509),(1433,1391681012522254396),(1434,14020097521897922011165),(1435,959379434061930644),(1436,110510986133649),(1437,13490110609),(1438,8523364151436378710183),(1439,1711489362825265212),(1440,1031449124137525461),(1441,3121463),(1442,12617900199),(1443,10537205893),(1444,37782510954692559136620573),(1445,9003042553245503996105),(1446,628941247698974383220349649038),(1447,1040457422299799716),(1448,309521885637763895933809229853),(1449,841892317396752661897848201236),(1450,3449175),(1451,4686035992510107934751),(1452,257520848090887012944982867976),(1453,257520848090832965900962103304),(1455,314473645684251975838515740710),(1456,32039670540121858879045636),(1457,136354475081824),(1458,1107986125795221654),(1459,1878069772278267964),(1460,37783433305411993916276796),(1461,37783433305410893599178784),(1462,11363464596172743024676),(1464,1040435979809603719),(1465,9335183040058936975532),(1466,1139531116677685405),(1467,11437260579666835972134),(1468,38387896215219308503482400),(1469,38388006895682650443800607),(1470,3514711),(1471,110513066713257),(1472,14295474326),(1473,1134994527406293116),(1474,1711437685778645084),(1475,12544222866021097578525),(1476,1212551),(1477,314474552489270129104798400543),(1478,117110606307506),(1479,107598124629397786098835497),(1480,1499293),(1481,140203236311206),(1482,12752126013),(1483,2576128490155799620174094440783916),(1484,37783433305411993916112928),(1485,1135037963283595468),(1486,38386973855493775927328800),(1487,9408879935012627415209),(1488,37782068178775651660480541),(1489,11812462749),(1490,12544240884268099321929),(1491,1585381974309830688),(1492,309521885785499995704404811836),(1493,421964425907086625676212372463219894296582),(1494,1098981675453816996),(1495,604184562976222496840935071894),(1496,12282355871),(1497,1040433780048076967),(1498,1711498158918287452),(1499,9003042535651304448173),(1500,4612068855185597153309),(1501,9372080965826292457557),(1502,37783433354950489835978772),(1503,12685058222),(1504,1711436584052219964),(1505,1108003719927357575),(1506,990895282651799685),(1507,12617875615),(1508,1720444882952634419),(1509,135252212441139),(1510,120960574365829),(1511,983027757818548728225922801668),(1512,12618144956902162473030),(1513,6715317457704702353462),(1514,93695551301644764466978838),(1515,1031448573777313925),(1516,38388006873161902185701407),(1517,732891031327367257607480066056),(1518,8117526762517597233299),(1519,12544348966810663952413),(1520,29319919505397767626555414),(1521,8523242539399743979665),(1522,1099004218327867565),(1523,959367336615452819),(1524,314467903544966805623409025044),(1525,62871559093882842879688869),(1526,74357424264358147099336872),(1527,9371981930072179581093),(1528,139102651064477),(1529,8117553784115361456276),(1530,1144031963700273247),(1531,139103322054813),(1532,314470321470415540720478142508),(1533,7010550965365929853073),(1534,13490266260),(1535,130855776870576),(1536,15101313169),(1537,1098996520874180756),(1538,9408979024645091754056),(1539,15973589168),(1540,113260906135695),(1541,1026918033095172228),(1542,13208364209916567396390),(1543,12752183475),(1544,12752167057),(1545,12544348967910376710164),(1546,17114300561),(1547,140203572125872),(1548,12618009843415648755743),(1549,2150128559605231334346751075393563),(1550,1013420430366113928),(1551,16711868597),(1552,1040455223410835663),(1553,1040455223679312073),(1554,1035937876733272169),(1555,140200551817364),(1556,1148555359034204343),(1557,1031448572972146821),(1558,3468402264857574031380),(1559,103915996954748),(1561,1040435979809628310),(1562,9003038032051945513128),(1563,1107994922022486151),(1564,82473305383047),(1565,11437445230550093045801),(1566,1139534415213011092),(1567,314466089897982970494527447060),(1568,314474552378729280099683065878),(1569,17114833127),(1570,134152566751365),(1571,963870386419851397),(1572,1556655),(1573,28413151353713248545513494),(1574,13490266278),(1575,12282364061),(1576,123709353992393),(1577,127005875314852),(1578,74357940935336641697374386),(1579,37783433354946641343717405),(1580,14429905044),(1581,940872212773717115899065573449),(1582,15101313231),(1583,123709488234655),(1584,15101255887),(1585,123709018448029),(1586,123709756727453),(1587,3166850113202627106908418604445470220431294481),(1588,13490167941),(1590,1139533859148005463),(1591,1022576860345925811727336153143),(1592,1228933),(1593,1433767),(1594,1540279),(1595,1523889),(1596,314474552489409743442361442333),(1597,125906632220841),(1598,38388006945224996063715360),(1599,75564874335441879278280861),(1600,2150098843603716459575852614696964),(1602,103366240837765),(1603,1135011022027219100),(1604,8117414171977157157012),(1605,8121016361),(1606,8117414159882394960005),(1607,1035937873579024425),(1608,127008694263967),(1609,117112082825397),(1610,1482925),(1611,1035945576267300947),(1612,819750800968704151),(1613,139105000005820),(1614,8120770601),(1615,74357719596934550942761128),(1616,841874186793267153695102640210),(1617,140200014946454),(1618,1108012517093875847),(1619,1099008066954502308),(1620,140204243271857),(1621,15101296785),(1622,1031445275242733716),(1623,959377233696587923),(1624,1108020214481346758),(1625,9408911461310067622054),(1626,123708548628616),(1627,215426352508435134311181918215),(1628,140204511650014),(1629,124806717800596),(1630,792725353370058887),(1631,11812569247),(1632,125906363785349),(1633,118211795779765),(1634,140204511772847),(1635,9113547359708362563741),(1636,130856984846512),(1637,309521886043722871594081992733),(1638,1013430327111630998),(1639,8449572673190710665385),(1640,15839396015),(1641,2072759),(1642,1040457422433992870),(1643,113260906021007),(1644,1099004218328064201),(1645,140204578685118),(1646,16980091054),(1648,1026919679207571497),(1649,1098995421160833157),(1650,16577634437),(1651,125906229543069),(1652,9371972920119112179817),(1653,8412616104406569263134),(1654,8412616117600708796470),(1655,8412670170691841892436),(1656,122060220211335),(1657,1099002018432000148),(1658,8412616116501197168692),(1659,9298185943824139755625),(1660,17114652855),(1662,824257697989820468),(1664,1035951067718484041),(1666,12617965713),(1667,112713432170669),(1668,86321730297989),(1669,860283745827127432),(1670,9150598493085333971064),(1672,959376683940782227),(1673,945862965953724135466091339807),(1674,7221379674952900441184299689615428),(1675,1032498818955718821412696924228),(1676,1148557009710989502),(1677,2576128491667288936085707345477676),(1678,12483698833),(1679,12617908287),(1680,1108003720128938134),(1681,7932901679850289528979),(1682,127008761110703),(1683,38388006895683750760792096),(1684,118209782390943),(1685,1135030266232430748),(1686,15089819494550180372486),(1687,77078171589914098054824056),(1688,108202698242201285109932073),(1689,1116979029250982008),(1690,1148536116574019785),(1691,8486529194685113376822),(1692,12685058225),(1693,9150589481488032718968),(1695,93694961005834405560000519),(1696,1148536114761842847),(1697,115758115495227372037423126),(1698,968387732626989206),(1699,1711436584052031547),(1700,74961555258889419034435704),(1701,140200014823574),(1702,1148557009576493229),(1703,9371954918371362455710),(1705,262463237744553761983627837444),(1706,1116985626119446648),(1707,140203236393136),(1708,13134568226422474448964),(1709,139103590490300),(1710,140203236507838),(1711,93091014622876103306788905),(1712,905332389907144840),(1714,99135754568059523376398344),(1715,108312969494662),(1716,1482911),(1717,9408965508355497320620),(1718,1040457421293019305),(1719,968378385771700374),(1720,100067436838928),(1722,139649856028688),(1723,1720444884026351671),(1724,623995532539951397781544075412),(1725,932341890560434316),(1726,981902929958609095),(1727,12752224429),(1728,16980025520),(1729,33551602663459632861003820),(1730,2150158272886700134584118252052486),(1732,968389382095954055),(1733,77078171553884201188122744),(1734,32947139744644019507281964),(1735,140204243140780),(1736,1724207860541797270422108516810757),(1737,11812585629),(1738,66525352861737),(1739,12987449133546267705376),(1740,1040449725382860936),(1741,1117012568382709880),(1742,9261364528668149719208),(1743,73752887671172173986431108),(1744,122060220588179),(1745,38388006895682650913603616),(1746,38388006895682649101434911),(1747,9334935305786890158132),(1748,604183655986723406334272274580),(1749,122408425186410819356295234),(1750,1130537659036631188),(1751,9076798001593969721415),(1752,9297978721614351212598),(1753,954862632442249232),(1754,936861435924906117),(1755,8080520668436440973452),(1756,8412670171246765342852),(1757,74357461319984127709347974),(1758,114362699792517),(1759,8412670175095459225798),(1760,29319919527918515347783700),(1761,7674750867053080666247),(1762,118211661054084),(1763,38387896273767753061204000),(1764,1720444885033402462),(1765,38388006954232195318456352),(1767,886464203882927368394676707396),(1768,9150566960191495512184),(1769,140202431144134),(1770,1148553160413692102),(1771,122608969900183),(1772,8486470664937690030214),(1773,66527366520888),(1774,14647097636781151133702),(1775,626471413061271037147977580700),(1777,89767428043307229095829545),(1778,67102983763327300746215558),(1779,93091014604860055328464916),(1780,1035950524204638342),(1782,139105000005852),(1783,609136020496080754009288392838),(1784,12618036868861838041110),(1785,13490364549),(1787,631418941461494533986939224198),(1788,6198763614035793461288),(1789,71335072920924164893999236),(1790,140204712829085),(1791,13490184327),(1792,66797837569700770466988063),(1793,15827720793143261036564),(1794,96768366002309),(1795,17114652849),(1796,4612077878327971848221),(1797,14429520007),(1798,9408956492908697215096),(1799,1035941177416278153),(1800,609136020754357694537387278535),(1802,118211661512887),(1803,122060220833975),(1804,125908041703600),(1805,67103316016415098771914884),(1807,93393320049403090404974596),(1808,104466222629009),(1809,15200585535083281694728),(1810,129757473218736),(1811,115757857240823535854067743),(1812,12544240884268099248148),(1813,29319919527921814218211350),(1814,15101313225),(1815,1098999269653364869),(1816,11342684293),(1817,9002898420463094104198),(1818,74356280566225577106915463),(1819,8523427204029648134313),(1820,74357424264360896213958824),(1821,8121000009),(1822,29319845718422569682706454),(1823,29319845718422571293335581),(1824,990909029500035205),(1825,274853519318478454370626551814),(1826,1148544913740783817),(1827,1031427680908943508),(1828,1071983720075550921),(1829,93090424327065744601137181),(1830,1031423831812767891),(1831,9076811512392852299977),(1833,1139536614974202029),(1835,139104060407965),(1836,8412526037911579992116),(1837,1148516872367800350),(1838,110512261218452),(1839,1062963875161890992),(1840,14020088513049064284205),(1841,1031441426750709908),(1842,8302016736099391078601),(1843,8412724196295184293984),(1844,1026919682832375940),(1845,140202833797328),(1846,631423777459952433327421112520),(1847,1108003719927685270),(1849,302086991293749620346058063892),(1850,16980582615),(1851,92918800089233),(1852,1098995421161300116),(1853,11342610565),(1854,1148544913002610895),(1855,1121499673456427156),(1856,123708548612265),(1857,11812593807),(1858,1108007568553951367),(1859,1906700024235119248655621244010518),(1860,1013429776953188485),(1861,1035941177416278159),(1862,87420235096119),(1863,14093884496543895789647),(1864,96768366002311),(1865,13490110599),(1866,103365905580191),(1867,93091900341310668878880788),(1868,117108525678728),(1869,68916704772859189114495108),(1870,66525352886313),(1871,118211594469559),(1872,1040432131183288470),(1873,9335034403677772824780),(1874,140202632405182),(1875,1585381974309847132),(1876,15385134050509878386741),(1877,11363464596172743024660),(1878,66525352878121),(1879,15839396009),(1880,16980025513),(1881,118209647952019),(1882,66527433252905),(1883,172880724449120213336790605715457687453704),(1884,8120623145),(1885,12986944728737324982289),(1886,14647106643980540108804),(1887,1071986467646464175),(1888,125909182521477),(1889,16980386005),(1891,15827743311141397766173),(1892,131402243891334),(1893,120960574890117),(1894,936859236700815493),(1895,8191322758108935544991),(1896,6715317451105015078933),(1897,11275280437),(1898,1022421581635739802),(1899,11437661403332273954866),(1900,923334691171475592),(1901,1117016417411260536),(1902,15839387824),(1903,1031441426616492230),(1904,66498779337650835523969156),(1905,123709958004941),(1907,110510986133639),(1908,123709958086869),(1909,14295670920),(1910,114358941221000),(1911,14429905032),(1912,127005338443912),(1913,123708548612232),(1914,1108007568822427798),(1915,123709756727509),(1916,12617990309),(1917,117110136520868),(1918,13221675141),(1919,1107986124788383891),(1920,9371981909726180876393),(1921,38388006895679902000422967),(1922,963883583378350217),(1923,732891939054749636707565772808),(1924,14295728309),(1925,8412535045110834733110),(1926,117111478722729),(1927,124807321936022),(1928,9076811512392852299911),(1929,815248301188522150),(1930,874024055631680178739441246263),(1931,13355778183),(1932,73752924623208216073109653),(1933,15237506058024618049574),(1934,14093884498193632993367),(1935,66527366127657),(1936,9408974511706863960236),(1937,1204360),(1938,9076811514592211124359),(1939,9371981942711529709673),(1940,74357424264358147099312296),(1941,118210252169382),(1942,9113718510239037694120),(1943,14295302277),(1944,14295834757),(1945,12282364063),(1946,2109620680803662948188856632287240),(1947,9371806280889344049310),(1949,8707894637619850805385),(1950,1013430876867297332),(1952,99135754491495030974652433),(1953,1022569908321486752808014635049),(1955,936859235224002702),(1956,963870935705747542),(1957,117108055801989),(1958,954875284611965065),(1959,9371513496330056687701),(1960,140204511649982),(1961,9076838540037124972679),(1962,1107986125593870486),(1963,12617965727),(1964,1212439),(1965,119688342168844044039979074),(1966,140203236565190),(1967,17046683768),(1968,140204712902839),(1969,140203236565158),(1970,140204511576247),(1971,9297839136966555172918),(1972,1099004218328064196),(1973,127005875339411),(1974,1099008066954502340),(1975,8486529193585601749044),(1976,12282208401),(1977,1107986125325435030),(1978,1108005919286091926),(1979,1135026966690889852),(1980,2109625640724696565911908556021782),(1981,995412079304810628),(1982,140200551882933),(1983,140204713099453),(1984,17114202269),(1985,17114144925),(1986,140203236130925),(1987,851280947035054247),(1988,981897982156111924),(1990,1099004218327802025),(1991,9408699764088087806004),(1992,125907236135081),(1993,125906766438569),(1994,64080595611985658938466468),(1995,1099005318041018564),(1996,131406069620886),(1997,12282306717),(1998,995412629462950021),(1999,905320291856646280),(2000,15101141161),(2001,13134550211474074664996),(2002,8117414155483945795731),(2003,6494042131301458346120),(2004,1008892638194090080),(2005,1031427681043259561),(2006,1135000024628928636),(2007,114362028630192),(2008,1010191111469124477347149619227),(2009,9408965512753544028359),(2010,38386973855493776128262164),(2011,127005875314835),(2012,12819292332),(2013,69823362217059868673933481),(2014,124809201172684),(2015,5071067921682612971941755547238550),(2017,139103456428220),(2018,12617851039),(2019,37782510954693660795731988),(2020,8302039248048468779060),(2021,93091309770781282659614765),(2022,1116980128896712758),(2023,810735354235617332),(2024,9372022476213258363054),(2025,37783433305411993446514748),(2026,2150098842696874520912291057254404),(2028,140204712779959),(2029,12080447540),(2030,11812511903),(2031,7416401851884957122612),(2032,14093884496541143916583),(2033,1148553159339401373),(2034,9150657026134043983974),(2035,104466222604467),(2036,125907840344228),(2037,9408956494009484279928),(2038,8265145769249046364316),(2039,9076838540036319576233),(2040,1302685),(2041,12752224431),(2042,8486466154740724072582),(2043,125907840344240),(2045,135805055565988),(2046,7748474768760792842387),(2047,9076694401208206639236),(2048,11811676221),(2049,900820540922560584),(2051,1540314091997552725),(2052,9150661540731674001528),(2053,936850986806395020),(2054,8117526762517462917253),(2055,73752998423698609201070285),(2057,9150404802561591402519),(2058,9335169515514951745656),(2060,139100838863007),(2061,1040433780048076964),(2062,257522056684620191652565516308),(2063,1076464776828543126),(2065,1071986468653228208),(2066,76473819473160116897390712),(2067,232759024547746369773009969159),(2068,9224227824150015893661),(2069,837764099362381959),(2070,1040457422299537541),(2071,139104864895030),(2072,1026935627428962436),(2073,9150287688079015387221),(2074,16040460463),(2075,1022608294668062850242652594198),(2076,74961259836229473207877752),(2077,1031444175731146949),(2078,1540282755714834454),(2080,93696436745360302525505577),(2082,127005875339414),(2083,954863184681533493),(2084,136354475016248),(2086,93091014622876103441031209),(2088,232727055492779409290515403421915832835597604177027094),(2089,16979984551),(2092,93997782959210404992327709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b42fa82751759 0x2dbe36885df16bb 0x85c50482970639 0xcbc5644c318dca) (w 0x31ac0718c3298d7 0x30ca06ec6d101ba 0xcd419c8ac901ae 0x177c37280dd0d7e)) (q (w 0x95a06ec6d10596 0x1b442ef821716ba 0x35c18c433581ba 0x35e37283350596) (w 0x7b42fa827505ed 0x2b9c12b4b5d8da2 0xcd430b80d716ba 0xb2c2ef86e501ba))) (q (q (w 0x30ac78c8aa681af 0x315206ec6d103de 0x113c17b825709c6 0x17d420b8f190caa) (w 0x1b4400381ef1856 0x1cbc7bd85f285ef 0x30c41ad865116e6 0x223410d895700ae)) (q (w 0x394c36882cb0dca 0xeec2f943358bbe 0x177c06e83350ca2 0xcd606b86d10596) (w 0x2dbc4108fb916e1 0x177c16580dd01ae 0x16442a0839886b7 0x233c0f680e7175e)))) (q (q (q (w 0x20b41df8823106a 0x86c5d68ac9103a 0x3ffc692861b177e 0x37406b86d10dca) (w 0xcd41ad85df0596 0x3741c4830c81bb 0x86c17b83bc81bb 0x1b9430b86151412)) (q (w 0x19b406b82cb0bbe 0x3c6444683ba85ef 0x7b45ae85f9006a 0x35c36882cb0bbe) (w 0x86c61b8956861b 0xcd616585df0dca 0x1bac31987d31035 0xeec43d80dd15a2))) (q (q (w 0xcd44ad83bd0ffa 0x37666082f701ae 0x3a17bc6d117c9 0x1afc26c903b1ed2) (w 0x105c02b831d0672 0x95c36882cb0c26 0x3742ef8d2505ee 0xeea18ec66f0dca)) (q (w 0x2b4219ac5f917ae 0x1ff440d887b193a 0x86c19a81ef1ada 0x1b4406b831d0c36) (w 0xc7637280dd0bbe 0x86c1de81ef0669 0x1b442ef86170c2a 0xce637280dd01ae))))) (q (q (q (q (w 0xef42f9867f086d 0xc744468c2b07be 0x1b442ef80dd0672 0x359c66140dd81ae) (w 0x177c06e80d7066a 0x10547a9431d8da2 0x19bc00543358dca 0x1ff219cc3bb07d2)) (q (w 0x1a0440d4399993a 0xefc43d8ad10732 0x1c5419c85f903de 0x185410b830d04ae) (w 0xb2c372861b1ada 0xcd418e80d70da2 0x2c6a19cc5df01ba 0x17e41f4800b0e2a))) (q (q (w 0x1b9418683bd03de 0xc7406b86d10596 0xce420885df066a 0x2efc5db40d781ba) (w 0xc4206ec6d11f72 0x3cc31d430d827a 0x27f459f431d9772 0xe662658ba08673)) (q (w 0x269a1f4c6eb1265 0x1132271c9990046 0x2b3230ac1010222 0xc4c121863b85a2) (w 0x1afe62980811d42 0x1c56080811115a1 0x123636783df0919 0x1ff65a783df17d6)))) (q (q (q (w 0x21ee1de83bb0879 0xf644abc4b70881 0x1afe10886be92b7 0x40621a8c32906a1) (w 0x115c3b54a0986c6 0x30e222bc6511eda 0x106428c476b826e 0x23c647886e71d42)) (q (w 0x120432683cd0851 0x1d5a1e6c6370f52 0x2a6c1e684810076 0x143428384d109a6) (w 0x1eb468d88511b92 0x28844fa87b10f66 0x27841428dc88077 0x153c2ad8904879b))) (q (q (w 0x23e132808e8903 0x6da269c1411e91 0xe1c57241b785aa 0x77612681dc85ab) (w 0x2d2a1b5c31f06d5 0x53439948518d9e 0x2b2626e8f248e67 0x10d2566c6a31b39)) (q (w 0xe1c06e44358b56 0x2c6e18f904081bb 0x1e42134c2691f5d 0xd3418e4791827a) (w 0xd4631a8350863b 0x5a259fc6371b05 0xc7c79a41698582 0x2d7609c8be29697)))))) (q (q (q (q (q (w 0x160a57cc31f15f1 0xf2452c458387ea 0x13ae31284ea94b3 0x2f3a5b7c24b1f75) (w 0x18ac7bc43b5876a 0x29f67378a7c96e3 0x319a5b9c0f51b21 0xc7c0004ba1837a)) (q (w 0x1f8e56787e28003 0x2e25d5c28d1755 0x30e06580c30516 0xa2e4c586271391) (w 0x236646d862111b1 0x2eb64e48621137d 0xe047dc87811e25 0x3c9a1c0c2110c16))) (q (q (w 0x2ebe1c0838b01ba 0x33b25dbcfa108a9 0x33d4136832118a6 0x12bc5b78bbf04ae) (w 0xeb41d78269065e 0x11545db89810572 0x78c7ca8f909773 0x24f43138946979f)) (q (w 0x106c1908fb917c7 0x12e45e7825716de 0xebc134832f095e 0x2ee422a82b9075a) (w 0x3e845dc8455165a 0x1bac272850308aa 0x79c63d901a84d3 0x3e5a17bc5df05ee)))) (q (q (q (w 0x1c4454f4b2d87b6 0x38b42918a88953f 0x2f9631489c89773 0x1bba300c6011b91) (w 0x18bc48c426984d2 0x381c6ab4beb937e 0x299656e8a649857 0x2b7645986271179)) (q (w 0x30c64c586331231 0x30ce49e80d71245 0x18cc48080d711fd 0x1bac4c44c339866) (w 0x308c1ed8e64986f 0x24223edc7db1616 0x20c2484c9950c52 0x30e61de83bf1d3e))) (q (q (w 0x225a116c8010459 0x4fc41a48018386 0x177c5344c55826a 0x43c1774a698dc6) (w 0x6400b84d498cf 0x378c5b682311c3e 0x7542ed82c10402 0x153c2ad8300802f)) (q (w 0x16747718c5e8033 0x57402686c098d7 0x1b0609d8af518e2 0x2bd601181031329) (w 0x95a641c6e7128d 0x3c3c5728cc19f1a 0x1aec1688cc095cb 0xc5c1688ae49983))))) (q (q (q (q (w 0x33ee03e8eea99bf 0x12141318329167d 0x280c6d28b79050a 0x150437f85851b96) (w 0x165e2cb8ee899ff 0x340e2e884690ba9 0x3c1a687ce1107a5 0x1a647014d1b8c62)) (q (w 0x2c3e5878ef29a7b 0x8fa56dd01d15b5 0x1e060f38c7b0f02 0x210a1c0c3811759) (w 0x1e437e48438402 0x1bec13489d48dfb 0x337e3548cde98f7 0x2bbc6a8cac11269))) (q (q (w 0x2eb431489190102 0x275437589c90516 0x35b637789d49ac7 0x237c59485431c79) (w 0x30bc6c98fc51182 0xae467b80811de2 0xc8c49a891905ee 0x25346b18d6d0642)) (q (w 0x26d44ea86eb0996 0x39c36d4b2998f6 0x6fc49a8dc10702 0x237a1c0c543132e) (w 0x3e6c46083811e66 0x3b4c49a43818572 0x2fac31489c906b6 0x139459483811232)))) (q (q (q (w 0x27642c286eb0996 0xd6e63d89b513aa 0x35421c0ceb91299 0x2b044a646db8216) (w 0x84c0f38bac9653 0x3fc7d68821048a 0x2ca65948935021e 0x73407f8a651269)) (q (w 0x3a44702823f1042 0x1b6c46085431652 0x1bac63d89b50996 0xae44a680e713aa) (w 0x1e6c13382368db7 0xbec4108f670f5e 0x314c7fa828a84cf 0x99c0038033006a))) (q (q (w 0xb4c3e840359f5a 0x1b6c01a879b8266 0xd6c4ea86eb0a06 0x314c270828a806b) (w 0x99c7db8bac89c3 0x138627081e103c6 0xae436dc1e90489 0x4cc5d68fad04ce)) (q (w 0x99e27082370cf6 0x3e04270cc871689 0x2bbc15c80550442 0xa2c5d68081189a) (w 0x19544f4426784ce 0x19ee15c8c17173e 0x2754375835b04ce 0x2045938f208f5f))))))) (q (q (q (q (q (q (w 0x1ebc67b82b90cda 0xd6c4ea86eb04ce 0x3dda01ac03502b2 0x33e4457821d12aa) (w 0x3d8c722866d0dba 0x18a44e485df118e 0xd448c8beb1862 0x1bec4ea86eb06b6)) (q (w 0x99e20b8dba806b 0x288a1adc3d11c3d 0x16a43a443d180ee 0x108c2e145a98e22) (w 0x29744fa882717a2 0x2f423d7c5851006 0x139c20f842714c6 0x1ebe2c284cb0f5e))) (q (q (w 0x57a463c1331ecd 0xd44cd8d111f5a 0x255601a899b1e1a 0x288e52086bd1889) (w 0x24641918c310de5 0x26fa379c2cb129a 0x266c37981191c76 0x4664c58955006a)) (q (w 0x2762379c8c71299 0x1bcc1918a290662 0x246408c8b8311be 0x208208cc15912aa) (w 0x1bce6578df31712 0x266c379811908f1 0x398a08cc955006a 0x3ddc41084d90066)))) (q (q (q (w 0x110421e84ad081e 0xf7c5a788cd07a2 0xd44cd86cf165a 0x30c448c86291392) (w 0xe0448c43d197d6 0xf6c25b84368703 0x3ddc26e868088f3 0x102c585838108f2)) (q (w 0x18a44e483d11352 0xe0648c8beb1862 0xf4609f81351041 0x12b626c854f1479) (w 0x288c1e881191351 0x1b4c089815902be 0x1bce3698a228233 0xf42463c6a31b59))) (q (q (w 0xd44d481591cf6 0xeca46fc1191336 0x57248cc4cd099e 0x43c07f83d11f5a) (w 0x266c01a89a911be 0x246427443d18232 0xe0437548df89de 0x4fc749438187a2)) (q (w 0x24661658b2287a3 0x27524aac37b1419 0xd44d48381183e 0x298208cc1191336) (w 0x1a645d2438186ce 0x2c1a2a4c3c70a92 0x4340af49d9897e 0x288e2c283cc941b))))) (q (q (q (q (w 0x22ac2b283d11fbd 0x270a51ec923037e 0xc6a4b6c80512da 0x1a640eb431b8dd2) (w 0x29061fa8d6483af 0x3ca2530c3e709f1 0x1a8c3a24a6395ce 0x2b9e3538d0e94cb)) (q (w 0x36d2583c0791b69 0x10346be8857096e 0x145477a84df0b5a 0x1b3c65344b78a2e) (w 0x2c9e61986ea9647 0xc6c49982fb0fb6 0x1bb2594c9290446 0x215c4b98b2d9866))) (q (q (w 0x24cc67e81590202 0x2d3e22a82fb0636 0x24945a78f311659 0xbec594892704d2) (w 0x24cc494822308aa 0x39643764b298636 0x24cc49484551652 0x24ca594c2230636)) (q (w 0x14aa596c31b19c2 0x102c25b847909ea 0x2a8c59485bf0282 0x11e63728b2d0bbe) (w 0x15040e08cff1739 0xe2447b44b78996 0x2dc25b88c90272 0x249c49b85bf1122)))) (q (q (q (w 0xe4c1398b5c896f 0x3bb406480b90272 0x12dc26182bd00fa 0x17f45518d2508f2) (w 0x22344928b290dca 0x13c449a8b2d0bbe 0x88c17d8b2d164e 0x30ca23cc31b1266)) (q (w 0x1bac18d8933091a 0x24cc23c822305f6 0x24cc8228ce10636 0x384656448d8636) (w 0x24cc7ed8c330ffa 0x33f459681110636 0x11e411182fb091a 0x33f403a881681c3))) (q (q (w 0x33d223cc0e111fe 0x229475088611982 0x23fc7ed84790d7e 0x33e418d893301c2) (w 0x1474309874e81c3 0x2fbc74081f088f3 0x12367f483db1d82 0x1c7a25bc4a71e81)) (q (w 0x116e2a285c108b6 0x13d672e89310c21 0x18467658cfd1701 0x22ac30888671245) (w 0x14d42a08547124a 0x1cc449a80e1125a 0x184618d89330a06 0x24cc07088671259)))))) (q (q (q (q (q (w 0x2b0c42b46138636 0xae449d88e519fa 0x1594375862911fe 0x6fc44888ab0c26) (w 0x17042e2849f0382 0x24cc070892d0c22 0x24da2b2c5870636 0x132c0f4860111da)) (q (w 0x333c0408925048a 0x3dbc2818731126a 0x24b431488ff0572 0x171618d893301c2) (w 0x288443386eb1246 0x161c2b2882513ea 0xc6c49980e1125a 0x36948008b788acb))) (q (q (w 0x150449b86ff0b16 0x23fc49a82b90fbe 0x24b420d862909e2 0x249c05a892501c2) (w 0x184618d89330aca 0xc6c49981c10dd6 0x1bac51e86108c27 0x249c070892d10ce)) (q (w 0x184c18d89330aca 0xaf426180688acb 0x53466f873280d3 0x1b6a308c3890dce) (w 0x28842e2461380f2 0x151c391886f13ea 0x3efc1a083571156 0x1aac5728f8d02ea)))) (q (q (q (w 0x3c3c16a83170d42 0x184c42b82d30286 0xae430889270b0a 0x219c49183890dfe) (w 0x18a447f81491ede 0x24b466989350dd6 0x232418d893301c2 0x3fdc7c441438aca)) (q (w 0x24dc37086570b52 0x3dbc47f81430572 0x219c37589230c52 0x24b42b288c90712) (w 0x50e18d893301c2 0x18a447f8fa10835 0xc6c49980e1125a 0x50c494831b07d2))) (q (q (w 0x23fc40986ee81c3 0x50e18d893301c2 0xc2a0a4c9d31f9d 0x22043e68b551422) (w 0x27ec1bd83e9910e 0x7e408e81491192 0x20462684f5048a 0x38448e82b9157e)) (q (w 0x249c2c284f1126a 0x5260a18929016a 0x8841f083df1cd1 0x24ec62682451fea) (w 0x13d604080e10572 0x52605a81430292 0x24ac15c86131f9d 0x139c07385e702b2))))) (q (q (q (q (w 0x21bc4018b8509d2 0x232437584cb0a82 0x50c0a4892516ae 0x247449484f1126a) (w 0x159618d893301c2 0x16142b28c6f0ddd 0x24cc070891d0996 0x52449286ff0636)) (q (w 0x159627889351252 0x162c5bc81c11479 0x20429288c906f6 0x10740a180e1123a) (w 0x52449285410dfe 0x249c27889351252 0x2c4c0a141498aca 0x119c70c456586e2))) (q (q (w 0x16a615c8f91179e 0x127c25382bb1121 0x23241288b7b0172 0x24742d48a391fde) (w 0x524491892901c2 0x9462ef81431276 0x21fc2138b950ec9 0x2ad215dc9fb16f6)) (q (w 0x39dc1ab82450066 0x185c66b820d00f6 0x15ec33181b9036a 0x21bc51089e10e76) (w 0x4ec1d283410e46 0x1bfc12882bb1192 0x2d449289231252 0x38448e82b90aca)))) (q (q (q (w 0x177c58586e30286 0x5247ed8cf50836 0x3aba128c31b1266 0x28cc2f68da708ce) (w 0x18b43138251126a 0x50c18d89331fb6 0x94605a81491246 0x150449a86510f81)) (q (w 0x150c45589351cae 0x94429a89250a82 0x143205ac0b51252 0x9465aa86ef05fe) (w 0x291c34585371769 0x21d44408f1d0cc6 0x1bfc2c2837904a2 0x215c08e886c8577))) (q (q (w 0x2d54033807b0a1a 0x224415d89e11102 0x129c25184a10846 0x161448f892f093e) (w 0x33d481686270572 0x1cc449a8f03124a 0x38448e80b5124e 0x106c0a189231252)) (q (w 0x52418d89331fb6 0x40426d84fa80cf 0x24ec31f88570a6a 0x16144f088851056) (w 0x1b3c0a1841b205a 0x3c0c4928fdb19ea 0x24d449180e1123a 0x249c18d89330e62)))))))) (q (q (q (q (q (q (q (w 0x19c4948149016a 0x1d7c07d80248577 0x151c13082650ef2 0x1c845cb87710886) (w 0x27f4415845b0e46 0x24bc43f88851442 0x1bfc070891d123e 0x15143258a00804b)) (q (w 0x9478e8a47167e 0x1bfc2c2891f125e 0x38448e837906ea 0x134478a85c0804b) (w 0x215c06680250a6e 0x161474a893b0682 0x40b431382b90dfe 0x50c20d85df1f1a))) (q (q (w 0x3c0c4928cf50d9e 0xc6c4998731126a 0xdec46480671252 0xfd4070891d0576) (w 0x107c05a892707f6 0x5244918fdb084a 0x9618d89330dde 0xae474a8b6f06ad)) (q (w 0x151c52388ab08f6 0x18fc22d8f1d0a6e 0x94443a88291102 0xdec1bc88c9004a) (w 0x177c7c680670576 0x33d420d86270d9e 0x1bfc78189251fb6 0x249c3988585126a)))) (q (q (q (w 0x24bc0a48923016a 0x24a4070891d123e 0x960a1831b1266 0x24a42a38f831155) (w 0x24d401289370286 0xc6c49985030e62 0x24b47c28a0280cf 0x38f40df88670d2a)) (q (w 0x396c45581290b0e 0x38448e82b91f06 0x24d401289370286 0xc6c49985030e62) (w 0x50a05ac0671252 0x3ee01289371cb6 0x24943228c1709e9 0x6fc34a84cb1406))) (q (q (w 0xae47c188ab1c7a 0x24d401289370286 0xc6c49985030e62 0x4a405a892300ce) (w 0x3ec2c380e1123a 0x321c11040679252 0xae47c18b2b074e 0x24dc49686211f1e)) (q (w 0x38449d86eb004a 0x2d60a1831b1266 0x2d42a98e070489 0x50c27880811276) (w 0x19c4938025126e 0x33d433d841a80cf 0x24dc0a1831b1266 0x24cc3758067004a))))) (q (q (q (q (w 0xae46ab40258636 0x2d64b6802480cf 0x9a4493859b1385 0xc6c49980b5124a) (w 0x149c01240b5804a 0xe845b7841a81f7 0x23cc25c8fc91fb6 0x1c8c29a8f3d0bae)) (q (w 0xd0439e887f13fa 0x3e841d78371065e 0x1c5c22a82b91626 0x24dc49a857b0dfe) (w 0x38405a80fb1386 0x96012831b1266 0x3a2a05ac46709f1 0x11b405240e1892a))) (q (q (w 0x92c1548d0b0192 0xea469c83ac81f7 0x3ac42f785b68287 0x52636683631b02) (w 0x1eea128d0350f75 0xa5c1af82b91f26 0x5245438bbf075a 0x1bfc5a842a98572)) (q (w 0x1f343d3822c8577 0x167c62e422d83f6 0xeb44b48ca88637 0x921d0c38b0dc2) (w 0x2c4c22a441b9452 0x10960798e96883f 0x1b7433685df193d 0xeb458a8bec88db)))) (q (q (q (w 0x13d62ca85d089e3 0x92293cbbf0049 0x12fc61541498292 0x16de1b180248acb) (w 0x17165648f11001d 0x1c1c16383750659 0xcb62a1899a858f 0x65e1ab81971f4d)) (q (w 0xd5a2f3c55717e5 0xd5a0c6c18d17f6 0x16ac697438d871a 0x184609f89fe8bdb) (w 0x2daa164c2c91fa9 0x29741a68b870d2a 0x172e2a085cb104e 0x192e4d480351335))) (q (q (w 0xb046f3835b09d5 0x13ae2a084e886b7 0x40a235fc6ff0de9 0x3982366c6a90d46) (w 0x1a7a36dca3714a6 0x357c1bf871b045a 0x3d41838e1f0252 0xd6c2ee8ab10c92)) (q (w 0x8042ed862506d6 0xdfe16084cb03aa 0x3f1a34fc28f0441 0x3f4434446f58b0a) (w 0x1046a947078d22 0x2de41a58345050a 0x372c48980ed01ea 0x1bd45ce86ff1b46)))))) (q (q (q (q (q (w 0x1c5e2a084cb0b0a 0x1614489869516f1 0x16940b98aaa8e37 0x169477a41738e22) (w 0x152c59947318dbe 0x1096212874f869a 0x300a3b8c55b1509 0x39723bcc6d31c66)) (q (w 0x35e23e0c0ff026a 0x20457747fd8e62 0x1e067c387809027 0x20a60da84990361) (w 0x198212ac2c504a9 0x38943098b070dfa 0xb1625f8cd30572 0x35bc18984e11ee5))) (q (q (w 0x38e2270cfb90dce 0x102c6de46139fce 0x12ac4b185768dfb 0x2c34222844f0b32) (w 0xe8c13a868d0cfa 0x12fc6698fb9070e 0x1b9c27884ab8dce 0x1adc53148579722)) (q (w 0xe2c2cd8c290e96 0x215c30948618dce 0x12fc37e88610dce 0x12ac63a4857858a) (w 0xb145c8886110ae 0x341a162c4bf0dfa 0x1dc77944ab856a 0xa477943dd87ba)))) (q (q (q (w 0xf84005854f09f2 0x102620487d290af 0x10240038de91c59 0xf8476683e110ae) (w 0x2e442bb4409897e 0x334c25f8bb90bae 0x26ac134899c90af 0xf74204885690c3)) (q (w 0x9a449042c5858a 0xef43e94409934a 0x21b600780110776 0x223602580490625) (w 0x3b7c5cd866f1221 0x334c2ea84910dda 0x215c4368fa1097e 0x215e5db82c51772))) (q (q (w 0x334c5c884ab09c1 0x53c0a3844690db 0x9a44ca486d90da 0x4cc22348919346) (w 0x8dc33e48a5827a 0x2b8c16a8cc90956 0xe8211bc4450572 0x2a242de846f115e)) (q (w 0x112422284bf1c5a 0xad47b5821e85ab 0x2ec41d68313088e 0xb541c4823712e6) (w 0xb1442b886d114a 0x3394129863c846f 0x2fa129c6a10d5a 0x115445880a9053e))))) (q (q (q (q (w 0x40440d806b120e 0x5740ac805b01ce 0x21a408e812718e2 0x175c44b849f037a) (w 0x146c3b687751956 0x289c44385350a9a 0x23444c6859113c2 0x3ee41c4838b04b2)) (q (w 0x262c4c2895106e2 0x22cc4e8802519a6 0x2fe63a83411722 0x400c6eb8cb11c5d) (w 0x136412984f11ee6 0x174418086830d0a 0x31d464388f30bae 0x2c4c4e88cd31722))) (q (q (w 0x2252093c3ad056a 0x12443768c2511ea 0x6425785d5092e 0x107c5898907024e) (w 0x8dc4be8805017e 0x201477b83008033 0x8dc00c80bf98c2 0x9d425c86908033)) (q (w 0x1d9c2708301056a 0x2e440a08c6118ea 0x25ec134897d0dce 0x49e66982370032) (w 0xe2409c8d7f0725 0x94e1c583ac846f 0xaac63b83571911 0xb563c08faa858b)))) (q (q (q (w 0x87a1c9c37d1535 0x7ac63343a195e2 0x107e4e8802483d7 0x13862a085471169) (w 0x2a2a1d0c3a11871 0x1f5231ece3d037e 0x3c02341c0dd175e 0x1f5216acf2705aa)) (q (w 0x1a0c16a860b01ae 0xa6014844c85ab 0x267a305caf51345 0xe7c170468398da) (w 0x221c440876d16aa 0x307c012439f9e3a 0x1ab66718d9e8d0b 0x1e060ea8acf103d))) (q (q (w 0xd041b18da50231 0xe061c5838086c7 0x1c4e389869915b5 0x642395c1c30e55) (w 0x2d9c408417f82fe 0x1efc69e8b8e8fab 0x3cc57482e9107a 0x207e2a581d5069a)) (q (w 0x1eea42bc4bf161d 0x754389486d964a 0x16ea389c3c90c62 0x2cfa452c66f0822) (w 0x10409648ab850a 0x8c50d8034825b 0x19ae33581909163 0x1982464c20d1469))))))) (q (q (q (q (q (q (w 0x75426a466184ea 0x15f481e44d58582 0x2c7ce8a6091cb 0x4ac1fd850c91db) (w 0x14dc3808b6887f7 0xc0c01f8baa8e03 0xc2247ac2c1060a 0xbec49c83050592)) (q (w 0x8b469f82928593 0xbec49c87cd0eda 0x92116c1d50582 0xd2c47742938ef2) (w 0xb84184c2fb1272 0x1e1c52c87ec8ef3 0x23de09d8d4491df 0x2de247fcd150049))) (q (q (w 0x241e2c5837b037e 0x247660a8f7d1821 0x247e07680f50611 0x92490c4d91579) (w 0xd043b249239cfe 0x36f2492c5411a2e 0x2c1df49279d12 0x24ae1f98cb29253)) (q (w 0x38aa494c00f1251 0x99a29cc57d0a72 0x99e2ef8007205a 0x1f343b68779060d) (w 0x3f2c390457d8582 0x3ecc57347798696 0x1802496c6a307a6 0x139a300c9f51442)))) (q (q (q (w 0xd2273c4cb0a82 0x3fd2497c0231826 0xd84012493387c2 0x24de81884f6926b) (w 0x31fa49ccbf90e81 0xd861b082cd0706 0x371a1c1cf090049 0x2abc48b493b8d2a)) (q (w 0x361446f49178df6 0x25a60868b3692a3 0x924b6cc77143d 0x101c47b491d923a) (w 0xeb435783a892e7 0x10cc1b280a28d5f 0x1d1a051c4490bce 0x92219c6751d7e))) (q (q (w 0x1694736410b8216 0xb3c0124449889e 0x2696367900e859f 0x2bca4d4c4351cd5) (w 0x77c01249c3827e 0xbc6178802483bf 0x9217ac2f50049 0xd5401242f385e6)) (q (w 0xd7e1af802486ab 0x92089c1130049 0x3fc01242ef85de 0x43e087802481ff) (w 0x92369c6d30049 0x79401246d18da2 0xb2e165802483cb 0x921b7c2d706dd))))) (q (q (q (q (w 0x79c01242cd859a 0x7b60f6802483cf 0x7c20f7c1ef0049 0xb5c0fa41f185ae) (w 0x7de16b81f683eb 0x92175c2eb0049 0x2c7401242ed85da 0x274e588802493a3)) (q (w 0x92501cc950049 0x32140124a1b9946 0x28ce64980249453 0x9251eccc30049) (w 0x328401247f58fea 0x2986553802494a7 0x92531cc110049 0xb5c6434a859976))) (q (q (w 0x2a9e61a80249517 0x92557cd170049 0x3934012474d8e9a 0x2af66b78024956b) (w 0x9255fccaf0049 0x28c40124ac39a52 0x2b266d980249463 0x9256dcc270049)) (q (w 0x37cc012429b8536 0x2b96723802495c7 0x92573ce330049 0x229c0124ae99d66) (w 0x2bd677d8024914f 0x923b0c7610049 0x2314012495992b2 0x1c263848024918b)))) (q (q (q (w 0x924f8c9f10049 0xb5c3f049039206 0x2c1e78680248fc3 0x924e7c9cf0049) (w 0x36040124b0d96ca 0x9be1378024961f 0x92588cce70049 0x3ac40124aef95de)) (q (w 0xbe617c8024962b 0x9244ec89d0049 0x28b40124b1d9f26 0x45608a8024945b) (w 0x92563c2d7158d 0x2e3401246198c32 0x1b5e16b86d6964b 0x92593cf2d0049))) (q (q (w 0xb5c3614b299ad2 0x2b3656680248d87 0x9206ec0dd0049 0xbdc0124a099412) (w 0x35e06b802485ef 0x1232256c4ad0049 0x33ec01242d785ae 0x246648c8024891b)) (q (w 0x9208cc1190049 0x319c01248c7918e 0x1bce37980249657 0x920a1c1430049) (w 0xb5401242a98552 0x7ae0f5802485ab 0x923e0c7c10049 0x204c0124b2d96fe)))))) (q (q (q (q (q (w 0xd8e1b180249027 0x92492c9250049 0x1bec4cc402586c2 0x234c1988a8286c3) (w 0x6ac3854b33931e 0x269c4ef89d68357 0x277e1608e4a8e17 0x2d3e375862d024d)) (q (w 0x3e8458985a91f71 0x16a65a789a108aa 0x16a44a083210551 0x1ec22d4c6ef08aa) (w 0x1e0c097837306ee 0x2682002c0050eba 0x18b44d1890b1c6e 0x1bac20e86270c66))) (q (q (w 0x17da00cc5a90032 0x4be329869108ce 0x269a00cc019133d 0x6600c83778df6) (w 0x119e469802311a9 0x29520bdc52902f5 0x29c23c1c0f3069a 0x29448282ab1af6)) (q (w 0xccc0b5817704ae 0x1d8656886c70ec2 0x148e29184691209 0x171e2a385c71669) (w 0x20fa538ce412071 0x34d241fcd591662 0x370c6904b3189ae 0x4041de4b4f881a)))) (q (q (q (w 0x4042234b519d96 0x29e43508b4f1d96 0x135c25a83d90ee2 0x28ac666800e896b) (w 0x54c60e4771881a 0x17145a883bb1a42 0x40476584b509ae 0xeec09f877082a7)) (q (w 0x4040a986a109ee 0x54e25a84d71d96 0x171427c83e10775 0x135c0a984fb0d42) (w 0x37c29943e1896a 0xf8400885931dea 0x13ec35086a31c9e 0x54e26b84b502a6))) (q (q (w 0x28aa1f0cb430e45 0x156c2a78011026a 0x33c401444b582a6 0x1132014c4f30872) (w 0xf4c26b8029145e 0x54c2cc8413080e 0x10da014c4bf096a 0x3c00583bd0776)) (q (w 0x156c25a84bf0052 0x317a014c1530a9e 0x26c42864153897e 0xf4e51089f507aa) (w 0x1d12203ce9d12f5 0x12d636f87110b4a 0xd22adcf3b0a25 0x1ac417a40358046))))) (q (q (q (q (w 0xd3452245c58d42 0x4cc03d8df88d63 0x1d160ac815f1712 0x1824213842314a1) (w 0xd42a086eb0996 0x2174718888e8ee3 0x47409989130382 0x161c0ac8b890e8a)) (q (w 0x22a471b88ba8e8b 0x286c16a488f95ba 0x38f40df811d0f5e 0x161c37584cb132e) (w 0x223a16ac0350a82 0x39c16a85030e8a 0x132c2c385410ee2 0x18b4319841d006a))) (q (q (w 0x38dc4d742d58dd6 0x107416a890d135a 0x18b431982690a06 0x3f4a16ac6eb0c4e) (w 0x1bfc377842305ba 0xbdc4a78771067a 0x250c480867b0b0e 0x189c16a8ced17c6)) (q (w 0x107413486eb0c66 0x3cc1a742d5806a 0x33e401a834d0996 0x200c4fa89db138e) (w 0x2e4445f84cb17be 0x336c7b2434f806a 0x15ec2c889d70716 0x22fa1a7c41f069e)))) (q (q (q (w 0xd3c4a5426f84de 0x107c4a542d585aa 0x12ec04d900a869f 0x2e447889050106) (w 0x137c3b3815d1cde 0xb4c7aa824d0496 0x26e0a086e715a2 0x39c6998c3f117d)) (q (w 0x1b9c18b837102b2 0x66c04d89b30b16 0x2b4416987d113ae 0x275204dc41d0282) (w 0x1e4404d44bb99a6 0xd940bf81988137 0x94c4eb417f849a 0x26c0a08c708e8b))) (q (q (w 0x2b3c52e8b528137 0x252c04d89a68ee3 0x494183409b85aa 0x15dc47942d583fe) (w 0x39aa2bbc445089e 0x2b423d7c59b1dc6 0x5740af813f021e 0x180a447c9f11aaa)) (q (w 0x16a44cf460380da 0x1102454c4e50a82 0x19e451f46058c0a 0x73434b46798d5e) (w 0x240641e8fa291e3 0x38a22e5c1c30b95 0xb3477c490d94ba 0x26c61b886ae932f))))))))) (q (q (q (q (q (q (q (q (w 0x276e20d8ac106ed 0x242a50dc2cf05e5 0xddc37783230552 0x184a154c41f1282) (w 0x1f7c27846139552 0x13c61c586e119f2 0x13c627889db1281 0x25323efc10d1cc5)) (q (w 0x1102485c8ad069a 0x276e46685ad07be 0x24a2515c4690ae9 0x17cc21e846b0912) (w 0x136435c83df0d9e 0x276e4ed88cd0b5a 0x110421b806d0779 0x10f404086c2886f))) (q (q (w 0x23341de8ad10782 0x276c48d83df1466 0x3c5c21e44418d9e 0x11061ef844100da) (w 0x3b4c1ef806d049d 0xf7c4ed8a330882 0x15d40408ac6849f 0xef422983c1087a)) (q (w 0x10dc23484bf049e 0x28cc3ef88511236 0xf7c36788cd13b6 0x136c26c8928849f) (w 0x1c4466c879c87bf 0x15c71a44378d66 0x7e41008fe48883 0x15d64f4874689b3)))) (q (q (q (w 0x28844fa858514e9 0x147401c8dc48d87 0x17f428183f3080a 0x7bc59544058dc6) (w 0x1f7e704803483df 0xfe5bb803f1429 0x15cc018846f0cd5 0x19ae6ee88de8ae7)) (q (w 0xddc27280230b51 0x37c44d343778046 0x3b0c27148519312 0x2b0408d86fb119b) (w 0x1fd40898b329253 0x115450482f90752 0x46c1bb8b15161e 0x33ba1bbc9290b6e))) (q (q (w 0x25ec31989170c32 0x188c48088088feb 0x2dda480ce290792 0xde44fc8a211fc2) (w 0x276e78180349253 0x24fa504c16b1a45 0xcb44604a2f9b62 0x2f4c49f432d89c2)) (q (w 0x267401189aa9183 0x25345c2894e948b 0x17c60e185f094a3 0x25022b9c5730331) (w 0x29d64a1893f04d2 0x20a64148cd70361 0x15c6222844f0ae1 0x29e61bb8cd31281))))) (q (q (q (q (w 0x10b249dc93b1b81 0x350c39e40438086 0x31542068d209553 0x2afc51880290776) (w 0x28f4583824f164e 0x1b4c3564a3189ae 0xaa451884d70226 0xd540bd8ae89463)) (q (w 0x1b4c57383bb126a 0x44c2bc8a3d118a 0x23160898b8882f7 0x23140bd83eb1461) (w 0x245a518c2a9147a 0x43c0af4a3d848a 0x327437d89b2958f 0x82c03b891712fe))) (q (q (w 0x1d22004c009158e 0x26f2105c59b15b6 0xafc34d81d114c2 0x273400a83050592) (w 0x26f436885f88593 0xf84164469b8c62 0x1bfc1bd854b0d36 0x275c46e88bf1296)) (q (w 0x245c22a86851d3a 0x24d41a08a85005a 0x231c2e2820b1452 0x298448742c98056) (w 0x1f3418286ed057e 0x152c37f872310f2 0x2344459898d06f6 0x1a14164893d1312)))) (q (q (q (w 0x28a449a834108aa 0xac46385c50416 0x82c20389988417 0x57c08c8579023a) (w 0x115448b8c5902b2 0x1a1473d82f915c6 0x28c4154810f0012 0x245c17b87fe8013)) (q (w 0x189c319862d1066 0x2b44164c6eb0417 0x1ffa17bc9f10d0a 0x18a431788330fb6) (w 0x3e8448b84550dda 0x27c456882f71036 0x24d417742f78d0a 0xbdc4f8883485f3))) (q (q (w 0x26b2004c2a90012 0x18cc31689170c32 0x1a9435d82f285ef 0x25fc64e89b287c3) (w 0x3ab448b4407922e 0x26cc4bf815500d6 0x25fc17b86ea8b8b 0xbde34283d11366)) (q (w 0x864203806b0ac1 0x171417b852705d6 0x2af44a183d10d0a 0xae448b4219827e) (w 0x25fc10c8d00880f 0x86634289b307a2 0x222b0c1e7122d 0xbde1548a3105ee)))))) (q (q (q (q (q (w 0xa3c64e8e91122d 0x86417b85270746 0x1a144d983d112fe 0x8660048a310552) (w 0x23e42eb847519a1 0xaac1d742f78a4e 0x1a1c66a89bc8747 0x1a7452945c58c62)) (q (w 0x1e7c52e89f90606 0x73410082350f42 0x1b4466a82f1138e 0x2a9c4e78ab88c33) (w 0xb342e2861903e6 0x175c12b829d08ea 0x23e41d18a03075e 0x252c46e89d706f6))) (q (q (w 0x1a1400389991312 0x245c026805b0df2 0x166400782f708aa 0x33c42ce85930b36) (w 0x4fc0ae879100d6 0x46c1e881191712 0x225466a8c8e85ef 0x245c02686f90dda)) (q (w 0x4fc0ae806b08aa 0x2410c82f707a2 0x222a004c2a91462 0xbe210cc8a313f6) (w 0x3ad448b42f78216 0xb40bd83ec85f3 0x329465385f90ca6 0x323c36885df0dc6)))) (q (q (q (w 0xf046dd402d912a 0xe8e3718af10816 0x1b4407f82cf05e9 0x1b41d189111066) (w 0x245c314802d00ee 0xe8c4f88832805b 0xac48b862900da 0xcec57442f5805a)) (q (w 0x206c20d82cf09be 0x1b442ef86e3194a 0xac17a8895191e 0xbec17c8633005a) (w 0xb638c89170552 0xb3e319841f1279 0x251217ac9170dd6 0x251a17cc93d1c76))) (q (q (w 0x27c4418433b90ce 0xe821d1c06d00ee 0x50448c8abd070e 0xbd403b806d0746) (w 0x251a016c2a9005a 0x132437589ff0c52 0x103428a857b1b82 0x43c07f8a8f1872)) (q (w 0x7aa036c15b01ce 0x2b8c61c41eb86be 0x6fc0368135027e 0x245c45688cb0a8e) (w 0x107c75c852513a2 0xaa448b8009005a 0x1b675c8916805b 0x1bac3778323059d))))) (q (q (q (q (w 0x552016c02d122e 0x3ee455e42cf8282 0xe1e0a4811885eb 0x37455e402d805a) (w 0x44c462829281bb 0x7945558db88527 0x1f040408aed15de 0xb26164881a8743)) (q (w 0x22ca0f2c1e515d9 0x33ac48382338466 0x1bfc67683551d2a 0x260467488171766) (w 0x274c122824303ce 0xae420d84e10dd6 0xb438482a90742 0x1ffa1d1c0090b7e))) (q (q (w 0x4fc40d83ed9c76 0x24d45728155026a 0xe840f283a30216 0xb400485bf0e12) (w 0x26020f2c3870552 0xcdc1d1c6eb1fde 0xbbc1f083a503be 0x1c241d082b9145a)) (q (w 0x3fc55a8ae90b7e 0x33ac1b18ce8866f 0x1c241d083370dd6 0xd8e07f8ab50b7e) (w 0xb221d1c1df0745 0x1ac38483a106c6 0xaa401681e500ea 0xd8e00485bf0836)))) (q (q (q (w 0x227208ac10b0229 0x1eca22ac62d094e 0x110c0c48d770116 0x26144598897148e) (w 0x15fc3c58a2108aa 0x116443c886f08fe 0x3ef43918b6b1732 0x2ecc46488a50dfe)) (q (w 0x260467485fd0dc6 0x149c375827b19da 0x5840bb834106be 0x2ba455a81b7066e) (w 0x1ec38483a1051a 0x45456181190b7e 0x106c1b182c901fe 0x242df87090742))) (q (q (w 0x79403a806b0552 0x70c44e4177805a 0x200445941899176 0x3fc55a81891c76) (w 0x1c241d081150592 0x1ec03a806b0b7e 0x28b41f083a2822b 0x2ad449a82f702e2)) (q (w 0xb2444480ff15d2 0x1c241d08177022a 0x1ec03a806b0b7e 0xaa4004802d03ca) (w 0x1fd437541158292 0xcb42a0893502ef 0xe8408a81490232 0x16fc01687090552))))))) (q (q (q (q (q (q (w 0x150c459402d8012 0x241c1a7411592f6 0x1a1444741898a86 0x34c20dbc02d0552) (w 0x265c58841e59096 0x50406e433785ee 0x28fc0c488dc81bb 0xa4c4cc8337117e)) (q (w 0x27c456843378dfe 0x3fc50d436387a2 0x52419b81188743 0x26f44eb80090552) (w 0x23140bd4337805a 0x3724331868a82f7 0x1d842bd84bd0ca6 0x20c0578d1d0372))) (q (q (w 0x2b4407f84df02aa 0x464293835513ae 0xd7c51c83630b6e 0x6c42d3817c8747) (w 0xe8c00680b30372 0x2c7c4378a391442 0x26640c4872311ba 0x149c1aa835f02f6)) (q (w 0x24d445f85470dfe 0x275c1a085b70232 0x70c2538b6a8167 0x151c4a480711142) (w 0x5f448388dc82fb 0x62608786ff0a8e 0x6241d1cae31311 0x24d408c88bf0166)))) (q (q (q (w 0x252c19b83410b6e 0x2415489bd01ba 0x2ce01689d7036e 0x23740a089fb1295) (w 0x37603b857902b6 0x252c37381411619 0x26240be88dd13f6 0x1c8c4378a2101ba)) (q (w 0x24d429388bf0a8e 0x37637f810f0682 0xd3c492887f13f5 0xe8c0bec6310792) (w 0x28a44cc894911ba 0x2415480dd0526 0xc2a06ec10f005a 0x3741c341899096))) (q (q (w 0x2aac28c40dd922e 0xa4e568813f1312 0xcde1e484a715c1 0xa4c35386bd05e1) (w 0x3fc2a181c3066e 0x273c17788bf01ce 0x5ec4cc800905ee 0x2b42149c02d0552)) (q (w 0x9ba178c135027e 0x23ba137c5350a86 0x262217bc6310792 0xa4c0e682f706c6) (w 0x5ec4cc826f122e 0x178415489d701ba 0x228400481b70166 0xf243c34293805a))))) (q (q (q (q (w 0x1fbc1b189890c62 0x46437f872310ea 0x228414983410b6e 0x5ec4cc826f122e) (w 0x178415489d701ba 0x2401681b70166 0x2a6c2bd89e68527 0x1ce40e883c70372)) (q (w 0x133441d8a39015e 0x23743f6887f0d32 0x1d945d4894b10ea 0x9ec37f872302fa) (w 0x149c08c88bf05ea 0xd042db893506be 0xf2431889cd051a 0x74615e8e94815f))) (q (q (w 0xbd6403883b11fd 0x32407f80ad15a1 0x127c216805b1292 0xbc44e3803d080a) (w 0xb415483631312 0x1a2c0e28ba6866f 0x1f9419b8bf9068e 0x191c22187770f2e)) (q (w 0x15ec3318c5b0c8a 0x46437f89e10e76 0x1fb405d89cd051a 0xbd443a88270862) (w 0xdc457d82b304b2 0x66c0e8824d1c42 0xbc40578aaf10fe 0x178413789170c62)))) (q (q (q (w 0xa4c1b189890792 0x3740bd89990012 0xaa40db89d70166 0xe1a057c149005a) (w 0x262405788dd02fa 0x3740bd899906c6 0x2415489d70166 0x1a140db8917005a)) (q (w 0x3ed2004c41b0552 0x2cfa016c5411eb2 0xca424282850802 0x371c5338da304c6) (w 0x132c2a08c7d16f2 0x2282057c5850dfe 0x6fc0e188dd0536 0x3c44b789cd015e))) (q (q (w 0xb64eb802d01d6 0x2be17789971649 0x1ffa059c6c702b1 0x37648b8b890f46) (w 0xbbc0ef82b91d29 0x3a541668c7681d7 0x37436881ed05e6 0x56206ec0eb05de)) (q (w 0x2f1a06ec0dd0262 0x9206ec0dd03d6 0xb445f8c77159a 0x3ac0f581ef1d2a) (w 0x266433c81190012 0x2cc06e89b3015e 0x3ae449f402581ba 0x2be1348176805b)))))) (q (q (q (q (q (w 0x2bc059c70b1331 0x248c59280090a06 0xc8c62040af8836 0x24f44c488d10252) (w 0x3ae191833081bb 0x5de46b89431366 0x33b20bdc2c915a1 0x1bac6748ceb16ae)) (q (w 0x5f467786ea82fb 0xe8409986d10166 0xe0c5c4815902f6 0x46420d80090a06) (w 0xbbc0158a3f0292 0x5264cb89228167 0xbbc0a480b302bd 0x22fc2a389068167))) (q (q (w 0x52637f894b11ba 0x1bfc5fa832d16f1 0x245c384899082f7 0x235c4a1817716ae) (w 0xfa20bbc009136e 0x24fc4fd837b0252 0x401c0ac417d91a6 0x1bfc39e888116aa)) (q (w 0x1c240fc817d1a3e 0x140c5fa8c4d0572 0x1bec01281770012 0x1d5a0bec41b0166) (w 0xd4402087ad01e2 0x18d413182850652 0x368c5ce8913019e 0x349c37a8c7d1b96)))) (q (q (q (w 0x197a078c5410996 0x22245888c0b188e 0x140c63b82bd059a 0x10407b41b78012) (w 0x2f440678021030a 0x22c4273872313ca 0x220452e89fd16aa 0xe941b8873d10fe)) (q (w 0xa342a080f1036e 0x24fa067c6ff0012 0x3ae4cc88d301d6 0x5f448b80cf0706) (w 0x940bb8bf505de 0x140c20d80b30df6 0x12540d540cf8012 0xe9421d8f4700ae))) (q (q (w 0xf0c24f815900fa 0x139c2e082191aea 0x297441288850382 0x20444fa8b7d1226) (w 0x3d3c0948c190996 0x33c4a7810711c2 0xbbc281817717ea 0x2cc37d80250012)) (q (w 0x961c3841f0836 0x2bc3688ae31815 0xebc54382cd05e6 0x9420f8b291df2) (w 0x15dc2de402585de 0x54455f841b015f 0x24d42db80090a06 0x5645948bb91c5a))))) (q (q (q (q (w 0x2ce5fe8b89004a 0x33e0838af51505 0x39e481d84b1141d 0x2bd417681f309fa) (w 0x33a078c903095a 0x33e1af800901d6 0x33c07bc2690e15 0x3474531829501e2)) (q (w 0x1d340718527123a 0x24d4004850302a2 0x245c012835506be 0x33e0ac8b890df6) (w 0x300415e81af0759 0x2672067c159019e 0x1bec48b80eb0836 0x2e2404140e38012))) (q (q (w 0x1c2a075c15f0de6 0x1bec07182690836 0x33c07580090a06 0x3da059cb290166) (w 0x94429340cf8a06 0xd7c2db81e70476 0x38c153852681c7 0x2ce01280b302be)) (q (w 0x3122071c20b1035 0x941af852713d2 0x22e40de889a81d7 0x2382078c88911ae) (w 0x3de4a788c31c7e 0x140c2a08bf5144a 0x152c5ec417d8996 0x26dc4a188b911ae)))) (q (q (q (w 0x1bec0bb417d82fa 0x6ae3758148830b 0x267456481bf02f5 0x5220bdc503116a) (w 0x37606e81ab0c66 0x3744a78eb913ad 0x245c0bd86fb091a 0x6141b88bf5038e)) (q (w 0x149c14d8a6318e6 0x46449a80090a06 0x3ac05980250b6e 0xdc40be40bb8176) (w 0x24d41a082bd075a 0x2cc01285b70232 0xa6c00480bb01d6 0xd541af88ea8177))) (q (q (w 0x93c4bf40dd804a 0x93c4c641499322 0x5245fa86bf005a 0x191458e89170c66) (w 0xa5c37586890f76 0x149c63b83ad06e2 0x3741aa835f0682 0x2428180eb0166)) (q (w 0xb601285b70232 0x5dc2a08da301ed 0x24d41a080090996 0x3ac01685b70232) (w 0x2cc05d80dd01e2 0x275a016c025126a 0x26cc4a588bf18f2 0xd04004802d11ba)))))))) (q (q (q (q (q (q (q (w 0x942db8119126a 0x1bec06e80eb0166 0x2ce2a3863c805b 0xb41af8fb90285) (w 0x24243754025804a 0x38b45dc80ae805b 0x1cd45948867151a 0x24fc1bb810b0a06)) (q (w 0x44c0048269083e 0x106c43040af804a 0x940898503015e 0x106c7af80af8012) (w 0x2ca420f80ce8177 0x9400486fb1522 0x2be05d8735015e 0x275c05dc1c30de9))) (q (q (w 0x2374034841b1142 0x200c4fa8c1901bb 0x22fc4a58ad11162 0x42c08780e71366) (w 0x107c37d802501fe 0x3ae0048035015e 0x2a4207bc9171916 0x44c37d80f7005a)) (q (w 0x264a016c5fd004a 0x204c0898a910e4e 0x3de01680250df6 0x34dc46c8b571e4d) (w 0xd407580d90836 0x2bb41758e9501ee 0x2420f8b2d0572 0x204c04085fd004a)))) (q (q (q (w 0x219c548402d805a 0x1bec012802d151a 0xd4270876e81b3 0x3de4e089d681d7) (w 0x16141fc8601186d 0x200c265803501d6 0x1ac57741439162 0x206c3758981184a)) (q (w 0x9407f810f1312 0x52637d802d0bfa 0x39c0a1841b01ed 0x17f401281130216) (w 0x1bec004802d01b2 0xb443389b2805b 0xb605786fb0292 0x90c0f382131371))) (q (q (w 0x1ac01682b915da 0x18b4319820b122e 0x2be01280ff021e 0x106c44f80bb1395) (w 0x138471f88db00d2 0x26bc45e8983128e 0x94089810b01ce 0x107c2658035005a)) (q (w 0x3132034c00904d2 0x35c436a40bb8426 0x70c78e863f0c8a 0x3d744a78a510dea) (w 0x1bbc1918f0b115a 0x2bac510882710ee 0x22c4270880314ba 0x36648b80350046))))) (q (q (q (q (w 0x245c06c8eb91285 0x42c073840f0176 0x9a420f80250226 0x1a605780690012) (w 0x2342035c06b122d 0x45449e8e3f1d1a 0x42c034847312fe 0x107c26580250226)) (q (w 0x1a60048269015e 0x20412282eb1d29 0xc8c48b82b9165a 0x138471f88cf0dde) (w 0x20d400980e31062 0x43c134841f00d2 0x9407f81130216 0x1a600480350996))) (q (q (w 0x107c4a58e3f01b9 0x43c56884cb01ce 0x1a445f854b01fe 0x2401a80250216) (w 0x36443e89b281b3 0x9407f810f15a2 0x3660168069138e 0x2ca420f841b019d)) (q (w 0x108c2e040dd8012 0x2372071c0eb0b0a 0x381c4a58ab71832 0x26cc07189d719f2) (w 0x29744fa882701ba 0x3644c4892f1006 0x1a445f89c70a96 0x94089810b01ce)))) (q (q (q (w 0x1a60048035005a 0x1c2a06cc2cb0619 0x271c06c85031652 0x3fc0878ad1005a) (w 0x2403486eb004a 0x2bc37540098836 0x44c0048a8d06c2 0x2ec0364069804a)) (q (w 0x265406c893f00d2 0x44c00488a706c2 0x2637d802d004a 0x2e2012c1d505ed) (w 0xacc0ee80cb091e 0x5a2016c0710496 0x378c41b80f515ee 0x2b52034c9bb17d2))) (q (q (w 0x93c49e406d8ac6 0x1e446ec40af928a 0x2ee0868cf28173 0x245a06cc6550d19) (w 0x155400740dd8482 0x382c43d40e38ace 0x2bc443d40eb922a 0x3fe589891681eb)) (q (w 0x19b42b78e0717fd 0x11a405a410b9eba 0x32e2087c65b0d1a 0x4562d5855d0d66) (w 0x305c033846b0f3a 0x19e33684b51c0e 0x1acc28e8c990c3d 0x32e4503838f0716)))))) (q (q (q (q (q (w 0x19b42d584111aba 0x22bc3ce41438dba 0x19b425a80670286 0x50e4f6800880cf) (w 0x250c37d89b30c5a 0x7542ec41498716 0x2a5c48b8e67193e 0x2450a87c51072)) (q (w 0x25fc344864504e2 0x1b7433685e10292 0x26cc4f483711c0e 0x235c094838f0df6) (w 0x250c033899f0722 0x19ec23641498716 0xe3c1c58149135a 0x42c72284368293))) (q (q (w 0x1d1c35986a300ce 0x5a633686dd0292 0x122c3468661074d 0x35743418e07088a) (w 0x5a4033866d0292 0x16d20b4c6fb1366 0x35747038169156e 0x1b740a487470e22)) (q (w 0x25fa033c0670cda 0x31da0a4c9ad0c5a 0x5a6348872d0e1e 0x5de48b862f1475) (w 0x34ca0bdc2b504f1 0x1cba0bec6fb07a2 0x29b20c2d015204a 0xd620d5c9410206)))) (q (q (q (w 0x6be2a784f50b2e 0x1ffa0dbc08110f5 0x130c22f417782ee 0x2b440bb8008838f) (w 0x18b44f641d19cea 0x5dc0db881b03bb 0x2437d8ad10ffe 0x40c4168c3912ee)) (q (w 0xeec1e086fb15a2 0x6dc0e841779042 0x111c22981771d46 0xeec4108977089a) (w 0x111c22983010782 0x25dc3ff41b7889a 0x1bac1dd83c10c5a 0x24120dbc821036e))) (q (q (w 0x5dc75181b71cea 0x1134223882108a6 0x6de245852282ef 0x269208bc11711d9) (w 0x1b7c22441d1888a 0x79e18f904c83bf 0xd20f5c38f1fe5 0x2aec01a41ed867a)) (q (w 0x7ce364845683df 0xd6a105c31f1085 0xf8c3024219863e 0x90631a8d8c8477) (w 0xd2016c0070059 0xc7c55840d181a2 0x9463158f42848b 0x213a131c637148d))))) (q (q (q (q (w 0xc7c26a426f8c6a 0x3ee14a80fa84f3 0x24b20c6c38d0319 0x1e0c01a42858d42) (w 0xa5636e84788527 0xd200bc625002d 0x74c000429b8e2e 0x1614680048003)) (q (w 0x15f2153c31f06fd 0x132c76342a9863e 0xd437f86b110ee 0xabe15789168567) (w 0x245a0f0c1e1122d 0xadc48b42a5854a 0x1ee03d8916856f 0x245a03fc07f122d))) (q (q (w 0x1d448b40818102 0x1ce039891680eb 0x245a037c06f122d 0x83448b42098412) (w 0x84e1098916841b 0x245a108c211122d 0x7a448b41e383c6 0x1e603c891683d3)) (q (w 0x245a11cc239122d 0x8fc48b420f841e 0x8f611e8916847f 0x872121c243122d) (w 0x88c10f421d8446 0x7c611181f0843f 0x20a0fac22303e9 0x15842fc40838446)))) (q (q (q (w 0x28e436642238da2 0xb265508ad08573 0x9c40f842cb8dde 0x90a166c5f90be6) (w 0x84430d42eb880e 0xbbe433883285db 0xf0411183211871 0x22179c2c90776)) (q (w 0xb2c16482f3064a 0xb2e040843c8593 0x206a179c07f1ac1 0xbd61de83bb0596) (w 0x1b12180c6cf0bf1 0x20c410483239f72 0x78c2e580131582 0x90c24f883510ba))) (q (q (w 0x10ec3e982f3147a 0x1ffc40d82230102 0xeec0bb86210c4e 0x88e40e83bd0782) (w 0x22194ce3b1035 0x844177432d9582 0x10f440d832d1062 0x8e61dd83bd0472)) (q (w 0x8e4177c6fb15a1 0xcde36e8dd48473 0x93c51981f50595 0x18a4203822283eb) (w 0xefc1de81f50dd6 0xef419b88330776 0x19fc2ba41f58782 0x3fec21d86a30caa))))))) (q (w 0x1ffc04085f90bee 0x20cc1dd86210c52 0x7d41e083bd066e 0xe2c30941f58dd6) (w 0xd1e2038f80867b 0xeb41a7c32f06dd 0xd565818351875e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,623995532539951397781544075397),(2,2150148362716445149295238034014212),(4,52),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,314467903544854216182614892585),(12,117660025880662),(15,419244492735331102007930362238493387800582),(17,16979255381),(18,250093207781356225953725227025),(19,62871669684270893469147278),(20,123709488275657),(22,779209606685622405),(24,116561655931021),(26,8322211925),(29,2531928083851478387790137178115815679361680102771778764844),(30,6653437518339196800118881595760708),(31,93696215411453565665189895),(33,99135754459967082723344391),(34,130868802688602808906743815),(39,927845989125062799),(41,963883583378350223),(51,140203236524128),(52,314467903544966815519147991081),(53,9195020328),(54,15101173917),(55,110510113611816),(57,79723788017704),(58,9195003944),(60,110510113595432),(61,9731907624),(63,110510650499112),(64,13490004008),(65,7379346223155702169641),(71,1207024624592855044),(77,9150125539249365631007),(80,5030582337589516297595148469174392),(81,66196547653035009932132484),(83,389300641935207681905832873525591345864708),(87,959366782899519542),(89,309514329740850455494674063382),(90,990909030037299348),(92,1035946126091026615),(93,134155519828125),(95,1013428127954174024),(96,932341889620869256),(97,62871743390167550533894278),(103,76775940143999494851846229),(104,38386863175029333871370295),(105,10404368998033204142103),(106,124824616379946375282081811),(107,127008962437172),(108,1071982619355644077),(110,91270472073256),(112,126457260597391),(113,1139532216055480455),(117,968391031363010692),(120,1008893188419747873),(122,8523364146483743998084),(123,1144050660230627454),(125,7047444451863477420164),(127,1556520),(129,139102516093015),(131,139649050722388),(133,1148544913942167752),(135,8781609558518130909332),(137,14295408692),(138,140203236450511),(139,981901830580838533),(140,16912449588),(141,16980386007),(147,123707340038216),(150,25692293347692855668432917),(151,125907840139428),(161,8121024567),(162,74961333834901890245099640),(164,8412724213887370338400),(165,74357461301979076927676551),(169,123709488177311),(180,1139544861982720188),(185,631415919036265033522105000068),(187,80273342496892),(189,1062952877763625100),(190,968384431340560504),(191,6383285104566225485964),(193,6247232240250835160568904196268059),(194,626472622282189014061867827320),(196,13245041498340280549398),(198,6973585418524692717709),(203,66497893664223128965972104),(211,66497967581804913314947220),(213,1139528365683712054),(214,122607224676495),(215,8302021238598500008109),(217,1040453574143418566),(219,1117015317967151224),(227,110514207752337),(228,139102985756733),(229,8120606761),(231,8376949633909195151592244694401028),(232,1040457422635442381),(235,13134536689678197006341),(238,544991085148430389),(239,1148544363515273416),(240,95118829854760),(241,125905692565544),(242,93997819861729392307134505),(243,11363649245956488470569),(244,125905155432488),(245,17114300591),(246,38387158345452511361024053),(247,38386973832974676601004085),(248,774709854475821097),(249,9335092958719869878472),(250,9408744781390315290745),(251,1026915284114505781),(254,3991983132392807325053001755931206494487461892),(260,100617059360808),(261,33249260523575288963399721),(262,127005338427432),(263,100616522227752),(264,127005875298344),(265,127004801294376),(266,66498779337645890406162580),(268,31133566480215799031472148),(270,819750800901324841),(271,1035923583015108649),(273,4300306634998719321620979114631208),(274,140204713083111),(275,15099961385),(276,139104663568484),(278,71946615464798615456273562756710735901),(279,140200551833772),(281,8412616103307057635356),(283,127006210973855),(284,6161955694830848868392),(285,1031444174925267077),(286,792724804889280552),(287,96768164659240),(288,4021840609816753848364),(289,96768164429864),(290,257522661737839316826474324009),(292,37480611392548597035008028),(295,15369674953),(296,124825391327875845084078121),(297,17114259632),(298,15385134050510213914643),(299,12483674284),(301,114861087508177387602190381),(303,93091014604860055328292869),(305,33551455035463848864268334),(307,4990044760015360108759078902612101),(308,123703179010133),(311,32946918338680239438708780),(315,1067474069576982676),(316,257522057164172480027539349524),(318,3910970979345800421392),(321,59485508650031222213458178638443257922),(322,9408942985959314219208),(324,1108012517093662759),(325,9298194951023394496617),(326,67),(329,215427258796971475661654056989),(330,5172633488774476053746941877870742),(333,314468810091766587698415312928),(337,139104999874717),(338,11879702568),(339,20937876497287303352027812375535460393),(340,71947000835518941093781409164471451652),(342,936844940431990924),(343,11879686184),(344,139102516404381),(345,4685909891720541544477),(347,11879456808),(348,1103485274342809757),(349,314474552489270128005286756381),(353,11363757331797856657444),(354,990889235472162964),(355,15385156547615750807578),(356,1031442521966821508),(357,110514207752232),(358,73752924623199415415775273),(359,118209782120584),(362,93693817303195486557298695),(363,76775276079250882472517685),(364,257519336601526065335468851208),(373,11141185576),(374,9076838540037124972584),(375,80273342496888),(376,1117010915222388856),(377,905332389907144744),(378,657599221734113320),(379,250093207781356225952919879697),(380,1026930678418055222),(384,1031448573777576100),(388,2535563662182935433296210846433284),(390,127005875388551),(391,12282282143),(392,1040432131183132807),(393,104465886920854),(397,17114603727),(398,562996686424023069),(401,824255500510396573),(404,7379355228705555161189),(406,991287),(408,572004985190408223),(410,1040455773166428295),(411,140203236540614),(412,1878122549037973564),(413,1035927977974112310),(414,1148553160346271927),(415,9371981927318366920809),(419,17114046504),(423,9298019304593834606645),(424,1135003874664611893),(425,1148553159809163421),(426,76170628629929291886723125),(427,12685000861),(428,1144019320927789214),(430,1139544860908830877),(437,3984960646211910934569),(438,13134545706772720951337),(439,9298010295745312423989),(443,16980385847),(448,1148557009576452269),(450,1139540463600509104),(454,105016045330589),(457,21103644591356310488466181659103166495),(459,9408947485157673500831),(460,37782141979262745380798493),(463,21104030006662124245108999512140455972),(472,80273342496835),(473,262470492295739760873408970758),(474,119998505593084561550729220),(475,1008928926440464542),(476,30226798351064124178899015),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(486,1720444885033271343),(489,1022608292601703232821229182998),(490,124825059254940277282226198),(491,6653432566578965862614287772098630),(494,123708817088645),(495,117112150016204),(502,8412372896833290051657),(503,9039863975001919627396),(504,564564738657337360201624387716),(509,12617996332615961337863),(511,262474421489161483201370275844),(513,12027736547755672788998),(515,1450024),(516,68010121097625910757654649),(521,122060220784775),(523,963883583378350214),(524,1035941177416278150),(528,232759024547746369773009944598),(530,37783433413493434687594525),(536,12987079838376689000521),(537,9408965512754483560623),(538,140202162659535),(544,9076694405056833142919),(545,15053020595190753755202),(547,112709740839044),(549,86321730224261),(550,113809252466820),(552,1540282755446136851),(553,120406322233476),(557,114860939934234693262360653),(560,1639370194458026028),(562,9039760383413524357277),(563,1139528367697281054),(574,232759024658453856363122958367),(576,9150598491986426708088),(579,128452427041132916653998094),(590,1040449725315408017),(596,262470492148165809933201719312),(597,13758963885),(602,140203706245335),(603,99135754568056224639950865),(605,136351723782264),(611,7261870192367526728186649626689543),(617,100615448461398),(620,74962182358064795186700327),(625,1139547059529613432),(629,12544348973407935283220),(632,17114513494),(636,120960574849172),(640,1130537661654278292),(650,122060220711062),(653,3547423),(656,129661795582611912733114394),(658,14429708424),(661,628947897159989211547749826710),(662,8523427206779434082451),(664,8191336271656999526550),(668,3579078225696647258134),(669,12544348975607361216585),(671,421971238626495623837783361260723659489286),(676,881516071278012447527702995017),(680,139104798736604),(681,8523364146485690171526),(685,4990057139416048119476405591638153),(688,125905154768936),(690,140203236532425),(694,9335169515514481582200),(696,1008927826794635420),(697,5111721881338268821715183434104972),(699,1135030815384264860),(700,14429708436),(705,3579060206902842753046),(710,1540300897656692758),(711,115465033918169381509677135),(715,123709756711071),(724,1013427578130604118),(726,116011966808201),(728,9371648620261259255829),(733,130857387475110),(739,314474552489441279634735104029),(741,37782510914157413711192081),(743,9113790571682171748500),(745,123709957972125),(750,93997782959226897801060393),(755,8080633274370178130068),(756,139104597278894),(758,9408956492909435781240),(759,16980418737),(760,309517654397557389162361102353),(763,129757741613220),(765,231981141728482844655400983932343267865469223761395716),(768,1022576860456655824562393112658),(769,118210990080135),(772,29319919527918515348176916),(773,1139537163924217958),(774,140202833535135),(776,127008023134343),(778,117111881113734),(782,140204712845519),(796,81368692539408),(797,860288146155643045),(799,12987079838376689066064),(800,14295416979),(801,76170628670473785577144476),(805,138552828133500),(806,1639370194458083372),(807,886396201694690895436865437737),(811,17114456223),(812,16980345005),(814,1099004218328096973),(815,110511455912069),(816,1135037413527748797),(819,38387896242220013063675951),(820,1648378493358686254),(821,65969835572562788519445135619644628998),(828,2072735),(830,1144045712428351662),(832,1040449725517078711),(833,1139533865389334624),(843,37782326446705681499455508),(847,1035932929870848134),(854,9003038045797384519828),(855,2072766),(856,14020088513048594522141),(864,1013428127484412063),(865,15237582622516415488022),(866,104465417224349),(867,1116980128896811128),(873,16443416628),(875,1139537705760907317),(876,9408979023552426246357),(877,309521885453296455196713787433),(888,66527366291512),(891,66527433236521),(893,249),(894,1040449725382860933),(896,4612122919274396909628),(897,1711436585125765173),(898,127007486189734),(899,9372008965413839175854),(905,30528513220555479965835284),(906,1117009815576559736),(909,38386973855493774584840214),(914,114856734306271119425634364),(916,1022569605757958913582919131167),(917,38388006895683748143276049),(920,140202431144086),(921,118209782366367),(927,63477573991950504935607605853692813374),(930,1116993324714016888),(933,140203706269886),(935,11400650854581838192669),(936,3099179116718851145732),(937,3481897),(938,115465919361883271307444302),(940,69520835587228885514117270),(941,1751958533056086060),(942,1823994134176776196),(943,1842008532686258180),(945,1769972931565568044),(946,15385147560759206117436),(947,1108009218089869462),(948,255044061059611542803102113814),(949,87421107708039),(950,3547445),(952,126033911278573611454472212),(953,9924825742699498405954),(954,3547409),(956,940927521757234823741596647469),(957,123709353959581),(958,140201625723056),(959,3350805),(960,8458309562719169406249846012551209),(962,3350811),(963,99135754568056224505733137),(964,3514653),(965,3547421),(966,3383583),(967,3514655),(968,14429905031),(970,3318049),(972,130857387319462),(973,17114259603),(977,8120999977),(978,309514329740872988338164072470),(979,3547433),(980,14942340130748496445506),(981,2109625640724585885447466298687510),(982,1783483730447679532),(983,140202833797325),(984,1819512527466643500),(985,1842030525603495980),(986,1040453574143418569),(988,371413446070785582392838266916),(993,12986944728738600427593),(995,3137847),(998,3547447),(999,1040457421293019302),(1000,140200014921878),(1002,1544803399852851260),(1003,1108003718115508390),(1004,3252549),(1006,3006791),(1007,391859900583944221),(1008,954848892909838389),(1009,567608270036801927830922425464164473708550),(1011,140204712960188),(1015,3449161),(1016,3481929),(1019,1878068121400131634),(1020,14610298737421724516418),(1021,80273342496875),(1022,42374254137046760619979012013244465300),(1023,1026900988382969956),(1026,15101239501),(1027,3449173),(1029,954863736451006548),(1031,1108007568553975958),(1037,900800198816596040),(1038,954843394345042004),(1039,2535551290036761647530132134764573),(1041,1143994578694602878),(1044,7010514936568910889104),(1045,3514721),(1046,963850593599782998),(1048,819735405523927094),(1049,1035908187637710950),(1050,1008886589873487968),(1052,3416421),(1054,3481957),(1055,20771378191899166632398626289141383188),(1059,3481959),(1061,2941239),(1064,846825948168123464490605592598),(1067,123708548636808),(1070,657604719426961424),(1071,1860053722890649650),(1072,9371959417022582866041),(1073,10067542025),(1074,139102919499976),(1075,8121016393),(1076,389300641935232441916208542080267184160785),(1077,127007486189744),(1078,1135037963283333285),(1080,1116992766971650089),(1081,1032473428561865710277509947433),(1086,127008694149255),(1092,711654512695975969),(1094,104465886683271),(1096,8486515701484524347494),(1098,1026930674324283433),(1106,127008023109798),(1108,7895769480027804713045),(1109,4095636594410694066220),(1111,17114652877),(1112,1531277205459083284),(1120,7822239228153448603702),(1126,1139547060267827320),(1127,711649014467035166),(1135,841831266642862133021270769670),(1137,140200350310545),(1138,1540284404982276118),(1139,139102516814029),(1140,1148538315932745878),(1144,49872802159499779833765908),(1145,15101296847),(1146,6287759928510736232138759754465301),(1147,118211393142943),(1149,16980222109),(1150,77078356169943726322843768),(1152,31133566511757490439618580),(1154,1117012568181407864),(1157,9297978754047796494389),(1158,15385039471619370197012),(1162,118211795378312),(1165,1098995421161267333),(1167,2535563669436711720926666868187157),(1168,1098998719897116820),(1171,1013429776416292997),(1172,124826276897675129070723119),(1173,9408911461309530554439),(1175,1531271707766267924),(1176,117111478468741),(1177,69521130793681955910107269),(1179,604183656060510382629311807620),(1180,519972560624336073418192845337930704044076),(1181,314470019017617731374547206164),(1192,462801633149624998881082190203459379568646),(1193,1116993323036344440),(1194,945879886450947027661186392086),(1195,112713432334472),(1196,1031424930988851252),(1197,117111747321992),(1198,1040453574142902404),(1199,5030587289350263811487800436637816),(1200,1035953266741813289),(1201,1108007568553976006),(1202,1040435979809603750),(1203,38388007003766291043885087),(1204,117111747322013),(1205,130857253478605),(1206,140200350531743),(1208,1720444885033402430),(1209,118211393167519),(1210,1108007568553730207),(1212,609136020865038153478327918729),(1216,1035953272043544681),(1219,38387195256937462955900969),(1236,140202833797327),(1240,2072639),(1249,1040449725718405255),(1250,124825428261900238379884582),(1260,140202833682591),(1261,4685909891720541708343),(1262,1071983717189468310),(1263,93090424327065744735379485),(1264,1720444885033271358),(1265,14093884498192089145375),(1266,1540282755446382614),(1267,1720444882952609847),(1268,17114325164),(1269,124826276812127629019258942),(1270,66527433252917),(1271,108313439240333),(1273,140202632470700),(1274,3383639),(1275,255044061059611549399232200712),(1276,3383607),(1277,14093884498192760234015),(1278,3416445),(1280,37783433354953239219109968),(1282,4686035998005518393373),(1284,7932901679850490855571),(1285,13171245515396144726036),(1286,14295474312),(1288,1540282755446104086),(1289,1139540462862508180),(1291,93694961032856553415680031),(1292,140204712829133),(1294,140202162692255),(1295,140200350449823),(1296,3383679),(1297,14093884498192760496175),(1299,38388006873161902319960095),(1301,9298167940976811319452),(1303,9298113876332685008950),(1306,1108012517094187174),(1307,93091900048575593386975273),(1308,12819202207),(1310,96768030212136),(1311,1540255),(1312,99135754568063921825587208),(1313,1866130252360779871084523250941964),(1314,1144053407936053374),(1316,1148505326489878670),(1317,38388006895683748747452445),(1318,3137889),(1319,1724931989905735712),(1322,215420307399721715249061290004),(1323,1148518521434792086),(1324,126034354072506568654004260),(1325,140202632208543),(1326,3416405),(1327,1117003218305491064),(1330,1148553161353314526),(1332,1040457422434017446),(1333,15827743316089871400992),(1334,1139528367697477686),(1335,1040449725517078678),(1336,614084758264845706201608011896),(1337,1108009217821393055),(1338,7896161326732369723446),(1339,240188780772708476631948460052),(1340,139103322161238),(1341,1148557009576886460),(1342,74357424376962982666748052),(1343,118209782268051),(1344,8486529217774857560160),(1348,15101296841),(1349,1135011021691519029),(1353,139103590645948),(1354,139104663568468),(1356,7932955736241568268438),(1357,262470492037476332793191841836),(1358,140203773083820),(1359,140203236532443),(1361,1108012517094449353),(1362,130857723240593),(1364,314473645684251962642765398038),(1365,968384434159108228),(1366,77078171598925696362324088),(1369,1107986125593690175),(1371,17114202271),(1376,8120623157),(1378,1148518522240204950),(1381,112713432350856),(1383,3416373),(1384,1116972980930379896),(1385,139102986592444),(1387,13134568225872583925796),(1388,9150296695277598728215),(1390,8486403079601895841820),(1391,1108012517295775942),(1397,3514709),(1400,127008023060627),(1401,1040449725718405270),(1403,3383655),(1404,255046176163273525740431646761),(1406,116010759012502),(1407,7010478902823754031246),(1408,139104194699440),(1409,123709353918621),(1410,139653413183653),(1412,9371806280889343991966),(1413,127008962699471),(1419,15237582613719651172374),(1420,1144014369366941749),(1421,11437553313092724973609),(1424,703187724824897537175839735820),(1425,1062976521022120100),(1431,16979984541),(1432,1148536116775346377),(1434,14020097521897922011165),(1435,959379434061930644),(1436,110510986133649),(1437,13490110609),(1438,8523364151436378710183),(1439,4095636594410358423596),(1440,1031449124137525461),(1442,12617900199),(1443,10537205893),(1444,37782510954692559136620573),(1445,257522055762161382530610438152),(1446,628941247698974383220349649038),(1450,3449175),(1452,257520848090887012944982867976),(1453,257520848090832965900962103304),(1455,314473645684251975838515740710),(1456,32039670540121858879045636),(1457,136354475081824),(1460,37783433305411993916276796),(1461,37783433305410893599178784),(1462,11363464596172743024676),(1464,255041944922841821394422276118),(1465,210474592351293612112073793541),(1466,1139531116677685405),(1467,11437260579666835972134),(1469,38388006895682650443800607),(1470,3514711),(1472,14295474326),(1475,12544222866021097578525),(1477,314474552489270129104798400543),(1480,1499293),(1481,140203236311206),(1483,2576128490155799620174094440783916),(1488,386578382959305066761281567924922548912145),(1489,11812462749),(1494,9298194966416557285481),(1500,15101288649),(1501,9372080965826292457557),(1502,37783433354950489835978772),(1504,1711436584052219964),(1505,1108003719927357575),(1506,990895282651799685),(1507,12617875615),(1508,1720444882952634419),(1509,135252212441139),(1510,120960574365829),(1512,12618144956902162473030),(1514,93695551301644764466978838),(1515,1031448573777313925),(1517,732891031327367257607480066056),(1518,8117526762517597233299),(1519,12544348966810663952413),(1520,29319919505397767626555414),(1521,8486403093895547002934),(1522,9298194909241751183401),(1523,959367336615452819),(1524,314467903544966805623409025044),(1527,9371981930072179581093),(1528,139102651064477),(1531,139103322054813),(1532,314470321470415540720478142508),(1535,130855776870576),(1536,15101313169),(1537,1098996520874180756),(1538,9408979024645091754056),(1539,15973589168),(1540,113260906135695),(1542,13208364209916567396390),(1543,12752183475),(1546,17114300561),(1549,2150128559605231334346751075393563),(1552,1040455223410835663),(1553,1040455223679312073),(1558,3468402264857574031380),(1564,968354193227153462),(1565,11437445230550093045801),(1566,1139534415213011092),(1568,314474552378729280099683065878),(1569,17114833127),(1571,963870386419851397),(1573,28413151353713248545513494),(1575,12282364061),(1576,123709353992393),(1579,37783433354946641343717405),(1580,14429905044),(1584,15101255887),(1585,123709018448029),(1586,123709756727453),(1588,13490167941),(1589,123709488210079),(1592,1228933),(1594,1540279),(1595,1523889),(1598,38388006945224996063715360),(1600,2150098843603716459575852614696964),(1601,1112515566226948150),(1606,8117414159882394960005),(1607,1035937873579024425),(1608,127008694263967),(1611,1035945576267300947),(1613,139105000005820),(1619,1099008066954502308),(1621,15101296785),(1626,123708548628616),(1627,215426352508435134311181918215),(1630,792725353370058887),(1631,11812569247),(1634,140204511772847),(1635,9113547359708362563741),(1637,309521886043722871594081992733),(1641,2072759),(1644,1099004218328064201),(1646,16980091054),(1650,16577634437),(1652,9371972920119112179817),(1653,8412616104406569263134),(1654,8412616117600708796470),(1655,8412670170691841892436),(1659,9298185943824139755625),(1660,17114652855),(1665,15101313229),(1666,12617965713),(1668,86321730297989),(1669,860283745827127432),(1670,9150598493085333971064),(1673,945862965953724135466091339807),(1676,1148557009710989502),(1677,732891031327367257607949852680),(1680,1108003720128938134),(1681,7932901679850289528979),(1683,38388006895683750760792096),(1685,1135030266232430748),(1686,15089819494550180372486),(1689,1116979029250982008),(1690,1148536116574019785),(1691,8486529194685113376822),(1693,9150589481488032718968),(1696,1148536114761842847),(1699,1711436584052031547),(1700,74961555258889419034435704),(1701,140200014823574),(1702,1148557009576493229),(1703,9371954918371362455710),(1707,140203236393136),(1709,139103590490300),(1710,140203236507838),(1711,93091014622876103306788905),(1715,108312969494662),(1717,9408965508355497320620),(1724,623995532539951397781544075412),(1725,932341890560434316),(1732,968389382095954055),(1733,77078171553884201188122744),(1735,140204243140780),(1738,66525352861737),(1739,12987449133546267705376),(1740,1040449725382860936),(1741,1117012568382709880),(1744,122060220588179),(1745,38388006895682650913603616),(1748,604183655986723406334272274580),(1749,122408425186410819356295234),(1751,9076798001593969721415),(1755,8080520668436440973452),(1756,8412670171246765342852),(1759,8412670175095459225798),(1763,38387896273767753061204000),(1764,1720444885033402462),(1767,886464203882927368394676707396),(1768,9150566960191495512184),(1769,140202431144134),(1772,8486470664937690030214),(1773,66527366520888),(1774,14647097636781151133702),(1775,626471413061271037147977580700),(1778,67102983763327300746215558),(1779,93091014604860055328464916),(1782,139105000005852),(1783,609136020496080754009288392838),(1787,631418941461494533986939224198),(1789,71335072920924164893999236),(1790,140204712829085),(1791,13490184327),(1792,66797837569700770466988063),(1795,17114652849),(1797,14429520007),(1798,9408956492908697215096),(1799,1035941177416278153),(1802,118211661512887),(1803,122060220833975),(1804,125908041703600),(1805,67103316016415098771914884),(1809,15200585535083281694728),(1810,129757473218736),(1811,115757857240823535854067743),(1812,12544240884268099248148),(1814,15101313225),(1815,1098999269653364869),(1824,990909029500035205),(1825,274853519318478454370626551814),(1828,1071983720075550921),(1835,139104060407965),(1839,1062963875161890992),(1845,140202833797328),(1847,1108003719927685270),(1849,302086991293749620346058063892),(1852,1098995421161300116),(1854,1148544913002610895),(1857,11812593807),(1858,1108007568553951367),(1859,1906700024235119248655621244010518),(1863,14093884496543895789647),(1866,103365905580191),(1868,117108525678728),(1869,68916704772859189114495108),(1874,140202632405182),(1875,1585381974309847132),(1876,15385134050509878386741),(1877,11363464596172743024660),(1883,172880724449120213336790605715457687453704),(1885,12986944728737324982289),(1886,14647106643980540108804),(1888,125909182521477),(1889,16980386005),(1892,131402243891334),(1893,120960574890117),(1895,8191322758108935544991),(1896,6715317451105015078933),(1898,1022421581635739802),(1899,11437661403332273954866),(1900,923334691171475592),(1901,1117016417411260536),(1902,15839387824),(1904,66498779337650835523969156),(1907,110510986133639),(1910,114358941221000),(1911,14429905032),(1913,123708548612232),(1915,123709756727509),(1918,13221675141),(1919,1107986124788383891),(1922,963883583378350217),(1927,124807321936022),(1933,15237506058024618049574),(1934,14093884498193632993367),(1935,66527366127657),(1936,9408974511706863960236),(1937,1204360),(1939,9371981942711529709673),(1941,118210252169382),(1943,14295302277),(1947,9371806280889344049310),(1957,117108055801989),(1958,954875284611965065),(1960,140204511649982),(1962,1107986125593870486),(1963,12617965727),(1965,119688342168844044039979074),(1966,140203236565190),(1968,140204712902839),(1976,12282208401),(1977,1107986125325435030),(1978,1108005919286091926),(1983,140204713099453),(1984,17114202269),(1996,131406069620886),(1998,995412629462950021),(1999,905320291856646280),(2002,8117414155483945795731),(2004,1008892638194090080),(2008,1010191111469124477347149619227),(2010,38386973855493776128262164),(2012,12819292332),(2017,139103456428220),(2022,1116980128896712758),(2025,37783433305411993446514748),(2028,140204712779959),(2030,11812511903),(2033,1148553159339401373),(2036,125907840344228),(2037,9408956494009484279928),(2038,8265145769249046364316),(2040,1302685),(2043,125907840344240),(2046,7748474768760792842387),(2052,9150661540731674001528),(2054,8117526762517462917253),(2057,9150404802561591402519),(2058,9335169515514951745656),(2063,1076464776828543126),(2065,1071986468653228208),(2067,232759024547746369773009969159),(2069,837764099362381959),(2071,139104864895030),(2073,9150287688079015387221),(2075,1022608294668062850242652594198),(2077,1031444175731146949),(2082,127005875339414),(2083,954863184681533493),(2084,136354475016248),(2088,232727055492779409290515403421915832835597604177027094),(2089,16979984551),(2092,93997782959210404992327709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6e1a685470be1 0xd6c009810d09f9 0x21741aa8835094e 0xefc203824300f6) (w 0x17cc11c81e30c8a 0x93c36783011036 0x5dc38c83c10776 0xc0629a863e8473)) (q (w 0x1ffc1de82cb0651 0x1bdc11cc3bb0472 0x1ffc127881a8653 0x8e4194862f0c66) (w 0x72c00442398012 0xbd416483ec8653 0xd7e16e86ee86ab 0x1bfc2c28fd30c12))) (q (q (w 0x7d421d8823093e 0xeec316881b0102 0x132c0bb8541077a 0xca41aa882d0dd6) (w 0x7d611c881d0012 0x83446783571d29 0x28f412181c103c6 0xeec179808110ba)) (q (w 0xbb2179c407077a 0x206c06888310dca 0x161414d801305e6 0x20cc7ae88230566) (w 0x7d43ff84070446 0x15041aa882d0dd6 0xf040bb87fb0762 0xef40048239103a)))) (q (q (q (w 0x77461c40138652 0x102417a82c90ffe 0x114c2268013106a 0x8e40048329088e) (w 0x844189401385de 0x8c412d827c81a3 0x346c2034177846a 0x1f3c14541dd853a)) (q (w 0x1bc17541f599ee 0x1be3e789c90c52 0x103c30d86bb0619 0x2eb431786e50422) (w 0x86c5f24223937e 0x1034325421b841e 0x86c111824f00de 0xabc0f1823c80df))) (q (q (w 0xb447dc84408447 0x13451a822304ae 0x7d431986e50bbe 0x1bc4c58cf70516) (w 0x78c11f406f8436 0x4a10dc407208a 0x86a111c07514fe 0x185c24984170282)) (q (w 0x7d431986e50bbe 0x7d64c58cf70516 0x18a410dc08105d5 0x93c3258a691392) (w 0x7dc08c423583ea 0x8e601582ea8233 0x46415780810485 0x26fc31781f50472))))) (q (q (q (q (w 0x20411e4119846a 0x8d44df862f03ea 0x20406e41198232 0x18bc203811883eb) (w 0x366208cc235137e 0x7847dc4235897e 0x1f5a11cc0dd12ca 0x83c009425b8dce)) (q (w 0x1be037811884fb 0x95a08cc13b0a29 0x8c2164c2af054a 0x1fb43d0805f0086) (w 0x111429889888087 0x1c49942ed889e 0x194c203869085df 0x11c06342f38972))) (q (q (w 0xc8400440478196 0xc3603a8f2e85eb 0x4f41b0c06b02b9 0x4f400943638026) (w 0x19021bfcf2302ba 0x223400943838266 0x1aec39f438786fe 0x474189831906e2)) (q (w 0x27d43728211206e 0xe0c1b1438f9442 0x3f40094363861a 0x50462c8c710f22) (w 0xe8e0358e0a8743 0x53c18943b19bb2 0x39bc3ac414f841e 0xeee37384d71a42)))) (q (q (q (w 0x6619080191281 0x39021dec1010025 0x155c0b943bf9f3a 0x5ce59883bf1ba6) (w 0x4de09b81310025 0x3ff204ec09d02fd 0x5041dd417182e2 0xc5610f831482ff)) (q (w 0x3d2a1ddc3c9103d 0x83c6a543bf80ea 0x2f0c11043c1827a 0xf466f78d20878f) (w 0xf862ef81e917ad 0x300a1f4ca2b0871 0xa1c10e43ed87d6 0x145407081b8843b))) (q (q (w 0x104c0718550850f 0x408a071c4d71d0a 0x38c2dc8401892e 0x30ea071c6510bde) (w 0x2fbc0f841e583ca 0x102610882ea880b 0x10364d6862f1502 0x7dc12b82d10471)) (q (w 0x90c06e82af054a 0x84457e42398422 0xb22207c1410d02 0x96e12d824305a2) (w 0xdfa1edc3db12ad 0x624606437f9e5e 0xf4626b83d08313 0x136024804d1a41)))))) (q (q (q (q (q (w 0x87a20dc2110445 0x51c53f8317051e 0x18ec121414785a6 0x95a147c3130632) (w 0x8bc16883130412 0x40ac009422f958a 0x6d40dc816b02da 0x10b61c18012883f)) (q (w 0x412221bc6fb16c5 0x1bec4d982f50df6 0x21dc358800885eb 0x26d437f892f15d6) (w 0x140c37d89b30d06 0x3cc2b089588873 0x93c4c8843901ce 0x17f4540862712fe))) (q (q (w 0x10dc31482f51286 0xbaa21cc6fb1366 0x4a21dcfa9041e 0x28f4107813303d2) (w 0x10ec20382eb02aa 0xbd44a184391172 0x2a04314897f0102 0x26cc2fe84370c4e)) (q (w 0x7a406e42f58df6 0x4cc41a86eb081a 0x84437d89b3027a 0x90a206c2f5135e) (w 0x8442069045055e 0x3bfa206c2f5135e 0x1ac03a80130266 0x26bc3728211081a)))) (q (q (q (w 0xc9406b440d85ea 0x10343d186ef135a 0x1bec4d982f5135e 0x35c196894281af) (w 0x55206bc6fb1366 0x84412142f580f6 0x35c03389b6865b 0x3cc2a5869680cf)) (q (w 0x24c016440d869a 0x24e1c580fe805b 0x10de28584830a11 0x2437d8f1f1365) (w 0x103221cc067135e 0x3e0451e88b9039a 0x2a0412784071322 0x1bec4d98683136a))) (q (q (w 0x2406b89b70a06 0x1bac21c808100ce 0x219c37d89b312fe 0x1bec4d98067135e) (w 0x35e10887ce80cf 0x17aa206c28f01b9 0x267a21cc64903b2 0x122472f443b80ce)) (q (w 0x11062038b2e887b 0x1f42222c6df1efd 0x250c0a0838b181e 0x1b7c7f141438286) (w 0x11263b681e6888f 0x1e44f981e10479 0x11364b08981080e 0xfc2227c4450679))))) (q (q (q (q (w 0x23a44f980490caa 0x1c555800f0b4a 0x53a024c67f001a 0x9b40fb43f18716) (w 0x11561c88d5c88a7 0x33143a3866d043d 0x3cac0a087d10d6e 0x1a3a22bc6df0716)) (q (w 0xa2a21ac673086a 0x7aa22fcbad049e 0xd9c1d741eb9516 0x2a4c6ad81f286cf) (w 0x106a0f9c651070a 0x7ca1c2c32d00d6 0x83451a41f38bde 0x3c008801288d7))) (q (q (w 0x334c49f400b8016 0x1dcc047400f86ee 0x61c0c581670036 0x6e3508a648023) (w 0x1ebc4d481df0015 0x6bc18d800a811f 0xeb4402832f06de 0x101c0048f81075e)) (q (w 0x301c257800a835f 0x19b454f84071aae 0x11b61a689de8637 0x2a239c8050015) (w 0x20142e884af0a9e 0xb4418a44798baa 0x101c63b800719ca 0xc561c183ad070e)))) (q (q (q (w 0x11ce6308ef708e5 0x11fe2cb85a10015 0x3184632806d0015 0x8fc58483ac80db) (w 0x11fc20383af06c6 0x2c8a23fc479100a 0x2a241c1e30caa 0x3144716859f0b2a)) (q (w 0x124110823e8913 0x166c4f984ab04e2 0x19d43be8e250aca 0x12625f84070d1e) (w 0x122e03580750025 0x9ae13582711479 0x9c614781e104f9 0xbd213ec2d30915))) (q (q (w 0x39c2b9428f81ce 0xc43b284ef0682 0xbd62a08a5d0786 0x112a058c0b10015) (w 0x112e0a080130916 0x24f445983f10f36 0x262c227893c891b 0x113c4a3448f8dbe)) (q (w 0x1b7c24788671392 0x28f2227c0091582 0x37da138c22f04e2 0x5040df8b490af6) (w 0x22f41f8c38b07e2 0x2adc004894711b6 0x2342247c4071f02 0x219c49e848d07e2))))))) (q (q (q (q (q (q (w 0x101c55b8009091e 0xfc622780091582 0x26bc4bf86270285 0x19546fd414387e2) (w 0x50e047814287e3 0x113e4bd88671329 0x122c51e41438286 0x2f8c34b879b039a)) (q (w 0x2b740798ac1069a 0x101c0338f810a82 0x25fa246c6eb006a 0x1234278448f8c4e) (w 0x25ea227c44f0286 0x16a4448826910ce 0x50e0048143089e 0x13aa16ec2dd1161))) (q (q (w 0x150452e89fd1782 0x123609a8012889f 0x28f2256c2690b51 0x363a03fc2b700fe) (w 0xf6c0f1800b0b4a 0x12be36f84070efa 0x28f42578d370dd5 0x12be20381430102)) (q (w 0x78c32a855b1479 0x2c2d284dd13e6 0x1b7c203877d1fee 0x12be56084ae8963) (w 0x28f4768890b11e1 0x250c51780811f02 0xd40118ac10973 0x101c0a184af09e2)))) (q (q (q (w 0x1e6c0a08270895f 0x12ba138c6e10102 0x49c02444af8126 0x50c20e84af095a) (w 0x215c65a4049a08e 0x24c02441438102 0x105476440498012 0x24e60486170c36)) (q (w 0x8440a0841b0819 0x3d219ac5df066a 0x102c04082cb07c6 0xcb207aca690426) (w 0x4cc1ca848b0592 0x8443cc89dd12ca 0x45400542c98cda 0x33b208ac66d096a))) (q (q (w 0x1bac67c84b90216 0x310c60381150c96 0x2b0402484070cda 0x90a1cac0490636) (w 0x4521f1c2a5041a 0x101c08ac66d180e 0xe561ca8008882b 0xe5482382c90091)) (q (w 0x407c6b543958012 0x25421cdc24b0736 0xa4410f44ad8b02 0x295c35e82948523) (w 0xa566a0814d0d6e 0x266a257c24b043d 0x31c41c3400f801e 0x14602882908973))))) (q (q (q (q (w 0x28da148c3290729 0xd146a343298582 0x6460d48190872b 0x19b454f896b0015) (w 0x115c70a8d888353 0x155400544c98716 0x13860f48a3c89ab 0x2d042fa407980f2)) (q (w 0x2604367865503c6 0x139e36f8d8f0522 0x3a141e3844d0919 0x92c273824f101e) (w 0xa4426b86df1b1e 0x1c0a125c4150dd6 0x92a123c24704de 0xfb2125c2911c2e))) (q (q (w 0x10d420c43ed8d9e 0x6c25a8da88833 0xad420c866d1cfa 0x4c08883ed1b1e) (w 0x258c28b8e85026a 0x6e14884d70dbe 0x1ed412789610dd9 0xa4412583250036)) (q (w 0xe6c14a821e8037 0x350452b86b700b2 0x5361ce814d1d9e 0x4a00dc01b0011) (w 0x3440bf424b8222 0x2f8c375417f8282 0x2b0420a833a852b 0xa441c5817e864b)))) (q (q (q (w 0x37620bfc325083a 0x44c73c43258592 0x2c089c6d309ae 0xa4400d85ab0b4a) (w 0x10cc1ab417f82fe 0x39e410a84710d46 0x5fa19dc10d09f2 0x2d419d417f9b2a)) (q (w 0x44a05ac569021a 0x1694005829102fe 0x262a0bfc01b0b56 0x256a19dcbf112d2) (w 0x14441f4439b8102 0x20407589311d96 0xcec50c898b07b2 0x1694005859b0522))) (q (q (w 0x3ae0bf801b0b56 0x88409a848b0485 0xe6c0f5832507a2 0x1b7c14883a31f02) (w 0x6c2d585a50016 0x3ac20a84070e32 0x323c0e8889481d7 0x93c457896082ff)) (q (w 0x2c14886eb02fe 0x3ac00d85ab0b4a 0x169400582910226 0x122a00dc01b0b56) (w 0x3ae108825b14fe 0x322084c10906a9 0x1ec15b8ed90162 0xb3c07e83548163)))))) (q (q (q (q (q (w 0x112a089c07b1a12 0x1b9c0a7831705a6 0x83c089889e829f 0x3f408441138422) (w 0x5fe0f18a3c8213 0x96e1d2820919b9 0x33a415bc6e30669 0xc9600d833f129e)) (q (w 0x232c67582b711b5 0xb3c10781088677 0xcea084c6e7081a 0x28ba167c8d10c4e) (w 0xabc627433b8882 0xcec0a0814f1f72 0x5ec01885f68677 0xc674a865503c6))) (q (q (w 0xdc4693858b059e 0x25342358357074a 0x101c22086e30bbe 0xa2a0bdcced17c6) (w 0x106c2c58d270882 0xdc41c4806b059e 0x5ec0a0814f0212 0x1bac19286eb0676)) (q (w 0x3244158ea682f7 0x2784449888500f6 0xb3c049858b0382 0x2f8c2ef8b0b0dc6) (w 0xe941b8803119da 0x177c4a6846b06ae 0x2f8c20384410dc6 0x189c44b403199da)))) (q (q (q (w 0xe2416781c10226 0x53c035807b0446 0xcec01881410212 0xc60bd86eb064a) (w 0x224a049c1f31299 0x28f4213807b0b96 0x21d40e6880709de 0x24c59a834d0d2e)) (q (w 0x22b476888c1080e 0x24e49e8ced17c6 0x734399827d1479 0x28141a68697059e) (w 0x150c0798cd30516 0x101c1c2840715ba 0x1bac01883250126 0x24e0b688288063))) (q (q (w 0x411a018cac10061 0x33bc3138995056e 0xc6375803112f6 0x8c2084c1d514b1) (w 0x90202fc05f0406 0x2282089ca371abe 0x2c624f84a70162 0x1acc33b865d0015)) (q (w 0x17b20a7c6910d12 0x5ee36f86d91432 0x4a101c281167d 0x88e26b81010c22) (w 0x5cc5388b371209 0xa0626b8d8b1a6a 0x45c3548a090025 0x184427d8e6f1eea))))) (q (q (q (q (w 0x1b8c26b810d0276 0x5362d7814c822f 0x74658581d11209 0xa2e0ea8a0b06d9) (w 0xade31881d11379 0x53a167c4491081 0xd720a7cded0ca2 0x5a192c6591472)) (q (w 0x26520e4c36b0392 0x267219dc9c90a82 0x10f428e43559776 0x37b4386814e86bb) (w 0xc920a7c5e9080e 0xae632c83690572 0x196447d85ed13e5 0x12845278e8e864b))) (q (q (w 0x2440398196870b 0x6340c94073a01a 0x246082816b17ba 0x40ba082c6e30295) (w 0xe8c1de414b86ee 0x2a5426b84fb1c5e 0x1104819818d9332 0xbc473741978a6a)) (q (w 0x266471784f72076 0x1ad438688bf0a86 0x19446f683690aa2 0xdde29a86c91526) (w 0x176c31282791295 0x4c1e189c70f22 0x13dc07381010446 0x2a5426b84fb1c5e)))) (q (q (q (w 0x36ba13cc5351332 0x14bc482439d8a5e 0x22821dece6f0a2e 0xbc47438bc50382) (w 0x6540b083bd023a 0x1b8c56986111a66 0x162c160836b138e 0x23744a5887106f6)) (q (w 0xae45c8864513ae 0xda447d8e57064a 0x26f413c8543117e 0x14d44ea819706ee) (w 0x4d424541979366 0xb3a13cc15f02b2 0xae61b5836d0e3a 0xb3e76582f115e5))) (q (q (w 0x1e04662887f1a25 0x854318834106ae 0x45c46e82cf1312 0x9e443882b9138e) (w 0x1a8c36783c3137a 0x13ec27c894b0d42 0x22fc26b810d0742 0x65c2a085471332)) (q (w 0x26620cbc5351366 0x46c4ea854b08e6 0x1b445f4215832e 0x65e37d8197042a) (w 0x405210ac0910025 0x101c0a786511dba 0x96c189414f8d96 0x12f404a80c484b7)))))))) (q (q (q (q (q (q (q (w 0x12a204ac5ed035a 0x3a3c0b3845d1742 0x28841be81870316 0x21bc2e38a4b0f16) (w 0x2cd437f858b10f2 0x155c00540c5869a 0xd2c3d641ad8ad2 0x15a40054279868a)) (q (w 0x5ce1408b3102e6 0x5ee30e901502f5 0x1c7c26683c504dd 0x29744fe84e909de) (w 0xae67ba800a8503 0x144a167c5ab1d49 0x1aac35a843d0802 0x17bc5498c9b0ada))) (q (q (w 0x3c6a1bbc3690ca2 0x14454c437d8d32 0x1460708ecf0d7a 0x386373859d12e9) (w 0x11c0638ec91549 0xe247dc827304ea 0x11e2628d05075a 0xef62fb8f4d1479)) (q (w 0x176c5fc801d03f9 0x4a00ec36d0c4a 0x38bc11141fd8a5a 0x1440dc436d9b52) (w 0x15e4080848a80a3 0xbc20dcc13b02ba 0x135c1e881df0006 0x88c3fe40038dbe)))) (q (q (q (w 0x1b3c00183e105e2 0x4441f641df89ae 0x245448d80128447 0x266454a84d70746) (w 0x2cec45043d98102 0x162c08c88dc87d3 0x31c400941198af6 0x379a1f6c13b1bfe)) (q (w 0xbb2200c2c1063e 0x185435642ed8b56 0xe8c0c6814f202a 0x106654a899909ae) (w 0x72427b83e51379 0x6dc34643e58ace 0x10f45098f990a2a 0x17bc328861505e2))) (q (q (w 0x41644de80e30446 0x19e446e837b1876 0x106443883e5120a 0x252c45f8a9510ca) (w 0x266426b8735138e 0x5146958e0e81c7 0x1b3c73c84fb02ae 0x3aac4de80e70446)) (q (w 0x4ec0dc8871002e 0x1db451089fb11ba 0xd3459a887910de 0x266426b80e313aa) (w 0x271c4a589b3117e 0x22c34a893881c7 0x2e1c0b3816508c6 0x28840c3818b09de))))) (q (q (q (q (w 0x209c412878b14ba 0x3cc25385c3105e 0x3ea1f2c58b037e 0x55411e8cdd0066) (w 0x1ec82986af075e 0x11a40b44033880e 0x8a43288a931bbe 0xd0416d8901137a)) (q (w 0x3ee45f80f309ca 0x8f466e802f1a15 0x414c35783af05e2 0xbe203807b0066) (w 0x81c08f83cb0bf5 0xc1417284ef1c52 0x1f343b68a5d0606 0xd0c07d882f104e))) (q (q (w 0x129c1f285c30692 0x162c1bd802f1142 0x65c33c88dd037e 0x3cc160896f139a) (w 0x228207dc9b3117e 0x28f4213807b0b96 0x1a6410383fd0c1e 0x10c42778b8711be)) (q (w 0x209c42281cd100e 0x2cd4227869710ea 0x101c07d89d5069a 0x22fc07989cd032e) (w 0xfdc5b040fb9366 0xf1434c84c70c1e 0x2bac2778b870796 0x277c3e288450f7e)))) (q (q (q (w 0x5a607982c10ee2 0x1a3433e8297074d 0x2a4c6ef857108d2 0x8a611485ef0ca2) (w 0xd04114834d13a9 0x80431589bd02d2 0x139407d887100d2 0x27340cb873501c6)) (q (w 0x252c4d98989117e 0x29ac3df40e3938e 0x68c0558fb081f7 0x10e4420851b034a) (w 0x8143ae875f0f62 0x176c1608189040e 0x303453588488313 0x2db4074818905fa))) (q (q (w 0xc9c33180fb05ce 0x11a423a82570d1a 0x13e40e681e1094e 0x11641f3823d1142) (w 0x122c00a8111012a 0xbc4311857b0bda 0x884142811d026a 0x7ac00183d1137a)) (q (w 0x65c20383a303be 0xb044c4896f139a 0xd3436f894b138e 0x23740df817b13aa) (w 0x26cc07189d7143a 0x1347054095917e 0x5ec36f86cf0006 0x2f5408e8d208007)))))) (q (q (q (q (q (w 0x26f457c905907e6 0xd3404a88710006 0x262445f817b13aa 0x275c36f894b138e) (w 0x11141d7400381c6 0x1ac110404d880e 0x3862035c23f147a 0x15ec2f6882b1b2e)) (q (w 0x78c17389f30f7e 0xb040cb806b039a 0x11204ac4071296 0x81409283fd00ba) (w 0x306c008875f0152 0x373c0b381630886 0x2bdc3f88647030e 0x200c404883f0f16))) (q (q (w 0x188c0ed81d9101a 0x24042ed8e290792 0x7ac1a68095137a 0x23740df804d13aa) (w 0x27340cb8407156e 0x3cc4a589c712de 0x1f9c4ea4011917e 0x26f40b48341069a)) (q (w 0x21c410c82010c56 0xc4cc80f30022 0x65c4e380e313ae 0x26cc4c488bf139a) (w 0x6dc0d940039296 0x405433784110d1e 0x462038999031a 0x170c4de890d104d)))) (q (q (q (w 0x4427280f303e6 0x2284078858b094e 0x65c33c802f11ba 0x10544eb89b3117e) (w 0x28e469d81ba8023 0x194c05b825702ea 0x83403d848b0caa 0x28f458585f70072)) (q (w 0x26f41e183b3047e 0x10c40e684cf099a 0x1a5c2758e2909de 0x4ec0dc899901e6) (w 0x201c41589fb11ba 0x21bc43a88771442 0x444ea834d166a 0x65c203841513ae))) (q (q (w 0x464d988bf139a 0xe626b901506d9 0x1f14567818310e5 0x6fc1bd8e87060a) (w 0x300c2bd88dd0786 0x18540d988f7023a 0x26f401c84111cde 0x74430889d7056e)) (q (w 0x2a5426b817b10ca 0xb044c488bf1332 0x1c4c4de40398dc6 0xe427280f303e6) (w 0x7f201cc989117e 0x135c30881d10446 0x22c0438c80808b 0x1760318bdb009b))))) (q (q (q (q (w 0xebc346827513d1 0x17445084bd075a 0x2c840c3816302ca 0x1ef43a9896f139a) (w 0xd340f387bf0f12 0xb040ea82bb13ae 0x43c4f4405d837e 0x39c6bc86a31ea2)) (q (w 0x12d446e800b00ba 0x19b47038a1d1cfa 0x26f40ea82bb13ae 0x22fc0cb84d7008a) (w 0x1764ea82c11366 0x275402e831d1331 0xc00888710072 0x26cc4c488bf1296))) (q (q (w 0x23741c480fe8007 0xe617d80118136 0x228410f82731979 0xe943958a8b06de) (w 0x31dc4ea857b13ae 0xe46698051029a 0x1ccc70a8f2b05a2 0x266404d88dd0712)) (q (w 0xbec4c488bf0172 0x405432c40398282 0xafc5598bc880a3 0x56c6a78bcc80bb) (w 0xb9c073842d0af2 0x21bc3b68a2100ba 0x26cc4eb8b3510f2 0x1b9c26b8e6f0f22)))) (q (q (q (w 0xd3470b857b0282 0x75402889d508ae 0x1e440228e6f137a 0x3ac37388bf09ae) (w 0x5044d98039208a 0x26f40ea869680bb 0x9d413686a9194e 0x8dc39989d50682)) (q (w 0x3cc04d88dd19a6 0x3ac822805d1332 0xc17d81410072 0x262445f81971366) (w 0xebc1ac834e8007 0x46c20383ad0d82 0x1d3c4ef403998c2 0xd344a58039044e))) (q (q (w 0x1bfc2398999117e 0x46c4ea808f13ae 0x26c46e405d8006 0x25617d80e1011f) (w 0x190a01cc4150071 0x167409d8c6b1eea 0x15ec68140a98236 0x1d9c331800b0e82)) (q (w 0xc140fc811d0c2e 0x2a446e837b0606 0x177c0d489d70dfe 0x1edc4de89f91442) (w 0xe411389df0776 0x252c02e82c10dc6 0x11cc1a68999012a 0xc08d89d518c2))))))) (q (q (q (q (q (q (w 0x17e2001c989117e 0x1a9c35c8efd03d2 0x104c7378da10026 0xe60a086e70b32) (w 0x1f843d8827b0441 0x47c0b2815b0eba 0x21a40c3811d024a 0x234043878d0f12)) (q (w 0x290c3db87bf0116 0x1a7a02ec2c105ce 0x356c1d381f7000e 0x3cc450805d0682) (w 0xf64017836709ca 0x252c1bd8a4b13aa 0x90c4e6896f032e 0x6fc2038a3d039a))) (q (q (w 0x23744eb858b117e 0xbe00180810a4a 0x1b9c1048b051ee5 0x90c51e802f0282) (w 0xbe0018081080e 0x27a41e386a71a99 0x1b7c22283a7168a 0x1c6c58e9a80bb)) (q (w 0x9c402e81eb0442 0x204121802f0962 0x2372003c003080e 0x30ec80a837b12e6) (w 0x93c4de90590392 0x21c44a58003117e 0x4740dd88dc805f 0x3fb461d8bd506f6)))) (q (q (q (w 0x1edc6f689f90a52 0xa6414b89df0e1a 0x1c1c7fb83411b36 0x19446ad86910d12) (w 0x3cc5f489bd0bde 0xc45f802f1332 0x21c44a589c713ae 0x2662017c9b3000e)) (q (w 0x26f43b6824f13be 0xd3459a801710f2 0x252c438802f13aa 0x1c4e38003117e) (w 0x2b42017c9d71366 0x5043c88931028e 0x58c00e405d8dce 0x62c132816702ca))) (q (q (w 0x20f43c48ad7030e 0x1ef43df83cf15ee 0x3cc174828b0f6e 0x334c017401d83aa) (w 0xfb406d8578810f 0x275406288dd0e66 0x1744cc80f3010e 0x50459d88a10386)) (q (w 0x25bc0cb89d7005e 0xc20e88bf139a 0xbe4d98007138e 0x1f8c1b988450c9d) (w 0x191c3248c3b05aa 0xdac82c8625069a 0x5ec4de88dd13aa 0x22fc272824f143a))))) (q (q (q (q (w 0x1761608003083a 0x7c2043c4451ab5 0x12ac7f483db0056 0x4741678731120a) (w 0x27e461d8bd506e2 0x21c4ea846d0f6e 0x26640798219137a 0x13244a5887100ba)) (q (w 0xc45f8007005e 0x1012003c9c71366 0xae1ed8fe900ee 0x28f412182130aa5) (w 0x3662017c4070102 0x3dd45378d9b0b5a 0x17657886e30276 0x135c365891b15a1))) (q (q (w 0x14aa043caf11386 0xc140fc811d114a 0x10043db89f90606 0x26640f980f3137a) (w 0xdec52589d5010e 0x22fc4a588710582 0x46402e88dd0dc6 0xbc4d9840b13ae)) (q (w 0x2a8a017c003000e 0x504340852b0d72 0xbc043c40b0dc6 0xbe001800700ba) (w 0x374c35c8d9b1679 0xbc045c3371726 0x1e00180070816 0x252c0de814107d1)))) (q (q (q (w 0xd344de8219003a 0x50c4ea82d7044e 0x46c63088dd120a 0x25bc0cb81531772) (w 0xa44cc80f3139a 0x271c45f8003000e 0x1c25f8e6b13ae 0x1bf4568401d8006)) (q (w 0x12fc00e8af110fa 0x2f1a001c003000e 0x2e8c15282af06ae 0x760478998800f) (w 0x5740ac80fd0915 0xbc42458b468053 0x10c2017c029026a 0xa047ce8f149a))) (q (q (w 0x1ad41ae402f805e 0x326c69d89050d56 0x23ec5ba85ef0ca2 0x17c335409586d2) (w 0x1d4c39182df04f2 0x1f2452e89fd0502 0x1faa02fc62b0f8a 0xf143c382d906fa)) (q (w 0x18c31587371b56 0x118450040a9894e 0x18c25380a916b2 0x257a054c6ff0c56) (w 0x15e446e40b99a76 0x2fc408689d51716 0x271c1d0894b0402 0x31f422c864c818b)))))) (q (q (q (q (q (w 0x714143857b1a76 0x1d6c3c9884d0152 0xdc41ba87630f62 0x199c047805f1876) (w 0x2544ea86ff0db6 0x25bc0cb819b0276 0x26f41008181139a 0xb04062899900d2)) (q (w 0x252c01789c710e2 0x17e4c480030742 0x23745c5837713a9 0x266403489bd00be) (w 0x21c410082c1018a 0x271c00183a11296 0xc9202fc02f1312 0x12b2034c61d0ada))) (q (q (w 0x170c1e283fd07ee 0x1fc44158787085e 0x1f143e487cb14ba 0x70425380630c56) (w 0xca40e98004811f 0x20bc3d3876d0462 0xb540d0811f0b86 0x7040478c3b17aa)) (q (w 0x8043158063094e 0xaf47c040058582 0x164cc80051142 0xbc4047c09d1b1d) (w 0x2d453e85ed026a 0x111c36f810d09ae 0x21c403489d5000a 0x111c46e8b911296)))) (q (q (q (w 0x140c017805f13ae 0xc4e6896f032e 0x2b42002c989138e 0x26ca02fc76b1a12) (w 0x5f40014005800a 0x9741ba8248813b 0x1894122801704fe 0x26641bb89bd130e)) (q (w 0x6044e689d517e2 0xc1d088711296 0xac4de4017805e 0x26645558be9028a) (w 0x197c073810d01fa 0x5c5c588dd0276 0xb044eb89b310e2 0xbc1d0894b0402))) (q (q (w 0xae0028003138e 0x26f40ea86251d6d 0x1aa435d8d3b19b2 0x16c0b58d231bca) (w 0x2ce4301815715a2 0x4ec4b9865f0056 0x275c00b8b8b11ba 0x80416088711366)) (q (w 0xbc00183a11296 0x2a7200bc9c7000a 0x5c463b8c070956 0x2743018ad109be) (w 0xbb4398865f120a 0x140018017083a 0x8ec2d2808e8057 0x34cc03b85dd137a))))) (q (q (q (q (w 0x4d409f82f117aa 0x111c4cc802b023a 0x21c400b86df02e6 0xc01783a11296) (w 0xc0368005138e 0x75417b88a0800b 0x25448289bd093a 0xc0cb88fb16ea)) (q (w 0x25c200bc13b000a 0x1d4c443822b0406 0x2d7c3e487cd0b12 0x734172891f11ea) (w 0xe5438f86450bee 0x2b3c4fe82f50e46 0xae37f82c10db6 0x21fc5bb828912e1))) (q (q (w 0x17f42ef802b0f8a 0x23e09d80b88057 0x11641208dab1401 0xde41ba87b1011e) (w 0x26f4585802b06e2 0x140c03184a7004a 0x1437189cd12de 0xc0cd89b31312)) (q (w 0xbc16086db1332 0x960cb89d50dfe 0x41404b8d331b6d 0x23c26e838d1472) (w 0x2662015cd3b120a 0x5e0018bf1002e 0x135c08b8e6f1a91 0x642047c6e31eea)))) (q (q (q (w 0xab40638d3306ae 0x3b6425e809900ca 0xaf4684802b12ba 0x2282015c13b093a) (w 0x5c047802b004a 0x275c1d0894b10e2 0x26240028003088e 0x5e09d802f1366)) (q (w 0x19a42518f5b0e81 0xe72012c855007a 0x2414214819515a6 0x9423d84a10ada) (w 0x2c6c18287e9023a 0x21fc0738ddd1a5a 0x1c4c02187c50fda 0x75431883c90212))) (q (q (w 0x26f4160837b0b16 0x7cc4a5887113ae 0xda447d80691332 0x65c2818bf119a6) (w 0x1b8c2fe89cd12de 0x5da012c003000a 0xc14161811d10c6 0x1e9c3b6883913fa)) (q (w 0x129c443887f0f9a 0x7545bd89fb06f6 0x2412015c2c10c62 0x19b473e80b5096a) (w 0x275a01ec4d70dc6 0x252c438803d0056 0x43402283a1137a 0xc00289cd032e))))))))) (q (q (q (q (q (q (q (q (w 0x5c46e802513aa 0xae4c489b3005e 0x27f446f891f0e45 0x7fc250887f14ba) (w 0x2e2c5bd89fb0dfe 0x45201ec31f0582 0x65c01e89d71c0e 0x944ea8005139a)) (q (w 0x237401589990136 0x26244d9802f002e 0x392200bc00300da 0x156472b8fc30cfe) (w 0x23ec0f98dbf1b36 0x962058bf106d2 0x1c143e68ed70a55 0x2e2c4fd81f9110e))) (q (q (w 0xae1bd840b0dc6 0xb04015802513a9 0x275c043894b10e2 0x1402e88dd0006) (w 0xe01789b3002e 0x2b42012c40b0115 0xc611887d124e 0x5c578840b004a)) (q (w 0xc62001c6fb000a 0x2d7a002cf55095e 0x140200bc1e50d26 0x2341ff40258d46) (w 0x177c10886168057 0xf6203825a805f 0x1202021c5d312bd 0x239c80440458932)))) (q (q (q (w 0x17643286890d22 0xe441528cdd0751 0x1b744e34069956e 0xe441608d1916e2) (w 0x161c7b088dd1296 0xc4d389890af6 0x275c03488dc810f 0x552045c5850b0e)) (q (w 0x1254029408d92a6 0xc7c1984053969a 0x57c08886c6811f 0x3a0c064409582ba) (w 0x17a4450849f00f6 0x209429a8ebb0b92 0x22c2038b170e36 0x237422088bf037e))) (q (q (w 0x2664d889890cf2 0xd9c0fb8c47077d 0xbbc58281f6813b 0x20451e809d065a) (w 0x101c4d387350132 0xc271814f0cf2 0x211c25182828133 0xfe429c881517c2)) (q (w 0x25bc4c488510b06 0x1440fb409d934e 0x2043be8a3d05de 0x275c11289c7013a) (w 0x26f445f81bf0132 0x53c220808b11ba 0x138c4d384070cf2 0x194402e40518006))))) (q (q (q (q (w 0x75c284405d8bde 0x1edc40c8841039e 0x26f431881e7045a 0x237415888bf00ba) (w 0x25bc18f8769011e 0xc4d384e3139a 0x269c2c2902f1312 0x19e446e405d8006)) (q (w 0x1edc4fc8a2112aa 0x93c4de831f03ce 0x174817800309c6 0x17600189a70b0a) (w 0xb0418f82010f55 0x1b847bf833c8133 0x93c0438850813b 0x1f2c82c8b7d137a))) (q (q (w 0x2744a5887117aa 0x37f411288bf138e 0x2a54028805d13ae 0x269c4ea803509c6) (w 0x1cc363405d8006 0x12143e1826280e7 0x2144286858d079a 0x27d451086c31056)) (q (w 0x151c59a886f10ee 0x275c2c2898912de 0x952043c003134e 0xb9c07c83d70bfe) (w 0x1924130877f0fb2 0x3a3c5cb84430ff2 0x221439089e11b92 0x2df43b689fd0fe2)))) (q (q (q (w 0x214440c8811102a 0x26244e6896f07f2 0x1bfc00189a70b0a 0xd5c64640a98582) (w 0x2a44e383e3147a 0x151403988a1094e 0x275c4c485350a6e 0x252c363801509ca)) (q (w 0x22fc08681550272 0x1ce2038ab7010e 0x21bc4fa8851039d 0x1b1c00a80730e46) (w 0x16144c4896f02aa 0x275c37f8003134e 0x2adc04388bf021a 0xd944f74015880e))) (q (q (w 0x136c5ee84ff0326 0x14d45b4407382d6 0x39425386a900e6 0x136c098816b1142) (w 0x43400a848b00f6 0xc4d385851312 0x21c45f89d70dfe 0xa200ac407156e)) (q (w 0x544cc89db1f9a 0x2adc4eb8087117e 0x26242038003134e 0x42c4368a3c802b) (w 0x27a2054c4070cda 0x305477683ad04e6 0x170c24f84a71142 0x271c42889f5104a)))))) (q (q (q (q (q (w 0x2a64c484070152 0x271c34a866d0e49 0x27f44fa88510a12 0x129c2e18827104a) (w 0x21c054807b1142 0x101c38c8547037e 0x5446e85871312 0x252a054c003134e)) (q (w 0x3aec4fd88a11ee2 0x27d45be8825110a 0x84c7d28ad0816b 0xf8c1218c4706ae) (w 0x2d442889c7065a 0x23742c38989080e 0x2d64d3810d02aa 0x22841d2818f0181))) (q (q (w 0x368c51381c106e2 0x101c05a8535035a 0x98a05ac8dd134e 0xfe451086c3079a) (w 0x160c5f088250a8a 0x70475d870116d6 0x2e637f8587094e 0x2d44cc89db0135)) (q (w 0x275c05c88a100f6 0x237405488bf068e 0x269c4b78989002a 0x2544cc40158006) (w 0x2d63ea89e48153 0x1bfc05480c18a82 0x31655b89d70b0a 0x3264eb8a05117d)))) (q (q (q (w 0x32450680c11331 0x23742c389d70dfe 0x101c00a8081018a 0x1a22060c003134e) (w 0x101c3368f2104d6 0xb2c27985328193 0x15402c817902b6 0xe2c3a18221001a)) (q (w 0x9ac1368689074e 0x32417781f7049a 0xe6c48283df0e22 0x28f41218003049e) (w 0x7ac203877d0102 0x312c4cc400d868e 0xd1c45f8547001a 0x31446e85870182))) (q (q (w 0x269c20380150102 0x3602e87190006 0x2d200ac0991295 0x15044eb85850dfe) (w 0x26645c088be80ab 0x1542c2872b00b3 0x2d600189a713ae 0x3064de824f1331)) (q (w 0x15ec2c2845513ad 0x1c8422d8112818b 0x36e43787b7104a 0x98c59f85450db5) (w 0x1b0c472850d090a 0xde41ba80db13ea 0x38616086ff1882 0x14340fc83711255))))) (q (q (q (q (w 0x27e44fa83d5142e 0x19b44de8d5f0f6e 0xb045b889c70216 0x38e4c48003134e) (w 0xfe43158a5b0029 0x161406289d7138e 0x5600189a70af6 0x252c438876901c1)) (q (w 0x266408681550272 0x275c0438055117e 0xc4d3898912de 0x151c0e187a481cf) (w 0x3fc415e88bf1142 0x5407380e9956e 0x39e4c48003134e 0x22fc078cb911295))) (q (q (w 0x23744eb8087011e 0x3e600189a701ce 0x228407dc2bd04a5 0x27d44a588251d76) (w 0xfe431588510132 0xc4d385871312 0x3e0405988be81fb 0x3e407e89c71c0e)) (q (w 0x269c07388dd0b0e 0x12dc45040b38006 0x20544a587f101f6 0xfe431588510132) (w 0x26600189a71312 0x382071c31f01c5 0x386160831f16e2 0xfe431589c51c45)))) (q (q (q (w 0x1b1410b89c701cf 0x22840b684a718ee 0xc4c02f81f91052 0x252c09c838917ce) (w 0x22fc4cc810d01c2 0x25bc4eb808700aa 0x269c00a80b300b6 0x271a070c9890006)) (q (w 0x38455b80991c0e 0x13fa00ac989002a 0x1a8440883c30672 0x271c002885113ee) (w 0x662002c989134e 0xd9404b83711c02 0x143729045062e 0x254c56884db05a6))) (q (q (w 0x2284086806500e2 0x2e445f89991296 0x21c02a86ff011e 0x16c4c4896f13ae) (w 0x1600189a70b0e 0x38c4e38cf91295 0x23742c3800501fa 0x2cc00189a7002a)) (q (w 0xc7410580c0800b 0x22fc4a58871053a 0x147f88a5b156e 0x1d2c33180c5138e) (w 0x15ec2c388dd0722 0xc4d3858513ae 0x22bc7068d5c802b 0x1b1c05a40658722))))))) (q (q (q (q (q (q (w 0x2a403e80771142 0x3a400189a700aa 0x540028003134e 0x31a44a98b8080e3) (w 0x28144cc894b117e 0x269c4eb8055011e 0x132c06040558006 0x8043db842103ce)) (q (w 0xb0400189a70e52 0xd6c4504087863e 0x127c2618645117e 0x381c6ab86891f02) (w 0x2e4445f40a98cda 0x22840e087a50a8e 0x271c043894b01f6 0x1c446e80550152))) (q (q (w 0x540028003134e 0xe2c18a8998800b 0x1904568401583d6 0x2546ff80770d8e) (w 0x174002800c80ab 0x252c1c0822e800b 0x47403488dd0252 0x3601a89d5152a)) (q (w 0x271a02ec71502a9 0x20941b8838f13d6 0x22844a58ebb007a 0x110446e80330252) (w 0x22c00689d70cf2 0x2624002811d13aa 0x1ca006c003134e 0x136c0b580e50d52)))) (q (q (q (w 0x4340aa848b00f6 0x15042a38999117e 0xa3c45040338a6a 0x170417f84a705c6) (w 0x1db4510882b13c2 0x1c8c43c886f10ee 0x2adc4eb85850dfe 0x269c4c482c1080e)) (q (w 0x47400680330006 0x1ec02e403d800a 0xacc39589991142 0x1b144eb88bf0b0a) (w 0x83c1048407156e 0xf44a583890626 0xc4d38005023a 0x22405e403d801a))) (q (q (w 0xed41e6819f1536 0x27d451089eb048e 0x1fe4311877513fa 0x20bc41388250a8a) (w 0x1c046d1838516b6 0x228425381c11d76 0x4340aa805b00f6 0x25bc37f8a05117e)) (q (w 0x26642c3811d139a 0x271c1fc81290136 0x252c3a28003134e 0x101c00189a70252) (w 0x1b9477f848a80bb 0x101c02e832d0422 0xf446e81291296 0xc4d38989001a))))) (q (q (q (q (w 0x572006c005023a 0x3401ec081023a 0x80400b400d800a 0x5e16083f90c56) (w 0x278406982c710fd 0x110c5cb8a9b0f0a 0x944711405d8252 0x129c03183f90c56)) (q (w 0x216443f875480d3 0x14141dc87a90fee 0x279c120407187ea 0x288449483290e42) (w 0x1fb43f5876d13fa 0xb04038842f0fe6 0x290402e40738dfe 0x1ef4150829f0fe2))) (q (q (w 0x18c03981e71696 0x1a425387010e56 0x98c1cf40738b0a 0x3af45af81d306f2) (w 0x11ec33787f909b2 0x161416089cd12de 0x271c37f8003134e 0xfac2e7826680ef)) (q (w 0x28c81d40878d9e 0x177c3678087059a 0x1edc51087548113 0x1c43d481e710b2) (w 0x6c2038c2c107ea 0x4c81d80ad02de 0x14c03b8087059a 0x16fc09488dd023a)))) (q (q (q (w 0x161437f8071021a 0x2664367896f139a 0x269c4c489d713b6 0x271c2ef894b0006) (w 0x1c84324803a8117 0x24a43f8887913ce 0x1edc3de876d1442 0x1c404589bd03ce)) (q (w 0x26244a589cd12de 0x1bfc00189a70b0a 0xdd406d403b93ae 0xb0412880170cce) (w 0x14fa00bc6ff0b0a 0x1db45108b6d13ce 0x1c8c43c886f0f9a 0x21c10a80888117))) (q (q (w 0x1dc2dd89bd0096 0x237417d811d0c62 0x1bfc03889c70252 0x27342c2831f002e) (w 0x276c4cc810d12de 0x12e00189a71312 0x1cc45080910075 0x14c36286710096)) (q (w 0x271c17d89cd12de 0x14dc18f85bf002e 0x55429a82c50a8a 0x27542a388bf021a) (w 0x275c4ed89990cf2 0x4a446e811d1312 0x17200bc003134e 0x96405081fb08f6)))))) (q (q (q (q (q (w 0xdc451c838d16be 0x151c45f810d002e 0x25bc29a85370a8a 0x161418f82c1139a) (w 0x237433c89d50dfe 0x275c4ed89990252 0x22c00189a71312 0x25bc4eb85850dfe)) (q (w 0x4ac091831f139a 0x4a446e867913aa 0x1a200bc003134e 0xccc4e381b50af6) (w 0xaf463b8e071142 0x5c55b8391147e 0x262408e812911ba 0x2d6a00bc003134e))) (q (q (w 0x39a01dc3f90c56 0x22844e3804b894e 0x1b1402f81f9042e 0xe245f382c50626) (w 0x14e086815500b6 0x1662a0854700b1 0x3400b894b0976 0x271202dc005023a)) (q (w 0xcac3b1405d8c56 0x1344290885304b2 0x271c1318669208a 0x128c18981f900ba) (w 0xf3431f843106e2 0x288441589e11b92 0x16c391886f10ee 0x275c2c284bb0dfe)))) (q (q (q (w 0x262408e89cd12de 0x5c4a58003134e 0x12a02dc005001a 0x22842bd89c700c6) (w 0x1adc0fc87491ea2 0x352c370838b01f6 0x5c4a5805b0fa2 0x47400189a71312)) (q (w 0x40ba00bc00d000a 0x138c02a88dd0252 0x12e00189a713aa 0x48c4f3800105c1) (w 0x368a000c2c1063e 0x2cec5c080551112 0x269c4eb811d00b2 0x674096405b8006))) (q (q (w 0x266414d88b117a2 0x27841e6800100b6 0x1db44fa8a21100e 0x21e443788750f9a) (w 0x12c37f80590e46 0x27344b789d70b0a 0x1408e8003134e 0x404a000c017001a)) (q (w 0x2a54112809d00aa 0x269c4ea803509c6 0x29246ff80b68097 0xaf463b82ab0666) (w 0x16e55b8657147e 0x62c28381d30055 0x1db43c589f505ce 0x2e1c079880d1006))))) (q (q (q (q (w 0x22fc00a851f0996 0x271c0e08f81120a 0x228463b83b70ce6 0xb443a487471ea2) (w 0xe2c07d82bf0d6e 0x4a44a587d10dc2 0x16c46e85870242 0x4025871900b2)) (q (w 0x1408e800d002e 0x16fc00189a7139a 0x27c363841e8003 0x11ec2d980a1120a) (w 0x27344b78371172e 0x10aa002c19913ae 0xb941fa84a10042 0x1fbc54d806103a6))) (q (q (w 0x22040fd83090eda 0x27845af8123110e 0x14dc2a280051882 0x16144e6896f0a6a) (w 0xd2c1a286ff0582 0xd3445f810d0bce 0x26244ed89990682 0x275c2df808f11ba)) (q (w 0x2092002c003134e 0x1614253863f07a6 0x160c59f8dc6801b 0x1ec43ca800d038a) (w 0x1da462089c706f2 0x1bfc2c28989139a 0x29343aa400d93ae 0x161425380690c7e)))) (q (q (q (w 0x288c3e38b1a802b 0x19e456c8050802f 0x8600189a7152a 0x18fc29a81a70065) (w 0x22fc08685e70162 0x22144158999069a 0x101c1d2837113c2 0x27542c280010682)) (q (w 0x275c4c489db0042 0x90a015c003134e 0xc2c45081f900f6 0xac46e81291d76) (w 0x221c44287cd1056 0x27541d2837113c2 0xb044ed84070042 0x16144c480010682))) (q (q (w 0xae00189a713ae 0x228403d802d0119 0x20ac4cc8ebb021a 0x278446e88850136) (w 0xe941b883891f72 0x101c25d834d117e 0x41a0802b1296 0x269c4eb85851312)) (q (w 0x11ec00a402b8006 0x17c74a88a10142 0x275437f8bdd058a 0x276c4cc810d0cf2) (w 0x25c74a402d9312 0x5445082bd1af6 0x216c01681ad08f6 0x22fc00687b3023a)))))))) (q (q (q (q (w 0xd141a58005002e 0x19e44ea86ff069a 0x23c4ed88dd1332 0x41a089cd063e) (w 0xc4d389d71312 0x4e402940058056 0x3ee41d2400d9312 0x2aa200ac2bd012e)) (q (w 0xb62c285830726 0x288405e819f13c1 0x20bc412802d0eea 0x18c25381c11d76) (w 0x3446e80151142 0x6540cc8161010a 0x14dc2a28999021a 0x27344b785350a82))) (q (q (w 0x3637f85851312 0x16142c188ab1551 0x1dd40cf80bc805b 0x371c417802d1a4e) (w 0x129c0e08ebb0076 0x21400a88a100c6 0x4340ca819902c2 0x3d5c46e809b1332)) (q (w 0x3437f85851312 0xd141a5834d117e 0xac002894b0976 0x269c000834113ae) (w 0x24c63b402d8006 0x4e418983a5057a 0x22ac69340338712 0x129c0e0803b1b8e)))) (q (q (q (w 0xee37f858500c6 0x27f438f86450d15 0xdc424d89e110fe 0x5425983a5018e) (w 0x11ec01d88a1057a 0x237404d8999035a 0x22fc006802d0066 0x1bfc1a683450696)) (q (w 0xac002894b0976 0x41a089d70b0a 0x1600189a71312 0x23744e3812901f9) (w 0x252c32b82250042 0x138c54a88fd1fb2 0xc4d389d5006a 0x3600280010682))) (w 0xe444b68cc706a5 0x862bd858711ba 0x381c4508069138d 0x15ca1f11c6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116958684795600949),(1,14429388853),(2,9372062992111256739893),(3,10671595560),(4,52),(5,14631420108),(6,9150485848663186481205),(7,123709286219860),(8,74960152864916675955703848),(9,9798992004),(10,846777345796874381),(11,314474552489409740693448286249),(12,7895751451884929884213),(13,17114521721),(14,9150539910550412402742),(15,419244492735331102007930362238493387800582),(16,631424380373042950040881717335),(17,16979255381),(18,138003474981012),(19,62871669684270893469147278),(20,10537320488),(21,347129224140713271815062588404146951872553),(23,9076870067985376010280),(24,64987585124560023427915816),(25,103366375235741),(26,8322211925),(28,8449622213886526021672),(30,13489209367),(31,93696215411453565665189895),(33,5030594721826276589204261368414328),(34,74961702855364405363859576),(35,123707340488849),(36,1148544363044741160),(38,17613609726801645126155907480527446029),(39,927845989125062799),(40,626472622281770119363205333014),(42,1117009819066425464),(50,1148554259924770936),(51,15033172055),(53,8486322025807276703784),(54,15101255837),(55,9297983263149210411113),(58,9195003944),(60,1031434827398684712),(61,9731907624),(63,110511925633064),(64,13490004008),(65,7379346223155702169641),(76,42374172898438186352280717828271972374),(77,9150125539249365631007),(83,389300641935207681905832873525591345864708),(87,959366782899519542),(93,134155519828125),(95,1013428127954174024),(97,62871743390167550533894278),(100,9408974511706863632424),(103,76775940143999494851846229),(104,1040435979809374248),(106,124824616379946375282081811),(107,1040457421293019176),(108,1071982619355644077),(110,91270472073256),(117,127008022913064),(120,136349978918966),(122,1040457422434017320),(123,1144050660230627454),(129,139102516093015),(131,139649050722388),(133,1148544913942167752),(141,16980386007),(147,123707340038216),(151,125907840139428),(155,10671546500),(161,15101141032),(164,8412724213887370338400),(165,139104865755256),(191,1031421083302035496),(194,626472622282189014061867827320),(213,1139528365683712054),(214,121510330744989),(215,9408974508407322492968),(220,118211795476520),(227,110514207752337),(229,8120606761),(235,13134536689678197006341),(238,89467041253788350406893576),(243,11363649245956488470569),(246,38387158345452511361024053),(247,38386973832974676601004085),(248,774709854475821097),(249,139103724937428),(250,110512060006440),(260,100617059360808),(262,127005338427432),(264,127005875298344),(265,127004801294376),(269,13490241576),(270,819752450168766505),(274,140204713083111),(275,15099961385),(281,8412616103307057635356),(282,1040455223410761864),(284,8523422683383294500904),(288,4021840609816753848364),(289,96768164429864),(293,117107988775046),(295,15369674953),(303,93091014604860055328292869),(308,123703179010133),(311,32946918338680239438708780),(315,1067474069576982676),(318,100617327550504),(326,67),(328,17114497145),(329,215427258796971475661654056989),(330,1035937877672796214),(333,314468810091766587698415312928),(337,139104999874717),(339,20937876497287303352027812375535460393),(340,71947000835518941093781409164471451652),(348,9076766471448373223574),(354,990889235472162964),(356,140203236188200),(357,110514207752232),(366,102762273727453680422559797),(373,11141185576),(377,125909182554152),(380,1026930678418055222),(384,12987503193234671853648),(390,14295277608),(391,12282282143),(392,1040432131183132807),(394,1035945025035755694),(397,140203236532264),(398,562996686424023069),(401,824255500510396573),(404,93091900048576693099929641),(406,1040432131048800296),(408,572004985190408223),(410,9076838541687533264936),(413,9298194957618987671645),(415,9371981927318366920809),(419,17114046504),(424,1135003874664611893),(426,9372081013107238641757),(427,12685000861),(428,1144019320927789214),(431,66524547555349),(432,10067435560),(433,14295687208),(437,3984960646211910934569),(439,9298010295745312423989),(447,14295687304),(449,14295687315),(451,104465886756996),(455,124830114095201073207369768),(459,9408947485157673500831),(460,37782141979262745380798493),(465,14429511720),(472,8486470664937690030120),(478,584376917368210758812447309864),(480,140200014569512),(486,1720444885033271343),(494,123708817088645),(495,117112150016204),(496,1040457422299242536),(497,127005338173480),(503,9039863975001919627396),(504,69218825511269059859349636),(509,12617996332615961337863),(512,11363649243207575085076),(513,12027736547755672788998),(515,1450024),(516,127005875044392),(518,9076622334266440745000),(519,1040449724912951336),(523,963883583378350214),(525,8523364136588206456872),(528,232759024547746369773009944598),(530,37783433413493434687594525),(539,1540278906820091926),(541,15034138720),(552,1540282755446136851),(553,1026924629963341877),(559,9298194958170220077161),(562,9039760383413524357277),(563,1139528367697281054),(565,1108012517094187048),(566,93091900179181632183771165),(569,15101255893),(572,15101313237),(574,232759024658453856363122958367),(575,1144038014705762344),(576,9150598491986426708088),(577,1040457422299570216),(579,128452427041132916653998094),(580,140202833780937),(581,9799016488),(583,8265042131474853978208),(597,13758963885),(604,104465886789778),(617,100615448461398),(618,1139532216055480524),(624,1031421080818982952),(625,1139547059529613432),(658,14429708424),(669,12544348975607361216585),(676,881516071278012447527702995017),(699,1135030815384264860),(711,115465033918169381509677135),(715,123709756711071),(724,1013427578130604118),(728,9371648620261259255829),(733,130857387475110),(768,1022576860456655824562393112658),(772,29319919527918515348176916),(773,1139537163924217958),(774,140202833535135),(776,127008023134343),(796,81368692539408),(799,12987079838376689066064),(805,138552828133500),(807,886396201694690895436865437737),(811,17114456223),(816,1135037413527748797),(828,2072735),(843,37782326446705681499455508),(867,1116980128896811128),(875,1139537705760907317),(888,66527366291512),(893,249),(898,127007486189734),(905,30528513220555479965835284),(917,38388006895683748143276049),(936,3099179116718851145732),(938,115465919361883271307444302),(947,1108009218089869462),(950,3547445),(956,940927521757234823741596647469),(957,123709353959581),(958,140201625723056),(960,8458309562719169406249846012551209),(964,3514653),(967,3514655),(970,3318049),(973,17114259603),(982,1783483730447679532),(984,1819512527466643500),(988,371413446070785582392838266916),(998,3547447),(1006,3006791),(1007,391859900583944221),(1008,954848892909838389),(1020,14610298737421724516418),(1026,15101239501),(1029,954863736451006548),(1045,3514721),(1052,3416421),(1061,2941239),(1071,1860053722890649650),(1072,9371959417022582866041),(1075,8121016393),(1077,127007486189744),(1080,1116992766971650089),(1086,127008694149255),(1092,711654512695975969),(1096,8486515701484524347494),(1108,7895769480027804713045),(1112,1531277205459083284),(1120,7822239228153448603702),(1126,1139547060267827320),(1145,15101296847),(1154,1117012568181407864),(1167,2535563669436711720926666868187157),(1168,1098998719897116820),(1179,604183656060510382629311807620),(1181,314470019017617731374547206164),(1193,1116993323036344440),(1203,38388007003766291043885087),(1206,140200350531743),(1209,118211393167519),(1212,609136020865038153478327918729),(1216,1035953272043544681),(1260,140202833682591),(1264,1720444885033271358),(1265,14093884498192089145375),(1266,1540282755446382614),(1270,66527433252917),(1274,3383639),(1276,3383607),(1277,14093884498192760234015),(1278,3416445),(1282,4686035998005518393373),(1286,14295474312),(1288,1540282755446104086),(1291,93694961032856553415680031),(1295,140200350449823),(1299,38388006873161902319960095),(1303,9298113876332685008950),(1308,12819202207),(1310,96768030212136),(1311,1540255),(1314,1144053407936053374),(1322,215420307399721715249061290004),(1326,3416405),(1327,1117003218305491064),(1334,1139528367697477686),(1337,1108009217821393055),(1338,7896161326732369723446),(1339,240188780772708476631948460052),(1340,139103322161238),(1341,1148557009576886460),(1348,15101296841),(1349,1135011021691519029),(1354,139104663568468),(1366,77078171598925696362324088),(1376,8120623157),(1381,112713432350856),(1383,3416373),(1390,8486403079601895841820),(1391,1108012517295775942),(1397,3514709),(1407,7010478902823754031246),(1408,139104194699440),(1409,123709353918621),(1420,1144014369366941749),(1425,1062976521022120100),(1434,14020097521897922011165),(1443,10537205893),(1450,3449175),(1455,314473645684251975838515740710),(1464,255041944922841821394422276118),(1465,210474592351293612112073793541),(1470,3514711),(1480,1499293),(1500,15101288649),(1502,37783433354950489835978772),(1509,135252212441139),(1510,120960574365829),(1514,93695551301644764466978838),(1519,12544348966810663952413),(1521,8486403093895547002934),(1531,139103322054813),(1535,130855776870576),(1536,15101313169),(1538,9408979024645091754056),(1552,1040455223410835663),(1558,3468402264857574031380),(1566,1139534415213011092),(1571,963870386419851397),(1579,37783433354946641343717405),(1585,123709018448029),(1594,1540279),(1601,1112515566226948150),(1608,127008694263967),(1611,1035945576267300947),(1621,15101296785),(1627,215426352508435134311181918215),(1631,11812569247),(1635,9113547359708362563741),(1637,309521886043722871594081992733),(1641,2072759),(1644,1099004218328064201),(1652,9371972920119112179817),(1653,8412616104406569263134),(1654,8412616117600708796470),(1655,8412670170691841892436),(1659,9298185943824139755625),(1660,17114652855),(1670,9150598493085333971064),(1691,8486529194685113376822),(1709,139103590490300),(1711,93091014622876103306788905),(1715,108312969494662),(1756,8412670171246765342852),(1768,9150566960191495512184),(1773,66527366520888),(1774,14647097636781151133702),(1791,13490184327),(1795,17114652849),(1798,9408956492908697215096),(1805,67103316016415098771914884),(1811,115757857240823535854067743),(1814,15101313225),(1825,274853519318478454370626551814),(1847,1108003719927685270),(1849,302086991293749620346058063892),(1868,117108525678728),(1876,15385134050509878386741),(1885,12986944728737324982289),(1886,14647106643980540108804),(1888,125909182521477),(1889,16980386005),(1896,6715317451105015078933),(1898,1022421581635739802),(1901,1117016417411260536),(1904,66498779337650835523969156),(1907,110510986133639),(1910,114358941221000),(1911,14429905032),(1913,123708548612232),(1922,963883583378350217),(1927,124807321936022),(1934,14093884498193632993367),(1936,9408974511706863960236),(1939,9371981942711529709673),(1947,9371806280889344049310),(1977,1107986125325435030),(1999,905320291856646280),(2010,38386973855493776128262164),(2012,12819292332),(2028,140204712779959),(2030,11812511903),(2036,125907840344228),(2037,9408956494009484279928),(2040,1302685),(2067,232759024547746369773009969159),(2071,139104864895030),(2082,127005875339414),(2088,232727055492779409290515403421915832835597604177027094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfec28481d70ea1 0x20e45be840108a2 0x11f43e287cb159e 0xeac4de8371060a) (w 0x2644e38e070216 0x8401588dd0252 0x2e444a588710582 0x341a688bf068e)) (q (w 0xc4d38989000a 0x1082002c0010682 0x142006cc2d123e 0x275454a8005007a) (w 0xae00189a7006a 0xdec0df90510609 0x26f451f88dd0252 0xd0400289d51ab6))) (q (q (w 0x269c4eb85850002 0xac18f82c10006 0x43401282a2805b 0xb481740258ad6) (w 0xc2718025117e 0xdac4a5402593aa 0x8947ec8645138e 0x26f4015802514f6)) (q (w 0x138c54a8d5b030a 0xc4d389d5006a 0x9600280010682 0x26640fc81ef16bd) (w 0xe94506824306e2 0x141a084070102 0x1614000834d117e 0x9437f8003134e)))) (q (q (q (w 0x212c5ea402b8582 0x97a016c31f0c9e 0x203425282410eda 0x22c43048bbd1d7a) (w 0x409c0e28ddd1f6a 0x266426585410536 0x144b7819b00aa 0xb0437f8585069a)) (q (w 0x1ec43ca87ad063e 0x269c4eb802b002e 0xd144e6834b0006 0x27ea00bc001004a) (w 0x5c46e837b1c4e 0xc4d3802b063e 0xdfa00bc9d7004a 0x32a015c38314be))) (q (q (w 0x1f426182bd002a 0x266414d81c11142 0x252c01988dd0056 0x27344b789d7002e) (w 0x141a08003134e 0x4012834d117e 0x195c0d682c4802b 0x6b413b4017943e)) (q (w 0x381c79086890efa 0x4a401689c70cda 0x4344de801711ba 0x252c1a389a7049e) (w 0x26f200bc0031722 0xe5c1538e0d19b2 0x5b42328ed5138e 0x19415a82ab198e))))) (q (q (q (q (w 0x273450f896d0722 0xd1c39a8003134e 0x32016cb911296 0x150401688dd0252) (w 0xb0400b89990996 0x845c888711296 0xd2c45f8015068e 0x9438c834d068a)) (q (w 0x27340008341000a 0x1032000c003134e 0x1b94108831904fa 0x36080824a800b) (w 0x340ac401582be 0xc34363801786c2 0x1a9c77085d68043 0xc3408680bb02be))) (q (q (w 0x2d1a012c9b30abe 0xd1c067402d80ea 0x26f417983bc8067 0x1db442f82e70bca) (w 0x315c5ef880d1006 0x844cc84cb01e6 0x269c4eb83590dfe 0x27544a582c10006)) (q (w 0x9d445f83410286 0xeb4197836f04da 0x26cc20383af0296 0xc6c03540218002) (w 0x2a2c1b7826d0042 0xebc1d6832f0296 0x8600089b3080e 0x9400380331331)))) (q (q (q (w 0x26cc00189a70042 0x23cc6e840078002 0x122a010c5970bae 0x444cc40258266) (w 0x1e00382fb06c6 0x2622008c12f07e1 0x44d98143000e 0x3640228026800f)) (q (w 0x198c15e84c51956 0x29c3a089bd1142 0x1e3c44381e70652 0x1f2c3e680ef159e) (w 0xdec50b8a550f8a 0x15ec68688dd0252 0x275423c86ff069a 0x27344b7814b100a))) (q (q (w 0x1c1138003134e 0x9e45f80011366 0xf7c77040339296 0x2f3440288f30bae) (w 0xcc74c855f021a 0x248201dc0011366 0x844828c4707de 0x2c0c2af880511e6)) (q (w 0xc01d8027021a 0x8600089b31296 0xee4028feb08f1 0x844eb80011366) (w 0x22fc7f880ce8043 0x26cc00382270732 0xd44a582c10002 0xc4d380211332)))))) (q (q (q (q (q (w 0xe4432b8042807b 0x15243fc40438b46 0x2064420853b086e 0x3b46ee82a9101a) (w 0x26f40ea86310e26 0x25bc5b889c70216 0x32dc5b98035139a 0x89c4a582c11312)) (q (w 0x266426580011366 0x1c00189a70042 0x10c46e4045807a 0x22fc022811d0252) (w 0xb0400382270732 0x844cc80351296 0x44d98003134e 0x26c4c44021807a))) (q (q (w 0x121a01ec02105f6 0x127c13780ab0cca 0x27f43c085d70e42 0x220c29a853d0a9a) (w 0x2784513825910fe 0x237418a83711f72 0x31d42bd8d0d1516 0x844b78479100a)) (q (w 0x1bfc1a6862b07f2 0x1f7c4cc8ec313aa 0xc4d38007044e 0x26cc4c488bf138e) (w 0x10e45089d70002 0x10c022c2bd008d 0x10e01080011366 0x9d43548b23126d)))) (q (q (q (w 0x20c822831104da 0x175c5e683df12a6 0x31d41bf880511e6 0x26240038edb003a) (w 0x44d9802105f6 0x27d45088d5e808f 0x1e843cf811d159e 0x1a3414e81dd0f72)) (q (w 0x26f433081d50c62 0x173424b849115be 0x11e440284810af6 0x1c1138003134e) (w 0x8463a86e51312 0x2372025c0011366 0x266401e83991796 0x26cc11380470096))) (q (q (w 0x27541a680210dca 0xc4d380010dae 0x262400388a100c6 0x44d98043008a) (w 0x7201ec8bf0042 0xbec4c4803b0c1a 0xf400089b30042 0x20147f58c00803b)) (q (w 0x845c8801c8077 0x13c57f84b8803b 0x168409c838902b2 0x3fa425581f08043) (w 0x2bac27685e3137a 0x11b46658e730f7e 0xf7429a84cb01e6 0x9c6868a891332))))) (q (q (q (q (w 0x1c11382c11c5a 0x22fc1a689a7003a 0x26cc46689d50dfe 0xf64eb80030002) (w 0xf44a580211c59 0x8600089b3003a 0xf6000814b1365 0x16f42bb802b0065)) (q (w 0x84716803d1772 0x275c00089b3003a 0x38b44d940218006 0x3432015c01d0002) (w 0x8425f802b18c6 0xae00e80011366 0x21f4382821d10d5 0x143c3a08607138e))) (q (q (w 0x1f347548b7d110e 0x285c26587c50f96 0x252c4cc812906f6 0x2ee45c8877b0b7a) (w 0xac46e85911c5a 0x845fb89d50dfe 0x44d98007044e 0xc4d389d7003a)) (q (w 0x3bb423b8d0c8043 0x1f42608e2d1956 0x44d98021003a 0x9c14989988057) (w 0x252c01588dd06f6 0x44d98007044e 0x22fc00189a713ae 0x44d98021008a)))) (q (q (q (w 0x1f3444389e28043 0x1c113837b142e 0x44d988cd13aa 0x269c4eb802b11ba) (w 0x8601080f10006 0x1e24183804d0315 0x1efc1b989f901aa 0x152c23682930f6e)) (q (w 0xd344cc84cb01e6 0x4a40a589d50912 0x27344b7894b0582 0x1c1138003134e) (w 0x8400e80011366 0x844ec88dd037a 0xe00089b3003a 0xc3cd838b070d))) (q (q (w 0x847168feb07ba 0x22fc00089b3003a 0x1f8402b8ee68007 0x11dc23780c3038e) (w 0x300460285771fd6 0x228403e803b1512 0x276425f841d0006 0x44d98021003a)) (q (w 0x2a245568e2c8007 0x26cc00e80210006 0xba000c6fb0002 0x182c4e440038dca) (w 0x763718c82800f 0x44d780311345 0x250400d894e8043 0x33e407589aa804f))))))) (q (q (q (q (q (q (w 0xbe0d5894c8057 0x2642019c56709a9 0x35c49f400f801e 0xa44522403b9326) (w 0x10e148899c807b 0x2682022c6ef0001 0x3ac023c97d0c5a 0xdc779404b8002)) (q (w 0x7d4206843b09a6 0x8440258081081e 0x50c4c0404b8dca 0x4025804d935e) (w 0x4f476084168097 0x10ec00284d3009f 0xc06b83350926 0xbcc00540518dca))) (q (q (w 0x50401c86e70ece 0x12c02889af1346 0xe60a1843a8017 0xc8400c82351285) (w 0x2040058001008a 0x405f80468033 0x14603682328097 0x7a029c001069a)) (q (w 0x1db44fe803f0ef2 0x2784443887f0f9a 0x33409a8e1b0af6 0xb04146848b00ea) (w 0x57c37f80010642 0x33dc025862d00a6 0x346758c3d06f6 0x135c3088c2114e6)))) (q (q (q (w 0x33a4371800b19da 0x400c80470036 0x1bfc2128050803f 0x400d8ce919da) (w 0xfc08d8cf6807f 0x11c005801f19de 0x640a480010032 0x66000804d0002)) (q (w 0x120c20380bb06a1 0x29e42d486cf003f 0xfe00c80010876 0x101c1d68f37075d) (w 0x6c2ef846b1922 0x2025c6e30002 0x2b044a1404d9582 0x401f80190096))) (q (q (w 0x1b456e40198016 0xc842398995063a 0x272201fc1430002 0x268c4a3803f0236) (w 0x2e0058019135e 0x4fc2458b470025 0x11fa00cc029026a 0x101c18683af08a6)) (q (w 0x12e3758000807f 0xb4269400b8016 0x6445640298052 0x1cd401f8066805b) (w 0x1401282ea80a3 0x140c0288a750422 0x2a029c0010016 0x33bc4f6405180a2))))) (q (q (q (q (w 0x9a402980510286 0x146000800b00ce 0x41c099848b01b9 0x14e10882c9000a) (w 0x9a4021831b007d 0x2c03380510002 0x4081801e807f 0x2c033803f0d9e)) (q (w 0x14027880a803f 0x29d401d80030926 0x28f201dc0010bc2 0x3f7465f801100ea) (w 0x259c4698143080e 0xa444ce803b001e 0x9a4281803f003e 0x3e000800b00ce))) (q (q (w 0x236c4b381af1395 0xd8c00b8947026e 0x22443058007061a 0x2c2818067001e) (w 0x106c0ad40078002 0x41c51e400b8282 0xbe2007c4070192 0x140c029894f0216)) (q (w 0x4602684e50002 0x441278081001d 0x3e000810309ca 0x134007802b004d) (w 0x37fc00a400f8002 0x108c18081948023 0x4740a8850d01be 0x1ec12181550426)))) (q (q (q (w 0x28e44658ebb1126 0x33b45aa882b0906 0x27843758881110a 0x428183a506e2) (w 0x17f4003800f0b0a 0x434026893d080e 0x16ec5ff8f04802b 0xd5c1f18671041a)) (q (w 0x13428188ad002a 0x941964015880e 0x562038015000a 0x90c0aa82130019) (w 0xf84203813700f6 0xe3c67688cb1126 0x2cd4395886f0dd6 0x16140008015140a))) (q (q (w 0x1342fe8007001e 0x37fc0068638802b 0x22b4502872b1196 0x93c0408239141a) (w 0x3c2c28015083a 0x5602685fd000e 0x2534108806f0dd5 0x4081804d002a)) (q (w 0x281401488b6802b 0x2504108830f11aa 0x13400785fd000e 0x28140164017802a) (w 0x6e4006800b1196 0x17f400380170746 0x134a007c04d001e 0x5400282eb00ea)))))) (q (q (q (q (q (w 0x5402689410422 0x122c6b38a3c802b 0xcc7378135080e 0x253436584fd09f6) (w 0xe8c00e800d0016 0x17f4007801509ae 0xb74391400b809a 0xbac3378f04801b)) (q (w 0x84467480d70006 0x253c37582110436 0x134000800b0522 0xbac03a880a8007) (w 0x2c49f8211000a 0x27f40064005809a 0x24f2006c54114ba 0x474211837101a2))) (q (q (w 0x21fc4f2863f13c2 0x15040068811104e 0x13432586ff008a 0xc0f685850016) (w 0x1437585fd000e 0x1600280230002 0x390a007c0810811 0x3c741e6858f0082)) (q (w 0x209c43f89e50c7e 0x28bc022800d1022 0x132c2c2864b0dfe 0x3c536893f03da) (w 0x17f40038005083a 0x16001804d0016 0x1bac32581f3008d 0x235401488b7140a)))) (q (q (q (w 0x2504108830f001e 0x17f40038003000a 0xe02680010016 0x1609d89730571) (w 0x22244608ed114ed 0x232c2c5807f168e 0xf0c01b849f000a 0x9c1658acb087e)) (q (w 0x103c2058db9127e 0x7401880f50102 0x2c02680030a06 0xe00085fd000e) (w 0x16000804d052a 0x1e6c24584e10025 0x260419f84070782 0xc00080050096))) (q (q (w 0x469b804a8017 0x1340058363049e 0x2814456400b8006 0x283401c804d1196) (w 0x14040800b0022 0x117c4f6802e8017 0x408180030016 0x1bc44be400b86c6)) (q (w 0xc8400580031346 0x376c4d0400f8002 0x4190800f049e 0x3e00580031346) (w 0x2502008c86712f9 0x2e005800f06c6 0xc00580491631 0x1344a3400f8002))))) (q (q (q (q (w 0xd7c45840138006 0x180443788030e46 0x1bac51784cb002b 0x1614009804d127e) (w 0x1bfc38c800b0002 0x160028039001e 0xc84198867908cd 0x3c002864b005e)) (q (w 0x1a5a002c00b0002 0x16c4461800f869a 0x5fc51e8323039a 0xd5417584070412) (w 0xd421d80811e4e 0xf443080f70dd6 0x2c02486e9133a 0x4e00280010006))) (q (q (w 0x108c20187dd0ea9 0x279431f858f0082 0x34408882710fe 0x7b42c286eb008a) (w 0x1c4ca8c970676 0x1c6400580010006 0x2262003c0130dfe 0x336439580a51f3e)) (q (w 0x3dcc78788b50d42 0x5fc4058fb90646 0x12c310899300f2 0x25ec04082eb0412) (w 0x219c2c284070016 0x1c0098001000a 0x1bac2a08014801b 0x42c2800d0996)))) (q (q (q (w 0x3600380130dfe 0x49c0008867000d 0x4006843b000a 0x36669864a800f) (w 0x160058005000e 0x1400180111345 0x3cc00740078002 0x8240e68323116e)) (q (w 0x101c1758a3d02fe 0x20402586211342 0x1344a088a9000e 0x268c005898f0002) (w 0xba002c003000a 0x2c002804d001a 0x1e00c80058002 0x24ec4a686631601))) (q (q (w 0x232c0df858b140a 0x149476888ad1182 0x204203893f000e 0x189c5f18d37015e) (w 0x6c4a7804b0c42 0x1344a38001000a 0x50c49e40078006 0x251c003894310ce)) (q (w 0x1e0008003009a 0x1b9c00189790915 0x2e00280070282 0x2a006c0811ddd) (w 0x1c0028eef0102 0x1400680068017 0x84018848e801b 0xc000800d0762)))))))) (q (w 0x12c00380050a06 0x2400081cb0016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h108 h116 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,Z1785,Z2600⟩,⟨⟨(R u76 Z187 76),Z3883,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z489 76),Z4018,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1353,(R Z2169 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z671,Z4106,Z671,Z671⟩,(R u96 Z1580 96),Z2386,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),Z1822,Z2649⟩,⟨⟨Z293,Z3915,Z293,Z293⟩,Z1194,Z2016,(R u121 Z2930 121)⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,Z1398,Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z743,Z4125,Z743,Z743⟩,Z1605,Z2417,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1039 u92 92) u116 116),(R (R Z1870 u108 108) u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z400 u80 80),Z3959,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1239 57),Z2055,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z548 76),Z4055,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1500,Z2341,(R Z3237 u59 59)⟩,⟨⟨Z786,Z4147,Z786,Z786⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2456 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨Z157,Z3835,Z157,Z157⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z2804⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1310 u58 58),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,(R u96 Z1538 96),Z2369,Z3328⟩,⟨Z921,Z1753,Z2541,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,Z1797,Z2607⟩,⟨⟨Z259,Z3896,Z259,Z259⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z496 76),Z4023,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1366 u59 59),(R (R Z2193 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z695,Z4111,Z695,Z695⟩,(R u96 Z1585 96),Z2390,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1007,(R Z1839 u44 44),Z2656⟩,⟨⟨Z308,Z3943,Z308,Z308⟩,(R u96 Z1216 96),(R Z2034 u56 56),(R u121 Z2934 121)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3204⟩,⟨⟨Z765,Z4131,Z765,Z765⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2424,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),Z2771⟩,⟨⟨(R Z404 u80 80),Z3964,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1251 57),Z2064,(R u121 Z2977 121)⟩,⟨⟨Z555,Z4060,Z555,Z555⟩,Z1517,Z2346,(R Z3260 u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4152,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1726,(R (R Z2460 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨⟨Z465,Z3990,Z465,Z465⟩,(R Z1314 u58 58),(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨(R Z640 u5 5),Z4092,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1542 96),Z2373,Z3335⟩,⟨Z925,Z1757,(R Z2562 u58 58),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,Z1808,Z2633⟩,⟨⟨Z284,Z3901,Z284,Z284⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z500 76),Z4027,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1387,Z2214,(R u121 Z3143 121)⟩,⟨⟨(R Z718 u80 80),Z4115,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1589 96),Z2401,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1013,(R Z1844 u44 44),Z2663⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,(R u120 Z1221 120),Z2046,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z539 76),Z4045,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1478 85),(R u101 Z2322 101),(R Z3208 u128 128)⟩,⟨⟨(R Z771 u80 80),Z4136,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1659,Z2428,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z411 1),Z3969,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1274 121),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,(R Z1521 u32 32),Z2358,Z3317⟩,⟨⟨Z896,Z4159,Z896,Z896⟩,Z1732,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3598⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3874,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,(R Z1336 u92 92),Z2160,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z650,Z4098,Z650,Z650⟩,Z1553,Z2377,Z3349⟩,⟨(R Z930 u81 81),Z1763,Z2577,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,Z1814,(R Z2643 u116 116)⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z505,Z4032,Z505,Z505⟩,(R Z1391 u92 92),(R Z2220 u108 108),Z3158⟩,⟨⟨(R Z723 u80 80),Z4121,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1596,Z2413,Z3488⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,Z1018,(R Z1866 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3952,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 (R u96 Z1226 96) 120),(R u120 Z2051 120),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z544 76),Z4051,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1488 85),Z2333,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z775 u80 80),Z4141,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2432,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z1905,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z437 65),Z3973,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1294,(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4083,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1530 96),Z2365,Z3322⟩,⟨⟨Z901,Z4167,Z901,Z901⟩,Z1749,Z2488,Z3620⟩⟩,⟨⟨⟨Z183,Z3879,Z183,Z183⟩,Z1128,(R u101 Z1941 101),Z2849⟩,⟨⟨(R Z481 u12 12),Z4011,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1340 u92 92),(R Z2165 u108 108),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4102,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1571,Z2381,Z3412⟩,⟨Z936,Z1773,(R Z2591 u116 116),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,Z946,Z1788,Z2601⟩,⟨⟨Z190,Z3884,Z190,Z190⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u120 Z2895 120)⟩,⟨⟨Z491,Z4020,Z491,Z491⟩,(R Z1363 u59 59),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z677,Z4107,Z677,Z677⟩,(R u96 Z1582 96),Z2387,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,Z1824,Z2650⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1206 u32 32) u56 56),Z2022,(R u121 Z2931 121)⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1403,(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z747,Z4126,Z747,Z747⟩,(R u96 Z1634 96),Z2418,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1040 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z401 u80 80),Z3960,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1242 57),(R u120 Z2056 120),(R u121 Z2974 121)⟩,⟨⟨Z550,Z4056,Z550,Z550⟩,Z1506,Z2342,Z3257⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,Z1712,(R Z2457 u44 44),Z3572⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1912 37),Z2806⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1311 u58 58),Z2112,(R u121 Z3039 121)⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R u96 Z1539 96),Z2370,Z3329⟩,⟨Z922,Z1754,Z2547,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,Z1799,(R Z2615 u59 59)⟩,⟨⟨Z261,Z3897,Z261,Z261⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u76 Z497 76),Z4024,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1367 u59 59),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z697,Z4112,Z697,Z697⟩,(R u96 Z1586 96),Z2392,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1010,(R Z1840 u44 44),Z2657⟩,⟨⟨Z309,Z3944,Z309,Z309⟩,(R u120 (R u96 Z1217 96) 120),Z2042,(R u121 Z2935 121)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,(R u21 Z1461 21),(R u101 Z2313 101),(R Z3205 u128 128)⟩,⟨⟨Z767,Z4132,Z767,Z767⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2425,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1892 101),Z2773⟩,⟨⟨(R Z405 u80 80),Z3965,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1265 121),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,Z1518,Z2348,(R Z3261 u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4153,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3866,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R Z2830 u56 56)⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,Z1331,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z645,Z4093,Z645,Z645⟩,Z1544,Z2374,Z3337⟩,⟨Z926,Z1758,(R Z2563 u58 58),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3719,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z972,Z1809,Z2639⟩,⟨⟨Z285,Z3902,Z285,Z285⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z501 76),Z4028,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1388 u92 92),(R Z2217 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z719 u80 80),Z4116,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1591,Z2409,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1014,Z1848,Z2667⟩,⟨⟨Z343,Z3949,Z343,Z343⟩,(R u96 Z1222 96),(R u120 Z2047 120),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z541 76),Z4047,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1481 85),Z2325,(R Z3210 u128 128)⟩,⟨⟨(R Z772 u80 80),Z4138,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2429,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z417 1),Z3970,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z593 76),Z4080,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1524 u32 32),Z2359,Z3318⟩,⟨⟨Z897,Z4161,Z897,Z897⟩,Z1734,(R (R Z2485 u80 80) u128 128),Z3602⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u120 Z2840 120)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R Z1337 u92 92),Z2161,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z651,Z4099,Z651,Z651⟩,Z1565,Z2378,Z3372⟩,⟨(R Z932 u81 81),Z1765,(R Z2588 u116 116),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,Z982,Z1817,(R Z2644 u116 116)⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,Z1180,(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z510,Z4033,Z510,Z510⟩,(R Z1392 u92 92),(R Z2221 u108 108),Z3167⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1597,Z2414,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3778,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R Z1867 u116 116),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z3953,Z353,Z353⟩,(R u120 Z1227 120),Z2052,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z545 76),Z4052,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1490 85),Z2335,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z776,Z4143,Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),Z2433,Z3566⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z440 65),Z3974,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1299,(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4084,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1533,Z2366,Z3323⟩,⟨Z903,Z1750,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3880,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1129,Z1958,Z2850⟩,⟨⟨(R Z482 u12 12),Z4013,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1341,(R Z2166 u108 108),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4103,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1572,Z2382,Z3415⟩,⟨Z941,Z1774,(R Z2593 u116 116),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1791,Z2604⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u120 Z2901 120)⟩,⟨⟨Z492,Z4021,Z492,Z492⟩,(R Z1364 u59 59),Z2185,(R u57 Z3117 57)⟩,⟨⟨Z683,Z4108,Z683,Z683⟩,(R u96 Z1583 96),Z2388,Z3449⟩⟩,⟨⟨⟨Z61,Z3758,Z61,Z61⟩,Z992,Z1828,Z2651⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1213 96),Z2026,(R u121 Z2932 121)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1409,(R u101 Z2307 101),(R Z3183 u58 58)⟩,⟨⟨Z749,Z4128,Z749,Z749⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2420,Z3512⟩⟩,⟨⟨⟨Z113,Z3786,Z113,Z113⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1889 101),Z2753⟩,⟨⟨Z402,Z3961,Z402,Z402⟩,(R u57 Z1245 57),(R u120 Z2057 120),(R u121 Z2975 121)⟩,⟨⟨Z551,Z4057,Z551,Z551⟩,Z1507,Z2343,(R Z3258 u128 128)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4149,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1723,(R (R Z2458 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3841,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1086 21),(R u37 Z1915 37),Z2823⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,(R Z1312 u58 58),Z2117,(R u121 Z3040 121)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,(R u96 Z1540 96),Z2371,Z3331⟩,⟨Z923,Z1755,Z2548,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1800,(R Z2616 u59 59)⟩,⟨⟨Z262,Z3898,Z262,Z262⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z498 76),Z4025,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1384,(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,(R u96 Z1587 96),Z2394,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1011,(R Z1842 u44 44),Z2661⟩,⟨⟨Z331,Z3945,Z331,Z331⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R u121 Z2936 121)⟩,⟨⟨(R Z533 u12 12),Z4043,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1470,(R u101 Z2316 101),(R Z3206 u128 128)⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2426,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R Z2776 u56 56)⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u121 Z1268 121),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,Z1519,Z2349,(R Z3262 u128 128)⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,Z1728,Z2463,Z3579⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3868,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1107 85),(R u101 Z1935 101),(R u120 Z2837 120)⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1332,(R Z2142 u58 58),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,Z1546,Z2375,Z3339⟩,⟨Z927,Z1760,(R Z2565 u58 58),Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,Z979,Z1811,(R Z2641 u116 116)⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z502,Z4029,Z502,Z502⟩,(R Z1389 u92 92),(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R Z720 u80 80),Z4117,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1592,Z2411,Z3473⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1015,Z1857,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3950,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u120 (R u96 Z1223 96) 120),Z2048,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z542 76),Z4048,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1482 85),Z2329,Z3211⟩,⟨⟨(R Z773 u80 80),Z4139,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2430,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u120 Z2792 120)⟩,⟨⟨Z429,Z3971,Z429,Z429⟩,(R u121 Z1280 121),(R u57 Z2083 57),(R u121 Z3026 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4081,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1527 96),Z2361,Z3319⟩,⟨⟨Z898,Z4165,Z898,Z898⟩,Z1735,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3610⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3876,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u120 Z2841 120)⟩,⟨⟨Z479,Z4003,Z479,Z479⟩,(R Z1338 u92 92),Z2162,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,Z1566,Z2379,Z3399⟩,⟨(R Z933 u81 81),Z1770,(R Z2589 u116 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z983 u81 81),Z1818,(R Z2645 u116 116)⟩,⟨⟨Z290,Z3910,Z290,Z290⟩,Z1182,Z2009,(R u57 Z2928 57)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1393,Z2222,Z3178⟩,⟨⟨Z730,Z4123,Z730,Z730⟩,Z1598,Z2415,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3780,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1036 u92 92),(R (R Z1868 u108 108) u116 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z375,Z3954,Z375,Z375⟩,(R u120 (R u96 Z1228 96) 120),(R u120 Z2053 120),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z546 76),Z4053,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1493 85),Z2339,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),Z2434,Z3568⟩⟩,⟨⟨⟨Z148,Z3830,Z148,Z148⟩,(R u21 Z1078 21),(R u37 Z1909 37),Z2796⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1300,(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4085,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1536,Z2367,Z3325⟩,⟨Z906,Z1751,Z2511,Z3635⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3881,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2858⟩,⟨⟨(R u76 Z486 76),Z4015,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1346,(R Z2167 u108 108),Z3105⟩,⟨⟨(R Z669 u69 69),Z4104,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1573,Z2383,Z3417⟩,⟨Z943,Z1775,Z2594,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1796,Z2606⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,(R u85 Z1156 85),Z1983,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z495,Z4022,Z495,Z495⟩,(R Z1365 u59 59),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,(R u96 Z1584 96),Z2389,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1006,Z1830,Z2655⟩,⟨⟨Z305,Z3941,Z305,Z305⟩,(R u120 Z1215 120),Z2029,(R u121 Z2933 121)⟩,⟨⟨Z530,Z4040,Z530,Z530⟩,Z1447,(R u101 Z2310 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z762,Z4130,Z762,Z762⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2421,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R u101 Z1890 101),Z2770⟩,⟨⟨(R Z403 u80 80),Z3963,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1248 57),Z2059,(R u121 Z2976 121)⟩,⟨⟨Z554,Z4058,Z554,Z554⟩,Z1510,Z2345,(R Z3259 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4151,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1724,(R Z2459 u64 64),Z3575⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,(R u85 Z1103 85),(R u101 Z1932 101),Z2824⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,(R Z1313 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,(R u96 Z1541 96),Z2372,Z3333⟩,⟨Z924,Z1756,Z2553,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,Z1801,(R Z2618 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3900,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z499 76),Z4026,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1386,(R Z2196 u59 59),(R u121 Z3138 121)⟩,⟨⟨Z717,Z4114,Z717,Z717⟩,(R u96 Z1588 96),Z2399,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1012,(R Z1843 u44 44),Z2662⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R u96 Z1219 96),(R u120 Z2045 120),(R u121 Z2937 121)⟩,⟨⟨(R Z534 u12 12),Z4044,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1475 85),(R u101 Z2317 101),(R Z3207 u128 128)⟩,⟨⟨Z769,Z4134,Z769,Z769⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2427,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,Z1520,Z2356,Z3263⟩,⟨⟨Z894,Z4157,Z894,Z894⟩,Z1729,(R (R Z2482 u108 108) u128 128),Z3591⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u120 Z2838 120)⟩,⟨⟨Z476,Z3997,Z476,Z476⟩,(R Z1335 u92 92),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z648,Z4097,Z648,Z648⟩,Z1551,Z2376,Z3341⟩,⟨Z929,Z1761,(R Z2567 u58 58),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,Z1813,(R Z2642 u116 116)⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,(R Z1390 u92 92),(R Z2219 u108 108),Z3155⟩,⟨⟨(R Z721 u80 80),Z4119,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1595,Z2412,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R (R Z1865 u108 108) u116 116),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3951,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1225 96),(R u120 Z2049 120),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z543 76),Z4049,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1487 85),Z2332,Z3231⟩,⟨⟨(R Z774 u80 80),Z4140,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2431,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z434 65),Z3972,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4082,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u96 Z1529 96),Z2362,Z3321⟩,⟨⟨Z899,Z4166,Z899,Z899⟩,Z1737,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3613⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3878,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u120 Z2842 120)⟩,⟨⟨(R Z480 u12 12),Z4006,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1339,(R Z2164 u108 108),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z657,Z4101,Z657,Z657⟩,Z1570,Z2380,Z3401⟩,⟨(R Z934 u81 81),Z1771,(R Z2590 u116 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),Z1821,Z2646⟩,⟨⟨Z291,Z3911,Z291,Z291⟩,Z1188,Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,Z1396,Z2276,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z741,Z4124,Z741,Z741⟩,Z1599,Z2416,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1037 u92 92) u116 116),(R (R Z1869 u108 108) u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z378,Z3958,Z378,Z378⟩,Z1235,(R u120 Z2054 120),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z547 76),Z4054,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1496,Z2340,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3569⟩⟩,⟨⟨⟨Z151,Z3833,Z151,Z151⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2797⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4086,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1537 96),Z2368,Z3327⟩,⟨Z920,Z1752,(R u121 Z2516 121),Z3637⟩⟩,⟨⟨⟨Z186,Z3882,Z186,Z186⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z488 76),Z4017,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1347,Z2168,(R u57 Z3106 57)⟩,⟨⟨(R Z670 u69 69),Z4105,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1577 u32 32),Z2385,Z3420⟩,⟨Z944,Z1782,Z2595,Z3684⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
