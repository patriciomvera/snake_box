import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 139654889193596) (lf 31338833174537) (lf 31338833174537)) (lf 630853) (lf 136904835916005)) (node (node (lf 9887797121271134789636) (lf 3211601) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 8855446076609772716176) (lf 140203773452495)) (node (node (lf 14295408787) (lf 3277179) (lf 14295408787) (lf 14295408787)) (lf 9224227824150620029082) (lf 6510305365) (lf 17114800375)) (node (node (lf 34636696870935) (lf 138549740404776) (lf 34636696870935) (lf 34636696870935)) (lf 125908377247941) (lf 140752589668568) (lf 141304358904033))) (node (node (node (lf 78582687194285503361908741) (lf 3309873) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957412) (lf 7449731143) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 3211615) (lf 96217938927759) (lf 96217938927759)) (lf 11879686313) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 47830836371463) (lf 86871082516496) (lf 47830836371463) (lf 47830836371463)) (lf 12685058221) (lf 12839366270349736509468) (lf 1121531563521933528)) (node (node (lf 53328528793629) (lf 1867876) (lf 53328528793629) (lf 53328528793629)) (lf 12027736550504854511622) (lf 13134550210374361710628) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3326269) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 1712209) (lf 68726792429613)) (node (node (lf 82208726765350394861289480) (lf 3359079) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12550824083) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 14496743560) (lf 116558702215196) (lf 14496743560) (lf 14496743560)) (lf 1432213954964602910) (lf 52232641437727) (lf 8389615725)) (node (node (lf 10773348927599370608644) (lf 125358553464916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 44535120453641) (lf 13208364209916567371846) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 132505178595529) (lf 1957999)) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (lf 1098977826827436180) (lf 15101272277) (lf 2056403)) (node (node (lf 4093911069) (lf 125354929586206) (lf 4093911069) (lf 4093911069)) (lf 1613893) (lf 140202699579599) (lf 1720444884831944766)) (node (node (lf 56627600613383) (lf 136354475212896) (lf 56627600613383) (lf 56627600613383)) (lf 7969930299079227113608) (lf 62129454243913) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (lf 57728186064937) (lf 14027432133) (lf 132506789404873)) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 5704933395) (lf 1080995317645164718)) (node (node (lf 12147990677) (lf 3391869) (lf 12147990677) (lf 12147990677)) (lf 68723570860061) (lf 6107602973) (lf 17114783959)) (node (node (lf 86441664369572614550765582) (lf 116560312827956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1026932878649892996) (lf 1859683) (lf 141304224751841))) (node (node (node (lf 13221568645) (lf 3326259) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 7449731087) (lf 9150666052579048063144)) (node (node (lf 113810124955783) (lf 3514795) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 9002984002601856041108) (lf 141303419347121)) (node (node (lf 10671546503) (lf 109960827043856) (lf 10671546503) (lf 10671546503)) (lf 16980091053) (lf 53332690034775) (lf 8523849851)) (node (node (lf 1297089471455674396) (lf 2064508) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 118210990497927) (lf 128108474179749) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3277119) (lf 11208302727) (lf 11208302727)) (lf 90673421238059478307602444) (lf 53331750395977) (lf 13429788191944442740780)) (node (node (lf 82209907429036952849055752) (lf 3178861) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33538661834773) (lf 123709622509781) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 126454307012636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325167) (lf 123710025195735) (lf 141304224768189)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 12101532526851584983048) (lf 9076870068535266394310) (lf 3326223))) (node (node (node (lf 110512261111943) (lf 3408201) (lf 110512261111943) (lf 110512261111943)) (lf 3154436111) (lf 132505178595473) (lf 69826572574799)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 4228358203) (lf 136904298930377) (lf 1728691)) (node (node (lf 103914386186381) (lf 138549069316126) (lf 103914386186381) (lf 103914386186381)) (lf 46734143692805) (lf 9371954918371161194702) (lf 9445881521099734106334)) (node (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 8560262142083443753096) (lf 57731273269289) (lf 3522847)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582280) (lf 13758931085) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 14698586323) (lf 62129856946257)) (node (node (lf 14295670933) (lf 3359103) (lf 14295670933) (lf 14295670933)) (lf 68723570745373) (lf 6510256157) (lf 206716307046456)) (node (node (lf 105014032031887) (lf 131953475846196) (lf 105014032031887) (lf 105014032031887)) (lf 56630151028807) (lf 15436906723) (lf 17249050849))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (lf 163831125229612) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (lf 8855234388183685070992) (lf 47834326425623) (lf 141303419117745)) (node (node (lf 118208171532423) (lf 136349106503696) (lf 118208171532423) (lf 118208171532423)) (lf 139100905906333) (lf 53332690001951) (lf 8255135803)) (node (node (lf 29140078370853) (lf 123158724870216) (lf 29140078370853) (lf 29140078370853)) (lf 127008023044231) (lf 8707908163813707907236) (lf 3391749))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 936845489248239752) (lf 3342701) (lf 936845489248239752) (lf 936845489248239752)) (lf 11363464596172608782356) (lf 123709622509769) (lf 2007267)) (node (node (lf 102814874558611) (lf 139648446742556) (lf 102814874558611) (lf 102814874558611)) (lf 17248542909) (lf 140202833862871) (lf 1153060609606975676)) (node (node (lf 125905692565637) (lf 126458199326806) (lf 125905692565637) (lf 125905692565637)) (lf 110514274869385) (lf 9076870068535266164902) (lf 3277077))) (node (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 132506252353741) (lf 13503521126143398363182)) (node (node (lf 29139004465157) (lf 3424633) (lf 29139004465157) (lf 29139004465157)) (lf 4228341811) (lf 9150593986187843240136) (lf 16712114389)) (node (node (lf 103364630364300) (lf 109962437656616) (lf 103364630364300) (lf 103364630364300)) (lf 11953868503918762827780) (lf 1843297) (lf 9445881518900173848766)) (node (node (lf 126455112851590) (lf 131956831289446) (lf 126455112851590) (lf 126455112851590)) (lf 181425459019852) (lf 66527500738633) (lf 3326241)))) (node (node (node (node (lf 4630618117) (lf 3522863) (lf 4630618117) (lf 4630618117)) (lf 97318121808009) (lf 5436465223) (lf 136904835899593)) (node (node (lf 9961593105863934074886) (lf 3539287) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 3473791) (lf 117110136283269) (lf 117110136283269)) (lf 12685107357) (lf 8389304397) (lf 141303956185305)) (node (node (lf 999886538786652302) (lf 1638472) (lf 999886538786652302) (lf 999886538786652302)) (lf 56629748359175) (lf 55531981545509) (lf 17248952545))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1543577607) (lf 1543577607)) (lf 12483674284) (lf 13893165199) (lf 62129722662957)) (node (node (lf 18143082815497) (lf 3424613) (lf 18143082815497) (lf 18143082815497)) (lf 3959840787) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 10067542152) (lf 92369446043676) (lf 10067542152) (lf 10067542152)) (lf 69823216607263) (lf 69825364451415) (lf 16980598971)) (node (node (lf 55528088969221) (lf 136352864600136) (lf 55528088969221) (lf 55528088969221)) (lf 1646665) (lf 1892455) (lf 3178761))) (node (node (node (lf 40134925950983) (lf 3260741) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 101553310987325458780586000) (lf 139104127590573)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 134702859460773) (lf 14564384969) (lf 2023651)) (node (node (lf 981886983952621714) (lf 109961766567966) (lf 981886983952621714) (lf 981886983952621714)) (lf 17181425852) (lf 140202833862815) (lf 2089087)) (node (node (lf 1026919682631049348) (lf 139652339056726) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128107668906181) (lf 66527500755045) (lf 3227927))) (node (node (node (lf 7379454313395251101828) (lf 3293515) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 10182836931262867980292) (lf 3539321) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819341499) (lf 745499) (lf 16980549813)) (node (node (lf 18144022421519) (lf 125355600674856) (lf 18144022421519) (lf 18144022421519)) (lf 125907840344261) (lf 6510223393) (lf 141304359002337)) (node (node (lf 31338833174565) (lf 138554572243056) (lf 31338833174565) (lf 31338833174565)) (lf 14631420108) (lf 66528037642281) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (lf 31339370061861) (lf 7315497029) (lf 128108608659657)) (node (node (lf 86321394720901) (lf 3342673) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 1728595) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 3309947) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 8389402715) (lf 16712130791)) (node (node (lf 34636696838159) (lf 139649252048936) (lf 34636696838159) (lf 34636696838159)) (lf 117111747289221) (lf 140752589668560) (lf 17249067249))) (node (node (node (lf 9463472261) (lf 3326257) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 5302181903) (lf 132506789159081)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833321) (lf 1098997070630109380) (lf 132507192074417)) (node (node (lf 1252017190627065862) (lf 92368640737296) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12685058205) (lf 12839492374438240419868) (lf 1153058410315186392)) (node (node (lf 53328528793617) (lf 1884262) (lf 53328528793617) (lf 53328528793617)) (lf 118211393167559) (lf 13134568226422339960868) (lf 3227907))) (node (node (node (lf 4764917767) (lf 3162431) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 53331750412361) (lf 13429788193594314358860)) (node (node (lf 82209907356971112272592904) (lf 3408231) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102266662445202) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 14496727176) (lf 117658213859356) (lf 14496727176) (lf 14496727176)) (lf 12819325087) (lf 69825364418591) (lf 8389615677)) (node (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 44535120437257) (lf 13208364209916567371814) (lf 3260685))) (node (node (node (lf 9731907719) (lf 3293511) (lf 9731907719) (lf 9731907719)) (lf 3288719375) (lf 114912858284177) (lf 69826572574823)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 1098981675319459988) (lf 136903762026697) (lf 2056371)) (node (node (lf 4093878293) (lf 126454441230366) (lf 4093878293) (lf 4093878293)) (lf 46734412161093) (lf 122609976598687) (lf 1720444884026638398)) (node (node (lf 1324083581899038726) (lf 138553498501216) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 8560226109437932765320) (lf 62129454243881) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582308) (lf 15906513101) (lf 132506789404841)) (node (node (lf 95118293049477) (lf 3490133) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 6107619411) (lf 1144046262788145326)) (node (node (lf 14295474325) (lf 3416479) (lf 14295474325) (lf 14295474325)) (lf 33538661785629) (lf 8389353501) (lf 16577781975)) (node (node (lf 87421577519247) (lf 123157382692916) (lf 87421577519247) (lf 87421577519247)) (lf 1026937276964839556) (lf 6913040483) (lf 17249050873))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 100949364644900102929432590) (lf 8855486620552901755048)) (node (node (lf 113811198828687) (lf 3162467) (lf 113811198828687) (lf 113811198828687)) (lf 16174686377) (lf 1098995421161226388) (lf 141303419314385)) (node (node (lf 14429708439) (lf 116557896908816) (lf 14429708439) (lf 14429708439)) (lf 16980091037) (lf 69825498701915) (lf 8389615675)) (node (node (lf 1297089471455674384) (lf 2080894) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 127007083520135) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3309887) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 792713258540826760) (lf 3195245) (lf 792713258540826760) (lf 792713258540826760)) (lf 29140480991253) (lf 119311441764553) (lf 1666398938913718322)) (node (node (lf 87421711769747) (lf 131951865233436) (lf 87421711769747) (lf 87421711769747)) (lf 17114325151) (lf 140202833862875) (lf 139105067180221)) (node (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (lf 12101532530700077023240) (lf 9076870068535266394278) (lf 3522833))) (node (node (node (lf 9731907717) (lf 3424585) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 123709085556937) (lf 69826572574767)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 4094124083) (lf 15101272265) (lf 9224480056518695862450)) (node (node (lf 846763051944411276) (lf 139648580960286) (lf 846763051944411276) (lf 846763051944411276)) (lf 55530236715013) (lf 8265145767599913156766) (lf 9445881521099734106302)) (node (node (lf 127004935774343) (lf 136354743648356) (lf 127004935774343) (lf 127004935774343)) (lf 647245) (lf 66528037642341) (lf 3178785)))) (node (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (lf 89464347826477860678565896) (lf 15906480269) (lf 136905372803301)) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (lf 11215841098488869093392) (lf 14295916691) (lf 62129856716849)) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (lf 11658617006051033448476) (lf 8389402701) (lf 25233924152)) (node (node (lf 122608365592731) (lf 136351522422836) (lf 122608365592731) (lf 122608365592731)) (lf 43435608825863) (lf 1876069) (lf 141303956250849))) (node (node (node (lf 13221798021) (lf 3326265) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 14027448463) (lf 1941613)) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (lf 1466419) (lf 1540282755446358086) (lf 9445818464107210014928)) (node (node (lf 963857191810515078) (lf 138548129792016) (lf 963857191810515078) (lf 963857191810515078)) (lf 9298010295745849426076) (lf 69825498701903) (lf 13946306041455445753914)) (node (node (lf 55528357437477) (lf 125357748158536) (lf 55528357437477) (lf 55528357437477)) (lf 963883583378350214) (lf 9003056068993060733092) (lf 3522821))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (lf 11363446580124630417428) (lf 136904298930391) (lf 2007251)) (node (node (lf 102815008776339) (lf 92369580261406) (lf 102815008776339) (lf 102815008776339)) (lf 17248526513) (lf 123710025162911) (lf 1153060609606910140)) (node (node (lf 125906229436549) (lf 131955757547606) (lf 125906229436549) (lf 125906229436549)) (lf 128107132035271) (lf 9076870067985174806694) (lf 3293461))) (node (node (node (lf 11342585993) (lf 3195211) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 123709085556881) (lf 13503584177088541343790)) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (lf 8254906427) (lf 1794139) (lf 16712114357)) (node (node (lf 103364630315148) (lf 116559507521576) (lf 103364630315148) (lf 103364630315148)) (lf 11953940561512800755716) (lf 6510338129) (lf 9408965512754617893054)) (node (node (lf 126455515504774) (lf 136354877866086) (lf 126455515504774) (lf 126455515504774)) (lf 1695949) (lf 66527500738601) (lf 3178789)))) (node (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 6376005711) (lf 136904835899561)) (node (node (lf 9961593105864873598982) (lf 3178845) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030849705) (lf 5704933445) (lf 13577312605488510992432)) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980091067) (lf 5704884253) (lf 9445854497302812360920)) (node (node (lf 999903581552459926) (lf 1736788) (lf 999903581552459926) (lf 999903581552459926)) (lf 56630687948871) (lf 59930162274341) (lf 9482770506747171700960))) (node (node (node (lf 2617319431) (lf 3244349) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 16040845519) (lf 68727060930637)) (node (node (lf 26940249612297) (lf 3457381) (lf 26940249612297) (lf 26940249612297)) (lf 1378133375302656018) (lf 12617996332616565440534) (lf 9445818464106941382832)) (node (node (lf 118757323341960) (lf 98966515908636) (lf 118757323341960) (lf 118757323341960)) (lf 1432179320012783646) (lf 52232909938719) (lf 17114816731)) (node (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 61029808365639) (lf 3211529))) (node (node (node (lf 40133315338245) (lf 3293509) (lf 40133315338245) (lf 40133315338245)) (lf 15906218125) (lf 101553901283135817486237712) (lf 1080994217999302828)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 16711885015) (lf 2023635)) (node (node (lf 1286173) (lf 116558836432926) (lf 1286173) (lf 1286173)) (lf 140750240579760) (lf 140202699612375) (lf 69827243663455)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 119310502109321) (lf 57731273498697) (lf 3277079))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 8855446076609906966728) (lf 140203907735759)) (node (node (lf 10182981046450943836164) (lf 3162491) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685107355) (lf 14967070931) (lf 16443547861)) (node (node (lf 34636831121431) (lf 126455112319016) (lf 34636831121431) (lf 34636831121431)) (lf 125908377215173) (lf 1585320401457250336) (lf 17249067261)) (node (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (lf 1679437) (lf 62129453998121) (lf 3211559))))) (node (node (node (node (node (lf 155655) (lf 3457321) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 893005) (lf 128108608659625)) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 5839167571) (lf 1144046262788341966)) (node (node (lf 117110136283283) (lf 3342715) (lf 117110136283283) (lf 117110136283283)) (lf 33539064504349) (lf 6510305309) (lf 16712130775)) (node (node (lf 86440483642843358226989070) (lf 1474612) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 125908377182341) (lf 1153045214564909264) (lf 17249067233))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 7449862223) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 3375457) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 972894631594852500) (lf 141303419363505)) (node (node (lf 10671546515) (lf 98965710602256) (lf 10671546515) (lf 10671546515)) (lf 16980091061) (lf 12839492371139302883356) (lf 1153058410180968664)) (node (node (lf 53328528777233) (lf 1966192) (lf 53328528777233) (lf 53328528777233)) (lf 113812943986823) (lf 130307766132933) (lf 3252619))) (node (node (node (lf 4765048839) (lf 3211583) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 62127843434569) (lf 13429734148748914294828)) (node (node (lf 82209907429028706310520840) (lf 3424615) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (lf 17114325179) (lf 69825364353055) (lf 8389500989)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023300) (lf 13208337187768711561254) (lf 3211535))) (node (node (node (lf 11342520455) (lf 3342663) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (lf 66524279119913) (lf 14564368585) (lf 1859795)) (node (node (lf 85835946946058649289785356) (lf 131951999451166) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 55530505183301) (lf 140202699579551) (lf 141304358887615)) (node (node (lf 1324114368627269638) (lf 139653010145376) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 8560262138234951729288) (lf 66527500755017) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 14027432077) (lf 136904835915977)) (node (node (lf 112710479093893) (lf 3539285) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 5839151123) (lf 1144045712428351662)) (node (node (lf 12147925125) (lf 3441021) (lf 12147925125) (lf 12147925125)) (lf 68723570810925) (lf 6510256205) (lf 2039929)) (node (node (lf 105014032031895) (lf 125356405981236) (lf 105014032031895) (lf 105014032031895)) (lf 1630279) (lf 194620404039779) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3473717) (lf 13221601413) (lf 13221601413)) (lf 483373) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 927837190414786694) (lf 3195235) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 1098997070629994644) (lf 141303419314353)) (node (node (lf 14429642887) (lf 123154966773776) (lf 14429642887) (lf 14429642887)) (lf 139100905971885) (lf 53332690001999) (lf 8523833435)) (node (node (lf 1297089471455658000) (lf 116561655005256) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 127008023109831) (lf 9003074085041039229124) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3326271) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 936845489248256140) (lf 3244397) (lf 936845489248256140) (lf 936845489248256140)) (lf 33538661720085) (lf 136903762043093) (lf 2023669)) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (lf 140200551768223) (lf 123710025195679) (lf 1153060609606975724)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (lf 12101532530700077006856) (lf 8781695141208057757862) (lf 3178773))) (node (node (node (lf 11342520453) (lf 3457353) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 3375481) (lf 46731190509587) (lf 46731190509587)) (lf 4094124059) (lf 16711950553) (lf 16980582645)) (node (node (lf 86321998758028) (lf 98967321215016) (lf 86321998758028) (lf 86321998758028)) (lf 55531042086981) (lf 9371954918371161129118) (lf 9445881521099733975230)) (node (node (lf 127005338427527) (lf 138553766936676) (lf 127005338427527) (lf 127005338427527)) (lf 745549) (lf 62129454227529) (lf 3211553)))) (node (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 1062963875027648652) (lf 132506789388489)) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (lf 11216124826914795126800) (lf 14698602707) (lf 62129722695729)) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (lf 11658900734477227884572) (lf 6510190621) (lf 206716307046456)) (node (node (lf 122606218043535) (lf 138550545711156) (lf 122606218043535) (lf 122606218043535)) (lf 56630687899719) (lf 59930162520133) (lf 17249018097))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 14966972615) (lf 68727060930661)) (node (node (lf 44531361898505) (lf 3375461) (lf 44531361898505) (lf 44531361898505)) (lf 3959857203) (lf 1540282755446358038) (lf 9445818464107210014896)) (node (node (lf 10134659209) (lf 139647641436176) (lf 10134659209) (lf 10134659209)) (lf 1564735) (lf 53332689936415) (lf 17114833147)) (node (node (lf 29139809902597) (lf 126457259802696) (lf 29139809902597) (lf 29139809902597)) (lf 1035941177416278150) (lf 9003074083391570215076) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 15101272279) (lf 2007219)) (node (node (lf 120407194820755) (lf 98966650126366) (lf 120407194820755) (lf 120407194820755)) (lf 12752224432) (lf 140202833862863) (lf 1139548161054703804)) (node (node (lf 810742502202318980) (lf 136353804124246) (lf 810742502202318980) (lf 810742502202318980)) (lf 119310502125705) (lf 1908841) (lf 3326229))) (node (node (node (lf 13490069641) (lf 3244363) (lf 13490069641) (lf 13490069641)) (lf 11879702671) (lf 132506252353737) (lf 13503584176538181550126)) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (lf 8254873627) (lf 778331) (lf 16980549861)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 11953940565911115702276) (lf 6510338081) (lf 141304359002361)) (node (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 1794253) (lf 57731139051561) (lf 3309861)))) (node (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (lf 128104984289417) (lf 7449747535) (lf 128108474212521)) (node (node (lf 87420906365063) (lf 3277149) (lf 87420906365063) (lf 87420906365063)) (lf 11879702673) (lf 5704933397) (lf 111225344864161882050265136)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 8389304349) (lf 1153058410315284712)) (node (node (lf 999903581552459918) (lf 1753174) (lf 999903581552459918) (lf 999903581552459918)) (lf 56630687883271) (lf 13134568226422340206660) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 16040714383) (lf 68727060930605)) (node (node (lf 44532435656713) (lf 3506533) (lf 44532435656713) (lf 44532435656713)) (lf 12550840499) (lf 9076798002144061571270) (lf 9445818463007429755056)) (node (node (lf 14496743572) (lf 1277980) (lf 14496743572) (lf 14496743572)) (lf 1432213954964701230) (lf 69825364451359) (lf 17114816699)) (node (node (lf 55528894275589) (lf 139651399532616) (lf 55528894275589) (lf 55528894275589)) (lf 57729259987013) (lf 56631493189671) (lf 3326217))) (node (node (node (lf 40134925950981) (lf 3342661) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 101553901350691461298487312) (lf 1135039063399170220)) (node (node (lf 3422740499) (lf 3375473) (lf 3422740499) (lf 3422740499)) (lf 1098981675319574692) (lf 123709622493385) (lf 2023603)) (node (node (lf 2214830101) (lf 117658348077086) (lf 2214830101) (lf 2214830101)) (lf 17181425840) (lf 122610245099679) (lf 1720444884832075870)) (node (node (lf 25841275035655) (lf 126458870415456) (lf 25841275035655) (lf 25841275035655)) (lf 128107668906121) (lf 57731273498665) (lf 3293463))) (node (node (node (lf 24740957888517) (lf 3359055) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 10537312403) (lf 3187075) (lf 10537312403) (lf 10537312403)) (lf 12819325083) (lf 14967070875) (lf 16443547829)) (node (node (lf 52229017165847) (lf 131952670539816) (lf 52229017165847) (lf 52229017165847)) (lf 117111478853765) (lf 141302345490649) (lf 141304358969569)) (node (node (lf 31339370061863) (lf 138555109113976) (lf 31339370061863) (lf 31339370061863)) (lf 5436448837) (lf 66527500509225) (lf 3227943))))) (node (node (node (node (node (lf 141838207991812) (lf 3522857) (lf 141838207991812) (lf 141838207991812)) (lf 31338833158153) (lf 630797) (lf 136905372803303)) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 6107603027) (lf 1144046262788341934)) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (lf 68723570860085) (lf 8389353557) (lf 17114783975)) (node (node (lf 86441664369572614550798350) (lf 109963242962996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 954875284611965060) (lf 140752589619408) (lf 141304224751857))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 6375989263) (lf 9150666052579048063176)) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (lf 16174686381) (lf 1098997070630109332) (lf 132507057856721)) (node (node (lf 14429642899) (lf 1179664) (lf 14429642899) (lf 14429642899)) (lf 12684992669) (lf 1826911) (lf 2056315)) (node (node (lf 1297054836638056464) (lf 2031736) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 127008023060679) (lf 130307766132901) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3244351) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 62128917192783) (lf 13429788193594314162220)) (node (node (lf 82209907429036952849072140) (lf 3457383) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661834789) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 125354795368476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819226783) (lf 105785658228184424664121374) (lf 1711436586065690684)) (node (node (lf 99517145063557) (lf 136353669906516) (lf 99517145063557) (lf 99517145063557)) (lf 99135754491495030974873608) (lf 13208364209916567142438) (lf 3244303))) (node (node (node (lf 13490004103) (lf 3375433) (lf 13490004103) (lf 13490004103)) (lf 4228243495) (lf 123709085573265) (lf 62129856897071)) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 171527639564328) (lf 16711885013) (lf 1859763)) (node (node (lf 86322065875085) (lf 136350046027806) (lf 86322065875085) (lf 86322065875085)) (lf 55531042054213) (lf 140202699514015) (lf 141304358756543)) (node (node (lf 96218610196615) (lf 126459138850916) (lf 96218610196615) (lf 96218610196615)) (lf 8560262142083443769480) (lf 66527500754985) (lf 3522845)))) (node (node (node (node (lf 9798992004) (lf 3260715) (lf 9798992004) (lf 9798992004)) (lf 89464347826474012186542088) (lf 15906480325) (lf 136904835915945)) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 14430150867) (lf 1974385)) (node (node (lf 14295408773) (lf 3539325) (lf 14295408773) (lf 14295408773)) (lf 68723570810909) (lf 8389402709) (lf 25233924200)) (node (node (lf 122606218076311) (lf 126455917625396) (lf 122606218076311) (lf 122606218076311)) (lf 47834058006599) (lf 15504023779) (lf 17249050865))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 1761367) (lf 132506789224625)) (node (node (lf 118208171532435) (lf 131951059927056) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971869) (lf 69825498701911) (lf 8523833403)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 118211393151111) (lf 9003074085041039229092) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 936845489248256136) (lf 3309933) (lf 936845489248256136) (lf 936845489248256136)) (lf 11363464596172608782372) (lf 14564384981) (lf 2056437)) (node (node (lf 120407194837147) (lf 138548935098396) (lf 120407194837147) (lf 120407194837147)) (lf 1144019321196232862) (lf 123710025162959) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 125358687682646) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147973) (lf 9076843046387410583718) (lf 3227925))) (node (node (node (lf 13490004101) (lf 3490121) (lf 13490004101) (lf 13490004101)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 3408249) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 16711885001) (lf 16712114405)) (node (node (lf 103364630364308) (lf 1376296) (lf 103364630364308) (lf 103364630364308)) (lf 55531042021381) (lf 9371950412022486253726) (lf 9445881521099197104318)) (node (node (lf 95668787273862) (lf 139653278580836) (lf 95668787273862) (lf 95668787273862)) (lf 745551) (lf 62129454227497) (lf 3244321)))) (node (node (node (node (lf 1409392645) (lf 3522861) (lf 1409392645) (lf 1409392645)) (lf 92919941079177) (lf 1695823) (lf 132506789388457)) (node (node (lf 25840603766799) (lf 3490135) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 14430134419) (lf 62129722499121)) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (lf 12685107381) (lf 8389402653) (lf 206716307046456)) (node (node (lf 855771350710796430) (lf 139650057355316) (lf 855771350710796430) (lf 855771350710796430)) (lf 47833655336967) (lf 59930162520101) (lf 17249018081))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 16040714439) (lf 62129722662989)) (node (node (lf 44533509398543) (lf 3391845) (lf 44533509398543) (lf 44533509398543)) (lf 3557187603) (lf 1540278906820018198) (lf 8892402629997261095088)) (node (node (lf 14563860617) (lf 86871887822876) (lf 14563860617) (lf 14563860617)) (lf 69823216705567) (lf 69825498701855) (lf 16980599003)) (node (node (lf 55528894308389) (lf 131954818023496) (lf 55528894308389) (lf 55528894308389)) (lf 1035945575865442438) (lf 9003074085041038983332) (lf 3383707))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 101553901350691461298487368) (lf 139104127590605)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608667668) (lf 136903762043081) (lf 2056439)) (node (node (lf 981886983818403986) (lf 1294366) (lf 981886983818403986) (lf 981886983818403986)) (lf 140750240579760) (lf 123710025097375) (lf 1153060609204256956)) (node (node (lf 1026915284316102788) (lf 138552827412566) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 128106595147913) (lf 62129454243941) (lf 3211543))) (node (node (node (lf 13490266249) (lf 3260747) (lf 13490266249) (lf 13490266249)) (lf 16040468655) (lf 123709085524113) (lf 140203907735783)) (node (node (lf 46732801122309) (lf 3506553) (lf 46732801122309) (lf 46732801122309)) (lf 94905178124558541550665754) (lf 1007707) (lf 16980549845)) (node (node (lf 18144022454295) (lf 123156577386536) (lf 18144022454295) (lf 18144022454295)) (lf 117111747322053) (lf 53332689952801) (lf 141304359002353)) (node (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (lf 1794255) (lf 66528037642313) (lf 3326245)))) (node (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 6375989319) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 3342685) (lf 96216999387271) (lf 96216999387271)) (lf 16174686383) (lf 5704818709) (lf 13577312605488242360368)) (node (node (lf 47830836371475) (lf 85771570872336) (lf 47830836371475) (lf 47830836371475)) (lf 139100906021021) (lf 8389238813) (lf 1153058410315284696)) (node (node (lf 999903581552427150) (lf 1835104) (lf 999903581552427150) (lf 999903581552427150)) (lf 12027736546106405347334) (lf 13134568226422340206628) (lf 3187075))) (node (node (node (lf 4764852231) (lf 3309885) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 8781650092566125265038) (lf 62129722466349)) (node (node (lf 44533509529617) (lf 3539301) (lf 44533509529617) (lf 44533509529617)) (lf 12148170899) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 118757323341960) (lf 109961632350236) (lf 118757323341960) (lf 118757323341960)) (lf 1432213954964701214) (lf 69825364418639) (lf 2072701)) (node (node (lf 10773348923201055662084) (lf 123159530176596) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 40136939708425) (lf 61029808136231) (lf 3178765))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 123709085573321) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 1098981675319574676) (lf 136904298930389) (lf 2056419)) (node (node (lf 2214830093) (lf 123155906297886) (lf 2214830093) (lf 2214830093)) (lf 17181409456) (lf 140202699612319) (lf 1720444884832075838)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769540) (lf 66528037642343) (lf 3326231))) (node (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 8855446076609906933904) (lf 132507191861423)) (node (node (lf 12147925139) (lf 3219847) (lf 12147925139) (lf 12147925139)) (lf 16845889723) (lf 1126021967331868826) (lf 16443416757)) (node (node (lf 17044242358287) (lf 136350717116456) (lf 17044242358287) (lf 17044242358287)) (lf 125907571875973) (lf 123709958062288) (lf 17249067257)) (node (node (lf 26940786663433) (lf 139654620758136) (lf 26940786663433) (lf 26940786663433)) (lf 663629) (lf 132506789404901) (lf 3260711))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca501c3950965 0x281e1cd8a058a5a 0x268c504c5df1349 0x2836035800e9417) (w 0x1b541714a0f80c6 0x44c0e382db85b6 0x284e39487609423 0x5aa50ac4850969)) (q (w 0x8e250bc25104a6 0x1d821a2c3450692 0x1bc0074a198d82 0x1e142c34a1b80ce) (w 0x287e48588b6943b 0x10440484a2191be 0x1d5c36787529447 0x1d5e19182de8ea7))) (q (q (w 0x289638485610979 0x2422513c913111d 0x1b442db49099216 0x198c3af45b18b62) (w 0x1b6c37087688b6f 0x28ae01883889453 0x1d3425184a70c96 0x28b624886f70e6e)) (q (w 0x5b40b982fb02b1 0x28be36484b485f7 0x1554518c54b07f1 0x12b436984a49467) (w 0x1d3437084a6894b 0x1cd43a644ad8dee 0x1c242604a358dee 0x28e64898910946f)))) (q (q (q (w 0x4a40074a3b920e 0x131251fc125147b 0xe8c25fc4bf0db6 0xdf425444c58a9e) (w 0x242446f4a418232 0x1ffe46b87fe9487 0x1c7c522c6d70e99 0xd1c11c4a478f16)) (q (w 0x162c2e04a498686 0x139c27789ac9497 0x26e427289c6949b 0x13b44d84a4f949a) (w 0x13ac4dc4a5189de 0x23b2529ca5113c2 0x1c4c52ac9111226 0x1cd43bd875094af))) (q (q (w 0x1dfc3c58a0094b3 0x1c94366872294b7 0x1f1447f88728e47 0x26e000809b07e2) (w 0x2962392c34b032d 0x22923e2c3250df2 0x239c36548a59226 0x1e142c047b78f6e)) (q (w 0x26c426c89cc91cf 0x135427589ae939b 0x1dec4ff49af939a 0x22524e6ca5b13fa) (w 0x1c8a4ffc8c711ca 0x269c4cc8a5b8c4a 0x297e485888694bb 0x223a530c61d0b59))))) (q (q (q (q (w 0xe9c2e748a5914a 0x229e45488a694c7 0x1c7a532c3a70985 0x1b043ae4a678dda) (w 0x128a535c4b314d3 0x1cd43a74a6d86ee 0x29c60e1823894df 0x266a539c3a9097d)) (q (w 0x1f8253ac99909ca 0x244c48347e191fe 0x29e63eb812294ef 0x250253dc61f0e45) (w 0xb7a53ec93b0222 0xa8411c4a7f8dba 0x2a0e1bb84a49503 0x1d52542c2ab06bd))) (q (q (w 0x11d42c34a878826 0x24fc27589449513 0x2a3648988dc9517 0x2614547c1111335) (w 0x264c08889c69523 0x2a4e32587529327 0x271a3d5c7ab0fb9 0x21e23eec6ed0dee)) (q (w 0x8c41f888111146 0x2a5e382871e952b 0x2a6608282bf05bd 0x10a6211842914d5) (w 0xd5a535c6250e41 0xc943a84a9b8556 0x8c43d78812953b 0x2a7e24784a69027)))) (q (q (q (w 0x1d42550c6c70b41 0x8e2551c32f0df2 0x23ac3ec4aa58e72 0x42408589888fb3) (w 0x10241f3498994fa 0x1ebc3ef4a7d87ca 0x2a9e12582388fbf 0x1d4a415c90b1055)) (q (w 0x22a44174aa98ca2 0x20be25082d31116 0x222e45d88e51111 0x8e2555c5a10942) (w 0xaac1144aad8cb2 0x2ac63198752955f 0x23ba559c8f311e1 0x1c4c2508ab594be))) (q (q (w 0x15245394ab7890a 0x2aee2a984be9573 0x1d8255ec9131181 0x1cdc27f4abf8e5a) (w 0x2b0e32586b49583 0x1c7a408c8110461 0x2a344884ac58e02 0xbe413c834e9223)) (q (w 0x2b1e488875e951b 0x2b2630881eb044d 0x1db4565c2810d11 0x28cc566c73b0ed2) (w 0x2b3e22f846b07f2 0x12d255acab50e1d 0x49c0074ad19432 0x50a56ac12d15a7)))))) (q (q (q (q (q (w 0xaac1134ad78212 0xcac1af4ad98c46 0x2b76479890c95b7 0x43c56fc101001d) (w 0x2b8e378872095c3 0x2b9613c827106a9 0x2b9e08380fd001d 0x32a574c1070285)) (q (w 0x103c32e416782ce 0x15a627e856895d7 0x224a576c37b0b65 0x12cc48b889391e6) (w 0x2bc639a876895df 0x2034579c8eb0f45 0x95432e4af5800e 0x8a257bc5ad0b66))) (q (q (w 0x2be632e824f04aa 0xc7618e832d0471 0xfc40038af310e9 0x2bee475887495e7) (w 0x12ca57ec6bf0b3d 0x242c4344aff8a5e 0x53c27f4887910e 0x2c0e32b85ac9603)) (q (w 0xc7e18f83310471 0x2baa198c7af0f59 0x8a42d9824f0d52 0x16723d6c1c90b5e) (w 0x22a444b47af8d8a 0xcd43938760912f 0x2c160db820a95d7 0x2c1e0db85f50b41)))) (q (q (q (w 0x2692584c30306b5 0xfe2585c9a10c6a 0x1aec35a842d0caa 0x1aec12786b28cab) (w 0x197e359865f161b 0x21ba359c73d0471 0xc9c5244b0f9152 0x2c4e1af835d1623)) (q (w 0x1a58ac4550af5 0xd5a3d1c7a50f46 0x26323d2c27904e2 0x236a58bc98706ce) (w 0xd9c4cc4b199026 0x1ed44034b1b9342 0x2c7615f800e900f 0xf2a58fc1e90471))) (q (q (w 0x5c2590c44f0bf6 0x1ed44184b23829a 0x20c657a82308f6b 0x8c257ac44f0789) (w 0x1afc2ce480d901a 0x21d643a83f0964b 0x238a593c3170471 0x17b41e24b2991ca)) (q (w 0x157c5804b2b86ce 0x287c4344b2d8e76 0x2cc612882de965f 0x1282436c8e510d9) (w 0x11544944887910e 0x20c0b94b33889e 0x2cde32c85ae966b 0x1a59cc6c30ec1))))) (q (q (q (q (w 0x20123cec79f0f3a 0x157c3b9479f91ca 0x2cee39a876a900b 0x1c8259ec5111279) (w 0xa40074b3f89c6 0x2d0e1c285b29683 0x5ba5a2c033001d 0x21c0664b478296)) (q (w 0x12e4452857a9693 0x2d2e1c284a4914b 0x25d64ba852f1305 0x2b8a5a6c78b0e39) (w 0x103423d4ae389ce 0x33a5a7c0cf0196 0x1bb44d44b5180e6 0x2d56287899a96a7))) (q (q (w 0x266a58ccb190ce1 0x1c0c5714b5795c6 0x2d6e277872096b3 0x2d7631e830d0e8d) (w 0x1c825afc0770285 0x4940ab4b618de6 0x2c9a5b1c19f033a 0xab45a84b278642)) (q (w 0x2d9628b894096a3 0x244434d4b678a1e 0x19ac1458b698eba 0x2db6276872296d7) (w 0x12a25b7c3610949 0x244c45a4b71891e 0x2dd6363859e96e7 0x1bc459f4b7785a6)))) (q (q (q (w 0x1aec20586b4967f 0x1bc4266872096f3 0x2df612581d696f7 0xb7c16e835f0226) (w 0x2c2c3a341138646 0xc0c19289a90e52 0x75c125835e96ff 0x1a6a5c0c2df005e)) (q (w 0x1b142e04ac7958e 0x2c9a5c2c4b71707 0x2e1e1ae8359053a 0x137c38f86db0945) (w 0x1d3c2d382dc9713 0x1c8c38f86d70dba 0x150c4ab45a78de6 0x134c54b4b8b9492))) (q (q (w 0x1b8c12582dc952f 0x1d725c6c24f0e9e 0x244434f4b8f8cc6 0x137c38f49118eba) (w 0x2e4e3cb8b918de2 0x5ca5cac58f0b9d 0x1bcc4c24b97810e 0x2e6e3cb8a969733)) (q (w 0x2b7445c4b9d8de6 0x2e862d18b9f8e8e 0x12f25d1c54f0979 0xb6a5d2c4950a92) (w 0x8e25d3c35f0496 0x23025d4c319064e 0x18d42e1874714ee 0x23fc42a4a778b16))))))) (q (q (q (q (q (q (w 0xaf40eb82dc90ab 0x2e0416e4bab846a 0x2eb60d782da9703 0x2ebe336866f1529) (w 0x1c825d8c6c50b89 0x23cc4704bb38c1a 0x170c462869b176b 0x2ee60248140976f)) (q (w 0x29de394866314ed 0x162c3318635176d 0x50c01382e0976f 0x288434d4bbb821a) (w 0xa7c1ae4a218b3e 0xf2410085c4977b 0x22dc48588691186 0x1e5c5b64201960e))) (q (q (w 0x162c1b3820096db 0x2efe35f85c08403 0x22e25e0c46b0b0d 0x222c2ce48b991e6) (w 0x18d40fc8a209117 0x7e6331858b176e 0x1a74510c4410b0d 0x198c45b890b11be)) (q (w 0x2e025e1c9ab134a 0x2f0c2cf4bc5864a 0x2f144c281b70b16 0x291a5e1c9a103ea) (w 0x1b3427683290cb6 0x2f1c319874e978f 0x13b45e086d71786 0x1e5c36686dd0e02)))) (q (q (q (w 0x26844d281f91352 0xe544cc86190c3e 0x2db42ea89ab133a 0x2a425e1c7050e02) (w 0x26a40eb82e10a3a 0x44c5e28321127a 0x7d44c28bbb1702 0x44e2c984ed0f2e)) (q (w 0x128c25384711455 0x28ae36d86cd0b0e 0x187c4cc82011336 0x17540fc89a51703) (w 0x1e5c2c989ab09da 0x1b3436e87010226 0x164c2ea8b80978b 0x167c3198a469703))) (q (q (w 0x17044608913116a 0x26a45c089a50cc6 0x162c08981b7178a 0x13b45b685d50f2e) (w 0x26ac5e186dd0d9a 0x1ca448841138e02 0x121444a84b29183 0x2e24471899b11ca)) (q (w 0x291c31985a50d3a 0x149c22088c11352 0x269433185810b0e 0x267408989a10c26) (w 0x2db42ea87971356 0x1c1438086cd09da 0xa9c52441139786 0x231a460c35906be))))) (q (q (q (q (w 0x11942c248e391ca 0x291e5cc871e9223 0x8025c0c4ed0f2e 0x153c2c24201872a) (w 0x2f161fc8bc388ca 0x16025e3c4710b0d 0x2f1c5e28bc98a92 0x2684100899d178b)) (q (w 0x7d41dc862b0baa 0x1e5c38f86ef1702 0x2db44cd8b8189da 0x1e5c089871f0de2) (w 0x187c4cc4bcb89da 0x11dc2c34bcd934a 0x26ac5678586979f 0x1bbc5a989a103f2))) (q (q (w 0x13b434787970e3e 0x2f2c5e6868f0c56 0x13b4089871f0dde 0x1e5c0fa8b6d0baa) (w 0x7e631a87468227 0x1a82089c1131345 0x22dc48588df1442 0x269458d8b0b0b46)) (q (w 0x26144d081b71336 0x180430385d516a6 0x1bcc37887230c1a 0x1c0c27687970e3e) (w 0xd9c31a8ba09443 0x22ee47288ba959f 0x2e860a080250279 0x18045e5c6ef0e41)))) (q (q (q (w 0x181c3914bcd8e06 0x42416d4bd18f26 0x2f5602985d297a7 0x50409e80ff141d) (w 0x44e5108112941f 0x1a84510cbb510d5 0x2f5e02f8453079a 0x21ac2d182070799)) (q (w 0x238448588f3116e 0xd72103c6a111be 0xa94524486b84e2 0xd7a470c35906be) (w 0xd241a28b27054a 0x1b8c16f4b87970e 0x2f6625080e90ea2 0x23b256ecadd11e1))) (q (q (w 0x1c3c25c8bdb944e 0x3945a24bdd872a 0x1c3a5efc4a7094a 0x2f6c25a4be194aa) (w 0x2f962428be38e1e 0x284a5f3c14d0601 0xd842d04be997c2 0x9401382da97d7)) (q (w 0x2fbe0a6816e97db 0x26a45f8c51d1279 0x13840848bf39336 0x14402481410272) (w 0x2b941ac879103de 0xc8c49e4bf583ea 0x2fe64d48bf78a3a 0x2a3e5fa8325151e)))))) (q (q (q (q (q (w 0x2fee2fe85e71369 0x13845fec51d1335 0xafc5a084a897ff 0x2f7c1704b418dd2) (w 0x14744cd8bdf9682 0x4f40a180511803 0xc944d4893d17fe 0x2a3e5fa8a8f0646)) (q (w 0x2fd609c804903dd 0x300e13c805103dd 0x1e44602c51d1351 0x1d4c39c8aac980f) (w 0x12142508b1b0ea2 0x3026325874e955b 0x14744d48ab51559 0x26744cc85fd180e))) (q (q (w 0x2a4426a84eb127a 0x2fd40a080e90212 0xb140f78b270092 0x2ab60fa8c0304f2) (w 0x2ad64e286631385 0x269a5fac54317d1 0x223a547ca8f155a 0xd9c25b85a116e6)) (q (w 0x1d42447c58b072a 0x9cc5c6823905fe 0x26a43c8832506be 0x2a8a556c93d17fe) (w 0x9cc5534aa38f22 0x2fa41298b8a96e7 0xd7c3c289ab02e6 0xaf455189a916e6)))) (q (q (q (w 0x42416f82e30dc6 0x26642fe8aad0646 0x173a551c33509d6 0x92c1714aad8096) (w 0x2dca5c5c32106be 0xd7c16f82e3057a 0x302e55189a69807 0x301e0848c071279)) (q (w 0xb7c17182bd154d 0xb8e5938359180e 0xe34454886f0795 0x1b9c38785d311ee) (w 0x2fe2553c2df0dba 0x13ac4cc8aa7064a 0x3012553c4e11336 0x301c49e8359064a))) (q (q (w 0x17c2298aa70212 0x9dc14f8927134a 0x13844cd82e3053a 0x2a9e27589990bfa) (w 0xc8c4d48bff1279 0x2a9c5fcc355064a 0x2a3e5478c0b134e 0x1c3a553c3251351)) (q (w 0x21be43788a911ee 0x269402f84530796 0xb8c14e829f124e 0x26644d1839517f2) (w 0x13845fd8aa31336 0x267454789a709d6 0x44425442e389aa 0x2a3e3c88a9c9153))))) (q (q (q (q (w 0x300c54ec10917e1 0x1b745fb82df180e 0x301c3ab8bf097ff 0x302c5fb83589817) (w 0x1b5c54789a917fe 0xbfc5474bff8dba 0xd7c1398b8d0472 0xbfe4d4832506b2)) (q (w 0xbfe17f87911351 0x2c72605c5d30c5d 0x11c58ec2df17da 0x3036191810915ae) (w 0x2a42607c113134d 0x30461628143180e 0x22dc5bf8bad0b45 0x2c6c479890b121a))) (q (q (w 0x23bc60389a11616 0x1c3c4cd86fd11e2 0x44c27084eb05c6 0x26ac3cc89a50bf2) (w 0x75a45bcc0f0f0a 0x2d065a082e11776 0x24f428e899b0dfe 0x11c09a83230642)) (q (w 0x266c2a18be496ff 0x28fc37f899d12ae 0x4745f68b1d15aa 0x30025d6c047026a) (w 0xc8c5bf893d0dfa 0x2dfe09a8047175a 0x4245d6cbf11521 0x30445bf813d1777)))) (q (q (q (w 0x26944d585f9116e 0x7d43cc8785181e 0x1b9c16e48b7858a 0x1c1c2e74c018da2) (w 0x304e1b083cc980f 0xf3260acb7d05b5 0x1b9c1704c1788a6 0x9dc1ae4c198da2)) (q (w 0xd7c5f68c149837 0x30763538586982b 0x197460fc40b0b0d 0x30642da85b3183a) (w 0x307637e80270052 0x308630a84750d75 0x33435c84130125 0xa04610807908f2))) (q (q (w 0x308614f835d04fe 0x12fa198c331000d 0x17c1e64c238a92 0x309e2938580984b) (w 0xb1456b8bad0285 0x2a745fb8c14975b 0x2e2c0238b40953b 0x266c54886ff027a)) (q (w 0x2eb416281f5153a 0x2f942938770953b 0x22a25a0c11d17fe 0x9dc5a0899b06f6) (w 0x2e1c1a2807906ba 0x26942fc8b7f1356 0x2c9c4ce80e51842 0x307458e8ad5001e)))))))) (q (q (q (q (q (q (q (w 0x4f45c58047181a 0x1bf45d6873f03ea 0xcd41ac4a9d953a 0x2eec54e4b1d8606) (w 0x2fdc4cd4a9d858a 0x255a5c3c4e11683 0xd1452489ab17ea 0x114c1034b8b866a)) (q (w 0xa944d28b0b124e 0xd641af8b8b054e 0x17f44d08b1b170e 0x266c4ce89990dfa) (w 0x138426a84eb05c6 0x44c45b8c0f153a 0xbfc37c89a8840f 0x17cc4f44207840e))) (q (q (w 0x1bcc4d342e38bf2 0x22de28e89c685ff 0xd7a5c3cbf11335 0x2eb610382871682) (w 0x2eee0a1804717bd 0x2eb22d4c5a903ad 0x2e1a17fc2ff1776 0xd7c19182ff0222)) (q (w 0x2d0217fc207050e 0x4f4143835f0222 0x171a17fc20705fe 0xbfc4d44b41872a) (w 0x81c143835f064a 0x2eb63cb89a685ff 0x13b44d342ff85fe 0x2a7455342ff85fe)))) (q (q (q (w 0x283c4934a9d86be 0x26944d58b7f0522 0x1e643c28c111352 0xa1c0fa8a9d0f22) (w 0x23d445d85a2941f 0xd7c3cc870f1616 0x268458d8b8b0642 0x2a8c37c86fd1352)) (q (w 0x13ac5fc899b133a 0xbfc50784e109aa 0x81c14382030412 0x1a7c51083ca840f) (w 0x170a17fc4530cc6 0xeac1f34a0f8b16 0x2a7659882e09443 0x28da478cbb511e1))) (q (q (w 0x240994a378aa2 0x221c1e44aa38016 0x2cc62c585c4910f 0x1c9c3aa4b7f872a) (w 0x1acc3b54b8b8c66 0x12a41bd81d6976b 0x29241ae4bbb85c2 0x2fd647988c497bf)) (q (w 0x2fde194831b0471 0x50c5fcc0290951 0x1b6c3668bff821e 0x2b3e3948ace981b) (w 0x269a3f4c8510fd1 0x2fda607c98505ca 0x1e5c5e74c1184fe 0x81c4c24c1589da))))) (q (q (q (q (w 0x1bc4515871e983b 0x187c4cc82011336 0x184c4d08bd11346 0x81c60787970e46) (w 0x2e04378899a8403 0x8044ce8705152e 0x2f4430f89a31332 0x1e5c39181130412)) (q (w 0x8061038c0f09da 0x26ac515c3270689 0x2b3e28e8acf127a 0x303c5a986ef1342) (w 0x309c2594b818606 0x171c46388e5112a 0x26ac4d18663072a 0x2e0438f87010e06))) (q (q (w 0x13b42428c151332 0xd740fe82090406 0x249c3cb828706be 0x44c10089a50522) (w 0x231e60e8207181e 0x1bc45c485a50e99 0x26a4394875e91cb 0x2314479891711ca)) (q (w 0x18ac33183950b8e 0x1c0438189ab1346 0x2f3c38f89990dae 0x7d4463899b0de2) (w 0x13b439181fd0412 0x1e5c143835d066a 0x8044d28291124e 0x30741038c0f0226)))) (q (q (q (w 0x3054567899883fb 0x1bbc37889a11336 0x7f44ce8a9716a6 0x8044d28291124e) (w 0x1e5c1ae835f0606 0x44c14382030412 0x44e1038c0f183a 0x1aca0fec4e914f5)) (q (w 0x8063b8876d0cfa 0x80e1f88afb10ad 0x17e44db420786e6 0xa9c1af42098bfa) (w 0x1b7c2da48c58642 0xd62472c74d118f 0x1dc2479c3251806 0x27b23b7c76f0dae))) (q (q (w 0x4ca3b8c9bb06ce 0x150c5094a97857e 0xac12981d6959f 0x288e0168a2295f7) (w 0x2dea262c4d10989 0x1e4c0fe4b538e0a 0x1d5e084875683fb 0x2bb2034c0691591)) (q (w 0x1bd459b4ac98df6 0x2cde37d8b4295db 0x2dfa454c6ff1151 0x1bd44724b438bb6) (w 0xcb61968b8c91cb 0x29da5bdc5d7176d 0x14fc2144a778bae 0x2dfe1488bd68853)))))) (q (q (q (q (q (w 0xbfa3d6c6f30f59 0x1be45ec42ff8bc2 0x1ea63d480069703 0x1a3d0c7a1000d) (w 0x1ec401040078f4e 0x863d980208f4f 0x8c23d8c8090461 0x203c11847b39016)) (q (w 0x202640a82488463 0x9ba124c8170491 0x209c15d426f9032 0x203e41282ba9017) (w 0xbda15dc8290575 0x20dc17b4815906a 0x205e43883f085ef 0xfc240cc87307e1))) (q (q (w 0x21e41f8482590ee 0xfc643d83f0904f 0x1632215c87d0855 0x22cc2c64829915e) (w 0x20de456858c906b 0x1632438c8b10b19 0x23a4365458d9156 0x21ce48087328d97)) (q (w 0x1cca43bc9050e65 0x23ec39948799206 0x205648988148e67 0x1e9a215c9130855) (w 0x242c40447a79216 0x1b2e48586ca9013 0x1f2a3f3c8510fcd 0x214401047cb90a2)))) (q (q (q (w 0x92642882488043 0x210a137c85104dd 0x23f43fc484391fa 0x214647e88d28ff3) (w 0x203a3d8c8fd0f61 0x23f440b480f91fa 0x163647e858c902f 0x232a399c8fd0e65)) (q (w 0x23fc3d0487b91fe 0x1ece47f87b28f43 0x20da40cc8ff1031 0x23ac3e7483791fe) (w 0x1ff647587fc8f9f 0x218242bc8eb10ad 0x23ac414486191d6 0x216646b88589053))) (q (q (w 0x207a3e1c8d70f85 0x235c003481f91ae 0x8c646b8230800f 0x1f4a412c8d71049) (w 0x228c42d47d39146 0x218e451886290b7 0x209a3d4c8a30f51 0x213c42648279146)) (q (w 0x1f2642787c8909b 0x1f923fbc84f0fed 0x213c40147e5909e 0x1ef642787bc9007) (w 0x21023eac84f0fa9 0x213c3f84841909e 0x208e42788228fe3 0xaea419c84f1065))))) (q (q (q (q (w 0x1be419642bb909e 0x213e1fa8a2c865b 0x2dfa43ec5e517b9 0x186c3d648a38bf6) (w 0x223e2ed888e8f5b 0x168a455c1b716ed 0x2a8416748ad836e 0xdf400748af836e)) (q (w 0x17f42f989b29163 0xadc15a88309167 0xb5c16881b51197 0x2a7401381d691a7) (w 0x287c45748d785c2 0x2dd416748af9056 0x243c48687b51172 0x6dc2f786350e8e))) (q (q (w 0x23a612c87509173 0x103c37088eb8cb6 0x12b437b84a7094a 0x89412581d8895b) (w 0x23f62018a9491f7 0x23fe4c38395131d 0x12e424683970f45 0x14ec4134901896a)) (q (w 0x198c4c749038a82 0x71c17049059322 0x26842f589a49217 0x17ac2fb89b2921b) (w 0x26842f88998921f 0x27042f889ac9227 0x27b42f589f8945b 0x27042f589c496ef)))) (q (q (q (w 0x17642f589f096ff 0x23ae475874c9713 0x23aa5c6c493001d 0x1a825dbc4a3081e) (w 0x17dc229870f11e2 0x20b445d859e91e3 0x17bc45c82cf0d7e 0x12aa416c635036e)) (q (w 0x1b0c4164bcf86c2 0x9fc065482d9172 0xbc16e48b984e6 0x8e45d5cbab057a) (w 0xd7c1ac832d04e6 0x2bec0b9432d91e6 0x121c5794bd185b6 0x113c1e644898912))) (q (q (w 0x2f6636b875097af 0x1d4c3a8824f1549 0x77c0f08830954b 0x2f7639a876c9063) (w 0xc94196c6f90659 0xaf45d582de9807 0xa9414e82389757 0x307619a8354982b)) (q (w 0xfc2610c52b157d 0x130a226c447089a 0x12545804c278dc2 0x249a614c7370aba) (w 0x233c3244c2b982a 0x1e7c47a4c2d904e 0x30be0f2820a8f3f 0x1c245ee4c318b32))))))) (q (q (q (q (q (q (w 0xcfc11783409867 0x26ac1a58956867f 0x16562ca87b68683 0x1dec2b2834b1865) (w 0x30de2088092986b 0x1a645c5cb8b0eb9 0x30ee3bd8bdc9873 0x170261ec34b06b5)) (q (w 0x1d8261fc58b0cc6 0x4c45394c41866e 0x310e31a859c94e7 0x31163d888390625) (w 0xe22623c33506b5 0x12fa624c411005a 0x1bfc5204c4b8ac6 0x984132875e9483))) (q (q (w 0x9841328762989b 0x29be3bd8a6e989f 0x232640b88c90c8d 0x168a61ec7831879) (w 0x205c43f4c51803a 0x12f222dc45b18a7 0x217262ac70b074e 0x315e00e83710662)) (q (w 0x316624784cb0981 0x171262dc77715e1 0x97c5074c5d8086 0x22ec47a4c5f84ca) (w 0x31862c587150b3e 0x318e1928323129d 0x25a262ec04118b9 0xff41b849698aca)))) (q (q (q (w 0x25a64b48a0087fb 0x61a632c58b0b39 0x6e46284c678292 0x31a6221887498a3) (w 0x26a4635c7c51355 0x31be3c789a498db 0x10142d14c719352 0x1e3c4fd4c738802)) (q (w 0x1e0c5004c758ef6 0x167263acc7513f2 0x19dc3b74c77880a 0x31ee1d385c898f3) (w 0x255a63ec48f0955 0x18cc3a645658aca 0x15ec20e875c98ff 0x8fc3a34c818a66))) (q (q (w 0x165c3db4c838c82 0x2c943a34c858e82 0x15962b289aa964b 0x1eda643c4430795) (w 0x98c6334c898b16 0x984131818498cf 0x190457e8c829917 0x323632981d69907)) (q (w 0x2992647c01b041d 0x84a648c48f0996 0xabc493479f8f3e 0x235433842af934a) (w 0x3256397875e9927 0x191264bc8e311e9 0x2eea64cc827119e 0x1bfc15f8105153a))))) (q (q (q (q (w 0xd141004bbb9482 0xd145da42018f06 0x2ed63c182a7053e 0x2de264dc8d90ce1) (w 0x19dc5da86090cee 0x123c62a4b798f06 0xe9c1f34c558996 0x118423683f8993b)) (q (w 0x41608284a6993f 0x209a650c7390e9d 0x21d2651c5330a56 0x8e2652c5330a56) (w 0x26a2653c2a7053e 0xe8c1fc4ca98a1e 0x29f41c583e49957 0x172413e81ee995b))) (q (q (w 0xa41ef4caf8b9e 0xe2c1ef4cb187ce 0x30cc5658af09967 0x30ce02383e09597) (w 0x1d7265ac497001d 0x2240b94cb78e52 0x19463288a349973 0x1a2a65dc0a10199)) (q (w 0x103c1c44cbd8862 0x107420c85c0997f 0x330e1cc81e29983 0xed229ac5350af5) (w 0x136c38f4cc5886e 0x229c47b4cc78e0a 0x138e2718a7a9993 0x33406780230125)))) (q (q (q (w 0x1d404980d094f7 0x333622f85849997 0x66c0cc827f0159 0x198c3948b68815b) (w 0x299e3c48a6696d3 0x12a2667c77d1589 0x1ca45634cd18de2 0x19c0074ac78c6a)) (q (w 0x4f40a080ff19a7 0x1bc086814299ab 0x2e9a66accd519af 0x2e9e3c283450642) (w 0x1e44479c6f911e5 0x336e325874c99b3 0x337608d800d00f1 0x2ed266fc14b001d))) (q (q (w 0xbfa670c7070cee 0x12c1da4ce3872a 0x1304261854f19cb 0x33a631e8a9499cf) (w 0x2ab2675c47107f1 0x1dfc5624aad8092 0x3326664857a958b 0x14c45f14ced8e1e)) (q (w 0x25e42f5897c99df 0x33ce3bd8b3a99e3 0x33b267ac5f70e1d 0x50a676c5f7089e) (w 0x2840cb4cf780d6 0x1bb43c5871e99f3 0x130421a83b499f7 0x33f638284970986)))))) (q (q (q (q (q (w 0x33fe03181290281 0x340633283910b81 0xd62681c6630ec5 0x341e4628d05868a) (w 0x25ea684c12d0281 0x16a2685c9710bca 0x11c0a145a98066 0x214c1b94047827a)) (q (w 0x2a740eb4d0d8f3a 0xcac49c4d0f85c2 0x19ac3978a949a23 0x12cc3b187610842) (w 0xb7a689ca271472 0x2ec45014d158dfe 0x193c0e785ae9763 0x34662fb897c9a2f))) (q (q (w 0x16ba68dc7030e39 0x184c38e4d1d8b1e 0x348624784c29a3f 0x1a2268fc7871a3d) (w 0xe5425c4d238876 0xc6460a8b129a4b 0x34a61958a589a4f 0x1d72695c2870d35)) (q (w 0x10a42154d2d8cd2 0x289c334838f0853 0x27fc2e0442b9472 0x192c5228d1e9a5f) (w 0x162c6214d1f8dde 0x186426b87209887 0x349e69388e09a63 0x16a25d9c4d71765)))) (q (q (q (w 0xd9c55545a9953a 0x34ce60a8354953b 0x128a69ac77f0ed9 0x2e1269bc4dd06f6) (w 0xf2a5c2ca27157a 0x222c250486790ce 0x162c2eb859e9117 0x1ca452b875e9a73)) (q (w 0x34ee23a858494af 0xd7c1ac82fd16e5 0x34fe3cb85809a7b 0x2ba26a0c6f117fd) (w 0xafc5a24d4380da 0x12ac5a2c2db05be 0x34fe2768d3e9a8b 0x160a6a3c1a31629))) (q (q (w 0x72416d447988f2 0x1c1c33b87689a93 0x23604682fa9a97 0x75217dc70b0985) (w 0xcac3a94d4d84aa 0x35461558ada9a9f 0x29926a9c077027d 0xcac3a84a658e16)) (q (w 0x355e3bd86f51aab 0x12aa69ecd3d05b5 0xdec2544d598b56 0x357637b87549ab7) (w 0x1d3a659ccb11965 0x196437a87350652 0x358637b84a69abf 0x41c0b980230275))))) (q (q (q (q (w 0x358e3da88be8047 0x359626084350985 0x13026b3c4ed0279 0xb7a6b4c705099a) (w 0x14c2604d6b8de6 0x123c2668d6d897a 0x12541fc4d6f8e0a 0x29f426184bf085e)) (q (w 0x14438284d707ce 0x4c426340498092 0x35c6094819e89af 0x89a535c4ef14d5) (w 0x1bec6ad4d7380ca 0x35d637b8a6c9ab7 0x129a6bbc48f0996 0x35ee37b8d798216))) (q (q (w 0xd526bec48f099e 0x1bd466d4d7f9492 0x1c4464b85c099b7 0x360660f8752992f) (w 0x15fa6c1c7910b01 0xde41f04d8588d6 0xc8c0b74d8788d6 0x362e15586bc9b13)) (q (w 0x3636088837b0949 0x2ae62628ab907f1 0xd726c7c493094d 0x32826c8c22104f2) (w 0x9cc35c4ca18c96 0xea46c38ab89b27 0x197255cc067025a 0x124c6ad4d8784b6)))) (q (q (q (w 0x365e2c785b29b2b 0x30226ccc2a906bd 0x1bdc6944d9b8dea 0x10bc218876e9a53) (w 0x128c370874c9b3b 0x367e37b84090816 0x16126d0c06f07c1 0x96432e4da38ab2)) (q (w 0x369e24b8a649b4b 0x1c1465780490b9d 0x1ad2024c60d074e 0x7d43164da98cfe) (w 0x19c21783e09b57 0x5ba6d6c12d097e 0x7ac1124daf8212 0x36362728d8c9b63))) (q (q (w 0x2a7e08884cf153d 0x16b26d9c4950981 0x1b4c37285b31a9a 0x36d623a83e89a9b) (w 0x5026cac1011b29 0x23bc38a4db780ce 0x36ee5ed84b69b73 0x1d326dec78d1525)) (q (w 0x1bd439a864b0eee 0x1bc4273871e9b7f 0x31fe63f859c9b83 0x1c726e1c2cb0d95) (w 0x128a6e2c6ed0f0e 0x1de451a4dc78dee 0x44437f82e09b93 0xa4018813e9b97))))))))) (q (q (q (q (q (q (q (q (w 0x373e1fa856c9b9b 0xb826e8c6071b89 0x374e37e81c901fe 0x13ac6eac0770281) (w 0xb9450f8db89baf 0x376e12981d49bb3 0xc020a9c1530601 0xec465a415182a2)) (q (w 0x32d638584bf0982 0xb726eec2770d15 0x2a026efc1c9057a 0xa6c1134a81852e) (w 0x1bb43904de183d2 0x1c4a6f1c70309de 0x17226ddc4851b76 0x13d41f84de58e0e))) (q (q (w 0x1c2c6484de7880a 0x19dc38385d09923 0x37ae01981d49bd3 0x17042e2826b03c5) (w 0x34062f08d009bdb 0x37be195878f0ea5 0x37c607780f70661 0xfe217ec2fd02ad)) (q (w 0x27c26f9c45f08d6 0x8e26fac5e50bee 0x9410f4df785f2 0x232c1684025805e) (w 0x37e6094813a9197 0x50a17ec2fd0331 0x15ea6fdc07709ca 0x13c26fec4510346)))) (q (q (q (w 0x37fe09c813d00ea 0x179c4f883a71729 0x2e562ea820905c6 0x10f6141843d0d11) (w 0x223a344c419073d 0x27fc25c488f890a 0x167a4ffc3951686 0x13b46674e018c6a)) (q (w 0x1bfc08c890a999f 0x242e2728a408233 0xb82520ca690969 0x14bc4ff4a698dd2) (w 0x380e3de806093ff 0x1dba63dc58f18f5 0xe1a702c6610a4e 0x14bc3ae4e07881e))) (q (q (w 0x124c5dd4e098e52 0x1bf418b8dde9777 0x2c9c1a28bbc9c17 0x173a462cd07118a) (w 0x1c425dec1eb0756 0x21341f84d078bf2 0x2a262758a889c1b 0x196a558c3031561)) (q (w 0x2d7a707c41304b6 0x1dc2784b5f89d6 0x20f2708c13d0272 0x384e18a837310b2) (w 0x161a70ac0e916dd 0xffc2924e17885e 0x386e03681429c33 0x29926d3c1271b4d))))) (q (q (q (q (w 0xcac5544a6589b2 0x129437d8c489553 0xc0c70ec4a702e6 0x361e2098d869c3f) (w 0x357a6b4c48f1ad1 0x13946ca4d5f8ef6 0x2a7e37f8a9e9b2b 0x2aa26d3c4d91b4d)) (q (w 0x17645984aa98f1e 0x2ece3818bb29663 0x34d269bc6fb1a6d 0x1bd46504d358e02) (w 0x347e3c38d1e9943 0x3782547c6f9151d 0xc8c6d74de18c16 0x378e3068de29b5f))) (q (q (w 0x30fa6efc6fd1bbd 0x17646304c3f8bae 0x41637f810498c3 0x1d4267ec00d19f9) (w 0x136455c4e218e6a 0x2e562fc8b949573 0x2de25ecc6cd17b1 0x11946754b798e0e)) (q (w 0x2b2e3848aca9c47 0x3512462c7831189 0xa5c6c84d458dfe 0x320e11e8c829b23) (w 0x11fa215c53f0855 0x174223fc48107e6 0x374a240c5cd0db2 0x124c08245cd857e)))) (q (q (q (w 0x17463ba8e20820b 0x32b2215c4450855 0x279a3bac3e50062 0xfc26e9c5e70be6) (w 0x1682710c5010a1a 0x342a712c58b036e 0x37647124d0b97f6 0x370c2504dd98bb2)) (q (w 0x22bc55888ac9b87 0x23bc714ca1f1c4f 0x38ae2f882e50e2a 0x1d4c707ce0f02e5) (w 0x38be0de82d29c5b 0x371223cc78108f1 0x103c3a94dc58c42 0x22a42d48dca9c63))) (q (q (w 0x44438f86db0dba 0x358c2d045a989ce 0x1940074d6385a6 0x38d61ca85c09c67) (w 0x120c5e74e378b16 0x23b451384b3078a 0x353a71cc8f7161e 0x13742c34e3b8ef6)) (q (w 0xbda71ec79908ea 0x51639881450306 0xbde00680090235 0x1cc640c88a10a8d) (w 0x167271fc395096d 0x390636283650c6e 0xfc2721c6630d35 0x1f3407c4e458a0e)))))) (q (q (q (q (q (w 0x8f40e04e478f3a 0x392e0868cf69c93 0x393609380ff0279 0x285650a8bdb0e29) (w 0x386a5edc4e10285 0x145c49f4e4f8222 0x394e540835c9ca3 0x24fc4a189ff1291)) (q (w 0x3956297887c93ff 0x27f44dd89d713ea 0x27fe28b89fe93fb 0x273c4f58e5513cd) (w 0x26ac4fe89ff1366 0x27ae0ed879b0c16 0x1dcc2b3855f07f1 0xd4c10f822913d6))) (q (q (w 0xc8c19281c71ca6 0x87a4f5caa3023a 0x27fe5938a8104fa 0x1b7401a838313d5) (w 0x292415e89ff0dc6 0xb6c19081191546 0xb425549eb838e 0x46437486ff13d6)) (q (w 0xd430b8d8693d7 0xd61c28b370b6a 0xd44cf89eb0271 0x242c72784cf09ce) (w 0xb6c60c86e9064a 0x1bfc03681c70232 0x14c44ec40358222 0x14bc4b541198a6e)))) (q (q (q (w 0x24f208cc11912ba 0x17c44db495d8a2e 0x26a24f5c90f13d2 0x27fe191832512ba) (w 0xafc60ccd73001d 0xa5c08886ff05be 0xafc0f3800e9b0f 0x393e37f811105be)) (q (w 0x2f5272ac6830ee5 0x4e41aa81330502 0x361c10d86271afe 0x139401a82971c9e) (w 0x1b746a484e7099e 0x1bfc16f82bf0dce 0x4444ff82db0386 0x70c16f82bd0472))) (q (q (w 0x1bfc08889ff05b6 0xaf4540835e8c4f 0x2d44355822697ab 0x2fa44fe4b5180e6) (w 0x27f61aa83351356 0xe5422881a31149 0x293c4ea89f31262 0x175408e89fd12ce)) (q (w 0x1946b98de10272 0x2b9413f8b51001e 0xafc272849906aa 0x139c37f811105be) (w 0x1e0c08c878f0556 0xaf411c8035099e 0x189c1558d7f05be 0x1bfc08882db0386))))) (q (q (q (q (w 0x27fc3138a8513fe 0x79c10f4627933e 0x24c657e81f8914b 0x50a4b3c125001d) (w 0x189c08889fd8436 0x2bf601a8c1893ff 0x2bf25a8c2190285 0x4443138b51020a)) (q (w 0x2bf410b814295fb 0x229411c49ff93fe 0xafc00780651502 0xb6c1708321062e) (w 0xd601a81110dfe 0xd218bc047001d 0xd6088862713fe 0x189e49081a5126d))) (q (q (w 0x189c0d081a3123d 0x115422889b68c4f 0x248670b8580914b 0x27fe12f826b0d3d) (w 0x2bf622f85550b05 0x30b25a8ca1f1155 0x306634c869f0482 0x5bc13f82571bed)) (q (w 0x9fe0cd819902da 0x2a5252aca550e21 0x16842cf84030c72 0x1c2c1d38ba48807) (w 0x1cb429c875c9b0f 0x385e432839e9bef 0x13ac0898dd512dd 0x14e429f8a949bab)))) (q (q (q (w 0x11cc23383f89c9f 0x23ac32c874c9caf 0x396e2fb87169cb3 0x2a5272ec3ff0af5) (w 0x1c0c4d14e5f8886 0x268a390c7211cc3 0x2272731c9a10bb2 0x386670c8e65904a)) (q (w 0x78a63dc60318f5 0x35462e87a91002 0x17161cc85c49ccf 0x8a2734c099030d) (w 0x1ada735c62500ee 0x1ee2736c2550496 0x1f8c63347b98f3a 0x319e3d487a31022))) (q (q (w 0x1c74737c7011355 0x39ce29f87629ce3 0x1a7a73ac4d314cd 0x14bc3b14e77889e) (w 0x21ce51c87b710e6 0x2a7273cc0650281 0x2ea41af4a9d8b16 0x11d432586bc9cf7)) (q (w 0x89c01382209cfb 0x3a0626a85869cff 0x96e12d825902e5 0x1482741cb1f0901) (w 0x32a742c8171136 0x2160358c15010a 0x1a620e8c1d10b61 0x28e4334875d0836))))))) (q (q (q (q (q (q (w 0x3a1e47a8b2911da 0x3a2629f838f0965 0xe541cb8df11069 0x29e63d08a789d17) (w 0x21d2746c0d51c8d 0x19c2747c52d0a52 0xd8c5794e9184ca 0x3a5627284a49d27)) (q (w 0xeca74bc37d021e 0x17fc2e5404b8096 0x22a637488a89d33 0x44402382df168a) (w 0x1542e44e9b8dfe 0x21841cf4e9d8b96 0xec426b4e9f90ea 0x50406f814289af))) (q (q (w 0x16de39485b69d43 0x34c2563c663158d 0x1daa698c7050dde 0x2f6a751c77f0e02) (w 0x1c1c3b54ea5821e 0x385e1988e169d4f 0x3aa62d78deb0b59 0x4e2755c48d0d95)) (q (w 0x1c1c6794ead820e 0x3abe089896e99e7 0x4fa5dcc0511771 0x4ea758c1270202) (w 0x123c5ff4eb395ce 0x2fac2554eb58dee 0x90c123859e97d7 0x3ae609581389d6f)))) (q (q (q (w 0x20c2563c5d7158d 0x389275dc2b5056e 0x6d41094ebd86ce 0x2ec61ca8bb09d7f) (w 0x4ea3dcc7b900c1 0x2ec2760c4c319ca 0x1d1a5d8ca27157a 0x140c5d74ec38e52)) (q (w 0x3b1e0d782d69d8b 0x3b2650186c51c69 0x382448b889317ea 0x42c09e4ecb8a5e) (w 0x2bbe5778b8e9d9b 0x3b3e0958ba11969 0x38d2768c44b0d41 0x2bbc48b86c517ea))) (q (q (w 0x2bbe1ca8663171e 0xed2769c1b7059d 0x6dc700404f809e 0xbc0ea4e018b16) (w 0x3b5e15a82ce9dab 0x3b66299866d0eb9 0x117276dc5bf041d 0xdbc2d04c5398a6)) (q (w 0xe745984edd8372 0xba452b4b3183c2 0x3b8613382109dbf 0x1d1a771c32b0ea9) (w 0x2032772c72b060e 0x1ca45c74ee78cd6 0x3bae52a8a129dd3 0x3bb634f82410d31))))) (q (q (q (q (w 0xd8455b4eef889a 0x51e0a388149de3 0x1a62779c3ff0d41 0x23d4594863b07fe) (w 0x3bde33185c69deb 0x353a77cc0290949 0x200c0f14efb8f22 0x3bfe01681729dfb)) (q (w 0x22ba780c1091c21 0x1afc2e14f0386ce 0x3c1e3318b8f1e0b 0x3ab2784c10b1bf5) (w 0x9b42e14ead80da 0x13646a94f0b84ce 0x3c3612386a09aa7 0x1a7a787c0f70f45))) (q (q (w 0x1141084f118842 0x1a7a789c39f007a 0x3a3278ac4250836 0x121450a84b30086) (w 0x3c5e38a88ed144e 0x3c6600981b90425 0x37dc3db866b1861 0x206440180dd0e5a)) (q (w 0x3c4c42f88650f42 0x3c42618c0431472 0xcc44328f130d12 0x121450a84b30086) (w 0x23b451388f9100e 0x219638a88f51652 0x31da788c41f096d 0x108465b4c7786da)))) (q (q (q (w 0x3c6e29f84b31e27 0x3c76412889d0a45 0x3c7e33b870715e1 0x11e21f7c3ef0a45) (w 0x29644d544798ab2 0x3c86178880a8ab3 0x83c109825f03c9 0x3c9629f8c6a9e47)) (q (w 0xcb2793c045041d 0x202a196c3250f22 0x1d72794c1c1045a 0x1d1a795c7550e4e) (w 0x8ac0f24f2d8e56 0x3c8c72481c10422 0x3cbe4018f228383 0x3cc62df842107e2))) (q (q (w 0x1eda799c785133d 0x1fd40e0487990f2 0x3cd63d087a90ff6 0x39261078e490421) (w 0x3cde00a83bf1a19 0x20f279cc14d032d 0x3c8a41ec3150462 0x108454a4f3b8b7e)) (q (w 0x14641f84f3d996e 0x3c8a79fc5390a7e 0x1ecc21287fb0b82 0x83c109825f152a) (w 0x30644018f3a9e83 0x3cf279dc20f07e2 0x3cf665b8be904da 0xe7a7a1c78d1511)))))) (q (q (q (q (q (w 0xcc443080dd1912 0x1ca421083f110ea 0x3d160218a39196e 0x33527a3c1f7141d) (w 0x267c196877109d6 0x1dc62c98a15023a 0x1a7c21086631861 0x2ca447c8807142a)) (q (w 0x23b451384b311ea 0xd9c1b784850e2a 0x30c451889969863 0x110423b89250522) (w 0x2f044c885871242 0x13ac7a187911b06 0x1dc44c58b17132a 0xc8c5e844778b26))) (q (q (w 0x30c649e87718212 0x28c266ac7711289 0x2bf450e858108d6 0x265c2758785143b) (w 0x3d14618898b162e 0x285423b851d0a0e 0x10044768a270966 0x12841b3836f0b26)) (q (w 0x121438a88ef14be 0x1fcc3fe81c088ef 0x70257ec81710ea 0x1fdc10383bf072a) (w 0x70258bc3f11006 0x163441a87f31006 0x1edc27b8afc8fe7 0x1fce79a80dd0fe6)))) (q (q (q (w 0x20d257ec73519b5 0x3cbe10785bd1e5e 0x27744ef86031bd1 0x37a64ed89b113ca) (w 0x3cd61b4838f15e5 0x1edc3fb85bd1c91 0xdcc06e84f710ba 0x10c2008d0d040e)) (q (w 0x2a9e553835e9e8b 0x2a9c3c8879913f1 0xc943c78a92954f 0x2a9c4ed89e313be) (w 0x11661488458954f 0x264279dc2131e76 0x262c4c389951e86 0x21fc79d8f43954e))) (q (q (w 0xa1c2df8df7102e 0x3d1400f8213041e 0x2ca451c88f9100e 0x2854021840111ea) (w 0x289c259839b072a 0x21fe242871511da 0x13dc3db85bb1bed 0x5479b820701ba)) (q (w 0x28e41ca839b10fe 0x289c25980430802 0x2854242871511da 0x1fe43fb81c090ff) (w 0x1fe61b9885310ba 0x3d0c14786490d31 0x218c1cf86890842 0xa1c3fd880110f6))))) (q (q (q (q (w 0x1fe400f82131e46 0xda41c787f28d13 0x201c47684850d12 0x1c5447a8b2911f2) (w 0x267a344c0430802 0x1c9c4c289a9151e 0x374429858d0f6e 0x541df8f3706e6)) (q (w 0x10c200887f0d12 0x1c544768a270966 0x2612344ca15090a 0x1e441af486398da) (w 0x1a24431487b864a 0x7c76d839e8d13 0x21d458b886106d2 0x23e44038cb70842))) (q (q (w 0x289c25980431472 0x2854242871511da 0x34f479989aa90ff 0x24f40848daf0646) (w 0x163c6034a8f930a 0x21fc5474b178c06 0x21fe34485070802 0x81c2108cb7151d)) (q (w 0x141c43f8015077e 0x100451c86890a3a 0x12cc4778a5f0942 0x121438a88ed144e) (w 0x77c54a447788ee 0xbbc3db46898736 0x1f7c001812290ff 0x1fca603ce21040e)))) (q (q (q (w 0x280c1b4838f077e 0x10c2008a27090a 0x14042008c068fe7 0x1fe4701885c980f) (w 0x2c5c4f847f986e6 0x30c258bc9e9136e 0x2614618c5930a22 0x253c3e289509c07)) (q (w 0x3cce4c28edb8ee2 0x1e3c127825d0561 0x3cac1ac83550676 0x2bc37c833505e6) (w 0x1fe44d48e730eba 0x214c50384211086 0x34341b98207023e 0x3a7a057c4b30086))) (q (q (w 0xcd43b184210b7e 0x84c107828706aa 0x318c0578015003e 0x28e44c284b30086) (w 0x143c63640af944e 0x24ec39a8d568ff3 0x1fe44ca8997131a 0x285470187f3015e)) (q (w 0x289c25988f9100e 0x1004242871511da 0x11dc288850f0a02 0x1c544778a5f0942) (w 0x30c460740af890a 0x2bc089899f0e1a 0x1fce76d8c0e88ef 0x334a3fcc771128d)))))))) (q (q (q (q (q (q (q (w 0x4e407384f103a6 0x36bc3ab813d05b6 0x12bc37c893d0212 0x2f9408e87f91352) (w 0x144463184990e1a 0x44c4cf84770a1e 0x2bac1ac40e7815e 0x39c60744778ea2)) (q (w 0x2bca057c0af0e1a 0x39e07985090a36 0x84a28dc013191d 0x24a2618c0130036) (w 0x1e04544895908f2 0x24f43c88ada88f3 0x3cc465b4c63933e 0x10c4d485190a0e))) (q (q (w 0x3c5c009801b041e 0x289c25982c5015e 0x201c4768a39090a 0x318c50a871511f2) (w 0x2bc78b8c31050e 0x1c5447c8807058a 0x1064210869898c7 0x277c073863318db)) (q (w 0x1b8c3c8878f0eaa 0x1be419282df1702 0x289c259849f01d2 0x13ac4dd4b81890a) (w 0x278c073813d071e 0x10c631851d1702 0x297c5138b290966 0x23b447a811d01aa)))) (q (q (q (w 0x121438a8a1511de 0x2e0616280af01d2 0x2e04631c113133d 0x323e66c899e9703) (w 0xb5a6abc2891019 0x3102701c1b1047e 0x313c4064c418e5e 0x1cb41f84e739c06)) (q (w 0x3cc63b187610842 0x84c3638eb71e6d 0x20340d882d305ae 0x31047398f310672) (w 0x3d0e12082129ce7 0xe6c3318df7040d 0x91c18a4f45872a 0x3d2650f85a3115e))) (q (q (w 0x203416783391671 0xf7a7a5c83b062a 0x3d3627584750c2a 0x191a7a7cb811309) (w 0x6dc45582d7048e 0x1ed44038e729ea3 0x100451c8a1f11f2 0x1e8c4778a5f0942)) (q (w 0x289c25980430662 0x2854242871511da 0x289c259804314f2 0x2854242871511da) (w 0x26846de89a49ce7 0x20a4174880c9ea7 0x1c9c3db8b6b0ec2 0x3d144d086f50ea2))))) (q (q (q (q (w 0xc0c3a986331ea6 0xb4c16881b70362 0x23e43da8e73056e 0x10043c88a270966) (w 0x23bc52f84850942 0x2dae38a88ed1472 0x3d4c3fd8b8f03c9 0xc0c11f825f0f66)) (q (w 0x84c10786c3056a 0xdbc00a82d305ae 0x1ed44038b6b036a 0x12cc0218a3911f2) (w 0x128450a88ed144e 0x1c544778a5f090a 0x4ec2758b1a96d7 0x16fc6fb83f09e8b))) (q (q (w 0x15c791820f0736 0x23e4403836d1e8a 0x164c38a88ed1472 0x23bc50f81b71c4e) (w 0x24f2713c7910e2a 0x3d4e7a98f458656 0x203419c866b0ec5 0x3d40d88f531882)) (q (w 0x1fec51c8e270f46 0x37c407780f70f42 0x289c259804301d2 0x474242871511da) (w 0xe547914f55942a 0x10142914f57877e 0x7942df8e431bee 0x3d2c115828f0416)))) (q (q (q (w 0x389c7aa8f531882 0x1ed4403811d14f2 0x23d45948a3911f2 0x1e8c07a80e90e7e) (w 0x1e843fd8df1113e 0x289c259804301ee 0x2854242871511da 0x1ee25b5cb6b01de)) (q (w 0x2dac7a74e27818e 0xb4c15b8e7296d7 0x23e43da81b706de 0x23bc52f84850942) (w 0x2dac4cf4f4b8e2a 0x141c1838f3c96d7 0x1ed415b82d11352 0x289c2598a3911f2))) (q (q (w 0x1214250840111da 0x3cf638a88ef14be 0x1a2465b85090629 0x1ff441c8f230b7e) (w 0x97c701880d0f62 0xb5c1078213056a 0x201c0da801505a6 0x10c51c88f90f6a)) (q (w 0x28544768a270966 0x297c24284a10802 0x3cf27a9c71511de 0x39cc15b82d30362) (w 0x1c5447c87b51ea6 0x3d5628388749e7b 0x26a465b85190842 0x3cf407b80ef0f46)))))) (q (q (q (q (q (w 0x121451384b30086 0x1c544768a39142a 0x262a5b5cb6b1e9e 0x2e045b5811305ca) (w 0x3c84210882696d7 0x2e063618b390eba 0x20643ff8a071e45 0x3c8a790c7d70fb6)) (q (w 0x83c40686890ffa 0x3d3e0bd857a9e7b 0x280c2df845b0ec6 0x10647a7445b940e) (w 0x200c40c8f4f9e62 0xa3422d8f230ff6 0x48c6208f3d051e 0x1404627850d1e42))) (q (q (w 0x4c00d8c31041e 0x23e440385111e2e 0x10c51c88f7114e 0x1c3c4768a270966) (w 0x2bc5f280d5090a 0x280c103445b96d6 0xba43b04f21940e 0x210418a4f598e5e)) (q (w 0x3d6e7ac850f1c42 0x3d647ad838f1c25 0x6c473982b705a2 0x12cc47c87b5036a) (w 0x14342508511144e 0x297c242850f1e96 0x1c3c4768a3911de 0xadc7a98e729c27)))) (q (q (q (w 0x23e43da8e1305a6 0x3d3c7104e138e1e 0x37c453c8e738a1a 0x229c70980f701de) (w 0x12cc0218a3911ee 0x121438788ed144e 0x116e5b5845b17ca 0x48c21087df1c41)) (q (w 0x10c3978c410eba 0x69c62780c49c27 0x1f6442587ef0676 0x108c091857b0f56) (w 0x38847398f310832 0x1eae709850d0086 0x8323eccdff124d 0x8326ffcc4f04d6))) (q (q (w 0x37f4146839f0b7e 0x1d8c6ff88110fb2 0xa34060420d8ae2 0xce40bd81831022) (w 0x209c40c885f041a 0x15ea060c043023a 0x1f6406081a30832 0x384c3d587df0246)) (q (w 0x5c00d85010a1a 0x3a406a8e470026 0x116c17280af0a22 0x28e445384b30086) (w 0x47440387cb144e 0x2f9447c88ed11ee 0x1c345b585710e1e 0x5e24284af0932))))) (q (q (q (q (w 0x2c6c060cafd1349 0x9ac34e420d9356 0x37921cfc28b0422 0x116e2ff86770b1e) (w 0x1bd43a887351355 0x8344d4469d9342 0xad4406839f18ea 0x13dc28387b70c92)) (q (w 0xe5479a83bb10e2 0x3cdc68688d10772 0x6c419887a30f52 0x100424281b5036e) (w 0x82c3448864841b 0x203418a828b0a12 0x22ac75b87450c8e 0x20ec3fd8f571a1a))) (q (q (w 0xcc43d187a111a2 0x12842008a1f100e 0x12cc02188ef14be 0x285424288ed144e) (w 0xb4c15a86c705ae 0xb9438a88f90f6a 0x14242838314873f 0x97c3d88f3d1072)) (q (w 0x5410782131c06 0xb4c16b82b5073e 0x23e43da8807041a 0x128420088f51652) (w 0x12cc02188ef14be 0x121438a88ed144e 0xdca106c2e5142a 0x227440b8859071e)))) (q (q (q (w 0xe7e20085231136 0xe543d5c82710e1 0xe6c2c647d9871e 0x1f641b9820710a6) (w 0x10041cf87430f6e 0x18422b80c6873f 0x15623efc2110d36 0x141c4d489a10dea)) (q (w 0x20e61818485073e 0xe3c3ec882710f1 0x217e43887b690b3 0x214c42d839b0e66) (w 0xc1442c8373040e 0x6dc41c851d0a12 0xc15b82d305a2 0x100447c87b5041a))) (q (q (w 0x12cc4778a5f0942 0x121438a88ed144e 0x83600b80af05ca 0x1cce147828b1019) (w 0x3d5241cc4050c91 0xa346ab48798a32 0x22760d68e68851b 0xa3412f87b9041d)) (q (w 0x3b5a57ec7a3101a 0x32240f24b6b860e 0x3c8a644c22f05de 0x323c4c24d578f72) (w 0xfba647c0e91352 0x17c44e43ef87d6 0x8bc17983ff079a 0x13dc43b82f50a46))))))) (q (q (q (q (q (q (w 0x9a40c34dff913e 0x9840c34e1384ce 0x201c709820b04c6 0xcf47344e738fd2) (w 0x522734c7e91ce6 0x17c0d68e6909f2 0x1edc15a82cb1e46 0xe5474588791bfe)) (q (w 0x12cc3f48807071e 0x211c6f88485144e 0x1e8c3f787e30f8e 0x3d407b87a10ff6) (w 0x5ec1374dff893e 0x8443dc80970fbe 0x1e843dd87cb100e 0x9840d681869d17))) (q (q (w 0x3a2c131c28d04c6 0x2043f787e9101a 0xa52745c7a30f82 0x115e22b8ed78186) (w 0x81422b84590d31 0x51440a817b0fbe 0x16f42dd8e8b045e 0x20427b84f90f6e)) (q (w 0x1f2c40385230c92 0x1eec3d1881d0f82 0x10c1f78e170f42 0x9bc0bd80c6828b) (w 0x201c10887b9012e 0x16ec13180978f96 0x20c440681490f6e 0x1fbc3f187e910ee)))) (q (q (q (w 0x842131c0430f46 0x16f40bf81771c4e 0x115e02187b7102a 0x3160d681790189) (w 0x3140c380c90131 0x1afc17a85c303f6 0x1fbc3e38abd08ae 0x8bc0218e170f46)) (q (w 0x1ee42de82108193 0x60c17980c70f6e 0x1a8433980c902f6 0x31e11780431c2e) (w 0xbcc33982911139 0x2af43db85c305ea 0x5dc40a40c9845e 0x5fc40a417782f6))) (q (q (w 0xa540bb80c30306 0x32435f85bb0d32 0x8bc06381f7040a 0x101c20283ff04c6) (w 0xb2c166814507da 0x1f2c3f488070362 0x1f1c46d88d11106 0x385c3d1881d0fde)) (q (w 0x354021889f07de 0x20c457e820a818f 0x1a7c32188088193 0x2e605e80b9028b) (w 0x61c05880b50289 0x82c3dc85bf0172 0x6b473440b18426 0xcf405880b5851a))))) (q (q (q (q (w 0xad416480c90456 0x1f1c42387e9100e 0x2c670b87a30fde 0x2cc14682e9030d) (w 0x16f43dc820b0176 0x2c416787b71e5e 0x201c29184f709f2 0x385c3d187b50fd2)) (q (w 0x2d412440b187de 0xad416481490192 0x1f8c3e38847100e 0x82a05ac7a30fde) (w 0x21dc11f87b70b7a 0x2cc0c340b9862a 0x16f43dc820b0176 0xba417687b71e5e))) (q (q (w 0x2d416780b905de 0x2c41f68407080a 0x201c1f78e17018e 0x227c53c87b50fd2) (w 0x3543d1883b11a2 0x31470940b18086 0x1f2c3f4809703f6 0x319a04bc7a30fde)) (q (w 0x25c1468261035a 0x1edc3958149101a 0x1fa40d882cb0102 0x1e8c3f787e30f82) (w 0x2a244cc409781aa 0x76c6f48b170f02 0xe34146820b10ca 0x3c8c3dc89ab0f46)))) (q (q (q (w 0x23e440387a10ff6 0x23b451384b30086 0x2dac5f284850e1e 0x10841cd8871012e) (w 0x146428388790832 0x2acc4778dff0162 0x23dc58788f90f6a 0x37c417288f51652)) (q (w 0x3dc3d487a314f2 0x289c259804301aa 0x2f94242870f11da 0xba444e409781ea) (w 0x3d2402f84f9045e 0x21e47918c730a46 0xe3c1ca83671e06 0x20ec3f787c7143e))) (q (q (w 0x1d141f740b1836e 0x22b471288af1c2e 0x3dc07a8a1f093e 0x1fec0588df1113e) (w 0x1e8c6f8889f0f42 0x1fa407a80f714f2 0x5c04b88f9100e 0x289c259804305ca)) (q (w 0x8345f280d511da 0x25e242870f11de 0x30c058c6990529 0x218a059c2050b2e) (w 0x1ee205acf170a3a 0x79205ccf230522 0xe3c1ca83f11006 0x2d40798a8e8177)))))) (q (q (q (q (q (w 0x318c04b820d002e 0x216443f82d0812f 0x12143ec8f35056e 0x38846f884a1016b) (w 0xe3c24285010a1a 0x23bc52f88f90f6a 0x289c50a84b30086 0x1214172871511da)) (q (w 0x3cdc75f40bd8a1e 0x3c8443840c59a1a 0x210418a82ef0f6e 0xb4c42e885b0362) (w 0xc15b837305a2 0x97c79e40c7944e 0x380c169820f056a 0x343479b80c5036a))) (q (q (w 0x1ed4403849f018e 0x12cc021851111f2 0x121438a88ed144e 0x140405e82e5142a) (w 0x39cc0f240c58a1a 0xad416581490416 0xbcc0c340c7900e 0x31c3db887705ea)) (q (w 0x8bc43940c78fd2 0x84410981e50596 0x31c0bd81a30f72 0x1f8c003880714f2) (w 0x3543d087fb0f46 0x281c210842310e2 0x10c06a87a905ca 0x355a063ca270966)))) (q (q (q (w 0x1e8c15a82cb051a 0x2c2064c7a10ff6 0x8bc0c388390346 0x21dc17a82f3045a) (w 0x234453c80c90f6e 0x1ea443887a3103a 0x108421180c701aa 0x37c47108a070832)) (q (w 0x140406284a101ee 0x2ca447c87e9100e 0x23bc52f851111ea 0x23b451384b30086) (w 0xb9450a84850e2a 0x143c00b8097017a 0x36fc4c840b1812e 0x2f64cb898d132a))) (q (q (w 0x25c28780b110c5 0x20ec18a40b1802e 0x91c15b82b50f46 0xb4c16b850f06de) (w 0x144417284a11156 0x2e434f40c5836e 0x10841c782470c8e 0x22b471288af0832)) (q (w 0x2344286849f1c42 0x3bc3d087fb1be2 0x285402180c501ee 0x2ca44768a270966) (w 0x201c3da8a5f11ea 0x23bc50f848511f2 0x2c40db82e50e2a 0x2e604b850f012e))))) (q (q (q (q (w 0x3b6c4d48e3b132d 0x3c5c6288633127a 0x164c04b80170a22 0x287c05c80af0162) (w 0x25c287871511de 0x2e628887f2815f 0x164c04b80170e1a 0x25c28780af0162)) (q (w 0x1de43bb89de802f 0x2be1cb80b4812f 0x268406087771349 0xc0c76388e48163) (w 0x3cd205ac64b1526 0x34ea060c363072e 0x3164cc899f09d6 0x12dc063c03d1e4d))) (q (q (w 0x14ec1f88df10242 0x312064c4850a82 0x38a44d2852706ce 0x3c7c4d14097812e) (w 0xdb474787a31662 0x2af429387771c52 0xb9438a88ef11da 0x1c544778097134a)) (q (w 0x25e07780f705ca 0x12dc0208039041d 0x31cc1f840c5818e 0x1e3c05a89a0818f) (w 0x12841b089a9134a 0x26847a28a9281e7 0x26a44d280f50f1e 0x2332079c48501e6)))) (q (q (q (w 0xdbc15b8f510f46 0x6dc25082d318e6 0x26ac04b89a8828b 0x289c0db80c5028a) (w 0x5c476880701e6 0x1ed44778a5f143e 0x1214172871511f2 0x14e429f80c6812f)) (q (w 0x3140a28df1012e 0x5c24280f3036e 0x297c47c87b5100e 0x23b451388ef143e) (w 0x3bca04bc2e50e2a 0x376a063cf1d080a 0x31a079c5b50056 0x12da063cf1509ea))) (q (q (w 0x81c19880af0242 0xb5c16881b5056e 0x2be1f88a27090a 0x1cd44d086f50ea1) (w 0xc0c34e89a8828b 0x2be2008541015e 0xadc15a88310b85 0x268c0da81b10d8e)) (q (w 0x1c1c33082d705a2 0x51461d876f0606 0x26a429383411356 0x2792057cabd015e) (w 0x278a0bbc77b0f22 0x2bc0bb8a010f0a 0x2be24284a109ea 0x5dc4d58f450289)))))))))) (q (q (w 0x2be05780f51352 0x34aa0a2c77b1355 0x3d14537835b0c66 0x1dec1a0876f0cc2) (w 0x26ac4d086f502ef 0x14c428889a90a4e 0x1ed44768017015e 0x2ca44778a5f11f2)) (w 0x25c172871511ea 0x15f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,50779349004306307181355049),(16,130868728892618215167950853),(17,972880884142358661),(18,792726454291046533),(26,123159597981865),(35,14496727175),(36,9187519004480523280552),(37,963883583378350217),(39,1035941177416278159),(52,1040442026653720711),(66,837764648178663557),(70,65894021045722573658275973),(75,3407751859117361987968552380309545),(77,27203708975703517581926405),(86,67102983763327300746215558),(87,27916343802138997027644191455851225129),(88,140204712001636),(89,18481651227100694094368082620836624019348712439025590706749452),(90,6247616059698279057977395617636372),(92,5030602133143061960364958276853801),(93,222855504012178968678792224774),(94,6641395388265725198388),(96,27204041057644087159070738),(98,6937316976387409642887842747416583),(99,911161349783880523632710385692),(100,31242898149810683395169165558400159160781005643797),(115,3136297789245886709766),(121,604186074244249544311061151885),(130,118761551470739),(137,15099961385),(140,1144031963700273247),(162,17249050750),(163,562193327914918579519153949902667639914514),(168,75564874335441879278264467),(169,75564874335441879278280851),(179,53198529038822694076924040),(187,61149660447026473873854027210063855644),(224,3300910509964962717898521593580833262075428868),(232,8707908163811694452869),(252,14020088513050473963580),(254,136905372737737),(256,1148553161084747948),(257,178676679950412),(259,30226466255621554296102916),(260,1080973869852729385),(280,220455974060076),(301,130303739011220),(311,130870278536229392593764366),(319,8191070527389791600788),(326,1783457341564592145),(343,11879186448),(349,1842004136921817106),(365,103366241058964),(369,1080989263015518249),(379,954862087519248519),(381,8523368657784919343254),(382,549711270947250233615007760526),(383,314470925933248783541657018376),(395,118757189107844),(398,139100905971886),(399,139100905914525),(406,1139536065151279272),(408,224851335888900),(415,174830805049374),(416,12818825246),(418,17114325164),(463,4605240012395903635822182733035407444283719684),(504,224306412503116),(510,11953868506667541897220),(513,59152937982236026147248892085931458596),(532,68629144009654251201440942259461283910),(533,15237582624165011775561),(542,131957436235919),(550,1837530776884428881),(557,1148550411634647238),(571,115461861645707684235698270),(572,9408924968801957822480),(575,1080987069898621072),(576,1071984270166769830),(580,3136320334185749331972),(594,118761551593620),(598,77380587588826833606058132),(607,999917878962077846),(610,1013428127551529110),(619,74357461301979076927676551),(625,1153058409979486409),(653,89464347826474012186419205),(666,12986944721041146249247),(684,139104597016702),(690,122609975935006),(692,9371954918370892693659),(710,213861857525859),(714,124826092371712337643085874),(723,77380587629359780008001717),(724,77380440032891391016607912),(728,1062977070777794724),(731,14093884498193834369086),(738,108202698242201285311119367),(742,125906229469331),(744,1148557009912496316),(787,711654512695975969),(808,9445881522748665798861),(810,633898146676441616215547707565),(815,633901471333153050184327495884),(836,2089311044680134223620899460161575),(857,140204578291884),(869,1878068121400131634),(912,1121530463204868198),(913,140754200363224),(914,1148505326489878670),(920,38084705520614419095715870),(921,1783487578738401321),(937,140754468831420),(939,134152566751389),(951,1153061708313116862),(952,125356473647261),(954,574473094970082794893888102536),(974,213856219611140),(975,113945095673674101466365960),(977,218254266122244),(978,140750106255527),(979,126033025614159698469126149),(981,3763586205431351590988),(982,636377351706831180215142916232),(983,13134568226422340083780),(984,213858904293420),(985,216057927548972),(986,3547445),(987,1860053722890649650),(990,3350793),(993,3285261),(994,17114833077),(996,3350799),(997,3547409),(999,3252501),(1001,3318037),(1002,3350805),(1004,30226798351064124178899015),(1006,139104663568468),(1008,3219739),(1010,3350811),(1011,3547421),(1012,3547423),(1016,3350817),(1019,3350821),(1020,1026920232117895196),(1022,3252519),(1023,3285287),(1025,3350823),(1026,77078245480485829578571935),(1027,3547433),(1029,1819486138784964626),(1030,217707194990636),(1031,1751932144374407186),(1032,222105241501740),(1033,224854020571180),(1035,213861052039244),(1036,216060075294796),(1039,3285297),(1041,3350833),(1042,220458121805900),(1043,222657145061452),(1044,218259904036963),(1045,3416373),(1046,37783101282014371540017193),(1047,210474592166826171374978236436),(1048,31131979875570177766735876),(1049,3350841),(1050,224307217989731),(1051,216060880781411),(1054,4575067281746162974748),(1056,3350845),(1057,3187007),(1062,3350847),(1063,77380587593325485431103688),(1064,3187055),(1066,3219781),(1067,3252549),(1069,3318085),(1071,124836496393917255949893682),(1072,3252551),(1073,8456732724),(1075,15200585535083281694728),(1077,140750240473255),(1078,3481929),(1079,22079807592),(1080,222108194734179),(1082,217709342736460),(1084,217711691604046),(1085,139103321890992),(1086,4464575988282216226838),(1091,257517220870620737397615394824),(1093,267426484283635822124312592404),(1095,31133566489239492302766102),(1097,3449175),(1099,3514711),(1105,4169450589554852831249),(1106,1080973868241920017),(1107,3514721),(1108,972894630655205555),(1109,7221300422609028972431230869250068),(1110,107598382910851808959569961),(1111,1032473428561865710277509947433),(1112,959377234770149510),(1113,1026930674324283433),(1115,1117009264210018333),(1116,860283745827127432),(1117,3481957),(1120,140753663131807),(1122,17114734773),(1123,9261364533069014925476),(1124,37480832969667857997201452),(1125,6247130727656345772875136406437892),(1129,6247130727656345772875137815838726),(1131,73752887527039391577047177),(1136,140750106124433),(1137,3481959),(1139,140202833854680),(1140,9445872513900345139373),(1141,77380587633871627583520972),(1144,4464621031974131597329),(1145,140754468380820),(1149,574473093641759578005508784260),(1150,32946549349750620708782124),(1151,8486403092793753395252),(1152,119998505593084561550655492),(1153,1824010081726464031),(1154,8855473082259450224692),(1156,3416445),(1157,959382182841196677),(1158,131956697145449),(1159,1026930674324349033),(1160,9445818456959444779215),(1161,125357748330601),(1168,140752589619407),(1176,7708197100478707265419444872511524),(1198,10470006881),(1203,87421308944516),(1204,9298163434072474353694),(1210,9371909852130196578344),(1220,81919253839900),(1225,1116974629257904180),(1239,119303454769224),(1254,141295700902008),(1269,1080989268317249641),(1278,1049457471775875220),(1279,13577312602188096593959),(1281,12618036868861838114889),(1282,12618009843415447625798),(1283,12618036870511105556559),(1284,131949516365927),(1285,131956831363177),(1286,80274080735366),(1287,13208364209916567396390),(1288,846776247090651269),(1289,1720444885033271358),(1291,779213455781740692),(1292,1720444882952806462),(1293,13490077833),(1294,1153061707440652489),(1295,3416421),(1296,70126220906302428157116551),(1297,108313439240333),(1298,9408812373322977894598),(1299,3383639),(1300,1153061708313116883),(1301,140200551882909),(1302,8412670170691841892436),(1303,1540282755446104086),(1304,1148541615004565708),(1305,140202833862860),(1306,1153061709319864533),(1307,9408852906269715611798),(1308,3383679),(1309,3137917),(1310,87421309042820),(1311,10671546500),(1312,115465033918161135642271766),(1313,3121521),(1314,1153060609405649132),(1315,1153058410315055156),(1316,12819202207),(1317,13208364209916567396422),(1318,136903760969800),(1319,119305065365576),(1320,136903761068104),(1321,119305065463880),(1322,210564597743672),(1323,4686036011203483385912),(1324,140204713083068),(1325,1153058408301666473),(1326,1153040263205027912),(1327,3416405),(1328,73753182891143743537709225),(1329,74357498236005668642955430),(1330,1040449725517078678),(1331,1139547611433017560),(1332,1098994319703179412),(1333,1121531563521679529),(1334,9002984002601856114889),(1336,837769048171552933),(1337,8191327264457543114887),(1338,14563311688),(1339,38388006967746293205008422),(1340,135120634412843012),(1341,62871669684270893469147278),(1342,8560262140434176327816),(1343,1112523260997050516),(1344,12483698857),(1345,972894631259349140),(1346,140753663131817),(1347,9335178535358053187725),(1348,140753663434953),(1349,977366887489404956),(1350,1144019321397502110),(1351,69275675426844),(1352,9999908916),(1353,1153060609002873020),(1354,3320765255823988736044),(1355,7896021713497137275014),(1356,1098995419684708499),(1357,1153054008510218409),(1358,257522661737839327822798422036),(1359,14430150837),(1360,13134550210372348305444),(1361,117658348609669),(1362,9445872510598051668142),(1363,6678514056394512826464),(1364,139104395829405),(1365,257522057164249056065618214932),(1366,9076843046387410083975),(1367,1085495064887853192),(1368,140754467790909),(1370,8855473099851636269140),(1371,4464503925739100766228),(1372,1031448024156020871),(1373,8302007728899599098006),(1374,3383655),(1375,1720444882952871998),(1376,1139532766213980314),(1377,77380587593335931865440432),(1378,140204444647640),(1379,38388006967746293205024816),(1380,8560320698775009566884),(1381,633902378470248625024578281678),(1382,633902378211994207992644591822),(1383,14093884498192089202719),(1384,115465033918152339079282710),(1385,118207634522244),(1386,14429642884),(1387,118759403790472),(1388,1085478022457639048),(1389,140754468339869),(1390,3121529),(1391,117107988676740),(1392,14295408774),(1393,136905708339413),(1394,12617900199),(1395,10537312390),(1396,118757793005701),(1397,1720513059183648862),(1398,9335097462319832473764),(1399,314473646385417427664969064521),(1400,9445881522749001547998),(1401,3320765255821304053764),(1402,99136086640987943144570948),(1403,623995533130310267332200071364),(1404,76171182140357687318487176),(1405,125355601207437),(1407,12618144956902162448454),(1408,9224371956382669463709),(1409,76473561146694288360972484),(1410,732891939054749636707565772838),(1411,107598124629397786098835497),(1412,140750240481341),(1413,131956697178221),(1414,9445818464106941382829),(1415,3514697),(1416,105016045330589),(1417,140749300818077),(1418,12987016787982039646225),(1420,33854018585804027250196524),(1421,125357748035653),(1422,17180385341),(1423,1040433780048076967),(1424,99136086609449551411879944),(1425,846779544954445964),(1426,940942028867007175288410374204),(1427,12685058222),(1428,3481969),(1429,99136086627470547662479430),(1430,1148538315596882077),(1431,2924873),(1433,900799097895395409),(1434,846763051541733509),(1435,8560320698775009263749),(1436,1720444882952634419),(1437,9445881522749001547966),(1438,10469777493),(1439,1121531562716471497),(1440,108202919607636519171989542),(1441,13208332683068834390054),(1442,9002898420463094104198),(1443,846764151657365651),(1444,7674638263315883761806),(1445,1031443076219043973),(1446,1139547611433173224),(1447,594278926303840326245927731336),(1448,8458527408431780868292013197697044),(1449,136904768676053),(1450,14228103265),(1451,136905708339284),(1452,136904768807125),(1453,1121531563521933513),(1454,14020088513050473570349),(1455,123708548391060),(1456,1121531562716496053),(1457,67103426624814251014062222),(1458,954848891298914388),(1459,116558702551137),(1460,314474553079800153585719427120),(1461,11363757331797856657444),(1462,16712007905),(1463,118761551200325),(1464,9002984003701568995476),(1465,105015844151461),(1466,13134568226422339821604),(1467,9298240002412830990441),(1468,1148550411634450633),(1469,38388006967746293204910118),(1470,1026918033095172228),(1471,8855464092651978825812),(1472,7748194933777994105727335526719506),(1473,13208364209916567248966),(1474,124825649627337670324174870),(1475,14228357245),(1476,1080990362527146085),(1477,945862663574979009844809146462),(1478,117112149426308),(1479,14093884496544566927454),(1480,1153058410315129045),(1481,136905708282069),(1482,74357793311820262300000297),(1483,846771848238760081),(1484,16712114228),(1485,136905574064343),(1486,136904298913973),(1487,1607853794636169276),(1488,14496743557),(1489,74357239914028594649227462),(1490,9076811514592278274246),(1491,1148541612856877204),(1492,12685000861),(1493,9003038032051945513128),(1494,17248821368),(1495,38387490413869084560539692),(1496,124825428261900238379884582),(1497,1121530463137751241),(1498,1148553161084879025),(1499,42540427933790804778730348263859986642),(1500,14496882823),(1501,7969952817076222886035),(1502,74357498236005667703169159),(1503,13208422760010325221446),(1504,1153045214162165961),(1505,9445818456959042117839),(1506,1153054010859258071),(1507,1153054010859258061),(1508,1153045214363582679),(1509,1121531562716602584),(1510,136904701681880),(1511,1098995421160833093),(1512,8412562073858579079316),(1513,103366241058973),(1514,1153024870848028841),(1515,99136086640987943144554504),(1516,140754468921532),(1517,123709353525384),(1518,9445881522749001416894),(1519,140749300924575),(1520,25703686248),(1521,4464580491881843671062),(1522,4464580491881843695638),(1523,75564874335441879278280861),(1524,4686036011203080994878),(1525,7221141998022214130079260029501476),(1526,103366240837765),(1527,846779544954445972),(1528,10470006869),(1529,16913170588),(1530,3449191),(1531,16980091054),(1532,73752444949314401467441285),(1533,1035937873579024425),(1534,14228103197),(1535,1098997070630109317),(1536,124807187701924),(1537,1153060608130064552),(1538,16912130077),(1539,2028481146425340089351532546547718),(1540,77380587633871627650638012),(1541,41211057936378048911392574108870181030),(1542,135804183289989),(1543,136351521906729),(1544,139101040255119),(1545,12101951378660031799304),(1546,12483698833),(1547,99136086640974748669059080),(1548,61147003104704681136616215439278194764),(1549,140753528930479),(1550,12617908287),(1551,1153051811836002509),(1552,1720444883154198590),(1553,8302021240249378193558),(1554,99135754491495030840434705),(1555,9261373529272213880982),(1556,1139531116677685405),(1557,12483698704),(1558,37480722248671019093557292),(1559,49187399129987718734556306274326446086),(1560,89464347826477860678443013),(1561,65289669010057028514799751),(1562,140204712845471),(1563,887303695062114436),(1564,520012606275053879589433361962851520725072),(1566,1148550408748531871),(1567,13208440776058035019846),(1568,1720444882952609823),(1569,107599010140684363347304516),(1570,2250764014361342476316),(1571,140750106263615),(1572,125357748953229),(1573,7969961827575153287318),(1574,1720444884831576111),(1575,1720444882952527919),(1576,107598382910851807147368453),(1577,33853465129440271045066768),(1578,1040453574143418569),(1579,25390246441303524251942918),(1580,9076798001594171465878),(1581,9408979023553701462238),(1582,13208337187768711176199),(1583,13208337187768912715823),(1584,4464598511229094789156),(1585,6442917929),(1586,13134568226422474448964),(1588,14610258205025279508553),(1589,16980025470),(1590,13577312604388730724423),(1591,17249050736),(1592,17247993968),(1593,1603338648727167012),(1594,141295700902000),(1595,13134550210374361849933),(1596,9445881516150925017278),(1597,9076870067985376272585),(1598,1098996520874180756),(1599,7221171720673891347223610347241540),(1600,115465402853049207104331808),(1601,114861087508177387602190381),(1602,124826203052176779900239909),(1603,99135754568059523376398344),(1604,8377363105579642174741346712346630),(1605,86440004095051986280595478),(1606,76473450488747290592059524),(1607,68176163799061),(1608,1040449725718405270),(1609,14610325770565971460142),(1610,1720444884026376251),(1611,36574064795469741308821560),(1612,33853944789827131569438764),(1613,14905473675745324285998),(1614,70126220906306276918108296),(1615,132505782591689),(1616,9445872508951535780027),(1617,1824027674583752780),(1618,1783495277937418316),(1619,16174760113),(1620,16912228437),(1621,981902929958609095),(1622,574473094970082794893887996036),(1623,74357498236005667501834374),(1624,8560262142083443769477),(1625,574473094970082798742581878982),(1626,8523395679932774531204),(1627,1720444885033402462),(1628,923341288241266833),(1629,7674638264415529607308),(1630,1144046262788169902),(1631,1067478469435760772),(1632,13208337187768711651407),(1633,88859848099756237056704551),(1634,1076486768202145926),(1635,140754200461527),(1636,1697910392141512736),(1637,515044718975902386180072808580),(1638,9445746397715736682697),(1639,140204444647649),(1640,9187451443338951557268),(1641,110510717608068),(1642,8412724203445163917340),(1643,118760746164357),(1644,139103321890964),(1645,1153060609606951141),(1646,4300366066397728973297321344311428),(1647,716158662817661060),(1648,140203907670193),(1649,314470925933311835585707646984),(1650,1035941177416278153),(1651,4990042282926429514369593045598345),(1652,309519165997544756920166334510),(1653,1085491219885859022),(1654,4464621025928227135520),(1655,36573843403006862235525142),(1656,8855464068462723014696),(1657,1148557009174192318),(1658,206716307120201),(1659,118757189099653),(1660,7010550965365929853073),(1661,139104933036248),(1662,75264118746180302954217619),(1663,118757927297159),(1664,13208377720165357969481),(1665,14093884491596093440062),(1666,140754602655916),(1667,1693419987928547369),(1668,118761685319815),(1669,1035937876733272169),(1670,30225949719762040749342724),(1671,73752887527039391577047172),(1672,1139514620848177180),(1673,68623971428218807656865558221071826988),(1674,959370086871089300),(1675,73753367372096930460377261),(1676,8855193826645483528232),(1677,1153058410180968679),(1678,9003074085041173471396),(1679,139104932995301),(1680,9076770979996407218326),(1681,1080995317645303982),(1682,12618036868861838041110),(1683,140748159950993),(1684,140204712829085),(1686,14093884496544566853711),(1687,12654961887705280823366),(1688,136904567349449),(1689,104466222629009),(1690,1148555360644874430),(1691,1031448024021876937),(1692,13134590746619634556964),(1694,1153024870847832212),(1695,16711950558),(1696,1121515068766961797),(1697,118758598484101),(1698,7859258834688257720454),(1699,12987016787982039638033),(1700,1031427680908943508),(1701,9445881521099398504670),(1702,70126147096801536703266948),(1703,140754468831389),(1704,1153060609002381469),(1705,968384432145875092),(1706,1153060609606975645),(1708,73753219784624744734957716),(1709,8449581680390569533588),(1710,1139548160517644476),(1711,140204712960173),(1712,1139529467276443796),(1713,2109620692288900960889202582781972),(1714,9076770979996205965462),(1715,136904298381460),(1716,1121518367436087446),(1717,1121499673456427156),(1718,9076798002144061571207),(1719,1121518367436087431),(1720,999903581552361607),(1721,1044931881915957383),(1722,9335025395928628043977),(1723,1139528917520589001),(1724,1098997070630109341),(1725,1139529467276443805),(1726,139102651064477),(1727,103365905580191),(1728,9445872500154570481852),(1729,139103322226904),(1730,1013431976446238921),(1731,8523409192380991725769),(1732,99516339667092),(1733,9445818463007429755049),(1734,125908377215157),(1735,1098997070629601427),(1736,1153049059701104804),(1737,77380144857966262831538351),(1738,125908377215123),(1739,9003056070092773687460),(1740,140750106206353),(1741,9445872513900143747260),(1742,1153061706366836926),(1743,9445872495206566863053),(1744,7969930299079227113605),(1745,9445881507353825247391),(1746,1135039063399170237),(1747,127008023060627),(1748,77380144848956864486310063),(1749,9150634525732254580777),(1750,65289927291497307614773383),(1751,12147990682),(1752,8560329674634894049415),(1753,9076798003793396162710),(1754,72846340934460285912645768),(1755,118760745910407),(1756,228706539601976),(1757,4464503925739234983958),(1758,1139543212245655740),(1760,140754200477909),(1761,8458606640825314068308624958464037),(1762,1139547611433148585),(1763,1139529467276443844),(1764,1148557009039925461),(1765,117110136520868),(1766,118760477474949),(1767,9371954918370355814558),(1768,1139547611433148647),(1769,1035953266741813289),(1770,123708548235321),(1771,123708548391062),(1772,4464575992129231691817),(1774,1144046262788145329),(1775,1031427681311695017),(1776,1085494515534733448),(1777,139104932913353),(1778,9408911461862038323398),(1779,224307687710798),(1781,887308094182588581),(1782,886453928013460644046087454726),(1783,139104396083357),(1784,1842018980395655174),(1785,123709689569481),(1786,1080990362527146057),(1787,1720444884026613847),(1788,972864940619661447),(1789,117111478624404),(1790,12986944728737324982289),(1792,881451091072486304541118472233),(1794,1153061705090981983),(1795,1067469673342738564),(1796,14093884498193632993367),(1797,125906632220841),(1798,175378145067084),(1799,8855504633849214902420),(1800,74961665921338910543364244),(1802,118761550553109),(1804,37480021200333676290342940),(1805,118758598410373),(1806,65289853518031261231456404),(1807,65289853518031259151007805),(1808,224306882322510),(1809,132506252427473),(1810,107598235332395619655786537),(1813,633901769136772295580465930281),(1814,77380587588826831726551188),(1815,93091014604860055328292869),(1816,1153060606586691772),(1817,92918531563652),(1818,108202919607636519910301769),(1819,108202919607636520111628361),(1820,62644818736714642346419242762200752198),(1822,132506252386505),(1823,12618036865013211799574),(1824,107598567378292547061915721),(1825,111225861386506744800010288),(1826,1837537373148790860),(1827,1918587496001439842308),(1828,49187358565167906968323662714765377540),(1829,118759403692165),(1830,118761685688467),(1831,38386900045993434027507756),(1832,900805695770468424),(1833,140750240563369),(1834,77078245480481981489201327),(1835,123709689569425),(1836,77380587633871627583324333),(1837,1693419987928686648),(1838,1585320401457225760),(1839,240187571441019956135555612716),(1840,16712130662),(1841,126459139006569),(1842,191870819483724),(1843,59485062437019033558818971714073042948),(1845,1121506819946389668),(1846,8892402627796626940069),(1847,16712130686),(1848,1153058410180968574),(1850,1139547611433017559),(1851,111225344864159682557190192),(1852,118758598426759),(1853,140749300940957),(1854,633901773564580930594388123824),(1855,1044931881915957381),(1856,140752589611216),(1857,71939646596761015184359593),(1858,3542180232303420735516),(1859,113945944521174806136946767),(1860,12618144951404268740681),(1862,1918587497101152796676),(1863,1783478785128718412),(1864,13503521126143398363185),(1865,222854899623056136557652131844),(1866,117111478845588),(1867,14295834757),(1868,74357830308926942525276326),(1869,118761551528117),(1870,9076870068535266394247),(1871,30830929165428868883472390),(1872,14496718984),(1873,1148555360645005502),(1874,123709353427077),(1875,9445881521099197178046),(1876,604186074354943536044875022504),(1877,15385134050510213890067),(1878,92919269867653),(1879,15100870713),(1880,972895731307405448),(1881,972863841242251398),(1882,1139529467410686085),(1883,13134550210374361653293),(1884,118208171507848),(1885,31131795439656287464644612),(1886,881444743842984925567394422825),(1888,4990042280206309504228332823298196),(1889,1711437685778645052),(1890,314474553005990655442641436716),(1892,886468435344661454830715985993),(1893,314474552969101674194794111049),(1894,118761551274134),(1895,1040453574210543775),(1896,111225344855152481960271920),(1897,93091014622876103306788905),(1898,810742502202318997),(1899,413828554199545819537453589313121079623688),(1900,14093884496543895789647),(1902,107598235323386772274356229),(1903,38388007003778935830306872),(1904,732891937652797084356793671688),(1905,1139548161054703773),(1906,1711436585125765173),(1907,14610393325660497461292),(1908,14093884498193834369118),(1909,38388007003775639510040632),(1910,13577312605488242360365),(1911,1010270297401734464000242696237),(1912,7268562148430935687188),(1914,13909408043660213026893),(1915,108203546837467972772610086),(1916,972894627433619589),(1917,139104060448925),(1918,1841997539046645766),(1919,887312491222302853),(1920,614085967227608361769584795798),(1922,13208422760010325221414),(1923,945894393560867997995703713830),(1924,117111478624413),(1925,13208337187768711503919),(1926,111225344837124888237309997),(1927,14647097629632178044934),(1928,12618000836216192884758),(1929,14093884498192559104071),(1932,732891939054749633958316777477),(1933,115465033918169381509677135),(1934,4575224925327454732316),(1937,6004321182859828947085543893696518),(1938,1139510217903104079),(1940,1000343807017002160010809196548),(1941,945862663575195216163168436318),(1942,1711436585125773371),(1945,8412471971626508255260),(1946,1825632291587963895034968969199622),(1948,7010605008561659625614),(1949,1240295783936681523612292846278446338097627617774464130093007067217926),(1950,221502996905067614755245850330154633730705906957615110),(1951,15053115190025522962517),(1952,2194755117516947126656064303126552666087470757614587019270),(1953,732893450322704615037775151112),(1954,16980090908),(1955,886398317425758372751909134373),(1958,8892362091551220351172),(1964,1720444882952626235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570541,get4 s2570541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3040bcc0590795 0x20a43db82b70662 0xda460c875b0cc6 0x160c27584411332) (w 0xfc443a899f1b06 0x14e42978527090a 0xc2c16b417f8a7e 0x1e444cf41838362)) (q (w 0x1214250840102fe 0x2c3c4778a5f11da 0x1c5447a8b2911ee 0x2bc00b852f05ca) (w 0x53c1fc417f812e 0x1e442c1816f08ce 0x255c7a2893d124e 0x31c1fd8291133e))) (q (q (w 0x5fc07480f51e3a 0x1c5447a8b290a4e 0x14e42a1852f05ca 0x25c05780170a7e) (w 0xadc19840979352 0x22ac169836f1bce 0x12da057c1b70942 0x107c063c54114f2)) (q (w 0xb4c057836f056e 0x2be0db84850942 0x31cc27a8e8f0a45 0x3bc6f887a3113e) (w 0x31405780f501ee 0x5c2428097036e 0x297c47c87b5100e 0x23b451388ef143e)))) (q (q (q (w 0x3a9a04bc2e50e2a 0x31c1f8417f8cee 0xadc68683311e6a 0x2ebc2e340c7890a) (w 0x228408f81df0a8e 0x206454a83311052 0xf2a0fbc3f110ea 0x20d41b985c703f6)) (q (w 0x2c3c4768abd10ba 0x7ec137420d91ee 0x77c2e341fb840a 0xf2c1b988530b1a) (w 0x2134409833f03f6 0x109429f8541041a 0x12dc0fb841b084e 0xc1c3a1839f0f6e))) (q (q (w 0x31c16982d10362 0x147447b8b0f157a 0x128427a85190a1e 0x23bc4768a2714be) (w 0xb9438a88f90f6a 0xa2422e40c7890a 0x7741e582110516 0x2a541cb80591102)) (q (w 0x267a0eec2071032 0xa344d289ab08f2 0x8441b988570e66 0x12dc01c80410796) (w 0x107c20d853f0a82 0x3140d882b503ba 0x216c43841f785ca 0x1041e585c706e6))))) (q (q (q (q (w 0x12dc20d84250072 0x1d0c1cf81dd0f6e 0x6c40fb82d1060e 0x2c3c55e80c7018a) (w 0x1464287851d11ee 0x289c52f84a109ea 0x201c3da88ef11da 0x1214172871511f2)) (q (w 0x97c79e8f40818f 0x84c36382b5061a 0x5416982d7041e 0x14640638001036a) (w 0x1ed440384a109ea 0x297c4768abd11f2 0x1214172871511de 0x21e453c8f10818f))) (q (q (w 0x121406287a30192 0x32628c80ef01ee 0x289c47c88070596 0x31c172871511da) (w 0x163c33b8e9883bb 0x1c1c4d141f78e0e 0x12da0fdc3410eda 0x107c2a0820d8246)) (q (w 0x37c400383f10fb6 0x1e07780f7090a 0x8ae1cb80590791 0x92632288291199) (w 0xa2413081ad0309 0x1edc3958a950292 0xe7401f82111052 0x48425b803d008a)))) (q (q (q (w 0xfc43f887e5144e 0x7841ce8ef6807f 0x1edc3a388290c8a 0x228401f85470e52) (w 0x21e44138819119e 0x242447c87e9100e 0x1c544768abd11de 0x146427a850f090a)) (q (w 0x1edc1248746807f 0x267c3c081fa8493 0x7ee4d282490e4e 0x20340a3c33f028d) (w 0x1edc41488470fc6 0x7ec34c828b0e82 0x1044d582110b8e 0x14fc2a084b70072))) (q (q (w 0xfc20f841b084a 0x3240d882cd000e 0x77428784f50a32 0x5c29380c701de) (w 0x289c48488f9100e 0x23d459488ed157a 0x1c5447780970a3a 0x2ba01fc48505ca)) (q (w 0xfc0db80c50192 0x1ed44038017090a 0x23bc50f8a5f11f2 0xb9438a88ed144e) (w 0xefc0e0403f812e 0xcc406e84b71c7e 0x3d344c8409786e6 0xe34553898b11fe)))))) (q (q (q (q (q (w 0x20644408f3b1342 0x3c8c2dc8213050e 0x150c10688271002 0x20643eb8a2710c6) (w 0x16fc60c8294815f 0x15d404d84b70186 0x2bc2988c070ae6 0x84c791822d045e)) (q (w 0x5400c880b041e 0x25c001801f06d2 0x1fd4400882110a6 0x289c413881707e2) (w 0x2ca447c87cb100e 0x10041b084f511ea 0x1c544778a5f0942 0x1ffc7914019890a))) (q (q (w 0x29e43ed801f002a 0x12dc2e080dd0246 0x6420f84250a82 0x201c55e8a270d8e) (w 0x23bc52f84a111f2 0x3ca200cc4850e2a 0x106c0bc40978fea 0x216c4138373083e)) (q (w 0x1400080c5012e 0x128427a84010032 0x23dc4038a5f161e 0x121438a88f911de) (w 0x2ca40bb4019944e 0x31ac47a8997017a 0x2e44d4870f0dea 0x1c34298852f0a22)))) (q (q (q (w 0x25e01f80170a4e 0x6404dc113133e 0x1c5200cc03f002e 0x6600c88ed0136) (w 0x26e3ad866310bd 0x39241b9885b0fe9 0x12dc01c80410796 0x2be000841f0836)) (q (w 0x1647248041096d 0x209c10387f5072e 0x36f2057c001015e 0x26844cf89a5064a) (w 0x1fc0b240b9930a 0x1d7c19d822d05d2 0x6ac0ef80db0d7e 0x70472484b70b82))) (q (q (w 0x30641e183bb08a6 0xcc410380b90136 0x2ca451c8abd0fce 0x212c40087f511ea) (w 0x205c3df87ed104e 0x3c7440c88630a86 0x2c3c20080af07e2 0x128427a88ed144e)) (q (w 0x23e440388ef14be 0x1fe242871511ee 0x48c25b8f3b0171 0xc00f8369002a) (w 0x1f5c47a8b2900fe 0x206443185431102 0x289c5878401015e 0x297c25084f511da))))) (q (q (q (q (w 0x23dc47c880711de 0x644d484850e2a 0x26a200cc017007e 0x5c00c89851e4a) (w 0x2c200ccc63007e 0x261437c89ab02ee 0x1c5447a8b290a22 0x14bc29889a90a4e)) (q (w 0xfc00b8019012e 0x1fe36f85ac8033 0x323a04bc0ed01cd 0xd6200cc019007e) (w 0x26ac1a083250ef6 0x26a42978531130a 0x6601f80170032 0xd62057c5ff0b59))) (q (q (w 0x19640ea40b1974e 0x2be2c780ae8173 0x1a8205ec0d514f1 0x30e34c86750516) (w 0x24f43cc83231181 0x3a063c957134a 0x305415882751ae2 0xaf415f81cf03a6)) (q (w 0xc8c3ab82db06aa 0x16dc19a8957127a 0x1bf44cf80c70d1e 0x143c4cf40c78ff2) (w 0x39e084893c8193 0x7d401f851d151d 0xa1c1aa40ed8a1e 0x7d4076801882ef)))) (q (q (q (w 0x1edc414887882f3 0x4243ab80c70566 0x1ca43fc86fd127a 0x23b44c281f51472) (w 0xfc242870f0a3a 0x14fc2a1852f0a4e 0x640fa801702f2 0x484746401983ea)) (q (w 0x5e616d8984818f 0x82a0d5ceb70625 0x262a0e0c68918be 0x99c0c241dd99aa) (w 0x7ee645820b04d2 0x7ec103c295185d 0x3c8c74f805f035a 0x35c3db8c850b16))) (q (q (w 0x12dc07c800501b2 0x1f3c3fe87f11046 0x1cc443a83f1018e 0x164c0ee8eaf09ea) (w 0x19043a08a2703ea 0x8bc76b40c78c6a 0x1fbc40780810352 0x1f3c64287c3103e)) (q (w 0x31410887cd0fa2 0x2f4020803901f2 0x109c2a084b701aa 0x3abc063841f0836) (w 0x289c0fa859303ba 0x51a063c6350c82 0x1f843d98903108e 0x3c8c3fd88010ffa))))))) (q (q (q (q (q (q (w 0x146c363858b04be 0x4c00d8f191dba 0x190406380030002 0x13d42428b250e82) (w 0x201c4768519002e 0x287c47c87cb0fd2 0x3abc38a88ef1212 0x164c287851d03ba)) (q (w 0x127c0fa803f0032 0x6b404c8184818f 0x2dc05f81848133 0x264612805f0422) (w 0xc4c11782e91912 0x1f2440188410fe2 0x107c7228e9f0e62 0x1406a80d7096e))) (q (q (w 0x146400b84f5090a 0x289c47c87e9100e 0x1b1c47b8b0f11da 0x168c0d9859d0b16) (w 0x23bc50f849f0e8a 0x14740ee8eaf0e2a 0x7d401f85930a1e 0xe410840998032)) (q (w 0x12dc11780b30082 0x150404083130352 0x107c20d8427084a 0x1f0c40f883f0fde) (w 0x1f443e987cf102e 0x26407c8e470f9a 0x31442ce85a30366 0x13d424280c70e8a)))) (q (q (q (w 0x1f2c4038519002e 0x289c4778a1f11f2 0x1c5447a8b2911da 0x143c28e81dd1d5e) (w 0x7d401f80190b26 0x99c52b4041893e 0x1ca4626820b04d6 0x3c8c02f82070103)) (q (w 0x2c940fc8641190a 0x1a8204cc7291472 0xf32059c2110782 0x19c405982050d26) (w 0x8bc1748c890ebe 0x1d142d181b30626 0x1edc2c58e9f0132 0x1406a80d9096e))) (q (q (w 0x23643948a39144e 0x162c7914099904e 0x4009801b1dba 0x2104411809901f2) (w 0x14fc79f88030faa 0x5c27a84850082 0x23e440388ed0a32 0x2c3c4778909143e)) (q (w 0x1c5447a8b2911ee 0x143c28e81dd1d5e 0x7d401f80190b26 0x7044084041893e) (w 0x1d0432087b70572 0x2662c58abd0b3e 0x262059c7410b29 0x6ac25b87470b36))))) (q (q (q (q (w 0x162c3db82b901ba 0x3b7c4084099944e 0x82c1488c831d22 0x20479181e500c2) (w 0x2cc3db87470b32 0x26474f84b701ba 0x1ca451c8a27000a 0xaea002c82711b2)) (q (w 0x166c3db874705d6 0x1419880c50b32 0x3cfc40187bd1082 0xd9c076853f0e52) (w 0x289c02084a106de 0x201c52f8a1f1212 0x1c5447c88ef11da 0x147428c81dd1d5e))) (q (q (w 0x5c242850f09ea 0x642c981f5007e 0x14bc2888f32800b 0x26a4196899e8083) (w 0x5c01f8041130a 0x1400c859303ea 0x5e04b84a0800b 0xd7a00cc00512dd)) (q (w 0x24f201fc35d1456 0x36d2020c98501ea 0xd12030c0770c46 0x2061ac835f0542) (w 0x185c0e2864f0b61 0xe1c0368228812f 0x292454083548133 0x2fe1a28e52816f)))) (q (q (q (w 0x1dec04083290636 0x21ec14b8aa4818f 0x167a06bc6f9064a 0xbf40cf40d98b16) (w 0x29fa076c1290152 0x31746f640f98d9a 0x6163028d96828f 0x1820d4c397096d)) (q (w 0x22432d406189d6 0x6ae0b98755010e 0x6b6383834d1ca9 0x52c11c808b001d) (w 0x22e0b9816f029a 0x70634c86610edd 0x6120eec6350b45 0x2fa0fdc6fd0392))) (q (q (w 0x1e140408319064e 0xc7c14c80ca8103 0x20c0b681730316 0x2fe05080ca8107) (w 0x62e14d82a30471 0x25ba045c31f0115 0x81e00289a9018e 0x20449e420d8192)) (q (w 0x836106800512de 0x26a20d4c1210351 0x1474103420f818e 0x6aa103c9ab041a) (w 0xb7c16d86e30392 0x2f9a0d5c6f9065e 0x10dc3b4420d8daa 0x9260748e10845f)))))) (q (q (q (q (q (w 0xf32130c14b04fd 0x19466f42638882 0x9a609c827f00da 0x9be23a86230d75) (w 0x12141c780c1002d 0x14444a840178a12 0xa36333869e8513 0x70c04886e3150d)) (q (w 0xb6c0b982df0356 0x2da0d5ca110df2 0xb6c0e180b7829a 0x5ba14ac3231b12) (w 0xace1aa82a1016e 0x35a15cc0df001d 0xaee4d480d78f22 0x2cc3db85bb10e1))) (q (q (w 0x1d747ac8f2d05e2 0x3a7a059c7291472 0x2e0406087b70b76 0x9b4021833b023e) (w 0x1d7421088271096 0x121451384b31472 0x1d7421088270166 0x289c51c84a10966)) (q (w 0x14642838a5f1212 0x1c3c5f288ef11da 0x81c242872917d2 0x147414a893c8167) (w 0xbae103854312ae 0xbaa176c7d90f6d 0x267a073c51d01ce 0x2a0411442eb8576)))) (q (q (q (w 0xbbe0e48e0b0c3a 0x14bc00c80e705d5 0x4a409c40e7840e 0x49413042f580ca) (w 0x39e073898484c3 0xd7c17ec2a11491 0x2a045ef431386b2 0xc4e18983290636)) (q (w 0x3c0449e43158f22 0x15c45f28511023a 0xc6638684af0932 0xcb616d821906a9) (w 0xe544138c171935 0x2a2c48f8507093e 0x9b419683230a3a 0x32dc02b80730842))) (q (q (w 0x2c3c09c813d0966 0x47428c8a271472 0x2f9419a88ed11ee 0x12145f480b30e1e) (w 0x640738319040e 0x64073831905d6 0xaec18c899e85d7 0x6417580e90166)) (q (w 0x76200cc98501ce 0x2ce10f82270c2e 0x1d7a073c3691d25 0x2d7c4cc42bb8cd6) (w 0xe41e442eb933e 0x23b45138397096e 0xbb201cc8f7161e 0xbb624287290a0e))))) (q (q (q (q (w 0x266218cc1e3141d 0x1cb478e432d9bae 0xfe219ec39b171e 0x7ac045433f8aae) (w 0xc544d4436d83d2 0x1284003851906e7 0x23b401c8a5f144e 0x64242870f11de)) (q (w 0x255c297899f0a72 0xb3a003c2070a86 0x3a41754039848a 0x1c3c4778a5f0942) (w 0x81c2978485000e 0xbb2003c00512de 0xbb61b380c1056e 0xe7e3cc82ab1625))) (q (q (w 0x1a6c2e3825f1c9d 0x26c43883070e8a 0x39c15b87b705aa 0x41c07e800f006e) (w 0x26945ae81bf04d2 0xbb425b811d073e 0x149c002836906ce 0x14bc4cf854312ae)) (q (w 0x289c48488f90f6a 0x23d459488ed157a 0x14fc3948519104e 0x24f479f87f70a72) (w 0x81c38788ef0a3a 0x1c24f84850032 0x37c0838a3c800f 0x1c4cc82eb1bae)))) (q (q (q (w 0x14bc4cf854312ae 0xdcc103851d127a 0x150c2978957133e 0x19ac34d4007840e) (w 0x14003896e81bf 0x3dc3d18878800f 0x267a0dfc4a101de 0x141c28782ed065a)) (q (w 0x10840df8519023a 0x12cc0218a39196e 0x23b42428a5f144e 0x81c3878be511de) (w 0x2420dfc0070032 0x3bec0b9841304b6 0x4e403680731e8a 0x128407480f5127a))) (q (q (w 0x2f94477811d14be 0x1c00c84850e1e 0x128200cc1bf1352 0x23bc08e8a5f0492) (w 0x126400c870f17ca 0x1c3868485095e 0x192c37a807e8033 0x354203fccdb0c2e)) (q (w 0x26ec4db893f0f1e 0x48400b8f448493 0x255c2598477023e 0x297c5138a390f22) (w 0x2f9447788ed062a 0x1c10384850e1e 0x641dc8b1b0dea 0x3a00bc1bf1352)))))))) (q (q (q (q (q (q (q (w 0x3d1406980231cf2 0x144425980c1127a 0x267c2788a270a02 0x2f9400b88ed023a) (w 0x12bc24c83b90e1e 0x64003870d090a 0x21d200bc1bf1352 0x142478581e30ffa)) (q (w 0xcf46818f070b16 0x18744d189a10736 0xe3402183e50c22 0x289c55e8a390966) (w 0x26943878be511da 0x12142b884eb00c2 0x6fc0038207000a 0x1dc00c840106c2))) (q (q (w 0x2692011c0171332 0x1864d48c711aa2 0x7ac20b8ddd0901 0x268c74f861100d2) (w 0x3bf2060c38d1332 0x340c7838e2104ce 0x18434780c10736 0x384408380fd001e)) (q (w 0x2af451c84b30086 0x24f4476811d144e 0x1404288870f17ca 0x126400b8023133e) (w 0x143868485095e 0x6fc00382070eb2 0x5da003c0190802 0x25ba00bc69f066a)))) (q (q (q (w 0xf12002c005000e 0x329c1ad400787fe 0x8e14b8ba88033 0x1d42060c4e914b5) (w 0x183c68d40d38f12 0x6fe0e28aec82ef 0x172a0f1ca4303f1 0x11cc1fc42078cf2)) (q (w 0x188c14d822884b7 0xa6c0f3822684d3 0xbae33f86b883cf 0x2f4a176c663177d) (w 0x2bb411c432d865e 0xdce00289a6867b 0xcf21cfc6111b61 0x9c418e8ddf1802))) (q (q (w 0x259a18ec2250452 0x4246b3833d85ea 0x2a5a1ddc4ed1a86 0xeec6b382e1008e) (w 0xeee27686f30212 0x1c821dfc4af17e2 0x50c08e821b111e 0x13b437981091ace)) (q (w 0x18844d2421b835e 0x86c5f843ed96da 0x86e4d48999077e 0xefe31087930e45) (w 0x26a210dc21b06e5 0x38ca10dc21b0192 0xeec06443ef80da 0xdcc25789a10392))))) (q (q (q (q (w 0x381c2d7421b8436 0x26a410d8bf08777 0xffe1c583e88437 0x1dd4203c05503e5) (w 0x39ac11282e104e2 0x1b7427780770c4a 0x108e3798a6b0e06 0x32b41f9842d07fd)) (q (w 0xedc029814087ff 0x108c0e38cad07fe 0x1c0c39187ad07ff 0x29ac03b84ef0db2) (w 0x12bc24c821b0c4a 0x299a10dc3730de6 0x307c3a6442389da 0x2f5416e442791d6))) (q (q (w 0xb7637983250f16 0xe542d08b2f1655 0x183c5a644378b16 0x269422784371346) (w 0x1bcc4cc8b1b133e 0x6bc21bcdc50846 0x115e1b9821b05ba 0x86c22b832501f1)) (q (w 0x121454e89a288af 0x3a421b89990e06 0x86c16e81af08ae 0xc7216ec9a106e6) (w 0x17341f7831d8392 0x86c1b982dd0c36 0x378c18e83fe85bb 0xb74312807709de)))) (q (q (q (w 0xdcc25784990436 0x268c3318eca8437 0x26a44cc899f134a 0x37e62680de85bb) (w 0xfbe31087870e45 0x16cc2d780311c0d 0xb6c15e8a708063 0x18ec67443ff85be)) (q (w 0x115e47d8226886f 0x24ea201c6bf0805 0x3a8400744598656 0x86e10d898488bb) (w 0xefa23cc38715ed 0xfb44cf43bf89da 0x19341bc85b087db 0x3524600803089ef))) (q (q (w 0x14262778a5a89f3 0x370a28dc3a507f1 0x38fc447889114be 0x148e2c58367090a) (w 0x1b2c25082cb0b41 0x1a82165ca5f143e 0xe34259453b8882 0x151e33084808a83)) (q (w 0xeca2c1c395187d 0xdfc2d8458d8d02 0x5ba2cac61d0396 0x267a0c6c2b3031a) (w 0x165e1b982b38f2e 0x198c1ca8b8510cd 0x14642838a948b33 0x16ee30d8bca8b37)))))) (q (q (q (q (q (w 0x26aa2dec3031839 0x143c2cb45bf8a5e 0x1afc69745979352 0x173657783951406) (w 0x1672310c6630a5e 0x162c1b385230e82 0x121471f8891143e 0x190e30787228b3b)) (q (w 0x191e4cf860f16d9 0x268a324cb6d133d 0x15c44346478c8e 0x13b46b3814101d2) (w 0x4741ca8367090a 0x16764cf86470b3a 0x2972323c1bb1529 0x86c002859d14a6))) (q (q (w 0x167628783730b2e 0x266232cc7fd1d1d 0x348c69a46738a12 0xa8414b83451d46) (w 0x19fe0d782d48ceb 0x2792340c3bf133d 0x14244d9468996da 0xdcc28786808a13)) (q (w 0x1a4e30d89a08d03 0xb7234ecb6d13b5 0x1bbc0bb83b916da 0x167434086930d3a) (w 0x1c8a16ec59706e6 0x294c28486818c36 0x1c7438086888a13 0xb74349869d0dde)))) (q (q (q (w 0xdcc2cb80050a12 0x266216ec50f0b3a 0x26a2284c99f0182 0xe6c57942dd85ba) (w 0xe342a3439d873a 0x1e4429789e08a8f 0xb522cbc73f139a 0xf1216acaab0d8e)) (q (w 0xecc2e9459d8882 0xba4121883c8ba7 0x28fc08380828487 0x1e2c1b9408380e6) (w 0x198c2e642dd85ba 0x1bb40bb89a28b9b 0x1c9c50f8c7e8d13 0x121471f85231122))) (q (q (w 0x31fa291c58b06ce 0xb2e50f82cb0e4e 0x2d0c52586671ccd 0x162c29182cb1186) (w 0x3dc1ca848506ce 0x2cac3488a4a8d27 0x222c16588691186 0x2db234ec3670b16)) (q (w 0x1cae4d0899f0c36 0x1a4e37681f50d26 0x1214349869d0e55 0x19cc344839507da) (w 0xd9c16543ed8dda 0x188403042cb8b16 0x1cfc2428511127a 0x18637681771346))))) (q (q (q (q (w 0x280c0a384490cb1 0x21a444888c3078a 0x162c29183670596 0xb7410d81f5090a) (w 0x186c4d189a1072a 0x1bb40bb80611ce2 0x19cc10d82dd07da 0x29241ac406185ba)) (q (w 0x2c4c17e83588437 0x2f7c60a8cdc85bb 0xbf6194831b0656 0xfb61ac82731549) (w 0xb44181844986be 0x13bc38d45238dda 0x2a7232cc7030c1a 0x346c4d14689836e))) (q (q (w 0x268c32c89988d27 0x181c71646598dda 0x1a4c4d1893d1e8a 0x3d407485930dda) (w 0x268c30089a08d3b 0x1bb4349869d0c03 0x1c6e02f8c168d3b 0xd7a395c4511849)) (q (w 0x1d3c39c872b1856 0x22b416a86330606 0x22343da86ed036e 0x128444488bb10da) (w 0x344423b42d586ce 0x221451c82d50a22 0x1bb424283670942 0x1a4a16ac6590a5e)))) (q (q (q (w 0xb5616a86ed0c02 0x1c0c300c423133d 0x18434e82d51346 0x1c8c277899885ab) (w 0x266430f8e2c8cb3 0x1a4e32c893d1e8a 0x1a4c50182cb1121 0x3a437684850b26)) (q (w 0x18644cc42cb81ea 0x2692349c6590d26 0x1b5c7a289a11812 0x184c4d2469d8dda) (w 0x1a7438e87319342 0x14bc16586930c42 0x3a416a86ed090a 0x3d1406942cb81ea))) (q (q (w 0x34e37686d7133e 0x3d607a82cb0c02 0x24f47a283ed15b5 0x2682165c5110dda) (w 0x109a1f6c9990c32 0x267c4cc81fd0c32 0x294c32c8cfb0dae 0x17020fec6ed0e1a)) (q (w 0x1ed447185230d8e 0x2382291c899112a 0x255c17b807905fa 0x150c6b38ba10282) (w 0x148c71f84b3023a 0x1cc4069866302b6 0x44c2768b6d0846 0x12644b7899f0d12))))))) (q (q (q (q (q (q (w 0xe541dc82c5090a 0xb5407a82cb03fa 0x357c1a2406180c2 0x2ed207ac76d01a7) (w 0x1bb42e841fd8d46 0xb566af8d048597 0x1daa17ec05f1641 0x1cd45fb83451836)) (q (w 0x39bc4d582cb0652 0x10ec5ee406180c2 0xe72165c7350ed6 0x26121cecaff1bee) (w 0x14444c54523864a 0x170619583251276 0x2a922e8c0f91309 0xd7c1ac82730dda))) (q (q (w 0x1d42211c4230b82 0x148c21186d70dda 0x22aa030c78b00c2 0x223444487b51176) (w 0x17060c188d28847 0x180616b8ab11155 0x13b406b85a71805 0x2d322d3c3250f16)) (q (w 0x188603085d50dda 0x19cc32cc4ef12e1 0x176c2ee85d50e46 0x18843c580611cc2) (w 0x26dc68f89b28d13 0x1c8c2f185e909de 0x25f2349c5d50f16 0x19644bc85e11a3e)))) (q (q (q (w 0x19cc2f089a48cb3 0x1a4c32c89a11a3e 0x1842ea8e610e46 0x186344878b0c42) (w 0x37ac1c383291c61 0x17fc2d685af0066 0x18862c786f50c96 0x23ca1b9c06106e5)) (q (w 0x1844d346598212 0x1a2608e84b48ce7 0x1d8433586690805 0x4e2201cc410ec6) (w 0x3c51f869380ce 0x16b405c85b28d3b 0x1442e740b98dea 0x74c718838680a3))) (q (q (w 0xfe423086bc8d47 0x16b439b8ca706f2 0x25c431088b288c3 0x251c33c8ac28e3b) (w 0x175449c85f317ee 0x17cc4ed47418656 0x11d4325875792ee 0x1d6e2ea86bb0d6a)) (q (w 0x25ba3b6c67917ed 0x17cc4b7477585ca 0xd7c6538ca11342 0x1d6a3bcc3730ce6) (w 0x329c33c87410a22 0x1c743bc831b17ee 0x19cc16283730932 0x1d061718cf08e3b))))) (q (q (q (q (w 0x25ba3adc20912e1 0x1c743bcc9a50bf2 0x76238ec3730ce6 0x88473f86b50c96) (w 0xc6c5fb8b1f0cf2 0xb141558a850652 0xa5c37a8aa48f27 0x26623d0c35f121a)) (q (w 0x1e4c3d047a980ee 0xdcc2ea86730e3a 0x1e8654082268f27 0xca418d8b1f0f52) (w 0xdcc2ea871d0f26 0x328436f84608e3b 0x118632586f51b36 0x33ca38ec71d1345))) (q (q (w 0x17ac4ed47938d06 0x1bd452c47a993be 0x1ee634185ca8f5b 0x1eee4c685f312d9) (w 0x1a8c4c347bd9806 0x192c23085af0b5a 0x12643de86f50b1e 0x1c7433983730baa)) (q (w 0x26442fc896c8f7b 0xdcc3de87788f7f 0x19e435a47bd8ce6 0x1efc5fb864b194e) (w 0x1ef418d83250f76 0x1c7433983730baa 0x8823deca850f77 0x7240df8a81163e)))) (q (q (q (w 0x2614486858f1c16 0x1c7433987bd0baa 0x1e820dfc3730f76 0xc9458f898700ee) (w 0x1eec0df83290636 0x6fe38e83730baa 0x374c2fc846113e1 0x14444ee47bb8baa)) (q (w 0x25243dd897b01ae 0x26d44c78659064a 0x1c743398373037e 0x16b419286a2837f) (w 0x163c32586210b5e 0x342c4be89790dea 0x2a144d246218baa 0x17dc2f886210cb3))) (q (q (w 0x1a8e24c83b90bfa 0x3a0c2168d730765 0xaac5fb86790d76 0x1c7618d8329163e) (w 0x1a8c4d184af134a 0x17f42fb85f10c42 0x175424c81bf0772 0x31ba0dfc67306e6)) (q (w 0x27c2310c96f0bf2 0xdca351c97b0bf2 0x18860df86730c42 0x6161bf81cb0309) (w 0x1b5c1f185ab0ea9 0x12042e78297197a 0xe7c1d581eb00d2 0x163c37a877b0f1e)))))) (q (q (q (q (q (w 0x38c0b7406980ee 0x126407e8e11073f 0x1a400743e3895e 0x1e441f186f5030a) (w 0x1e444cf8511127a 0x18448689990baa 0x18840df86730f1e 0x144449f406186e6)) (q (w 0x89c03b89b100d3 0xd4c18d832b163e 0x18844d180610652 0x6fc3c883730baa) (w 0x1842fb8c6e80c3 0x1861b98673037e 0x61655e8a391e0d 0x25c44be846112f1))) (q (q (w 0x31c400285d50cb2 0x142f385df0bb2 0x6fe030873f0ce6 0x192c3d0827d0d69) (w 0x251c540807717ee 0x1cfc49c894b0492 0x25da124c32b0636 0xd4e4b889791cfa)) (q (w 0x9bc35a864b13b5 0x266403b87a104fa 0x1754653851106a6 0xc6c5fb8a0b000a) (w 0x6fc2dc8249000a 0x17642ef85e70baa 0x31c40308673000a 0x1cfc33980050bbe)))) (q (q (q (w 0x179400241bf80c2 0x18603081bf0ce6 0x2fdc19483450f25 0x92630a8460837f) (w 0x279a00cca490031 0x1702137c9e90bbe 0x1db435a435384ba 0xf8e6508ca686e7)) (q (w 0x1ee2230c1c909f1 0x13e63838239163e 0x8e2310c3791605 0x177406c46598ca6) (w 0x3aa412885ae81b3 0x1bd436b86d91b36 0x19ce30987870c96 0x3aa23b6c5ff1a39))) (q (q (w 0x2f23c9c74d0dbe 0x13b42c347b98086 0x1ef602c8b208f77 0xb3a3dfca310b01) (w 0x41c59a47c18362 0x4ec01785b28f87 0x562017c06f06fe 0x13c409e44fd89fa)) (q (w 0x29c14185d28f8f 0xb461b40ab8156 0x174e2688d868507 0x31ea3e4c7051ce9) (w 0x132475a47cb8e16 0x13de30a84f68f9f 0x39023e8c5dd1c49 0x133c75847d38bda))))) (q (q (q (q (w 0x1f5e2ef8e428fab 0x3af22d4c6f10b51 0x175c70047d98bea 0x1c6e2fd871a8fbf) (w 0x3b3a3f0c5371a8d 0x1e1405847e38aa6 0xc5618a896e8163 0x19d2076c00d01d9)) (q (w 0x1bf423046758556 0x2ae13d80aa88c3 0x6aa13dc5e115dd 0x17842e641ab865e) (w 0x2ee1cb80ba8b9b 0xf6c1ec81e70cb5 0x8e4253840f0712 0x2412a81d7057a))) (q (q (w 0x1ba425585ab1a8a 0x1be416f86e30eaa 0x45e197811705b6 0x1d4412c84e30cb5) (w 0x1c8c2d28d410712 0x137c36d84a3081e 0x1bb45c886d70e9a 0x176c71b41e78f12)) (q (w 0xf6e26a87e287b3 0x982076c3f701d9 0xd9c71540fd81fa 0x137e3818dd084c3) (w 0x1c8a2d2c3670941 0x2bca30fc61f09de 0x19623c4c44b00ba 0x19663a887530e72)))) (q (q (q (w 0x2db2213c737084d 0x91c34d47e387da 0xf143c483c88fe7 0x53c0cd43c98bf6) (w 0x1e2613c81f68337 0x25c2035c06b0275 0x17644bd47f59166 0x25f23fbcdd312f2)) (q (w 0x25e23fcc5df0bce 0x1fd645987f50be2 0x1d6e1048d190eb5 0x3aa23ffc5f91349) (w 0x20262c7876d04a2 0x13e21d5c3ab001d 0x26d20c5c18b0caa 0x279a2ecc5f10bb2))) (q (q (w 0x17662ec89b30bca 0x19e46f0804b1d05 0x2e241374655846e 0x251c2f5894a84df) (w 0x26dc2ef89b49017 0x20ac50f8600901f 0x20ac5a84601836e 0xee01d81e4902b)) (q (w 0x15fa0f2c49107f1 0x6fc52c446788ce 0x1cd44748a348aff 0xd4c5fb481d8dee) (w 0x2bfa1a9c3031e8a 0x207e20c8c810d82 0x208631986911e55 0x3c8a41cc5f31029))))))))) (q (q (q (q (q (q (q (q (w 0x28c0cf483b836a 0x1b1c1b885a0907f 0x67c21780ce86e3 0x9540ec48418146) (w 0x8e2423c2211cfe 0x11ac1f4427384e6 0x213622586989097 0x2cda0bbc78b02ed)) (q (w 0x213242cc58f0396 0x18de6fb83f10c6e 0xc2e182830b1021 0x6f4717836b1541) (w 0x232c3358636837b 0xb5c15b81bb0662 0x1f4c43a463785a2 0x10ac25a89010916))) (q (q (w 0x26aa3e9ca270a5e 0xb42426c6f70afe 0x40c5a3485f856a 0x21963068b3e90c7) (w 0xfe2433c5f70d31 0xd8445748698702 0x24042108c9290db 0xdd2439c4b91482)) (q (w 0x113c664487790a6 0x9b450c487b9cb6 0x28e44398a41096a 0xfd42b54873944e) (w 0x122c25a456b87e6 0x1ee4259487f8a72 0x289c29c848b10e6 0x1e743e680fa8f73)))) (q (q (q (w 0x1a7c31f8ee681f7 0x21d4399844b0d42 0x1e8c09089008c7f 0x15ec2828c688243) (w 0x145454a47339cba 0x1f362938d828f3b 0x12d424589010c7d 0x27e04f80ca90e7)) (q (w 0xd4c440c7910891 0x1ed40a0806512de 0x3c01b871311f2 0x40407484e10dee) (w 0x21a21a9c9a7021e 0x12943c884ad1242 0xd4c2708d610922 0xc0c4404353930a))) (q (q (w 0x1ed45138a2f05a2 0x269c38988f911da 0x138437b80e90f9a 0x1c4c4d344ad823a) (w 0x1f3425a8a2711da 0x13842568d610906 0x267c4c28353023a 0x18142d58d9086a7)) (q (w 0x1244213874d1b8e 0x24845fb856f0e6e 0xc543c88d831102 0x303c270896f0dee) (w 0xc562578353133e 0x161c490884f19d5 0xd4e3c684e11512 0x2dd47694315862a))))) (q (q (q (q (w 0x18cc2b7c1b7095b 0x16ae66d874d13b6 0x180445780e9179d 0x314579478d8dee) (w 0x741b287b91d12 0x22bc16b86c9056e 0x201c47781b71da6 0x23b451388f90f6a)) (q (w 0xb5a00ec5fd0e26 0x623dcc8af1c2a 0x1d443a987390ca6 0xc5618a899e8033) (w 0x1f36273870319f5 0x15f40cf4315862a 0x213e030899a8afb 0xd741af827917ed))) (q (q (w 0x16a62d487229103 0x220e16b82b718ad 0x1bdc442c4910945 0x17545618e62910f) (w 0x222e03b8ad89113 0x202632585ff1011 0x2c7c35a864b108d 0x3a430046b58c16)) (q (w 0xd14653835c908f 0x1bdc52c83290636 0x120c3628bea911b 0x65c2b4819e912b) (w 0xd3a0cbc0a11082 0x33ea2b4c233046a 0x384161484189ce 0x128a070c6eb0956)))) (q (q (q (w 0x1bdc3a68d41197e 0x138c36b86db0ce6 0x1d3a161c4e71082 0x1bdc6aa46738606) (w 0xfbe27383ee8dd7 0x336c03f873710d1 0x16a627385a880ff 0x1bdc3c686e10b55)) (q (w 0x23bc50f88f90f6a 0x22661b088ac8b57 0x1d4c37086330956 0x3a42d583030ea2) (w 0x1bdc4778a1f0c02 0x227637084a28b57 0x1bdc25580e90169 0x16d476a84aa816b))) (q (q (w 0x2fdc65382ea9143 0x152c6a542eb8636 0x22ee08882de9157 0x2fda32ccbf70cb1) (w 0x35d2461c2ab1b52 0x38145c248cd89ca 0x13845188d8291a3 0xfe246ccdc90cae)) (q (w 0x13842c384271b3e 0x18c04f44278dee 0x11f40808c15001e 0x129c141831b17ee) (w 0x1bac72c8d3717fe 0x1cdc24888870ea2 0x161c6cf86f707f2 0x1384490409f89c2)))))) (q (q (q (q (q (w 0x203e6fa880e8507 0x1c8a213c283084d 0x3adc46448db89ce 0x1f447698c6106ca) (w 0x23862c585f1036e 0x161623285570b09 0x2382471c29f17ed 0xf64364848b0cda)) (q (w 0x26ac29789991406 0x23e43da868f0e7e 0x287c4768abd144e 0x1dd44b7871311de) (w 0x3ac078812087b3 0x3ae0d087330c02 0x24f41ad8aeb0dd5 0x37f407582af1e8a))) (q (q (w 0x12bc08c89570d1e 0x23b45138a391356 0x23dc45388ef0be6 0x1dd44b789990e26) (w 0x74181801881d7 0x25bc0ba868f0dee 0xf644cc89ab0eea 0x1d5c2d5401981d6)) (q (w 0x1c4c446801912ee 0x8200cc9a10eea 0x1e8c0dc836b00ba 0x14141c7839710ea) (w 0x38e428a815f02ba 0x300c4c2401d91f2 0x334a00cc0190043 0x3ae253813b0926)))) (q (q (q (w 0x28d418186330959 0x1cd40db86f70ea2 0x6e644689aa82bf 0x3ae2728e9701d5) (w 0x22545f1811d0dee 0x17cc37b860101d2 0x1c3c47781b7143e 0xd6e3ba852f0be6)) (q (w 0xf6674b8a3f01d5 0x6e44b7835b0041 0x664cf89a10032 0x189a010c10b07b1) (w 0x11a4217857b16c6 0x353c17584410866 0x23e43da80b510d2 0x1b8432588f7114e))) (q (q (w 0xcd454987370e72 0x28e466d87270ec2 0x6e4297871711da 0x261c47f859c816b) (w 0x329c30a83610d72 0xca440487931142 0x2a4c32586f7064a 0x336c39c86e10dbe)) (q (w 0x1c9c3ae8661016a 0x28e40dc852f19b6 0x1c5c47b8b0f11da 0x33412b8a7a816b) (w 0xca41928ea8819b 0x192c66d8a930dbe 0x1bdc05a85d50373 0xc9460740b58032))))) (q (q (q (q (w 0x95a175c96f04af 0x25ba1adc96f0e1a 0x1b8c45d83d9981e 0x1c3437b835b1b36) (w 0x664cf8019016a 0x15bc4f7815f1341 0x287c47c87b50606 0x18cc3a0871711de)) (q (w 0x32ea05ac96f130a 0x248c4a9815f982a 0x2fdc49c81a50342 0x25521adc32b0636) (w 0x6940d0892502be 0xcac18d8bf71276 0xc0c2b789a082bf 0x287c47c87b50867))) (q (q (w 0x11a63a0871711de 0x84c01dc03b0415 0x204c0d9828f1a72 0x32ec4aa41b39882) (w 0x209c1f888010366 0x24ec12e8c150a0a 0xcac18d8bf7124a 0x11a44c8898d162a)) (q (w 0x201c2bd881f12de 0x229c4778a1f11f2 0x102c1fd863311ee 0x289c12c865b0826) (w 0x1d0438b88ed1472 0x57a05ac0b50a5e 0x104c05a835b0866 0x18cc12c865b0816)))) (q (q (q (w 0x23bc50f88f90f6a 0x265a05ac7410e2e 0x57e4f789830f1a 0x172c2e481ed0765) (w 0x25ec0d9c8cd0c62 0x25f41fc8b8f17ee 0x1a444f441ed895e 0x23bc18184690f1a)) (q (w 0x23dc453852f0af6 0x26821adc7410e2e 0x2fda209c3030f1a 0x104c1fc89050366) (w 0x14bc3ae866103da 0x1b84393873702be 0x28d43a686d70dbe 0x1c3437b84af016a))) (q (q (w 0x23b451c88ef0606 0x6419287410e2e 0x30540528a7a816b 0x15ec49184410367) (w 0x17220f6c3f3162a 0x29ec21684630c62 0x248c052cc15014a 0x25ec49c81ed034a)) (q (w 0x2e3c6a7832917ee 0x229c4768a3912fa 0x7b629783f311ee 0xca45fb81b31249) (w 0x264422084551a9e 0x23dc453835b0af6 0x14bc3ae866103da 0x1b840af88ed1472))))))) (q (q (q (q (q (q (w 0x1cd43a5830311de 0x1b5c36f87270e72 0x1c5c37b83f311d6 0x24920d9c70d0e82) (w 0x2fdc49d81a5014a 0x104c4828d4f0652 0x1d7433081ed0366 0xc0c386815f0a5e)) (q (w 0x1c5c4768a3911de 0x1b8436f86d70e82 0x1d2c39a87390e4e 0xc9437b83f311d6) (w 0x1c341758019016a 0x2d637b8558814b 0x1c3c4768a3908ed 0x2d437b852f0e82))) (q (q (w 0xf82052c019014a 0x139403a84830a82 0x644d240b5919a 0x6ce27284a282bf) (w 0xd141bd8b3b0db6 0x1bdc34d86611332 0x207443d88f51652 0x17e438b8a350c66)) (q (w 0x266474b8cca83db 0x195c40e82eb924e 0x7b40ad8287146a 0x15ec22a844110f6) (w 0x17e438b88f7114e 0x1dba0f6c9ab1e8a 0x17e434c866101a6 0x10f460a80cc86b7)))) (q (q (q (w 0x2134493831b0ede 0xd6c22084550682 0x17e438b88f51652 0x195c293815b0a62) (w 0x3364d58a350c66 0x3d121adc32508b1 0x1c3412b81ed019a 0x64052896f02be)) (q (w 0x234c02184b2819b 0x60c13286c9145e 0x57434c86a105a2 0x30ac17541ed8af2) (w 0x28d431981ec85d7 0x702209c3031e8a 0x149c29885770682 0x1ed451a86330826))) (q (q (w 0x2ca44768a2711f2 0x7062fc871711ea 0xfe41bd84e51109 0x28453d8d9d08f6) (w 0x25540698bf7182a 0x1bdc18d8325124a 0x68451a8657103a 0x7041ad815b034a)) (q (w 0x33405280191356 0x25bc12b896f02be 0x33605282d50e1a 0x26aa0afc44f1825) (w 0xe0405a40cd819a 0x70617589271332 0x340c5c782f30675 0x15ec22081c084af))))) (q (q (q (q (w 0x2c5443d88ed144e 0x14bc38988f7114e 0x2694194831b0656 0xc944b7870d181e) (w 0xb560d08f448383 0xb4461686c31a59 0x5740f685050306 0x3d140f6c52f0a2a)) (q (w 0x17e44d283030e7e 0x289c51c8b29134a 0x23e447688f50f6a 0x25bc2c989850e26) (w 0x29406681c1064a 0x1c341928c0f0032 0x120c34441c192de 0x9ec36085cc85d7))) (q (q (w 0x22ec27288a884f7 0x6ce1bd81b285e7 0xd6e37b889d0ea1 0x104e6ad848315fd) (w 0x1a843b08287188d 0x1d4c3a886330e4e 0xd6a219c52f089e 0x18453a899906f6)) (q (w 0x2ca44b785f90866 0x1c4c47688f51472 0x29400c89a50dee 0x23ca052c1c1019a) (w 0x1dd44b78c0f1522 0x2963868061014a 0x221c007851b07c1 0x365474b8075016a)))) (q (q (q (w 0x267a05ac37b09ca 0x139462440a5814a 0x35743708d7b0956 0x1bdc0858e0f02e6) (w 0x15c0af40cd8656 0x240408f812082bf 0x70607883fc8243 0x2921adce650a49)) (q (w 0xb5a1fec5710f1e 0x7060db88af0382 0x139425382eb01d5 0x26141928e9a85d7) (w 0x20e2219c99909ca 0x70418181631042 0x26ac43a88570866 0x1ed447786f700c2))) (q (q (w 0x1c5c4768a3911f2 0x111c4d0877b0e82 0x15c405289a510f6 0x15ec2828e5d12de) (w 0x1d0438b88f7114e 0xff44d2416387fa 0x5840ae82d68383 0x3b4c44188ae887b)) (q (w 0x6dc21e4459836e 0x10f638b88f90f6a 0x268c3738063195d 0x22ec07c8139124e) (w 0x1f4c08e8985064a 0x7471c8003071a 0x6944778a1f0dee 0x764768abd0b06)))))) (q (q (q (q (q (w 0x7407cc1111309 0x1c341dc86311356 0x15c4052877b0e82 0x70421e8433003b) (w 0x1d0438b896f02c6 0x113c219446987fa 0x1d044b7843d08d2 0x26840e0816307fa)) (q (w 0x516297814482c7 0x58a219c0630271 0x58e2b880a5028a 0xff421ec0cd1279) (w 0x207c2bd416382c6 0x229c4768a39144e 0x99c12b446991ee 0x95e51c81851a06))) (q (q (w 0xdec6c68e970171 0x2d449a40b98b1e 0x91c0b240b5937a 0xa3c03e87d71862) (w 0x47c0c0839d1022 0x29040ef86c10e5e 0x6146818b8f04ae 0x23e43f388070cc6)) (q (w 0x2ca44768a39144e 0x2094424882711ea 0x229c282857b088e 0x3a7a03ec71711ee) (w 0x47e25984b50086 0x120c0d9887b1331 0x1dec05a807d023e 0x269443d8455088e)))) (q (q (q (w 0x1bdc2bd85050882 0x23dc45388ed144e 0x1741ba407d8e2e 0x5962278b21078a) (w 0x50a03ec14500f9 0x1d467f800f021e 0x26f449a84e51b2a 0x2d208cc77b0232)) (q (w 0x31d443d84550ef6 0x31c205ac4410e7e 0x23dc453857b089e 0x1c5c39f8571014a) (w 0x26dc08580ea8303 0x3ae08e86f71296 0x1294301810b1291 0x26641bd84e507be))) (q (q (w 0xe340c080eb171e 0x122c39684b3096a 0x110405a84691c32 0x289c030873f0af6) (w 0x23dc45388ed1472 0x25bc1fe807d0e2e 0x2d62b880a502c6 0x14a4296806106b5)) (q (w 0xff403e80b50e7e 0x25bc0b18571014a 0x2d60a28e5c80fb 0x1f2075c10b0949) (w 0x1c5c47b88a7016a 0x1a8a03ec571014a 0x2d62ea875b0172 0x25bc03e85e70f1e))))) (q (q (q (q (w 0x1f60b18571014a 0x1745eb801f1e45 0xfc413d848d0662 0x7b205cc8271002) (w 0x28e451388f90f6a 0x1c5c47a8b2911da 0x3e409c418182c2 0xdd45eb80570302)) (q (w 0x12d408e81230006 0x1f6c0b283970172 0x141440b882510a6 0x18439f85150342) (w 0x2c3c51388f9100e 0x1c5c476842b11ee 0x31043f781a68007 0x17425888730f46))) (q (q (w 0x8ac5eb871b078a 0x122c246835b0802 0xbc436540b9889e 0x1fac41b88430676) (w 0x5960bd81a70fda 0x16d42d8858f0c5d 0x84c1b08633035e 0xa4402f8c250d42)) (q (w 0x48431f41ed8772 0x262409c42139882 0x1fb43d98f5905ae 0x17410981a7017a) (w 0x19ac147820500ae 0x100434c86a117ae 0x23e43da835b080a 0x12d408e84b3072e)))) (q (q (q (w 0x2ca4227842b0172 0x28e447b8b0f11ea 0x23b4513873f00c2 0x9b40b240bd8e2e) (w 0x2f43968c211bee 0xc05c84b503da 0x113c4d5842b04f6 0x1bdc030873f18de)) (q (w 0x1f40b185930e1a 0x289c47c880711de 0x23dc58788ed1472 0x25bc38b88f51652) (w 0x15c4052878f0ef6 0x15c4052877b0b7e 0x2e608582ea8007 0x11bc05ec46307f1))) (q (q (w 0xe34570841282cb 0x1d40b283e119fe 0x6940d0892312a6 0x24e2102c4e506f6) (w 0x25d444382050172 0x1dec1bd84e51306 0x29437b84af12e2 0x47409f42058ae2)) (q (w 0xe3400784b9021e 0x221c0b283e119fe 0xdec2728d9500ea 0x1dec4de893512d6) (w 0x1bdc24181b28427 0x37dc70682568457 0x28e45138663140e 0x180c0c0898e84af)))))))) (q (q (q (q (q (q (w 0x3a5c0d98d8d1a9a 0x8ac12b837b0b26 0x1cfc28a82131332 0xc10281c10dee) (w 0x58c38b88ed144e 0x6840d28571014a 0x221c0b2418180fa 0x604297811882cb)) (q (w 0x1f40b184af034a 0x1f62b880a50006 0x24f2075c4e501d5 0x13941bd84a50216) (w 0x58c001807d1332 0x1e3c3fc80b48007 0x58c0018571014a 0x1f61bd8e948007))) (q (q (w 0x268449e801d19d9 0x1dd44d2844f0e1e 0xff400180cd12de 0x1c341ec8002803b) (w 0xc9453a8e9a8007 0x76030801d0006 0x6846158d7f12ad 0xaf40e78ced034a)) (q (w 0xc9445d893d05b6 0x2940a283fd134a 0x45c08886f70ae2 0x266453a8d5a816b) (w 0xc9445d80b50dd2 0x1bdc03080030222 0x15c40528145003a 0xe4b783fd0ffe)))) (q (q (q (w 0x764d5878f1119 0x188c445827d0d75 0x1e3c189865912b2 0x21ec4d240a58556) (w 0x15ec282844c816b 0x51607881bc8233 0x4840b1c31312ad 0x289c39989a1028a)) (q (w 0xaac56d893d0f1e 0x3c41b841818f1e 0xc2c0dd82d7059e 0x21d44138a9510ae) (w 0x31044d0893d0a0a 0x60432c80a504ba 0x11a42bd8e5d0882 0x287c47c87b500c2))) (q (q (w 0x2b6c47b88a711de 0x23b451c878f0556 0x68407d40a58e2e 0x35400d804314f2) (w 0x2b4416882cf0966 0xc0c19a8b391432 0x74052835f06ba 0x23e43da86f700c2)) (q (w 0x1c5c4768a39144e 0x261400182ab0f1e 0x760018571006a 0xc052c0c71355) (w 0x6065fb835481e3 0xd720dec3390ec5 0x1cc067835f1822 0x2c5449341c18552))))) (q (q (q (q (w 0x2694102c8f7114e 0x229c2bd84410382 0x58a109c71711ee 0x3664313416385aa) (w 0x84c0b1c31302c6 0x84e00e80cd0006 0x3a115c87b18e1 0x3a5c7508141009a)) (q (w 0x136067899914ea 0x31c410282a900e6 0x229c2bd84410456 0x602102c71711ee) (w 0x6061548073032e 0xb4402186c90965 0x5840ae87d30c6e 0x289c4d0893d028a))) (q (q (w 0x48a0a2c42b1472 0x28bc3ed84b30086 0xb4441286c9056e 0x6840b0815d0a0a) (w 0x1ed40a240438a2a 0x2ca44778a1f11f2 0x48e38b88ed11ea 0x255c0a0810f147d)) (q (w 0x29d40d080771bf6 0x65e49e81459332 0x84c1028c6f0246 0x33400180610e7e) (w 0xd44c2801d01e2 0x8200ec0030ae2 0x2e449b40218dee 0x1e3c6c540b992b2)))) (q (q (q (w 0x218c756800e81e3 0x42c195818d05ea 0x15ec22080f08247 0x185c38b88f7114e) (w 0x1e3c0b140f18c96 0x7400180f102c7 0xe3c021418d82b6 0x1ed416886c90966)) (q (w 0x5744768a2711f2 0x2612021c71702c2 0xc2b8815d806a 0x10e0c680b50086) (w 0x1e3c1558adb02c5 0xc00e80f102c3 0x4ca0b1c9a501e3 0x120409c81eb01c6))) (q (q (w 0x249c4d180730c0a 0x12020c6c1750346 0x255c4d1860506da 0x26ac61c8661031a) (w 0xe54694832b02de 0x24f40858e39071a 0x1bdc2578163089e 0x7447a8b291472)) (q (w 0x23b402180f1016a 0xfa2021c0030e2e 0xdec27280770c3a 0x3a5c51e8140816b) (w 0x24fc2728d9500ee 0x2e637b80b90246 0xdec27281650169 0x2662078c93f123e)))))) (q (q (q (w 0x15ec2208123816a 0x1c5c47b88a70006 0x5120b1c043003a 0x1f44cc414580c2) (w 0x2e40d180f10216 0x740218163028a 0xc38b88ed144e 0x1e3c0e08926803b)) (q (w 0x15ec4d284510882 0x1c3c67688f7114e 0x33449d40438006 0x58400140b9806a) (w 0x68421e40cd8086 0x2402078c043019a 0x51608e8a3f0022 0x292450c823b1a25))) (q (q (w 0x21d40a28181066a 0x249c4ab80a50856 0x289c257873f041e 0x23b44d280a59472) (w 0x3c42b880030e1e 0x10c28a81a5019a 0x3c6066843d0a0a 0x632066c0cd1349)) (q (w 0x26ac61c816f0cc2 0xe341ca8d290656 0x113c49e810b1c72 0x23d451c8b29019a) (w 0x12bc0d0870f11da 0x3c402180030dee 0x19b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335011860384760733783),(2,66527433515093),(3,12101532529050809581636),(11,111228111889284836876746815),(12,633901773564544892997450276951),(14,626462039642877391634090876984),(16,1139527817203277981),(17,103915728478365),(18,792726454291046533),(23,604184865318429940678411862149),(24,604184865318429938479321612437),(26,123159597981865),(28,93091309770781282659614765),(29,49187399129987718734556306274326446089),(31,140754602557597),(32,98966516178965),(33,5131977028754451592266472464392224),(35,14496727175),(36,9187519004480523280552),(37,963883583378350217),(38,64382974532726924864290888),(39,1035941177416278159),(40,74357498236005667501695111),(48,16979255381),(52,900805693891321928),(53,972859992817410181),(62,125908377215124),(63,77380587593330982787858601),(64,140202833420445),(65,9334813697055770468497),(66,837764648178663557),(69,9334836215053907296390),(70,65894021045722573658275973),(75,1085493417432424617),(76,574468258824028433212132106404),(77,8377635460247446709232008524611634),(79,77380587588827383965851854),(82,4605448286473709557455674288075526508181176336),(85,609136323133382041685091147919),(86,67102983763327300746215558),(87,9003096605238333579460),(88,1148541612655550612),(89,596741507091464576815783280772),(90,1031441426616492201),(91,6936750483770103275675),(92,626470203840303517886855938076),(93,27204041017111690512547879),(94,981899631423725713),(95,6494042131301458346120),(96,1153058408905646249),(97,61151911480016112704235382378603331625),(98,6937316976387409642887842747416583),(99,17114833065),(100,15033409621),(102,5131977028754451592266472464392223),(105,140204712960191),(107,139103321890985),(108,13134568225872583925796),(111,945897415875457571913424764975),(112,5071211541165059897277942070722740),(115,27203967239142594794635270),(117,117111478845597),(118,999912927401312391),(121,604186074244249544311061151885),(122,77380661434362020241383646),(124,14295408692),(125,3099179116718851145732),(126,122056462278803),(130,118761551470739),(137,15099961385),(139,139102516584605),(140,123323420617480157859676189),(143,6936836652629963069301345479131208),(144,119998505593084561550729220),(145,1031441426616229960),(163,886453928013460644046087454743),(168,75564874335441879278264467),(169,75564874335441879278280851),(174,123159597883444),(175,99139185842619912226086985),(176,1139543208218075169),(179,53198529038822694076924040),(187,1139547611298848937),(188,103365100077108),(191,9445881521099398504638),(193,93089354384378223936118804),(194,124826276857169123925016614),(197,348491517758056674844917771386238482727081),(203,64381535596590791203029025),(205,8191340761509711290518),(212,12617964804669790478343),(213,9335133464724747034772),(214,9408965504507206557855),(217,1099004217455689929),(220,77380587606848380014993576),(222,14093884489946221633567),(223,140204712976573),(224,1153060606787788945),(232,8707908163811694452869),(238,107599010140684363212816420),(241,13614260143428863828028),(242,117112150016204),(243,139104932864213),(246,2256078901934101117197751661816311056173850317216022863889),(251,1148550411634647206),(252,14020088513050473963580),(253,1040457421158785193),(254,1148553161084838065),(256,1148553161084747948),(257,178676679950412),(259,74357830281905344559308966),(260,1080973869852729385),(262,75566903486297736943493277),(269,140750106230943),(279,77380661420849020725223623),(280,220455974060076),(289,4575076290594685100060),(292,9445872508951535886524),(301,1013429776953229457),(304,633901769136772302177871241257),(305,12102005421855090442248),(308,8892235963271715520648),(311,1080990369707925609),(313,105015844151468),(317,4685981958111276752969),(319,8191070527389791600788),(321,140752589594831),(324,1144000075715584085),(326,111225344837137533896097839),(330,815244451958202516),(343,11879186448),(345,17249017952),(348,83023128215684),(349,14093884496544566591535),(353,77380587629366376876376232),(357,9445881522749001294014),(365,103366241058964),(366,1153024870042558621),(369,1080989263015518249),(374,108203546882508916916019270),(375,1031434827734524040),(377,9002970485204964573365),(378,92919404068999),(379,954862087519248519),(381,8523368657784919343254),(382,99136086609449551411879953),(383,314470925933248783541657018376),(393,140754468282527),(394,76776124638478873618284631),(395,118757189107844),(396,7261830580099695241470680580292614),(398,9335097462316812542088),(399,139100905914525),(406,139100368961693),(408,224851335888900),(414,761195758334673028),(415,1013432526336262303),(416,12818825246),(418,17114325164),(425,139104395993301),(441,633901773564598946642567602352),(463,846763051743084691),(469,1040442028197036164),(477,4949482416688578056022604863799428),(479,136905372737705),(484,54500639962319547246204854383296004102),(493,127008694263967),(497,9445872508951535780017),(502,136904834842696),(503,1139547611097374889),(504,224306412503116),(511,9002857884217687482516),(513,520010609877152226476819235024447446745119),(515,126457193283751),(529,844307751627136604152753627156),(531,9445872508401713160405),(532,68629144009654251201440942259461283910),(533,15237582624165011775561),(537,82473305383047),(539,37783101318059662709833774),(548,140754468896956),(555,70126110063686956488917124),(556,4650124619051694197767958150943807287530430470),(557,1148550411634647238),(558,118756383703172),(560,70126147101307335890870441),(563,1013431976446255249),(572,41875631369449486008200261808541991044),(575,1080987069898621072),(576,1071984270166769830),(580,3136320334185749331972),(594,118761551593620),(607,999917878962077846),(610,1013428127551529110),(619,74357461301979076927676551),(623,139104932995303),(625,1153058409979486409),(635,1085493418036633764),(636,77077581330138582339649705),(638,1004404982089474194),(644,1153058405146689608),(657,16980090932),(666,12986944721041146249247),(669,13577744952702006001712),(675,1044962118283944007),(690,122609975935006),(692,139650795937950),(693,1008928926440464542),(702,77681785922458677188673678),(703,140204713083111),(706,9445818456959042052255),(710,77077839584549018143350918),(714,1062975419631083653),(715,9482766000939929952343),(716,2576145825548512370900123770863624),(717,4612068867280560570412),(722,12544240880419607224340),(723,139104932864181),(724,1153058408100176040),(728,1062977070777794724),(731,14093884498193834369086),(733,1121531562515169449),(734,11811676221),(736,6247130727656345772873487743090694),(738,108202698242201285311119367),(744,135802303709236),(745,1040455223679312073),(748,1035953272043544681),(768,8458398706491256149773731271876628),(783,140754200436937),(784,76473561146694288360972489),(787,711654512695975969),(799,65804250032558405493673299354816299049),(801,1153058409308422313),(803,250091091644622525645818544165),(804,16712007776),(808,9445881522748665798861),(810,4888635188481643205678709427503273),(812,1153060609204297902),(815,633901471333153050184327495884),(825,9445872513900345131069),(826,9408965514403348095145),(831,11363937476332505939988),(832,1153058409174204585),(841,110510986133639),(846,905310946209185924),(857,140204578291884),(858,42540427911506070350592978073182109865),(869,1878068121400131634),(910,5192923329041046992430379384152233),(912,1121530463204868198),(913,140754200363224),(914,1148505326489878670),(917,99135754568056224505733137),(920,136904834941028),(928,1080989266169765993),(937,140754468831420),(941,1080973873006977129),(950,9003096605238333579428),(951,1153061708313116862),(952,125356473647261),(954,92367097372725),(956,131952670613609),(964,9408924972111030116527),(974,29319771890900685065388061),(975,113945095673674101466365960),(976,1044937379474096264),(977,218254266122244),(978,140750106255527),(979,126033025614159698469126149),(980,8855464099249048592480),(981,3763586205431351590988),(982,140204712960188),(983,13134568226422340083780),(984,213858904293420),(985,216057927548972),(986,3547445),(987,1860053722890649650),(988,567642167683490944599309847867738871373860),(989,140754200305872),(990,99136086609449551411879943),(991,9445881507353825231052),(992,93089501971846011145265193),(993,103364630290565),(994,17114833077),(995,74961665921338912623739028),(996,139104932864215),(997,1071983720276877513),(998,139104932913365),(999,1139534415213011077),(1000,13134545706772720951337),(1002,118211795378312),(1003,111225861422538290866479152),(1004,107598198429891477224464425),(1006,139104663568468),(1007,107599010140683813456879657),(1008,12987079847173117173777),(1009,136904297971784),(1010,3350811),(1012,3547423),(1016,3350817),(1017,111225344864159680141066285),(1018,1026930677478531177),(1019,1035953269896061033),(1022,3252519),(1025,3350823),(1026,77078245480485829578571935),(1027,3547433),(1029,8855464061865653248028),(1030,217707194990636),(1031,1080990367828877417),(1032,222105241501740),(1033,224854020571180),(1034,1032474637598514405937420509204),(1035,213861052039244),(1036,216060075294796),(1041,3350833),(1043,222657145061452),(1044,218259904036963),(1045,3416373),(1046,37783101282014371540017193),(1047,210474592166826171374978236436),(1048,31131979875570177766735876),(1049,3350841),(1050,224307217989731),(1053,49187399129987718734578821521469390853),(1054,4575067281746162974748),(1055,8191286718314182787217),(1056,139104933036245),(1059,8458398706492916370275903226683433),(1061,70125999545371894375547016),(1063,16980279383),(1064,3187055),(1066,3219781),(1067,3252549),(1068,8560329707623531487365),(1069,3318085),(1071,11363464597822077575188),(1072,3252551),(1073,959370085394522259),(1074,1121531562649362633),(1075,111225640025578960065265737),(1076,1031444175731146949),(1077,140750240473255),(1078,1032501536198000833635782402089),(1079,22079807592),(1080,222108194734179),(1082,217709342736460),(1083,14315123807345938309124),(1084,217711691604046),(1085,36574175444404036694376480),(1086,4464575988282216226838),(1087,1540300897656692758),(1088,140754468339879),(1091,1139531116745236676),(1092,633901773564607952738619170921),(1093,132504641413286),(1095,31133566489239492302766102),(1097,3449175),(1099,3514711),(1100,107601666449312979251273769),(1105,4169450589554852831249),(1106,1080973868241920017),(1107,3514721),(1109,77380661420846272550281435),(1110,107598382910851808959569961),(1111,1032473428561865710277509947433),(1112,959377234770149510),(1113,1026930674324283433),(1115,1117009264210018333),(1116,860283745827127432),(1117,1098995419684708530),(1120,140753663131807),(1121,633901773564598946640956989609),(1122,17114734773),(1123,9261364533069014925476),(1124,37480832969667857997201452),(1125,6247130727656345772875136406437892),(1126,1139527817807634633),(1128,68626588210661664615649895393501167638),(1129,6247130727656345772875137815838726),(1131,73752887527039391577047177),(1132,9408979014206778679502),(1133,140754200363221),(1137,139104395698353),(1139,140202833854680),(1141,77380587633871627583520972),(1144,4464621031974131597329),(1145,140754468380820),(1150,32946549349750620708782124),(1156,3416445),(1157,959382182841196677),(1158,131956697145449),(1159,1026930674324349033),(1160,9445818456959444779215),(1161,125357748330601),(1168,140752589619407),(1176,7708197100478707265419444872511524),(1198,10470006881),(1203,87421308944516),(1204,9298163434072474353694),(1225,1116974629257904180),(1239,119303454769224),(1254,141295700902008),(1269,1080989268317249641),(1278,1049457471775875220),(1279,13577312602188096593959),(1281,12618036868861838114889),(1282,12618009843415447625798),(1283,12618036870511105556559),(1284,131949516365927),(1285,131956831363177),(1286,80274080735366),(1287,13208364209916567396390),(1289,1720444885033271358),(1291,779213455781740692),(1293,13490077833),(1294,1153061707440652489),(1295,3416421),(1296,70126220906302428157116551),(1297,108313439240333),(1298,9408812373322977894598),(1299,3383639),(1300,1153061708313116883),(1302,8412670170691841892436),(1303,1540282755446104086),(1305,140202833862860),(1306,1153061709319864533),(1307,9408852906269715611798),(1308,3383679),(1309,3137917),(1311,10671546500),(1314,1153060609405649132),(1315,1153058410315055156),(1316,12819202207),(1317,13208364209916567396422),(1318,136903760969800),(1319,119305065365576),(1320,136903761068104),(1322,210564597743672),(1323,4686036011203483385912),(1327,3416405),(1328,73753182891143743537709225),(1329,74357498236005668642955430),(1330,1040449725517078678),(1332,1098994319703179412),(1333,1121531563521679529),(1334,9002984002601856114889),(1337,8191327264457543114887),(1338,14563311688),(1339,38388006967746293205008422),(1342,8560262140434176327816),(1344,12483698857),(1345,972894631259349140),(1348,140753663434953),(1350,1144019321397502110),(1352,9999908916),(1353,1153060609002873020),(1354,3320765255823988736044),(1355,7896021713497137275014),(1356,1098995419684708499),(1357,1153054008510218409),(1359,14430150837),(1361,117658348609669),(1364,139104395829405),(1365,257522057164249056065618214932),(1366,9076843046387410083975),(1367,1085495064887853192),(1370,8855473099851636269140),(1371,4464503925739100766228),(1372,1031448024156020871),(1373,8302007728899599098006),(1374,3383655),(1375,1720444882952871998),(1376,1139532766213980314),(1378,140204444647640),(1379,38388006967746293205024816),(1380,8560320698775009566884),(1381,633902378470248625024578281678),(1382,633902378211994207992644591822),(1383,14093884498192089202719),(1385,118207634522244),(1386,14429642884),(1387,118759403790472),(1388,1085478022457639048),(1389,140754468339869),(1390,3121529),(1391,117107988676740),(1392,14295408774),(1393,136905708339413),(1394,12617900199),(1395,10537312390),(1396,118757793005701),(1400,9445881522749001547998),(1402,99136086640987943144570948),(1404,76171182140357687318487176),(1405,125355601207437),(1407,12618144956902162448454),(1408,9224371956382669463709),(1410,732891939054749636707565772838),(1411,107598124629397786098835497),(1412,140750240481341),(1413,131956697178221),(1414,9445818464106941382829),(1415,3514697),(1416,105016045330589),(1417,140749300818077),(1420,33854018585804027250196524),(1421,125357748035653),(1422,17180385341),(1423,1040433780048076967),(1425,846779544954445964),(1426,940942028867007175288410374204),(1427,12685058222),(1428,3481969),(1429,99136086627470547662479430),(1430,1148538315596882077),(1433,900799097895395409),(1435,8560320698775009263749),(1436,1720444882952634419),(1438,10469777493),(1439,1121531562716471497),(1440,108202919607636519171989542),(1442,9002898420463094104198),(1444,7674638263315883761806),(1445,1031443076219043973),(1447,594278926303840326245927731336),(1449,136904768676053),(1450,14228103265),(1451,136905708339284),(1452,136904768807125),(1453,1121531563521933513),(1454,14020088513050473570349),(1455,123708548391060),(1456,1121531562716496053),(1458,954848891298914388),(1459,116558702551137),(1460,314474553079800153585719427120),(1461,11363757331797856657444),(1462,16712007905),(1463,118761551200325),(1464,9002984003701568995476),(1465,105015844151461),(1467,9298240002412830990441),(1468,1148550411634450633),(1469,38388006967746293204910118),(1470,1026918033095172228),(1471,8855464092651978825812),(1473,13208364209916567248966),(1475,14228357245),(1477,945862663574979009844809146462),(1478,117112149426308),(1479,14093884496544566927454),(1481,136905708282069),(1482,74357793311820262300000297),(1483,846771848238760081),(1484,16712114228),(1485,136905574064343),(1486,136904298913973),(1487,1607853794636169276),(1488,14496743557),(1489,74357239914028594649227462),(1490,9076811514592278274246),(1492,12685000861),(1493,9003038032051945513128),(1494,17248821368),(1495,38387490413869084560539692),(1496,124825428261900238379884582),(1497,1121530463137751241),(1499,42540427933790804778730348263859986642),(1500,14496882823),(1501,7969952817076222886035),(1502,74357498236005667703169159),(1504,1153045214162165961),(1505,9445818456959042117839),(1506,1153054010859258071),(1507,1153054010859258061),(1508,1153045214363582679),(1510,136904701681880),(1512,8412562073858579079316),(1516,140754468921532),(1517,123709353525384),(1519,140749300924575),(1520,25703686248),(1524,4686036011203080994878),(1526,103366240837765),(1527,846779544954445972),(1528,10470006869),(1529,16913170588),(1530,3449191),(1531,16980091054),(1532,73752444949314401467441285),(1533,1035937873579024425),(1534,14228103197),(1535,1098997070630109317),(1538,16912130077),(1541,41211057936378048911392574108870181030),(1542,135804183289989),(1544,139101040255119),(1546,12483698833),(1547,99136086640974748669059080),(1548,61147003104704681136616215439278194764),(1552,1720444883154198590),(1553,8302021240249378193558),(1555,9261373529272213880982),(1556,1139531116677685405),(1558,37480722248671019093557292),(1561,65289669010057028514799751),(1562,140204712845471),(1566,1148550408748531871),(1567,13208440776058035019846),(1568,1720444882952609823),(1569,107599010140684363347304516),(1570,2250764014361342476316),(1573,7969961827575153287318),(1574,1720444884831576111),(1575,1720444882952527919),(1577,33853465129440271045066768),(1578,1040453574143418569),(1580,9076798001594171465878),(1581,9408979023553701462238),(1583,13208337187768912715823),(1586,13134568226422474448964),(1590,13577312604388730724423),(1592,17247993968),(1593,1603338648727167012),(1595,13134550210374361849933),(1596,9445881516150925017278),(1598,1098996520874180756),(1601,114861087508177387602190381),(1603,99135754568059523376398344),(1606,76473450488747290592059524),(1608,1040449725718405270),(1610,1720444884026376251),(1611,36574064795469741308821560),(1612,33853944789827131569438764),(1614,70126220906306276918108296),(1615,132505782591689),(1617,1824027674583752780),(1618,1783495277937418316),(1619,16174760113),(1620,16912228437),(1621,981902929958609095),(1622,574473094970082794893887996036),(1623,74357498236005667501834374),(1624,8560262142083443769477),(1625,574473094970082798742581878982),(1626,8523395679932774531204),(1627,1720444885033402462),(1628,923341288241266833),(1632,13208337187768711651407),(1633,88859848099756237056704551),(1634,1076486768202145926),(1635,140754200461527),(1638,9445746397715736682697),(1639,140204444647649),(1640,9187451443338951557268),(1641,110510717608068),(1643,118760746164357),(1644,139103321890964),(1648,140203907670193),(1649,314470925933311835585707646984),(1650,1035941177416278153),(1651,4990042282926429514369593045598345),(1654,4464621025928227135520),(1655,36573843403006862235525142),(1658,206716307120201),(1659,118757189099653),(1660,7010550965365929853073),(1661,139104933036248),(1662,75264118746180302954217619),(1663,118757927297159),(1664,13208377720165357969481),(1665,14093884491596093440062),(1666,140754602655916),(1667,1693419987928547369),(1668,118761685319815),(1669,1035937876733272169),(1671,73752887527039391577047172),(1674,959370086871089300),(1675,73753367372096930460377261),(1680,9076770979996407218326),(1682,12618036868861838041110),(1683,140748159950993),(1688,136904567349449),(1689,104466222629009),(1692,13134590746619634556964),(1694,1153024870847832212),(1695,16711950558),(1697,118758598484101),(1698,7859258834688257720454),(1699,12987016787982039638033),(1700,1031427680908943508),(1701,9445881521099398504670),(1702,70126147096801536703266948),(1705,968384432145875092),(1708,73753219784624744734957716),(1712,1139529467276443796),(1713,2109620692288900960889202582781972),(1714,9076770979996205965462),(1715,136904298381460),(1716,1121518367436087446),(1717,1121499673456427156),(1718,9076798002144061571207),(1719,1121518367436087431),(1721,1044931881915957383),(1723,1139528917520589001),(1724,1098997070630109341),(1726,139102651064477),(1727,103365905580191),(1728,9445872500154570481852),(1729,139103322226904),(1730,1013431976446238921),(1734,125908377215157),(1735,1098997070629601427),(1736,1153049059701104804),(1737,77380144857966262831538351),(1738,125908377215123),(1741,9445872513900143747260),(1743,9445872495206566863053),(1744,7969930299079227113605),(1745,9445881507353825247391),(1746,1135039063399170237),(1747,127008023060627),(1749,9150634525732254580777),(1750,65289927291497307614773383),(1751,12147990682),(1753,9076798003793396162710),(1755,118760745910407),(1756,228706539601976),(1757,4464503925739234983958),(1758,1139543212245655740),(1760,140754200477909),(1763,1139529467276443844),(1765,117110136520868),(1766,118760477474949),(1767,9371954918370355814558),(1769,1035953266741813289),(1770,123708548235321),(1772,4464575992129231691817),(1776,1085494515534733448),(1778,9408911461862038323398),(1779,224307687710798),(1783,139104396083357),(1784,1842018980395655174),(1785,123709689569481),(1788,972864940619661447),(1789,117111478624404),(1790,12986944728737324982289),(1794,1153061705090981983),(1796,14093884498193632993367),(1797,125906632220841),(1800,74961665921338910543364244),(1805,118758598410373),(1806,65289853518031261231456404),(1807,65289853518031259151007805),(1808,224306882322510),(1809,132506252427473),(1814,77380587588826831726551188),(1816,1153060606586691772),(1817,92918531563652),(1818,108202919607636519910301769),(1820,62644818736714642346419242762200752198),(1822,132506252386505),(1829,118759403692165),(1830,118761685688467),(1831,38386900045993434027507756),(1832,900805695770468424),(1835,123709689569425),(1837,1693419987928686648),(1838,1585320401457225760),(1839,240187571441019956135555612716),(1840,16712130662),(1841,126459139006569),(1845,1121506819946389668),(1846,8892402627796626940069),(1851,111225344864159682557190192),(1852,118758598426759),(1853,140749300940957),(1856,140752589611216),(1858,3542180232303420735516),(1859,113945944521174806136946767),(1860,12618144951404268740681),(1863,1783478785128718412),(1867,14295834757),(1869,118761551528117),(1870,9076870068535266394247),(1871,30830929165428868883472390),(1872,14496718984),(1874,123709353427077),(1877,15385134050510213890067),(1878,92919269867653),(1879,15100870713),(1881,972863841242251398),(1884,118208171507848),(1885,31131795439656287464644612),(1888,4990042280206309504228332823298196),(1889,1711437685778645052),(1890,314474553005990655442641436716),(1892,886468435344661454830715985993),(1894,118761551274134),(1896,111225344855152481960271920),(1897,93091014622876103306788905),(1900,14093884496543895789647),(1904,732891937652797084356793671688),(1905,1139548161054703773),(1906,1711436585125765173),(1908,14093884498193834369118),(1909,38388007003775639510040632),(1910,13577312605488242360365),(1911,1010270297401734464000242696237),(1912,7268562148430935687188),(1914,13909408043660213026893),(1916,972894627433619589),(1919,887312491222302853),(1922,13208422760010325221414),(1924,117111478624413),(1925,13208337187768711503919),(1926,111225344837124888237309997),(1927,14647097629632178044934),(1929,14093884498192559104071),(1933,115465033918169381509677135),(1948,7010605008561659625614),(1953,732893450322704615037775151112),(1954,16980090908),(1955,886398317425758372751909134373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292078c1611349 0x15c40d285150a0a 0xbd4119808a814b 0xcac0b78957016e) (w 0x3c4052893d0216 0x10c001870f11da 0xd44c34043819a 0x3a5c0ec82688117)) (q (w 0x1964119899900ee 0x132052c6f70f1e 0x266403b89270552 0x18405289a508aa) (w 0x110416280430006 0x1c3c47b88a70af6 0x229c2bd84410246 0x2e2026c70f11ee))) (q (q (w 0xd405289a50232 0x1c3c47b88a70ae2 0x7d417388330086 0x261200ec01d0006) (w 0x1dc00e861d063a 0x10c00185710116 0x760218003009a 0x26646fd810b032d)) (q (w 0xc0308043003a 0xf1400a8374803b 0x1dec18940358796 0x14bc00189ab12ae) (w 0x3a3a00ec01d0a62 0x1882021c03510ae 0x1874564404d8dca 0xf9413e84068117)))) (q (q (q (w 0x22241bd807715b2 0x1754731899914ea 0xaac3c785e50b72 0x282400e800300c2) (w 0x1c7454940a5803a 0x1e3c2ea83b91226 0x1dc6f08658816f 0x1e3c4d180b71332)) (q (w 0xc00e86f7095e 0x2e605289a5016f 0x36541bd83ab07c9 0x266442c84e500ee) (w 0x2e42fb89a3121a 0x2dc00e85d50006 0x17dc4cc4003814a 0x134466401d934a))) (q (q (w 0x221c1f2842d07f2 0x1bdc2728077016a 0x9bc407804d86f6 0xd4c00c40a58baa) (w 0xc4cf40198f1e 0xd842418dc6816f 0x110429383c51406 0xe5427085870b02)) (q (w 0x33614188d88173 0x2cb2078c10f1a99 0x1e4421341198922 0x51600c8123816e) (w 0x5143c88283013d 0x2da00cc019016e 0x21f204fc12306a6 0x230c03f41238a86))))) (q (q (q (q (w 0x1fe32586171b7a 0x1fa0a2c61d0099 0x1e4405c407f8f1e 0x23dc5878999144e) (w 0x27c0a2870f11da 0x26c205cc0b70032 0x2942f2807f009a 0x6404f80b90baa)) (q (w 0x3ea00cc9a30006 0x35643aa404d81aa 0x22ec16d86e30dd2 0x33203fc3250dee) (w 0x6400183150ef6 0x44403f4003813e 0xe04f80b70006 0x27cc4fb859704f5))) (q (q (w 0x1e3c39f89cd1372 0x236c4d340198f16 0xb0a03fc0030032 0x1fc316862b0f0e) (w 0x27e00189a680ff 0xc00c807f0b52 0x1fe55f84028033 0x6600c87cd013d)) (q (w 0xd9c6b186c91555 0x1c4204fc1b70bea 0x179c64b40a595ba 0x2e636984bc816f) (w 0x131a066ccb1001d 0x1a3473640d58906 0x51611983f308da 0x21d443c850b01f5)))) (q (q (q (w 0x3c425141618f46 0x155c23340f1894a 0x5962fd8e7682c7 0x330420d86c50965) (w 0x18d42f7869a8303 0x65e367820c831b 0x172c2e4805503dd 0x69613c886a8347)) (q (w 0x1d4a102cd6d0769 0x1f72106c6530652 0x12f2107c9d500c2 0xd9c63242138746) (w 0x153c26882128457 0xe343308c0a8427 0x95e19c82ba8477 0x976268854f1999))) (q (q (w 0x3a134c6f503d9 0x10b41fc4283825a 0xb563768cc68587 0x2c3c59482691341) (w 0x23dc47a8601100e 0x1c5402088f911de 0x11c42fe832b134a 0x26644b789271b02)) (q (w 0xb5475783f9134e 0x152474084411242 0x266c3c884d50b02 0x3a041fc8473130a) (w 0x13542c085491242 0x11f2134c4990f22 0x96c4cd83531b3e 0x3a042c089210a92)))))) (q (q (q (q (q (w 0x96e26a879104d2 0x96c37c83250891 0x94049425b8f22 0x70444088b908e6) (w 0x2b6c0a1832917ee 0xaa4039835f06ba 0x308c1fc40938f22 0xbdc09a83b50383)) (q (w 0x13541a980b30d6a 0x69411b823301ae 0xa5c1ae828115b6 0x3a02059c25b0f22) (w 0x135404980b308fa 0x2912049c79104b6 0x21bc1e340b38d9a 0x269c4cc899b1636))) (q (q (w 0x172c2ea8605026b 0xd7414081a50dbe 0x9a62208791052e 0x1bd42e585d50269) (w 0xe34134874d0da2 0x15c05984c319ce 0x46c0938ea1092e 0x3a042208d9f0816)) (q (w 0x135406b82d50126 0xd741408adb034a 0x24e12d8791052e 0x13540498ad50279) (w 0x24c0128e1a8127 0x13543c88297034a 0x15246c1402584b6 0x13545fb8d808127)))) (q (q (q (w 0x24c01283f90f22 0x1b3405c402589aa 0x135449080248167 0x9741fc40258f22) (w 0x135404980251782 0x1b5c61340258f22 0x130c27d856c8127 0x19a43b140b9897e)) (q (w 0x151c25940d78a66 0x3d1c2cf4135996e 0x245448b8a1f17ea 0x162c774866316d2) (w 0xca452441a58c6a 0x116c02a81f684b7 0x97618687c080ab 0x7b2134c84f1339))) (q (q (w 0x14bc13d42e788a6 0xbc65d4835885d7 0xc2e24585391405 0xc4e3948a550ebd) (w 0xd2003c401000d 0x2a5218ac6350d2e 0x3bc787431d883e 0x2b421c81988653)) (q (w 0x1e5430f4353897e 0x6962ee81a486b7 0x3021b6c7751059 0x78c34d40c18f2e) (w 0x18d42eb86630e52 0x104420480d083c7 0x4ac55d40d1870e 0x1334668437189aa))))) (q (q (q (q (w 0xd645b9835e873b 0xf1e07484a48757 0x16942d182cd1649 0xd9c52f8a1f1212) (w 0xc4406f8a94859b 0xc2628f850b0612 0xf6624584f50965 0x35b21efc4e10949)) (q (w 0x15246b643fd8a9e 0x1cf40c58de48807 0x19dc30586df0e76 0x27da0c5c7811a96) (w 0xc443a344078bf6 0x12a2188c813086e 0xc240fc4413821e 0x242431a87291d0e))) (q (q (w 0x2ca44768a3911de 0x44468a430991ea 0x10f6031800e884f 0x111e274877d1439) (w 0xb7a224c6f3094d 0x113637c86e30e92 0x36ca22ac70310c9 0x8c16e44638aba)) (q (w 0x123c1ce40239626 0xe763128b3e85bb 0x2e8a028c051195d 0x1c42233c70b075a) (w 0x329c3cd44698f3e 0x11de2a48db288e7 0x104a23ec2ab0441 0x42c1ef437d86fa)))) (q (q (q (w 0xfa42358af887bf 0xb5a209c37f0b2a 0x2e32254c23f047a 0x11c0a184a70052) (w 0x79c4d444ad87be 0x12c61c084a483cf 0x78e0f18b1d158d 0xcd43a38a3b0b6d)) (q (w 0xa1c1af835d0606 0x78e394863503c6 0x4ea046c3f50119 0xbe41a744b5820e) (w 0x13ee334859a899b 0x1aec12c82810471 0x2f1212cc2f90d7a 0x8f469c451b8992))) (q (q (w 0x138a11ec6390fae 0xa7c5d444e38f2a 0x1a82292cb131182 0x1c8a294c5fb051e) (w 0xf8a274c4e90c1a 0x2ba1f1c29f17ee 0xe22057c8690c9a 0x133c25e45418df6)) (q (w 0x1541d94547891e 0x119c1fc43b388b6 0x10b45148a248aaf 0x1e3c1f145598862) (w 0x1c2406982ca87c7 0x1dec38480f481a7 0x34e3bd80d281eb 0x163c301827d0b9d))))))) (q (q (q (q (q (q (w 0x1a14345870b074e 0xb2e03383e084fb 0x316a2b6c3f31b9d 0x15be33d85610e12) (w 0x110c3ae84210789 0xf41d044218a66 0x12021d0c3c5079a 0x1c2410045778d16)) (q (w 0xbee1d882fa8b07 0x3be21d8c10f17f1 0x42c09d4595821e 0x166e38584c08b2f) (w 0xae66b782b91ad1 0x2c8a2cec799178d 0x16a614e8c151752 0x19422d5c78318f1))) (q (q (w 0x110c29a45b58eee 0x287c4848b248887 0x2c083808c8a6b 0x18d43d785a48017) (w 0x23650f8a5f06ce 0x6022dfc12b0281 0x93413941818832 0xf5c672424d85f2)) (q (w 0xf22139cd650986 0x3ce21e4c48b091a 0x1c5a1a1cc150686 0x3cc20a43d78bfa) (w 0x10662f8870e81e7 0x12e425986c5028d 0x345a0a3cabd144e 0x101c4dc448d8dfa)))) (q (q (q (w 0xfa2203c75b12fe 0x130e1bb846d88da 0x173636f873d09f1 0x397a219c1290865) (w 0x177672e857b0a06 0x1c3c47b8b0f000d 0x284c1368cb6800f 0x5360a6819c8c03)) (q (w 0x5da107c6ed041d 0x1e2c16a41778dda 0x185e37f8a9885ab 0x1882042c2350109) (w 0x1e6454442358dea 0x6ce37d81b28c3f 0x100a310c4dd14d9 0x15842ac4403892a))) (q (q (w 0x165e27085968ab3 0xbca124c78f0491 0x17ac38742f38dfe 0x93612682588c5b) (w 0xdb20dcc78f0371 0x17842cc425983ea 0x1666119865486db 0x3b02078c6fb01e1)) (q (w 0x1c420946319aca 0xc262f583088827 0xc5222cc82b08b1 0x17ec31f43158d2a) (w 0xb9e0fa82e68c6f 0xf9a0f6c5fb03d9 0x24321f3c07709d6 0x25a2fdc9130c3e))))) (q (q (q (q (w 0x268a04cc1c50132 0x16642f2c9990bca 0x119423880990472 0xd741af824d05f2) (w 0x3abc2ea87990556 0x15da04cc01d0bf6 0xf9c505823708be 0x2045dc80530f42)) (q (w 0xbbc750811b001e 0x13ac5af8dd50826 0x17ec04c861f00ee 0x18424c84af1d5e) (w 0xf92040c0050baa 0x175400780531de2 0x2660748081000a 0x41c5bb851d1015))) (q (q (w 0x3a840a180990826 0x175403080770282 0x143bc84eb000a 0x382c58f847c8133) (w 0x46e2c7848d0392 0x26a204cc61f0131 0x9c40d1423780c2 0x22aa0d1c6b70b96)) (q (w 0x2c32126c7810e76 0x175433b824d1c46 0x7cc111424d8f02 0x11c41c380090052) (w 0x193c04b81c50d7a 0x93468585d90546 0xa63c085d50466 0x25e04c85e50009)))) (q (q (q (w 0x155404b83b31225 0x25e0028099095e 0x1dbc3fa87890d65 0x1e0433b818b1a96) (w 0x126401480970bca 0x26400e8099000a 0x1eac3654029800a 0x62e00e8004812f)) (q (w 0x1bf40fd81c90775 0x37c455b41c98b1e 0x14e44cc83f101ce 0x121409a85191e36) (w 0x289c15b80050baa 0x26a438988ed1472 0x7ce0f5803700c2 0x3a2409a8539104d))) (q (q (w 0x1b2c5138a3910e2 0x1c4c47788ed0a32 0x7cc4cc89a90e52 0x175424280611356) (w 0x7ac2c985b9000a 0x261404080990052 0x142ea84990392 0x25ba09ac0090132)) (q (w 0x26620e4c9990bfa 0x4d40e441f38bfa 0x1209ac0050132 0x88e04c81fb9226) (w 0x3746dd4135826a 0x8ce43a8e9f0f46 0x4607e8011001d 0x58607b80ef02c1)))))) (q (q (q (q (q (w 0x36ec04b80dd01cd 0x121455b83bd0a0e 0x39e00285f10a32 0x24f475680fd001d) (w 0x47409a89570a3a 0x289c25985271b76 0x1214040871311da 0x6a400280990392)) (q (w 0x23b45138485072e 0x2644cc80810e26 0x1ca407388ee8353 0x23b451c8a271e36) (w 0x26aa073c4850e26 0x46c4c2424d8052 0x175407381610392 0x289c78d80050b72))) (q (q (w 0x146424288ed1472 0x88c0d4824d0e26 0x39e04080990316 0x8cc49f801112b1) (w 0x25c28e85270a86 0x1ca478d8519023e 0x28e407389bd0a0e 0x1c4c47788ed144e)) (q (w 0x26401484850352 0x164c09a85b90102 0x179403089a90446 0x1482008c099000a) (w 0x226c1f887290622 0x1ca40fc4029902e 0x163c3018a628103 0x43416d40998e16)))) (q (q (q (w 0x2ea4043817081cf 0x35b208dc3471492 0x363a08fc7090aa2 0xa0434341358206) (w 0x4c41d7819f087e 0x58620f8f128263 0x6a620e841b196d 0x726133826d0b8d)) (q (w 0x16020fcc55f0335 0x81405942238a9a 0x8ce24285a4840b 0x2aaa126c06f0969) (w 0x32aa136c82f0d8e 0x1e5446042719b0a 0x1c0c3068b5a8503 0xec40138a688547))) (q (q (w 0x36da088c6ff0222 0x3a188c12d09b2 0x39340074397804e 0xc4626c8cd70622) (w 0x13540938497146d 0x16942028488875f 0xeee08581428763 0x7721dec52f0c01)) (q (w 0x77c2e143e786c2 0xe3c64344138cce 0xe0e1c184a48837 0x81220ec6cf0ed1) (w 0x1d475942058da6 0x1db220fc4bf0752 0x136420f443f8df6 0x1ae083806a883f))))) (q (q (q (q (w 0x14a20c0c18107e1 0xe3406a445f8c7a 0x23bc52f8b2b0b4a 0x129206ac8f7161e) (w 0xfdc56644098812 0x9c6268827088fb 0x3b2027c439009d 0x32c206847b085e)) (q (w 0x3b604e8063019e 0x103615f80ff1ad5 0x1be41f18bab194d 0xb0a217c2ab064a) (w 0x187453083e50816 0x125e2aa8910891b 0x239a25ac8c51309 0x2c9c4c245558a96))) (q (q (w 0x2c9c0e782da8abf 0xfe21a3c3471492 0x27221fec40307fa 0x16a405f45778a22) (w 0x33e45d440bf9752 0xaec64c459982d2 0x284c3af8425152a 0xa94524814c8b4b)) (q (w 0xbb45c7414d982a 0x35843e78ade85db 0x4b417d45c7891e 0x26641ad89a48bb3) (w 0xc943c58bd88be3 0x10bc1af45fb99f6 0x156c23e4325864a 0x18361b087d088fb)))) (q (q (q (w 0x2c02024c6d10091 0x2264252454d8a9a 0xb2c00746398e8a 0xb2e26c8da7074e) (w 0x18f61268cd30275 0xb6c0e3833d1c21 0x1bfc5a28b7085b7 0x3fc0938d52867b)) (q (w 0x193615b8eaa8c7f 0xc3c052c0a51d85 0x276400889ca8ca3 0x250c00889408ca7) (w 0x196626e8a828cab 0x31f232dcee51529 0x2ea45f746678df6 0x2a5214fc29f194e))) (q (q (w 0x39a342c3370672 0x144df41cd839a 0x1a262898ec48d0f 0x1a2e3d988450675) (w 0x9a2346c4e71799 0x1a365e6868d09b6 0x1a465e684ed133d 0x1a3434acb551351)) (q (w 0x1a365e684e70d22 0x183c381850f16ad 0x13b40bb899f1352 0x1bc45aa899e8d23) (w 0x190c39089a90f2e 0x1a4430785b902ee 0x2054074863882ef 0x1e5c274460f943e)))))))) (q (q (q (q (q (q (q (w 0x1260248bb289d3 0x98a31cc0611951 0x22b445e87bb161e 0x13a402b89991636) (w 0x17bc4c281430f2e 0x268403089a90c6a 0x18e44cf84ed0d1a 0xafc687426381d2)) (q (w 0x249c7258047001e 0xa8c4cc8b1b1146 0x18d407482630de6 0x1a344d080611352) (w 0x25bc31c899f09da 0x1c7a131c9a502ee 0x267c27687030f2e 0x13a44cc42a38c72))) (q (q (w 0x1bcc4c284230466 0x267c75782630546 0x1844d486350c72 0x26940bb896f0bde) (w 0x1eea119c68d1342 0xc0c1af82870a76 0x22fc3cb87b505ae 0x6dc40a88ad11be)) (q (w 0x2612131c6350bde 0x3abc4b78263173a 0x98e4d087c91352 0x2f24369800b0aad) (w 0x49c3cb8b9b001e 0x2e740208d67008e 0x26941ed826301d2 0x26740248b1b09b6)))) (q (q (q (w 0x2e34681770466 0x143c020c2d51351 0x8cc4ce800b133e 0x49c5ff800e8017) (w 0x123c27386f1025a 0x129a024c00b1336 0xb72119c48f15be 0xbec1198dcd021e)) (q (w 0x12424784e70de2 0x2572024c00b1336 0x249a119c99b0216 0x228c0a18047141a) (w 0x124c27384a506c2 0x26a431a8233094e 0x139c024899d0032 0x5dc4b7868d1342))) (q (q (w 0x26644d2899f0de2 0x2e4c005899b08aa 0x2e381800b1336 0x1260db882b0f71) (w 0x27e04f86c504d9 0x18d450f89091261 0x2c303864882ef 0x181c5ac423396aa)) (q (w 0x26a2119c2330016 0x2e005823309be 0xd9c2fa81b7013d 0x4ec035843c813f) (w 0x8ce1c183f880d7 0x196a131c9670279 0x1274166426d96ba 0x2362f68635011a))))) (q (q (q (q (w 0x2612151c2831969 0x49c65a42cd867a 0x4ac62542a38546 0x2e8456f813c85f7) (w 0x39345f68316867b 0xc5e56b81090646 0xe0e31a8b6f0a69 0x2612211caad1441)) (q (w 0x392c131443d9ad6 0xd340ce426399fe 0x37cc658419d8142 0x137e452892e88ab) (w 0x21da274c7950a49 0xe43a34525902e 0x8bc1024039861a 0x2ce2a886cf0166))) (q (q (w 0x8167748a3b0101 0x2a52117c79703c5 0xa1c7354487890e 0x2ca469c869b035e) (w 0x175c48a8919143e 0xa1c0ed8b7a8a6b 0x1dc3128e6b044a 0x1c7c377862a8a77)) (q (w 0x30122abc00b0e46 0x1c145d245ed80c2 0x7f60fe85568bdf 0xfe20e8c24f03a1) (w 0xc8c4c2424f8a92 0x16742c283f88647 0x21a425145858446 0x18d431d80348b3b)))) (q (q (q (w 0x181e74d89848beb 0x2a0a2ebc5d71885 0x159c41f462b8216 0x161c23287be8c87) (w 0xe8c17d4465978e 0x196e61483f88c93 0x1a361ae88e306b1 0x36b232dcaa90cb5)) (q (w 0x313c34f46918746 0xdec07846978cd6 0x364c3b540f189ca 0x4244c2467d8cfa) (w 0xfe46558c4a8213 0xafc4c246a388c6 0xe63648038857f 0x2ba359c6cf118d))) (q (q (w 0x313434f40af8df6 0x1e3c10646b58cd6 0x91612287d6841b 0x287c63984f51d09) (w 0x3bac47783091d0e 0x27045bf8d070c6a 0x6bc0e181cf12e6 0x46a35bc729138a)) (q (w 0x29241528b490322 0xa4227845e8237 0x112c1e64191952a 0x37425b42a58802) (w 0x1e8c0e483c9012e 0x3bd40c683c10786 0x313415d86b50c6e 0x23bc39485fd0cd6)))))) (q (q (q (q (q (w 0x10ac51c8abd144e 0x2ca447b8b0f11da 0x17402c8cf511ea 0x22b441a864c81bb) (w 0x198c2948c451026 0x100477a844b0a3e 0x3b0c31b81910f46 0x1ca42fe80dd086e)) (q (w 0x10ac4778909143e 0x33d447a8b2911da 0xcea06ec05d00b2 0x203411881211092) (w 0x284c30083c108be 0x37424585390966 0x2ca44768a39144e 0x37602e8cf511ea))) (q (q (w 0x26120c8c12d1921 0xb844c241c38386 0x8c616f89848393 0x261216fc3211309) (w 0x4344c240ff81fe 0xb8637c8984821b 0x2612190c6ff1309 0x71c4c2433b8dfa)) (q (w 0xcce1628332838f 0x261215ec2bd1309 0x74c4c241cf839e 0x75616281d483a7) (w 0x26120ecc2c503b1 0xcbc4c242d985b2 0xf065b08984865f 0x26121e1cbed1309)))) (q (q (q (w 0x23cc4c243c99756 0x112e54b89848803 0x261222fc8d71309 0x1f144c2448b9776) (w 0x14a65e88984896f 0x261229cccd71309 0x35144c2464d9b1a 0x1af66a489848d73)) (q (w 0x2612360cd3d1309 0x36bc4c246e19b96 0x1bb61628d4c8dd7 0x2612379c90b1309) (w 0x39344c246f9953e 0x41608289848dfb 0x261217bc2c505ed 0x1dc44c240b18162))) (q (q (w 0xbbe17789848dff 0x2612381ccd91309 0xa544c241ab8356 0xcb61968984852b) (w 0x261208bc1171309 0xffc4c245a78b4e 0x1186230898487ff 0x382213c4271309)) (q (w 0xbcc4c240e1858a 0x1126224898485e7 0x2612226c44d1309 0xb1422b46178c2e) (w 0x3ce16280f288af 0x2612073c0e71309 0xb6c4c241118222 0xc46188898485b7))))) (q (q (q (q (w 0x2612192c3251309 0x7344c24347868e 0x10be2178984839b 0x2612206c40d1309) (w 0x17ec4c2463f8c7e 0xc5e18b89848bf7 0x3c2131c2631309 0x1adc4c240f1858a)) (q (w 0x271c00589c2858b 0x17e414884688d6f 0x1fc63b86468e2b 0x1afc4778a1f0bd6) (w 0x1d8c33586690ec2 0x9b203fc8ed1472 0x18d4743850701be 0x28e447789090e52))) (q (q (w 0x37e47a8b2911da 0x191e2a2853d0d09 0x37e2f5851901bd 0x1b440ed823b0b61) (w 0x6bc319869f0796 0x114c173821106c2 0x17c60b871511e2 0xee4347870d0522)) (q (w 0x2c3c47c88070bee 0x396c47a8b2911ee 0x6c416b423b83ea 0x1a165f08cb688a7) (w 0x5de294830302ed 0x167238ac4d11939 0x1324247859d8df6 0x12b627084ac8e37)))) (q (q (q (w 0xb2e1d38da10595 0x348238ec10f1695 0x2b7a38fc3a91866 0x1b3438f86591d2e) (w 0x11ac1bb848f0c42 0x13140e0437789a2 0x3c09683a909a2 0x7061bb8e970202)) (q (w 0x1b341fe88b10949 0xddc24781c1094e 0x38c27f43fd89a2 0xff41fc85491b66) (w 0x129c36686cf0426 0x123c26883770382 0x271c52785fa8383 0x3c1d48cac8427))) (q (q (w 0x9047614377838e 0xb940d8830d0416 0x9062ef83128417 0x7221fec00304d1) (w 0x25320e4c6cd0dba 0x1bfc4a6446b8caa 0xc9c0b944c58a3a 0x17ee0d88f4289ff)) (q (w 0x4ea310c55111cd 0x195603384d9025a 0x24232cc78f0d19 0x1014322471f8056) (w 0xa7614e8354880b 0x1e3c346825b1181 0x7260e48a4684b7 0xcbe19781090461))))))) (q (q (q (q (q (q (w 0x117c013861900f1 0x2e640a180470392 0x117e52386dd0e46 0x1012322c2bf0461) (w 0x8b45b58ee5036e 0x23bc48488f90f6a 0x269c001899c880b 0xe94570807c8d1b)) (q (w 0x365450d84e507c2 0x3e409f43a586f6 0x123c1d283b700a6 0xdec1f083e90c06) (w 0xede6ca8a1b09ca 0xb444d486c30e8d 0x24f418789a88dbb 0x1ed407486dd0e43))) (q (q (w 0x1c44477890911f2 0x18cc32b89a70eea 0xedc03e80f301d6 0x175430c83a507f2) (w 0xdec37d80b507d2 0x286c24886e509ca 0x18644d340b59b2a 0x1f41bd810f0dda)) (q (w 0x327c205865c81e7 0x1bec0458a61038a 0x2d424886e506f6 0x1b1c209408b81e6) (w 0x2af40c182d111a6 0xc3c47c88ed0f6a 0x27744ef89451a0e 0x232a079c77512ee)))) (q (q (q (w 0x6c40da86c70826 0xa321d2c2d705a2 0xfec05e428d8516 0x140c1488a95123e) (w 0x281c14687450d42 0xc3c183830d1286 0x1ed42208483074a 0x23b455e8a2711f2)) (q (w 0x252c38888f51652 0x3cc28b89491272 0x14143ce40bd8eea 0xe94146830501e7) (w 0x2af45948183140e 0x23b447a87b5144e 0x253c4f1871311f2 0x275c4fc898113ea))) (q (q (w 0x18543018037017a 0x3ac00780e90baa 0x1dd474b807d01e2 0x1104247848306f6) (w 0x365424880b51be6 0x1bec246407d8116 0x124437284e506f6 0x22e05a8d951436)) (q (w 0x1b941f282350585 0x2f430c868c817b 0x123c272837b00fa 0x365424880b51436) (w 0x1f60d9864d0116 0x22e3c183451535 0x12ca05ac52f1dd1 0xe6c5138abd1706))))) (q (q (q (q (w 0xcc205ec52d0cca 0x14dc620403d807a 0x136409586a281e3 0xa3622788668367) (w 0xb0e031812d0271 0x134c2f784030769 0x27fc78243058e0a 0x28e455e86630d6a)) (q (w 0xdee47a8b2911da 0xede29e854507e1 0x97e626825f1e09 0xf4e1e984151955) (w 0xc1600583f70609 0x168446486bf0841 0x118451644038b46 0x26b42fe896f0baa))) (q (q (w 0x366c646874e882b 0x71e0e3817888c3 0x8ea246c65707f1 0x7d438681ed0d9a) (w 0x314c42b803483db 0x14fc214423b90ea 0x28e451381a90cda 0x10a629b8be88353)) (q (w 0x6d41d288310b89 0xb5c36382b5056e 0x8aa1d2c5e905a2 0x4c01e422b8bb6) (w 0x542009c3cd078a 0xd1427c85cd0582 0x2d9c2bb894e807b 0xb06772881082a3)))) (q (q (q (w 0x173a248cb3d1335 0x2672259c5cb0b1a 0x267c4cd84d38022 0x141637c899c89f3) (w 0x14b626780f9008d 0x2fc2114c22912dd 0x26a44cd83c30646 0x267c38184d50286)) (q (w 0x436282899d021a 0x14f626a86fd001d 0x14fe17085230461 0x2674086853d133d) (w 0x103c20583e0821b 0x1b4437382308817 0x11c0848b868a7b 0x267c01284d51352))) (q (q (w 0x4364ce8505021a 0x1416084832302f1 0x1a522bbcda7001d 0x4344ce873f0df2) (w 0x16862f389a28b1b 0x3a0e6c2df0399 0x6842b245c58a72 0x2ccc26f4565927a)) (q (w 0x1cac288891e89bf 0x268447b8b0f06ce 0x4344b7870f1332 0x195c04845cb8dfe) (w 0x74c0e7875502e6 0x4241968401089a 0x172c59e852305c2 0x246086858d1352)))))) (q (q (q (q (q (w 0x255a192c78f0649 0xafc29f44018a6e 0x74c073444d81fe 0x74e59e810c81cf) (w 0xac1aa88b90471 0x3c60a83c3039a 0xcbc19682c3057a 0x267404881d30212)) (q (w 0x26a4226852305c2 0x45c4cd402b8b1a 0x133c29682cc8123 0x26a4291899b01f2) (w 0x82208bc99d0b1a 0xac2ea88b30372 0xb844b781170622 0xae4ce858d1352))) (q (q (w 0xc0409c80e30505 0x2a0410c82bd0e7a 0x71c0e1834506aa 0x2d9c08483230a0a) (w 0x15c40ae80c71352 0x2abc1778376818f 0x18fc26c80770c46 0xac063899c81c7)) (q (w 0x42414a40c7821a 0xd5419a8428822f 0x45c4e5841512b6 0x26a40a8850f0646) (w 0x267415580e3064a 0x4342b8802b02ba 0x1b0437540e3818e 0x5440848323022f)))) (q (q (q (w 0x6aa0dcc5710f36 0x1a44d641ab8212 0x6e40d5849080d3 0x6ae386857102ba) (w 0x272c4e28ab51ced 0x31c07181aa8373 0x16ea015c10d0056 0x269a063c4db0e0a)) (q (w 0xaf45b9402b8056 0x1912071c35f06b2 0xc5c0a840ff81fe 0xac16a84db0df2) (w 0x1dca015c10d133a 0x4a4349410d998a 0x3c02384f10357 0x14bc5f441d3895e))) (q (q (w 0x13943fa899f0507 0x269c0e986071356 0x73c0e6802b057e 0x35fc0e18355066a) (w 0x109c00189a902f2 0x5e40158b7d03a6 0x12bc0ae82da83a7 0x13c402342c38056)) (q (w 0x329c3cd800f0006 0x8c46bf8359057a 0x74c19d81cf068e 0xb0c0bc802b095e) (w 0x185c09287c683a7 0x74e34e81d2859b 0x144df82831395 0xd5465783350fee))))) (q (q (q (q (w 0x4f45be83d507ba 0xb344d4833b0272 0x185c22680ff024a 0xac25781d3001a) (w 0xb0c29e85d102f2 0x145b289be824b 0x1aa40d181970fee 0x329c35886ad0d4a)) (q (w 0xac17089a90f36 0x9a43cd419786b2 0xbcc0cb83c9194e 0x65e1ac802b095e) (w 0xc8400183c908e5 0x50c1ac819709e2 0xf0c0198a491afe 0x12bc09281cd01ce))) (q (q (w 0xb0c29e85d10056 0x8c2092c9a702f2 0x26fa0cbc6cf0dc6 0x243400241a382a2) (w 0x1b1467741cd8346 0x38442cf895b023a 0x23bc0bb8a1f052a 0x18b42f586350a1e)) (q (w 0x74e01584af035e 0x71c01e8bbd001d 0x9bc4f587410386 0xf64e080050baa) (w 0xac2f581d30d0d 0x174425a803d134a 0x10f40bc80b10a7a 0xcec29f89a9084e)))) (q (q (q (w 0x22a01ec02b0462 0x17cc4d2896f0386 0x12d44e2408b800a 0x22e4d0802b0116) (w 0xf4045868f0399 0x109c0bc80b10056 0xf6118833b0a7e 0xeaa045c43d134d)) (q (w 0x22c15e89a70efe 0xf9c255408b82f2 0x74e31688ef143e 0x1d044d089a5039a) (w 0x1cfc0d781cf0386 0x57435e81cc84df 0xac05884b50e7e 0x229c6a342958116))) (q (q (w 0x23dc03e892912b2 0x189c38789a119da 0x17e4002899b03a6 0x8e414e81af133e) (w 0x1ba425a826f068a 0xaf401580b10daa 0x25bc0bc808b007a 0x1dcc29389a5052a)) (q (w 0x1744015826f068a 0x1b540bc80b1032e 0x12d4045803d0dd2 0x285c60a871e852b) (w 0x15ac27e835502d6 0x13fa14ec3ab0ece 0xa743b9834504a6 0x65c2e8802b095e))))))))) (q (q (q (q (q (q (q (q (w 0xafc15e81790162 0x9bc129c08b007a 0x2c401583450696 0x12d425b89a90dd2) (w 0x5e4045803d0daa 0x26a41298294853b 0x1ae40d14253896e 0x3c07382e3000a)) (q (w 0xac0ab87250252 0x201425b82bf0dd2 0x9d44b781970ba2 0x2c4161824b0562) (w 0x5e469984b50e1a 0xd54045803d057a 0x4e20abc29d04a6 0x2bec1e1816b031e))) (q (q (w 0x21a4255416b83ae 0x3c0d5804709e2 0x92c0ab816b01ce 0xb0c1aa88050ace) (w 0x12bc14e877304a6 0x2c40cb85d10056 0x1ba436a870d02f2 0x55e045803d057e)) (q (w 0xaf411c827706a9 0x5ae0ab808b007a 0x5e40b5824b06a9 0x12dc13789a882d7) (w 0xd245b987651cf6 0x12d40ab816b068a 0xf436a86e9057a 0x5e401580b10116)))) (q (q (q (w 0xac001899a807b 0x26fc17582128117 0x269a058c02b0d6e 0x22c2e880b11082) (w 0xac11b803d1356 0x21044e240b19352 0x8dc04580b113ee 0x22e2e8802b1352)) (q (w 0x109c37484e70891 0x55e00589a28163 0x5ae01582eb134e 0x25bc1e081a507d9) (w 0x39445cc8a6b09de 0xac29785d102ae 0x26ac4cf816b134e 0x55e045803d134a))) (q (q (w 0x1d0437481d31341 0x734190815d084e 0x1cfc0ab8179035e 0x5ae015808b134a) (w 0x5ac19d80e30461 0x1cfc0ab870d0f36 0x22e01e81790116 0x2b9402387191ae5)) (q (w 0x71c1ff8a81001e 0xaf42068b99022e 0x5643754157887a 0x139c38c847907ea) (w 0x39c007804709de 0x103415e81570dfe 0x14f43cd8b99087a 0x45e0458117007a))))) (q (q (q (q (w 0x22c08b80610121 0x12bc27c408b8056 0x45e4d380918ae2 0x56627081578056) (w 0x2df40eb856906a9 0x9c22582310676 0x12bc0238143027a 0x5ae01e81790056)) (q (w 0x5ac27084ed02ad 0x109c0ab416b8116 0x2f6c0ab418f887a 0xeac007879700ca) (w 0x71c0c782bd057e 0x22e0bc808b02d6 0x3c54082bf02a5 0x71c17a8a491afe))) (q (q (w 0x22c0bc81970386 0x44162865282a7 0xcd4294846b116e 0x12bc5be81d706aa) (w 0xac29f89a9084e 0x10f40928eaf0ae2 0x8c419d808b007a 0x27020b5c15302f2)) (q (w 0x194c38889c50612 0x22dc0d1c4af0022 0x13ac203852908d6 0x3abc0b583c30286) (w 0x8c44d481250676 0x12bc29f843d084e 0x54c045803d0056 0x70e26289c682d7)))) (q (q (q (w 0x2704477817708d5 0x4438881a3138a 0x3abc0d784af0386 0xf401587031352) (w 0xeac3cb8153080e 0x5de0bc816b057a 0x11a0d1c4e10c0d 0x8e409480a70afa)) (q (w 0x39c0e78347001e 0x5ac15e83ab057e 0x1712053c08b02f2 0x29c0bb81ab09d6) (w 0x5ac15f808b0346 0x6ac27785c4814f 0x11c1cb814282ef 0x26fc17586b68347))) (q (q (w 0x1c344d589c5149a 0x277444789b08357 0x4e408e89a10a1e 0x26a40d780e70786) (w 0x2c15e83ab0f16 0x5dc05881a30356 0x22c092816b057e 0xac0bc803d014e)) (q (w 0x24b41488ce281cf 0x277c4f289dd1362 0x10cc09c80570a1e 0x6ac073800f0252) (w 0x26a40bb80b10346 0x29c092800b0f16 0x5ac15e82bf0756 0xac045815312de)))))) (q (q (q (q (q (w 0x492045c03d02f2 0x29e045803d0502 0x268c2f48283134d 0x17fc10340b19332) (w 0x75c572899f0162 0xd5419a8569069e 0x26ac4b782bd194e 0x12bc278815d084e)) (q (w 0x26a401e853d0ba2 0x9c053808b064a 0x266a073c02b02f2 0x3fc19d89a703f6) (w 0x39c3038047001e 0x39e0bc80270056 0x38e21e879501c5 0x2c40eb85ff00a1))) (q (q (w 0x14c1aa83350ad2 0x112c551899f194e 0x109c4d5896f057a 0x4e40a184f102ba) (w 0x26a405380e301ce 0x174401584af064a 0x22c01e81790a7a 0x266c272860680a3)) (q (w 0x29e028899f0a1e 0x222c23086f304d1 0x1ba415e834f0f4a 0x1e3c217853f06ae) (w 0x49405389a905c2 0xac257805106b6 0x22c01e8179032e 0xeac15e818e807b)))) (q (q (q (w 0x5e4045803d0f32 0x3c2458156807b 0x13ac5af80470a72 0x1443cb845e80a3) (w 0x13ac5af814300ea 0x26941b68e6080a3 0x184c3dd84411356 0x72402b802703ae)) (q (w 0x1e5c0a1811d148e 0x359c5cc8999158a 0xb7c0158b6d09da 0x129a013c051007a) (w 0x269a045c6e105b2 0x22c08b40a78022 0x12bc099844b01ca 0x11c013803d0056))) (q (q (w 0xaa045c263027a 0x56404540b1814e 0x2444e3408b804e 0x1e2071c02b004e) (w 0x2f6c2708111008e 0x9c05380e281cb 0x14404580e50056 0x4140888e32804f)) (q (w 0x1e5c08b8bdb09c2 0x722028c0270056 0x22e5b684ed13fa 0x2f7c09981051335) (w 0x38e16f84af0432 0x45a072cd910abd 0xac2578133020a 0x39410e835d1492))))) (q (q (q (q (w 0x11c0a1813d01c6 0x22c05882df0056 0x38e01e802700a2 0x2c407184e11335) (w 0x9e01380510116 0x26a4191895d133d 0x9e01e80270a46 0x81201ec5f90009)) (q (w 0x3e404840518a86 0x2fca045c02b004e 0x9c07c81090b4e 0x24405389928123) (w 0x22e04580270056 0x12048ca91004d 0x17b44a240a78bbe 0xac04881090c72))) (q (q (w 0x25ba013c0270116 0x13b40fe402b80ca 0x22e380877f16da 0x1c042ab8447133d) (w 0x2944284877f0d1e 0x24628785f10efe 0x333c04586cf0ce9 0xfc49e408b8016)) (q (w 0x14744cf808b0163 0x1dfc04883b90a1e 0xefc3ec896e8117 0x246c77489a50e62) (w 0x280c4488897143e 0x268c4d580e38a86 0x9c58989571332 0x2db404584850016)))) (q (q (q (w 0x268c24280e281cb 0x17c17f40e38016 0x13a44b78927134a 0x38c4ab80231a4e) (w 0x26644d189ab072a 0x2db4045800b004e 0x8e49e80e5050e 0x25244a881e3128d)) (q (w 0x268c0f187e281c7 0x8c1dc85f11356 0x143c4cf808b0016 0x22e3cb80c88047) (w 0x322011c51d0046 0x34c44d189a1045e 0x17c404889ab0016 0x2464cc8023133a))) (q (q (w 0x3963cb877f13c9 0xee438280b3133d 0x394663800b0122 0x8c4ce84db0a1e) (w 0x11c474040b39356 0x267c1828bc307f2 0x136c3ca80910772 0x3962878023133a)) (q (w 0x136c0fa808b0aad 0xee4011899d0e0a 0x33f2045c0e50122 0x39e26d800b024e) (w 0x259207cc12d1cf1 0x2c4b1895f045e 0x350c28e80e281ff 0x2c3cb80f9001e))))))) (q (q (q (q (q (q (w 0x39c059875909b6 0x164c011899d0772 0x267c048808b12de 0x22e07289a50a1e) (w 0x1bbc048cb9b133d 0x22c28780b39342 0x2672011c023133a 0x8e01182370082)) (q (w 0x2c09582730b7d 0x1d32045c70509b6 0xfbc34080e3976e 0x139c020870d041e) (w 0x210436d86d70f16 0xbac4d140e59352 0x26644d589a5133e 0x2c07280190c26))) (q (q (w 0x236c0f38041133a 0x26a442087010f16 0x138c03e80e281cb 0x210436b86db01ca) (w 0x1c34107878b09ce 0x8c4cd89a90082 0x8e011899a8083 0x29dc10a85bd0b6d)) (q (w 0x198c020853b0a6a 0x1b6c1be845703b6 0x189427386f1073a 0x9c011807d00ee) (w 0x145c6bc894681cb 0x1bc407289db01f3 0x30403e804109ce 0x396011839d0db6)))) (q (q (q (w 0x276c28b8f09128d 0x1f406080e50c6a 0x24fa060c0230082 0x16ec36d85171af2) (w 0x139c37882eb1366 0x10431a80c10046 0x31c24780f881cb 0x139c37880e5133a)) (q (w 0x31e02086350046 0x396020868f1615 0x31c07282b30d01 0x276a063c02309ce) (w 0x1e5c4d98699089e 0x2b8c6e085bb0baa 0x129c1b086db0bae 0x139c3788041094a))) (q (q (w 0x1e5c1af40e58046 0x1a6c2278287128a 0x42c49f85e10d32 0x1d1c181830f01ca) (w 0x10448388b511ba 0x2582072c023004e 0x257c07f8b6d0c36 0x19470481410252)) (q (w 0x43c15c800f133a 0x8c27380410202 0x11c6c7800e80cb 0x8c27386f11c36) (w 0x3ba4293868f00ca 0x30406380e51472 0x11e02087290cc6 0x14dc2a180911339))))) (q (q (q (q (w 0x39451c8ee9008e 0x8c37880c1018e 0x11e33180410e52 0x1962938d3f133d) (w 0xe92048c0411dd2 0x3b346b3872101d2 0x38d436284bb023a 0x267c75787e3072a)) (q (w 0x8c273873f00ca 0x24743da85e30cc6 0x1f7c48b8bf51126 0x2d74023896f143e) (w 0x1ca404889151212 0x2672032c0270082 0x287c3ef80650166 0x1040138091122a))) (q (q (w 0x3a032c04712de 0x39c09682dd070a 0x24f403e8ecd0216 0x10040d285171342) (w 0x1042478b530116 0x11c4b7802309ce 0x1f44cc408b80ca 0xbac0d280919342)) (q (w 0x194045899d0a5e 0x8c020804712de 0x35e2005c00b1346 0x370436d84e70de2) (w 0x102023c0230f2a 0x2c4d2804712ba 0x30341c484a28083 0x1bc4020899f178e)))) (q (q (q (w 0x370436d84e70772 0x8c3ca88db0c26 0x12b2020c00b0be2 0x1044d240478216) (w 0x139c56289ab0016 0x26a2005c0230de2 0x342400740238b6a 0x8944b740418faa)) (q (w 0x338421686ba80cb 0x1e0c22d86770766 0xba464a408b8bfe 0x3062128b188167) (w 0x13201dc03b08d1 0xff44ce401b8036 0x15541118568809b 0x21c52440c789c2))) (q (q (w 0x2741a1819f0196 0xcac3e1800f00c6 0x22e2043c12b01fa 0x5b418f8ae700c6) (w 0x276044819302e2 0xd52065c6b30ea9 0x22404e832b0b52 0x21c614856307f2)) (q (w 0x2260858269010f 0x9a402684e7134d 0x18c0448df9010e 0xe14041801880c7) (w 0x4d4252806b001e 0x8408589a709ce 0x2674134804d0dee 0x8aa00cc08700c6)))))) (q (q (q (q (q (w 0x188c4b740218762 0x1ae26c864880c7 0x8ca041c70908f9 0xfcc0574087822a) (w 0x27626e8bc08113 0xdf2057c4d90d21 0x135431040e589ca 0x3d639a80f481cf)) (q (w 0x171a07cc5e30825 0x136416540ff89c2 0x4265888598820b 0x12ca088c26504bd) (w 0xf3c1e941158e0e 0x2e00589a6822f 0x38a092c39b0351 0x18ec18a40e38dee))) (q (q (w 0x4c605481308253 0x25ba09ac60f0091 0xa5c4b741538542 0x566154896e82af) (w 0x25ba0aec2ab12dd 0x18744b7416b8c0a 0x5de305896e82e3 0x25ba0bcc61112dd)) (q (w 0xa6c4b7418f855a 0x65e14c896e8327 0x25ba039c07312dd 0x1b44b7407780ee) (w 0x68e0f4896e80db 0x25ba0d2c1eb12dd 0x72c4b741a9838a 0x1c6038896e8357)))) (q (q (q (w 0x25ba0d7c21712dd 0x87c4b741c38442 0x71e113896e838b 0x7ba0e4c1f503e1) (w 0x7d40ea41cb83ea 0x73e0fa862e839b 0x1e20e9c1f50c51 0x1a3c173407983ea)) (q (w 0x75e34781ec83ab 0x76e18685fb1d85 0x16cc2d682550399 0x136403b83e483c7) (w 0x1e0c0ae803e83cf 0x7ae17c833283d3 0x3120e5c2790395 0x7b616784590d92))) (q (q (w 0x820f7c4750e29 0x14cc71040218722 0x34944cc41f18af6 0x3b420fac99d1346) (w 0x206c29082930c76 0x7ee40987b1113e 0xe243db85931051 0x2034208802d0906)) (q (w 0xc0c18381731c3a 0x1e9c02b8596805b 0xb24163807b023a 0xc0c0168173145e) (w 0xd840858a2709c2 0x1bec023402d87be 0x9ec0168ec31616 0x23bc4848b5d11da))))) (q (q (q (q (w 0x1ca44cc801d0e1e 0x1e444d487851356 0xb60138799134a 0x1c84761850b086d) (w 0x2034090802d127a 0x19a44848a2716ba 0x23bc4768339066e 0x150c3878be90d0a)) (q (w 0x255c00e8729004e 0x26a44d584f9134a 0x15c45d6899d1332 0xb63c287910f32) (w 0xcdc33489090051 0x1a14477850b0a3e 0x150c2fb8cf517d2 0x1ee0368ea48053))) (q (q (w 0x24f20b9cb5d1019 0x267c2708ecd0052 0x266c08e817b19da 0x2b3c2a18601000a) (w 0x28e4257804d1352 0xa62fb870f11da 0xc3c0fdc05b03f5 0x2a547618513054a)) (q (w 0x2d742fb82e5086e 0xa443f41fd8e52 0x2d74406812103fa 0x1344d487290c02) (w 0x10ac5878b291882 0x23d44848a271472 0x1447788ed11ee 0x150c25785f70e1e)))) (q (q (q (w 0x20ea014c9571332 0x1ff4090800100ba 0x18dc39681728003 0x3b320b9c5430002) (w 0x142c4cf893d09c2 0x21fc08e817b10f6 0x12bc02689a90a86 0x144c0fd82a483fb)) (q (w 0x7f421b88270ca2 0x2d74408880d0242 0x2b3c30081730e52 0x31044cd804d1352) (w 0x2c3c59489570a86 0x24245138a390856 0x23b447b88f5100e 0x17dc38788f911de))) (q (q (w 0x1a3c014818b095e 0xc4d640299332 0x198c342827b1376 0x255c2a180a70bbe) (w 0x198c12040298052 0x48631a8134814f 0x3320b9c02b0081 0x163c13e84310846)) (q (w 0xe9c38587cb0c06 0x62e09088ee819b 0xb9409088ef1a0d 0x35dc1fc41fb8be6) (w 0x163c0d58b3683fb 0xe145b8420582d6 0x84e0158140841f 0x129c25285950a81)))))))) (q (q (q (q (q (q (q (w 0x13c0cf42158ada 0x240b94217897e 0x5160a281cc82e7 0x71c032815303b1) (w 0xde430a846c80cb 0x3366d380cc8433 0x4f40a0802b15cd 0x5062f98b04827b)) (q (w 0xa2c0c6826b1609 0x876183885e831b 0x292c65b8f0b0639 0x1ca42c58baf0ebe) (w 0x19040dd859e843f 0x6ee1868641173e 0x24f2110c15d15b5 0x9440ec42259552))) (q (q (w 0x19ec2ac86ba844f 0x192c1b98a928457 0x81a117c3e30bfe 0x28d2103c1770346) (w 0x34c07a855b091a 0x103c18d80e081a7 0x12dc4758a350ea2 0x15fa070c6f70e6a)) (q (w 0x1b3420e42318dee 0x8de39d83f88467 0xccc063849707f1 0xd7c1ae8bc705f2) (w 0x5742708027007e 0x9062708580818f 0xd72125c223067d 0x5741af81c3151a)))) (q (q (q (w 0x9045e3824b02ee 0x193c21f41c389c2 0x13742c041a98352 0x161a04ec09d1466) (w 0x1b4007424b89a2 0x144ce402b8056 0x127c009406d9336 0x8fc786401381de)) (q (w 0x249c00c895684a7 0x54c6824019927a 0x1dec01f832b04ab 0x97c248899e84bf) (w 0x305a12fc0c91352 0xd14178405b80b6 0x1e1401f815302ae 0x7e432183f8807f))) (q (q (w 0x98e073899c83f3 0x5641aa42658022 0x79c1bf857684d3 0x2640d283a702f2) (w 0x79e37a857e8133 0x71a12fc26504bd 0x64e0bb81930346 0xa1212fc25f1335)) (q (w 0x68c1a680a1032e 0x1f644d041978d06 0x14447a289990f5a 0x9be1cc87bc84cb) (w 0x992130c2611341 0x17e438b88ef143e 0x32ca132c25f05ca 0xfcc1d1843109b2))))) (q (q (q (q (w 0x3d45658af103a6 0x1dec384825f0e1a 0x11bc0e983e881eb 0x249c3d68e3100ea) (w 0xfe426c877b1e8a 0x14446a3877b0106 0x99407a85270ac2 0x1c5c47b88a70e1a)) (q (w 0x255c12f82e50bf2 0x1844ce89a3186a 0x1864cf8ca9134a 0x18603084d301ce) (w 0x144449e88471c59 0x6fc0f3877b1342 0x17e438b88ef00c2 0x1a544cf825f05ca))) (q (q (w 0xe4c1e54061933e 0x269202cc44500b2 0xf44ce80e700c2 0x266c01389a504be) (w 0x18d4636826c807b 0x8941fc4061831a 0x160a03ac55b0a22 0x15bc03a803d041a)) (q (w 0x3244cf803d1352 0x7dc02a81ca80eb 0x1403a899c80ab 0x1d4002826280eb) (w 0x20e2d0825e80eb 0x116c0bf8435046d 0x26843c185ab16f2 0x1544d040c99332)))) (q (q (q (w 0x17f401e80830192 0xf612f80750be6 0x266a02ac1b703d9 0x35b4086403d807a) (w 0x133c24787090a8e 0x49c015814280eb 0x133c0b984c115c2 0x20e01e848f0e12)) (q (w 0x1c40b881ab0451 0x133c5ff82a280e3 0xa8a064c6f7091e 0x326477240e7899e) (w 0x1b3c25340f5845a 0x49c007810f00ea 0x123c2678d6d0982 0xbf449340758e12))) (q (q (w 0xd1404289a51332 0x49c007838d00ea 0x1c4447b8b0f0982 0x133c6b681c9172a) (w 0x13c04182e5091e 0x267c384803d0a8e 0x35b4093800f1d2e 0x123c38484cf0982)) (q (w 0x1bec107404f807a 0x26840c583d680eb 0x82417289a51332 0x1d406489a9010b) (w 0x20c26782a3021e 0x13e01e804f18aa 0x3261da8dab0455 0x32433b8233094d)))))) (q (q (q (q (q (w 0x1d43c18201054e 0x35b4093800f021e 0x1c3426785470982 0x20c01e848f0e12) (w 0x292c4d040c9809e 0x39411986611346 0x2af4093800f0f06 0x374c1c6871111da)) (q (w 0x1f462c8d6d097a 0x1c2406484cb18aa 0x13c04182e5091e 0x26a2027c027007a) (w 0x1324247811f01fe 0x1602064c03d009e 0x268409089a50f02 0xebc007810f00ea))) (q (q (w 0x1324247811f0226 0xf402781131b72 0x9c04185fd0192 0xf402781c11332) (w 0x20e06980e2809f 0x32e2064c4cf0079 0x1dec04140e38216 0x20e24787350b6a)) (q (w 0xfe401e80c91352 0x32602785610ab6 0x8c4069859101c1 0x123c38485b50ef6) (w 0x386434866681a7 0x24f4766808715a5 0x267c2ad85610a2e 0xf4267804f0aa2)))) (q (q (q (w 0x32401e84cf02e6 0x13c2a8899e81ff 0x21ec06989f8821b 0x156c1fc8527007a) (w 0x27b2069c04f0ac2 0x384252830310da 0x24cc4a7810b01c6 0x20c4b48dfd0342)) (q (w 0xfe42938759099e 0xf406985610ab6 0x23dc45388ef009e 0x3fc2fe82e50e2e) (w 0x42c070808481a7 0xee4027855b0ac2 0xf426780d301fe 0x4842ce8946810b))) (q (q (w 0x123c26780851296 0x23bc2ad8561007a 0xb9438b80d30a2e 0x1be402780ff0bfa) (w 0x8c1fc4085807a 0xf402785610ab6 0x19f45d44023810a 0x129c70e840f0d9e)) (q (w 0x34e3c1810b094a 0x123c38484cf127a 0x15842ad83f9007a 0x15ec22085170772) (w 0xb9438b88f7114e 0x13c29380ff0bfa 0x34a011c023010a 0x1594069c10b0812))))) (q (q (q (q (w 0x123c3848759099e 0x15842ad83f9007a 0x8c04283b9009e 0x15444cf803d0df2) (w 0x1dc2614023809e 0x8c4cc406380c6 0x2fec04488b2810b 0x96428b89468113)) (q (w 0x156c1fc84cf0c56 0xf403e804f0ac2 0xc3c0fd894681c3 0x21403e862b01c2) (w 0x156c1fc84cf134a 0x21601e804f0ac2 0x123c38480d31ca1 0x13c2b0855b07f2))) (q (q (w 0x21401e84cf0046 0x23bc02489a08047 0x18ac39082e50e22 0x3fc064802300fa) (w 0x156c1fc84cf0106 0x8e01e804f0ac2 0x22403e8b791ba5 0xf401185f9134a)) (q (w 0x13c2b0855b07f2 0x43401e86f901fe 0x30a420089aa8047 0x26940118ced1352) (w 0xa1c589895a8093 0x143c4e581b90a6e 0x1c3c47a8b2919da 0x15c4386873f0f36)))) (q (q (q (w 0x20e28789c4809f 0x1260118049009e 0x2b2027c0231355 0x53c26b819b0236) (w 0x33b429384010256 0x1c2c24a83f7009e 0x61c06d8148810b 0x2d3c19a80950312)) (q (w 0x1f94039815904d2 0x14342bd83f109be 0x229c29b80f10886 0x23dc4b287e91472) (w 0xcac61488f911da 0x27144fc89fb0e1e 0xfdc2b88023010a 0x216024815b09e6))) (q (q (w 0x226011850f1395 0x53c26b8ae704fd 0x14dc287895b0256 0x12540448ced0a4e) (w 0x12404280830e16 0x20e14489ca8093 0x30fc02d83990041 0x3bb460c829306ce)) (q (w 0x4c331837b1cee 0x144471089491046 0x23bc50f8a5f0a1a 0x23dc58788ed157a) (w 0x8622788f51652 0x200c61f8cc3141d 0x3bb428a8de7185a 0x2ad44a08111051a))))))) (q (q (q (w 0x14cc01081b91386 0x2af42278ced0106 0x23d459488ed1472 0x8c4d28b670e1e) (w 0x8c041402189e6 0x1bd40d5803080b7 0x251c75c816b0b1e 0x54422785111656)) (q (w 0xac007838d1336 0x4ac26b8155098e 0x5445878ac10802 0x1c3c67688f70a4e) (w 0x84385849500b6 0xfdc23d8049134a 0x100467640218ae2 0xd0c0b381988063))) (q (q (w 0x3c09880a908fe 0x3f40158eb9020e 0x149c2b880310256 0x1260118ced009e) (w 0x19842e4816b1341 0x3542638c190dca 0x143420080130256 0x1c2c227850f03e2)) (q (w 0x229c58784f50a4e 0x266c47a8b2911ee 0xeb43878ced009e 0x12444d284170092) (w 0x864cc802107f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4427163477369822004621706025789400415526527007),(1,139102516093015),(2,66527433515093),(3,544992734684454982),(5,120),(8,123703179010133),(9,1012734087889955081745087242261),(11,111228111889284836876746815),(12,139090234408976),(13,3099219652964123844614),(14,131954818097257),(16,326706799546863620499862039203206196953120),(17,17114521721),(18,16980386007),(19,52),(20,60452120723882431667167285),(21,9799016488),(22,1157548813655277726),(23,604184865318429940678411862149),(24,47757255892770258455961632),(26,6653432566578965862614287772098630),(28,940927521757234838585204973613),(29,49187399172078286230305527613628948516),(30,17114497145),(31,140202833322024),(32,972895731307315332),(33,446467747392697617418281968272941722968134),(35,134155519828125),(37,963883583378350217),(38,16980295801),(39,14429438073),(40,314474553079777633937241112607),(42,312067688608912716876199169225630098460989119967698985),(44,99136086640978047539683335),(48,284383376397439533371839405510687060070959859171237929),(49,8892303538159263227944),(50,70126110000618417481490472),(52,954873082635100232),(53,118211393167519),(54,117661972242536),(56,1031434827398684712),(57,9731907624),(58,8449581681490282053765),(59,13490004008),(60,7379346223155702169641),(61,123709353402408),(62,15369674953),(63,4203863353472283897543288518327311948291940383),(64,14020097521898996146236),(67,8043753310768690602117),(69,9408924972111030304968),(70,126035128889805807785943093),(72,14295007304),(73,1130522268155822230),(75,8458066892923630353929916713107506),(76,1040457422434017320),(77,8377635460247446709232008524611634),(78,1153061707440627913),(79,30528513220555479965835284),(82,38388007003777839204368440),(83,38388007003780587916345400),(85,609136323133382041685091147919),(87,968387732828618887),(88,140754602557468),(89,1720444884026368059),(90,115457101809203891151839319),(91,36574064790963391023218729),(92,5152341173534668555024111376777366),(93,27204041017111690512547879),(94,124825760307802113252712527),(95,6973585418524357132424),(96,33854018585813373099032620),(97,61151911480016112704235382378603331625),(98,6937316976387409642887842747416583),(99,77380661429853471402270760),(101,76473561164708684857049252),(102,76775645023141755679858889),(104,64080448024510723427205252),(106,513186687580872880632311902328255880437780),(107,14093884491595690663998),(108,13134568225872583925796),(110,21104030033901640812728881618362900489),(111,933445177628180507861721980981),(114,1098995421161267333),(115,1040453574143418500),(117,117111478845597),(118,594278926082371301625245606023),(120,1720444883153936415),(121,3579019662959512485917),(122,7707625168251068809559891589423157),(124,13208377720165357707305),(125,3099179116718851145732),(126,122056462278803),(130,1040449725382860996),(132,6973585418524692717709),(136,115465624213968196416708655),(138,631419546256495281921452195974),(139,71335220521904399715983500),(140,1148538315798208669),(144,69290390808163368472790060440828157993),(145,38387859348748909282582550),(146,15237582630763155349583),(148,6653432572926306143529196893814833),(154,69290390808163368288322619703732641833),(158,118757793120296),(160,732897076989482998881558274086),(162,42207877501359258044382718646785843241),(163,1022627332334852472087108960296),(166,8191151593282797183118),(169,11879686184),(171,11879702568),(172,11879456808),(174,16174686248),(175,99139185842619912226086985),(176,1720444885033148487),(177,1013428677306998929),(178,111225344864155832655675433),(181,128108608659496),(184,128108474212392),(185,972895731307307048),(187,132506789404712),(188,128108608430120),(192,8276109586725004828985677803298892),(193,93089354384378223936118804),(194,124826276857169123925016614),(198,61150491708867976861147456842076905513),(199,132503030603816),(200,1040449725718405255),(201,1085494515534463016),(203,9408879905323732836392),(206,9408839372927086575761),(209,127005338427432),(210,127004801294376),(212,8892371100950303449128),(213,125905155432488),(214,9408965504507206557855),(215,91820295004200),(217,1108003719524982943),(221,37783433336941040000999469),(222,14093884489946221633567),(224,123709488275657),(225,633902075796031328452225564712),(226,792724804889280552),(227,1044931881714384936),(230,774709854475821097),(231,9150666052579047833641),(232,8560320682279919001733),(233,9150666052579048063017),(234,4103783616181501415114183365229335972248100881),(235,500950148459608855561938995714621496958993),(236,1026915284114505781),(237,63144333707500737604900868786582003720),(238,107599010140684363212816420),(241,604184865318429929678664278057),(242,117112150016204),(244,140203907063848),(245,9298019304593834606645),(247,72846340961486832418758792),(249,109959283810345),(250,12618608891992795234326),(252,77076548127786034296701073),(253,534854476883409773871459901481),(254,9335034404227595747529),(257,178676679950412),(258,1040457422299242536),(259,9076883578784056729640),(261,63144333707500738232306340074820542502),(265,118757323235368),(266,42207532678108844313668472212416528521),(267,569519521424225362099119054998),(268,8892362086603686486152),(269,140750106230943),(270,11363757331797856657428),(271,520010942184180883266804128604303265316908),(272,1153060609002283048),(273,1153045214363582623),(275,1026924629963341877),(279,1153060609002889445),(282,9335097462319832735945),(285,3657474676341395199519452376469016105456287760),(286,911231467998003576728762228781),(288,140752589668565),(289,4575076290594685100060),(290,911162256773433676025727131685),(292,1139543212245459132),(293,1153045214095081673),(294,972888030967939205),(295,1013432526134952140),(297,13577312602188096708653),(298,1153061704957304872),(299,14093884496544566468639),(301,16980517023),(302,93091900048575593386975273),(304,633901773084465605944262697001),(308,104466222293032),(310,63140865403075486146672815893079564334),(311,99136086636484343516962823),(312,8302034752147771957447),(326,111225640025578960065405001),(335,1085464827646943380),(338,12101573076291131351048),(343,11879186448),(349,14093884496544566591535),(352,122115527869582896510910508),(374,945894393560867997995703713862),(379,954848892909838389),(381,972895730905170079),(388,113945944534690003401089053),(389,12618144960200965808201),(393,38388007003778938716012600),(396,7261830580099695241470680580292614),(404,1787975784867209222),(408,224851335888900),(414,118761551216774),(416,12818825246),(418,17114325164),(425,549710667369784140738967240838),(440,123709488152735),(445,113945944480637461352546351),(449,8458299659200478544801664596746300),(463,846763051743084691),(464,6653437518339196800118881595760708),(475,1837538473331490847),(477,118761551274120),(478,14093884498192760496175),(483,118761551593493),(491,1693419985244192809),(492,188022595969094),(493,127008694263967),(504,224306412503116),(513,2341919607231717585310542891619686571237818571513603129380),(514,933516806482952112553842876457),(517,8744729581171271843976),(524,206716307021897),(525,99135754568063921825587208),(527,8191322753158381486225),(528,7748692595648605558154338106941508),(553,93089501971846010809688084),(554,70125999554385140944257157),(558,118756383703172),(561,9076784491345179041942),(562,1153061708514468056),(563,8523409190731657134287),(571,9076811514592278274198),(576,1071984270166769830),(579,25692736177649662017519660),(580,3136320334185749331972),(584,14228357217),(596,11363446580124563382292),(600,1031443076219510932),(607,999917878962077846),(614,1144019321397559454),(635,1085493418036633764),(636,117661972242528),(637,314474553079813653936220782636),(653,1153054010859249877),(658,30226466282644251840389124),(678,9224385467181551575197),(694,1144037465621373086),(699,1040449724912550020),(706,1153054010859258015),(717,8523395679932775022742),(720,126451958226985),(722,519972560685230348484481522552444562128940),(728,1062977070777794724),(731,14093884498193834369086),(735,118761685508232),(736,6247130727656345772873487743090694),(745,1040455223679312073),(748,1040450275608510599),(750,7139717694815128776633433838682144),(754,126457259958377),(762,54504919637412299927881258994663759942),(768,1720444885033271343),(774,13134969046239419998249),(783,16175079625),(792,609136020532996765652469596308),(795,8032745365302539670057424236527657),(796,6510272597),(798,7969898749689358090386),(803,4685900878472496381983),(810,118210990080135),(812,16980517054),(813,9335137987018555121821),(815,633901471333153050184327495884),(825,9445872513900345131069),(831,11363937476332505939988),(834,4686036011203483730014),(836,38388006958739093681815596),(837,283758665448914974),(842,16913170529),(843,945897415875417034568036384815),(869,1878068121400131634),(906,70126220946838673564442760),(909,8449622215536330580174),(910,125908578640005),(912,138548934582325),(951,1153061708313116862),(980,8855464099249048592480),(985,216057927548972),(986,3547445),(993,103364630290565),(997,1071983720276877513),(1000,13134545706772720951337),(1007,107599010140683813456879657),(1008,12987079847173117173777),(1016,3350817),(1017,111225344864159680141066285),(1022,3252519),(1025,3350823),(1027,3547433),(1030,217707194990636),(1031,1080990367828877417),(1032,222105241501740),(1033,224854020571180),(1036,216060075294796),(1043,222657145061452),(1044,218259904036963),(1046,37783101282014371540017193),(1048,31131979875570177766735876),(1054,4575067281746162974748),(1061,70125999545371894375547016),(1064,3187055),(1066,3219781),(1067,3252549),(1069,3318085),(1072,3252551),(1073,959370085394522259),(1082,217709342736460),(1085,36574175444404036694376480),(1086,4464575988282216226838),(1091,1139531116745236676),(1100,107601666449312979251273769),(1107,3514721),(1111,1032473428561865710277509947433),(1128,68626588210661664615649895393501167638),(1129,6247130727656345772875137815838726),(1139,140202833854680),(1144,4464621031974131597329),(1150,32946549349750620708782124),(1156,3416445),(1158,131956697145449),(1159,1026930674324349033),(1161,125357748330601),(1198,10470006881),(1239,119303454769224),(1281,12618036868861838114889),(1282,12618009843415447625798),(1287,13208364209916567396390),(1289,1720444885033271358),(1293,13490077833),(1295,3416421),(1297,108313439240333),(1299,3383639),(1308,3383679),(1311,10671546500),(1316,12819202207),(1323,4686036011203483385912),(1327,3416405),(1330,1040449725517078678),(1337,8191327264457543114887),(1338,14563311688),(1342,8560262140434176327816),(1353,1153060609002873020),(1354,3320765255823988736044),(1361,117658348609669),(1372,1031448024156020871),(1374,3383655),(1385,118207634522244),(1386,14429642884),(1391,117107988676740),(1392,14295408774),(1395,10537312390),(1396,118757793005701),(1402,99136086640987943144570948),(1407,12618144956902162448454),(1411,107598124629397786098835497),(1412,140750240481341),(1413,131956697178221),(1415,3514697),(1417,140749300818077),(1420,33854018585804027250196524),(1421,125357748035653),(1428,3481969),(1436,1720444882952634419),(1438,10469777493),(1440,108202919607636519171989542),(1454,14020088513050473570349),(1461,11363757331797856657444),(1464,9002984003701568995476),(1477,945862663574979009844809146462),(1479,14093884496544566927454),(1483,846771848238760081),(1492,12685000861),(1496,124825428261900238379884582),(1500,14496882823),(1506,1153054010859258071),(1517,123709353525384),(1524,4686036011203080994878),(1527,846779544954445972),(1534,14228103197),(1544,139101040255119),(1548,61147003104704681136616215439278194764),(1552,1720444883154198590),(1556,1139531116677685405),(1558,37480722248671019093557292),(1566,1148550408748531871),(1574,1720444884831576111),(1583,13208337187768912715823),(1592,17247993968),(1593,1603338648727167012),(1601,114861087508177387602190381),(1608,1040449725718405270),(1612,33853944789827131569438764),(1617,1824027674583752780),(1618,1783495277937418316),(1620,16912228437),(1622,574473094970082794893887996036),(1626,8523395679932774531204),(1627,1720444885033402462),(1628,923341288241266833),(1654,4464621025928227135520),(1658,206716307120201),(1659,118757189099653),(1664,13208377720165357969481),(1665,14093884491596093440062),(1680,9076770979996407218326),(1699,12987016787982039638033),(1712,1139529467276443796),(1726,139102651064477),(1745,9445881507353825247391),(1746,1135039063399170237),(1747,127008023060627),(1769,1035953266741813289),(1772,4464575992129231691817),(1783,139104396083357),(1784,1842018980395655174),(1785,123709689569481),(1790,12986944728737324982289),(1794,1153061705090981983),(1796,14093884498193632993367),(1807,65289853518031259151007805),(1808,224306882322510),(1818,108202919607636519910301769),(1820,62644818736714642346419242762200752198),(1822,132506252386505),(1831,38386900045993434027507756),(1835,123709689569425),(1860,12618144951404268740681),(1867,14295834757),(1870,9076870068535266394247),(1884,118208171507848),(1885,31131795439656287464644612),(1889,1711437685778645052),(1892,886468435344661454830715985993),(1897,93091014622876103306788905),(1900,14093884496543895789647),(1904,732891937652797084356793671688),(1905,1139548161054703773),(1906,1711436585125765173),(1908,14093884498193834369118),(1909,38388007003775639510040632),(1910,13577312605488242360365),(1911,1010270297401734464000242696237),(1914,13909408043660213026893),(1919,887312491222302853),(1922,13208422760010325221414),(1954,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x198c1bd83191831 0x23d459488ed157a 0xdc22789a30093 0x1c3c1fd8eb915ce) (w 0x2b9a02dc0fd0056 0xadc09c8331006e 0xda424d8c190136 0x16e438583a101aa)) (q (w 0x4ac07e802b00b6 0x149c47684af0062 0x1ff465188f51652 0x4c2878ca510c2) (w 0xfec29583f1089e 0x23dc5878ced0a66 0x266c010804f0e1e 0x862488999134a))) (q (q (w 0x26a4018c78f0441 0x16e4cd80210a1e 0x30441af4083967a 0x63c3c780cf0cb2) (w 0x96c4ad408580e6 0x272c28b89c90a6e 0x24aa044c9410046 0x15ec2208451010a)) (q (w 0x272447b88a70112 0x20c4a0870f0a2e 0x16c034805b0042 0x16cc129867e8043) (w 0x163c54a816b0026 0x19ac4d18e210dea 0x1d8c68180d71342 0x34419a8b3900fe)))) (q (q (q (w 0x1cc0ac87c304d2 0x26943f080f1124e 0x56c4ab89a91e8a 0x23b451c88f90f6a) (w 0x2ca447b88a7161e 0x1404287870f11ea 0x842ba85790a1a 0x5ac3308e9c80b7)) (q (w 0xd9c58d8c190b1e 0x1244d183a10e16 0x23dc58784af006e 0xaa024c8f51652) (w 0x1a675c816f0296 0x21d440188610091 0x1434280850f1c42 0x35c33480168093))) (q (q (w 0x26940348ae70092 0x28e40ad89a91e8a 0x1c3c47a8b2911da 0x13c2bc805b0a1e) (w 0xc434a40178042 0x5e4cc80170043 0x2ca44768a390d2d 0x5c4cd403191ea)) (q (w 0x8400e40178922 0x31c41174017802e 0x5c24840219352 0xfc400984a0802f) (w 0xfec1c8805d0912 0xe1c28083c5079a 0x16bc2d6803306c2 0xd8c2808c2c8067))))) (q (q (q (q (w 0x34042e181ff079a 0x3bb431980330b12 0x9bc3318165051a 0x23b455e88ef14be) (w 0x23d459488f7161e 0x113c2c982e50e2e 0x269437a80171346 0x13c3868017039e)) (q (w 0xce28789a91332 0x268c4d08b1b1bb1 0x16e059883c8093 0xce00b80330091) (w 0x23b451c8b8b0519 0xea02ec8f51652 0x2a543fe828f0362 0x143402e86690c6e))) (q (q (w 0x14dc07880310a02 0x23b451c88f9100e 0xb9438b88f51652 0x1fc41f84031889e) (w 0xc400c403b834e 0xcc2dc80170656 0x75c37a804f02b6 0x201c47a8b29089e)) (q (w 0x1c5c47b8b0f11f2 0x2694654801705ca 0x108471040199332 0x27c58380130d7e) (w 0x113c50f89a11636 0x23bc4768a39009e 0x1c5c47b8b0f0032 0x100a009c01705ca)))) (q (q (q (w 0x168c28088af048e 0x143c0db836718e6 0x23bc50f801313d2 0x23dc58788ed1472) (w 0x13c00b82e50e2e 0x4e59e89990032 0x26a4638832b1525 0x66024850f0d1e)) (q (w 0x26a40108c7104c1 0x5c00c850f0d1e 0x1afc05b40138026 0x6676c866d0722) (w 0x4e24880131331 0x86168824305a5 0x326442d83750841 0x2dac76988cf036a))) (q (q (w 0xad47728307080a 0x242447c87b5045a 0x2c3c4768a3911de 0x140c289872911ee) (w 0xce0b585ae8063 0x125423b86d70a99 0x17618684528093 0x5b200fc01f06e9)) (q (w 0x40c0a588630212 0x15242a7871a80d3 0x20e33584fa80ff 0x13540b9807b15bd) (w 0x2263cc851a810b 0x25626a87991789 0x26e183830d1019 0x1c42d881d10cb9)))))) (q (q (q (q (q (w 0x43c03a407182e2 0x13dc037814480eb 0x2ba204fc6150432 0x4f40938ad50056) (w 0x2c4c0a9821a8153 0x77c0888210815b 0x2de19a82168167 0xce2c786fb0065)) (q (w 0x2c4c05681571751 0x6b436f80aa815b 0x199410140c98e0e 0x33e350869f0bea) (w 0x762068cb970689 0x68c0e281c702d6 0x5641348ba9064e 0x5b41938a2281a7))) (q (q (w 0x52c24988630956 0x35e27283ba81ab 0x2ec206dc02b0271 0xa7c61e40e18bd2) (w 0x3f6109833c81c7 0x2b840158bb90389 0x9441a2402b8202 0x13841ae835f0056)) (q (w 0x2763c2809c8057 0xdfc0d5884b00e1 0x152c72b407182e2 0x129a07fc5810b0e) (w 0x3aec769410183ca 0x10e2b980428207 0x1d72084c23f0fe5 0xaea086c6690a66)))) (q (q (q (w 0x7a087c28b1dc2 0x9b41d08b6b0c6a 0x143c42b88611022 0x3294651852b0a5e) (w 0x113c005851310f6 0xf1c10e401f8e52 0x21f2088c8f90f6a 0x44e1ca800b11a2)) (q (w 0x1fb4061863b1031 0xd2061c7eb10a2 0x215406183eb071e 0x320c16040c38fda) (w 0x149442b8c5f0252 0x5443a8827019e 0x91416b40158796 0x33e084800b0952))) (q (q (w 0x23e43da805b11a5 0x33a084c8ed1472 0xcc4d040cf8cc6 0x30452b40339346) (w 0x2fa2060c68b17d2 0x1a1208dc17b02fa 0x204c1db80838106 0x25a08fc00b043a)) (q (w 0x2fa42d28545056a 0x25e394800b1472 0x25c19b86470105 0x2d740528507093a) (w 0x20e00589090e52 0x20a402c84870d95 0xc1c04d82c90652 0x1ed412b811f0106))))) (q (q (q (q (w 0x2c3c4768a3911f2 0x14643948b5d11ee 0xf5c477808d1212 0x2fa202cc00b05ca) (w 0xa940878e4f0d16 0x28e447c880701ba 0x2d7447b8b0f11da 0xf5c47789090e52)) (q (w 0x2672041c00b05ca 0x1904761408d809e 0x4c4cd4097861a 0x13602689a88027) (w 0x2bfa052c58b0375 0xc4a01cc7290072 0x31340a0826b04ce 0x23b451c88f9100e))) (q (q (w 0x1ca400582e50e22 0xb94018871081bb 0x69a018c00b0bfa 0x1fb425c805f0236) (w 0x2c643d981610836 0x14bc70480310bba 0x289c00283bd0a2e 0x229c58788ed1472)) (q (w 0x2c2fe870f11ee 0xef40188810821f 0x1c3c4768a39000a 0x2a52018c00b0bfa) (w 0x8ec07a805f0166 0x2c2fe800705ca 0x6dc5b5821e8167 0x1c41380310166)))) (q (q (q (w 0x14172830b024a 0x242447c87b5100e 0x28e455e8a2711de 0x1c3c47b8b0f11da) (w 0xc61ca800b0bfa 0x1401a83d90301 0x2c3c4768abd144e 0xe54005870f11ee)) (q (w 0x17f4289881310ba 0x7845d840358016 0x144c28b80430036 0x14172821d16d6) (w 0x2c3c47c87b511da 0x2c2fe870f11ee 0x3814070401b872a 0x8ea021cabd1682))) (q (q (w 0x2940ed803900be 0xc2c09280070062 0x201c00282e50e52 0x23bc48488f90f6a) (w 0x23dc58788ed144e 0xe5400585fd0e1e 0xc629b81bc800b 0x174c02fcdf30e29)) (q (w 0x2ce30684a2814b 0x19bc0ef8f050eb9 0x1ed4067810881eb 0x198c47a8b2911f2) (w 0xf601e89ca819f 0x9c206fc0df0015 0x7044cd40498092 0x191c5c74109933a))))))) (q (q (q (q (q (q (w 0x3bd44848a3916ba 0x29c38888ef11da 0x1ca400586630bbe 0x36461088fc8237) (w 0x3043458ed90fa2 0x17cc06e809716d6 0x23e43da8729036e 0x28e44778909143e)) (q (w 0x25e005871311da 0x30612e86c316b9 0x1ed44038c7300a9 0x289c4778a1f11f2) (w 0x17cc0db871311da 0x4bc1a940558016 0x16c08140dd8296 0x26740f7899e80b7))) (q (q (w 0x32b2081c0770baa 0xe9c2e981c108aa 0x26bc08189d313be 0x244c2ea83b900ee) (w 0xd7a081c9a30016 0x1e64023835d03d6 0x13341af404782ba 0xf6c0ae879906ba)) (q (w 0x163c103800b0046 0x1fc073411f8e16 0x47c4d2407f840a 0x268c4ce8103133e) (w 0x273c03b80a48207 0x1a3c2ea890f0f52 0x72052c00b0bd6 0x1a3c052899d0132)))) (q (q (q (w 0x117200ec00b0206 0x1dc55c802500e2 0x27744e889e7101e 0x17dc2f589af003a) (w 0x7600581030d1e 0x1ec1af82270385 0x26a2038c15d0f32 0x5e402f40a5804a)) (q (w 0x2544d2405f80ee 0x17a081c99f133a 0x21470f405f8ba6 0x24f44cd8081091e) (w 0x23bc18480df1212 0x17c05289a10e1e 0x267426a8103003a 0x2c04689a30016))) (q (q (w 0x2a449e401d933e 0x2944cd851d00bf 0x267400e807f09aa 0x267a00ec99f1346) (w 0x13e44d2875900e2 0x1c6005801d095e 0x2a03fc7990b09 0x28fc07e4081921a)) (q (w 0x216270895700f6 0x2f6c57081a500c9 0xa403b817900f6 0x267c005808502ea) (w 0x444cd8071003a 0x196005801d133e 0x19dc23a80630cbd 0x2c4d589130f02))))) (q (q (q (q (w 0x18e040817709c2 0xf44d58785018d 0x23c449340718016 0xe0c015828702b2) (w 0x1c844cc841911de 0xfc3c28b0b013a 0x269402689ab1342 0xc257806300e2)) (q (w 0x44032803d09c2 0x4600e899f0016 0xae3c2825506bd 0xc01ec1a9008d) (w 0x267c00886fb0016 0x5d4014403f803a 0x267c0058085134a 0x74008807d007e))) (q (q (w 0xf637d803c807f 0x11e0d280530b9d 0x2f6c0d78da50065 0x11c57081150962) (w 0x26ac015870701fa 0x13842c7816b0b26 0x2c001803f007a 0x12bc008807d133e)) (q (w 0x13e40054011803a 0x268c00e84af0022 0x133c247859a8023 0xae0f489aa803b) (w 0x54c11c8bef12ad 0xce1a0835502ae 0x37f449380d104d1 0x16e400885311332)))) (q (q (q (w 0x33d447b8033114e 0xac4d58999134a 0x36a019c00b0216 0x324368819501aa) (w 0x1c1c08580ab032e 0x55c0d18349050a 0x2a8c09c403d8d06 0x37f4493807301a6)) (q (w 0x229c01e89570a62 0x26644d28cf511ee 0x16e400884af0692 0x2ea44d5810b0016) (w 0x444ae802b0066 0x35c4ae402b8b72 0x44015803380ee 0x2c00189a90b72))) (q (q (w 0x4ca015c00b011a 0x71c09c81a5073e 0x255c6fe892700e6 0x244c45381a91492) (w 0xcd45098be91236 0x14bc00584af06aa 0x5dc2dc80110056 0xf6085899902ba)) (q (w 0x10b414283510d75 0x68c240804b0872 0xf45d481930cf2 0x5740bb84af127a) (w 0x26940568028807b 0xf43cd800b127a 0xc3ac85710e1a 0x16e4008802b0016)))))) (q (q (q (q (q (w 0xcc2dc80110a2e 0xc4d485b90022 0x17a015c99d0016 0xac019c4cf0a2e) (w 0x26a201ec5b90022 0x123c0b98ae11ac2 0xae01e802b099e 0x18e4008403d9336)) (q (w 0x266a01ec03d0b72 0xf44ce403f8c72 0x32b45748490807b 0x26403b8179074e) (w 0xac01e801709b2 0xae00585b90022 0x5201ec1e912b9 0x113c05e8af50a26))) (q (q (w 0xe5401e89a50a06 0x242450f802b1346 0x2c3c4768abd11de 0x1c3c47a8b2911ee) (w 0x149c47340158016 0x138407e811d10fa 0x26ac4cc8015133e 0x126401589a30bca)) (q (w 0x56005804d0016 0x27401ec517133d 0x1dc06b89ab127a 0x2674005804d002a) (w 0x1fec1858818802b 0x19b40038147144e 0x1c3c342839511da 0x14bc4d185e51332)))) (q (q (q (w 0x212003c02b0016 0x3f408e89990246 0x1c008899f09c2 0x2c026800b002a) (w 0x2443908050800f 0x267c30f89a5010a 0x5406b895d0022 0x1dc1dc800b0006)) (q (w 0x2674005804d000e 0x13e439f86950007 0x2c02680030016 0x102003c0a90007) (w 0x266c24786f701ca 0x1dc003893d0a22 0x129a008c00309b2 0x5cc37b801595c2))) (q (q (w 0x4400b84cf091e 0x2572008c00b0006 0x26a400184d9000e 0xcc00b402b8022) (w 0xc00889a90056 0x147408440118016 0x1ec56980fc802f 0x444cf84d502e6)) (q (w 0x1c49e8bfd0006 0x444cf84d5014a 0x1bc2bb40038006 0x87402e8688800f) (w 0x2c00182e5196e 0x23b451c88f90f6a 0x26a419582488023 0x1c4432a80e90022))))) (q (q (q (q (w 0x12fc293800305ca 0x2c26c83a9025a 0xae17b813e8023 0xac02780111345) (w 0x4b4005806700fa 0x3a431e401189b2 0x1b0c2888021127a 0x3ba45c78d031336)) (q (w 0x2af447c87b501ea 0x4b425f8527001a 0x23b451c84d90752 0x2c00182e50e22) (w 0x2c257808d134a 0x267c03e80111346 0xcd458488d2801b 0x37bc4d48eeb00ba))) (q (q (w 0xf8435586af0d4e 0x3a40858cad0716 0x2447c87b50caa 0x149c2b68067006e) (w 0x13641d4812d097e 0x8c00182e50e22 0x2682008c00d0016 0x2dc41b080218fa2)) (q (w 0x10626c80338006 0x18cc4d48c710ce5 0x6dc06c85170b82 0xc17289a1127a) (w 0x1b3402080e90016 0x23bc50f87b51a42 0x24c01b88f9133e 0x2af451c80f5001a)))) (q (q (q (w 0xc172871111da 0xea409684bf0a4e 0x44015800b09b2 0x23b451c8abd01ea) (w 0x19c00182e50e22 0xea409684bf0a4e 0x234347800b09b2 0x464d1800b095e)) (q (w 0xd844d180210005 0x3400881d307ca 0x136438680670752 0xb9438888ef143e) (w 0x922006c00b0006 0x266c28789a91e8a 0x1f4248815b00fa 0x143c6f789a88023))) (q (q (w 0x8631980eb1336 0x266c37b8ae116e1 0x24f428b85111352 0x1f4406c83610042) (w 0x136400889a1036e 0xb9438888ef143e 0x20c2008c00b0006 0x3dc0778df11dde)) (q (w 0x23d45948511019e 0xc400182e50236 0x2af417680450cc6 0x14dc5c7872d030a) (w 0x8600588ed1472 0x2b8403e86f70065 0x46c4d480211336 0x444d2895701e2)))))))) (q (q (q (q (q (q (q (w 0x28e44778a1f09b2 0xc172871111da 0x2c257808d0016 0x364cf800d1346) (w 0x10ec05787cb0715 0x64465a80b90ada 0x1c2c26c8009025a 0x3bfc1f24009874e)) (q (w 0x1f0c49340118c12 0x41c00889a51a8e 0x14444d4893d1e8a 0x267c4cd85370a1e) (w 0x1c4447b88a712ae 0x3a5c1d3800305ca 0x240038da7001e 0x2c01184d9001a))) (q (q (w 0x3600584af011a 0x46c4d140118c3e 0x26a400889a512ae 0x94001800b05ca) (w 0x2c257808d001a 0x268458588988043 0x29400880cd020a 0x1c444778a1f09b2)) (q (w 0x2c00182e50046 0x3401085d31be6 0x2c00185a1001b 0xf941bf89a08023) (w 0xe9c004800f000e 0x136401180111b4e 0xc00685f30baa 0x11d412540078016)))) (q (q (q (w 0x17e44d280070f32 0x1e0058003001a 0x26003806b0cb5 0x12fc0f183d10b7d) (w 0x1b3436c855d005e 0x27c30a81b307f2 0x136400580230006 0x36003806b0256)) (q (w 0x14444cd888703f9 0x1ac26c8009127a 0x25c4d44009800e 0x268c3e883610012) (w 0x1a3c00381751342 0x1c444778a1f001a 0x267c001800b05ca 0x8d404781168013))) (q (q (w 0x32c36f8093039a 0xfe432b83790eaa 0xc195824d1852 0x1c035812b09b2) (w 0x1bdc05940118dea 0xee4001848f0122 0x44248402189b2 0x1c444778a1f0042)) (q (w 0x46005800305ca 0x144450780f900b5 0x1f442c5823d06de 0x844cd80111342) (w 0x287c47c87b51352 0x23b451c8abd11de 0xb9438888f51652 0x2694331800b0006))))) (q (q (q (q (w 0x107c06e800e8023 0x24f4293824d14e6 0x267c00885171dd2 0x136400489a51346) (w 0x23b451c80070256 0x2c00182e50e22 0x2600584af011a 0x144449e8ee30d29)) (q (w 0x286c205899f1336 0x32440d980930da6 0x1c2c6d383a714ca 0x1c09584d90012) (w 0x462a980488013 0x4449e80170149 0x1364257800906e2 0x374a004c0070256))) (q (q (w 0xc2fc89a5001a 0x286c53e400d8016 0x1c2c6d383a70366 0x1c26c85d5001a) (w 0x3a40c140078012 0x1bdc49e80f3094e 0xc172848f1afa 0x4c00540098016)) (q (w 0x133c004400d800e 0x14dc07880f5001a 0x2944d4899f0032 0x28e455e88f90f6a) (w 0xc172871111da 0x266400580231356 0x264ab89a3000e 0x23e440381db0d11)))) (q (q (q (w 0x28e465b89a301e2 0x24244ab853711da 0xc172871111de 0x2c01189ab0012) (w 0x4402b81428023 0x2428b893d0216 0x44044899e8023 0x26ac004811b134a)) (q (w 0x2c00182e50046 0x267a008c9a312ae 0x42009c00d012a 0x46c4d28013099e) (w 0xc17289570012 0x268c00580231356 0x4ec0af8b708013 0xa4449380ed15c2))) (q (q (w 0x26943318165050e 0x346be86f704b6 0x2c3c05289a9133e 0x1c4447a8b2911ee) (w 0x8c4d5800305ca 0x268c00389990016 0x129a008c0090256 0x24f408586310d9a)) (q (w 0x2409580070a2e 0x269200bc48f0022 0x85c3cc8335014e 0x5c4cf85530b02) (w 0x26ac003800305ca 0x4ac4d1800b0046 0x16da00bc0110012 0x267c4d28553016e)))))) (q (q (q (q (q (w 0x4400b800d0026 0x1c444768a39000e 0x8c4d5800305ca 0x2409589a30016) (w 0x133c006899e8013 0x4ea004c00909aa 0x1764570801d042a 0x1e2008c4cf091e)) (q (w 0x3e043800f00d2 0x5200bc3ad05f5 0x133c24786f70bb2 0x2944d4899f001a) (w 0x33dc56a40158012 0x24f4493810b0022 0x145c29b8dfd099e 0x23dc4538571001a))) (q (q (w 0x2400182e50e22 0x266400580231356 0x464ab8015000e 0x39a009c0890025) (w 0x2b8403a84b1049e 0x4842ec84671342 0xb9438888ef091e 0x54004800b0006)) (q (w 0x6600989a509aa 0x269400c80591335 0x255c008899f0026 0x26ac00485b90006) (w 0x1c4cc800b0046 0x3c09d4011802a 0x118c00b85d90216 0x145c267848f127a)))) (q (q (q (w 0x1c2c0018007001a 0x4409580150012 0x341ed899e801b 0x1c0f980090022) (w 0x1fa003c00b0006 0x1c026400989c2 0x31407d400d8016 0xb5c36482b706d6)) (q (w 0x23bc0db8ed3115e 0x289c47c87b5100e 0xc172871111da 0x42c258400f8016) (w 0x82c28180ba8023 0xb94002810f0072 0x23e43da88070006 0xef451388ef1212))) (q (q (w 0x4e00588ed1472 0x29d402a87450269 0x144c0098091002b 0xb9438888ef133e) (w 0x267424c800b0006 0x3a22009c00d000e 0x2034338825d0d92 0x201c002800111aa)) (q (w 0x180451388f90f6a 0x28e45098337196e 0xc172871111da 0x38f44cc40058016) (w 0x242938957000a 0x3400987990482 0x164d28007133a 0x6c364825d0069))))) (q (q (q (q (w 0x7d450180e104d6 0x289c47c87b51d92 0xb9438888ed157a 0x267c4ce800d0006) (w 0x22c4d180910016 0x1f400289ab000e 0x972004c9a51342 0x198401a8e350d8e)) (q (w 0x44c3b781df0036 0x149c29883410086 0x1f404589a30012 0x23e43da89a10122) (w 0xb9438888ed157a 0x1e0c4ce800d0006 0x267c4d280051356 0x23ba004c0070016))) (q (q (w 0xc1728711002a 0x2c4ce800d0932 0x2c2009c009000e 0x269400289ab0f06) (w 0x14c46fe803d055e 0xb9438888f7114e 0x267c4ce800d0006 0x5600980070016)) (q (w 0xc0c390810b01c5 0x5c28b800e802f 0x24009801512ae 0x3439f8499133e) (w 0x26ac4d28007133a 0x13842324009800a 0x144d587830012 0x443a4005934a)))) (q (q (q (w 0x144c71c8395071e 0x24437d844f0a06 0x289c47c88071342 0xc172871111da) (w 0x267c298800b000a 0x3401e893d0216 0x26a004c007133a 0x20b40c68a750002)) (q (w 0x14c400481fb0fbe 0x23bc50f88f9100e 0x23d459488ed144e 0x126400182e50e22) (w 0x267c002899d001a 0x7a000c0070016 0x2d408685130076 0x28e43948517077a))) (q (q (w 0x1ed40608b0f11da 0x140c477890911f2 0xc172871111ee 0x2f440c40098016) (w 0x145c0d387ed0186 0xc172887b0a26 0x23d45948b0f11da 0x2c47b8503089e)) (q (w 0x7e438e8a3e801f 0x257400640118022 0x5341aa4013933e 0x42c65c83f90146) (w 0x4dc05f40158232 0x2840ce819f02d2 0x4c00880151752 0x26ac1a0800f0a4e))))))) (q (q (q (q (w 0x1bec0ea89270012 0x23e440389a10122 0x23d459488f7161e 0xc172870d0e22) (w 0x144ce800d0932 0x255c003800b133e 0x281454a40018002 0xd943a180610d8a)) (q (w 0x2dac53a85030b3e 0x20b431a818d03ba 0x267c00081b703f6 0x23b45138a1f100e) (w 0x267424c88f51652 0x23e43da80050182 0x1c444778909001a 0x2c00182e5000e))) (q (q (w 0xb407f89aa8003 0x1c4ce800b0052 0x58c080400989c2 0x87408880e90702) (w 0x1ed4005800305ca 0x3e37d84e111f2 0x1e146d182231cad 0x5d400780831356)) (q (w 0x1bec0ea89270012 0x4844d0809100fa 0x2674002800109c2 0x201c4778499001a) (w 0x2ca447b8b0f11f2 0x1c386871111ea 0x1b4005800305ca 0x242000c0070016)))) (q (w 0x2c00085f30bfa 0x1c4ce40018006 0xc000803e8007 0x2c000800709f2) (w 0x4e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h44 h46 h58 h59 h64 h80 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2570541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z4167,Z997,Z997⟩,(R u46 (R u37 Z1910 37) 46),Z2675⟩,⟨⟨(R Z272 u5 5),Z3690,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),Z2063,Z2849⟩,⟨⟨(R u76 Z489 76),Z3870,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1496,(R u46 Z2330 46),(R u121 Z3026 121)⟩,⟨⟨Z736,Z4032,Z736,Z736⟩,Z1755,(R (R Z2484 u80 80) u110 110),Z3298⟩⟩,⟨⟨⟨Z61,Z3550,Z61,Z61⟩,(R Z1037 u92 92),(R u37 Z1970 37),Z2691⟩,⟨⟨Z334,Z3752,Z334,Z334⟩,(R u96 Z1219 96),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z530,Z3897,Z530,Z530⟩,(R u96 Z1537 96),(R u46 Z2351 46),(R Z3102 u92 92)⟩,⟨⟨Z781,(R (R Z4057 u27 27) u91 91),Z781,Z781⟩,(R Z1791 u33 33),(R Z2565 u58 58),Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3604,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2011,Z2771⟩,⟨⟨Z374,Z3784,Z374,Z374⟩,(R u121 Z1280 121),Z2219,(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z3950,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R (R Z1578 u27 27) u32 32),Z2400,(R u46 Z3166 46)⟩,⟨⟨(R Z908 u17 17),Z4116,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1825,(R Z2615 u59 59),Z3375⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3645,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1131 21),Z2043,Z2806⟩,⟨⟨(R u65 Z440 65),Z3828,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1338 u92 92),(R u76 Z2262 76),(R u121 Z2940 121)⟩,⟨⟨(R u46 Z687 46),Z3973,(R u46 Z687 46),(R u46 Z687 46)⟩,Z1712,Z2425,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z946,Z4138,Z946,Z946⟩,Z1866,Z2653,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1007,(R u101 Z1932 101),Z2679⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,Z1188,(R u57 Z2074 57),(R Z2855 u117 117)⟩,⟨⟨(R u76 Z497 76),Z3874,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1510,(R u46 Z2336 46),(R u121 Z3037 121)⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,(R Z1761 u97 97),Z2488,Z3302⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u37 Z1974 37),Z2695⟩,⟨⟨Z344,Z3763,Z344,Z344⟩,(R u96 Z1225 96),Z2167,Z2900⟩,⟨⟨(R u76 Z543 76),Z3906,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1541 96),Z2383,(R u57 Z3106 57)⟩,⟨⟨(R (R Z800 u12 12) u32 32),(R (R Z4063 u27 27) u91 91),(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1800,Z2583,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3610,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1102,Z2022,(R Z2778 u53 53)⟩,⟨⟨Z379,Z3810,Z379,Z379⟩,Z1294,Z2250,(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z3954,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1588 96),Z2409,Z3188⟩,⟨⟨Z924,Z4122,Z924,Z924⟩,(R Z1842 u44 44),Z2641,Z3390⟩⟩,⟨⟨⟨Z177,Z3653,Z177,Z177⟩,(R u21 Z1141 21),Z2047,Z2814⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,(R u21 Z1449 21),Z2266,(R u121 Z2944 121)⟩,⟨⟨Z705,Z3979,Z705,Z705⟩,Z1727,Z2429,Z3258⟩,⟨⟨Z969,Z4144,Z969,Z969⟩,Z1870,Z2657,Z3467⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,Z1014,(R u101 Z1938 101),Z2683⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,(R u121 Z2096 121),Z2862⟩,⟨⟨(R u76 Z501 76),Z3880,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1520,(R u46 Z2342 46),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z764,Z4046,Z764,Z764⟩,Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1987 101),Z2699⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,Z1231,Z2185,Z2905⟩,⟨⟨Z556,Z3915,Z556,Z556⟩,Z1546,Z2389,(R u57 Z3124 57)⟩,⟨⟨Z894,Z4105,Z894,Z894⟩,Z1811,Z2590,Z3330⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2029,Z2793⟩,⟨⟨(R Z405 u80 80),Z3817,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1311 u58 58),Z2254,(R u121 Z2932 121)⟩,⟨⟨Z650,Z3960,Z650,Z650⟩,(R u96 Z1636 96),Z2414,(R Z3207 u110 110)⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,Z1848,Z2645,Z3417⟩⟩,⟨⟨⟨Z183,Z3661,Z183,Z183⟩,(R u85 Z1156 85),Z2051,(R Z2829 u53 53)⟩,⟨⟨Z476,Z3860,Z476,Z476⟩,(R u21 Z1458 21),Z2270,(R u121 Z2975 121)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4022,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R Z1734 u33 33),Z2435,Z3262⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z4150,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2661,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3543,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1027,(R u37 Z1959 37),Z2687⟩,⟨⟨(R Z323 u5 5),Z3724,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,Z2117,(R Z2880 u64 64)⟩,⟨⟨Z505,Z3884,Z505,Z505⟩,(R u96 Z1529 96),(R u46 Z2346 46),Z3095⟩,⟨⟨(R Z772 u80 80),(R (R Z4053 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1775,Z2551,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z2766⟩,⟨⟨Z364,Z3778,Z364,Z364⟩,(R u57 Z1254 57),(R (R Z2195 u44 44) u59 59),Z2909⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3943,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1573,Z2394,(R u121 Z3138 121)⟩,⟨⟨Z899,Z4111,Z899,Z899⟩,Z1818,Z2594,Z3351⟩⟩,⟨⟨⟨Z151,Z3637,Z151,Z151⟩,(R u85 Z1111 85),Z2033,Z2797⟩,⟨⟨(R u1 Z414 1),Z3824,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1332,(R u76 Z2258 76),(R u121 Z2936 121)⟩,⟨⟨(R Z670 u69 69),Z3969,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2418,Z3211⟩,⟨⟨(R Z934 u81 81),Z4132,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1858,Z2649,Z3425⟩⟩,⟨⟨⟨Z190,Z3668,Z190,Z190⟩,(R u85 Z1166 85),Z2057,Z2839⟩,⟨⟨(R Z480 u12 12),Z3864,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1475 85),(R u46 (R u37 Z2285 37) 46),(R u121 Z2979 121)⟩,⟨⟨Z729,Z4026,Z729,Z729⟩,Z1750,(R u46 Z2450 46),Z3293⟩,⟨⟨Z991,Z4163,Z991,Z991⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2665,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1000,(R u37 Z1911 37),Z2676⟩,⟨⟨Z284,Z3696,Z284,Z284⟩,(R u85 Z1171 85),Z2064,Z2850⟩,⟨⟨Z492,Z3871,Z492,Z492⟩,Z1500,(R u46 Z2332 46),(R u121 Z3027 121)⟩,⟨⟨Z741,Z4033,Z741,Z741⟩,Z1756,(R (R Z2485 u80 80) u110 110),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u37 Z1971 37),Z2692⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,Z1221,(R Z2164 u110 110),Z2892⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z3900,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u96 Z1538 96),(R u46 Z2353 46),(R Z3103 u92 92)⟩,⟨⟨Z786,(R (R Z4058 u27 27) u91 91),Z786,Z786⟩,Z1796,(R Z2567 u58 58),Z3321⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3606,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),Z2016,(R Z2774 u53 53)⟩,⟨⟨Z375,Z3786,Z375,Z375⟩,(R (R Z1282 u81 81) u91 91),Z2220,(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3951,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,(R u96 Z1582 96),Z2401,(R u46 Z3168 46)⟩,⟨⟨Z920,Z4117,Z920,Z920⟩,Z1831,(R Z2616 u59 59),Z3376⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3649,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1132 21),Z2044,Z2811⟩,⟨⟨(R u65 Z443 65),Z3829,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1340 u92 92),Z2263,(R u121 Z2941 121)⟩,⟨⟨(R u46 Z690 46),Z3974,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1723,Z2426,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z4139,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,Z1867,Z2654,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1011,(R u101 Z1934 101),Z2680⟩,⟨⟨Z290,Z3713,Z290,Z290⟩,Z1189,(R u57 Z2076 57),(R Z2856 u117 117)⟩,⟨⟨(R u76 Z498 76),Z3875,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1517,(R u46 Z2339 46),(R u121 Z3039 121)⟩,⟨⟨Z761,Z4041,Z761,Z761⟩,(R Z1763 u97 97),(R u57 Z2490 57),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),Z1983,Z2696⟩,⟨⟨Z346,Z3765,Z346,Z346⟩,(R u96 Z1226 96),(R Z2168 u110 110),Z2902⟩,⟨⟨(R u76 Z545 76),Z3907,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1542 96),Z2385,(R u57 Z3112 57)⟩,⟨⟨(R (R Z802 u12 12) u32 32),(R (R Z4064 u27 27) u91 91),(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1801,Z2586,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3611,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2023,Z2790⟩,⟨⟨(R Z400 u80 80),Z3811,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1296,Z2251,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z645,Z3957,Z645,Z645⟩,(R u96 Z1589 96),Z2411,Z3193⟩,⟨⟨Z925,Z4123,Z925,Z925⟩,(R Z1843 u44 44),Z2642,Z3399⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3654,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1142 21),Z2048,Z2815⟩,⟨⟨Z465,Z3854,Z465,Z465⟩,(R u21 Z1452 21),(R u76 Z2267 76),(R u121 Z2945 121)⟩,⟨⟨(R Z718 u80 80),Z3980,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1728,Z2430,Z3259⟩,⟨⟨Z972,Z4145,Z972,Z972⟩,(R u37 Z1873 37),Z2658,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1015,(R u101 Z1941 101),Z2684⟩,⟨⟨(R Z298 u69 69),Z3719,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1203 u32 32),(R u121 Z2100 121),Z2869⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,(R Z1521 u32 32),(R u46 Z2343 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z766,Z4047,Z766,Z766⟩,Z1772,Z2541,Z3307⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3587,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),Z2753⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z2906⟩,⟨⟨(R Z564 u91 91),Z3916,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1551,Z2390,(R Z3129 u53 53)⟩,⟨⟨Z896,Z4106,Z896,Z896⟩,(R Z1813 u97 97),Z2591,Z3338⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2030,Z2794⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,(R Z1312 u58 58),Z2255,(R u121 Z2933 121)⟩,⟨⟨Z656,Z3963,Z656,Z656⟩,(R u96 Z1647 96),Z2415,(R Z3208 u110 110)⟩,⟨⟨Z929,Z4129,Z929,Z929⟩,Z1850,Z2646,Z3418⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3663,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1157 85),Z2052,(R Z2830 u53 53)⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,(R u21 Z1462 21),Z2276,(R u121 Z2976 121)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4023,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,(R Z1735 u33 33),(R u46 Z2437 46),Z3263⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z4151,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u101 Z1889 101),Z2662,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1031,(R u37 Z1960 37),Z2688⟩,⟨⟨(R Z326 u5 5),Z3742,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1215,(R u46 Z2122 46),(R Z2881 u64 64)⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,(R u96 Z1530 96),(R u46 Z2347 46),Z3099⟩,⟨⟨(R Z773 u80 80),(R (R Z4054 u27 27) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1782,Z2560,Z3311⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u101 Z1998 101),Z2767⟩,⟨⟨Z370,Z3780,Z370,Z370⟩,(R (R Z1256 u17 17) u27 27),(R Z2196 u59 59),Z2910⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3944,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R (R Z1574 u27 27) u32 32),Z2395,(R u121 Z3143 121)⟩,⟨⟨Z901,Z4112,Z901,Z901⟩,Z1819,Z2606,Z3352⟩⟩,⟨⟨⟨Z154,Z3639,Z154,Z154⟩,(R u85 Z1112 85),Z2034,(R Z2802 u117 117)⟩,⟨⟨(R u1 Z417 1),Z3825,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1335 u92 92),(R u76 Z2259 76),(R u121 Z2937 121)⟩,⟨⟨Z671,Z3970,Z671,Z671⟩,(R u96 (R Z1656 u80 80) 96),Z2420,Z3225⟩,⟨⟨Z936,Z4133,Z936,Z936⟩,Z1859,Z2650,Z3427⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,(R u85 Z1167 85),Z2058,Z2840⟩,⟨⟨(R Z481 u12 12),Z3865,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R u121 Z2980 121)⟩,⟨⟨Z730,Z4027,Z730,Z730⟩,Z1752,(R (R Z2460 u44 44) u64 64),(R u96 Z3294 96)⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,Z1905,Z2666,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u46 (R u37 Z1913 37) 46),Z2677⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,Z1180,(R u57 Z2067 57),(R Z2853 u117 117)⟩,⟨⟨Z495,Z3872,Z495,Z495⟩,Z1506,(R u46 Z2333 46),(R u121 Z3028 121)⟩,⟨⟨Z745,(R (R Z4034 u27 27) u91 91),Z745,Z745⟩,Z1758,(R Z2486 u80 80),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),(R u37 Z1972 37),Z2693⟩,⟨⟨Z336,Z3758,Z336,Z336⟩,(R u96 Z1222 96),(R Z2165 u110 110),Z2894⟩,⟨⟨(R u76 Z539 76),Z3901,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1539 96),(R u46 Z2354 46),(R Z3104 u92 92)⟩,⟨⟨Z792,(R (R Z4061 u27 27) u91 91),Z792,Z792⟩,Z1798,Z2579,Z3322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3608,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z2017,(R Z2776 u53 53)⟩,⟨⟨Z376,Z3787,Z376,Z376⟩,Z1288,Z2221,(R u57 Z2926 57)⟩,⟨⟨Z634,Z3952,Z634,Z634⟩,(R u96 Z1583 96),Z2402,(R u46 Z3178 46)⟩,⟨⟨Z922,Z4120,Z922,Z922⟩,(R Z1839 u44 44),(R Z2618 u59 59),Z3384⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3651,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),Z2045,Z2812⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1409,(R u76 Z2264 76),(R u121 Z2942 121)⟩,⟨⟨Z692,Z3977,Z692,Z692⟩,Z1724,Z2427,Z3246⟩,⟨⟨(R (R Z962 u17 17) u27 27),Z4140,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,Z1868,Z2655,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1012,(R u101 Z1935 101),Z2681⟩,⟨⟨Z291,Z3715,Z291,Z291⟩,Z1194,(R u57 Z2080 57),(R Z2858 u117 117)⟩,⟨⟨(R u76 Z499 76),Z3876,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1518,(R u46 Z2340 46),Z3052⟩,⟨⟨Z762,Z4042,Z762,Z762⟩,Z1765,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1046 21),(R u101 Z1985 101),Z2697⟩,⟨⟨(R Z349 u69 69),Z3767,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1227,(R Z2169 u110 110),Z2903⟩,⟨⟨(R u76 Z547 76),Z3909,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1544,Z2387,(R u57 Z3117 57)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4103,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1808,Z2588,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3612,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),Z2025,Z2791⟩,⟨⟨(R Z403 u80 80),Z3813,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1305,Z2252,(R u121 Z2930 121)⟩,⟨⟨Z647,Z3958,Z647,Z647⟩,Z1599,Z2412,(R Z3205 u110 110)⟩,⟨⟨Z926,Z4124,Z926,Z926⟩,(R Z1844 u44 44),Z2643,Z3412⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3656,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1144 21),Z2049,Z2823⟩,⟨⟨Z466,Z3858,Z466,Z466⟩,(R u21 Z1455 21),(R u76 Z2268 76),(R u121 Z2973 121)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4017,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z1729,Z2432,Z3260⟩,⟨⟨Z981,Z4146,Z981,Z981⟩,(R u37 Z1875 37),Z2659,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R Z1957 u110 110),Z2685⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,(R Z1206 u32 32),(R u121 Z2102 121),Z2872⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,(R Z1524 u32 32),(R u46 Z2344 46),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z768,Z4048,Z768,Z768⟩,Z1773,Z2547,(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,(R u85 Z1062 85),(R u101 Z1995 101),Z2764⟩,⟨⟨Z360,Z3775,Z360,Z360⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z2907⟩,⟨⟨(R u76 Z593 76),Z3917,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1553,Z2391,(R u121 Z3132 121)⟩,⟨⟨Z897,Z4107,Z897,Z897⟩,(R Z1814 u97 97),Z2592,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2031,Z2795⟩,⟨⟨(R u1 Z408 1),Z3821,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),(R u76 Z2256 76),(R u121 Z2934 121)⟩,⟨⟨Z657,Z3964,Z657,Z657⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2416,(R Z3209 u110 110)⟩,⟨⟨(R Z930 u81 81),Z4130,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1853,Z2647,Z3420⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3665,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1158 85),Z2054,(R Z2832 u53 53)⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,(R u21 Z1467 21),(R u46 (R u37 Z2278 37) 46),(R u121 Z2977 121)⟩,⟨⟨Z724,Z4024,Z724,Z724⟩,(R Z1737 u33 33),(R u46 Z2439 46),Z3291⟩,⟨⟨Z989,Z4152,Z989,Z989⟩,(R u101 Z1891 101),Z2663,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1034,(R u37 Z1961 37),Z2689⟩,⟨⟨Z331,Z3746,Z331,Z331⟩,(R u96 Z1216 96),(R u46 Z2124 46),Z2882⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,Z1533,(R u46 Z2348 46),(R Z3100 u92 92)⟩,⟨⟨(R Z774 u80 80),(R (R Z4055 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1785,(R Z2562 u58 58),Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z2768⟩,⟨⟨Z371,Z3782,Z371,Z371⟩,(R u121 Z1268 121),Z2217,Z2911⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R Z3945 u27 27) u91 91),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,(R (R Z1575 u27 27) u32 32),Z2398,(R u121 Z3144 121)⟩,⟨⟨Z903,Z4113,Z903,Z903⟩,Z1821,Z2610,Z3359⟩⟩,⟨⟨⟨Z157,Z3641,Z157,Z157⟩,Z1129,Z2035,(R Z2803 u117 117)⟩,⟨⟨(R u1 Z420 1),Z3826,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1336 u92 92),Z2260,(R u121 Z2938 121)⟩,⟨⟨(R u46 Z684 46),Z3971,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2421,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z942,Z4134,Z942,Z942⟩,Z1864,Z2651,Z3428⟩⟩,⟨⟨⟨Z264,Z3680,Z264,Z264⟩,(R u85 Z1168 85),Z2060,Z2841⟩,⟨⟨(R u76 Z486 76),Z3866,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R u121 Z2981 121)⟩,⟨⟨Z731,Z4030,Z731,Z731⟩,Z1753,Z2467,Z3296⟩,⟨⟨Z994,Z4165,Z994,Z994⟩,(R u37 Z1906 37),Z2667,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3515,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1003,(R u46 (R u37 Z1914 37) 46),Z2678⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,Z1182,(R u57 Z2070 57),(R Z2854 u117 117)⟩,⟨⟨(R u76 Z496 76),Z3873,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1507,(R u46 Z2335 46),(R u121 Z3036 121)⟩,⟨⟨Z748,Z4038,Z748,Z748⟩,(R Z1760 u97 97),(R (R Z2487 u80 80) u110 110),Z3301⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u37 Z1973 37),Z2694⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,(R u96 Z1223 96),(R Z2166 u110 110),Z2897⟩,⟨⟨(R u76 Z542 76),(R (R Z3902 u27 27) u91 91),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1540 96),Z2382,Z3105⟩,⟨⟨(R (R Z798 u12 12) u32 32),(R (R Z4062 u27 27) u91 91),(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1799,Z2580,Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3609,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z2019,(R Z2777 u53 53)⟩,⟨⟨Z377,Z3789,Z377,Z377⟩,Z1293,Z2222,(R u57 Z2927 57)⟩,⟨⟨(R Z640 u5 5),Z3953,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1587 96),Z2406,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z923,Z4121,Z923,Z923⟩,Z1841,(R Z2619 u59 59),Z3385⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3652,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1140 21),Z2046,Z2813⟩,⟨⟨(R u65 Z449 65),Z3833,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1415 u12 12) u27 27) u32 32),(R u76 Z2265 76),(R u121 Z2943 121)⟩,⟨⟨Z702,Z3978,Z702,Z702⟩,Z1726,Z2428,Z3247⟩,⟨⟨Z968,Z4141,Z968,Z968⟩,Z1869,Z2656,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3522,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1013,(R u101 Z1937 101),Z2682⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,Z1195,(R u121 Z2093 121),Z2859⟩,⟨⟨(R u76 Z500 76),Z3879,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1519,(R u46 Z2341 46),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z763,Z4043,Z763,Z763⟩,Z1770,(R u121 Z2516 121),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),(R u101 Z1986 101),Z2698⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,(R u96 Z1228 96),Z2170,Z2904⟩,⟨⟨Z551,Z3914,Z551,Z551⟩,Z1545,Z2388,(R u57 Z3118 57)⟩,⟨⟨Z883,Z4104,Z883,Z883⟩,Z1809,Z2589,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z2028,Z2792⟩,⟨⟨(R Z404 u80 80),Z3816,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1310 u58 58),(R u76 Z2253 76),(R u121 Z2931 121)⟩,⟨⟨Z648,Z3959,Z648,Z648⟩,(R Z1605 u91 91),Z2413,Z3206⟩,⟨⟨Z927,Z4125,Z927,Z927⟩,Z1847,Z2644,Z3415⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3658,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1154,Z2050,Z2824⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R u21 Z1456 21),(R u76 Z2269 76),(R u121 Z2974 121)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z4018 u27 27) u91 91),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,Z1732,Z2434,Z3261⟩,⟨⟨(R (R Z983 u81 81) u91 91),Z4147,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R u37 Z1879 37),Z2660,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3534,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1018,Z1958,Z2686⟩,⟨⟨Z308,Z3722,Z308,Z308⟩,(R u96 Z1213 96),(R u121 Z2106 121),Z2875⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,(R u96 Z1527 96),(R u46 Z2345 46),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z771 u80 80),Z4049,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1774,Z2548,(R u96 Z3309 96)⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z2765⟩,⟨⟨Z363,Z3776,Z363,Z363⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z2908⟩,⟨⟨(R u76 Z600 76),Z3940,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1569,Z2392,(R u121 Z3137 121)⟩,⟨⟨Z898,Z4110,Z898,Z898⟩,(R Z1817 u97 97),Z2593,Z3341⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,(R u85 Z1110 85),Z2032,Z2796⟩,⟨⟨(R u1 Z411 1),Z3823,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1314 u58 58),Z2257,(R u121 Z2935 121)⟩,⟨⟨(R Z669 u69 69),(R (R Z3965 u27 27) u91 91),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 (R Z1654 u92 92) 96),Z2417,(R Z3210 u110 110)⟩,⟨⟨(R Z932 u81 81),Z4131,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1854,Z2648,Z3424⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3666,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1159 85),Z2055,Z2837⟩,⟨⟨Z479,Z3863,Z479,Z479⟩,Z1470,(R u46 (R u37 Z2284 37) 46),(R u121 Z2978 121)⟩,⟨⟨Z725,Z4025,Z725,Z725⟩,Z1749,Z2444,Z3292⟩,⟨⟨Z990,Z4162,Z990,Z990⟩,(R u101 Z1895 101),Z2664,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),(R u37 Z1969 37),Z2690⟩,⟨⟨Z332,Z3749,Z332,Z332⟩,(R u96 Z1217 96),(R u46 Z2135 46),(R Z2884 u64 64)⟩,⟨⟨Z525,Z3896,Z525,Z525⟩,Z1536,(R u46 Z2349 46),(R Z3101 u92 92)⟩,⟨⟨(R Z775 u80 80),(R (R Z4056 u27 27) u91 91),(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1788 u33 33),(R Z2563 u58 58),Z3318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1078 21),Z2009,Z2769⟩,⟨⟨Z373,Z3783,Z373,Z373⟩,(R u121 Z1271 121),Z2218,(R u57 Z2923 57)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3949,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R (R Z1576 u27 27) u32 32),Z2399,Z3158⟩,⟨⟨(R Z906 u17 17),Z4115,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1822,Z2613,Z3372⟩⟩,⟨⟨⟨Z160,Z3644,Z160,Z160⟩,(R u21 Z1130 21),Z2042,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1337 u92 92),Z2261,(R u121 Z2939 121)⟩,⟨⟨(R u46 Z686 46),Z3972,(R u46 Z686 46),(R u46 Z686 46)⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2424,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z943,Z4137,Z943,Z943⟩,Z1865,Z2652,Z3430⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),Z2062,Z2842⟩,⟨⟨(R u76 Z488 76),Z3868,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1488 85),(R Z2325 u110 110),(R u121 Z2982 121)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1754,(R (R Z2483 u80 80) u110 110),(R u96 Z3297 96)⟩,⟨⟨Z995,Z4166,Z995,Z995⟩,(R u46 (R u37 Z1907 37) 46),Z2674,Z3503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
