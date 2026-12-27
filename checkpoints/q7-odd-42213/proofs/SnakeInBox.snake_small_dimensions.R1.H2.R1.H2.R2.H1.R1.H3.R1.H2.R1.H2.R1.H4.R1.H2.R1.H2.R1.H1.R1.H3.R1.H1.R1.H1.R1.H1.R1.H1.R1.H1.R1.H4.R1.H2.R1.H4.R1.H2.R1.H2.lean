import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s2727046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080382004) (lf 57349) (lf 57349)) (lf 483373) (lf 745539) (lf 9224480056518695862450)) (node (node (lf 112710479093893) (lf 1925240) (lf 112710479093893) (lf 112710479093893)) (lf 12953460909) (lf 1728659) (lf 9445881521099734106302)) (node (lf 1237139) (lf 12550824091) (lf 15504023779) (lf 3211583)) (node (lf 55528088969221) (lf 1581121) (lf 15906676909) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 12885884992) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 5436448781) (lf 2023655)) (node (lf 360314359609655304) (lf 1482805) (lf 6241869907) (lf 3293443)) (node (lf 1286173) (lf 33538661785629) (lf 1892455) (lf 3244363)) (node (lf 1026919682631073957) (lf 141300197695665) (lf 16040714415) (lf 16912449560))) (node (node (node (lf 4764803079) (lf 1597560) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 6375989319) (lf 68727732019261)) (node (lf 3422724115) (lf 9002857884217955877012) (lf 68725987057693) (lf 3211543)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 1908841) (lf 3211615)) (node (lf 15503581351) (lf 1859779) (lf 17248886961) (lf 139648446742556))) (node (node (node (lf 22541666164743) (lf 1925216) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622097) (lf 1712209) (lf 9445872513900345131196)) (node (lf 29138736029701) (lf 12953526453) (lf 69825498701903) (lf 3195179)) (node (lf 999903581619536014) (lf 1432213954964701230) (lf 893035) (lf 3219847)) (node (lf 101716705222823) (lf 15503843527) (lf 549502932790951986) (lf 105564391079976)))) (node (node (node (node (lf 286727) (lf 15772057652) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 1794253) (lf 8121131061)) (node (node (lf 9731956871) (lf 17047576702) (lf 9731956871) (lf 9731956871)) (lf 12953460881) (lf 1810629) (lf 9408965512754617893054)) (node (lf 1677901844) (lf 35738222026805) (lf 4280131071041755430980) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 4362584124) (lf 139104127590573) (lf 11274616856))) (node (node (node (lf 4630683653) (lf 1597526) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 6241755149) (lf 8389615675)) (node (lf 97317584773263) (lf 270245118056103956) (lf 4501428942933745877018) (lf 3178761)) (node (lf 103914386186381) (lf 95507501207548606221221916) (lf 495453140528414790) (lf 3178833)) (node (lf 1368103) (lf 9445602264933595545760) (lf 140203773255855) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 7449731087) (lf 563017031416119388)) (node (lf 10134659219) (lf 16577454265) (lf 16980353243) (lf 3277083)) (node (lf 14966595739) (lf 139100905971869) (lf 66527500738601) (lf 3195245)) (node (lf 26940786663461) (lf 15369609413) (lf 1153052362329948336) (lf 548899))) (node (node (node (lf 9740061023700435124228) (lf 126459138850916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416572945) (lf 1712335) (lf 9445872510601273245884)) (node (lf 10537312403) (lf 105565532881064) (lf 12913288357382577635406) (lf 3326251)) (node (lf 12953329809) (lf 1581247) (lf 1941739) (lf 9663963152)) (node (lf 101716705222821) (lf 1630405) (lf 2007251) (lf 11275075624)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 1925327) (lf 16980549861)) (node (lf 13892706439) (lf 3557187603) (lf 52232641470535) (lf 17249050817)) (node (lf 50029725442067) (lf 68723570860085) (lf 130307497681061) (lf 3293509)) (node (lf 99517145063557) (lf 106115691421873) (lf 69826438291503) (lf 1597464))) (node (node (node (lf 10000375941) (lf 15302418532) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 15906480325) (lf 17114833147)) (node (lf 6493974569610265067656) (lf 522450545680875540) (lf 14967070875) (lf 3326217)) (node (lf 121506840682637) (lf 139101174472891) (lf 495452590436827174) (lf 3293521)) (node (lf 10847144907794593103878) (lf 1597507) (lf 17248936169) (lf 10469687324))) (node (node (node (lf 11208351879) (lf 876630) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 16040730831) (lf 4612235521360850026556)) (node (lf 14161207443) (lf 12819161239) (lf 14832738461) (lf 3309861)) (node (lf 10403111055) (lf 9298023808194401697948) (lf 1908967) (lf 3162479)) (node (lf 216195324652584968) (lf 15369609413) (lf 958547) (lf 15301640227))) (node (node (node (lf 9731907717) (lf 138553766936676) (lf 9731907717) (lf 9731907717)) (lf 11879702697) (lf 14027432081) (lf 69826438225983)) (node (lf 12147990677) (lf 8254890043) (lf 53332690051153) (lf 3326257)) (node (lf 319523) (lf 17114341567) (lf 1941613) (lf 9664225296)) (node (lf 128105521225897) (lf 1613961) (lf 2023635) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1679437) (lf 16443547829)) (node (lf 44533509398537) (lf 12550840499) (lf 47834259308566) (lf 3195139)) (node (lf 14698127515) (lf 68723839311925) (lf 8707908163813707907236) (lf 3293511)) (node (lf 125906229502117) (lf 106115691323553) (lf 16040911055) (lf 15435874328))) (node (node (node (lf 7231862348606289805445) (lf 1925187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 1695823) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 6936804533563976614036) (lf 53332555816989) (lf 3178773)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 9076870068535266394278) (lf 3277149)) (node (lf 11342766215) (lf 811075) (lf 15906709681) (lf 10469859356))) (node (node (node (lf 7305658333200028598407) (lf 17046683734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 16040845519) (lf 141304224653501)) (node (lf 29138736029715) (lf 1107989974287270038) (lf 53332690034775) (lf 3260711)) (node (lf 855771900466610318) (lf 1564735) (lf 15638241449) (lf 3309935)) (node (lf 468400752277356552) (lf 56630687948871) (lf 1007667) (lf 983075))) (node (node (node (lf 9887797121271134789636) (lf 15436021862) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751766697) (lf 6107619411) (lf 69826371108926)) (node (lf 47830433718291) (lf 12685107379) (lf 6510313552) (lf 3309875)) (node (lf 29140078370853) (lf 1564847) (lf 13429720636300764741676) (lf 125353990062096)) (node (lf 8560118005452542083208) (lf 630851) (lf 2056371) (lf 105565196386356))))) (node (node (node (node (node (lf 155653) (lf 125356405981236) (lf 155653) (lf 155653)) (lf 385059) (lf 12175328519692063703106) (lf 2007157)) (node (node (lf 112711552966797) (lf 16912449643) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 1810643) (lf 9445881521099733975230)) (node (lf 1237127) (lf 16845856923) (lf 1053968771944571074) (lf 3277119)) (node (lf 55528894341157) (lf 35738356260913) (lf 16980484301) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 6241755205) (lf 2056315)) (node (lf 88520417992845) (lf 33538661834789) (lf 8255152219) (lf 3318163)) (node (lf 51131384569877) (lf 68723570810925) (lf 61029942616135) (lf 3260747)) (node (lf 1026915284316102788) (lf 141300197695649) (lf 140203773452495) (lf 17046683672))) (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 7449468967) (lf 7449731143) (lf 68727731888189)) (node (lf 1812127763) (lf 9002857885867424645268) (lf 68725718491165) (lf 3227927)) (node (lf 10805797015) (lf 139101174472861) (lf 66527500755045) (lf 3318163)) (node (lf 15503515783) (lf 1613893) (lf 1153052362330144976) (lf 11274616867))) (node (node (node (lf 13745036271621) (lf 983136) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605737) (lf 53331750412305) (lf 9445872513900345000124)) (node (lf 29139004465157) (lf 12416622761) (lf 69825364451415) (lf 3244331)) (node (lf 999903581216882830) (lf 12953575611) (lf 909419) (lf 3277179)) (node (lf 97318121824393) (lf 13893165191) (lf 2023669) (lf 11274838056)))) (node (node (node (node (lf 548871) (lf 12080578612) (lf 548871) (lf 548871)) (lf 1433773) (lf 1925325) (lf 8389566565)) (node (node (lf 11745239183) (lf 16912449656) (lf 11745239183) (lf 11745239183)) (lf 7084346957107568115856) (lf 1810581) (lf 17249067261)) (node (lf 13745371906056) (lf 35738222026781) (lf 4280131071041755430948) (lf 3178821)) (node (lf 99517413531813) (lf 35738289143856) (lf 9298226494919463764140) (lf 12080021528))) (node (node (node (lf 4630814725) (lf 786499) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 14832771277) (lf 8523833435)) (node (lf 97316510998665) (lf 522450545680990244) (lf 14967087323) (lf 3211529)) (node (lf 121506572230797) (lf 95509714816837451367415836) (lf 495453140528414758) (lf 3211601)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 9372022478413690945710) (lf 105563585773596))) (node (node (node (lf 10134560903) (lf 786518) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 4058707078566841466894) (lf 563017031416119356)) (node (lf 10403094675) (lf 12416508055) (lf 14832853149) (lf 3178789)) (node (lf 10805764239) (lf 139100905906333) (lf 15638257893) (lf 3244397)) (node (lf 22542605918217) (lf 1876165) (lf 1153052362061512880) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 15301697636) (lf 92918464454791) (lf 92918464454791)) (lf 11215841098488869093392) (lf 14027448465) (lf 2089087)) (node (lf 12147925139) (lf 1531963) (lf 17114587355) (lf 3178801)) (node (lf 106113677893777) (lf 17114341567) (lf 1958123) (lf 92368640737296)) (node (lf 97318121808009) (lf 1630345) (lf 2007219) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1794243) (lf 2072821)) (node (lf 13892968591) (lf 3959840787) (lf 52232641372183) (lf 141304291885248)) (node (lf 1270064576834265106) (lf 68723570860061) (lf 130307497435301) (lf 3342661)) (node (lf 125906229469349) (lf 106115691421857) (lf 13503516619794991923246) (lf 704536))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 15906611405) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 9224371956933029675162) (lf 3195149)) (node (lf 121508719763613) (lf 103916399665309) (lf 131407277777063) (lf 3342673)) (node (lf 11745435815) (lf 565315) (lf 17248936145) (lf 10469769244))) (node (node (node (lf 11208417415) (lf 1925206) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 14966972615) (lf 563013732344234044)) (node (lf 7748434236364146507923) (lf 16577257623) (lf 16980353181) (lf 3162407)) (node (lf 14966841499) (lf 9298023808194401632412) (lf 15638257833) (lf 3211631)) (node (lf 468400752277372964) (lf 13758931077) (lf 958515) (lf 15435874339))) (node (node (node (lf 11342520453) (lf 139653278580836) (lf 11342520453) (lf 11342520453)) (lf 106114751783057) (lf 14027432081) (lf 69827176546398)) (node (lf 12147925125) (lf 4228341811) (lf 53332622934096) (lf 3195187)) (node (lf 417827) (lf 1564859) (lf 68726792429645) (lf 13087408144)) (node (lf 6789194545579406164104) (lf 1908945) (lf 2023603) (lf 11275272232)))) (node (node (node (node (lf 106662426886276) (lf 126456722931776) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 5436448837) (lf 2007221)) (node (lf 360297316978098184) (lf 12148170899) (lf 51682885550102) (lf 3227907)) (node (lf 12550627475) (lf 35738221912093) (lf 9003056068993060733092) (lf 3342663)) (node (lf 125905692565637) (lf 141300197744817) (lf 16040911023) (lf 876568))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 5436465223) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 9002857885867424759972) (lf 68725718605853) (lf 3227925)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 9076843046387410583718) (lf 3293533)) (node (lf 15503532199) (lf 1614019) (lf 17248919761) (lf 15771861020))) (node (node (node (lf 1122313) (lf 15301640288) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14966972559) (lf 141304224522429)) (node (lf 29139004465171) (lf 1107986675349635222) (lf 69825498701915) (lf 3309863)) (node (lf 999887088542466190) (lf 69823350956091) (lf 15638241449) (lf 3342703)) (node (lf 97318121824421) (lf 56630687883271) (lf 811091) (lf 16912449571))) (node (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 5839151123) (lf 141304358887647)) (node (lf 47830433718279) (lf 12685107355) (lf 1859683) (lf 3178813)) (node (lf 55528357437477) (lf 17114325167) (lf 13429788191944845393964) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 745549) (lf 1859795) (lf 12080144436))))) (node (node (node (node (node (lf 286725) (lf 126455917625396) (lf 286725) (lf 286725)) (lf 483375) (lf 1695949) (lf 8389599349)) (node (node (lf 918828891648401540) (lf 16913358972) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460905) (lf 1728661) (lf 9445881521099197104318)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 1876069) (lf 3309887)) (node (lf 55528894275589) (lf 35738289143856) (lf 16980484269) (lf 10469212184))) (node (node (node (lf 1409392645) (lf 139650862661696) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 7315497029) (lf 8523849851)) (node (lf 97316511015053) (lf 29140480991253) (lf 8255168603) (lf 3326211)) (node (lf 414347110381682700) (lf 68723570810909) (lf 61029808365639) (lf 3293515)) (node (lf 1026919682362613892) (lf 7121298999747529801888) (lf 140203773452463) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 5302181903) (lf 68727329366109)) (node (lf 3422740499) (lf 12416606375) (lf 12839366271999406604316) (lf 3277079)) (node (lf 10805797007) (lf 103915996946589) (lf 57731273498665) (lf 3342691)) (node (lf 1035923583082487942) (lf 1459208065340948484) (lf 1153052362330144944) (lf 12080021539))) (node (node (node (lf 22541666164741) (lf 16912449632) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 53331750395921) (lf 9445872513899808129212)) (node (lf 10182728842672787832836) (lf 12953526441) (lf 69825364418639) (lf 3260715)) (node (lf 10805813393) (lf 140200686117051) (lf 876643) (lf 9663873040)) (node (lf 128104984289447) (lf 15503777927) (lf 2056437) (lf 13087604776)))) (node (node (node (node (lf 548883) (lf 138550545711156) (lf 548883) (lf 548883)) (lf 1532077) (lf 1695939) (lf 8389566517)) (node (node (lf 13892722831) (lf 17046683768) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 14832672917) (lf 141304359002305)) (node (lf 1677901832) (lf 68723839311931) (lf 4280113054993776934948) (lf 3195205)) (node (lf 95119098552453) (lf 4362584112) (lf 1957999) (lf 12885426200))) (node (node (node (lf 10000343173) (lf 1597536) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 15906513101) (lf 8523833403)) (node (lf 114908697043081) (lf 522450545680990228) (lf 16846135515) (lf 3227913)) (node (lf 121508719730843) (lf 106115557187765) (lf 468430992672604198) (lf 3244369)) (node (lf 56627600613383) (lf 9445602264933327044768) (lf 17248936173) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 15301640278) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 14027448519) (lf 563017031415988284)) (node (lf 10403111059) (lf 16577405079) (lf 139103053766813) (lf 3195173)) (node (lf 14966595735) (lf 7084401006900703232156) (lf 15638257893) (lf 3309933)) (node (lf 26940786663433) (lf 1613957) (lf 1153051262549885104) (lf 704547))) (node (node (node (lf 9731907719) (lf 15772450916) (lf 9731907719) (lf 9731907719)) (lf 11215908654132681342992) (lf 14027448465) (lf 69827243663455)) (node (lf 99516339626117) (lf 4228358203) (lf 17114587343) (lf 3211569)) (node (lf 105563922071696) (lf 12953575599) (lf 1925347) (lf 98965710602256)) (node (lf 101716168319113) (lf 1712325) (lf 2056439) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 12885606464) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 1925339) (lf 16980549813)) (node (lf 927837190414786694) (lf 11289668610479358230546) (lf 51682885648454) (lf 3162371)) (node (lf 10537361555) (lf 35738221977645) (lf 9003074085041039229124) (lf 3162439)) (node (lf 125905424130181) (lf 106115691389105) (lf 13503584176538449985582) (lf 786456))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 15906480269) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 1810525) (lf 3326221)) (node (lf 103914386137229) (lf 139100906021045) (lf 131407143297191) (lf 3277139)) (node (lf 96218610196615) (lf 581699) (lf 17248919785) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 983126) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 16040714439) (lf 141304224768221)) (node (lf 1220629) (lf 855785096216887446) (lf 1135028616763637916) (lf 3211559)) (node (lf 12819030159) (lf 9298010295745849426076) (lf 15638257833) (lf 3244399)) (node (lf 468396903785332744) (lf 15369543813) (lf 1007715) (lf 876579))) (node (node (node (lf 11342585993) (lf 15435915366) (lf 11342585993) (lf 11342585993)) (lf 12953460911) (lf 1712273) (lf 69827176546366)) (node (lf 810733704834072708) (lf 8254906427) (lf 6510329948) (lf 3227955)) (node (lf 811043) (lf 17114325179) (lf 68726792429613) (lf 9664380944)) (node (lf 8560118009301034123428) (lf 1712265) (lf 2056419) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 12885778496) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 6241787981) (lf 17114783975)) (node (lf 360314359609671692) (lf 1532083) (lf 1794139) (lf 3252619)) (node (lf 14698373275) (lf 68723839311917) (lf 9003074083391570215076) (lf 3162443)) (node (lf 125906229436549) (lf 106115557171377) (lf 17114718415) (lf 1925144))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 6376005711) (lf 2072701)) (node (lf 1204243) (lf 9002857885867424759956) (lf 68725987057741) (lf 3277077)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 9076870068535266164902) (lf 3342685)) (node (lf 127004935774343) (lf 1630403) (lf 17248919729) (lf 10469965852))) (node (node (node (lf 13745036271623) (lf 15435874400) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622121) (lf 16040714383) (lf 139104127525053)) (node (lf 15944596496389) (lf 1107989974287171734) (lf 53332690001999) (lf 3326247)) (node (lf 999903581619568790) (lf 69823350956079) (lf 1908905) (lf 3252619)) (node (lf 101716168335525) (lf 12027664488512300269574) (lf 811059) (lf 17046683683))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 12470404365078690807826) (lf 141304358887615)) (node (lf 1252013892092182534) (lf 16845873339) (lf 6913040483) (lf 3195197)) (node (lf 29139809902597) (lf 2089151) (lf 16980484325) (lf 15771762704)) (node (lf 8560118009301034107016) (lf 876621) (lf 1859763) (lf 13087703092))))) (node (node (node (node (node (lf 155655) (lf 12080472116) (lf 155655) (lf 155655)) (lf 876591) (lf 1679555) (lf 8121131109)) (node (node (lf 1216014783430647814) (lf 17046683755) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879653521) (lf 14832787605) (lf 9445881518900173848766)) (node (lf 13745371906056) (lf 1548349) (lf 59930162520101) (lf 3326271)) (node (lf 88253503491431971867082756) (lf 35738289143856) (lf 15906480301) (lf 286744))) (node (node (node (lf 2483200005) (lf 704579) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 7315628109) (lf 8389615707)) (node (lf 97316511015049) (lf 33538661720085) (lf 6376087579) (lf 3350935)) (node (lf 86322065875085) (lf 68723570745373) (lf 61029808136231) (lf 3342667)) (node (lf 1026919682631049348) (lf 9445602264933595545776) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 7449862223) (lf 68726792364093)) (node (lf 5570224147) (lf 12819308695) (lf 12839492372788972978204) (lf 3293463)) (node (lf 12819112091) (lf 139100905971885) (lf 66527500754985) (lf 3178861)) (node (lf 1384489) (lf 1679557) (lf 1071986469257216176) (lf 12885426211))) (node (node (node (lf 22541666230281) (lf 17046683744) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 1513254010252525584) (lf 9335178535360133824700)) (node (lf 10182836931262867980292) (lf 106115288703145) (lf 12913288357932669026382) (lf 3309867)) (node (lf 12953329821) (lf 12953575599) (lf 1007723) (lf 85771570872336)) (node (lf 128105521160359) (lf 1035941177349128326) (lf 2007267) (lf 11274993704)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1794255) (lf 7852564533)) (node (node (lf 11745222791) (lf 139654889193596) (lf 11745222791) (lf 11745222791)) (lf 3959857203) (lf 1098999269451923604) (lf 17249067201)) (node (lf 1677885448) (lf 33539064504349) (lf 4280131071041755185188) (lf 3227973)) (node (lf 125905692598437) (lf 4362567728) (lf 69826438291535) (lf 548888))) (node (node (node (lf 11074084997) (lf 15301640259) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 14832738501) (lf 114248139091603012690067514)) (node (lf 97317584773257) (lf 522446697188851732) (lf 14832853147) (lf 3293449)) (node (lf 103914654638229) (lf 106115557187741) (lf 495453140528185382) (lf 3260753)) (node (lf 10846892702916925472774) (lf 9445602263833815416992) (lf 16040960209) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 15435874390) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14966989007) (lf 563017030879117372)) (node (lf 12013723795) (lf 12013854871) (lf 16980353229) (lf 3227941)) (node (lf 14966595727) (lf 9298023808194401697964) (lf 128108608659625) (lf 3342701)) (node (lf 26940786647049) (lf 15369543813) (lf 1007733) (lf 786467))) (node (node (node (lf 11342520455) (lf 15301804132) (lf 11342520455) (lf 11342520455)) (lf 106114751783081) (lf 1712333) (lf 69827243532351)) (node (lf 10537312389) (lf 4094124083) (lf 139652943790286) (lf 3244337)) (node (lf 303139) (lf 140200686117039) (lf 2056427) (lf 105562780467216)) (node (lf 128105521160357) (lf 1908933) (lf 2023651) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 12885688384) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 1053962173398220994) (lf 2007269)) (node (lf 1187857) (lf 1482931) (lf 51682885648406) (lf 3187075)) (node (lf 12550643867) (lf 35738221977629) (lf 9003074085041039229092) (lf 3227975)) (node (lf 99517413499013) (lf 141300197744825) (lf 17114718439) (lf 15301640216))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 68725987057755) (lf 3326223)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 9076870068535266394310) (lf 3178845)) (node (lf 127005338443943) (lf 680003) (lf 15906709713) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 16912449622) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 13893165199) (lf 141304224653533)) (node (lf 15944596496403) (lf 1107989974287270054) (lf 1826911) (lf 3227943)) (node (lf 14966841495) (lf 9298023808193998979228) (lf 1908965) (lf 3285391)) (node (lf 468400752277372936) (lf 1630279) (lf 1007699) (lf 1925155))) (node (node (node (lf 9887797121270329483268) (lf 15772467302) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702673) (lf 1728595) (lf 69827176415294)) (node (lf 1237015) (lf 12819341499) (lf 6510329936) (lf 3277107)) (node (lf 1351717) (lf 17114325179) (lf 68726792233005) (lf 9664462864)) (node (lf 8560081976655523119240) (lf 1044949476048404616) (lf 2056403) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 15772155968) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 7315529805) (lf 2089207)) (node (lf 360314359609671688) (lf 1466515) (lf 6376104027) (lf 3260675)) (node (lf 981886983818403986) (lf 68723839311901) (lf 9003074085041038983332) (lf 3195211)) (node (lf 810742502202318980) (lf 141300197728441) (lf 17114718383) (lf 983064))) (node (node (node (lf 2617319431) (lf 983107) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 7449747535) (lf 68727732019293)) (node (lf 1543675923) (lf 9002839869819446395028) (lf 53332555702301) (lf 3326229)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 9076870067985174806694) (lf 3162463)) (node (lf 11745419399) (lf 1728707) (lf 15906513073) (lf 138548935098396))) (node (node (node (lf 22541129293831) (lf 876640) (lf 22541129293831) (lf 22541129293831)) (lf 26941189333009) (lf 8781650092566125265038) (lf 9445872513900345131228)) (node (lf 29139004497941) (lf 1107989973884518550) (lf 69825498701911) (lf 3162411)) (node (lf 999903581619568782) (lf 1432179870104240174) (lf 1925227) (lf 3187075)) (node (lf 92919941079177) (lf 12027736546106338197510) (lf 679987) (lf 98967321215016))) (node (node (node (lf 112710479126669) (lf 983147) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 1794259) (lf 9445881521099734106334)) (node (lf 1252047976952643590) (lf 16845889723) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 55528894308389) (lf 17114325167) (lf 15906676941) (lf 9664659472)) (node (lf 368675) (lf 745551) (lf 1728691) (lf 12080300084))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1252317c5670c5d 0x1ef2448c3d909ba 0xc1c18b866709a6 0xb542f982dc9127) (w 0xae42f582c285ab 0xb0e14b82d88573 0x4da16ec6250ced 0x85a44ac22d045e)) (q (w 0x19da1b2c36506de 0x179433248978bae 0x12f427a46658cd2 0x14642f3851e8cd3) (w 0x17cc2fe85388a33 0x22662ef84968a3f 0x226e30986310cbd 0xab244ec6250c99))) (q (q (w 0x174418b889f81be 0xa7408f48a18bbe 0x1d5c36c48a3853e 0x20342be88028db3) (w 0xd8c1b68216914b 0xdb627e852886c7 0x229e1e581930a31 0x22a6318868d0cc5)) (q (w 0x209440c857d1135 0x1d8438f48ab9046 0x22be3188662915b 0x22c619e86151151) (w 0x6ec459c37d05a9 0x187c1be82d8916b 0xf2c2be8514916f 0x1e24172878c9173)))) (q (q (q (w 0x22f645b88249177 0x125445fc5d70ce5 0x230e31886609183 0x3f2462c54310b5) (w 0x9e410b48c78d82 0x232e14283ae9193 0x1764147867306c1 0xac42e982a8919b)) (q (w 0xac62be86648553 0x1c92351c6a30d8d 0x82420186e70e86 0x233e2cf82168d8f) (w 0xcc41a088d18ad6 0x3ac14d82bc91a7 0x111422488c091ab 0x112614283a6888b))) (q (q (w 0x1ba2460c6130cc5 0xb62374c2090d4e 0x6e416a48d78c3e 0x177428648d986d2) (w 0xd2430a866291b7 0x237e31a821691bb 0x6a361c75d0d85 0x137c27b48419082)) (q (w 0x238e310853c91c3 0x6cc16a48e58376 0x23a61ba821691cf 0x23ae16085ff091d) (w 0x1992476c28503f9 0x18ac33b48ef8ae2 0x17c42ff82da91e3 0x1b9e373820891e7))))) (q (q (q (q (w 0x170a47ac4550b55 0xa141d648f78862 0x161413e85cc91f3 0x23f644b849691f7) (w 0x23fe2ae828503f5 0x240626083250c99 0x114c481c4b109dd 0x146a482c16102b2)) (q (w 0x177c15649078796 0x100c45687529213 0xd74486c5931217 0x24460bb81d2921f) (w 0x1a6a489c6310cfd 0x245600786e30eba 0x123a48bc347042d 0xcd448b4919896a))) (q (q (w 0x58c0b288a2922f 0x192a48dc2d902c2 0x17e4344491d8ae2 0x24863ae8720923f) (w 0x1252491c5d50a15 0xd2c10b492589be 0x1a9c3524337866e 0x1a9e14d80d28d4b)) (q (w 0xaf41b9822d042d 0x249e14b82c3057e 0x19da494c29d0c01 0x5fc0e9492b8c46) (w 0x24be14e8216925b 0x105a498c0ed0281 0x172c2e2844d0b0e 0x8ac2e14933877a)))) (q (q (q (w 0xc641c449358b96 0x170c49a858a926f 0x24ee31c82169273 0xe3a49ec319071d) (w 0xcfc1b1493f84b6 0x59c4a0c3af075a 0x251607b810c9287 0x3a4a3c46109f1)) (q (w 0x162a34dc69d0d36 0x1a762e285cb085a 0x19324a4c11702b9 0x19c086494b860e) (w 0x253e374875a929b 0x19224a8c0f70211 0x24bc16c4953884a 0xa5c15d49558382))) (q (q (w 0xa7417f860092af 0x25660e0821712aa 0x85a4adc2971011 0xd6433a495d836e) (w 0x245648a820892bf 0x8224b0c5710c91 0x175428446e38dc6 0x1c86390840292c7)) (q (w 0x85a196c32d042d 0x12ca4b2c3450666 0x18dc27589678232 0x25ae11682bc92d3) (w 0x19da4b6c5890a2d 0x1a54007496f8bb2 0xda41d246958d2e 0x25c61b586808d2f)))))) (q (q (q (q (q (w 0x24ea4b9c0f70935 0x13ac344493b8ade 0x13d24bbc63712eb 0x5a41d2497989ae) (w 0x25f614e830492f7 0x1a024bfc0d50211 0xd6c4a749818c62 0x19cc33b82470b26)) (q (w 0x260e1ea851a929f 0x1a224c2c4df09e9 0x384087498786fa 0x262e08a813a9313) (w 0xab44c6c5d90c99 0x264614682d8931f 0x264e3f384df0fed 0x2656240829f0c01))) (q (q (w 0x265e074811501a5 0x1a224ccc481053e 0x46409d499b86ee 0x267e065815a933b) (w 0x26863a1873108cd 0xc0430049a38eb2 0x22b43a043018606 0xd3a181c4e90806)) (q (w 0x18e44cd434f85f6 0x2561288094915b 0xcb24cdc269071d 0x269615e832d8672) (w 0xd5a4d3c22d06a5 0x1dda1a8c351041a 0xc7c1c7435780ce 0x26ae2ee850a9353)))) (q (q (q (w 0x10b42e249ad855e 0x89c15d442d8b96 0x26be11586610bf2 0x85a4d8c08b0171) (w 0x1c324d9c32f067e 0x26d6395870d8ec2 0xaea4dbc0f71179 0x26e610682990346)) (q (w 0x26ee2c785910d8d 0x7124dec5010a71 0x17fc47982d9049e 0x270613a83ac937f) (w 0xea41d7828106c5 0x16341eb853e9387 0xaf417b89a6938b 0x22c12c49a7857e))) (q (q (w 0x27260e082d6938f 0xc124e5c6051139 0xdac16b49cd822e 0xf0c28649cf8c3e) (w 0xb401782b893a3 0x275608b813a93a7 0x22124ebc57d0cc1 0x17f415f49d98cc2)) (q (w 0x1a9400749db8bce 0x277604581608d4b 0x23a24efc0890171 0x67415f48e986f6) (w 0x94c16b49e18c32 0x18c41bd868113c7 0x93c16d49e58c3e 0x85c4f3c2970586))))) (q (q (q (q (w 0x14aa4f4c5ed0c6a 0x18844e449eb89fa 0x27be31082c293db 0x5824b5c96b057d) (w 0x27c61bc82d504a2 0x5024f9c8e90585 0x13f429649f58066 0x27e6311866693ef)) (q (w 0x1dfa493c9e7124d 0x187c4f949e784d2 0xdac30f82c293e7 0x27f6046845e93f7) (w 0x27fe14b89e5122d 0x1452500c93b0d01 0x85a501c57f0792 0xd52502c3410662))) (q (q (w 0x1a021aac20b0422 0xda416a4a078bf2 0x282e31286749413 0x1a1c341859f1275) (w 0x21ec18f87b6941b 0x100c490870e941f 0xce414083ae9243 0x197c2fa851c875f)) (q (w 0x85c1bb86829423 0x17b43434a139276 0x8bc0d146858d0a 0x14404a46878066) (w 0x16ae2b585aa812b 0x140a1f3c3bd07cd 0x15a42c545038782 0x23d62b588f48b17)))) (q (q (q (w 0x15ea4fdc2e113f5 0x15842bc457b8ac2 0x6be0b881ae8af3 0xa520d8c1710361) (w 0xedc23e429582e6 0xf761da83dc88fb 0x61a1efc3b507bd 0x158c2ca418782de)) (q (w 0xf161d983c48b2b 0x13fa2c9c5630b25 0x5bc0c444ff8aca 0x236608188d88313) (w 0x25b2483c617120d 0x185c4c1496d8c22 0x28463088a109307 0x25524d7c347135d))) (q (q (w 0x83c49949558c42 0x26fe2f889be9267 0x1112449c6131125 0x158c4dd444589ca) (w 0x256631089589377 0x3a350c6a1001d 0x1a7c00746998d32 0x1a7e36f8208801f)) (q (w 0x82236fc6e10411 0x1bd414a42098dca 0x1b9637b82948dc3 0xa52379c6f30529) (w 0x1c7420142958df2 0x1bde38f84028deb 0x100a37cc7230805 0x1c9c201471d8e4a))))))) (q (q (q (q (q (q (w 0x11f639a847c8807 0x18ba27fc74509fd 0x1d7c369462f8ec6 0x1c563af87148da7) (w 0x1d4238fc75f0e7d 0x1d7c34f47238ebe 0x1bd63af86f48d3f 0x1b32359c7610d65)) (q (w 0x1d8437e46cd8ec2 0x1c963b087488dfb 0x1b7a34cc7610d31 0x1d8437946df8ec2) (w 0x1bde3b086f68de7 0x1aea356c75d0d59 0x1d7436746bb8eba 0x1b5e3ae86d68d9f))) (q (q (w 0x1c5a387c75d0e1d 0x1d7437047178eba 0x1c9e3ab872e8dc3 0x822007c757001d) (w 0x1d5c37c42098eae 0x1abe3a186ae8df3 0x1c62388c7430e21 0x1d0c39847198e86)) (q (w 0x1cc63a1873a8e5f 0x1c72350c7430d41 0x1c24383471d8e86 0x1ade38486b68e0f) (w 0x1ac236ec7090db9 0x1c2435f46b18e12 0x1ad638486b48d7f 0x6a378c7090de1)))) (q (q (q (w 0x103400d4709907a 0xefe1df801a881b 0x6a1ddc3bb0035 0x20ec00d47358f96) (w 0xec61d8801a8e77 0x6a1dec3bd0035 0x101c00d43c18782 0x104e209801a880f)) (q (w 0x6a39fc7e50035 0x204c00d47439062 0x1d26422801a8e8b 0x6a3a8c8490035) (w 0x20d400d47579052 0x1d7e3c8801a8ebb 0x6a3b0c82d0035 0x1dcc00d47638ffa))) (q (q (w 0x6e3d7801a8ee7 0x105a00cc019082d 0x5c20b40138026 0x105e17288d8802f) (w 0x26ba27fc17509fd 0x255416a47918c2a 0x1f2e2ee82ae8f5f 0x143a3f2c17f1359)) (q (w 0x236c15547fd82fe 0xc643df481382fe 0xa3c48a4829862e 0xab40be882d8522) (w 0x183c40948318552 0x5c00c88409027 0x14ea41ac8810026 0x20f60dd883b8c42))))) (q (q (q (q (w 0xaf2422c2330cc5 0x17e431c896b06a6 0x236e47488d69093 0x1b1a4aac317071d) (w 0x14342b0821f084a 0x64415f49ad8a16 0x285630a8297135f 0x1ea2424c5e51091)) (q (w 0xefa50bc319063e 0x21c2479c8f30372 0x200a50cc6050c0e 0x147a50dc6070c12) (w 0x142250ec5970aa6 0x6ec29c4a1f8786 0x1404511c5971443 0xeb2512c61f0ab2))) (q (q (w 0x17ac3314a2786ce 0x28ae1e1848e9453 0xa64516c0350575 0x1a1c0a049b99372) (w 0x142c2ea8648945f 0x8ac46f4a318c16 0x2452115c6650cc6 0x1a0a46fc1ab035a)) (q (w 0x8c40d149158c62 0x17e415d82bd006a 0xaf2519c6650cc6 0x85a4dcc2991372) (w 0x23c2139c27f04e6 0x374087427f89b6 0x28d614c89cc91e3 0x28de0b8816f03a5)))) (q (q (q (w 0x1b1251cc1690ef1 0x13d251dc0ff001e 0xb844ab4a3d89b6 0x3540bb82c0947f) (w 0x290e31a86629483 0x291619582090dfd 0x28f2523c00f0d79 0x6041e24a3d8972)) (q (w 0x292630385090a16 0x35c0924a4b8baa 0x1dbc0b287aa949b 0x29461128a44949f) (w 0x294e07580f30761 0x1d1252ac0d70d41 0x295e00980170032 0x222400980170ea1))) (q (q (w 0x1ec03880ba94b3 0x2976346891494b7 0xeaa4efc06d13bd 0xb841d24a5f86e2) (w 0x22403e80b094c3 0x299617082d894c7 0x1f42530c36914c1 0x299e0b781750a16)) (q (w 0x1434170817712ad 0x29a61d983b9105e 0x15842b3864b1105 0x2c40a8813694d7) (w 0x29be2b3864894db 0x272c32686270605 0x29c603283c48607 0x1932539c1d90a1e)))))) (q (q (q (q (q (w 0x29de1898a758c52 0x29e652d89df1081 0x29ee11e823f0ce9 0x29f611e823f0cf1) (w 0xd8a53fc68d1185 0xa5c1604a818b0a 0x43402281d49507 0x59c52f4a8580c2)) (q (w 0x1bd43a3857a950f 0x158410f841f1513 0x2a262b08a889517 0x1a3c52f4a8d843e) (w 0x1bae34f86ea94bf 0xa42874a8f84da 0x119c37a87289523 0x1bdc1dc8a489527))) (q (q (w 0x2a56233872b0e1a 0x1c4a54bc21f0af5 0xecc01483c50d4a 0xa5c17082bc9533) (w 0x2a542b28a489537 0x1cac3868725152e 0xde44e34a9588ce 0x2a761be8914938f)) (q (w 0x1b8a54fc5650a15 0x2a8e1798aa18dc2 0xdac1d383391419 0x100a552c68f05c2) (w 0x15842b9826d0de2 0x13843248a7b043a 0x181c31289cb09b6 0x2a3c17785e08de3)))) (q (q (q (w 0xedc3e488370772 0x272c3788a7b043a 0x752378c6070c4a 0x15845374aa78302) (w 0x13e421e8a9314df 0x1894324857309b6 0x1b842f04aa98c0e 0x1f2400683b90dc6)) (q (w 0x1bc4554830d076e 0x189453d860714de 0x39a378c9cb043a 0x2400086c70626) (w 0x1be435c86c501fe 0x29a2554c0bf0dea 0x43455488110c36 0x1bc40338269021e))) (q (q (w 0x13e421e8a6f0542 0x8741838a7b09b6 0x189432485731396 0x5bc0ea46f18c0e) (w 0x8743294a6982e2 0x2aae1868a749553 0x2ab62cb85510b8d 0x1a6403b8a4d0651)) (q (w 0x119c39586b30dfa 0x297a194c06500c2 0x258c32446b382d2 0x1b9a37ec5730836) (w 0x1bf421e8a6f1342 0x258e3038aab09f2 0x17824dac9b508cd 0x291c07345078a0e))))) (q (q (q (q (w 0x29360b38a5e948f 0x14b2557c1771505 0x8ec4f54ab1808e 0x13f42854ab3847e) (w 0x14a255bc607156b 0x2a6a55cc441088e 0x68a55dc615067a 0x1145584abd806a)) (q (w 0x604014850c9563 0x1bbe34d86ee957f 0x1422560c41b0789 0x6045484ac389fa) (w 0x185419e89569523 0x1bb41364ac585c2 0xffc1fd846684db 0x2b1e1b583a687f7))) (q (q (w 0x2b2621184270a1d 0x1a6c39c80d7098d 0x2042565c7210df2 0x198a566c8430d22) (w 0x2a32567c2c10bf2 0x1ba43a74ad1884e 0x19ca54bc561152e 0x39a569c5670ac6)) (q (w 0x17543394ad58972 0x2b54363843f1492 0x82437486bd0e26 0xc1c1c4835b152e) (w 0x43c06a80bf1506 0x5bc0e78181021a 0x98c12e82a102ee 0x1af656984f7083a)))) (q (q (q (w 0x2a5c568835b04fd 0x2adc2ea894e95a3 0x2b4c3038ad10a16 0x175454b850a95a3) (w 0x10fc33c867306b6 0x2b4620e860715a2 0x19d42c984fd1491 0x1d4c387835b0c5a)) (q (w 0x292637b87210d8e 0x2b561ad862d0ced 0x2b5e34586911049 0x2b5c411868f111d) (w 0x2b3e30a8ace95b3 0x165c2a884750b8d 0x2b7627e8ab095b7 0xfda56fcab70361))) (q (q (w 0x10fc3394ae188ea 0x2a7a571c4e109ee 0x8743254a9f8ac2 0xd6c1c44ae58aea) (w 0x141e31f850695cf 0x259231fc29714c9 0x2fc5234a658382 0x2bae01b83ba95d3)) (q (w 0x2b962ba892315c9 0x1d0a576c1c105bd 0x29040874aef81d6 0x752520c061150a) (w 0x5c3a14af1804e 0x2aa2579c0130032 0x165c3444aa9843e 0x74c5428ade95eb)))))))) (q (q (q (q (q (q (q (w 0x1b7c36c817b044a 0x2b7e51b87010e06 0x1c742bd8a4b15c5 0x1d1c19584b9097e) (w 0x1a7c37386fb0e16 0xbb456f8361146e 0x1c4a525c38d071e 0x2adc53981b10dba)) (q (w 0x8940e98ac9150a 0xe3c3038a4b02f6 0x60403281d89497 0x43c0228ae894e7) (w 0x2a1651b81d7021a 0xeaa56fc0f30e91 0x3545574af78d1e 0x2a0a557c10f03b2))) (q (q (w 0xd6433b4a2f945e 0x295e40f8a5695f3 0xd9257dc68f0d05 0x1e0a57ec3ab00fa) (w 0x1b0c07f4aff8512 0xe3455582410dc6 0x75c0228a6f146e 0x1b0e086810f017e)) (q (w 0x186c1818307155d 0x5ec53786c31022 0x1bf427a843d03b2 0x26d2181c60709f2) (w 0x2942361cac10836 0x74c54f850f0482 0x29124dac2ed146e 0x119c27483fd06ba)))) (q (q (q (w 0x1bfc38f872707f6 0x26d40bd832b0df6 0xcae176843d146e 0x13f41fec6d70361) (w 0x2a7c28682410dc6 0x13a61c68a3703a6 0x1dc23386b50e65 0xfe423340778842)) (q (w 0x44c3648727001e 0x1dc09280c3094e 0x5dc54180d50212 0x1b0c195831b09d2) (w 0xbb4557806100ce 0xa841c7838d060e 0x10f45398a370c0e 0x3e30d84f909ea))) (q (q (w 0x18541a385851185 0x23423680b680ef 0x4962c6895e8227 0x1854195c68b115d) (w 0x283414083aa87f3 0x1086347837102ce 0x129e38e874d0af1 0x1d0a274c75b0b25)) (q (w 0x59423a8a5b13be 0x1b261b286808d87 0x1bee1d58a810b99 0x17ec27d8a1f091d) (w 0x192c186869e8dff 0x142c1e285d50e16 0x97403281cf0a1e 0x2994541471f84c6))))) (q (q (q (q (w 0x6a438f81d502ee 0x171c2b886ff0a72 0x1f3442985510b2e 0x1ec4078861b10a2) (w 0x9a43ba847504b6 0x604286471f902a 0x2fc5748a99115f 0x13f4086810f1562)) (q (w 0xf14221892092bf 0x73428689f713d6 0x13f44af8065039e 0x1f34150871f109e) (w 0x15243038851104e 0x15442cb85388e3f 0x2adc0e9884f0352 0x191c54186ff02ee))) (q (q (w 0x3c438f838f060e 0x130425e84b70f62 0x186c2a488150c0e 0xe241ac89808dff) (w 0x1a2c48b83070b3e 0x214c37f885707f2 0x167c48b46ff902a 0x1c7e1fc868b1226)) (q (w 0x9a412e826312c5 0x2a0a490c54909ea 0x258c07882411222 0xc1c18e80670f62) (w 0xe3c1c683031352 0x1c7c42b83039242 0x187c37f84f509ae 0x152440a87cd10a6)))) (q (q (q (w 0xc3457346ff8c36 0x97413186e68e3f 0xc741ae86c69243 0x24841c7895f871a) (w 0x12dc571871d0e3e 0x2b424b1c625097a 0x9742a484f70d7a 0x2a3452446bd84c6)) (q (w 0x26d6131825d0a92 0x287e07883491505 0x12fc56487b102ee 0x13844da4a498c36) (w 0x1af64b186bd093e 0x1af41c6835d1495 0xa844b188571492 0x181c42888270f9a))) (q (q (w 0x1af630d8549102a 0x257a4b1c35d0719 0x272c55586fd0de2 0x181c42888270f9a) (w 0x13d426d84f9087a 0x14e24afc84d0a92 0x245c4dac59b0382 0x35431085511506)) (q (w 0x13ec27e810f109e 0x143c2848177039e 0x9a45458a950836 0x136c4af8857001e) (w 0x1af427a84f9087a 0x214c30d86ff10b2 0x152440a8607104e 0x1f3418146bd909a)))))) (q (q (q (q (q (w 0x186c2a4881509ea 0x214c47489148607 0x1a2c03b861f0d16 0x13d426b830310ae) (w 0xc0e42686bd096a 0x173237fc68b00ed 0x1544541865d0cb6 0x13f4087884f01aa)) (q (w 0x143c2848177039e 0x9a45458a950836 0x10f4303882704b6 0x13d426d84f908c2) (w 0x18542a48815096a 0x205425a800f10ae 0xc0c42c895f0a92 0x213440a86bd096a))) (q (q (w 0xc0e12d8a4c801f 0xa240b58afd0281 0x29cc54280670eea 0x1ec419d80f10606) (w 0x12d445888570982 0x152441388530542 0xa0450643038d1e 0x1a3c30f836b154a)) (q (w 0xc0c27a84d70d7b 0x5c3ab4303909a 0x257e42980190026 0x186c19d80f11535) (w 0x1304525c7b11493 0x19c53b832894a3 0x43c08487b10186 0x290406a80f10d36)))) (q (q (q (w 0x1f3415082971536 0x186c1838381104e 0x1bf42ba872114e6 0x272c32484db0de2) (w 0x2b8c52884f509f2 0x181c42888270c4a 0x1524007830310b2 0xd9c1d340c3909a)) (q (w 0xda41d3430385c2 0x1e4455e432985c2 0xb8455d8ac50652 0x30c42b8691067a) (w 0x3e42a81c7001e 0xd82061c16514f1 0x17d434446f18e06 0x29460d481d49483))) (q (q (w 0x2832532cad50d8d 0x280253cc68f06ca 0x1a3c140827506ca 0x2a063ac85929403) (w 0x2a1630585730c91 0x2a2e14481690755 0xa2423a81690df5 0x165c21646fb8d22)) (q (w 0x1a3c2cb8a010aa2 0x2a562c68672885b 0x2a9605d814b0169 0x14ec29b8253042d) (w 0x198c2c285f50c6a 0x11bc41a4aaf8cca 0xbf44dc4abd88d2 0x2b9e31a866095a3))))) (q (q (q (q (w 0x2bf625c84bf1525 0x1982580c59b0a79 0x2c0e10b89170b0a 0x1c82582c01715d5) (w 0x14f2583c4e109b6 0x2962584c59907c2 0x13d252cc8890032 0x119427c4b0b896a)) (q (w 0x2c3e26084f4961b 0x2c461408275042d 0x6a589c07706c9 0xef258ac0f101e6) (w 0x3ac58a4b1781d6 0x140e2b68502962b 0x27aa516ca2d0579 0x18943394b198b1a))) (q (q (w 0x160c267889a9637 0x9dc04580b6963b 0x167c1bf8680963f 0x27261bc89c89643) (w 0x2c8e07889650579 0x29e2246c48d0581 0x2c961d3833912f2 0x13da593cab30719)) (q (w 0x1241ee4ab99572 0x1bae375826a9653 0x14a2595c05b03ed 0x2ae4596c43f0876) (w 0x154c2cb85c69573 0x2cc6133838e965f 0x61a599c1b305ad 0x154429b4b358446)))) (q (q (q (w 0x154c5114b378b2e 0x2ce62c6852a9447 0x68a59dc3190c95 0x114c1f34b3d8796) (w 0x2d0630f8980967f 0x197a5a1c4d70929 0x165c5004b458afa 0x15cc3284a018c3a)) (q (w 0x2d1e2b885188ca3 0xb525a4c57f0b99 0x14d40e24b4b80ae 0x260229ac05704a6) (w 0xd941d44b4d8d1a 0xf3459e4b4f875e 0x276e4ed851a967b 0x68a5a8c46107ed))) (q (q (w 0x2ea5a9c2bf12d6 0x11fc2474b5580fa 0x16040cc851696af 0x2d6e280851696b3) (w 0x1cfa4f1c25713c5 0x7125aec1010206 0x6a416a4b5f80a6 0x1116222844a96c3)) (q (w 0x112e0b482730749 0x7125b1c0330161 0x136427a4b658492 0x2aa41c74b67896e) (w 0x14043004aa9863a 0xaf414d8aea96d3 0x37c0844b6b8572 0x2dae5b5848e96db))))))) (q (q (q (q (q (q (w 0x18ba5b7c59f0d09 0x674160462f8412 0x181c304882f0ff6 0x2dce1f0853696e3) (w 0x14325bac61d0b46 0x165c33f4b778a92 0xed44924b798c3a 0x5fc5bb4b7b876e)) (q (w 0x2dde30483b90766 0x19925bec231033d 0x144c2474b7f8686 0x167427686849703) (w 0x184c26986669707 0x2e1e1e58518970b 0xe325c4c59b0b8d 0x16342944b8b84d2))) (q (q (w 0x2e3e1e58514971b 0x2e125a2c6111689 0xa142e64b918ae2 0x2b9e2be8ae69727) (w 0x1a124ebc61113ad 0xaaa5cac44f08a2 0x1fc05d4b978632 0x11a42e54b9988e6)) (q (w 0x2e7622885c49737 0x1bae41b87c90dd5 0x2e7e1e585010a29 0x17225d0c4d709ed) (w 0x2df428a4ba3972a 0x17a62f485fb0a36 0x7e25bec3170711 0x23a43d74ba58376)))) (q (q (q (w 0x12544134ba79072 0x2ea61db83b50ce2 0x18c42be868b0cbd 0x90c2ca4bab8c22) (w 0x3dc0d488b2975b 0x249424c89f7108e 0x22ce2a183b7076a 0x152441981bb0fc5)) (q (w 0x6ec16d4baf8a86 0x2ece2fe82da9763 0x2ed614b8619057d 0x67a5dbc499104d) (w 0xa7c1d84bb9845e 0x20f40ca82df07ca 0x8c45d382e903ba 0x14042a6851b0a2a))) (q (q (w 0x8e43174ba78c3e 0x85c1788319062a 0xa3414e85e10556 0x20dc3e483b71072) (w 0xba2317c4010772 0x18bc46b82df03ba 0x146c28a81770462 0x211c30f82a10702)) (q (w 0x16340d485308c5f 0x17d42fe868905be 0x14c630f83b9076a 0x156c29682e916c1) (w 0x20cc298862f0a82 0x211c1e5837d174e 0xa841c083b9124a 0x126424a84d701ee))))) (q (q (q (q (w 0x185c41383b5076e 0xb7a317c6091056 0x2494423837d143a 0x3dc31081bb1056) (w 0x1f8c1da83b70932 0xbd41c44b6196ee 0x1b7c184828f0bc2 0x90c0c181af0daa)) (q (w 0x150c4fb85290a1a 0x20bc5bb8b611066 0xedc1da86090c5e 0xecc00588370f92) (w 0x261a317c8270772 0x19b44238b618c3e 0x19b62c684d70c46 0x2a8c1c482ef1541))) (q (q (w 0xbbe00688370f92 0x98c1c68ba906c1 0x1bcc36c8701035e 0x2c17782010dca) (w 0x19b42f08243001a 0xedc1da85290a5a 0x137c41542ef8772 0xb8c45b866d908e)) (q (w 0x3dc17785470fc6 0xedc1da8499092a 0x18bc3fd8297104e 0x1b662be88a685df) (w 0x1bce2a085470fc6 0x229e30f837d05bd 0x14b407b81a90cda 0x20bc3798499092a)))) (q (q (q (w 0xbbc30286071086 0x209c1dc83b7076a 0xbbe31787fb052e 0x209c336cb7b1055) (w 0x2dc44ca83b08de7 0x20bc48b86310a02 0x20e430286071086 0x294c30d8621052e)) (q (w 0xec408d83049543 0x67415982171276 0x14042a689070332 0x46e1be82971072) (w 0x96c1348adb0ee1 0x15c45418307071e 0x1524286850902ee 0x294c550811b105e))) (q (q (w 0x7040e187e30c36 0xdf446b88a705c6 0xecc07b86f3108e 0x18bc3fd82970772) (w 0xed424c82ef1066 0xaf208dc827076e 0x64c5da42ef85c6 0x8c453c462f85c6)) (q (w 0x185c41c89070a2a 0x20ca379c61f0796 0x229a298c5010a62 0x14a40d4858d123e) (w 0x153441987718a5a 0x187c29886f30a82 0x3dc26b884706d2 0x20ac24c8495124a)))))) (q (q (q (q (q (w 0xee41db83b5104e 0x1432298c11b1022 0x1bce30383b90766 0xb5c52983671349) (w 0x1f8c47f862100de 0x150c2a48baf1066 0xb8430d82971072 0xb5407b8bb6923f)) (q (w 0xcb45298367037e 0x1bcc0bb8957057e 0xa5c30d82e1123e 0x20bc1db8839076a) (w 0x3dc45a88468de7 0x22cc24c89251066 0x1f8c17288271056 0x20bc37987fb16ee))) (q (q (w 0xed408d88110a62 0xddc51a411b876e 0x85c49d89650a63 0x2322379c28304ee) (w 0x9c40fd48b384de 0x188416b48b5836e 0x247e30e85369193 0x2696213849f0805)) (q (w 0x14f2494c6211251 0x67a29ec5970c3a 0xd243d54a35806e 0x14b412181ae94a7) (w 0x140441e4aa18a52 0x27f623589fc95b7 0x4c00b80190ebd 0x3ac3534b718f3a)))) (q (q (q (w 0x3244cf4ba78902 0x2d064748b40933f 0x197c11982f7042d 0x20b41564ba98cc6) (w 0x24063128900905b 0xf7a56dc54f15b5 0x5cc5cb4baf8876 0x1f425dac60d02de)) (q (w 0x151c2a187c30c5e 0xaf40648734976f 0x2ef611481f29777 0x272a5dfc3671665) (w 0xf725e0c48f096a 0x14b42c786f508f2 0x154438a87d30a56 0x14342b983c50e16))) (q (q (w 0x155c2f087d114ce 0x24002817302e2 0x1f543e4817502de 0x2631286050a82) (w 0x3cc4d74bc38fb2 0x1c8c2ca49af8c36 0x27ac1e283d90e16 0x1f4c286857313ee)) (q (w 0x155c2a887d114ce 0x5d40b7800502e2 0x1f3430285410406 0x2c92391cbc30fb2) (w 0x28b45dd4b258d1e 0x2d0459c87d29777 0x5c4345855100ee 0x1f6c2a081750fae))))) (q (q (q (q (w 0x2ae423340778e46 0x15443a687d30e5e 0x7fc0ba84f70af6 0x5bc0b881d500ce) (w 0x12d44fc4b398a82 0x137c2128b3893f3 0x3c303850d0a16 0x1dc3ee85570fa2)) (q (w 0x5bc2ae87c30f0e 0x1c8c2a087d902ea 0x26bc39a40778f9e 0xb6c0dc80eb0e47) (w 0x7e259cc2e3052e 0x1cd25e1c191005a 0x2f0e5e18bc58206 0x324171807705a2))) (q (q (w 0xb5c0298722978f 0xa5c59c80c9178e 0xb4c5e14b3985c6 0x2ce417180770192) (w 0x118447087ce85a7 0x15c42c682850b8e 0x5d40b88a670a56 0x64c3e885430c0e)) (q (w 0x187c3ee80770fb2 0x2ce431087d30f9a 0xcb41b388e69787 0xa5c3eb8bc30576) (w 0xb4c59c85e305c6 0x96c02d81fc9787 0x35403b838f021e 0xc1c5e187c70f0e)))) (q (q (q (w 0xa5c59c85e30576 0x92c0fa4bc385c6 0x2f261bc82d4978f 0x32c39a4bcb8366) (w 0xdcc16a83050372 0xadc0c58bcb042e 0x17b41698bc3006a 0xb8c14b87d71672)) (q (w 0x227426087ce85a7 0x245c4b287db0f4a 0x2ce618386070fae 0xde416a81011789) (w 0xafc0c88b390366 0xb8c14b861b057a 0x1f64169862f0fa2 0x404081872285a7))) (q (q (w 0xa5c16987dd116e 0x2cf424742d385c6 0x2aec3ed89cb096a 0xafc2f882d30e47) (w 0xaf4183861f0fba 0x2ce63ec82970bc6 0x2f0e2c689c70ed1 0x28dc295825b04d2)) (q (w 0x5d40b88b390f8e 0x2edc10582d30f86 0x2ce63ec86210fa6 0x171c1fb85130d0d) (w 0xf5c3b48475016a 0x754296826900b6 0x5d40b78171146e 0x1c8c3e34bc58f86))))))))) (q (q (q (q (q (q (q (q (w 0xc1c1698077178a 0x924391c7d9176e 0x17c4105825304a2 0xa5c2f182bf057a) (w 0x18843e9861f0fba 0x135c24b4b399672 0x7044de4bcd8d12 0x92c12a8bc4937b)) (q (w 0x9441248bc484ab 0x26f43e9825505ae 0x1f6c3e88abb0f8e 0x180c3028607057e) (w 0xb4c59c829713c6 0x1f1a12ac7d900ee 0x96c03b89e3178a 0xb4c3e18b39146e))) (q (q (w 0x2c92301c297057e 0x96c3eb87cf0982 0x1c8c23b85e0964b 0x1e9459287dd0c4a) (w 0x180c55d833b0fb6 0x82c0b982bd057e 0x28dc12d829713c6 0xb4c3e1825502ea)) (q (w 0x186c128824f1672 0x180e4f189c684ab 0x180c0e082550fa5 0x75412d80670ed2) (w 0xa5c0b78171146e 0x2ce43c382d30f86 0x1f4c4de87d084ab 0x278c12a85470a92)))) (q (q (q (w 0x1dc3ec82971672 0x272212ac2d30f86 0x1c8e14b86038c42 0x14ac033825b1785) (w 0x5c407b810b146e 0x151c12a80d502ea 0xb4c3e187230fa6 0x162391cbc90fb2)) (q (w 0x2726296805b07ae 0x1cd2391c7230f0d 0x1c8c0df80f301d6 0x2724087425584aa) (w 0x5c408480f7011e 0x3ac39a81bf02ea 0x151c3c380d501e6 0x1c8e16987c30fb2))) (q (q (w 0x1f442b886070a15 0x166c23a89bd0b8e 0x28dc12d82690ed2 0x2726310817502de) (w 0x15243e8859b1379 0x27263e986211392 0x1f0c03b87d90e46 0x95417087c705a6)) (q (w 0x2adc1e587d08e47 0x11d42e383f70ae2 0x16c1eb858d0ed2 0x14b4295825b04d2) (w 0x5bc0b88a3703aa 0x2edc592c7d902ea 0x1c8c16987c300ee 0x1f6412a82e10f8e))))) (q (q (q (q (w 0x95417087c71392 0xb4c3e180770fb2 0x1c8e45c87da84ab 0x12d44b049c98c0a) (w 0x137c3e74b398a2a 0x1f743128673176f 0x625e1c58d0b2e 0x15fc39a82170c76)) (q (w 0x241c28a819d0332 0x186412a87d70796 0x14dc1f085390386 0x1dc2a487d10a02) (w 0x1f642a387d30c42 0x1f725e2c2d30f86 0x125431284d7130e 0x2f1430084770bc2))) (q (q (w 0x5cc5e1853707ae 0x14044e4862102ea 0x18643e685470fa6 0xb4c3e185490fa2) (w 0x1c8c14b87d900ee 0x1f4428080770c32 0x1f0c2a387d30a92 0x1f42391c7d905a6)) (q (w 0x40c5dd49c98afa 0xcb417082970c36 0x125a5ddc2550fae 0x1f745db88bf917e) (w 0x11d42e3858d0b2e 0x2eec3e38b250fa6 0x28dc12d807701ee 0x7543c380670ed2)))) (q (q (q (w 0x1f0c391816f02e2 0x27e427a4bb785a6 0x137c30a89170ce6 0x9543eb87cf0d26) (w 0x165c3ee858d0b9a 0x19c3b484750b8e 0x96c0b7817103aa 0x1f1c59287d3146e)) (q (w 0xb4c3e187230f0e 0x2bf43d249f980ee 0x1f4c55c84f709ea 0xb0c1d2862102d6) (w 0x1f240ba867706b2 0x1da451b825b0faa 0x5c40ea878700ce 0xb4c3e1872302de))) (q (q (w 0x9543eb832d05c2 0x199a5e2c9fb0fba 0x189430d87db1616 0x1f3c26f8bc50c46) (w 0x27e419689fb0fba 0x27e612a87d7176e 0xf5c2898b5109ed 0x299c30d8925147e)) (q (w 0x137c5e285cf0bae 0x2eec4fd87dd0f9e 0x95403b87d7065a 0x5bc0b881d500b6) (w 0x15c416987c30e46 0x268c2c94b5193f2 0x13d420e867315c6 0x1f6a4d1c4df09ee)))))) (q (q (q (q (q (w 0x272630286071392 0x11dc300893b0d25 0x135c45687dc976f 0x2edc2f084950c4a) (w 0x2f0c2e5853707ae 0x15f428082170fb6 0x272453386190b02 0x2c943e984750c42)) (q (w 0x27e42b88b510f8e 0xa5c0ba87d702e6 0x28dc12d825500ee 0x7543c380670ed2) (w 0x1c8c0b781710fb2 0x1de3e682d30f86 0x1cd212ac067021d 0xb4e00980170032))) (q (q (w 0x1c8e2cb861d1301 0x7d223ec6f908f9 0x135c34247358316 0x189426f86729393) (w 0x2c962bc864a93f3 0x2c025a8c61d0d05 0xd944e041b7836e 0xebe5a783af065a)) (q (w 0x143428585730789 0x18340ba816f000a 0x23e2002c0770f8a 0x2ed43e248f986d6) (w 0x96c51b49c180ee 0x157434787c3074e 0x150400487dd06d6 0xaac18389c10f8e)))) (q (q (q (w 0x5bc03b87c50c1a 0x12442964b0182e6 0x107c28084f30fa6 0x19242b885790a2a) (w 0xf2c24784b50f9e 0x1c9400287d10c2e 0x11dc0ff81710e1a 0xabc06a81750bc2)) (q (w 0x1f14306816f02e6 0x124427a470d80ee 0x145428087d30a5a 0x12d43e786490ae2) (w 0x5c430b83cb091e 0x1f14306847702ea 0x132c169472580ee 0x13d2169c7d709a2))) (q (q (w 0x1c2c37a87cf09ba 0x299c2b980050c8e 0x1f543e487250fa2 0x3540ba85e108f2) (w 0x5cc30682af0556 0x2c0403b87c502de 0xfac47f40058fb2 0x1f4c3e181bb107a)) (q (w 0x185c3e885430a92 0x23fa392c48f0bce 0x1f4c3e181bb07e2 0xf2c3e885430a92) (w 0x6ec58447258e4a 0x150c2a487d30f86 0x16344fc87dc94cf 0xa142e685c70d1e))))) (q (q (q (q (w 0x14043e985470f86 0x1f4430b83cb0a2a 0x11a4324857114ce 0x1c9425a82d30f9e) (w 0x5d42f08477000a 0x1e9406a89c10f8e 0x5cc30682af01be 0x2c0403b87c502de)) (q (w 0x123a169c7870fb2 0x2ce2533c6170796 0x150c3e887250796 0x18843e98b01000a) (w 0x35416985e30bde 0x11dc0b787d9055e 0x1dc3e2860d0bc2 0x27043e3817302ea))) (q (q (w 0x299c2808b38800b 0x1f4c3e886170796 0x18342a085470a92 0x9b2169c0770f8a) (w 0x28dc10181ff0e1a 0x35416981d500ce 0x178423b87d9055e 0x5d403b87c50c1a)) (q (w 0x1f0c0b7817102e6 0x27043e3800505ca 0x297c3ee41ff8f0e 0x1da40b581ff0012) (w 0x28dc0ea825b00ce 0x37c18387a505a6 0xaac3e187d901aa 0x5c400282e5055e)))) (q (q (q (w 0x18342f0847702de 0x5cc0ba80770f8a 0x163c389c10f8e 0xa1415583071499) (w 0x1f14306816f02e6 0x1e9431287dd00ee 0x5bc0b982ab064a 0x1f1c03b87c50c1a)) (q (w 0x16745cd40099382 0x160434786c883ff 0x185c1e585010a2a 0x1f4c3e8861d0b2e) (w 0x1f1c3ec85470a92 0x1f5c00487c31382 0x150431287dd0c46 0x1da40b58af68013))) (q (q (w 0x28dc0ea825b00ce 0x5c41b582e50f86 0xc943d2878702de 0x5bc0b982ab060e) (w 0x1f7403b87c50c1a 0x27043e380090c4a 0x135c57d4171800a 0x80e1b5861f092e)) (q (w 0x59c3e188b30749 0x41446b8a69053a 0x1e1c1b5820301ee 0xaac18383250f4a) (w 0x5bc3eb8173055e 0x188c03b87c50c1a 0x2431287dd0bae 0x5c400289c10f8e))))))) (q (q (q (q (q (q (w 0x2614e82d6800b 0xaba0b8c30711dd 0x1dc3e2816f02e6 0x9b618383a68407) (w 0x198a169c5f7091d 0x167c50246c989a6 0x11e431585e08e1b 0x1f64304817502e6)) (q (w 0x131a0bac0770f8a 0x26143e74725883a 0x10ec2eb89248ed3 0x1cdc37a87c395c6) (w 0x5d427b8725083a 0x1f2426f820301be 0x1f1430480050faa 0x1da43ec878700ee))) (q (q (w 0x80e31089bc82eb 0x27320bac1750f9d 0x1a2c3314769853a 0x37c18387a509a6) (w 0x1f7431882af0556 0x5bc0b9878702ea 0x182400287db0c26 0x1603b87c50fb2)) (q (w 0x17f424d89c5117d 0x188416a82d701ee 0x11442d5407789be 0x5ce2e285cd02df) (w 0x13fa002c0050f99 0x1a2c39141758772 0x1c8e1718a1489ff 0x27aa3c3c54313ed)))) (q (q (q (w 0x150c56e47a58a86 0x1ace14486b28f8b 0x2b9a3e3c61d1445 0x154c45a47c98c22) (w 0x1f3e2b089a48f9b 0x1ff20dbc553036d 0x18c442447d18c1e 0x1f562a18ab68fa7)) (q (w 0x22aa3ebc60d1201 0x187421647d995b2 0x1f6e20e8a84885b 0x28ca3eec61b1645) (w 0x1a3c1d747fd8c2a 0x21263478b12875f 0x1f92455c61b16d5 0x185458147e58c1e))) (q (q (w 0x1bf630586fc9167 0x141a45ac21b15c9 0x187457a45078c8a 0x10b6205842c8c8b) (w 0x22d237ec41d0df9 0x152443448b58c16 0x1d43bf48698a8e 0x1bc42048ef8fe6)) (q (w 0x62c56249018fe6 0x5fc307850c934b 0x37452a49bd89fa 0x17dc5c049c1800a) (w 0x134c3318665159e 0x2c124fbc0f10692 0x172c2d08a158032 0x68c0f781e907da))))) (q (q (q (q (w 0xaf410b80370862 0x18d43198231091e 0x19942b785f70bf2 0x3c41a488dd159e) (w 0x26f20f7c61309a6 0x182415648dd8a86 0x8c21283c49447 0x1c8438783c49467)) (q (w 0x29560c282ae946f 0x29a60d6806103a9 0x2a162c282830b99 0x199255bc72f0e99) (w 0x3e424c4acf8862 0x187c54e4add88f6 0x9ac37586ee953b 0x1a345a846eb800a))) (q (q (w 0x21b457946ef8c62 0x2b9e30f860095cb 0xd1c3324af38c62 0x2fc54c4af58b0a) (w 0x2bde002810f021a 0x1fda57dc0f9092d 0x1d042734b018a92 0x3cc58b44e78dee)) (q (w 0x1d041f4848e8e83 0x1d9c26087808e83 0x1424111857a9607 0x176c2e88b058a1a) (w 0xda417282d49627 0xbbe14b82ee962f 0x2c8e31584e30ce5 0x1b1a5a7c71b07bd)))) (q (q (q (w 0x2d4600284e309ca 0x2dae2f385fb091d 0x107627b841d09e9 0x26ea4a7c005129d) (w 0x1441849bb800a 0x237e00288de9063 0x1a524d6c0051359 0x1434c4695800a)) (q (w 0x1a9600286a48d33 0x1a8234dc0050d35 0x1437346a1800a 0x1ba600286e88dcf) (w 0x1a7a371c0050dc5 0x1436f469f800a 0x82600282088dbf 0x299251dc0051475))) (q (q (w 0x143634a65800a 0x2a8e0028aa28d8f 0x2a3a490c0051241 0x145224a8f800a) (w 0x2a660028a98948b 0x291a565c0051595 0x145744a47800a 0x2a5e0028a9695d3)) (q (w 0x119a002c0051059 0x1bdc363872b04ce 0x1be637c873884cf 0x1a84373472b8e4a) (w 0x21340bf87e68e73 0x171c22e80b4905b 0x15ea05ac585045e 0x13f44de850b084a)))))) (q (q (q (q (q (w 0x85a22ec17f0c1e 0x17e431a82db0366 0x89c2e34b818bda 0x1a543544b9b8462) (w 0x1a8436846a980d2 0x1b5c0d74bb58312 0x5c3b04bb78dc6 0x2eee43080190026)) (q (w 0xeaa5e1c6a50805 0x5240a04bc582d6 0x10bc5674149827e 0x2b3e0bf82ae885f) (w 0x7d2386c70d1699 0x13125e7c1fb005e 0x2ed25e8c6f50e6e 0x2ed615582ad004e))) (q (q (w 0x231a5e9c19b0a31 0xb8c4ab48c78d32 0x137426c872097ab 0x2f6611f859297af) (w 0xb5446d81b3125d 0x2f6e4748688925f 0x26ba5d8c6211761 0x3cc2474bdd85c6)) (q (w 0x17f41824bdf8c36 0xa143f84be18bea 0x15345c74be38a92 0x2e3e2b685690c2e) (w 0x22245f2c4df05b9 0x1df25f3c35906e2 0x2f9c4af4be98512 0x105420584111776)))) (q (q (q (w 0x15bc309866097cf 0x2f9c4424beb8ad2 0xe461cd839117d6 0xe6e5f18b8f10d9) (w 0x5dc0bf851910d9 0x14dc0d483e903a6 0x15b42b4856b0a72 0x2fae34f870a97cf)) (q (w 0xf7a5f6c6211441 0x28b25f7c7210e2e 0x19825f8c5e30be6 0x2fce2b4856f0c2a) (w 0x14525f4c06717d1 0x15b42b483cb0c2e 0x2fde436855717eb 0x15ac1c8861f0d01))) (q (q (w 0x2a625fcc68f0ade 0x2fa40ec4bfb81b2 0x2ffe5f487f097fb 0x300616b8b5f05b1) (w 0x2fdc2a2825b17f9 0x13044304bfd8fe2 0xc1c19d89cb0f76 0xb5a601c1770576)) (q (w 0x2d7e14b863f16be 0x5dc6018ac51109 0x2fc40d14c03852e 0x178c6018bfc980b) (w 0x14841c8821316be 0x102c208841516e2 0x2fe64408bf91112 0x96c0ec8bff0f39))))) (q (q (q (q (w 0x1fc45fb817f0a8a 0x2fe65fc880917ef 0x2fe45fb82e11011 0x256c4644bf7850a) (w 0x75c0ec81a902fe 0x2fe630e868092b7 0x20241cd892d15c9 0x126c07b863f171e)) (q (w 0x6a40dd83d70fe2 0x96c31085390a6e 0x220420a84110816 0xe445fc888909be) (w 0x15ac2b688530ade 0x10545dd8bf710ee 0x21821cdc40b0822 0x3c4044bfd89be))) (q (q (w 0x2d3e3528b4e97ff 0x21da601c6250c91 0xe6e1cd8bf70aa2 0x25ce16f83d712e5) (w 0x1eea603c6210a7e 0x256a604c885170a 0x2e3c5728be317d2 0xe6c1d0825b0fe2)) (q (w 0x22045fb88770722 0x102c208841516e2 0x15ac2b68a208723 0xe4614283908737) (w 0x102e28b8a350a29 0x2d324adc47b0bc1 0x199c4424a218c3a 0x186c3004be3896a)))) (q (q (q (w 0x2fa62b6856f08ee 0x175c44b835d1345 0xf5c42984df124a 0x25c29089a39112) (w 0x207c107828b10c2 0x261a5fbc2130722 0x261e2b5856f09ae 0x2f9c404829717d1)) (q (w 0x12545c7886d0a92 0x96c5fb898710a6 0x2e3e1eb88810fe2 0x14845c7861d1345) (w 0x84c107828b012e 0x268e4308391103e 0x5840b18165023d 0x15ac3108536823f))) (q (q (w 0x22124d1c9a30ada 0xc1c18f880917e6 0x207c12d838f12aa 0x15444d14b8f8722) (w 0x15bc309865e9347 0x15ac5f64be78ad2 0x268e4d185510ada 0x2f8a5f6c3590719)) (q (w 0x218426f84f505ba 0x178c2b4856f060e 0x207c12d838710a6 0x24fc40f4be38722) (w 0x12d44c24bf38722 0x2214333886117ef 0xc1c2b4856f0632 0xb5406a89509817)))))))) (q (q (q (q (q (q (q (w 0x302c40482e3057a 0xd643ce8bf3060e 0xe4440f885317c6 0x123a5f1c5f30bc6) (w 0x187c44449d193a2 0xc646044be397c6 0x15a42b78307062e 0xe4440f8bf31813)) (q (w 0x303614b82d69817 0x1802607c61b1011 0x15bc14b82ef090a 0x9c0c3456d8ada) (w 0x303c183856c9823 0x302c4048be317e6 0x884112850a8adb 0x150c5fa886c97c7))) (q (q (w 0x302e12386c697e7 0x303e18483150dd1 0xc609e80310275 0x237a609c5eb05ad) (w 0x237a60ac28f0522 0x157c492878708f6 0x40c02c4c179072 0x1b8a60cc06d0112)) (q (w 0x1a6c4f58c1b8b22 0xf6c38480bd11be 0x60460b83d71832 0x181c27e850d02f6) (w 0x157c5fa83cd10da 0x84c107828b1072 0x1fc42a384df15aa 0x22042b689a310ee)))) (q (q (q (w 0xf0c1c8881f10c2 0x12044cf8918982f 0x1c438489850c26 0xfdc60c80a7015e) (w 0xa2c23a85c30d26 0x15ac2b48213041e 0x1054208866b09de 0x305c1c888610ada)) (q (w 0xd6408f40a790a6 0x540448897015f 0xf5c1f38055124a 0x214c27784df014e) (w 0xa2c20a8411042a 0x15b43358213041e 0x29e43083911346 0x2fd459684fd10d9))) (q (q (w 0x13d420e84b71526 0x21dc41c855f09ee 0x1a2426b811f9346 0x1a2c442861f06fa) (w 0x15bc2a384750b86 0x268c43b85690ad6 0x222443080970fe2 0xe442b6828b014e)) (q (w 0x29e4408213041e 0x15bc30f837d0d01 0x15b605385c10ad6 0x24660c386cf0dc5) (w 0x305e2f185f30575 0x15bc183831913b1 0x2fb416a49d98ad2 0x30661c8881f04b6))))) (q (q (q (q (w 0x2fc460ec307071d 0x96c08181010e12 0x306660c8391103e 0xb5a60fc07b0165) (w 0x96c60c8c2197da 0x125a60cc391103e 0xb7a5fec0f717fa 0x96c5f48bfd17da)) (q (w 0x22241c8881f10a6 0x24c43844be98ada 0x45404480a5060e 0x5740b0838f096a) (w 0x59443084ef130a 0xb241668b8f0f76 0x7c414585c117d2 0x1044109820f1832))) (q (q (w 0x207c053825b082a 0x214c2b688890722 0x178c4ec838e814b 0xe4440f880904b6) (w 0xba2164c0a70b82 0x96c1648c2103e2 0x29c1c8881f014a 0x5fc2ab886c814b)) (q (w 0x202430489d90556 0x29c3f885c1052e 0xa341c8881f1102 0x29c2ae80a50bd6) (w 0x1340f181c4814b 0x13bc057838c814f 0x105420882150cd6 0x207c107828b04b6)))) (q (q (q (w 0x14402980150722 0x268c10980a5038a 0x170408f888480a3 0x261c1be86810d16) (w 0x218430f856b0ade 0x1fc42a380511112 0xe44145809710ee 0x14610989a3041e)) (q (w 0x3024404861b17a9 0x76c12d838f060e 0x2940288391103e 0x7940ed851880a3) (w 0x1460288880812f 0x1b6a052c6250c95 0x2be07c8aa10d42 0x26ea08fc4df0ced))) (q (q (w 0x5dc15441db896e 0x79626087ba83c7 0x7c60bf860f0555 0x15ac2b7861f12e1) (w 0xb262ae85c4842b 0x171210ac68f0429 0x15a42b585c907e6 0xd40cf42cd80a2)) (q (w 0x13dc26f88528723 0x1441f9c5c708c2 0x85444485690ad6 0x10561708b5e8823) (w 0x104640f841110c1 0x15b62868b350a11 0x2f605e80890e11 0xc1c19d81e51395)))))) (q (q (q (q (q (w 0xa3c15541e59102 0x170607b84968adf 0x1c26270858f0ce5 0x24c615780e10789) (w 0x1a6c4b8c0651311 0x20e438789310522 0x12dc27a493182fe 0x24c458387211347)) (q (w 0x23743ea8a690ae6 0x1c2441c855f02fe 0x222444086250c0a 0x305a498c81f042a) (w 0xd641708b5f180a 0x79400784df05ba 0x1fc443b89311012 0x155c2ae855110da))) (q (q (w 0x218444284110a82 0x85444482cd0d22 0x1e74109820f103e 0x83e0148ae883cb) (w 0x2c3c0d48aa7148d 0x85634f87468427 0x10460bd826303b1 0x13f43e284931541)) (q (w 0x142406c8b34903f 0x1741e286a50a1a 0x207c0868109003e 0x1b4436d870f10a6) (w 0x2ae438e84030e42 0x2fcc5fa886d09fa 0x13e427b84b7097a 0x220430288390abe)))) (q (q (q (w 0x21dc30e839a8e1f 0x2184349877d0e1e 0x15742e3846108ea 0x1442b4856b038e) (w 0xd821cdc63d0702 0x75c1c6830d0356 0x151c1348067071e 0x2a6445786a48e1f)) (q (w 0x43408780bf0f8a 0x13f444085471072 0x2e405e86a4903f 0x20e402d806500c2) (w 0x207c43640bd80a2 0x171c52d80bd0aae 0x1c3c3be847502ca 0x137438e84030e0a))) (q (q (w 0x12f426087bb10a6 0x15ac27c84f7096e 0x14441c85690abe 0x1c3e44086050cd6) (w 0x4343e28af711b9 0x261c10988a6903f 0x207c404861f052e 0x43c07b87c5017e)) (q (w 0x22042a38839021a 0xc645ff421390da 0x12dc27a864d09b2 0x84c0338a930c4e) (w 0x21b427e86fd1572 0x1c3c23085c70aae 0x15a42af856b0a8e 0x220430280511072))))) (q (q (q (q (w 0x11844c384f68427 0x21dc30e85510b8e 0x15a42b586930426 0x1fc431e838100a2) (w 0x24840eb42138736 0x20e42af86a111be 0x10443e280bf157e 0x13f4440810d021e)) (q (w 0xa7c08089968737 0xf6c3c3470f8902 0x84c4304809835a 0x84e16681e50f3a) (w 0x1ccc0b28a5b0179 0x1df457e84670f76 0x13dc20e839b00ce 0x157c26f898515aa))) (q (q (w 0x13f455c86071072 0x154443b855710da 0x15a42b580510b8e 0x22243f888531102) (w 0x221443081e50d16 0x2b2a05ec79d0426 0x43c02180250852 0x19c04f80a103ae)) (q (w 0x1df424f84e104d2 0x118423a84f909ee 0x1fc441c855f017a 0x21840f2868b1112) (w 0x10e3ce8213110a 0x15ac021854107e5 0x1a2c44480510ad2 0x10e109888510c2)))) (q (q (q (w 0x218427c84b517cd 0x15ac02185c908c2 0x84c44280510ad2 0x15ac2ae83f28087) (w 0x143204fc0510ad2 0x27c44440a1804e 0xb2444288610d16 0x15a42b582130086)) (q (w 0x90c374404380a2 0x27e0d482d680a3 0x2f608780650d41 0x1a920f2c47b0d35) (w 0x192a109c0f901f6 0xe22164c6290622 0xd6c37342cd86b2 0x1754295439b86ba))) (q (q (w 0x10a625e8b0c87e7 0x100a2afc3591391 0x91c295456989b2 0x69c0fb456b8482) (w 0x18407d810a8efb 0x10402481d68f3b 0xc6c1cd41d787be 0x1a941ed84988f77)) (q (w 0x229c3e047f18426 0x1b9637285e0903f 0x20e63c384430b29 0x2c6a429c4a30bc1) (w 0x139424a88618886 0x115c04483e690db 0x125243bc3f70172 0x11040eb4881975e))))))) (q (q (q (q (q (q (w 0xdf427f41d78932 0x22262ba864a910b 0x238a457c33d14a5 0x6c2498c1c10b36) (w 0x261e0ea81d90476 0x7524cbc06703b1 0xdc437740498092 0x272614b88a68ddf)) (q (w 0x18a432549d9911e 0x28261708a0894a7 0x20924e4c9c91049 0x149c4964aa7953a) (w 0x2bf645b880e957f 0x5fc586c3170551 0xa563508294966b 0x1086210833f1419))) (q (q (w 0x2e3e18a81830551 0x1732444c31d1111 0xc345294be78aae 0xff61fe86e297d3) (w 0x14ea4f4c04313d1 0x2be416c4bed8386 0xb625f9c5ed0c46 0x2bc25fac04306c6)) (q (w 0x9c0ec4af1803e 0x15942f04bfd803e 0x154429e4bff8ace 0x301612f86e28a7b) (w 0x30260bc83150551 0xeaa60cc62b0805 0x22402c4c218512 0x309655d878a9847)))) (q (q (q (w 0x18b631682ed0ced 0x152c2cb8501123d 0x30a630f82de984f 0x23a25a0c0431681) (w 0x30ae61488e98086 0x1462132c2651809 0x15ba602c57d0aae 0x914043456f8622)) (q (w 0x9162ec8648810f 0x203c4018bab1019 0x30be1478920985b 0x2842618c68b1539) (w 0x15f4158830703c6 0x244c17b88ce83c7 0x145411685ef141a 0x15f43088557180a))) (q (q (w 0x233e021863113ae 0x752024c0410091 0x12424c8045007a 0x1263488816808b) (w 0x2ee2619c69b0e95 0xdac52e4bb98066 0xc841544a5d8c3e 0x6ac2974c3582f2)) (q (w 0x187c1b58682986f 0x203c3fc86311873 0x30f62fa85149877 0x30ea61fc5ef0a29) (w 0x30ee40787f90d1a 0x67a620c54b0a29 0x48c1c44c438b12 0x31062808c40988b))))) (q (q (q (q (w 0x85a1b2c04306c9 0x10c1b142178086 0x1ebe02187ae86c7 0x249a4acc04312b1) (w 0x10c4a149278086 0x1a76021869c9287 0x259219bc043066d 0x10c19649658086)) (q (w 0x26ce02189b2865b 0x250249cc0431271 0x10c4e149418086 0x28160218a049387) (w 0x284a48bc043122d 0x10c4ff4a138086 0x27ce02189f293ff 0x4a46dc04311b5))) (q (q (w 0x10c11540138086 0x9ce02182728457 0x6200bc043002d 0x10c37d40198086) (w 0x2abe0218aae8df7 0x29e2459c0431165 0x10c3ee4a798086 0x2c460218b108fbb)) (q (w 0x21221d7c043075d 0x10c50048498086 0x112e021844a9403 0x1bca5d4c0431751) (w 0x10c50a46f38086 0x2f6e0218bda942b 0x1c324aec04312b9 0x10c497470d8086)))) (q (q (q (w 0x10e0218b80925f 0x1fe440786ef1009 0x2e0653788828ddf 0xb52623c0130ec5) (w 0x30ec4064c498206 0x9dc2cd89c69877 0x643a44c4b8382 0x6400b875c989b)) (q (w 0x59c3b34c4f8026 0x1262527ca4f02d2 0x18644ed4c5187ae 0x1eca4edc1930ab2) (w 0x6cc1964c5382ce 0x29342cf89b298ab 0xdc434782850d0a 0x6400b8c4698af))) (q (q (w 0x31662c08516988f 0x146262dc559031e 0x31762ac818f0b02 0x283630f88e91419) (w 0x317e1b182850749 0x1cfa424c8490891 0x2122630c0130032 0x289a424c33d0d1a)) (q (w 0x289e4658a05050a 0x2dba631cb211425 0x319e48b8c6586fe 0x27fe30a89ff05dd) (w 0x85c14e81430609 0x2ac4550492f925e 0x31a618c86529563 0x3132635c5d90555)))))) (q (q (q (q (q (w 0x1b9a626c013002e 0x1e9a636c309062a 0x4043a14c6f863e 0x31ac3264c718206) (w 0x31d627e850c98e7 0x1b1a467c68b119d 0x319c1fc4c77862a 0x15740fd4c678d16)) (q (w 0x23a45994c79850e 0x31ee02e810c9667 0x31f6138827d042d 0x85a63fc55d03ee) (w 0x4ec03e8c81822e 0x2f52641c3370282 0x85a642c6190326 0x24ba643c37906e6))) (q (q (w 0xdac1d3826f04f2 0x114c22a867e925f 0x13b452b4c8987ce 0x167c2e44c8b89d6) (w 0x6400b801a991b 0x8b43324c8f8026 0x13ac2768bba9923 0xc540c182aa9927)) (q (w 0x26dc1b488d6992b 0x9f42e249b781ee 0x318264bc5530b2e 0xa5c5d84c61802e) (w 0x326e0dd88c89933 0xb5408181010e89 0xbbc48b81b306f2 0x3122391c6150e46)))) (q (q (q (w 0xc1410b4c9d8372 0xb543a281b30196 0x62c6438043193a 0x185414b8bd5145a) (w 0x321c47340438e46 0x10e0218347122e 0x23b60c9855b11d9 0x1d8264fc27906c5)) (q (w 0x1d7a650c1010206 0x62c6434ca38202 0xaaa652c91717aa 0x2f641c34ca78446) (w 0x252410b4ca98cea 0x29ec1c34cab990e 0x15f43088c3c995b 0x7d2657cb450ab2))) (q (q (w 0xeaa658cbcf034e 0x4044204cb39622 0x3ec3504cb58206 0x32e65df832c996f) (w 0x2ef60c58bbd182d 0x32e265dc36311cd 0x63c4b64cb9852e 0x31e603a8c78997b)) (q (w 0x14c265fc59b0a71 0x7ea298c2171276 0x20d20dac271036a 0x1ac5314cc189d6) (w 0x298e34d8bd680d7 0x1f363e683eb036d 0xae414c818b042d 0x9ec0354cc3857a))))) (q (q (q (q (w 0x9ee1ec849a80d7 0x33163d483430ff1 0x1a22663c59d1069 0x139424a45a98b52) (w 0x6e44204cc987b2 0x15fc1e485189997 0x33062768cc0999b 0x26cc19f859f0d39)) (q (w 0x32b61ae8cac999f 0x9ea668c3d70929 0xf3c28c427b89ca 0x146a669c55b032a) (w 0x14b266ac5e30bde 0x40c3a44cd7807e 0x8542bc4cd98202 0x25261bb8948842b))) (q (q (w 0x173266dc37905bd 0x60c3634cdd88de 0xf6c1ec8bc299bf 0x338e04680b899c3) (w 0xab415783150311 0x339e130838c99cb 0x18742d2837f1301 0x33a603182129303)) (q (w 0x85a675c0631311 0x17f414e8ced997e 0x33be3108c8705be 0x2232678c0210551) (w 0x33ce26b84df153a 0x33d62c28363074d 0x24ba67bc2e5050a 0x33e61728a270c62)))) (q (q (q (w 0x2abe0db8337155d 0xea267dc3370cc5 0x327e0b38943193e 0x1f4267ec25b03b1) (w 0x142a67fc6650ae2 0x116448a4d0182fe 0xaa2681c6310d02 0x30d44184d05860e)) (q (w 0xaa40b887e49a0f 0x34262cc88e282e3 0x33ba685c58506c9 0x33d43304d0d8382) (w 0x343e116819e99eb 0x344627f8d0b1185 0x20d2689c5990b95 0x310c28d4d158956))) (w 0x1712621c6110a2a 0x28042cb84ff1a16 0xf3c0ce851a9a17 0x79f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19275956037725488262696618093675855876),(4,1107989974488645798),(7,8412530502476195242009),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(24,8117414157133615939717),(33,76471642469111448349098048),(34,3837314625581896466439),(36,141304223498304),(40,15089936610131060293671),(53,6383334645811997974663),(59,69822476674246443893792855),(67,1216014784571498502),(74,113260906021007),(75,8707894634869595381927),(79,1107989974287269927),(80,35062686146509020650971141),(82,572025879938302012),(83,1035925232752582793),(87,141574580437447695475963824553650510938116),(90,5132024096773881398442093855252616),(94,122406174390860263559675910),(97,7674638254519052542072),(137,932341890627543180),(141,991299),(143,572024229395619902),(146,131404458352762),(164,8228238752157111845004),(183,1144045712428376238),(184,5192923322689463487414233655967764),(185,77380624464302782478155950),(186,224307217989731),(195,10773132750418941878276),(196,10773348923201055662084),(215,1324083581899038726),(216,1324114368627269638),(218,8560118008751278063751),(219,1108012515215138985),(235,6612323053149729590709282486427670),(237,21104030009139818081447655068085469228),(241,77380587539282838314983444),(242,14647106653327127003140),(247,1153060608130064541),(248,454896551270432809),(255,1153061707910340784),(257,1071984270167023791),(260,1806001728584532012),(263,20856405592772658254225414),(265,15089828501747556081668),(266,32947139744644019507281964),(267,12483674284),(277,77380587606836832189685934),(290,563013732344234035),(298,22541666254865),(306,14610298719827592028177),(307,17614096561584327188230061121174118446),(310,9445602264933327044669),(313,106115355779217),(317,572013783364001814),(319,69825498669118),(330,19949416080169151068422148),(340,32988905898004),(344,1153060608197492924),(348,846777897163456660),(353,1107989974287294614),(356,563013732343963701),(358,12818325564),(361,1130537661654139028),(362,104465954029718),(366,69827377741886),(375,1098981675319500948),(384,9076897086833086128283),(385,9445602263833614090415),(404,1153027620096876720),(405,1148557009576755388),(406,106115557138606),(411,139100905914525),(423,9298023808193998979227),(424,1135012671898681500),(426,1135011022027219100),(427,648571125651152905),(433,12953575596),(434,140200686117036),(438,495453140528439366),(456,810742502202318997),(461,14905541226988472623148),(471,1148524020201070752),(472,80273342496835),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(482,178125984538628),(487,9003056068993060610181),(494,1468220762757849094),(495,1468229558850871302),(499,126457663250566),(505,554003234286264358),(508,1148557007965880501),(509,184724061036560),(510,32040297616812779986280454),(513,15053020595190753755202),(515,112709740839044),(517,604186074354943536044875022504),(518,113809252466820),(520,3837377666631099293704),(521,120406322233476),(522,74357424277872794473447592),(523,12953395335),(526,6510329933),(528,77380661402821426129911965),(532,68725986926609),(534,140203236368577),(535,1153060606586691772),(546,38387453479846891496267846),(548,9445602264933595545769),(549,7121298999747664085137),(558,901257829137551587253078556713),(574,262470492332655769768214151186),(582,73752629344685452112052388),(595,269902968788186869195566759980),(627,311992929976338370547801489474),(628,1837529677708247086),(639,140204712976574),(641,15436906723),(643,37782953708079925550268453),(652,1062977070777794724),(655,1071984270166614182),(664,9408686253839297642653),(666,131404995559591),(670,140203236311206),(687,1153061708312076351),(692,1010191112170186332089059213378),(693,468430992672546863),(694,5922750837791199965689772211765252),(695,563013729055580196),(700,1639370194458083372),(701,1639378441399271468),(709,1135037413527748780),(713,1648378493358686254),(714,1648386740299874350),(724,77078245480477032680243375),(725,1144045712428351662),(736,83019436843090),(756,70126147096801536703266948),(769,127005942497455),(790,69825297096763),(791,125906229469332),(799,1107991623957389462),(802,1148555359436914878),(808,37783433390984235126988860),(818,1153060608667254972),(820,68725987065933),(822,8523538499),(834,1153061708313116862),(835,125355601207437),(842,1751936540138848260),(843,869298094524989600),(844,1769950938648330244),(845,1787965337157812228),(846,77380550686333686760472748),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,7748447747163028619411),(852,19948751844240868136501252),(854,3252489),(855,3318025),(856,3350793),(857,140200686092433),(858,3350797),(859,3350799),(861,3252501),(862,140202632290485),(863,3350805),(865,8412508017467434606692),(867,262470492037476332793191841836),(868,9445872513900344737949),(870,3219749),(871,3252517),(873,3186983),(875,3252519),(876,1139538264442970281),(878,3350823),(879,1769972931565568044),(880,1787960941393371154),(881,1783483730447679532),(882,990388907945888489057095680018),(883,1819512527466643500),(884,1842030525603495980),(885,1176501089039917271056484411686916),(887,76472749255711231345950772),(888,1801509124409081902),(889,1148517422661345425),(890,14352044320389790793794),(891,14499618272979467206722),(892,12876304794493026664514),(893,1139538262027108497),(894,563007134804615245),(895,140204712566957),(899,3350847),(900,572024229798355023),(902,9408979023550479843517),(903,1286291),(904,3318085),(906,3187015),(907,3252551),(908,3318087),(910,14942340130748496445506),(911,69827377504315),(912,14610298737421724516418),(913,76471642469111448349081664),(914,12839492372788973019164),(915,3285329),(917,2515281262251981717995589676318748),(919,3318097),(920,3318109),(922,70124486754715918436475046),(924,262463237744553761983627837444),(925,80273342496875),(927,756685010740740136),(928,9003002015350359761030),(929,1026900988382969956),(930,864771401797632064),(932,1134987379439861884),(936,1143994578694602878),(939,80273342496854),(942,1035908187637710950),(943,80273342496792),(944,80273342496864),(945,810728206269186100),(948,1126004373065261213),(952,5172623582532897792158853896093766),(953,657604719426961424),(958,4706083583113257583045430704406660),(963,544992186539229222),(968,9445872477612233072813),(974,391835709247488007),(978,544996034964398118),(983,1040435979876663446),(989,122106193731489567728967709),(993,572010484829134927),(994,544992186538844167),(995,140203236540585),(996,1153060608197230779),(997,522471986157617172),(998,1108012514275614889),(999,15053034108739421585474),(1000,3984965149812410720297),(1001,77078282130749907755303060),(1002,544994935452770340),(1003,572025878662783005),(1004,8117432152838212714560),(1005,563017030409265229),(1006,828761849185288349),(1010,3984965149811403989012),(1016,1012666085185398941849200246788),(1022,633901773084911518939671339176),(1028,4464575992130506661895),(1033,3837377668281373466665),(1039,6567788573550718205980),(1044,1134992872366907445),(1046,1026913079789002789),(1048,19275956037725488262696618095085256710),(1050,119860593524856),(1052,906210194384828244073138995238),(1053,1044962122311188646),(1054,1044962122311188649),(1056,80273342496888),(1058,77380587633871627382128813),(1060,9408978994412817653929),(1065,4280086028997496553522),(1072,572025878461669447),(1076,1035953266741813289),(1078,572025877991931983),(1083,574473699137772625688639185032),(1088,98531217857769513719308294),(1090,17114833127),(1092,4612235521360380043309),(1096,463924093772251215),(1097,76473782525577637195653173),(1098,6383316631413488566420),(1099,69825297276990),(1100,51682885394454),(1101,1153061709319864540),(1102,572025879938170940),(1103,4279914870218672021529),(1104,373834506756661273),(1105,119858781192347),(1106,1067452076055625780),(1107,140199679279254),(1108,9408979022452780179644),(1109,66498668558093459783843974),(1110,1148553160883421371),(1111,1139514621720789020),(1112,1148557007965921461),(1113,9445872513896452366510),(1114,563007134804353069),(1115,140200082030742),(1116,1139544861714456802),(1117,101709120864280),(1118,7084378484502506225728),(1119,572017632124526614),(1120,1153060609606779068),(1121,9445881522748867313852),(1122,1026887242541228128),(1123,2435078316766309433348),(1124,1040435979876712614),(1125,9445602263833815359648),(1126,96113661366432238636785710),(1127,1148557008570138820),(1128,140203773083820),(1129,1148557009240989885),(1130,1098981675520925843),(1131,1148522370933604502),(1132,106115221495943),(1133,1148519071996018838),(1134,4464575992129231691817),(1135,2150190453584585897409895756611588),(1136,69825498636368),(1137,1071984270166769830),(1138,1071984270166769833),(1139,855785096015585430),(1140,17114325164),(1141,73752592446693705065463956),(1142,8449478081654274990216),(1143,75324599894032),(1144,15944596389893),(1145,7785354754355667026052),(1146,1144045712428294318),(1147,9445804950007913750725),(1148,9445881489759491399840),(1149,9445872504002324045993),(1150,572008835561537558),(1151,869295894495019144),(1152,657600871001948200),(1153,139652943691931),(1154,9371842310234642235534),(1155,127558718603428),(1156,522463190534496276),(1157,13540387581146570522690),(1158,274854729019115366590001463342),(1159,21103746043025664075431042373938323519),(1160,743151116342337574),(1161,9445881522749001547998),(1162,9445881522749001416894),(1163,139100905971886),(1164,262460819671553603842240454660),(1165,609133602755031908401267482766),(1166,1067421839351775292),(1167,9408911461862038323398),(1168,14905446628855839596585),(1169,4538421519069932724260),(1170,572010484829143110),(1171,9076897063741395484820),(1172,9224471042172615540923),(1173,137997232881726),(1174,3837377660034230853670),(1175,633902378359356468307539861665),(1176,127558852591791),(1177,77380034150470326601253037),(1178,1153052362061512877),(1179,68723839320117),(1180,77380550686333686760734924),(1181,140204578291884),(1182,68723839246384),(1183,11878801468),(1184,9445602261634255159453),(1185,1153027619828400285),(1186,10133643272),(1187,14026547292),(1188,9408839379524223475862),(1189,851249057237991516),(1190,22541666271249),(1191,314473646127153998484904353836),(1192,10133643284),(1193,4612235521359776161861),(1194,35737685065757),(1195,1098981675520925860),(1196,604184562976222497390690885782),(1197,4501528025423814213651),(1198,1040433780048076967),(1199,119860593524822),(1200,1067421839351775324),(1201,69823350833199),(1202,103915996954781),(1203,9224371956933029675165),(1204,1148538865957093533),(1205,9002839869819446468756),(1206,9335097462319832473764),(1207,69825297104947),(1208,29139809804293),(1209,74356280566222827522080855),(1210,9408965512754617868478),(1211,1148553160883396798),(1212,14966071388),(1213,7121298999747529801873),(1214,1126004373065261210),(1215,9999425558),(1216,1153061709319823535),(1217,1044961022799282309),(1218,69825498677335),(1219,88859885123832280323784710),(1220,29138735923205),(1221,8117414157133615890579),(1222,563013731270230067),(1223,4612208486565724725268),(1224,1107989974287040563),(1225,1144006670839177256),(1226,1126035163149254803),(1227,3837138962656105013265),(1228,10537320595),(1229,35738154770449),(1230,8117553784115428565140),(1231,999887088206897294),(1232,1824002384541089808),(1233,68725987065947),(1234,1139516820744937641),(1235,5111771392894879038909064716451988),(1236,68723839205405),(1237,4280131071041755045924),(1238,157908300264026684373581145366796356141092),(1239,828761849185247365),(1240,7674638264415596716168),(1241,106115557081245),(1242,1108013067185963183),(1243,9408668237788298608663),(1244,73752887558569537844977832),(1245,314470321470415540720478142508),(1246,3837386693623106936873),(1247,8486452634594114191494),(1248,14942159953224739758086),(1249,1153027620096901280),(1250,9076838540034976899143),(1251,1071953480082833553),(1252,7084364967106554347584),(1253,572025880273715260),(1254,9224227824150620029085),(1255,1148524020201046182),(1256,4949452700382359439252672786219044),(1257,846777897163235461),(1258,8117414171977224265876),(1259,1153060609606852796),(1260,9297974255951700541564),(1261,8449491592453157101716),(1262,8191210148874247389329),(1263,936845490254913671),(1264,8449437547608159715461),(1265,1108016912322150575),(1266,9445881522744840306863),(1267,648584321401495593),(1268,9335183005970720981142),(1269,495453140528439334),(1270,1040435979876712623),(1271,1040435979876737174),(1272,999900284091367574),(1273,1148519072197345430),(1274,66497856797758229383905413),(1275,9445872510600803164317),(1276,572025879535558743),(1277,140200686035094),(1278,1071978770998018193),(1279,77380661434325731995099284),(1280,140203236270257),(1281,1099005867797004493),(1282,139101174472878),(1283,9445881518900173586611),(1284,106115020144790),(1285,69827377872958),(1286,140754602934444),(1287,9298194926832661831741),(1288,77380587570812985120686244),(1289,9445881518899099713708),(1290,981897982156251301),(1291,810733703222796349),(1292,138553766912117),(1293,125356406153333),(1294,1148544910586355878),(1295,1139544858291372189),(1296,9408979019154983493822),(1297,544968543817842708),(1298,140203236565161),(1299,9445872482560236658848),(1300,9445872513898734125235),(1301,1098999269451530309),(1302,9002857885867424759941),(1303,4949472510446778586668704984178836),(1304,4612172464368527310884),(1305,178128199131145),(1306,887308094182588581),(1307,32039854985043497856811012),(1308,1026926828717899792),(1309,3173137230899041058820),(1310,69825498669085),(1311,1098984424568430756),(1312,9408947493957323702462),(1313,9445872510600199241915),(1314,307041168527758110209454997532),(1315,19949194611137382822494212),(1316,12953493661),(1317,106115019489308),(1318,1148524020469465245),(1319,88514981232656),(1320,752158315127275528),(1321,563013732343971899),(1322,4280099517803394138117),(1323,981897982156210240),(1324,1144034165945630846),(1325,7674638256169058181253),(1326,140204712902849),(1327,1148524020469465248),(1328,869298094323663008),(1329,2150175607069896720337864199553028),(1330,21103644601263457654040081686669410348),(1331,125908847050900),(1332,3837386660635610390535),(1333,138546250604604),(1334,3813528808743168235908076846284936),(1335,68727262240860),(1336,11953832471271372431369),(1337,3837377657284981891077),(1338,563013731270230075),(1339,563013731270221853),(1340,1148553159809441964),(1341,69827176046639),(1342,69825296998447),(1343,9408979022453853921468),(1344,1819515279198765102),(1345,1098981675319459988),(1346,9445872504002324045969),(1347,9445881489759759892637),(1348,37480722203628425615786028),(1349,1153027620231151761),(1350,37480722203628425615786033),(1351,32038895664264827462058000),(1352,35062833733974056664997893),(1353,32039854998555396720312336),(1354,131400163344478),(1355,37480722140567033904218156),(1356,342311506240749574),(1357,1098984424568430740),(1358,140754603188446),(1359,522476387627212836),(1360,88859885128367218314510342),(1361,32038858743756181790359570),(1362,7674638251220450508936),(1363,9445872498503691780160),(1364,563013731270271021),(1365,563013731270271035),(1366,1148547662855405744),(1367,42540427923887284169272374888295112861),(1368,88859885128367218314510359),(1369,468430992873758767),(1370,4280131071041889673252),(1371,2990417),(1372,468430992672825423),(1373,139101174407316),(1374,14631444600),(1375,274854124593148583168899940393),(1376,178126320082948),(1377,4280131071041889673284),(1378,139101174407332),(1379,9445881489759759958192),(1380,4280113054993441464356),(1381,168797668150216573936684183442075429158916),(1382,141295566217280),(1383,4280099517803394310164),(1384,75869098218849482701185192),(1385,8523702366),(1386,69825297129531),(1387,141304223744064),(1388,141295700901952),(1389,127008962560169),(1390,47833453633555),(1391,9297974246605583335548),(1392,1044943978355630216),(1393,69827176439887),(1394,1026940575633997924),(1395,9408965511654300860594),(1396,19949194611138482535448580),(1397,108312969494662),(1398,9076838520244573429910),(1399,8412530531066719535204),(1400,468396903785209861),(1401,9408979022453182972082),(1402,1153060607593193645),(1403,342311506509103110),(1404,105011884277854),(1405,423386199231766547),(1406,6789212564924643917876),(1407,1144020420103487504),(1408,9371702663459204046949),(1409,9297861653862831333392),(1410,901257829580277948624755327044),(1411,119688342092277903713206338),(1412,1108013067185807526),(1413,14831853662),(1414,292763115253374996),(1415,68725987065885),(1416,12953534641),(1417,110016824845891427021455428),(1418,99515802632220),(1419,106114214838422),(1420,1076417492459233318),(1421,69827377872990),(1422,140754603188429),(1423,936844940499099788),(1424,1153061709118619823),(1425,69826371084375),(1426,901258132033147823810859728940),(1427,3837386693622905684015),(1428,1468220762757849127),(1429,8560081976655523119113),(1430,468430992672694351),(1431,9408902454111483855017),(1432,35738154803217),(1433,77078097627277074703417513),(1434,3726535066004918345748),(1435,1148553160413692102),(1436,4949482416688578096552797654696052),(1437,4612235521360849805365),(1438,108313439436965),(1439,126458804101254),(1440,1153061709319880876),(1441,122601385640006),(1442,1153060609606852828),(1443,1044961020786016365),(1444,9445777926760882086064),(1445,896320791800627335),(1446,9408979023553499766974),(1447,30830486412040401280090116),(1448,2576128491667288936085707345477676),(1449,604183654732200676539210301572),(1450,62870636653085369849487496),(1451,1098999270055903380),(1452,9003056068993060610221),(1453,9003074085041173471396),(1454,92369111253032),(1455,609136019684333933976219926696),(1456,140204511707358),(1457,53198824209243672341971077),(1458,1035925232349929606),(1459,68725987041367),(1460,75566940623003906559590578),(1461,124809335308436),(1462,29139004497942),(1463,1153061707239112879),(1464,119860593524760),(1465,9076870068535266394319),(1466,1148545463832297679),(1467,544991084745760809),(1468,1153061709118496990),(1469,69825498636355),(1470,35738289086493),(1471,9445872506202152771741),(1472,138546250604636),(1473,140754602811582),(1474,1139548160517439645),(1475,129757943210148),(1476,8707908164912011411631),(1477,35738288988177),(1478,1076417492459208774),(1479,454899300049461268),(1480,1139548157295960173),(1481,9445795942808658911401),(1482,1153061706366836926),(1483,4612208471721847963684),(1484,7563957791726800871560),(1485,1071984268623061157),(1486,9445795942808726134960),(1487,1099008067021627621),(1488,14966071376),(1489,77380661366800326631866544),(1490,8560329682881567031432),(1491,99516138307731),(1492,77380587633871626241040558),(1493,140204712960220),(1494,1648386740299874343),(1495,1468229559052197894),(1496,1040432680939102358),(1497,1108010315252285590),(1498,19275834343267866352692088810019897350),(1499,32038674249289998237229062),(1500,98967322140813),(1501,119860593524832),(1502,74657958578269128305721480),(1503,9076667380160198467753),(1504,604178215008585621648817725500),(1505,262470492037476332790507159556),(1506,77378373754336014173970577),(1507,70124745022643199228035236),(1508,101166815166614),(1509,101166815191190),(1510,631424986976139899957829845014),(1511,8560118009301034123397),(1512,262472305979671133941301526556),(1513,8707908163811694452869),(1514,1098981675319500964),(1515,119687567288493311217205314),(1516,1648378493358686257),(1517,9408965512754617893036),(1518,99517749076101),(1519,990907379897245829),(1520,1022421581635739802),(1521,4280113054993776877613),(1522,572025878663061566),(1523,1153051262348558512),(1524,563013732344012859),(1525,1463728156904374316),(1526,9076843046387410583687),(1527,262474119257666047147430658054),(1528,1112492474403037317),(1529,9261094285200233324638),(1530,9076667380160198443158),(1531,121504558489687),(1532,9445881521099197178046),(1533,2804215876716876439558),(1534,468400752277233669),(1535,63778855731250),(1536,74357424264358696855126184),(1537,572025879938302044),(1538,139103590449316),(1539,589329282504707858800415850583),(1540,292763115857453076),(1541,2251609936497372893390938420232236),(1542,1107989974287294630),(1543,15089914069593136472110),(1544,10773132750418941878293),(1545,1108020211259736230),(1546,2150190453584401461496005454520324),(1547,1112492474403037348),(1548,123315119627687931564097602),(1549,119688342114800850189107244),(1550,12684107824),(1551,62870046285209169761992837),(1552,9445602264933595349137),(1553,7305658333200229924999),(1554,1139516818529353752),(1555,140203236565190),(1556,1148522370530853014),(1557,1148515773058433174),(1558,8117378109642684268596),(1559,122105418783584289330438185),(1560,17114833118),(1561,1643850149081956356),(1562,238715522013962260),(1563,4058752127206894723113),(1564,1153061709118423233),(1565,8191165085937522180148),(1566,9261364533069216522436),(1567,9113790580479540109508),(1568,1099008066954502340),(1569,626467786025566774630070681732),(1570,418870503634346005),(1571,981897982156111924),(1572,104465954029703),(1573,15503581329),(1574,1135026966690889852),(1575,1035947774888738918),(1576,109407246106646),(1577,106113677393948),(1578,869298644079419559),(1579,1148539963723554973),(1580,9003056068993060544676),(1581,1099004218327802025),(1582,125907236135081),(1583,7121289990348446441632),(1584,981897982156013608),(1585,9445881521099733975212),(1586,140754602934447),(1587,1148557008100360373),(1588,4612208495363965329461),(1589,554006529867948068),(1590,14905446628856040955950),(1591,6198808639032118452264),(1592,125354460086372),(1593,4612208486565724725284),(1594,4280113056093489889316),(1595,17614096554156082120668584884350394414),(1596,101166412513425),(1597,13745371881479),(1598,12483698857),(1599,837762450564874376),(1600,95669055627419),(1601,76472675441732034132869265),(1602,125906699329705),(1603,1564844),(1604,77380661420849021262028934),(1605,1148540514217754688),(1606,9445881513400602067119),(1607,981897982155915292),(1608,9445872506202152607909),(1609,140202699489376),(1610,4280099524400665477165),(1611,9445881513402145546409),(1612,1040432681140428950),(1613,1040435979876712617),(1614,104465954054279),(1615,9445602263833815359645),(1616,10134519904),(1617,83022121566232),(1618,9335151484621620101289),(1619,4280135550448905371693),(1620,906210496653136089734894305340),(1621,8191138089630942077078),(1622,572024227247915055),(1623,9445872502353862099113),(1624,574473093789347045242760929446),(1625,9445602264933595562144),(1626,10134519928),(1627,122406949266701350246432772),(1628,9076667382909380239529),(1629,7121271971002134634646),(1630,9335097462319832473769),(1631,9076843046387410395302),(1632,140202699489400),(1633,73751411801025943365296276),(1634,9334903780586948034588),(1635,1148549311250399352),(1636,572013783364026447),(1637,761200156045508728),(1638,127558718431396),(1639,5192928284125750124369364718583965),(1640,109407715909714),(1641,129757741392005),(1642,1112516666678870180),(1643,3837386691973973352455),(1644,138548599619708),(1645,1107983376613425302),(1646,1153051262549860528),(1647,17614319690372888063741565640496234533),(1648,2150190460839210870385628521054212),(1649,7674777876553801015432),(1650,5922750836580945777829956307550212),(1651,35738289037329),(1652,123615875086315979421130761),(1653,29138735996933),(1654,74357498236005666696560806),(1655,1044962118687047830),(1656,270245116042616837),(1657,9445872442422223167575),(1658,633901773896676347322996031664),(1659,9445872506750096605353),(1660,9445881522745444368553),(1661,77380587633871626240901277),(1662,797194311400980488),(1663,5192923322692562553955805833895977),(1664,35062833733974060490465321),(1665,9445881522749001294014),(1666,103907405889556),(1667,19275956037725488262696616445012508678),(1668,1044962121036120230),(1669,9445881522748061966529),(1670,1044962118888423574),(1671,851279296895164548),(1672,77380661434358720699572412),(1673,9445777927860393730224),(1674,1004424226764587128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727046,get4 s2727046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171431985991429 0x28d41a0828113ae 0x15f428b85150792 0x15243cb86110a02) (w 0x173268bc5410f12 0x2c441e48a1508d2 0x346628b85150c66 0x346e3f4854910b5)) (q (w 0x275c3e485f51a31 0x21ca68cc57d0c22 0x16945104b019602 0x34762d285389443) (w 0x342a68fc5490f2d 0xd8c4644d0b8aa2 0xb9c14b81bb134a 0xd041b28a209a43))) (q (q (w 0x155c68c4a21940a 0xdac4f28b5e9a33 0x279617082970c3e 0x216a4d2c9a506c5) (w 0xd8c6594b5f9a32 0x349617283a69a47 0x32c617281b31961 0x295a693c7c91621)) (q (w 0x275c2e286330b32 0x14541168227085e 0x15f428085170816 0x151c40c881b0c22) (w 0x10be2a081c70a92 0x325a684c3e11a11 0x257468e4c978b0a 0x344a4aec61d042e)))) (q (q (q (w 0x9c42e34d1388d2 0x165c2cc8a589a3b 0x34ae2c282169a53 0x17d431a89b50cca) (w 0x8a42e24d2d8cc6 0x9dc4d84d2f8b0a 0x46404188349363 0x2dca698c13b0282)) (q (w 0x9242e24b738b32 0x34d63b482169a67 0xd2c69bc59f1681 0x151455a4d39866e) (w 0x34ce1298d32956b 0x23a42ce8d150d05 0x198c2c285831682 0x187c34586311186))) (q (q (w 0x34ee6608a9c9a2b 0x133631984cd0ccd 0x19dc339835b1375 0x18d44da82169a7b) (w 0x152c5ad4d3f8bea 0x350664387ae96b7 0x31b26a1c46309ed 0x135c54e4d458d42)) (q (w 0x35266498a9c9a8f 0x199c2c48c871a69 0x352e2758c609a6b 0x353632f85f50815) (w 0x432466c8cd0555 0x3e43504d4f80c2 0x354e2758c4e9aa3 0x336a6aac2f70699))))) (q (q (q (q (w 0x32444b64cdb8382 0x169410145898b12 0x25b63108cda8b4b 0x2f72053c249014d) (w 0xb8c64c4bdd852e 0x32662ab8ccc9923 0x2a62666c5511a11 0x15144de4cdb8846)) (q (w 0x27de30c89f6937b 0x2122601c6051805 0x18641e7484985ce 0x26d631089b4879f) (w 0x2a5a5b9c55116e5 0x183c52a4a97843e 0x2f6e30f8bda94ab 0x2d3a463c78f118d))) (q (q (w 0x183c64a4b4f876a 0x32e61738cb8992b 0x14c2476c2e711d9 0xb94465453192ca) (w 0x23e634788f89197 0x31a259dc60d1675 0xb945134c698c1a 0x34263458d38944f)) (q (w 0x2fba3a0c61b0e81 0x2aec3914bef876a 0x27fe17189fe8e47 0x33da670c3b519c1) (w 0x18143264cf78d22 0x11762a2845c9a73 0x2fca05ac2830169 0xdc42104bf38bf2)))) (q (q (q (w 0x317e0b38c5e8843 0x333a67cc68d19f1 0x184469a4ccf8d1e 0x253e569894e8c23) (w 0x2aba465c92f1195 0xfbc0da492f8aa6 0x68c14c821707e2 0x144c45580110462)) (q (w 0x17e433385ff091e 0xae430a84d3057a 0x7ba455c34901e2 0xb9447c41ef93ee) (w 0x1ae0b2806a91f3 0x2d2391c2e30e45 0x1a3c21040b588da 0x26de33589b68843))) (q (q (w 0x18424fbc343199d 0xb944654611866e 0x199431a8d2a9197 0x333e19b8aaf8cc6) (w 0x34ae23485a10b95 0x17d431a8cbd042d 0xf8c1fb46118c22 0x355e03d8cb49a6b)) (q (w 0x35662f685f905bd 0x199a6adcc65199d 0x21409e4d5d8bea 0x30f661e86669abf) (w 0x24d4145c9fd0515 0x32aa6b0c3e11a26 0x27f24eecc8713ba 0xc124fec4ed0b46)))))) (q (q (q (q (q (w 0x5f41574305823a 0x358e02683f69957 0x974131862d1489 0xfda6b2c38d0712) (w 0x16a26b3c10d00b6 0x330a2d4c4ed06fe 0x150c3f64d69922e 0x21726b5c8690fd6)) (q (w 0x1e626b6c7e90a8e 0x1e226b7c7890a8e 0x23a427f4d1f9a3e 0x151c43e4d718dfe) (w 0x17f416c4d738fee 0x8b42054d758bde 0x23a26bbc50116b6 0x325e34584ff192e))) (q (q (w 0x35e6439854310f9 0x35ee40185431009 0x19e2462c8c510b9 0x17f42c682df06b2) (w 0xf5c07b853b11c6 0x137c3108925092e 0x125c02388c69afb 0x1252463c4df124a)) (q (w 0x34243db4d7f8a46 0x40c3a84d8190fa 0x35a630a8d689b07 0x36163cb85430f31) (w 0x85a6c3c5430f69 0x185630a89171486 0x5c00c80130781 0x17d42f386629487)))) (q (q (q (w 0x17f414e895c8bcf 0x6cc5e382d69b13 0x335432c865d0c2a 0xb8c14b81930a32) (w 0x199a5e3cc85068e 0x12d466785ad05a6 0x34b26c5c33709ea 0x20d26c6c62109a6)) (q (w 0x362c2d684cd078e 0x362e19b8b730a6e 0x36346c583d71249 0x137c31089b5066e) (w 0x2e142c28d409b17 0x24c419b4d8d85d2 0x249407b83d71b1a 0x362c2fa84df092e))) (q (q (w 0x5fc1544d8b8702 0x1fcc59a886e9b1b 0x21ba59ac7bd1016 0x363e40587f3159e) (w 0x165c4748d2f1a29 0x34b268ac68b09fe 0x2234697c4df1616 0x35f26c8c6211a2a)) (q (w 0x22346c883370382 0xcdc3334d919a2a 0x14ec2cd85ad0bea 0x21040e183e511c6) (w 0x188426980e901de 0x364459a4d938aa2 0x363a59ac5510c26 0x2cd659a85df0ba2))))) (q (q (q (q (w 0x218a6c8c0670efd 0x364c6c54b35966a 0x184c4318d15111a 0x1ef259acb350aa2) (w 0x1fcc0bf8b35161a 0x363a59ac80b10de 0x21bc3078b350bbe 0x2b8c4874b359016)) (q (w 0x333a487c8970ce6 0x1ddc3d984d31896 0x5c60bf81709897 0x42268ac291055d) (w 0x3ec0844d8b81f2 0xaa40c280049b1f 0x12526c9c60f171e 0x1c6438e8baf0942))) (q (q (w 0x365607d8496975f 0x365e38e8baf0942 0x1d8a6ccc39b0711 0x6c26cdc1030202) (w 0x153445c41b1807e 0x180a45cc5010c26 0x22e459a4d9d8bfe 0x13242678c60966b)) (q (w 0x36860368c229b3f 0x1bba6d1c36b1a05 0x264a377c4d709be 0x2a9a6d2c4d714ba) (w 0x1e8a553c4d709be 0x369e26b84df14ba 0x25025bfc4d316fd 0x2884454416b82d6)))) (q (q (q (w 0x36a62cd85ca9283 0x1bee37d8289140a 0x13dc23082550efe 0x1fcc3cf8cf30aa2) (w 0x218c59a88210d22 0x154449a8d40966b 0x118426484cf1a52 0x36ae25a898509f2)) (q (w 0x36b6490839b0719 0x36be1c781cf0551 0x36c631085511a59 0x36c26d9c4df17e5) (w 0x36ac3098daf060e 0x36ae087810901ee 0x3dc23a8a851a81 0x154412a81090eda))) (q (q (w 0x351c3fb4a859b56 0x226a6d5c98509ea 0x21163098631108a 0x36cc33182330cbd) (w 0x36ac25a88450fee 0x184c08480f71a82 0x2a161c082e9150a 0x1bea553caa709e9)) (q (w 0x29743c186fb8aa2 0x13e426b84df08c2 0x2976553825509ea 0x3504280854d0b11) (w 0x42407b81711032 0x10be3fc82e9085e 0x25043c184750df5 0x176454a45898c26))))))) (q (q (q (q (q (q (w 0xc1c1ce82ad0b96 0x18242a886131b62 0x36cc1a08a28954f 0xda455387af05b2) (w 0x1db2514c4df0c42 0x13dc2308a290df6 0x42407b858909be 0x297425a842f04aa)) (q (w 0x28122c4cb35150a 0x15446d883411a1a 0x13d437dc0f7096a 0x1f843098da50212) (w 0xeaa2c4ca850b12 0x28a61a18ccf04ea 0x135c1be85a30d11 0x323c4c284f50f82))) (q (q (w 0x228c0ae4a5d8c42 0x13d407b84d705b2 0x14cc62148a38212 0x4c50a8689034a) (w 0x2a4046823714b2 0xb540b6891b0146 0x3dc31088a31aea 0x28e27a84d70212)) (q (w 0xdf44128b7d101d 0x28c3d740a986b2 0x132426f8a5d0152 0x195c27a84cf09a6) (w 0xba425a865b0caa 0x2e1211bc10901ee 0xc2449045338b0a 0xe241c686a11147)))) (q (q (q (w 0x22f457e8887108e 0xdf41ac85f91b66 0xcdc2c28666917b 0x1a846cc491b9a82) (w 0x201c3fd87f9101e 0x1a2c5ad8a1b055a 0x199c183822d142b 0xb6414685f90b0a)) (q (w 0x297610c86130c42 0x285456c85d9023d 0x199c183822d0712 0x29741ac88bd0b0a) (w 0x18f411b8d410432 0x43c032879d0b12 0x42407b861301f2 0x28a08fcb3505d2))) (q (q (w 0x13244c287a70152 0x195432b84cf09a6 0x3dc6a084b50cb6 0x246a051c2e90212) (w 0x8de6a0820b0bf2 0x1fdc32dcdb31235 0x82c3098237116e 0xd644c842379a82)) (q (w 0xc5c50ac389055a 0x3dc05182370f4e 0x1f7c3f086090212 0x2cd42c482e9023e) (w 0x137c56c40a38c42 0x8de3e184f6823f 0x28e2c486910145 0xf3419b8d9d091d))))) (q (q (q (q (w 0x162603d80ef0282 0x29760e183e51b41 0x1f82542c28d05bd 0x5fc3cb4aa78d22) (w 0xc1c11682a916b6 0x29925adc5850cce 0x9fc33c825d087e 0x2d6c3d78359071a)) (q (w 0x13d427b841d096a 0x1e3c3d184df1b66 0x1e3460486130f36 0x135c585884496b7) (w 0x18c427f8b7911d2 0x1b2636487849887 0x2d6c621c68b1885 0x110c6054b5b8f12))) (q (q (w 0x126c45f8479112e 0x137c56a841d092e 0x343462187a29a1b 0x2d6c07b879b0f1e) (w 0x1e2c3c682e91812 0x7045424b5b8f12 0xd0450282ad06c6 0x36c2621c621060e)) (q (w 0x184c27a84b50d22 0x18245ad8c431b4e 0xda46104d9d8f16 0x13242678b709843) (w 0x2cd407b8d9c9b43 0x18b46054d9d8146 0x25043d188bf112e 0x107427b84b50876)))) (q (q (q (w 0x184c3cd878f09ea 0xab40bc849708f2 0x367424d8899055e 0x1e243048b5b1b4e) (w 0x28e59a80a30f16 0x36ba5adc25d12c5 0x134c40b87b3062e 0xb6c2c289589817)) (q (w 0x198c33285f70bf2 0x36bc18386210bce 0xba43098c0b085e 0x10be3f4810f01ee) (w 0x36b22f3c68b10cd 0x30246d786a10612 0x179c024885f1056 0x43c07d80f900ca))) (q (q (w 0x2cd405187e9085e 0x10be08480a31002 0x15c4604c5490fc9 0x328426985889817) (w 0x162630987770f66 0x367603d80ef0281 0x226424c8441169d 0x5826d2c5df0522)) (q (w 0x36743b04dab811a 0x1a446104daf9332 0x1fa408780670eee 0x200430480f71886) (w 0x14042a689069843 0x58422780b89b67 0x30842174db5811a 0x216a610cb350146)))))) (q (q (q (q (q (w 0xabc0bb817f1b66 0x148408580651b4a 0xd5c087410b8f3a 0x18240858c2102d2) (w 0x28c21787e91002 0x1045a7410b966a 0x42c051879486af 0x42e1ac8a848147)) (q (w 0xe22217ccf309e9 0x208444982ad0216 0x195432b81bb0c42 0x42425a80f7085e) (w 0x6142be886e8217 0x85c11c8c6d0d42 0x199c15782ad0b0a 0xb7c6ac828d053a))) (q (q (w 0x208441f887f0c42 0x16144958666885f 0xdf4643888d09be 0x3e407d842f06b2) (w 0x10be0dd861301ee 0x42232ac2090de1 0x42e051810b085e 0x10be26484cf1069)) (q (w 0x12640dd80f719dd 0x153c56d8cbd07ae 0x1744307886f0a02 0xb7a085c0a30216) (w 0xab41468951059a 0x183c6d9886e8ba3 0x6ec31088210ba2 0x85a32bc2a902ee)))) (q (q (q (w 0xc1c32b46f18496 0x202c43180a30216 0xa142aa8bce8217 0x6ec1728b17196a) (w 0x198411881f48caf 0xb542fc839906c6 0x289c0dd82e51762 0xa1467b85cc8733)) (q (w 0x28c32b810a9127 0x2b8c1ae8c768217 0x175c23c8897055a 0x35f456a841d0bbe) (w 0x323a32bc60909be 0x134c495c4c9099e 0x1ecc4c287c0950b 0x34b458bc4b509a6))) (q (q (w 0x2cd664b8621062e 0x18844008d2f101d 0x182459a85d09843 0x325c0dd86211842) (w 0x205c6978824966b 0x2cd664b8621166a 0xe3c087825b1655 0x6ec595c2a902ee)) (q (w 0x23ec4a88cee9843 0x203c26f84f708c2 0x325c0dd8c211002 0x18244848d7c9843) (w 0x30843fc8817104a 0x6ec64b8b35060e 0x2cd62758c469213 0x295c3d580a91a05))))) (q (q (q (q (w 0x19ac26984c9099e 0x1d441f2883c8153 0x7dc333818d0bea 0x33bc4cc827d0b0a) (w 0x195a610c1bb0f82 0x137c5698d7d076e 0xc5c58b8c208caf 0x43c02d810901ee)) (q (w 0x6ec59581bb0cae 0x356409285388caf 0x161433385f50c46 0x2544092c62119de) (w 0x1742610c1bb162e 0x30842f345d1862e 0x18242e8868b0cae 0x2caa32bc6210376))) (q (q (w 0x195e0dd8657060e 0x35f42eb8479121d 0x200440784df083a 0x1a2c32b88070ff6) (w 0x42c48481bb0a42 0x147c4b946578146 0x19cc1ac858d11c6 0x137c6be85d7112e)) (q (w 0x6ec56b890f8c42 0x42c4848657102e 0x20f232bc6130146 0x2e92484c3c1077a) (w 0x24241638c87031a 0x364a163c1030202 0x15540514ad798da 0xc2c18d86e69657)))) (q (q (q (w 0x195e5958656974b 0x138c23c862b0951 0xaa40c180048953 0x310c2f583989657) (w 0x182408480f71762 0x33e21ccc69105ca 0x243c4074c219442 0x30840dd83991002)) (q (w 0x42c05186570aaa 0xe66011850c8217 0x243a32bcc970f45 0xab2610c1bb0aa6) (w 0x308432b4c43851e 0x28e08580a30f2a 0xd6429f85fd1191 0x22fc44b83d70b1a))) (q (q (w 0x42e31084970936 0x262a29fc0e90ec5 0x86c1c7465781d2 0x2b3a4c5c3150552) (w 0x36cc3cb4acf8c1e 0x323e03a8ce298ef 0xdc44a08d031b41 0xc1c18b86c89283)) (q (w 0x134c67d46c98c26 0x314441e4cbd8c26 0xfa45b5483d88ee 0x24bc66789b518a3) (w 0x134c31086130aa6 0x37c06a87b3125f 0x2a546034cf38146 0x2be42fa85f90c46)))))))) (q (q (q (q (q (q (q (w 0x641dd4a958c46 0xf461ea83d1002e 0x35021eac1c1199d 0x312c1058067128a) (w 0x1fa43d984d3199e 0x28c06f8cf305d2 0x6ec4874af98c26 0x312e6108af8980f)) (q (w 0x198c07b834b1a81 0x3432679ca950216 0xe3c1318921196e 0x2c5c56a8db1060e) (w 0x19ac3d387ab0f5a 0x32de26f8ad30c26 0x134c26f83d519e5 0x312c1748613196e))) (q (q (w 0x28c06c80e101be 0xd2c6774af995f2 0x4960dd8553024a 0xf342478b6b1079) (w 0x154c09280f71942 0x36ba092c4d30c26 0x16246a08a5d0696 0x1ecc269877702ca)) (q (w 0xd7407d8d448b13 0x9a41c6838f021a 0xba43f4858900ce 0x20ac42f87b3024a) (w 0x38406f80d50092 0x49657c80a301b2 0x14e419b85ad0ccd 0x16262fb85fb197e)))) (q (q (q (w 0x126c45f844306ad 0x137c06c80e1020a 0x1a8410c8dac907b 0x43407b80fb1a82) (w 0x1e9c3d587ad15aa 0x196a57cc4df15a6 0x20f4086865b81ee 0x70457c84d30a42)) (q (w 0x14842a8883d121e 0x184c06c80e101be 0x4340308b4e907b 0x2be624d88bf0886) (w 0x30841748c211079 0x36c2092c0a3024a 0x184c3d9834309a6 0x20f605180df024a))) (q (q (w 0x36c448781c11409 0x137c58586130aa2 0x125a41ec125107a 0x1a4441e4c4b88ee) (w 0x3ec6a7483d824a 0x270410c839a996f 0x3dc07d8c451a82 0xba43ef8af9130a)) (q (w 0x148406b80dd1842 0x137c3fd88070146 0x311641e87f91002 0x22fc22184791525) (w 0x137c24d894d092e 0x1dc0e0865b117f 0x359427b841d06b2 0x134c61082e90fbe))))) (q (q (q (q (w 0x200426f8c450f52 0x1fec403863d0ff2 0x200203bc83d0c26 0x1bec57c465b9842) (w 0x184c06b80dd09ea 0x1bbc32d87df0d22 0x2a5232dc5210702 0xd0c269866307aa)) (q (w 0x2004377865b0f52 0x184c03b83810d22 0x1de0518521107a 0x134c319847f12cd) (w 0x1bbe1ad89208cb7 0x32f237dc38f0712 0x1ecc43386311302 0x1dc2f380a301be))) (q (q (w 0x126426e8356907b 0xf1c2474357892e 0xcdc2d684cc9303 0x33340db88e314b2) (w 0x162424783e9078e 0x184c2a981bb125e 0x6de26988850c42 0x123c64183e91261)) (q (w 0xd5c3c1847702ca 0x184c290810d129a 0x1626442855109a6 0x246c2fc88bd05b1) (w 0x3dc07d8d410416 0x36407082e90b12 0x1fdc26986210c26 0x20f406f87c1036e)))) (q (q (q (w 0x1dc44280a301aa 0xda40b38a28836f 0x1f0426981b70d22 0x28c06f8077110a) (w 0x133c62341b78c26 0x2c845d484eb09da 0x18c434584ff16f2 0x1dc40786130c3a)) (q (w 0x11e424b41b7836e 0x1e5241ec4e30b13 0x5fc63b48bd836e 0x594641491b82ee) (w 0x31b402f8bae925f 0xd741c781d108c6 0x9a427a841d09ee 0x1e3449787651716))) (q (q (w 0x148426983d50d22 0x137c309879b0f1e 0x6a461087891236 0x17e2a8890f0382) (w 0xc5c46385df0555 0x133c6898b70918f 0x74c6d8825b0992 0x184c3488d17140a)) (q (w 0x1e2c3c4891b0aa2 0x38c06d88c69263 0x246c06a805f0f0a 0x1e343048c210f12) (w 0x243c0d481c11262 0x1e7c0518c210aa2 0x17e45e81b70f16 0x2502051c1b70f46)))))) (q (q (q (q (q (w 0x36e30e86130d1a 0x1a2c27f86c90599 0x6dc3c580db0f1a 0x125206dc0a30c62) (w 0x38e44b8679138a 0x364a059c0890165 0x120424742cd862e 0x22f618388128d93)) (q (w 0x5fc463c9ab03e1 0x2d1432f885b0ae2 0x204c06a8a2a9237 0x216a498c61302e2) (w 0x25062b8857d1a02 0x1eba274c6e909d1 0x161469147af86c6 0x26ae33186650c6a))) (q (q (w 0x2a624e2c61f1b45 0xaac514c2a90522 0x15c42128a7f060e 0x23740bf87d51012) (w 0x28846884a2b8c12 0x22a446986849443 0x184c6308d9f09d6 0x234e1b88b83163a)) (q (w 0x22a44eb84c915c9 0x29fe58e86310c26 0x2114331811d0699 0x295c2f884c90966) (w 0x32f43098b830d06 0x18c458e8c8b18ca 0x2a560bf87d4869b 0x2c861b8861f0e19)))) (q (q (q (w 0x31162be854b1aed 0x184c26981671355 0x17c42ff82d69357 0x320e4a888e698ef) (w 0x1f041b180df05ca 0x32f61a18341140a 0x1e8c65e83691a49 0x3ec6834cbd850a)) (q (w 0x32fe06f810901be 0x2a2c3c14cf38c12 0x33de06f825506d2 0x29fc2648a2b189d) (w 0x184c4698b211152 0x29fe1b88b83163a 0x232e3188b211195 0x8e46794a7f94fe))) (q (q (w 0xc1c1a18a050f82 0x2742590c847110e 0x58267cc4770bb6 0x22c6da81591206) (w 0x123c1f685ca9207 0xb9c1d343ed8aba 0x155c2e14cfb850a 0x85c2758c649a03)) (q (w 0xcf41a08331188e 0x2792686c3711706 0x22a42648c471092 0x2c745108b831a1a) (w 0xaea424c3710c26 0x147215dc2e70316 0x17e415d448d891a 0xb9c67d8cf506c6))))) (q (q (q (q (w 0x68a454c33d050a 0x2e0a3c8c7911a4e 0x22cc52b837786ee 0x28863ac859493cb) (w 0xa5c1948a2d0f21 0xcf445482e1158a 0xd041b2870c8653 0x161411485c88e1b)) (q (w 0xdfc5d44791889e 0x15c455a4ba98c62 0x34362ef892499eb 0xf42688c23b151d) (w 0x345e5a28caf0c66 0x1fa442d8a9510b9 0x246a691c80110c6 0x246e30989310bee))) (q (q (w 0x15c424783c30fa1 0xc1c33186650bee 0x184c0b880d51236 0xaa406f87948fa3) (w 0x8c57b87949237 0x1d1c25481110d2a 0x117440484251512 0x20ac42e8d2311ba)) (q (w 0x216c0bf891b0642 0x44640088630fd2 0xc862d084690b91 0x28143da8239197d) (w 0x20bc43583070686 0x24c606f87b48953 0xd042be85571a99 0x133c1908bba9513)))) (q (q (q (w 0x28145888a890992 0x2d7c2be86130662 0x3540f143218a0a 0x123a0f1c613091e) (w 0x3522198c51d0722 0x1e444894391963a 0x1e462ce861f1682 0x244e48b86ff1a6d)) (q (w 0x13245dd859d1681 0x2c7437f891307f2 0xb8451681a287f3 0x244e19e8297158a) (w 0x2a26282833d16bd 0x9a42e4846d0eed 0x25b443e4b5f84b6 0x28145574cbf81ee))) (q (q (w 0x94c1e6877c955f 0x123c1f683f107de 0x6cc12c42538416 0x2eec2d083630126) (w 0x17dc23f865f0b06 0x2abc105828504a6 0xd8c64142538c26 0xfb6557820b05ca)) (q (w 0xfb232fc3431355 0x184c3ca825301aa 0x2e0a129c6131152 0x1bfc5a043ed86e2) (w 0x2eea3bec59d0dff 0x345c454c4c9099e 0x320e23c8bc29357 0x3d2625cc4b091d))))))) (q (q (q (q (q (q (w 0x6cc5024d238192 0x2b1e1728ac69a4b 0x117a30acaf50c29 0xfe44004d2d8122) (w 0x34be2758ae487f3 0xa449080450d41 0xaa42ef828f0522 0x5fc54f81f11026)) (q (w 0x354a69bc6090a92 0xddc6274d4589da 0x319c63284c91166 0x2c7431888051a8a) (w 0x1f045908cf686ef 0x22ce4128b7f0f46 0x2eda590c0a310f9 0x313e2ef8b7f992a))) (q (q (w 0x33de18b8d3712a9 0x184c4128329101d 0x1f7c19487e09a6f 0x12fc27c4d458c26) (w 0x353612e838c9a93 0x1eee1c687bb071d 0x353e51e871d1242 0x353a6a9c0dd0425)) (q (w 0xe3a6b2c4f70f86 0x234c3fb4d77974a 0x18c35248d38fc2 0x363c6bec4031526) (w 0x28f406f810f1b16 0x363e26f84f7083a 0x2ae46c7865f0f4d 0x1e246b587ed09fa)))) (q (q (q (w 0x19ac3f787e30146 0x36863f088d30fbe 0x35166d082a11a89 0x13d454c84b519fd) (w 0x15c44634cff883a 0x184c331889b060e 0x22f2463c63102fe 0x11405f8cff1532)) (q (w 0x5c406a8cf9092e 0x184c20e84f5096a 0x22f60bf86070a92 0x2a745908cf51165) (w 0x181c0bf88bd09ae 0x34dc42487f89643 0x2c866a28b2119eb 0x2c744588c8b18cd))) (q (q (w 0x322c63289e49163 0x2c7431888b10992 0x34dc458c2a11092 0x22f24f2cb210542) (w 0x354c12a4b2189be 0x2ae4549840318cb 0x1ea427e8a3d19ff 0x28c32f88bf100a)) (q (w 0x2b4c5bd866b0f16 0x152426f84f7083a 0x34dc57a89129a6f 0x137c30984f5096a) (w 0x33fa489cd451642 0x3dc4b6881b09fa 0x12d430a878d117e 0x107427b84f5147a))))) (q (q (q (q (w 0x137c2a48ad316f6 0x1fe40f787ab052e 0x27944898d451642 0x21246858a7e9227) (w 0x279640c88731093 0x28e40b3893104a9 0xd9c3cb84a90756 0x13d425a8aaf04ea)) (q (w 0x1fac30484df0c26 0xca2254c9e51032 0x206425488030c26 0x28ac42e44a99226) (w 0x1fa43098d0b07f2 0x10e408843f990b6 0x12d426988a90f66 0x18f415087d101b6))) (q (q (w 0x216c3038d1b0fd2 0x12a440b83f910ce 0x44419488008223 0x44625488170c26) (w 0xdf454e8b831a95 0x1f02194c7f7163a 0x109439043f9953a 0x11434d88dd156a)) (q (w 0x33e407080d910fa 0x5c406a87a30146 0x13641fc84d3118e 0xa8430984d709ba) (w 0x181c0bf8a9f16ee 0x13b41fc41718a92 0xfe6269892b0f82 0x2ddc67b81711179)))) (q (q (q (w 0x2a720b8c1110652 0x1bfa254c791166a 0x2ad40e489eb0b1a 0xe3c1ac84ff06ee) (w 0x15c42a486070712 0x198c25483071136 0xdde58e86310c26 0xddc25a8d4709e9)) (q (w 0xdb465f849a86ef 0x266a254c43f0876 0x12a438e8a93174a 0x13dc27a841d0972) (w 0x8e442388870a92 0x7260e487a48953 0x36a227fc607156a 0x11d427f887d0aa2))) (q (q (w 0x96c1348a8d0f06 0x1d4c5d28595071e 0x211c44386f70e3a 0x15444da44ff8472) (w 0x142427d84fd10fa 0x12fc27c841b083e 0x12a426e84d909fe 0x2e92254c5490c0e)) (q (w 0x9a45c5838f0ad6 0x142227fc71d1526 0x13f427f841b083e 0x358237fc5490c0e) (w 0x1bfc43e85511a52 0x135c26e84d908c2 0x133c27a84f914b2 0x12a430a84b50992)))))) (q (q (q (q (q (w 0x203c14b81ef0f82 0xca41bb8887108e 0x4441c0863d02e2 0x1f5455c8cde82e3) (w 0x17c6b587ed09fa 0xe241c7835d152e 0x2dec31e8317147a 0x10741508ad515a6)) (q (w 0xa943ea405f89be 0xa961c78d93152e 0xa8c33285710fa9 0x178402382a5060e) (w 0x11e43158925092e 0x18f427e8ab90e56 0x2b545698b7b0c0e 0x137c20e84f509ee))) (q (q (w 0x15441ea890e8547 0x35ac15187ec854b 0x1e9c6678239054a 0x137c585861300be) (w 0x2cc202fc4df117a 0x2a4c36382a38636 0x185411c83298f86 0x13dc27a841d096a)) (q (w 0x1f7c0f787a7147a 0x137c56a8ad316f6 0xf56032841086ef 0x1784254caa3052a) (w 0x1e143db80f909fa 0x1ea430a829712da 0xe64208489b81ee 0x314551829502f6)))) (q (q (q (w 0xa9440284fd0bc2 0xd74023889b03de 0x18ac13f8925092e 0x1f0c6a7872b08f2) (w 0x13dc27a841d096a 0x2dec30386130c7a 0x152426f8ad515a6 0x4440b8805f06ee)) (q (w 0x974679879680bf 0x20bc4358317071e 0x316088805f0fd6 0x1ed42698d090cc5) (w 0x18c402f8613018a 0x1df46978c66818b 0x13243be8ae482e3 0x2c74062880302e2))) (q (q (w 0x9a454940c580be 0x5c618b8a3d071e 0x1b0c1c782690ef1 0xb543318249060e) (w 0x3dc4cc82e917e6 0x11e413f849706b2 0x5c43da872b199e 0x13dc20e84b50f86)) (q (w 0x184c31e82a109ea 0x1fac417886b0702 0x28f4194417189be 0x137c56a84f7083a) (w 0x21ac30a8239054b 0x200c0f787b5105e 0x21cc26f8b0b02e2 0x17e088805f018a))))) (q (q (q (q (w 0x362c05e40c58722 0x24846bb40bd9382 0x202407d8af882e3 0x5c405e80070002) (w 0x7244d640bd95aa 0xe3c1c4835b0ce2 0x1e1a0e4c4fd0c0e 0x43c3ea84930396)) (q (w 0x19944e085710212 0x20240e48307174a 0xca605e84e309ca 0x17ec1bbc3cd17bd) (w 0x15444b689b51942 0xa5c3ca832910ba 0x7bc30a87b30472 0x217c41587d11002))) (q (q (w 0x216c3038d1b0fd2 0x17c06288670222 0x270424981088653 0x1996404836d0c2b) (w 0xf8449a81c10515 0x15442cc8d13199a 0x73c4d6428b88d2 0x2704338810f071a)) (q (w 0x7241858ba50cca 0xa2c42e84fd1012 0x2d6c05e84d709c6 0x22a43d984390f2a) (w 0x20ac1c0832909a6 0x181c68d87e910be 0x314433811110b6 0xf2c198405f80be)))) (q (q (q (w 0x17d42fb8341067a 0x184c062cb450562 0x234c26f8b0b0afa 0x1f62088c05f0fc2) (w 0x1414309863d018a 0x322c46740c58afa 0x230c622848914fe 0x22cc267857d0c26)) (q (w 0x31667a80c50afa 0x2b141818199042d 0x209419e87c91a4e 0x78a062c0c51162) (w 0x7265a285f70796 0x13dc0f1c4611a01 0x2d1431186730b1a 0x2c2c06284df0afa))) (q (q (w 0x102a062c0c509be 0xac42fa8341067a 0x442145c57d168a 0x1722062c05f018a) (w 0x13dc1c7846104b6 0x284415b848e8223 0x203c181c3cb0c26 0x2d142fb8bab0afa)) (q (w 0x163408843298562 0x2d14311857d0ce6 0xca426f82b1060e 0x11845f343298392) (w 0xcc61c784f904b6 0xca425a857d060e 0x1f0418b83308683 0x15f430983411186))))))))) (q (q (q (q (q (q (q (q (w 0x261419484b509a6 0x2e8a198c329096a 0xe3c1c4825b06b2 0x15f44078c470b3a) (w 0x157c0884341860e 0x296448b859f0712 0x245a088c3070afa 0x251c2e4440b8b42)) (q (w 0x444205838f04b6 0x132425a857d0682 0xca41988307099e 0x16840f184f88223) (w 0x203c2468199042e 0x230c2fa85f914b2 0x184c08889d70f92 0x133c26484b50afa))) (q (q (w 0x12d44c283310652 0x31602f80c50652 0x31402f8a890641 0x230c3c888a88223) (w 0x17c2be86131756 0x9dc10b41e3818a 0x7260e4805e8643 0x17dc0e483031001)) (q (w 0x31402f857d168a 0x2d6c67987948393 0x1ecc183885f1056 0xc0e40b87e91002) (w 0xca62a084690b85 0x245c2d08b5f071d 0x72426988a90606 0x1fa402f857d060e)))) (q (q (q (w 0x78c4338111102e 0x11445f341c9818a 0x78e1c7825b16be 0xc0e6b685990651) (w 0x1ecc2be831703c5 0xd6465082de83c7 0x2d7c0e981a9071a 0x6740cc82170b42)) (q (w 0x78c400848d02ee 0x17e426988a90606 0x1f2415885ed0bea 0x44440b81c913ae) (w 0x17c2be80c50fd2 0x6c40e9405f8c26 0xedc24a40c583b2 0x22bc6624111876a))) (q (q (w 0x78e06a82548393 0x33f2181c5710a29 0x1f0c4d0432980b6 0xe2427b841d0736) (w 0x137c1c7826304d2 0xd06553805e8663 0xa941ae8a7d0719 0x1f8c34587f71326)) (q (w 0x3dc46b43b58fde 0xed402f440b851a 0x33ac1fd44898682 0x31b439786a1091b) (w 0x125c07c827f06ba 0x745a7455f88f2 0x88411281a30faa 0x29140788a830432))))) (q (q (q (q (w 0x1f8c183855f0fbe 0x1f0c56a87a70fde 0x11c13f835d09ee 0x11e424b80f9124a) (w 0x2b0a110c7890fd6 0x1dc08287ed15ee 0x1fbc3f182a11b26 0x8c5a740778f12)) (q (w 0x5dc28787d515ee 0x1f7c1a480f11506 0x8841c78a9700ee 0x2b543d386070c26) (w 0x2494023827f06ba 0x1cac23c849701f2 0x1fbc20e84f70f86 0x1fdc1a089850912))) (q (q (w 0x1a2c4c9863d0fc6 0x1de3c487eb00be 0x1dc2a18baf1501 0x249424b835d008e) (w 0x1cac23c827f1646 0x261420e84f70f86 0x18f434587f71326 0x1fac3f787e300be)) (q (w 0x1cfa03bc4890682 0x8860b28a5b13be 0x2b24244c6f9098d 0x22fc6328a928ccb) (w 0x107427b87c30806 0xaa237cc4df147a 0x1df60bf881319b6 0x15c43e4c3c7086d)))) (q (q (q (w 0x117c5238a9114ae 0x524527814504aa 0x2a0c3438141027e 0x184c0e487f901e2) (w 0x1eac269878d1032 0x2fcc5c887d48393 0x1df4174881b060e 0x724150817f024a)) (q (w 0xf5c02380f701f2 0x2c8c49284970b1a 0x1f0c244849d08f2 0x107427a84f708c2) (w 0x1eac2a4860709be 0x207440c878d0df2 0x1dc31e8acd15b2 0x204a092c05f0d22))) (q (q (w 0x7260bf81f11452 0x2b2a3bec0650425 0x84c084810d00c2 0x226e03288f08fa3) (w 0x2b4c457cad51ac9 0x122427a48b1883a 0x2afc5d748b38c7a 0x15241988c6d0706)) (q (w 0x22f627b84f506ba 0x100a45fcad3110d 0x2b0458947d18fa2 0x126c10987130e9e) (w 0x226c3e8843b092a 0x13dc45f87a30972 0x444458841d09ea 0x253423348b18a92)))))) (q (q (q (q (q (w 0x1f44394821309f2 0x29723e8c6f50806 0x3cc084875101ee 0x2e22463c0d501d6) (w 0x2a0c32c891704ee 0x143c2a88177118e 0x107c20d887d0f06 0x13e437f846108ca)) (q (w 0x33dc40787d1097e 0x1e8c42388871136 0x22c426f84dd09b2 0x17c309863d0d16) (w 0x49403b85490c0e 0x22fc08888b30dff 0x1f22458c05f0d16 0x51422f8b710b06))) (q (q (w 0x1a1c0a08149027e 0x1e2c07883491506 0x9fc591858d117a 0x1bfc30987a30f0a) (w 0xf5c24e88bf0222 0x11e424a8497008e 0x17c34584f708c2 0x49427a84b500ee)) (q (w 0x8c61941459162 0x21f44de845d15ee 0xa840e483150146 0x9a44cb40a38c7a) (w 0x5040b287830f93 0x3c454181770d0e 0x1f04051880f0692 0x365c54040a38c26)))) (q (q (q (w 0x12a42f084fd1167 0x9fc5918b5b117a 0x51407c80a315aa 0x181c27a84b50946) (w 0x22fc08886ff0a92 0x11e424a8497008e 0x17c34588b109ee 0x28a0a2c077024a)) (q (w 0x1e8c24d80fb01f2 0x13dc3e184b50876 0x1dc2a4812509ea 0x44402f868b0dfe) (w 0xd2451740a3828a 0x516269861301e2 0x2a42051c41d0145 0x194539810f151a))) (q (q (w 0x12a62a486070fa2 0x5dc0bf8a1f101d 0x106c28747c38c26 0x1f0c33284f9083e) (w 0x211c44387c10952 0x137c26e84d90f46 0x17c31e868b0146 0x1bfc03b85490c0e)) (q (w 0x12a626f88ae8147 0xcc2332c4df046d 0x11e424b80fb0abe 0x1f243bc433189be) (w 0x514541816502ee 0xcc440180f10692 0x18f427a84f70912 0x1ed433284df0c26))))) (q (q (q (q (w 0x1a2c43987970952 0x494435882f00be 0x1d0a198c0a300ee 0x25b410b81c3032e) (w 0x50c08b811505be 0xa5c343813f028e 0xd240a28a830c42 0xcc46b580db01e2)) (q (w 0x184c25487b509a6 0x20bc435812500ee 0x28c02f868b10e6 0xc6c131838e80ef) (w 0x4fe26f841c824b 0x21cc26f841d00ed 0x1de051805f0d16 0x171c1fb81770651))) (q (q (w 0xf5c1e58557180a 0x11e459184950b1a 0x11843c686f90e56 0x137c11b84f509ee) (w 0x15f45668ad9103a 0x1dc02f863d0d22 0x91c2c940a38682 0x175c44b81438ce6)) (q (w 0x125c0238bee828f 0x1fc45a74329892a 0x42408680d700c2 0xcc644d82130932) (w 0x47c20e46f98806 0x28e02f863d0146 0x1a442be8b9f1035 0x28c2a085470c26)))) (q (q (q (w 0x28e03b805f0682 0x318207ec29101f9 0x17a08fc47108d6 0x6ac2ca43418d22) (w 0x1bfe61782aa88d7 0x1f0e26c84b909e9 0x140443e8ab909fd 0x22fc28a84a909f6)) (q (w 0x1a2c2be8557076a 0x13dc20e81110796 0x1f0c03b805f0c26 0x7945eb44ff8146) (w 0x79644d84dd0df2 0x14a4296875b08d5 0x1be623d84910d4a 0x1f461eb84931acd))) (q (q (w 0x1f44294846b0a59 0x118437c83310eb6 0x29a40f284bf09f2 0x226c27d850110fa) (w 0x1e8c443851502ee 0x155c60283b5108e 0x137c3e1868b0afa 0x184c27f83cb09ba)) (q (w 0x796051807700be 0x17f428080a705bd 0x14542e383f70bde 0x3dc1eb83cb0aae) (w 0x125c24a83590b1a 0x1cac23c827f1646 0x1a2c2be87f70cca 0x17c309863d0fde))))))) (q (q (q (q (q (q (w 0x29e230811100ee 0x5dc55c8065130d 0x30142ed80fb0426 0x1e8c24a849b0796) (w 0x1cf411b843b0da6 0x18f439284890e6e 0x22fc088841d09ee 0x43c154878a8663)) (q (w 0x199c06a8307056e 0x5dc2fa8b6b00b6 0x155c602851507ee 0x11e424a83d70796) (w 0x184c345857d0662 0x13dc23084f5096a 0x79403b805f014e 0x29e27b84f5083a))) (q (q (w 0x3c418382a91859 0x17d45b58b8501aa 0x155c602851502ee 0x15f43e084d30796) (w 0x1414309863d0d16 0x17c0f280a709be 0x9dc48140a780ee 0x28c1da87a683cb)) (q (w 0x4fc254433180be 0x35cc41987b710ea 0x15041e585150a02 0x28c30983310a8e) (w 0x15f402f868b014e 0xd2c0cf40a380ee 0x2dac5c280ef01e2 0xf2c60285150bea)))) (q (q (q (w 0x184c2be80a309a6 0x1de053854100ee 0x29fa051c017077d 0x8f413340a78d22) (w 0x28f418b89550712 0xcc659883fa827f 0x1a8c36f872718da 0x2e4a1dac6c10d8a)) (q (w 0x12d427c43fb8d22 0x11842288d1708d7 0x1a4414283fb0b8a 0xd32254c57d0ab2) (w 0xd36309868b1752 0x1a9227fc4d71861 0x2b2a360c0e101b2 0x107424d843b0972))) (q (q (w 0x352225cc4f709ea 0x1a425c8bd708ca 0x35c34d86990d56 0x1a2c6ad44b9803e) (w 0x209456c8cbc8d8b 0x32c2369c0770c7a 0xa142ae8aaf11f6 0x12a630984a90d22)) (q (w 0x13dc27a8461096a 0x1e346d382a10df3 0x12c47f473780ee 0x3ac3af81b905aa) (w 0x1e2c61289a517ba 0x1dc0e388bb0f1a 0x13ac48a47378e6e 0x34243c88d5516e2))))) (q (q (q (q (w 0x1a2c58e832b108a 0xfda457c61f0c26 0x22ba458c55b0796 0x13d425a82a10702) (w 0x3f42f048af8e6e 0xd742928047076a 0x9fc5918497092a 0x4fc39584790946)) (q (w 0x13d427b86090f1e 0x1e8c56a8237083a 0xa8406d8799115e 0x11e39b879b0c7a) (w 0x2bcc23b85c111e5 0x1dc3098503132a 0x245a07ec61f0c62 0xa5c17183471666))) (q (q (w 0x23a4464413f8c3e 0x2f5407e818b0376 0xb8c309813f190a 0x3f614b807717ba) (w 0x6e46b480eb0ebd 0x2f7417182d511ce 0xed464e8ca2876b 0xe2a1dacbdd05c6)) (q (w 0x107413389bb0636 0x19e4448859109ee 0xed41ac827f112e 0x1cdc3cd878f15aa) (w 0x1dc17188ab0f0a 0x11c3c580fd0f46 0xe2c61087988717 0x1e2c07e87a300ee)))) (q (q (q (w 0x12442944047808e 0x13fc3d140fd8bb6 0x22aa023c04709be 0x29c1a6438b85c6) (w 0x38435440a781b6 0x125c084810d08f6 0xd3624d83db0222 0x29e27a84b5014d)) (q (w 0x29c3fc868d1195 0x38456540a780ee 0x44424b810908f2 0x12321dac41d09ea) (w 0x1c0438186990e4e 0x3e42f0828f06be 0x1254123852501f6 0x128c13f8b23092e))) (q (q (w 0x8dc6c7872b08f2 0x13d420e86090da6 0x18f408888bf09ee 0x1da053c047014e) (w 0x29e05387f90df2 0x118403b84a91035 0x36c27a84b509ee 0x4c05140a7814e)) (q (w 0xbe427586010147 0x1a04681859f042e 0xe244ca8359122a 0x2eac42283070a06) (w 0x184c3458b1d0656 0x123630f863101b6 0x126c23180410769 0xd3627b834d021a)))))) (q (q (q (q (q (w 0x43c549806319c1 0xed61ec80df0f86 0x11e44508ab90e55 0x12d424644a98bb6) (w 0x291a246c0a709ea 0x7c02084b908f6 0x43408484970936 0x6bc3d244b98222)) (q (w 0x26240c283988a4b 0x1d3c5608b048733 0x13f41cc86a50e26 0xe6c4c486a08b83) (w 0x1b0c3bc8b310132 0x157c4cc838f04b6 0x44443987b504fe 0x2eca2afc8bf09ee))) (q (q (w 0x14540f681df0bde 0x15f41e588b10a32 0x1184309855d0abe 0x182407d85c101ee) (w 0x3e41da872b07ae 0x44403b81c7069a 0x13d427b841d117e 0xd3631e83d9008e)) (q (w 0x12521dac0890ea1 0x44431e84a9069a 0x22fc27a84f7083a 0x29f43dd434d808e) (w 0x4443e182a50e3a 0xcc2152c665083a 0x1b84551872d17c6 0x1842198c6070bc2)))) (q (q (q (w 0x18f440188a51a3a 0x11e427e83308953 0x2c8c1ae858d0952 0x1ea439584a304fe) (w 0x13dc230855d054a 0x2b5433284f5096a 0x107431e84b901f2 0xd3440781c70222)) (q (w 0x29c03b848d117e 0xd742c94331808e 0x1cac1a6c27f1646 0x19946cb8d8f0eb2) (w 0x21d4402848d10fa 0x13dc27a841d0662 0x11c31e80a70222 0x1f2c55840a781b6))) (q (q (w 0x43c24982130042 0xcc636e86090212 0xcc407080d90fe1 0x30ec27f86d28663) (w 0x29c26f84d70c7a 0x128e27f80a6891b 0x3ec04c80210dd5 0x262c11e82f30522)) (q (w 0xaa45118109021e 0x255418b80df0712 0x3f45d6852c8953 0x1d4c19885db0922) (w 0x9622afc6f70806 0x9c41bc85a10126 0x2b0c43986110366 0x1f0432d8a590aba))))) (q (q (q (q (w 0x12d425f8423084e 0x137c26b807709f2 0x21da2c9c419014e 0x59443985c18796) (w 0x2b0c2ae828700ea 0x107c20d87c10f06 0x164c23084a908ca 0x128c44388470abe)) (q (w 0x137c06d8077038e 0x123405384d909ba 0x203a20dc609008e 0x137c26b841b1862) (w 0x30c443e441b814e 0x29c26b84df0836 0x140c57940a781b6 0xaf46428663090e))) (q (q (w 0x1a2c1718297027e 0x148420dc6310c26 0x33ea232c077014e 0x123619e89a50d22) (w 0x10e17180f70085 0x338402d80dd020d 0x11ec2ae849b03f6 0x31f40d980dd892e)) (q (w 0x10c1718335122e 0x16f43334107891a 0x9c463e822b0c6a 0x3ac3a281b901ba) (w 0x28f4021810705de 0x184c24688250f56 0xe2c5ee82e3008e 0x12d420e8077014e)))) (q (q (q (w 0x207206ec46509ea 0x29c03b80dd091a 0xd64473891681bb 0x41e17183070712) (w 0x7ec0dc8c850e85 0x15c42da85bd0faa 0x43c331866700b6 0x3ac0bb818b13d2)) (q (w 0x41c177895701aa 0x8ae30982e317ba 0x13d425c84b501ee 0x18f423280dd117e) (w 0xa840238077038e 0x3ac3a840dd814e 0x20945ee8723082e 0xf0c47543358836))) (q (q (w 0x15c43ea850902ee 0x13f430386130cce 0x12a62ad89068947 0x3540c5895111b5) (w 0xa5c09f82ef12ae 0x4046c1450985c6 0x164e6438c9c8abf 0x2964075818b081a)) (q (w 0x132426782ef12ae 0x2f742af822b020e 0x137c19a846505c6 0x11c03b861301ba) (w 0x106a06ec521014e 0x123402141079ae2 0x8ae246881a8087 0x6ec690810b1049)))))))) (q (q (q (q (q (q (w 0x37408380430456 0x10e053807705c6 0x21f2083c13f0655 0x3dc64887b7054a) (w 0x18f408388bf0972 0x13d425a82a1038e 0x37402386130086 0x10e03b80a70716)) (q (w 0x142443e855f1921 0x184c5ee804309be 0x374053804700ee 0x11e69988fe8087) (w 0x2c8a053c68d1091 0x118424485cb0b1a 0x13dc27a841d1b1e 0x37626f8237117e))) (q (q (w 0x2492083cb6b0a29 0x122423c8b230a46 0x19944c2841d1b1e 0xf2c602422b89be) (w 0x51c1a68328854b 0x107407d8baf0eb2 0x137c4c284b909ee 0x150c40c41478cca)) (q (w 0x44406e43299036 0x29c6bd8d7909be 0x361424682850d22 0x150403b863d0652) (w 0x349468c40a78086 0xb94348836305ae 0x1a2c0548baa81bb 0x11e46bf8b228153)))) (q (q (q (w 0x10746c784888223 0x8de26f823709ea 0x1e34054822b1049 0x204440e881b0ff2) (w 0x14542f785fd01ba 0x15f41e58c5d178e 0x1dc309863d014e 0x2092053c0430a82)) (q (w 0x150406d848d180e 0x1dc0538c970086 0x11fc00983be814f 0xb140f08af303fe) (w 0x187c31889950372 0x2a63458b1d0c26 0x360206ec0df0ba1 0x7863358d091b0e))) (q (q (w 0x184c0f083f90cc5 0x1a2c318866b0086 0x2a407b8a1483c3 0x37c18b80dd0212) (w 0x150403b861f03c2 0x361450d8d7b0a06 0x22ca054c0a70086 0x9fc591811106ba)) (q (w 0x261427b841d046e 0x137c3328ad316f6 0x18f46bd80a91af2 0x2a605380431b0a) (w 0x2bcc4ff84870cc5 0x184c318868b027e 0x54c4f840dd852e 0x4040698d6911ce))))) (q (q (q (q (w 0x44614b82e301d6 0x32740378bbd190d 0x31e40b681110e86 0x17c41c58bdd05c6) (w 0x6e45778d688223 0x4fe5ee82e30366 0x4fc0888c7105b5 0x44614b8bdd05c6)) (q (w 0x150c4198875028d 0xa8406e8d790222 0x18f42818d850152 0xe040218077038e) (w 0x163446640a9814e 0xe6c38385c70436 0x1c74230825b14fa 0x10741c783890806))) (q (q (w 0xc5c3e1866509ee 0x137c5698b7b0c12 0x6400b83c081bb 0x230c58e84c90f22) (w 0x15f4309868b1756 0x203c06f8b0c8223 0x77416f413f8f46 0x51e2fe85ef1aea)) (q (w 0x4fc06e8c871b36 0x35468240dd82ee 0x17d43098b6b0cce 0xf020a9cb17027f) (w 0x3a40a3816d8206 0x1ea42698b6b190e 0x5dc08880dd02a6 0x334c62e8c050a2a)))) (q (q (q (w 0x10c2a086130796 0x1dc054857d014e 0x150403b80a90db2 0x2a606d80a78086) (w 0x37664881031211 0x37407587cd1ad1 0x3765ee82e30c42 0x29c02185410152)) (q (w 0x20dc34f404380ee 0x3ec0c486cb0d2a 0xaa411e828f0522 0xe2415681091316) (w 0x182418b80df071e 0x29e678810e80ef 0x1de18b80df00ee 0x19d2054c177027d))) (q (q (w 0x188c34f835d0b22 0x1ecc22e8b850e8e 0xc1c18b8309062a 0x250455a84250392) (w 0x13f40bf89bd1012 0x1824021885f0c7a 0x1ecc18b891a8223 0x14540bb813f09a6)) (q (w 0x15f41e58557180a 0x184c400811110b6 0x17c02485e70fd2 0x270437741118086) (w 0x54e0878389071e 0x15f41e58557020d 0x109457b41078c26 0x181c27e850d156a)))))) (q (q (q (q (w 0x41c541885b02ee 0x54c3d9834901e2 0x1fa442f882b0c26 0x17c02487950bce) (w 0x362c35041538086 0xd6c49081e19382 0x512115c389071e 0x1ecc0788165020e)) (q (w 0x19403387770456 0x1fa442f882b02a6 0x17c2f380490f2a 0x155c61e41078086) (w 0x54e309857d0796 0x124c56a80bd1489 0x18f42088b5b021a 0xa843f4885f1056))) (q (q (w 0x8de021885b0f2a 0x2d6c0b886150179 0x5940a243298616 0x19c3bb83290f66) (w 0xc1c0a9885b046e 0x217c41583db020e 0x179c02487950fd2 0xa9211bc04300be)) (q (w 0x2024534885b02ee 0x17dc4e842a58086 0x184c54184a302ee 0x2e92194c4fd0c0e) (w 0x1ecc07c80650d42 0x3540788109021e 0x216c1b685910652 0x8dc083830702a6)))) (w 0xa942f3885f1056 0x1fa402f80490f2a 0x1078086 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19275956037725488262696618093675855876),(4,1107989974488645798),(7,8412530502476195242009),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(24,8117414157133615939717),(33,139096341880919),(34,3837314625581896466439),(35,633896635297630509965788913800),(36,141304223498304),(40,15089936610131060293671),(47,1153060604103041111),(53,779215654804922503),(59,299611715862578624195939508249),(67,1216014784571498502),(74,113260906021007),(75,8707894634869595381927),(79,1107989974287269927),(80,35062686146509020650971141),(81,981900731069595794),(82,572025879938302012),(83,270245116378251269),(84,76473265976266161055375413),(87,141574580437447695475963824553650510938116),(89,7674566190327542120583),(90,76473118312215738227761288),(94,1416262034386604003982962475802517015082803225),(97,7674638254519052542072),(98,88859885123836129285840932),(109,139103724535895),(110,1139538264577188009),(113,609136323133165828765366542398),(126,4058752127208572772435),(131,626464157476959249651255271511),(133,69822255232231323395088406),(136,76471199675163095570636887),(137,932341890627543180),(141,991299),(143,981899629007347752),(146,35737148137501),(159,76473265976266161054457892),(161,110621398517228527652814911),(162,9335079421529151504541),(163,1022421580360491158),(164,8228238752157111845004),(181,9445602261634255134865),(182,124804704387204),(183,1144045712428376238),(184,122105418783587037773897757),(185,77380624464302782478155950),(186,224307217989731),(195,10773132750418941878276),(196,10773348923201055662084),(215,1324083581899038726),(216,1324114368627269641),(218,8560118008751278063751),(219,1139537711398051865),(228,31435797894589808457883654),(235,6612323053149729590709282486427670),(237,21104030009139818081447655068085469228),(240,122406949266703549403807748),(241,81916367937553),(242,76773800096494868011032712),(247,140754468380829),(248,454896551270432809),(255,1153061707910340784),(257,1071984270167023791),(260,1806001728584532012),(263,20856405592772658254225414),(265,15089828501747556081668),(266,32947139744644019507281964),(267,12483674284),(272,62870636630565721706995752),(277,172881056431513952824849635788683065999364),(290,563013732344234035),(297,77380587534779238487236704),(298,22541666254865),(306,14610298719827592028177),(307,17614096561584327188230061121174118446),(310,9445602264933327044669),(313,106115355779217),(317,572013783364001814),(319,69825498669118),(325,633901773675261395036309823656),(330,19949416080169151068422148),(337,35737148039185),(338,626434233721832447556205092871),(340,32988905898004),(344,1153060608197492924),(348,846777897163456660),(349,73751596286481079238762665),(353,1107989974287294614),(355,8560329686729857622152),(356,563013732343963701),(358,2150185501824687050840972848168966),(361,1130537661654139028),(362,104465954029718),(366,69827377741886),(375,1098981675319500948),(384,9076897086833086128283),(385,9003056068993060733037),(386,9224358429639392583858),(400,102266461061265),(405,1148557009576755388),(406,106115557138606),(408,556722058965717216221723358915028133937177),(411,139100905914525),(416,1139516819872096343),(423,9298023808193998979227),(424,1135012671898681500),(426,1135011022027219100),(427,252569087675446006927650267140),(433,12953575596),(434,140200686117036),(438,495453140528439366),(443,120960373399685),(456,140754603188320),(460,35062686146509019644370949),(461,14905541226988472623148),(471,1148524020201070752),(472,80273342496835),(474,9371603594714238976126),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(482,178125984538628),(487,1044961022799421573),(488,125908712800453),(490,31435797845041965414162437),(494,1468220762757849094),(495,1468229558850871302),(499,126457663250566),(502,140754602811585),(505,554003234286264358),(509,9335115478366401601705),(510,32040297616812779986280454),(513,15053020595190753755202),(515,112709740839044),(517,1148522370932563991),(518,113809252466820),(521,120406322233476),(522,74357424277872794473447592),(523,12953395335),(526,6510329933),(528,1148553159809441949),(532,68725986926609),(534,140203236368577),(535,139103053660280),(546,38387453479846891496267846),(548,9445602264933595545769),(549,7121298999747664085137),(565,14831853648),(574,262470492332655769768214151186),(580,307041169708493860410606764060),(582,139101174407337),(595,269902968788186869195566759980),(596,125909249368228),(614,9335151509363181977757),(627,311992929976338370547801489474),(628,33551602663459632861003820),(639,17114832991),(641,15436906723),(643,37782953708079925550268453),(652,1062977070777794724),(655,1071984270166614182),(658,727945317164594566679364960262),(664,1148517422460141725),(665,1139548157296091293),(666,131404995559591),(670,140203236311206),(671,6641535013599545688116),(687,139648111247486),(692,1010191112170186332089059213378),(693,468430992672546863),(694,5922750837791199965689772211765252),(695,563013729055580196),(700,1639370194458083372),(701,1639378441399271468),(708,51683154124822),(709,1135037413527748780),(713,101166613864583),(714,1648386740299874350),(722,1148545463832322223),(724,1148555360443424943),(725,1144045712428351662),(736,574473699912589919979968798856),(755,141304223744096),(756,70126147096801536703266948),(769,127005942497455),(776,76473118411320769157341341),(790,69825297096763),(791,125906229469332),(799,1107991623957389462),(802,1148555359436914878),(808,37783433390984235126988860),(810,4649056922773817245740),(811,990895282853224595),(813,139103120875677),(815,140754468479133),(818,69825498636367),(820,68725987065933),(822,8523538499),(834,1153061708313116862),(835,125355601207437),(842,1751936540138848260),(843,869298094524989600),(844,1769950938648330244),(845,1787965337157812228),(846,77380550686333686760472748),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,7748447747163028619411),(852,19948751844240868136501252),(854,3252489),(855,3318025),(856,3350793),(857,140200686092433),(858,3350797),(859,3350799),(861,3252501),(862,140202632290485),(863,3350805),(864,15089733919008555704326),(865,8412508017467434606692),(866,9408979022452914618525),(867,262470492037476332793191841836),(868,1098999268512006291),(870,3219749),(871,3252517),(875,3252519),(878,3350823),(879,1769972931565568044),(880,1787960941393371154),(881,1783483730447679532),(882,990388907945888489057095680018),(883,1819512527466643500),(884,1842030525603495980),(888,105015844151468),(889,1148517422661345425),(890,14352044320389790793794),(891,14499618272979467206722),(893,14905541226988472598569),(894,563007134804615245),(895,8194380714003321626260839476830244),(899,3350847),(900,572024229798355023),(902,1148557009710751933),(903,1286291),(904,3318085),(906,3187015),(907,3252551),(908,3318087),(910,14942340130748496445506),(911,69827377504315),(912,14610298737421724516418),(914,12839492372788973019164),(919,3318097),(920,3318109),(922,70124486754715918436475046),(924,262463237744553761983627837444),(925,80273342496875),(927,756685010740740136),(928,990907380098572422),(929,1026900988382969956),(930,864771401797632064),(932,1134987379439861884),(936,1143994578694602878),(939,80273342496854),(942,1035908187637710950),(943,80273342496792),(944,80273342496864),(945,810728206269186100),(948,1126004373065261213),(952,5172623582532897792158853896093766),(953,657604719426961424),(958,123615875086324775648419849),(963,544992186539229222),(974,391835709247488007),(978,544996034964398118),(983,1040437629144105110),(993,53332421566493),(994,544992186538844167),(995,140203236540585),(996,3837215523849770311697),(999,15053034108739421585474),(1000,70125372265940914912419865),(1001,77078282130749907755303060),(1002,544994935452770340),(1003,572025878662783005),(1004,8117432152838212714560),(1005,563017030409265229),(1006,828761849185288349),(1010,3984965149811403989012),(1016,1012666085185398941849200246788),(1022,633901773084911518939671339176),(1028,4464575992130506661895),(1033,3837377668281373466665),(1039,6567788573550718205980),(1044,1134992872366907445),(1046,1026913079789002789),(1048,19275956037725488262696618095085256710),(1050,119860593524856),(1052,906210194384828244073138995238),(1053,1044962122311188646),(1054,69825095983126),(1056,80273342496888),(1065,4280086028997496553522),(1072,572025878461669447),(1076,1035953266741813289),(1078,572025877991931983),(1088,98531217857769513719308294),(1090,17114833127),(1092,4612235521360380043309),(1096,463924093772251215),(1097,77380587552787039927107753),(1098,6383316631413488566420),(1100,51682885394454),(1101,22541934731269),(1102,572025879938170940),(1103,4279914870218672021529),(1104,373834506756661273),(1105,122105418783588687511167017),(1107,140199679279254),(1108,139103053660256),(1110,1148553160883421371),(1112,1031438677166071944),(1114,563007134804353069),(1115,140200082030742),(1116,16980435173),(1117,101709120864280),(1120,1153060609606779068),(1122,1035953266741813344),(1124,1040435979876712614),(1127,1148557008570138820),(1128,140203773083820),(1130,1098981675520925843),(1131,1148522370933604502),(1132,106115221495943),(1133,1148519071996018838),(1135,2150190453584585897409895756611588),(1136,69825498636368),(1137,1071984270166769830),(1138,1071984270166769833),(1139,855785096015585430),(1140,17114325164),(1142,1031430429688012936),(1143,75324599894032),(1146,1144045712428294318),(1147,9445804950007913750725),(1148,140200685936800),(1150,572008835561537558),(1151,869295894495019144),(1152,657600871001948200),(1153,628930970427447006386103394440),(1154,9371842310234642235534),(1155,127558718603428),(1156,8560329674633686073476),(1157,13540387581146570522690),(1158,274854729019115366590001463342),(1159,8560329672983143260247),(1160,743151116342337574),(1163,139100905971886),(1164,262460819671553603842240454660),(1166,1067421839351775292),(1167,9408911461862038323398),(1168,14905446628855839596585),(1169,4538421519069932724260),(1170,572010484829143110),(1171,9076897063741395484820),(1172,9224471042172615540923),(1174,3837377660034230853670),(1175,9335043388883103547537),(1177,77380034150470326601253037),(1179,68723839320117),(1180,77380550686333686760734924),(1181,140204578291884),(1182,68723839246384),(1183,11878801468),(1185,1153027619828400285),(1186,10133643272),(1187,14026547292),(1188,9408839379524223475862),(1189,851249057237991516),(1190,22541666271249),(1191,38387896237737305700835372),(1192,10133643284),(1193,4612235521359776161861),(1195,1098981675520925860),(1196,604184562976222497390690885782),(1197,4501528025423814213651),(1198,77077581330138582339649705),(1199,119860593524822),(1200,1067421839351775324),(1201,69823350833199),(1202,103915996954781),(1203,9224371956933029675165),(1204,1148538865957093533),(1205,9002839869819446468756),(1206,127005539819670),(1207,69825297104947),(1208,29139809804293),(1209,74356280566222827522080855),(1210,9408965512754617868478),(1211,1148553160883396798),(1212,14966071388),(1213,7121298999747529801873),(1214,1126004373065261210),(1215,9999425558),(1216,1098999269451997332),(1217,1044961022799282309),(1218,69825498677335),(1220,29138735923205),(1221,35737685041172),(1222,563013731270230067),(1223,4612208486565724725268),(1224,1107989974287040563),(1225,1144006670839177256),(1226,1126035163149254803),(1227,3837138962656105013265),(1228,10537320595),(1229,35738154770449),(1230,8117553784115428565140),(1231,999887088206897294),(1233,68725987065947),(1235,5111771392894879038909064716451988),(1236,68723839205405),(1237,9445872502352922353760),(1238,157908300264026684373581145366796356141092),(1239,828761849185247365),(1240,936844940499099784),(1241,106115557081245),(1242,127558852821167),(1243,1148519071995133975),(1244,73752887558569537844977832),(1245,314470321470415540720478142508),(1246,463926291520200745),(1247,8486452634594114191494),(1248,14942159953224739758086),(1249,1153027620096901280),(1250,1153061709319626945),(1251,1071953480082833553),(1252,7084364967106554347584),(1253,572025880273715260),(1254,9224227824150620029085),(1255,1148524020201046182),(1257,846777897163235461),(1258,8117414171977224265876),(1259,1153060609606852796),(1260,9297974255951700541564),(1261,8449491592453157101716),(1262,8191129075834416185489),(1263,936845490254913671),(1264,8449437547608159715461),(1265,1108016912322150575),(1267,648584321401495593),(1269,495453140528439334),(1270,1040435979876712623),(1271,1040435979876737174),(1273,1148519072197345430),(1274,66497856797758229383905413),(1275,77077581316609641717039261),(1276,572025879535558743),(1277,140200686035094),(1278,1148544912465641617),(1280,140203236270257),(1281,1099005867797004493),(1282,139101174472878),(1283,9445881518900173586611),(1284,106115020144790),(1285,69827377872958),(1286,140754602934444),(1287,9298194926832661831741),(1289,9445881518899099713708),(1291,810733703222796349),(1292,138553766912117),(1294,1148544910586355878),(1295,1139544858291372189),(1296,1819523526139953198),(1297,544968543817842708),(1298,140203236565161),(1299,1153060605781156000),(1302,9002857885867424759941),(1304,4612172464368527310884),(1305,178128199131145),(1306,887308094182588581),(1307,32039854985043497856811012),(1309,3173137230899041058820),(1310,69825498669085),(1311,1098984424568430756),(1312,9408947493957323702462),(1313,124809201172684),(1314,307041168527758110209454997532),(1315,19949194611137382822494212),(1316,12953493661),(1317,106115019489308),(1318,1148524020469465245),(1319,88514981232656),(1320,752158315127275528),(1321,563013732343971899),(1322,454892702778163205),(1323,981897982156210240),(1324,1144034165945630846),(1325,7674638256169058181253),(1327,1148524020469465248),(1328,869298094323663008),(1329,2150175607069896720337864199553028),(1330,21103644601263457654040081686669410348),(1331,125908847050900),(1332,3837386660635610390535),(1333,138546250604604),(1334,3813528808743168235908076846284936),(1335,68727262240860),(1336,11953832471271372431369),(1337,3837377657284981891077),(1338,563013731270230075),(1339,563013731270221853),(1340,1148553159809441964),(1341,69827176046639),(1345,1098981675319459988),(1346,139103053660188),(1347,9445881489759759892637),(1349,1153027620231151761),(1351,32038895664264827462058000),(1353,32039854998555396720312336),(1354,4464598511229094764585),(1355,4575283464424686755886),(1356,342311506240749574),(1357,1098984424568430740),(1360,88859885128367218314510342),(1361,32038858743756181790359570),(1362,7674638251220450508936),(1364,563013731270271021),(1365,563013731270271035),(1366,1148547662855405744),(1367,9445872510600199282862),(1369,468430992873758767),(1370,4280131070491999150116),(1371,2990417),(1372,468430992672825423),(1373,139101174407316),(1374,14631444600),(1377,4280131071041889673284),(1379,9445881489759759892649),(1380,4280113054993441464356),(1383,454892702778335252),(1384,75869098218849482701185192),(1385,8523702366),(1386,69825297129531),(1387,8194355953691415560143200380420102),(1388,141295700901952),(1389,127008962560169),(1390,47833453633555),(1391,9297974246605583335548),(1392,1044943978355630216),(1393,69827176439887),(1394,1026940575633997924),(1395,9408965511654300860594),(1396,19949194611138482535448580),(1397,108312969494662),(1398,9076838520244573429910),(1400,468396903785209861),(1403,342311506509103110),(1405,423386199231766547),(1406,6789212564924643917876),(1407,1144020420103487504),(1408,9371972902526926135401),(1409,9297861653862831333392),(1411,119688342092277903713206338),(1412,1108013067185807526),(1413,14831853662),(1414,292763115253374996),(1415,68725987065885),(1416,12953534641),(1417,110016824845891427021455428),(1418,99515802632220),(1419,1144053408404791324),(1420,1076417492459233318),(1421,69827377872990),(1422,140754603188429),(1423,936844940499099788),(1425,69826371084375),(1426,901258132033147823810859728940),(1427,3837386693622905684015),(1428,1468220762757849127),(1429,19275956124383104659688602609213554692),(1430,468430992672694351),(1431,9408902454111483855017),(1432,35738154803217),(1435,1148553160413692102),(1436,4949482416688578096552797654696052),(1437,563017030878896181),(1438,108313439436965),(1439,126458804101254),(1440,1153061709319880876),(1441,122601385640006),(1443,1044961020786016365),(1444,9445777926760882086064),(1445,896320791800627335),(1446,9408979023553499766974),(1448,2576128491667288936085707345477676),(1449,604183654732200676539210301572),(1450,62870636653085369849487496),(1451,1098999270055903380),(1452,9003056068993060610221),(1453,69823350825001),(1454,92369111253032),(1456,140204511707358),(1457,53198824209243672341971077),(1458,1035925232349929606),(1459,68725987041367),(1460,75566940623003906559590578),(1461,124809335308436),(1462,29139004497942),(1463,1153061707239112879),(1464,119860593524760),(1465,135255434215631),(1466,1148545463832297679),(1467,544991084745760809),(1468,1153061709118496990),(1469,69825498636355),(1470,35738289086493),(1471,17614319628469840621752187167046950918),(1472,138546250604636),(1474,1139548160517439645),(1475,129757943210148),(1476,8707908164912011411631),(1477,35738288988177),(1478,1076417492459208774),(1479,454899300049461268),(1482,1153061706366836926),(1483,4612208471721847963684),(1484,7563957791726800871560),(1485,1071984268623061157),(1486,9445795942808726134960),(1488,14966071376),(1490,14905446628856040898589),(1491,99516138307731),(1493,140204712960220),(1494,1648386740299874343),(1496,1040432680939102358),(1498,19275834343267866352692088810019897350),(1499,32038674249289998237229062),(1500,98967322140813),(1501,119860593524832),(1503,9076667380160198467753),(1504,604178215008585621648817725500),(1505,262470492037476332790507159556),(1506,77378373754336014173970577),(1508,101166815166614),(1509,101166815191190),(1510,631424986976139899957829845014),(1511,8560118009301034123397),(1512,262472305979671133941301526556),(1513,8707908163811694452869),(1515,119687567288493311217205314),(1516,1648378493358686257),(1517,1148555359906676908),(1518,12148088965),(1519,990907379897245829),(1520,1022421581635739802),(1521,4280113054993776877613),(1522,572025878663061566),(1524,563013732344012859),(1525,1463728156904374316),(1526,9076843046387410583687),(1527,32040297760945562395926534),(1528,1112492474403037317),(1530,9076667380160198443158),(1531,121504558489687),(1532,9445881521099197178046),(1533,2804215876716876439558),(1534,468400752277233669),(1535,63778855731250),(1536,74357424264358696855126184),(1537,572025880273846364),(1538,139103590449316),(1539,8560329674632410701911),(1540,4464598510126361813012),(1541,8744301682022133604372),(1542,1107989974287294630),(1543,15089914069593136472110),(1544,10773132750418941878293),(1545,1108020211259736230),(1546,2150190453584401461496005454520324),(1547,1112492474403037348),(1548,123315119627687931564097602),(1549,119688342114800850189107244),(1550,12684107824),(1551,62870046285209169761992837),(1553,7305658333200229924999),(1555,140203236565190),(1556,1148522370530853014),(1557,1148515773058433174),(1562,238715522013962260),(1563,4058752127206894723113),(1564,1153061709118423233),(1567,9113790580479540109508),(1568,1099008066954502340),(1569,522450546083667988),(1571,981897982156111924),(1572,104465954029703),(1573,73752592446671708993806358),(1574,1135026966690889852),(1575,17614319673037797840691154200448786438),(1576,124809335333012),(1577,106113677393948),(1578,869298644079419559),(1579,1148539963723554973),(1580,9003056068993060544676),(1581,1099004218327802025),(1582,125907236135081),(1583,7121289990348446441629),(1584,981897982156013608),(1585,9445881521099733975212),(1588,563009333223759925),(1589,554006529867948068),(1590,14905446628856040955950),(1591,6198808639032118452264),(1593,4612208486565724725284),(1594,4280113056093489889316),(1595,116011228922022),(1597,13745371881479),(1598,12483698857),(1599,837762450564874376),(1600,95669055627419),(1601,2150150844642001512495151921020932),(1602,125906699329705),(1603,1564844),(1604,77380661420849021262028934),(1606,9445881513400602067119),(1607,7674777876554405118097),(1608,127005741097110),(1609,140202699489376),(1610,454899300049502253),(1612,15369609380),(1613,1040435979876712617),(1614,104465954054279),(1615,9445602263833815359645),(1616,10134519904),(1618,9335151484621620101289),(1619,4280135550448905371693),(1620,906210496653136089734894305340),(1621,4279883343371408932869),(1622,572024227247915055),(1623,9445872502353862099113),(1624,574473094121388438569734209705),(1625,9445602264933595562144),(1626,10134519928),(1627,47831507476487),(1628,1107991623890280617),(1629,7121271971002134634646),(1632,140202699489400),(1633,73751411801025943365296276),(1635,1148549311250399352),(1636,572013783364026447),(1637,761200156045508728),(1638,15503843494),(1640,109407715909714),(1641,129757741392005),(1642,1112516666678870180),(1643,3837386691973973352455),(1644,138548599619708),(1645,418872699906048006),(1646,1153051262549860528),(1648,262474421489161483201370275844),(1649,7674777876553801015432),(1650,5922750836580945777829956307550212),(1651,35738289037329),(1652,123615875086315979421130761),(1654,74357498236005666696560806),(1655,1044962118687047830),(1661,9445602264933595521193),(1662,797194311400980488),(1667,19275956037725488262696616445012508678),(1668,140204712632477),(1670,572010484829044787),(1671,851279296895164548),(1672,32038895664264827327799312),(1674,522446696249196563),(1676,1153060608197271740),(1677,1026913082138239072),(1679,1026913082138239000),(1680,1139537712271237289),(1681,810733704968315012),(1685,1153049061848645807),(1686,8781650092566125265031),(1688,544755883902032456779906056312),(1690,8560226112736332939399),(1692,563017031751532604),(1693,1153061709319602296),(1694,2576168108166656024956687278940204),(1695,9335183040059004477612),(1696,127005942448278),(1697,53332622827537),(1701,9408843893572164190248),(1702,35738289037353),(1704,122406949266701350246334468),(1707,707148164357005432),(1708,138001461330070),(1710,9335151509363719110844),(1711,4462635249165255850931743800557700),(1713,8560226107788530868359),(1716,9334881263145949929620),(1717,1035953269896061033),(1718,1035920281392980064),(1719,1035920281392979992),(1721,9371981909726180876393),(1722,124807321944214),(1724,9371981942711529709673),(1725,8486529193585601749044),(1726,17614096561584327188230039128256880646),(1730,1035953266741813272),(1732,9408884439711028183209),(1733,47830433693715),(1734,454896551270359060),(1736,648584319790686217),(1737,2150185501824687082370019671310342),(1738,423386199231766535),(1740,14905541226988472598572),(1742,8117414157133615865989),(1743,1139532215585407016),(1749,8191286718314249896081),(1753,15504023716),(1754,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c11581e11749 0xa940838b171136 0x1242f381110f2a 0x17c3f48d6d0d16) (w 0x10c415885f10ba 0x4463098a1e820f 0x25a20a9c5dd0ad5 0x40c16f41e188fe)) (q (w 0xa960218794846f 0x11a42e6865d1125 0xa1412988a90aba 0x10c0248107102e) (w 0x1b54148869884a7 0x15ac33781af0bc2 0xcd6079875e8653 0x10c2f3839110cd))) (q (q (w 0x11d45988776869b 0x1a841fb839b18da 0x12543e280f907ae 0xd7442f882b092e) (w 0xdb41ed83288717 0x20ac1c5867113d6 0x1eca1c8c4fd0c0e 0x11dc450848f01de)) (q (w 0x7403983cd0722 0x2dfa1c8c1c70aba 0xdb433983db0bb2 0xfe61ae835b13d6) (w 0x126c24a87c5189d 0x3646c544118a4e 0x106e41583990d42 0x177c28683c30715)))) (q (q (q (w 0x2b5c64a818301c2 0x181c415841b0736 0x104429683db0aba 0x217c1ad835d07f2) (w 0x1d821c5c4fd038e 0x106e03783f10d92 0xca45db80e1171d 0x27ac1b680fd07b6)) (q (w 0xd741ad84fd0ce2 0xca606a810e81fb 0x3f41c5805b0836 0x181c42f882b0722) (w 0x3ac6b4438b838e 0x3274650876111ce 0xb321c8c2e317ba 0xf6c1c58b1701be))) (q (q (w 0x3f41fc84110a5a 0xd6c1ae83911002 0x20ac0e3861306b2 0x19ac27e860710be) (w 0x3e439c40fd8086 0x23f42c88c950f8a 0xb3633c8ad512de 0xe2e234846f0025)) (q (w 0xf5c24c87c5015d 0x11dc23f838b07ee 0x123c1e6801d09fa 0x71c03983cd01de) (w 0x38452a40af8aba 0x100a166c96f059a 0x24400b83310832 0x20ac1eb849100b2))))) (q (q (q (q (w 0x11a4696433190be 0x1bdc20c8bbb07c6 0xdb4550858d0daa 0x1394271865b0662) (w 0x1bc0dc82cd09ae 0x32844cc87610076 0x184c5be87b3015e 0x13f442f882b038e)) (q (w 0x3292057c0fd0086 0xb36309839106f2 0x20045be8b17015d 0xd3433580fd059a) (w 0xa94083804310b6 0x2be02188c504a6 0x3f607d83db0935 0x1d42129c47b15f5))) (q (q (w 0x2e744d543318b26 0x15f4024828507f6 0x51a024c8170ab2 0x334c28a85191942) (w 0x10c024434d8ab6 0xde42be834c8093 0x134c1e5855b0c22 0x71c30980770f66)) (q (w 0x12602480430a0a 0x10c02482cd1001 0x12608380af054a 0x2be1ae80fb1b25) (w 0x126024804310b9 0x41e229845702bd 0xd060218341102d 0xd041528d21036d)))) (q (q (q (w 0x6de0218049102e 0xa9602185e700bd 0xd6c1a0c30b0711 0x5dc36b80c4869b) (w 0x307418d8a830dc6 0xc6e3f4885f071e 0xe4632c8b89122d 0xe0c2ed80450455)) (q (w 0x5dc4d685d50cea 0x11d45ec83911506 0x9a436f87770ea6 0x148418d825b04c6) (w 0x138c272889b01b6 0x217c3038b5b017a 0x1e541a687e91056 0x1e746a840bd8aa2))) (q (q (w 0x5c405e80d50212 0x184c5ad889b069a 0x1fa402f885f1056 0x6dc3ca8049054a) (w 0x1dda02fc04310b6 0x4440b281770f92 0x36c02f87b3028a 0x10c02487e90f2a)) (q (w 0x36c024405f836e 0x10c166805e817b 0x37406d405f817a 0x10c02f85411a36) (w 0x70c11b40438092 0xb8c3108c0c80bf 0x22e402440bd8376 0x1a4441040438086)))))) (q (q (q (q (q (w 0x3760df88408093 0x26d429b8933042d 0x2fe42fa86370c72 0xdac34785971402) (w 0x51607989e08223 0x5c64038b3b1039 0x15942b185470a55 0x11bc2d58b9a836f)) (q (w 0x2cea115c20b080a 0x176c24a42378ae2 0x2732152cb2d087a 0x2052166c5ed0be6) (w 0xb94473431b8086 0xe4602b82de869b 0xfe61b18aed042d 0x912208c5e31825))) (q (q (w 0x173c32942458ba6 0x132c0f0441b8c9e 0xf2c2ad851883c3 0x43400f810888bb) (w 0x11962148402803f 0x121e5548aab0dc5 0x12461e585570fa1 0x128e23a82830175)) (q (w 0xd4a25cc5710835 0x4b609682fb85f6 0x10741a9c4b70805 0x189457184df130a) (w 0x1ba436f870106c2 0xfc020852c899f 0x2a4a284c7c5021a 0x13c4625452384c2)))) (q (q (q (w 0x8dc28c4565896a 0xaa415681770bb2 0x18145cb42378632 0xb9c1968cc28b27) (w 0x174602187fe8b9f 0x5ec55a821f03a5 0x174e2138bd082f7 0x106a2f3c31f0711)) (q (w 0x1a2c4eb45f3896a 0x110436346118c62 0x14ac59485288c2b 0x193e2b88c028a53) (w 0x1a8423c84e31b29 0x38406f80d9098a 0x12d469c46598e62 0x19c638b85288cbb))) (q (q (w 0x12d42608b15091d 0xa5c57346798c36 0x1b4e2ec8d388d93 0x83e086820f021d) (w 0x273a36cc61b16ad 0xa5c17089fb00a6 0x1a6606c86988dd7 0x13f42b58ab30709)) (q (w 0x73c10d8918870b 0xe3c1c482f5135a 0x13f4001800d070a 0x16544f5400d8c0e) (w 0x1d6c36581870396 0x2914374869f0c4a 0x2c9a0c3c2f10006 0x142a17ac4fd0ad6))))) (q (q (q (q (w 0xbd452281870c82 0x129400682f117c6 0x36406085e117fe 0x181c27e810d0212) (w 0x61e03680b2801b 0xd82178c98d03e1 0x190c1c78389047a 0x132c52c44a58c52)) (q (w 0x2fd414e82168c83 0x134426580128c87 0x181c63a887c8d97 0xe3a377c8731af2) (w 0x1d4237cc225043e 0x157a381c8d50372 0x35c54c47238322 0x2ad440485730212))) (q (q (w 0x3dc0bb887d0dde 0x1c8c3fb8a490f82 0x2164021888f0c0a 0x28b2391c873111a) (w 0xa5c301855f065a 0x180e30d872305c2 0x180e301819d0abd 0x296414e863b0609)) (q (w 0x26d45b9857f042e 0xd8c28086211882 0xdc0ca819b1ae6 0xc162a086170abe) (w 0x6ec1428bcf0abd 0xc145808d7905ca 0x293c53643058a82 0x2db403387c10f06)))) (q (q (q (w 0x68411380f7021a 0x1d42391c80f0fee 0xd8c02a8c9b019e 0x33e0c782e515b6) (w 0x1c9e06480cd026d 0x169c3c1827304b1 0x296410b894d0382 0x1344265811702a2)) (q (w 0x3dc0b38141026e 0xc94154415186c6 0x634391427381be 0x169e019802f0336) (w 0x5460a88a6910f9 0x5443fb82e518bd 0x85c11c86e30d36 0x31cc19183110b4e))) (q (q (w 0x50409b84b5022e 0x3842af803302ce 0x1f044a880d501b2 0x211c443830504e6) (w 0x10c447860502ee 0x546407838110b2 0x1bbc63983db19b5 0x6541728c9b10fa)) (q (w 0xaac148828d0552 0x192a182c60502ee 0x1a941edcc730f9e 0x110418287f7008a) (w 0x177c14888990932 0x5dc42382ab0bb2 0x2164021888f0c0a 0xd8c183880f01ee))))))) (q (q (q (q (q (q (w 0x22343018151045a 0x1fc443e4305803a 0x11041ed89b50522 0x22645b589b30932) (w 0x12d43e085d90bbe 0x150463982730556 0x7401b8035060a 0x223c3028177108e)) (q (w 0x203c07b88590086 0x22343018151060e 0x1fc422083da860b 0xa4444c80e10932) (w 0xaac15485d90bbe 0x33c43e83db8c0a 0x8b418281a7033e 0x180c4078151060e))) (q (q (w 0x223c0bb884701ee 0x33e44688590086 0xb9414281670d2d 0x223c40782730f82) (w 0x5460bb88590086 0x5441168cbb1365 0x203c13987c105ca 0x5dc42c8043111e)) (q (w 0x75408283da82a3 0xfe42a081a910fa 0x15c42f8851505be 0x185c5b5864b091e) (w 0x12d414685d901aa 0xaa41b181a1146a 0x8b41978c730556 0x1f043028847060e)))) (q (q (q (w 0x10c447880f04e6 0x5820d0c7f702ee 0x45c10b809312f2 0x12d4268886714b2) (w 0xd409b8141095e 0xc165dc8363033e 0x84c197c56909e9 0x19c4a684291312)) (q (w 0x296421c81130f06 0x12bc25a84d110ce 0x211c44388950282 0x223c13987c102ce) (w 0x44e11381770086 0x13ba1edc2550fed 0x56405b84b1089e 0x1e0c1b4808902c2))) (q (q (w 0xd4074875107b6 0xc14113811301aa 0x1fdc5dc81a102ce 0x203c13987c102a2) (w 0x2164021888f02ee 0x19c48187828227 0x96c02d8a61065a 0x35cc0d481d303aa)) (q (w 0x5dc1b489ef05aa 0x5463fb811305c2 0x35cc58081990f5d 0x5a43c141a185c2) (w 0xf6e087830580ce 0xb540d4830503a9 0xf6c06a8a9b0726 0x5dc3fb81510342))))) (q (q (q (q (w 0x54608982e10c36 0x239c16a832d0e05 0x5440c5819106c6 0x33c089861b05c2) (w 0x109454c40cf911a 0x54602d810c8227 0x68653383070be5 0xe3c3ee831f0f81)) (q (w 0x19e2182c25b04e2 0x296423f8c87193a 0x1144230846f09f2 0x1a4c182869d0b9a) (w 0x10c447855d10ce 0x203c171882510b2 0xb8c0758330860b 0xc161e183048663))) (q (q (w 0x14142ee828d0a1a 0x2164021888f0c0a 0x35e42af8bb08727 0xb8c0c581910726) (w 0x14141468177101e 0x3ec63d826a8727 0x1b9c36f86a10dda 0xf6e1c78389047a)) (q (w 0xa4414782a901c2 0x221c3fb83930632 0x10c4478177108e 0x7221c9c82510b2) (w 0x2faa1fcc5490632 0x29cc1e2824105e6 0x1a52228c1d3070e 0xf14385869f0526)))) (q (q (q (w 0xc55183888527 0x11442388870526 0x33c412817710b2 0x221c228825d0bbe) (w 0x1141fc85dd0a1a 0x209430285df0a92 0x2164021888f019e 0x29c2228c177111a)) (q (w 0x83e490820f0e22 0x3e4129871503ad 0xa4c14a870b0356 0x83c0e98a73078a) (w 0xfe4228830d063e 0xe4c2a4850d008a 0x211c44385750ae6 0x10c447860502ee))) (q (q (w 0x2234067882510b2 0x75e2b885df0bba 0xbcc107c2410ca9 0x5dc44381d3071a) (w 0x35cc1e58c408527 0xe2214ac1c70c2e 0x1d1c34f830d05e6 0x10c44788870af2)) (q (w 0x2234067882510b2 0x1f4424c439383ae 0x11d42ab80f904a6 0x1b8c18c86e10796) (w 0xe4c2138aab1a72 0xa4c134825d0f06 0x10c4478605110e 0x1764067882510b2)))))) (q (q (q (q (q (w 0x75c43982950bbe 0x209437c888d0ae2 0x8f432a4393819e 0xa3c37c838f0712) (w 0x1fdc0c9880f0632 0x221c0eb88730726 0x209442c8043111e 0x4220ebc88d019e)) (q (w 0x1b8c37080f90182 0x1b6452c439384ba 0xf2c1fccb730afe 0x2c043108501052a) (w 0x1fdc1c982931ae6 0x1f0430d80f105de 0xc74186831f101e 0x192c59d84b5060e))) (q (q (w 0x221c2ec81d7048a 0x2164021888f0c0a 0x75e44680cf104a 0x1884280851307f1) (w 0xa4e3fb8d73052a 0xe3412084cf10cd 0x211c443829303a6 0xbbc3fb830d063a)) (q (w 0xc1c18f87c101e2 0x5dc2c9880f0c36 0x1a7a1c9c043111e 0xf141c6870b0482) (w 0x29cc56481d30a1e 0x12d41c988731602 0xc7430288870c92 0x3c417787f7061a)))) (q (q (q (w 0x186c183831f0f82 0x5dc0eb8593101e 0x33c4128043111e 0x142a1c9c88d10b2) (w 0xe321fcc8731602 0x5dc44381d3041e 0x15fc320420f8fee 0xa4c310850116e6)) (q (w 0xfe41078d73052a 0xbbc3fb83930baa 0xc3418f87c101e2 0x186c3028307063a) (w 0x5dc0eb8593101e 0x33c4128043111e 0x2f2a107c88d10b2 0xb8c0c887dd0abe))) (q (q (w 0x2094107838e8527 0x3074177420f819e 0x186c0c581910662 0x1fdc14a8b008727) (w 0x219c18684ce852b 0x211c44386f9071e 0x15c414a81d30482 0xe4c0bb87f7071a)) (q (w 0x83c42c8043111e 0x5dc0eb8593101e 0x33c4128043111e 0x119a107c88d10b2) (w 0xa5627c84f5087a 0x1cbc43384f9083e 0xbbc3fb82691242 0x221c183830d0c8e))))) (q (q (q (q (w 0x164c40780f10c36 0x10c447817703ae 0x223442c80cf104a 0x277c3a84393841e) (w 0x3dc0b2899914b6 0xed405c43f9821a 0x3dc0b2899914b6 0x1a1c0b280ba876b)) (q (w 0x94c23d84990922 0x1941da8109148e 0x11d41fc805b00c2 0x211c0e382690f06) (w 0x96c0bb81d70b26 0x2164021888f041e 0x4840678825111a 0x2f418286ee8177))) (q (q (w 0x2ec3fb81930316 0x203c14b838906b2 0x223c0bb81d70b26 0x216406788250086) (w 0x2ee1c98571111a 0xed2149c2970525 0x13dc3a8856500da 0x2cf44338a5b09ea)) (q (w 0x26644ee84d708ea 0x203c078825b0c36 0x223c0bb81d70b26 0x59444688590086) (w 0x83c3fb82690f06 0x28c2182c0cf104a 0x21cc5808393896a 0xed60bb819d1b3a)))) (q (q (q (w 0x21cc58083930281 0xc140bb8199045e 0x203c07883b50abe 0x223c0bb81d70b26) (w 0x2ec44688590086 0x1fdc134878302ca 0x8be0678825041e 0x106c36f87010949)) (q (w 0x8bc1838a530c96 0x10c4478605110e 0x97405d888d10b2 0x33c41287f704c6) (w 0x164c4078293041e 0x10c447817703ae 0x223442c80cf104a 0x2aac26088668177))) (q (q (w 0x221c3fb82630caa 0x181418f8389047a 0x2e9a117c043111e 0x157c3a882ef05f6) (w 0x62c0c88c9d0662 0xe241ac822f05c6 0x83c05d87c1063e 0x75c2c9880f0c36)) (q (w 0x223c0bb80cf104a 0x1e8c44688590086 0x4e41a781408177 0x75e14281f4819f) (w 0x17840c0847b1905 0x924611420f8a1a 0x8be04489051206 0x87610e821b0551)))))))) (q (q (q (q (q (q (q (w 0x1352149c58719b9 0x3d217dc405081e 0xa4c49d43058022 0x7fc2e58c470b3e) (w 0xcc631c86371622 0x26cc19f859b0d39 0x270c13a89b2867f 0xe4e4a18167069f)) (q (w 0x31021dac46f1691 0x96c2e343f98afe 0x11460ca84a8881f 0x12963e38c07101d) (w 0x2de2258c61f14f1 0x9408744ef8d1e 0x3102012c0630136 0x1744405409b8b02))) (q (q (w 0x159604084368a27 0x19da2b4c2891789 0x1a3c2d541438286 0x2aba2d3c5c70b9a) (w 0x22c22f9c6910c26 0x123a301c06f07c6 0x185c1e5848101d2 0x8043168b248c83)) (q (w 0x3bc29f46878c4a 0x1b1c18e835e8a7f 0x19dc58d82470c5a 0x18b638e87050c4a) (w 0xc1234ac4cb12cd 0x26cc1d24015802a 0x52458f89b2860b 0x1a7e0b4853f00fe)))) (q (q (q (w 0x1452052c6050149 0x1be436346ef828e 0x2c72381cac305ea 0x23445ed47118d16) (w 0x2acc28487388e2b 0x38434c472389fa 0xa9621d82a48d33 0xbde17b82290de1)) (q (w 0x5620c3c471030d 0xa7408b82df012a 0x1e4c06f87b0812b 0xf12395c7ff0de3) (w 0x10c421472f8046 0x18841f28bec8e6f 0x12b45b98c4c8e73 0x265428a848f0866))) (q (q (w 0x18841e5848101d6 0x1ce41e787490c32 0x1a9a219c54d0a02 0xaf614b82bd0596) (w 0x704101825705bd 0x280c00c42cb8c42 0x2dcc00c46a788aa 0x10c628d85170862)) (q (w 0x18ec41d86a70a71 0x140414b84810c02 0x10c2353c6190c42 0xaf406489ef056a) (w 0xbf431d82ff0d4e 0x188424086010602 0xaf630c82970a02 0x14040e08b59042d))))) (q (q (q (q (w 0x316217ec2bd0c32 0xb2c16d8217056a 0xaf430c82970192 0xb2e310850105fa) (w 0x66428b82330581 0xbf41658ced0c32 0xa5c2808621057a 0x146c4c183ba857b)) (q (w 0x14dc0e183bd033a 0xaf430c85010a72 0x27e43b042cb8c42 0x1d5c28a857d0866) (w 0xf3c1e58db30176 0xb2c2c685970e72 0x153415e86190a02 0xb2e12e8654857b))) (q (q (w 0x28fa02fc62100bd 0x18641b1832d0332 0x185c1e8851485fb 0xc065dc843685ff) (w 0xb7c16a829705d1 0x1564377845c87a3 0x2432218c3cb0c2e 0x19d411f8447093e)) (q (w 0x18f453583870cee 0x22743128b3b084e 0xcd2219c6050632 0x9a44d4433581d6) (w 0x185c1e5809a88bb 0x8f420f86c68137 0x2aac1c783890ca6 0x37c08745179552)))) (q (q (q (w 0x1a9e65b869a8a9b 0x109c48546ef9136 0x18144e5864b1952 0x1894326849f0c4a) (w 0x282c16e84470c0a 0x17d431c895c8f23 0x1e1c5d6836c8f5f 0x1f1630b8b688f77)) (q (w 0x1a223e4c2e5177d 0x1f2e31185d5171a 0xc741c3821f0c95 0xb741238b1a8f9b) (w 0x211634689c49077 0x23521f6c68f07d9 0x3c429f48498c36 0xd361b3834c8a7f))) (q (q (w 0xb2215dc3390575 0x155c1da42c98c1a 0x21d62f28ad0876b 0xbf234ac47f0d29) (w 0x1a4468c42fd86ce 0x224e3488aae90ef 0x44232fc6910cbd 0x158c27441118c3e)) (q (w 0x17b62f68d3e89d3 0xa2a44ac20b1961 0x15140bd428b8d22 0x225e3068c7282f7) (w 0x148a450c0d91a29 0x182c1784207840e 0xe66307839885e3 0x121a103c20704cd)))))) (q (q (q (q (q (w 0x150c284426794de 0x1426569862c890f 0x1c8a28bca6f0a2d 0x150c43845238a86) (w 0xa1439a460f90f6 0x18b60dd80bd06c6 0xc062bf83011931 0xfe20b8c56102e1)) (q (w 0x15c405243f98792 0x23a40044723860e 0x1e8c0ff8b708013 0x22961438c8e8e6b) (w 0x1fd2454c31d1661 0x24e2455c8710a92 0x138c0a148af91ee 0x22c660c875b0806))) (q (q (w 0x127e313849f0c99 0x161e0418587086d 0x22ce170836305ad 0x26ec123843f09d1) (w 0x22e616e8b1b09e6 0x227e3068325113d 0x21820c3c07f030d 0x10f458d48618882)) (q (w 0x316c10b48bd887e 0x230e6ba88e7117f 0x22fe2fe829d117d 0x230a463c3371709) (w 0x57a461c2d9053a 0x267c08a813705ee 0x233602187f49197 0x234612082470a5d)))) (q (q (q (w 0x75a469c5ad0d11 0x31d20ebc2e70326 0x6540fe48d58226 0x239e02a890491bb) (w 0x23ae31b84eb0d05 0x14d629a8d630389 0xa7431d847f0f89 0x26d45b98217189a)) (q (w 0xfe404d85010c42 0x1fd42a3887b0c2e 0x299a31dc5411156 0x150c56148ab8996) (w 0x1df408748f18c0e 0xc741c7477d8212 0xf0c38148f384c6 0x1f4421488031af6))) (q (q (w 0x1c56e80690922 0x424086801f01ce 0x2aac3ef855d100e 0x136428b831f08c2) (w 0x18143fd84f5087a 0x1afc358852109f2 0x200c6bd836c8787 0x17ac34488bf0b1a)) (q (w 0x1d8c0dc88a71ab2 0x7430f870f06fa 0xf0c07b82130926 0x1f7c40386e90472) (w 0x285c26b8aab1552 0x13d421e84d90a2e 0x148427c86050ff6 0x1db40b288a48787))))) (q (q (q (q (w 0x1ac620c8429188e 0xd6432285f50949 0x81c1e1838d100a 0x285c0f086b10806) (w 0x10f426c84610a2e 0x2aac27a84f909ae 0x1f7c2ae87fb100e 0x14f21e1c7ff0c0a)) (q (w 0x187c0dd8a1d12e6 0x22fc0dc88a6894b 0x7c30b876301ee 0x1e943528803003a) (w 0x1c3c252880501fa 0x8e41ac8241048e 0x201c10386c7071a 0x2012103c2530ff6))) (q (q (w 0x43459780fb0a4a 0x294c04c8571094e 0xc3463e8595071e 0x22a410382eb040a) (w 0x1f7c36e84f11526 0x13043d486050cd6 0x1fec25b871d0eb2 0x1c52102c807097a)) (q (w 0x35643b6829d00d6 0x1d8c0dc8025114e 0x3ec1098087003a 0x3dc1be86b70ff6) (w 0x137420184d70f16 0x12f43fd8807096e 0x203426087a90e1e 0x129a012c7ff0a26)))) (q (q (q (w 0x16540d78a530f4a 0x2741c182610dd2 0x21c03488a900f2 0x42400f80e7000e) (w 0x18143358025021a 0x2f5c36b86bb0d5a 0x1d6420186b50d6e 0x1fec25b84dd0e3a)) (q (w 0x1fe43c58807097a 0x1ea43ef84d718ae 0x20343ff880b0982 0x170440140078a26) (w 0x1e9403a847502ca 0x98411f823b0eda 0x96c18e830d0d8e 0x201c003838d0712))) (q (q (w 0x12dc405855d0ff6 0x315c3fc84dd097a 0x1ea43ef84d70ffe 0x1484289880d0982) (w 0x1f1c2fa8644800f 0x135c003837d100a 0x81420140078fbe 0x12f425b87fb100e)) (q (w 0x11843ff8513101a 0x15fc07b8430804b 0xa94623849b1af6 0x2014012843907b2) (w 0xdf43c584a509ee 0x13043d487df03c2 0x202c3ff8513101a 0x8d421a858a804b))))))) (q (q (q (q (q (q (w 0x15d45f180a480d7 0x21e26f89a280f3 0x1d6a04ec4df1075 0x1eec253405180a2) (w 0x1cba102c71d0eb2 0x2a6457b877d0e26 0x278c6004207996e 0xc86141832085d7)) (q (w 0x17ec2f4802f120d 0x10d630588888863 0x292252c0f715f9 0x12dc28485258df2) (w 0xb7427a841d099e 0x189438f809d15c6 0x18940a144cf89be 0x2b8c38e875909be))) (q (q (w 0x189429087fb100e 0x36c40684bd096e 0x200440784df09ea 0x162e2f588be8a13) (w 0x229a284c5090ffd 0x6ec284829f0202 0x6ec1f2853c8b83 0x1cc63f45eb8a12)) (q (w 0x17042f58763031a 0x1ffa106c1bb041a 0x239426b83d70936 0x30a407b87af17b6) (w 0x23a40dd85551b12 0x14242cb8509041a 0x42400f8a46841b 0x20041298b0f196e)))) (q (q (q (w 0x17f434484a509ae 0x19ac3fd891f0bea 0x15441c082e90b2e 0x174440687ff0f16) (w 0x1f7c31085091016 0x128c06744a5841a 0x311c03d807109a2 0x1c3c0f081650ec6)) (q (w 0x291c29f82550eda 0x17441c087fb0f52 0x142410687df1016 0x171c2b88be88947) (w 0x1db412d892108ea 0x1a84251845d1352 0x15442cb87fb100e 0x202c2e8880d0c0a))) (q (q (w 0x128e10687df0a12 0x1d8c0ea829f013d 0x128c00e80650302 0xf841f28add196e) (w 0x1e2c17484a507ae 0x1f7c2a483810c42 0x27e106880b0ffe 0x17dc23b8b430d11)) (q (w 0x128e2a88110841b 0x27e284809f0ff2 0x24a2252c4c109f1 0x26c29fc2171276) (w 0x309c10183d7041a 0x142431085970a96 0x200c30b87ff0a02 0x27e284837d013e))))) (q (q (q (q (w 0x133a101c0c10bc1 0x20343ff88070ff6 0x2004284c80b0ba2 0x15565a88d3c8a97) (w 0x16c43d282ff1005 0x1a0c2c685ad0b3a 0x35d40d485f916c2 0x71c17483d115fa)) (q (w 0x145c50b81e10786 0x181430f87fb09f2 0x27c4028513101a 0x13741be880b0702) (w 0x200440787ff09b2 0x200c58c8b608b63 0x2bf40d48a670bf2 0x1df417483d101aa))) (q (q (w 0x201430f87fb038e 0x1e2c3ff837d0702 0x17062a5880f013e 0x12f42788403000e) (w 0x1fec40385b1096a 0x136426e8513101a 0x152c407878b0ffe 0x13c400345b19002)) (q (w 0x20142d885470786 0x1e2c2a5880f013e 0x144c406880b1002 0x17041528402800f) (w 0x12d425b80250a8e 0x1c20e84f509ee 0x144c40687fb100e 0x20043ff880b100a)))) (q (q (q (w 0x1e2a5880f013e 0x1c7417a8a2113d5 0xc0415281a91006 0x940e3854707a2) (w 0x187c1c087fb100e 0x107440787ff06fa 0x118427a84b7096a 0x2014289880d09ee)) (q (w 0x311c1e3880b013e 0x1c26b84ed09d6 0x1e2a5880f1002 0x12444018d7b0019) (w 0x78423d8add0716 0x42400f87a901ce 0x13e2006c80b100a 0x130418f80258a2e))) (q (q (w 0x2340b28c1e81cf 0x10642148c470eda 0x78435c838b0dea 0x137407387a9001a) (w 0x16c5b387fb100e 0x144c4068605021a 0x2c3c523400d9016 0x1d8c006825301fa)) (q (w 0x40c080801f0212 0x20343ff800701ee 0x27c40287fb0a26 0x20043c5854b101e) (w 0x8ec11f852e800f 0x1dc21e1c8d1071a 0x11bc62344918c3e 0x2d840f384ed07ee)))))) (q (q (q (q (q (w 0x11fc2ff85f7116e 0x6e43b18073079a 0x142440780070902 0x137c40741e79002) (w 0x3dc1688497179a 0x1ffc23b85f70be2 0x16340f38801000e 0x35ec3c389eb07ae)) (q (w 0x6e43b184511006 0x17ec04f88050352 0x79e40580070902 0x133c407800d092d) (w 0x3dc081878b0ec6 0x11dc04f87fb100e 0x174440687ff0902 0x36400880b000e))) (q (q (w 0x3428488a7101d 0x79c40080070bfe 0x14241748afc801b 0x17fc1c0849701ee) (w 0x3400387ff08ee 0xba417541e79002 0x137c407837d16c2 0xe0404f81e709ae)) (q (w 0x1ffc2ff85f70be2 0x1e0068801000e 0x12f4279841f0c91 0x79e2408a66801b) (w 0x203c34783311871 0x13d426b87ff09be 0x203426084f908c2 0x1fe40b387a90a26)))) (q (q (q (w 0x2f5c51d4331800e 0x13f424380bf0d36 0x200c44d894d04aa 0xcc42ae85570fbe) (w 0x203421484c109ea 0x20143fd88070a26 0x1db43c5880b013e 0x1fe40b387a902d2)) (q (w 0x1a446594331800e 0xa2423a89de899f 0xf2c2f48a6689e3 0x9c63a88030aae) (w 0x1db412a820701aa 0x105c3ef854709e2 0x20143fd801d0ec6 0x181400387f9013e))) (q (q (w 0x1c3c25e84b51016 0x2034260878b0f52 0x61c34f44f38a26 0x311c12a846f0eda) (w 0x108447c81e10fbe 0x175c384880f0c3e 0x291c20184950872 0x94c27986a519c2)) (q (w 0x20143fd880701fa 0xcc400387f9013e 0x1ea425b84bd096a 0x144c40684c10f16) (w 0x203c30f8420813f 0x1ea404f84d709be 0x203400387f90982 0x252c52f409f8a26))))) (q (q (q (q (w 0x29e461c82810c46 0x137c407861f0d1e 0xcc400387f909ae 0x202c289880d0c0a) (w 0x1ffc04f84f5013e 0xd342c582d8800f 0xcc603988dc813f 0x9b2003c0071001)) (q (w 0x30e4311864d050a 0xac0ec426d86d6 0x12dc48640238046 0xac615887fc8057) (w 0x254a279c32d000d 0x212456f44238846 0xb9c30d832d0b9e 0xd8c66c82d48a13))) (q (q (w 0xb9c30d82970576 0x142215dc04317ba 0x10c15d81b30372 0x10741528a928577) (w 0x43c03384f7147a 0x210c441886509be 0x1fd431d8a490f7e 0x223c54d80d50f42)) (q (w 0x1d240e1887b0dd6 0x212414b861b145a 0x2822284c2e1065a 0x28b4284851399b2) (w 0xa5c170861b065a 0x145e08487a08a13 0x28643ea8a6911a9 0x514289452f90e2)))) (q (q (q (w 0x35c15f81770a5e 0xb5407b851701aa 0x1efc14b82e10c36 0x2d8a289c7a11492) (w 0x14be66c851782d2 0x19c3c081691205 0xd9c66c87a10fea 0x145c3c0454b80b6)) (q (w 0x294402d80670a96 0x18ec3d087f502ee 0x2b7a28bc24904a2 0x14bc4fd454b81d6) (w 0x16c12482510a2e 0x5dc52880670f02 0xa5c0df854b057e 0x1e84170863b0c36))) (q (q (w 0x27b443d85130fea 0x1fd431d850906ce 0x215c445829705c2 0x9464a687808493) (w 0x28da284caf1148d 0xbe406940298052 0x2b9410b874308fe 0x564046808b0112)) (q (w 0x1c3c081874281a7 0x7842768ae485f3 0x4d417c80d28a27 0x4a40b2807d00f6) (w 0xc1c1c440d380fe 0x34c1ac83631032 0x2b422f40d380fa 0x4ac17c815a815b))))))))) (q (q (q (q (q (q (q (q (w 0x4d603d82f88253 0x2e2027c04f0159 0x92c0278059089a 0x4d40b0824f04ae) (w 0x4ec3a18119002e 0x1fc0b281290cae 0x13e04580d300f6 0x59412582f9045d)) (q (w 0x132c4ce40ad80f6 0x2ac02689c68253 0x2ac05680b88157 0x113c22c85130116) (w 0x594069812915ca 0x1d0a027c04f00fe 0x13e03d804f0e1e 0x321c055c2f902b1))) (q (q (w 0x1f40278217022e 0x4a4572808d00f6 0x13e03f816501a6 0x22409381650155) (w 0x1ec02780e90e86 0x2b92027c07d190e 0x227443984d103c2 0x12d400388710c1a)) (q (w 0x4e41838965066e 0x23404580e9026e 0x1ee08a804f02ca 0x2dc215844f15c9) (w 0x4dc09c82f70956 0x59403d815b01d2 0x2c203dc115009e 0x55c3cb88cb02a2)))) (q (q (q (w 0x59403d80f702aa 0x1344572407b809e 0x564046815d0956 0x4e2044c165022a) (w 0x594080808901d2 0x13e03d8115009e 0x1a03dc11b107d 0xd3c4a140898fa6)) (q (w 0x2b606a82be8157 0x5ba058c21d151d 0xe542e285cd04ae 0x34e1ce833e816f) (w 0x11a08ac17f04e5 0xa142e6817307ea 0x49e62a81d6808f 0x227c19284c10da5))) (q (q (w 0x4e601086a8826b 0x5462018bd71a85 0x5560ae845b02b1 0x32dc27a80bf14c5) (w 0x55e4a6842904aa 0x256a0acc2e1000d 0xc94052415b8522 0x586140829282bb)) (q (w 0x23fa0b7c6bd000d 0x2924003417385ca 0x8764d88a0483af 0xb84246833d0561) (w 0xb94224422f8d22 0x88e11182a88497 0x2752127c323014a 0x59c13a8b111366))))) (q (q (q (q (w 0x1a3c4bc826c84af 0x49c642426d85ca 0x26ec3388b06824f 0x272c3ed83270626) (w 0x213427e854309f2 0x137c3128827109e 0x18b409384e109b6 0x137c42882e10aba)) (q (w 0x119c55b8578824f 0x13e412a8293883e 0xc9c54d80d51806 0x34e42828619060e) (w 0x13840938993001e 0x19ac00384f509be 0xa4c27c41278c4a 0x3546018255044a))) (q (q (w 0x141430c83071536 0x19ac4c9800f1a72 0xac627084df0c4a 0xbe6530833b0f61) (w 0xa1417c81670f61 0x2982158c4df0562 0x105217cc33b02ce 0xbe413a8b11059a)) (q (w 0x2732166c3690676 0xb8417c8b1110ea 0x13d219ec369052e 0x49e00381270562) (w 0x112c06a82551605 0xda417089b91536 0x1c24103820e8563 0x1edc55184fd01fa)))) (q (q (q (w 0xcb432589ed0aea 0x94c04e82b1060e 0x1ed42a4861b05ba 0x1ec43dc87ad0f4e) (w 0x1894302829705c2 0xda409384c1097a 0xcec19e4207800e 0xd32103c007040e)) (q (w 0x2c5400d85cf0202 0x105c17c861b135e 0x83e14b82e1050a 0x1c143a6868706bd) (w 0xb7404e87090e3a 0x1ec43dc87ad0f6e 0x81c28282bd059a 0x12f431286050702))) (q (q (w 0x49c260820f096e 0x137c5254207800e 0x49c2608007040e 0x215c15d8248824f) (w 0x1e12093c007024e 0x1e4a103c0071492 0x3445c420f89be 0x272c1938313010e)) (q (w 0x1e4c26086250c0a 0x1e8410782070f1e 0x19745334127824e 0xafc1838cb90346) (w 0x1d8406880c91092 0xa5c459805305c2 0x9ec51b850c81a3 0x217426184bb09fa)))))) (q (q (q (q (q (w 0x216c4f689cb02ee 0xc1c1968d1b057e 0x28b44d780f3028a 0x29243d980d1003a) (w 0x217c41582e10c36 0xd8c07b86250c0a 0x28b2068c84b052e 0xce465081458c36)) (q (w 0x34614b82e101a2 0x81e1708bf11941 0x272c107c4b514cd 0x3cc5e0424996a6) (w 0x81c1838ca1079a 0x1c06885e30be2 0x924075876081a3 0x6fc69c84b506ee))) (q (q (w 0xd342f185f105aa 0xce41968bf506c6 0x189414b82e1060e 0x96c4bd8776840f) (w 0x6a40ea81d300ce 0x1fa46b6836905aa 0x1884424876111b2 0x9261708c1702ee)) (q (w 0x81c12483690c7d 0x1e540688207028a 0xa5c170812710ca 0x28045b240d1800e) (w 0x27ea093c3a719f6 0x5161d786bd029a 0x512103c2e110ce 0x15dc36f414585c2)))) (q (q (q (w 0x110c2ca87530dee 0x1754313852b0a5a 0x130420d864d14ee 0x223c3e0887d0c0a) (w 0x51444388471ae6 0xd8c11c89ed0366 0xa5c17081a9065a 0xce419d8307040e)) (q (w 0x42405d80ac828b 0xa5c17089cf0f46 0xd8c16a841101ee 0x2b61708339028a) (w 0x2b430d80bb147d 0x1bac09389ce828b 0x2b40a2836b0d1e 0x1c14b82e101a2))) (q (q (w 0x2aec245822e815b 0x1222056c007015a 0x10c42740d1883a 0x516021884a824f) (w 0x2ad412a842517f5 0x1e4c3ba89bd14d2 0x18243f3884d105a 0x35ac0938043040f)) (q (w 0x92c0568a8b0493 0x9ee43b869106d2 0x134c330872b1815 0x17cc3f3884d0c26) (w 0x36c348824b10ee 0x251c5dd42b18542 0x16140b084b50b9a 0x17b44498b731622))))) (q (q (q (q (w 0x17942fa86350c66 0x9ec2a886210562 0x9ee3488369015a 0x17f412c814b05bd) (w 0x18844da859b0382 0x1cac604414b8aa2 0xac615087e7109a 0x1e243cb8a950f31)) (q (w 0x2b40b482488577 0x9d410884cf0296 0x1a441b4824b04f6 0xf4683424990ee) (w 0x1ed406f8b6d021e 0x1824417886b0fd6 0x10945348a988497 0xa4406f850b0f6e))) (q (q (w 0x7c440982a90bba 0xe64595427b82fe 0x1e9c27e80df090e 0x9ec3f787e30fda) (w 0xc1c6b5824b0c12 0x92e50282390686 0x36c2e285710561 0x92c13dc5510b36)) (q (w 0x9d41a186910542 0xa8413d424b940a 0xaec13dc2750d22 0x74a158c343140a) (w 0xa3c0e48a97035a 0x5fc40981f1084a 0x35ac3c487970f32 0xaee021884c835b)))) (q (q (q (w 0x92c13d81ad0561 0x8e41a183070c7a 0x6b60568249140a 0x1ec4125c0670a99) (w 0x10c3c987e70eea 0x155c2be85cd08ea 0xd0c34880ad035a 0x6b61248a0504ea)) (q (w 0x22540a5857d008d 0x6b4172855d144e 0xa841248a0504ea 0x11e1b48691015a) (w 0x52e3ea8a3318e9 0xd7a0d6c4bd03b5 0x1bea0edc6df0e02 0x1e8a124cb5b18da))) (q (q (w 0x3645da427b93f2 0x176459d42b1855a 0x8a411681f4859b 0xb8618e86e88453) (w 0x27b2166c2cd0559 0x3c00342f986ce 0xc4e1b48c48801f 0x13e426081670f09)) (q (w 0xcb624f80e6864f 0xcee14d80eb0581 0xcf6038806d0ea1 0x27f219fc4d90b11) (w 0x248c59d434387c2 0x134c3d8434d8c16 0x22c1bf815e869f 0x4dc03e853082bf))))))) (q (q (q (q (q (q (w 0x31bc3fa407d82be 0xc7c3d841378fc2 0x12f43284367902a 0xe56306864a86ff) (w 0x18341918ca70c95 0x11366cf88c08897 0x1a227c62312c1 0x10c3f3445b8cf2)) (q (w 0x1c3422644898fe6 0x187c42286310d1a 0xe6455c8bc2889b 0x1fac6b580fd09fa) (w 0x22ec18087ed04a6 0x2ac237842d078e 0xfb40b381e118c2 0x12dc1c087ef0fc6))) (q (q (w 0x1e9c5248007097a 0x11343fa868f0982 0x1082055c7f3096a 0x1e9c30f80ab09ae) (w 0x1f9c22687f50982 0xe6609a816e8157 0x1a226c4ed1a95 0xe643fa448d945a)) (q (w 0x1e2427a848909ae 0x29321ccc7f30156 0x13b46d544899622 0x1e9c4bc8420899f) (w 0x1fdc30f80ab0732 0xb4e2f282d28157 0x1fa21ccc5810b4d 0x23343f340ab8156)))) (q (q (q (w 0x1a1c0c2856e8843 0x3f41af86a5015a 0x100c48687010e8e 0x1fbc3f186f70dea) (w 0x3416e82530702 0x27e426f86250c0a 0x2ac3f988cd013a 0x2ac3f988cd010e)) (q (w 0x2ac3128ae2810f 0x21c3f344e18fd2 0x10843f484e10f12 0x14941cd40878fe6) (w 0x111c27b87e88843 0x1f8c102836d087e 0x56a102c66b0fde 0xf6467086c70c52))) (q (q (w 0xe1463a8185040a 0x13f447885750ae6 0x1fbc3f187ed1ad6 0x81618c87eb0c12) (w 0x1a21fc0870fc1 0x18344c740f181e2 0x1dac08f822089c3 0x144e3f1869b00c6)) (q (w 0x1dac03f81650165 0x2f5c27b84610132 0x1fbc3f1825b0a26 0x3e401d84090832) (w 0xa6c003407f80b6 0x2ce2b986528133 0x262a14dc0431105 0x86c635440981be))))) (q (q (q (q (w 0x182437c838f1676 0xad40fd421b862a 0xd14003451383ee 0x65e0cb8006868b) (w 0x1a0c5c18b000d 0xb0c00342bf857e 0xce619c80068587 0x1a160c2c1000d)) (q (w 0xa8407a42b98572 0x3b6076800681eb 0x1a075c0eb000d 0xad400340f381e6) (w 0x145e30d8006856b 0x1a173c2e7000d 0xb8c00341918322 0xa5e14b800685c7))) (q (q (w 0x1a14cc299000d 0x64c00343338666 0x6660cc80068327 0xba20cec19d000d) (w 0xa840cf42e98542 0x69615081a4833f 0xd420d3c2a1034d 0xacc00343518542)) (q (w 0xade15b80068567 0x1a1a4c349000d 0x255c0034347868e 0x14be49380068a4b) (w 0x1a2bbc965000d 0x274c003458993f6 0x17064b580068b63 0x1a2e2c9a7000d)))) (q (q (q (w 0x27cc00345cf922e 0xd5615083548ba3 0x1a2eacabb000d 0x1f7400345d79506) (w 0x17ae58a80068bc7 0x17a21d7c3af000d 0x18bc00345e98542 0x186637980068be7)) (q (w 0x1a30dc741000d 0x7bc00342ef85de 0x189e5ee800683df 0x1a20ac415000d) (w 0x2764003462d97be 0x18c64e480068c5f 0x1a31ac9ef000d 0x23b4003463f9972))) (q (q (w 0x194e64880068ca3 0x1a32bc9db000d 0xf3c00345318a62 0x2f605e8006879f) (w 0x348a06dc2a101b5 0xa84067465d8542 0x19863648006819f 0x1a338c2a11a1d)) (q (w 0xa845dc46799092 0x1a1e37580068d07 0x1a346c6d9000d 0xa840b842fd85fa) (w 0xc06150830082e3 0x5219ac335000d 0xaf400340158542 0x1a7e4598006857b)))))) (q (q (q (q (q (w 0x1a150c2a10861 0xddc003433b8676 0x10c62a5800686ef 0x1a117c22f000d) (w 0x144c003407d80fa 0x40c0808756800f 0x26cc1ce8c8c8a27 0x152e0708caa873b)) (q (w 0x1b1a356c3070581 0xccc16046b18dfa 0xc3417042998532 0x1f40af857685c3) (w 0x12ac215883480fb 0x48e091825482bf 0x32dc34d89c11b15 0x226c1ad839b0dc6))) (q (q (w 0xcce1c4812516b6 0x362a215c41d14c9 0x20fc37746b581ae 0x183416646b58d6a) (w 0x37c19284e0859b 0x1ae64e587a08d6f 0xb1c48482290b61 0x2f40808103190e)) (q (w 0x2f60dd82e30ca6 0x189416e87cd16a1 0x1a6c20e87208453 0x16c60218864858f) (w 0xf242bf85570a29 0xc6425188148793 0x90433a88590af6 0x213c1fe874f0486)))) (q (q (q (w 0x8c01f8c150d4a 0x209c42881d9125a 0x2f8c14782910bb2 0x177428684250552) (w 0x18242a4817f159e 0x2b1a011c7e71812 0x1a5a01fc2850d1e 0x67a286c167060e)) (q (w 0xd3c42b457b8462 0x15e21a7c319062e 0x193459d8579884e 0x1b1a329c3190c1a) (w 0x1840ec469795c6 0x156c0c985188d7b 0x1a3c13a83a68ab7 0xb240bf85788d7f))) (q (q (w 0x13da2bcc2010ade 0x1b262ae85cb08c2 0x11cc5ca84eb12bd 0x257c2658b5688e7) (w 0x1bc430b83cb076a 0x1e4c347825501aa 0x215c09a87b08da7 0x1a3c30885690db3)) (q (w 0x28144d986d88c23 0x1b4c30887748db3 0x81a308c7930db2 0x8a369c7e70a8e) (w 0x15a4378810f039a 0x184442689eb0da6 0x213c20a85470db2 0x1a3c2c6859d0b2e))))) (q (q (q (q (w 0x1e4c3f3861f06d6 0x4d454387b08047 0xdac34784150db2 0x2d3442b84a30c3e) (w 0x1e4c30f836b0046 0x15344e687b08047 0x10543ba86d900ce 0x2804144829d0c72)) (q (w 0x187c1b580231622 0x8e3c987e71096 0x13d406a820f040d 0x1f9c2a3877504aa) (w 0x24741ce41cd8f26 0x15a4239816b060e 0x2c3c3d8836b0d1e 0x734056416b89ae))) (q (q (w 0x135c13a884b02d6 0x1a0431185f716de 0xdac34780230b3e 0x213a0b5c6050c3e) (w 0x2d0442b816b0946 0x1a3c011820b0b3e 0x281c3e44023902a 0xfc31f86d90b3e)) (q (w 0xdac30f884b0046 0x21543c988150d1e 0x147411a80388047 0xd3c40a403f8336) (w 0x13d426e832c82d7 0x1f9c3f481370f4e 0x176432541378c0a 0x81e26084e0839b)))) (q (q (q (w 0x1ec442b8235864a 0x15f417f432d9096 0x1e4a17fc4d51486 0xd3e3d88857026a) (w 0xd8c198865d013d 0xf2c62e855705ca 0xfe41f3439d850a 0x11a43014405880a)) (q (w 0x120405185e9077e 0x1e7a239c5570796 0x15363bf87f304aa 0x1e8a2b4c0f11155) (w 0x1e1427b84df03c2 0x1e4c3d08b710982 0x1dd426f87828c07 0x13dc0f0899304aa))) (q (q (w 0x18fe12a87f48c23 0x19c3b346d38f02 0x4d430887a7021e 0x11fc53380d50da6) (w 0x11d427c8603096a 0x1846230846f08d2 0x290c483857b0a29 0xf2c30b86110716)) (q (w 0x15ee234846f0aae 0x6462683bf08b5 0x11a4237838b002e 0x1e1412a87a68c23) (w 0x130431f87a08da7 0x3540788b030da6 0x12d42bd86110d1a 0x11d423083cb09f2)))))))) (q (q (q (q (q (q (w 0x13241948a668af7 0x257c3ba85fb00ce 0x10c28a87930fce 0xf2c30b857b0afa) (w 0x11a423784750aae 0x1ec464f88148653 0x16ec23084f709be 0xc1c3eb86251676)) (q (w 0x20522bdc571014a 0x15ec36484df05ca 0x189419481931676 0x16ec2d785bf0ae2) (w 0x1ec45d086948af7 0x290c3eb85f511c2 0x155c30b857b0a2a 0xf2c234846f08c2))) (q (q (w 0x225a2bdc3290326 0x22ec31e83190c06 0x29e42d78c3e8c07 0x2e84308c68f0d0a) (w 0x18fe62e846106ca 0x18fc52b81e10f55 0x354107463f8c2e 0xc6411b820f912e)) (q (w 0x180c139863f0d93 0x11a423784610aae 0x5dc30283cb038e 0x15ec05d83290326) (w 0x18fe1e586c88c07 0x1eaa107c20f0551 0x1122364ca5712d2 0x1b22224c68f06ca)))) (q (q (q (w 0x112452b87ab0996 0x4d431f820f060e 0x3174234846f0aae 0x64c0bb86050796) (w 0x180c2bd80bb0652 0x6d42c582d68893 0x230c064841300a6 0x299a2c5c61f11d2)) (q (w 0x2dc42c586d388d6 0x155c30b86030892 0xfd4234846f08c2 0xca40ca83cb18ba) (w 0x19fa224c57b0176 0x137c3e0457b9742 0x162e26b8695069e 0x299c06a823509ee))) (q (q (w 0x7f42bd82e308d6 0x290c2df85af0b76 0x335448385190bea 0x11842ab863d0892) (w 0xca41fa846908de 0x132417f44498796 0x2a428a42ff89a6 0x185c2be8c050ab6)) (q (w 0x156a054c5570796 0x85c03b8b6f0b76 0x1efc308811d1046 0x18dc0f088e90966) (w 0x1e8462684df111e 0x12d426b80a910ae 0x185c28284f909ee 0x11a423784610aae))))) (q (q (q (q (w 0xf2c1948c5d038e 0x11fc05140a98892 0x6e43b043298902 0x205c14288ff0662) (w 0x11263028557046e 0x37c53384cb0f65 0x205a235c79501aa 0x11ac11b844905ca)) (q (w 0x2eec1fa85570796 0x2a40a288650c0a 0x132623784690652 0x156c2df82e303f9) (w 0x155c1e584c90326 0x2b440b44c987ea 0x1eca2dfc45d0af7 0x2eec2df85698ad2))) (q (q (w 0x51443284750eee 0x11a419480a90fd2 0x11ac08745bf88de 0x1e543f480670b7e) (w 0x2a423a87771776 0x16fe23784690652 0x180e26580e914cd 0x9cc0bb82e503f9)) (q (w 0x11ac11b8817050a 0x18463ca85570796 0x3ac19d85710341 0x185c30881930ab6) (w 0x51443286050796 0x132430187b307ea 0xca40548bbb0b7e 0x1122054c46f08d2)))) (q (q (q (w 0x3bc3b0806f05ca 0x205c265860314ce 0x18142ab846b046e 0x6861e5814510ca) (w 0x17640bb8b470c95 0x1ecc192889f04e6 0x1e542ab83cb0342 0x6860a288650c0a)) (q (w 0x205c003825b1351 0x1bc1fb865100ae 0x299c31680eb0ec2 0x106a003c5570796) (w 0x12d424580578d5a 0x21940548617000e 0xf2c2ad8571028a 0x6840c989070bfa))) (q (q (w 0x1e0d085690aae 0x85c69585a90d25 0x195c14c82e718fa 0x31740a2861701e2) (w 0x241c2fa83cb19aa 0x34d20d0c5570326 0xb9e206829980de 0xbec533862d01d6)) (q (w 0x64c64c8bbb0342 0x51405485570796 0x18941ca41a1800e 0x7fa1cac86510ce) (w 0x205c14283950d1e 0x14143d9832500ee 0x219442587950aae 0x10321cac1c7028a)))))) (q (q (q (q (w 0xa641ca80ef01d2 0xe561e585570152 0x16741fb845317b5 0xa1434785ca8893) (w 0x167463484c9902e 0x299c25a8c0310ce 0x14645dd8571072a 0x2a42ab83cb1932)) (q (w 0x684003814510ca 0x167431f84c8872b 0x219430280a90aae 0xe540bb81a1028a) (w 0x156e1ac89cc8993 0x16342d08a0b042e 0x14542e385f50bfa 0x299c25a8c030ae2))) (q (q (w 0x205c3d9828501d2 0x83c31f8273060e 0x2194302861710ce 0x1e540d08c5d028a) (w 0x2a414c840d02ee 0xe540ca83cb0aae 0x1a3c1da44c98992 0xc641074569850a)) (q (w 0xa143e485a68b43 0x17bc2fe85a1102e 0x2eec1e483f90afe 0x6841ca81770992) (w 0x2a42ab8617000e 0x64a003c14510ca 0x241c1e4845108e6 0x185c00385fb08fe)))) (q (q (w 0x59c0a040078aae 0x2944df830705d2 0x126443387b301ee 0x114c22a8bdb04e6) (w 0x5dc2b88b7307ae 0x4401f803307ee 0x241c28a83c90146 0x121424185e90542)) (w 0x11dc2fd848108fe 0xf2c30b85f10bee 0x219442580a90aae 0xce3ca8007028a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,19275956037725488262696618093675855876),(3,125905423769696),(4,9408947465916891103398),(6,4612235521360111845453),(7,8412152194057900466201),(9,119860593524869),(10,85771907293237),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1677901829),(17,17113464896),(18,2535588431865418743148354898239548),(20,32039854985043497856811029),(21,20771439044079435365527062735395242030),(24,8117414157133615939717),(25,1031440321265532981),(33,16979533911),(34,3837314625581896466439),(35,139654956851321),(36,141304223694912),(39,1026907036569444452),(40,13540410107939457957927),(43,604168542421437082797356056628),(47,127006345150599),(53,138554371768461),(59,299611715862578624195939508249),(60,314474553374984087561957031981),(61,67),(62,631416521322197805518631870516),(63,2286055078689020726009095928434257238654377993),(67,12953387048),(68,77078282130749906077515828),(74,609128766018722257764281925776),(75,8707894634869595381927),(76,12013690932),(77,15504023725),(78,572025878663061551),(79,74357387384384647255629974),(80,35062686146509020650971141),(81,981900731069595794),(82,572025880273846332),(83,270245116378251269),(84,15369642105),(85,106114147401768),(86,12953002036),(87,1416241616613537227243839726683101986807799828),(88,262462633281675482617090310160),(89,4612208491515674730556),(90,76473118312215738227761288),(91,633902075611568394062194532537),(93,17047003262),(94,127558852354100),(97,7674638254519052542072),(98,88859885123836129285840932),(103,5111711971772292256281481385705525),(104,2515281263461055165612601259868188),(105,5192920850440848420526422031278237),(109,139103723774005),(110,788221753809731704),(113,609136323133165828765366542398),(115,309520072249187610122347094045),(117,10000425012),(118,86321663090740),(120,10537312308),(121,10000310324),(122,702643465285042229),(126,463922444504342535),(131,932354537024651418),(133,69822255232231323395088406),(136,140203303690433),(137,490930293943975942),(138,4612140911129562161177),(141,991299),(143,981899629007347752),(145,3431369139829180932113),(146,35737148137501),(147,139103656943718),(148,986391683225854100),(150,9298154414233064145051),(154,4612231007312170688537),(155,41874576505863757036275067739261378600),(156,19948751929810361037955078),(159,76473265976266161054457892),(161,13503588686185123004494),(162,16979533920),(163,1022421580360491158),(164,8228238752157111845004),(165,802221719743082816760656986121),(168,8276203598841108847657971733774353),(169,468430990323638319),(170,932349587209011350),(171,20771337609745473716432562469499707396),(172,12953526324),(173,4501528025423814238227),(174,4686036011203349094429),(175,1004424226965930104),(176,1153049061714567341),(181,995401076537008181),(182,124804704387204),(183,140202632290356),(184,864759856120029237),(185,106114214838408),(186,224307217989731),(189,4280108551390592573478),(195,923325895078453383),(196,10773348923201055662084),(197,95119098552372),(200,92919806599220),(201,125905424130100),(203,95118829854772),(204,125905692565556),(206,125905155432500),(207,774711505958502453),(210,1026913085091250229),(211,1026915284114505781),(214,2576175538225075449395465035399212),(215,1324083581899038726),(216,1324114368627269641),(218,8560118008751278063751),(219,544994385696464934),(228,31435797894589808457883654),(230,563013732343971891),(235,12953296948),(237,3910998008641085620268),(240,17114554525),(241,81916367937553),(242,76773800096494868011032712),(243,125908846542995),(247,140754468184116),(248,454896551270432809),(255,1153061707910340784),(257,4501528025423478431763),(258,2843658110476627348137289390985422755347210280),(259,4612122900580148682772),(260,1806001728584532012),(262,77078097870489597529219142),(263,8449554610404226146340),(265,15089828501747556081668),(266,32947139744644019507281964),(267,12483674284),(269,563016478237302829),(270,76472232805458601143574664),(272,62870636630565721706995752),(273,490925348289355796),(276,172884213936292862358771471347516992602158),(277,9371990951015598104741),(279,139102986444852),(282,563003283292266516),(283,574473396463276075697048035348),(290,68726725247027),(292,14905541226988472541225),(293,238713322185367569),(295,4686036011199658041364),(296,9297807599668427956246),(297,51682885181459),(298,22541666254865),(299,990898032773144724),(306,14610298719827592028177),(307,14610384320109235150894),(310,77076142204822126062215260),(313,562979092895604761),(317,9371508999877523333144),(319,69825498669118),(325,76473561146694287958220968),(329,4021840612566875078672),(330,1513262807285071888),(331,1466420),(332,8560226112736333209735),(333,68177841971287),(337,35737148039185),(338,468430991934496847),(340,32988905898004),(344,19275834343267866352692088810019954694),(345,103916265316404),(346,101715899752500),(347,103914923008052),(348,846777896022474804),(349,139103522725988),(350,15504023604),(351,9002839868169239298100),(352,9002857882567748780084),(353,1107989974287040564),(355,2150175606767775954905848417927172),(356,68726724976693),(357,311992928832496105195600969769),(358,4612172442925298786324),(361,138003474841748),(362,104465954029718),(366,69827377741886),(368,15089999660526313381934),(369,12416524340),(371,70125372315536041654239364),(372,105565532782645),(373,74357756485899307659444392),(375,1098981674514022452),(376,4612140932571314167849),(378,468430992873889839),(379,12819341489),(380,1040437629144154287),(381,138553297854620),(382,125907034955828),(383,9335097462319497199820),(384,69219120677191388044263477),(385,9003056068993060733037),(386,58337681387912967446855837),(393,106115221471367),(397,139101106806848),(400,12483698833),(403,7121168360717880524824),(404,14161658060),(405,1148557009576755388),(406,1134992873776128020),(407,1010191112170172821290177101890),(408,8560320675682782093445),(409,2576128489248662484062457617948697),(410,81922609283096),(411,139100905914525),(412,106115557072948),(413,1098981674178469940),(414,1143994579432841342),(415,53332421566486),(416,35738289135645),(417,140203236384913),(418,103915459944500),(419,139100905906228),(420,139100905775156),(422,37782916828106973918961700),(423,9297861641218447556661),(424,1135012671898484789),(425,1010196854899879905402200621122),(426,1135011021691519029),(427,252569087675446006927650267140),(433,12953575596),(434,140200686117036),(435,864776898751414333),(438,495453140528439366),(443,120960373006388),(447,37783433390984235462533180),(450,3837386693622905667631),(453,14631444613),(456,9076694405056497369223),(457,140750441873565),(460,4706088549683936759602037243887789),(461,14905541226988472623148),(462,74357387384373100504326197),(471,1148524020200898612),(472,80273342496835),(474,140752857964720),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(481,468430990793515055),(482,178125984538628),(484,134155788370125),(487,1044961022799028276),(488,9076662879858434818198),(490,31435797845041965414162437),(493,144294180267732053650733324581469184737284),(494,1468220762757849094),(495,1468229558850871302),(499,126457663250566),(502,17114456257),(505,554003234286264358),(509,9335115478366401601705),(510,32040297616812779986280454),(513,15053020595190753755202),(514,1099004216918728838),(515,112709740839044),(516,292763115857354777),(517,1148522370932563991),(518,113809252466820),(519,1071986469257216049),(520,134702926594214),(521,120406322233476),(522,74357424277872794003636276),(523,12953395335),(525,68726725247036),(526,6510329933),(528,1000293939749591038855567892540),(529,563017031415865413),(532,68725986926609),(533,21103644608692307258302842933522841644),(534,140203236368577),(535,139103053660280),(536,1134989028707237940),(537,314474553374921016274036703285),(538,563017030409134125),(543,11274813480),(546,38387453479846891496267846),(548,631424986459495967258305724552),(549,563017027187785773),(550,1148540514217558056),(551,1130533806987444316),(557,63475837256996001871011892),(558,562985690300915729),(562,1010196854899879903752933097489),(565,8449595189532532580373),(569,8449590686489909428277),(574,262470492332655769768214151186),(579,4464575992131244728327),(580,1148524020469547165),(582,9002857885867223064628),(584,631416522428970897253002395718),(591,563013731471810620),(593,17114652865),(594,68725986951197),(595,269902968788186869195566759980),(596,125909249368228),(600,140202632290476),(604,130300517253180),(614,9335151509363181977757),(615,9408771827179080302737),(624,563000534983155732),(627,311992929976338370547801489474),(628,4095636594410358423596),(631,1148555359436914881),(632,106113610686599),(633,106115557081140),(639,17114832991),(641,15436906723),(643,37782953708079925550268453),(644,2109534022582507853443204684857350),(646,869295894964707389),(649,10134519894),(651,2007092),(652,1062977070777794724),(655,1071984270166614182),(657,164714279950016639465063052577125399937028),(658,1098981675520786484),(660,98531513050719486512644174),(663,9076897063739315093556),(664,1148513574035103796),(665,1139548157296091293),(666,591805464962388550286618984615),(670,140203236311206),(671,77078024051996352979517612),(677,4279883343371408973829),(678,92368641392660),(682,1416263395516112242652503687298147957785083948),(685,9224218816401005322303),(687,139648111247486),(690,71334740861516989099909253),(692,1148543812819755177),(693,468430992672546863),(694,5922750837791199965689772211765252),(695,563013729055580196),(699,103915527053364),(700,110016861793418370311692329),(701,66526896455732),(707,8117504253867792375965),(708,140200685781044),(709,5152356036673268064148646789554204),(713,4612230989719984816164),(714,1648386740299874350),(720,8449554610404561690660),(722,1148545463832322223),(724,1148555360443424943),(725,1144045712428351662),(728,68177841881175),(736,9002839868169843277876),(738,5111771392894879038907413972549684),(743,139100905914420),(744,1148519071593185332),(745,269902968640626434001976442908),(746,139101174136884),(747,1098981674178478132),(753,828760199649271860),(755,68723839320093),(756,70126147096801535897665589),(757,81922609283100),(758,1139548710005170348),(761,125905423990836),(769,1031444725285232787),(775,9298194966416557285481),(778,2150170653798176453410861072367660),(780,1148515222295814196),(781,990907380098187316),(787,11342487604),(791,9297906693159586332724),(792,7084297404314439647284),(794,1040435979876483124),(797,1134999473396588649),(799,574473396979784909760915480612),(800,125908846616723),(801,9076667380159930007702),(802,1148555359436914878),(807,1067422939064770652),(809,110016861820443816769265708),(810,4649056922773817245740),(812,67294743390343628106073905321132367893),(813,139103120875677),(814,702644564997996597),(815,16980123805),(816,9408965511654300860468),(818,69825498636367),(820,68725987065933),(822,8523538499),(824,851272699623800885),(828,103366442246196),(833,92370050850869),(834,1153061708313116862),(835,140200685658164),(838,990912327699300404),(843,21103969149529793086522174809884180524),(844,14499438108649850052614),(845,1787965337157812228),(846,77380550686333686760472748),(847,9076667376861260857396),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,119989097627480888124260356),(852,19948751844240868136501252),(855,3318025),(856,170158797841034071738532315251632666689580),(857,140200686092433),(858,14647255274312175951897),(859,563000534513197081),(860,9297731036828918054936),(861,3252501),(862,3837138962656105013255),(863,9408708776786176442543),(864,15089733919008555704326),(865,8412508017467434606692),(866,9408979022452914618525),(867,262470492037476332793191841836),(868,631415918704183109447483654172),(869,121509860581509),(870,3219749),(871,3252517),(873,1031439773321666640),(875,3252519),(878,3350823),(879,1769972931565568044),(880,1787960941393371154),(881,1783483730447679532),(882,990388907945888489057095680018),(883,1819512527466643500),(884,1842030525603495980),(887,119989097627480888392753170),(888,85767678763029),(890,14352044320389790793794),(891,14499618272979467206722),(894,563007134804615245),(895,8194380714003321626260839476830244),(899,3350847),(900,572024229798355023),(903,1286291),(904,17114833101),(906,1148555358832640172),(907,3252551),(908,3318087),(910,14942340130748496445506),(911,69827377504315),(912,14610298737421724516418),(913,1067457024059482233),(914,12839492372788973019164),(915,6936696433976968110220),(919,178125984538633),(920,3318109),(922,77379812726483349178138648),(923,68177841807427),(924,127558852821127),(925,80273342496875),(927,756685010740740136),(929,1026900988382969956),(930,864771401797632064),(932,1134987379439861884),(936,1143994578694602878),(939,80273342496854),(942,1035908187637710950),(943,80273342496792),(944,80273342496864),(948,1126004373065261213),(953,657604719426961424),(958,15089828501748629839892),(963,544992186539229222),(968,2576175541247500701399634892275772),(974,391835709247488007),(978,544996034964398118),(989,906210194384796718875747663942),(993,53332421566493),(994,9224480049372071608498),(997,631423777164660360175984369734),(999,15053034108739421585474),(1000,70125372265940914912419865),(1003,572025878662783005),(1004,8117432152838212714560),(1010,3984965149811403989012),(1016,1012666085185398941849200246788),(1028,4464575992130506661895),(1039,6567788573550718205980),(1044,1134992872366907445),(1048,19275956037725488262696618095085256710),(1050,119860593524856),(1052,906210194384828244073138995238),(1053,69827377741871),(1054,69825095983126),(1056,80273342496888),(1065,4280086028997496553522),(1072,69827377619015),(1076,1035953266741813289),(1078,572025877991931983),(1088,98531217857769513719308294),(1090,17114833127),(1092,4612235521360380043309),(1096,463924093772251215),(1099,563000534983155748),(1100,51682885394454),(1101,22541934731269),(1102,572025879938170940),(1103,562979093835128857),(1104,522446696249237523),(1105,122105418783588687511167017),(1107,140199679279254),(1108,68723839180817),(1110,1148553160883421371),(1111,77380550686333686760734917),(1112,1010197459362812227416389943362),(1114,563007134804353069),(1115,140200082030742),(1118,69827377635407),(1121,74357940948836445127516310),(1122,1035953266741813344),(1123,1139548160517324957),(1124,1040435979876712614),(1126,756672915240050728),(1127,1148557008570138820),(1129,77682892875752679025655998),(1131,1148522370933604502),(1133,1148519071996018838),(1135,2150190453584585897409895756611588),(1136,69825498636368),(1137,1071984270166769830),(1139,9371842310234642169991),(1140,17114325164),(1141,1153061708849963198),(1143,75324599894032),(1144,544994935452770372),(1145,68723839180841),(1146,1144045712428294318),(1152,657600871001948200),(1155,127558718603428),(1158,274854729019115366590001463342),(1159,8560329672983143260247),(1160,743151116342337574),(1168,14905446628855839596585),(1170,572010484829143110),(1174,3837377660034230853670),(1175,9335043388883103547537),(1179,68723839320117),(1181,140204578291884),(1182,68723839246384),(1183,11878801468),(1185,1153027619828400285),(1186,10133643272),(1188,9408839379524223475862),(1190,22541666271249),(1191,38387896237737305700835372),(1192,10133643284),(1196,604184562976222497390690885782),(1201,69823350833199),(1206,127005539819670),(1207,69825297104947),(1208,29139809804293),(1210,9408965512754617868478),(1211,1148553160883396798),(1212,14966071388),(1214,1126004373065261210),(1215,9999425558),(1216,1098999269451997332),(1217,1044961022799282309),(1218,69825498677335),(1220,29138735923205),(1221,35737685041172),(1224,1107989974287040563),(1226,1126035163149254803),(1227,3837138962656105013265),(1229,35738154770449),(1231,999887088206897294),(1233,68725987065947),(1236,68723839205405),(1238,157908300264026684373581145366796356141092),(1240,936844940499099784),(1241,106115557081245),(1243,1148519071995133975),(1245,314470321470415540720478142508),(1246,463926291520200745),(1248,14942159953224739758086),(1253,572025880273715260),(1255,1148524020201046182),(1263,936845490254913671),(1265,1108016912322150575),(1267,648584321401495593),(1274,66497856797758229383905413),(1275,77077581316609641717039261),(1276,572025879535558743),(1282,139101174472878),(1285,69827377872958),(1286,140754602934444),(1287,9298194926832661831741),(1289,9445881518899099713708),(1292,138553766912117),(1297,544968543817842708),(1298,140203236565161),(1307,32039854985043497856811012),(1309,3173137230899041058820),(1310,69825498669085),(1312,9408947493957323702462),(1313,124809201172684),(1314,307041168527758110209454997532),(1315,19949194611137382822494212),(1318,1148524020469465245),(1319,88514981232656),(1321,563013732343971899),(1323,981897982156210240),(1325,7674638256169058181253),(1327,1148524020469465248),(1329,2150175607069896720337864199553028),(1330,21103644601263457654040081686669410348),(1331,125908847050900),(1332,3837386660635610390535),(1333,138546250604604),(1335,68727262240860),(1337,3837377657284981891077),(1338,563013731270230075),(1339,563013731270221853),(1340,1148553159809441964),(1341,69827176046639),(1346,139103053660188),(1349,1153027620231151761),(1353,32039854998555396720312336),(1356,342311506240749574),(1360,88859885128367218314510342),(1361,32038858743756181790359570),(1362,7674638251220450508936),(1364,563013731270271021),(1365,563013731270271035),(1366,1148547662855405744),(1370,4280131070491999150116),(1372,468430992672825423),(1374,14631444600),(1380,4280113054993441464356),(1383,454892702778335252),(1386,69825297129531),(1388,141295700901952),(1390,47833453633555),(1392,1044943978355630216),(1393,69827176439887),(1396,19949194611138482535448580),(1397,108312969494662),(1403,342311506509103110),(1407,1144020420103487504),(1411,119688342092277903713206338),(1412,1108013067185807526),(1413,14831853662),(1414,292763115253374996),(1415,68725987065885),(1416,12953534641),(1417,110016824845891427021455428),(1421,69827377872990),(1425,69826371084375),(1432,35738154803217),(1435,1148553160413692102),(1436,4949482416688578096552797654696052),(1437,563017030878896181),(1439,126458804101254),(1445,896320791800627335),(1448,2576128491667288936085707345477676),(1450,62870636653085369849487496),(1453,69823350825001),(1454,92369111253032),(1458,1035925232349929606),(1459,68725987041367),(1461,124809335308436),(1462,29139004497942),(1463,1153061707239112879),(1464,119860593524760),(1465,135255434215631),(1466,1148545463832297679),(1467,544991084745760809),(1469,69825498636355),(1472,138546250604636),(1474,1139548160517439645),(1475,129757943210148),(1477,35738288988177),(1479,454899300049461268),(1484,7563957791726800871560),(1485,1071984268623061157),(1493,140204712960220),(1501,119860593524832),(1508,101166815166614),(1513,8707908163811694452869),(1515,119687567288493311217205314),(1517,1148555359906676908),(1520,1022421581635739802),(1522,572025878663061566),(1524,563013732344012859),(1527,32040297760945562395926534),(1531,121504558489687),(1534,468400752277233669),(1535,63778855731250),(1536,74357424264358696855126184),(1537,572025880273846364),(1538,139103590449316),(1543,15089914069593136472110),(1544,10773132750418941878293),(1549,119688342114800850189107244),(1556,1148522370530853014),(1557,1148515773058433174),(1562,238715522013962260),(1563,4058752127206894723113),(1564,1153061709118423233),(1568,1099008066954502340),(1569,522450546083667988),(1573,73752592446671708993806358),(1574,1135026966690889852),(1576,124809335333012),(1577,106113677393948),(1582,125907236135081),(1585,9445881521099733975212),(1588,563009333223759925),(1590,14905446628856040955950),(1594,4280113056093489889316),(1595,116011228922022),(1597,13745371881479),(1600,95669055627419),(1603,1564844),(1604,77380661420849021262028934),(1609,140202699489376),(1612,15369609380),(1614,104465954054279),(1616,10134519904),(1622,572024227247915055),(1623,9445872502353862099113),(1626,10134519928),(1627,47831507476487),(1632,140202699489400),(1635,1148549311250399352),(1636,572013783364026447),(1637,761200156045508728),(1638,15503843494),(1640,109407715909714),(1642,1112516666678870180),(1643,3837386691973973352455),(1644,138548599619708),(1648,262474421489161483201370275844),(1649,7674777876553801015432),(1650,5922750836580945777829956307550212),(1651,35738289037329),(1652,123615875086315979421130761),(1655,1044962118687047830),(1662,797194311400980488),(1668,140204712632477),(1670,572010484829044787),(1672,32038895664264827327799312),(1679,1026913082138239000),(1688,544755883902032456779906056312),(1692,563017031751532604),(1693,1153061709319602296),(1696,127005942448278),(1697,53332622827537),(1702,35738289037353),(1707,707148164357005432),(1710,9335151509363719110844),(1711,4462635249165255850931743800557700),(1713,8560226107788530868359),(1718,1035920281392980064),(1719,1035920281392979992),(1722,124807321944214),(1726,17614096561584327188230039128256880646),(1730,1035953266741813272),(1733,47830433693715),(1734,454896551270359060),(1736,648584319790686217),(1737,2150185501824687082370019671310342),(1740,14905541226988472598572),(1742,8117414157133615865989),(1753,15504023716),(1754,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c60184b110cd 0xbc53383f7096a 0x15c42c0819f006a 0x205c05485570796) (w 0xcc00381770b42 0xb5a01fc14510ca 0x170c0d481a18742 0xf5c22a852d0b8e)) (q (w 0x2f4c017836307ee 0x145427d85fd0bde 0xa8630b85570796 0x219c0d581db1415) (w 0x2e6c2c6859d0a56 0x15bc150819f0432 0x310427d885d1ada 0xf2c30b803f0a2a))) (q (q (w 0x181442f80a90aae 0x5dc2d088170fd2 0x5144328033000e 0x134413987b2807f) (w 0x219405483cb0602 0xe563ca8007028a 0x67c10582810731 0x1ecc2658a6701de)) (q (w 0x205c054855704e6 0xcc3ca80070b42 0xe545dd814510ca 0x219a1ccc03f02ee) (w 0x12ac2568c0309de 0x67c01a8a67096a 0xe64620809b0ae2 0x205c01f83951776)))) (q (q (q (w 0xf2c30b81770b42 0xcc003814510ca 0x4642788d5e807f 0x3bc3b087b318a6) (w 0xc1c265860314ce 0x9cc15488170f66 0x14642c08c990b42 0x1e5401f85570796)) (q (w 0xcc235814510ca 0x23ac2d689748233 0x14aa1ccc8e9072b 0x56c46f869b1836) (w 0xe6443386250592 0x1e7408c817902fa 0xcc42f882b08d6 0x13ec2fa8d6d19aa))) (q (q (w 0x14642c08571120e 0x217442585570796 0x1c3f4803f1b66 0x51443286050f2a) (w 0x13402582de8233 0x1d841f1804d87ee 0x299c1b180ef01d2 0x2cec3d984b5102e)) (q (w 0x2a4312815d1806 0x241c2fe8cd50066 0xf2c28c85810ae2 0x2eec0a288650aae) (w 0xce01f8c990232 0x167447484ed0d11 0x4645dd803310ce 0x241c28c85f50b02))))) (q (q (q (q (w 0xf2c01f8cd51932 0x24c10b40338aae 0x1674276845f115a 0x18dc1e48bba807f) (w 0x33f42e340938bea 0x324c64c857f02ee 0x30a208cc5570d12 0x4642cf8535128a)) (q (w 0x16c1f5803f0126 0x1e542ab83cb0c2e 0x23a414b82bd0fd2 0x15602a83908127) (w 0x1a2430d85f51671 0x2cfc2ce87cb041a 0xfdc1eb805507ce 0x23a442e8d6d0126))) (q (q (w 0xf2c30b82bd052e 0x181442580a90aae 0xcc003814510ca 0x16040cc85188127) (w 0x46430f80928233 0x24e1e585570066 0x3c43d9831f0af5 0x300c32584b514ce)) (q (w 0x17bc2f885150ae2 0x18142ab83cb0c2e 0x24c43386250066 0xf420aec14510ca) (w 0xefc65083e31ac6 0x175c533819d0652 0xc7c3d980f10e1e 0x300c32584b5060e)))) (q (q (q (w 0x2a430b85710afe 0x51443286250c0a 0x205c643815d000e 0x4640498867015a) (w 0x5e61e585570066 0x934650853507a1 0x14642e185cd033a 0x2b43498c8702f2)) (q (w 0x1c0a280a9057a 0xf2c2ab80330232 0x2432003c15d0126 0xfec0b540338cca) (w 0x234c631409390ae 0x5763fb844d11d2 0x2eac2e1845905fd 0x15f438888cf0d16))) (q (q (w 0x29020b5c5570796 0x5f627681798bde 0x25f217fc47f08e5 0x12bc258871506a2) (w 0x23a431b84cb0956 0x5dc25c851886a3 0x155c1e585a10632 0x10c3d08483096a)) (q (w 0x15a439a43918f26 0x155c33583510d1e 0xe6614283cb18ba 0x1e341cc89850f45) (w 0x1c3c980430722 0xb942864399896a 0x171c2c689f9069e 0x18946018d390ae2)))))) (q (q (q (q (q (w 0x261442b43a1850a 0x27a1d0c3a107f3 0xb9466a83310abe 0x155c1d080bb06c6) (w 0xf2c62e80070152 0x1824136409f850a 0x9b41a88c4c84db 0x27c347856903fe)) (q (w 0x317425a80070aae 0xfea04fc2850796 0x2a42ab809f0afa 0x24c37882a8813f) (w 0x301402184d302ee 0x155c1e5863d0afa 0x23d41fb40938152 0x17342e181eb04e2))) (q (q (w 0x7a416b41eb8d26 0x1745314097812e 0x7c27a843d1526 0xcfc45084f9021a) (w 0x290c20c84d1069e 0x51c2e380f70b3a 0x7ac4748351012e 0x17bc2fe81771702)) (q (w 0x185c28a8c410a32 0x182425a80a90aae 0x1ec1cc83cb18ba 0x25e04f80070126) (w 0x313414c870f0e91 0x188c256864909aa 0x168452b41e9896a 0x20a43d541eb989a)))) (q (q (q (w 0x37c17381eb0996 0x180414682ab055e 0x7a42888617132a 0x15fc0ca848302ee) (w 0x24c04f80970ae2 0x155c05486090732 0x300c1fc409f8796 0x27c30f80bb03d3)) (q (w 0x15c40038093096a 0xfac01f409f812e 0x17d41a88a430892 0x4ac098810683d7) (w 0xf04039803907ee 0xe614c82fb0e1e 0x137c2c58135111d 0x290c265834f09ea))) (q (q (w 0x12d40f58c870072 0x335448385f50916 0x24c04b857f013e 0x155c1e58c5d0732) (w 0x2f6a01cc0070152 0xd44521859d09da 0x338a04bc5f50127 0x1e0c57f870f067a)) (q (w 0x132c0ab8a43149e 0x216441287c10a96 0x91463480970fee 0x12d45c081351806) (w 0x24c44740978c12 0x1ec04b885717ee 0x16745b840938bea 0xdc434783510d02))))) (q (q (q (q (w 0x1e84601878d0f46 0x15c42c080930722 0x301448385190bea 0x155c1e58cd51932) (w 0xe425a80070152 0x16342ce827a8127 0xa8432787a2812f 0x114c6b787990962)) (q (w 0x67c01783f707c2 0x132c5b880971736 0x225c192878509a2 0x1e4c1c887a10f1a) (w 0x1c05485570796 0x24c0bb8039096a 0x1a4c1b181a0812f 0x170c2f785fd16ca))) (q (q (w 0x7a204fc5150b8e 0xf8422a809f0ae2 0xbc1fb80110c2e 0x2a42ab83cb033e) (w 0x24c05d84b50072 0xb3c4ac4107800e 0x243c31087c5058a 0xf9c256834f0a02)) (q (w 0x2ec08380130d96 0xfdc2028483000e 0x2a42ab83cb005e 0xe4049819f0022) (w 0x9443fa41078c2e 0x16f407b8aa50c92 0x188c28a82d90ae2 0x1a240bc82e90bf2)))) (q (q (q (w 0x115422984b1141a 0x23a430f83510026 0xbc1fb8405020e 0xf2c30b819f0022) (w 0x182425a80a90aae 0x25c01c80930d06 0x19f41748c00812f 0x1c9c1e041078d1e)) (q (w 0x300416f83a30096 0x1a4c1fb82fb06d2 0x17f408388f50b56 0x14d428a85cd0bde) (w 0x2f4c1138b9b045a 0x25c105809b0b02 0x2a42ab83cb0c2e 0xe601c80930d06))) (q (q (w 0xc6c3d886f11619 0x10c0b584d3008e 0x24c0bb80a90072 0x85c2ad82fa8073) (w 0x9342c685ab0cea 0x14542e685c30bea 0x300c69c8571060e 0x12d41fc84b50c4a)) (q (w 0x25e183841a8127 0x223c28c85d70ae2 0x46425a80930176 0x163420740938d26) (w 0xf440d4852b03a6 0x13ec2a38513190e 0x5dc0ce87e70bde 0x301402181270a2a))))))) (q (q (q (q (q (q (w 0x17cc14b80930afa 0x2a430b82bd015a 0xe408c848b000e 0x99a049c3cb0aae) (w 0x14ac29481ab0e2e 0x4ae27d81790b1a 0x4ac28a844f0cc1 0x13e427a843d09ae)) (q (w 0x215c42785470c0a 0x4ae15e87e70046 0x1d22098c6050c91 0x3134387803f00aa) (w 0x188c25684d50262 0x12d430b8661079e 0x46447482970906 0xe430f83cb0aae))) (q (q (w 0x15c4054809302d6 0x4cc03e41a18afe 0xe5427a84d509ae 0x4b420d899b0f02) (w 0x14440ae85d7060e 0x187c33581a10bea 0x17cc08c88e9015a 0x24c054816b0916)) (q (w 0x155c00384b50072 0x15fc2b886170796 0xc1c28882c080fb 0x1f4411841b0342) (w 0x122c05682970ae2 0xe404980a902d6 0x290a03ec617096a 0x14c426884cb0b52)))) (q (q (q (w 0x1f443e5412d8bea 0x1eac587813389ae 0x1f8440d8547025a 0x151c09941a18f1a) (w 0x1e1450787a709ea 0x4c40d0831f025a 0x129a098c4b50836 0x2aa421e841f09b2)) (q (w 0x12d453784f909ea 0x55c14941338c0a 0x1eac44d84f91572 0x151c69c8225025a) (w 0x1e343f0881b0342 0x181453781310266 0x1242096c4fb096a 0x13d466c84d70fa2))) (q (q (w 0x4b43d0863b10f6 0x145428c84fb033a 0x185c282812b00fa 0x4644748483096a) (w 0xaf430f83cb0aae 0x2b403d848b0be6 0x24c0b580070072 0x105c36440398152)) (q (w 0x32c0b1407d87c6 0xef459f84570202 0xdf4512807d07ce 0x115c527899e80fb) (w 0x290c12a83bd167e 0x17f41ca815d00aa 0x36cc48385190bea 0x4d411b807d033e))))) (q (q (q (q (w 0xe400385570796 0x19ac24280d50c12 0x36d203ec37d0c3e 0xba4521828902d2) (w 0x17d46ba83950f02 0x1fd4483851904aa 0x187c2ab83cb033e 0x2a40b58cd906fa)) (q (w 0x7841738c4c8127 0x1f6403b87bf0e1e 0x24c0e388c305ca 0x155c1e586170a0a) (w 0xdf430f866b0072 0x1f4054816b19b2 0x5a03bc3eb01aa 0x7843c6875f07da))) (q (q (w 0x8d43c282370e1e 0x155c1e580770f42 0x5ac06a8609000e 0x7843c240778152) (w 0x1f63d08b71046a 0xfdc049c05b021d 0xfc03e85570796 0x2a40b5861f00ee)) (q (w 0x1c5203bc00701aa 0x18dc27584b3023a 0x51c064816c80fb 0x1dc1e48c990602) (w 0xe405483cb0c2e 0x16740bc407786fa 0x241c1fb8013167e 0xd40168db31932)))) (q (q (q (w 0xf2c03e80770022 0x121401c80a90aae 0x41c2e6407786fa 0x14642fe82271736) (w 0x317404d85810a2a 0x155c1e586170416 0x215a03ec61f0152 0xf2c03b8023046e)) (q (w 0x5ac06a86090aae 0x13203bc07d0152 0x43c3af404d80aa 0x182468682ae80ab) (w 0x32e1a783d700fb 0x7b40ef8c8705a9 0x32407480cb07ee 0x15f40bb80d50152))) (q (q (w 0x67c00380770176 0xd41e585150b02 0x32e30b8557120e 0xef41fb805b00a9) (w 0xf2c06a80a90196 0x32e2ab8907006a 0x215c31f81731029 0x1bc1fb83d700fa)) (q (w 0x16040cf80cb0372 0x5dc01a80bb0afa 0xf2c30b89070a2a 0x182400380a90aae) (w 0x1f603b848501aa 0x1d5c40a83690099 0xd3c42b80e90b42 0x17bc24280a90aae)))))) (q (q (q (q (q (w 0x1c09f80350bfa 0x144401c83cb02ee 0x51c0cf40cb80fa 0x16341ac80f71736) (w 0x137c33986771132 0x155c15785d90196 0x1f406a86090152 0x1dc05d803502ee)) (q (w 0xd6402640cb800e 0x1e1407486770782 0x17f42f780d5046a 0x1f405485570c4a) (w 0xf2c0658c050f42 0x1e8c003879309be 0x8d43c2410180ee 0x1c3d0810101de))) (q (q (w 0xf2c0658c0501aa 0x93c0d689f88203 0xb243e087b71806 0x3f41634107826a) (w 0x21ec3df84df147a 0x10e40838883111e 0xd3c1eb83e715ba 0x7401680ef07ee)) (q (w 0x13da08ec0d50022 0x43c332841d1afa 0x4ae26f8253147a 0xf04096cc870099) (w 0x4ac3df80e90263 0x223c43d84df01fa 0x17bc06a88571106 0x41c1a741338bfa)))) (q (q (q (w 0x321c02683c101d2 0x1ec080811d0266 0x301428c85710b02 0x17bc2fe85010196) (w 0xf2c06a807700fa 0x1de00380a90aae 0x100c0d68c370dd1 0x151c25b84bd0646)) (q (w 0x1f9c1648c03014a 0x24944288857109e 0x11545ed80bb00f6 0xbc1fb83d7167e) (w 0x160421c8b730022 0xbfc0ca85710afa 0x17c42fb84770652 0x299c48385150792))) (q (q (w 0xf2c30b807716d6 0xe400380a90aae 0x1f6091833280ef 0x17c4240812d077d) (w 0x2a45b58a67079e 0xf2c2ab81190072 0xfda065c077052e 0x335402d82b51696)) (q (w 0x321c081804d021e 0xf2c2ab81190152 0x1dc06580d5052e 0x32c03b87a10862) (w 0x145415b8d5c8203 0xf2c30b857d180a 0x32c03b80390aae 0x1c2418e8a648207))))) (q (q (q (q (w 0x1edc3d5809d09be 0x130425e83670f72 0x189460180a5096e 0x187c28a80bb0ae2) (w 0x254419a41078bde 0x321c083804d0586 0x4640548617056a 0xaf414b83cb0aae)) (q (w 0x1ec06580f101aa 0x40403b80ad000e 0x4c4483407b8206 0x3ac079807b19aa) (w 0x1dc08c82970196 0x1de2ab83cb0152 0xf2c66a81190259 0x1ee2ab89070bfa))) (q (q (w 0x116c42080970675 0x3cc02b40978bf6 0x15c42fe8617012e 0x218c03d845b0a32) (w 0x241c2fd83cb00ee 0x261444640578aae 0x25e470888c80f7 0x16ec04b88e90d01)) (q (w 0x17d402b84610b5e 0x218c66a89070a32 0x155c08c807710aa 0x3542a640578796) (w 0x11bc23483290da6 0x1dc431846108ea 0x2c3a04bc0570326 0x198444680a989be)))) (q (q (q (w 0x32e26584ad0f7a 0x1c3c29880dd1851 0x137c4468c87196a 0x120c06584d509ea) (w 0x18f442a8863096a 0x79c42040cb852e 0x187c2e8804d056a 0x137c4468c87196a)) (q (w 0x155c08c885509ea 0x218c14b819d0796 0x25c1e480cb00ee 0x155c08c8057033a) (w 0x37603b86170796 0x17c4240812d1081 0x13043de80f114ce 0x32c14b886301ba))) (q (q (w 0x15c0ce80970792 0xf2c2ab80770232 0x9d42e340cb8c2e 0xbf40ac841505d6) (w 0x171a06ec297057a 0x40617582d716ca 0x185c04f897917b5 0x17d443185570796)) (q (w 0x3345f0409f80ee 0x2d9410b80cd87a2 0x332081c5ef049a 0x19ec2cf8715038a) (w 0x27c08185cd0d26 0x116c42081010566 0x46403b8863009a 0xaf40ce863d0796)))))))) (q (q (q (q (q (q (q (w 0x3742fd85f5052e 0x25c06585ef0a22 0x321c2ab80570326 0x15e1e585570232) (w 0x185c53382b70ccd 0x11a40b5807a812f 0x25c25a809f885e 0x301428a85f50bf6)) (q (w 0x185c02b888b0afa 0x215443185570796 0x27c431405780ee 0x25e25a807710aa) (w 0x331a04fc57118d1 0x1a3c53c86810956 0x27c410807b06ca 0x241c28c85f50b02))) (q (q (w 0x155c1e58cd51932 0x222c25a885510c6 0x27e02b8077012e 0x30e203dc4b500f5) (w 0x17340ff85f502be 0x185c2c082270a2a 0x27c03d868f0796 0x155c03b886310aa)) (q (w 0x3366c8810e8197 0x15a41da87f30512 0x1a3c3de84d501be 0x16744bc868481bb) (w 0xd4406e84d1106a 0x1ec34780cb06ca 0x15c42a88630f3e 0x1ee03b8097096a)))) (q (q (q (w 0x1ec4108319112d 0x25c445809f02ee 0x1ee02b8077096a 0x299c5b583c90651) (w 0x25e03d83cb0c2e 0x13dc04fc42917ad 0x17ec181864a8197 0x185c155820f0bb2)) (q (w 0x15c30685570796 0x1dc41080570632 0x15f409f851481bb 0xf2c30b80dd1116) (w 0x1ec02b80770aae 0x1a4465740dd82ee 0x9cc3de41018516 0xb941d383ad025e))) (q (q (w 0xed417f8a6706c6 0x40444581770f3e 0x1dc30b855700f6 0x6541e58c5d00ae) (w 0xc12081c0dd050a 0x212083c285036a 0x45c09e8be10792 0x16cc47383f6810b)) (q (w 0x21410b808f04b2 0x13c408381dd073e 0x24045f2835902ce 0x2c3c3de86411082) (w 0x40c347888d09be 0x71c62e8195050a 0x404445885510c6 0xf2c2ab807b01ba))))) (q (q (q (q (w 0x332042c0770c2e 0x13602680cd88ea 0x1341b58397016d 0x59c1d240b78fe6) (w 0x19c43208841016e 0x14542fe85ef044e 0x67c04d83690b02 0x2142f48a6701aa)) (q (w 0x185c1e5855700f6 0x1dc3cf805701ba 0x19740e282de816f 0x17f41b480b7002a) (w 0x26c2c085150bde 0x17a40cf8a670416 0xf2c2ab807b01ba 0x21604280570c2e))) (q (q (w 0x2cfc53c89251119 0x11a45b983f707ae 0x2dac04b85f108ee 0xd40cd802f14ce) (w 0xf2c06e80850022 0x1dc42a88630aae 0x167c29a403580f6 0x1a3c1b286811856)) (q (w 0x1ef42608985111a 0x3222042c0e90192 0x26141fb888d0d1e 0x5407a84c1005a) (w 0x13200ac8550f7a 0x54077884106c6 0x1fcc06a8855010a 0x3354431879f019a)))) (q (q (q (w 0x17d4602888b1b66 0x35428c85810bfa 0x155c01a890716d6 0x1fcc02b807b0796) (w 0xc64166401580ee 0x54026c821005b 0x1dc602888b00ae 0x2dac06a85190ae2)) (q (w 0xf2c2ab8035120e 0x13402b401580f6 0x15c403b8c051116 0x241c5b580d50a32) (w 0x1ec1e58557006a 0xcc43208cca809b 0xd8c172839d05ae 0x17f466a805700ee))) (q (q (w 0x160403d890716d6 0x155c1e580350a32 0x560268015050a 0xd637780d70ef9) (w 0x1363be8cb70d81 0xb6417481dd0951 0x299c5b585ff114e 0x1ee1be861f0796)) (q (w 0x1f8449e825b0441 0x4dc3f940858fea 0x13043f087e30fea 0x175a04bc1210fea) (w 0x22dc1748577032e 0x1cfc2f285f901de 0x7040e186451276 0x10c04b87a70e1e)))))) (q (q (q (q (q (w 0xf443f487f30fce 0x19ac055861f06fa 0xdfc25b86f68137 0x1d6c36f82e11556) (w 0x188c44485950ea6 0xbd455c858d0d12 0x26c3f684fd0f4a 0x233430387e30fde)) (q (w 0x1f843f487f30fce 0x187c1be83d10352 0x3c205bc66b0156 0x17e44c088b705d2) (w 0x32626885e50bee 0x42449e807f0e7d 0x35407880ef021e 0xa46c9407f919a))) (q (q (w 0x1dac3f5820508c6 0x24f4042807b047a 0x1f8c3f78319126e 0x13d425b84d10832) (w 0x1fc27b8461119a 0x10c04b87a70e1e 0x19ac05587e1089a 0x1f9c26b87ed01fa)) (q (w 0x522014c7e90fe6 0x6fc2bb85310106 0x1254670801d0e7e 0xa428b866108ee) (w 0xf443f783c716d6 0x134420c861f06fa 0x135c27a84b704a6 0x1c3c03f80c9119a)))) (q (q (q (w 0x1f9c02180970f4e 0x1fcc3f48789089a 0x1fb433580ab0fc2 0x8cc1748d408053) (w 0xf4c0a484370aee 0x7040e1873f0102 0x13dc230807f0052 0x25c3d3870f09a2)) (q (w 0x135c22687e70086 0x187c1be83d10fe6 0x2ac3f087e90f12 0x150c05b40298cd6) (w 0x1ee04d87ed0fe6 0x86c158828d11ad 0x1f843f182e90632 0x18143c4866b0156))) (q (q (w 0x15c3f5407f8fe6 0xb7426f87e88103 0x6b44c24083919a 0x1fac44487e90137) (w 0x189430287e3002a 0x20e041835b119a 0x20c46689f90fd1 0x2de21083888107)) (q (w 0x326458870706bd 0x1f844c280830055 0x1f8c3f78861010e 0x137c006809d13f2) (w 0x233430286250fd2 0x1fbc04180328057 0x3404e89f90fc6 0x2334302862509be))))) (q (q (q (q (w 0xac4928479087e 0xa403d402b8fd2 0x126c07b80150fd6 0x1fdc26e84f70876) (w 0x14c2019c7e90056 0x3c42bb82c10332 0x1fac0df8517052e 0x1ec39f83d100fe)) (q (w 0x187c1be870f0052 0x3dc07d8213003a 0x10435240298fc6 0xa424d801f021a) (w 0x13d420e84b70806 0x23343f187ef04a6 0x2ac04b87a70fee 0xcc02187e90056))) (q (q (w 0x21430c82208053 0x1743b5811f0e1e 0x2ac04b87a703c2 0xac3fb80430fd2) (w 0x13e4230803e8083 0x17dc247845b0d96 0x135c4668aeb0e2a 0x4428b870f0c3e)) (q (w 0x1e9c3fb85310422 0x10c01580ab012e 0xdda008c7e90052 0x17dc311864d096a) (w 0x4416083070e2a 0x233430285310422 0x10c05580970f4e 0x1fdc3f4802909ae)))) (q (q (q (w 0x4614b85170056 0x441a281970581 0xac05580970f4e 0xa5c28b80430fd2) (w 0x2d7403d80808023 0x291c56e83d70022 0x35400f84d70fc6 0x1fdc08680410212)) (q (w 0xac05580970052 0x294a008c0430fd2 0x1a9432a82670f9e 0x24f406c823d0d36) (w 0x4449b83190436 0x233430287e30fde 0x7c08480290066 0x2ac3f0810d0082))) (q (q (w 0x1fc02b40118056 0x3ec1be807b0fd6 0xa426b801101ee 0x1e24466802b0fee) (w 0x1c7c34b40118fce 0xe3c25e84b7043e 0xc6444e8b3b195a 0x268a014c6050c4a)) (q (w 0x443f9402b89b6 0xce1848c428023 0xfe53d823b07e5 0x922020c09100b1) (w 0x76202bc9710d42 0x143c11483830e5e 0xc3430286471592 0x31203dc2e10e26))))))) (q (q (q (q (q (q (w 0x300c2b982290706 0x5dc00886d700f6 0xc3416082ef0dc6 0x222428b8297060e) (w 0xdda03dc6250c0a 0x2184262892508ee 0x1cc44a7875f07fe 0xd6c1cd8b5100be)) (q (w 0x1e4425a857306b2 0x3c403d89cb014a 0x1e6c3c781210e1e 0x1e5c4448521052e) (w 0x1e343028625057a 0x1fe260879480f7 0x1ec3c2831f1396 0x2743ca407b8f1a))) (q (q (w 0x2f468f407b80f6 0x1ee15e807b0a82 0xc3412e83830451 0x6ac17087128103) (w 0x2040ec81d30e5e 0x5dc0088c750846 0x1e1407882c105de 0x1e6c3c78307063e)) (q (w 0x20628b8625052e 0x2d4458d81ad0f29 0x1e6c3c7838706b6 0x20e312878d195a) (w 0x59452d89df0ebd 0x1fc3c240858e1e 0x155203fc475010a 0x21631284bb0e3e)))) (q (q (q (w 0x178c3af83791939 0x189c04287850e1e 0x1d94134801105c6 0x15cc041825b00fe) (w 0x20435c80a5195a 0x1e5c6c284fd00f2 0x1e343cd878f00ee 0x1e843128605052e)) (q (w 0x1394222407f8f32 0x1fa040c8bd0b1e 0x10c3d187a100f6 0x361203dc3190f26) (w 0x1e3203bc52100ee 0xd641c4866b00f6 0x131203dc3690f1a 0xdf43d1407f8e7a))) (q (q (w 0x194087407b80f6 0x21653480568107 0xe07f800300d1 0x2dc1708a7b12c5) (w 0x10a4015871d0806 0x8c42c40878c4a 0x2460fe80108047 0x26c430c8b550a61)) (q (w 0xc94260841a812f 0x2de0fc80108157 0x1ba205ec17f0699 0xe241c7835b04c6) (w 0x13a2062cb5b181e 0x8f400240cd888e 0xe3c01e83890812 0xc5c304810f0212))))) (q (q (q (q (w 0x108c47840dd81be 0x218a07ac6050ae6 0x100a003c85b000e 0x268a01acbd7006a) (w 0xac5324101893e 0x10c41a402b95c6 0x1d24203840d0826 0x2a1424741038eae)) (q (w 0x41e30980d501be 0x28a08cc55d0021 0x159c0b840a38032 0x47e0b484f0823b) (w 0x15ba091c165030d 0xdbc35f412d8c1a 0x4c614b869e825f 0x1b0a099c5610429))) (q (q (w 0x181c03c4137809e 0x4f62b1890c80f3 0x28da09fc561094d 0x8fc01f41478766) (w 0x2561b98094807f 0x8320a4c5430f75 0x189465641578be2 0x2061ec808082bb)) (q (w 0x121a069c39f01a5 0x9e4008415f89fa 0x5ae13e801082c7 0x420b6c18d0021) (w 0x9bc00841718316 0x5e6142801082e7 0x420c3c5590021 0x154c008418b8a9e)))) (q (q (q (w 0x64e1728010831b 0x420cbc2870021 0x1d4008419984e2 0x1be037801080eb) (w 0x420c8c1910021 0x6cc008419b85c6 0x6860de8010833b 0x420d6c1bb0021)) (q (w 0x654008418f831e 0x1ce0398010832b 0x420d9c1b90021 0x7cc00841b583ea) (w 0x6ee0fd80108373 0x712008c1f70021 0x71c0d141bd838e 0x67e0e3819e8347))) (q (q (w 0xba20d2c1c70349 0x8c40cf41bf838e 0x6ea0e1c51b0a2a 0x6b429d41c582f2) (w 0x46403a8ae0838f 0x61c30b851a83bb 0x79e30e8b3683bf 0x1d742a182f50d61)) (q (w 0x123c01c874303ce 0x137426c80e70bd6 0x2aac55484f509f2 0xef41e0873b0762) (w 0xefc22d85170c0a 0x21043b083bb0206 0x39e00a87428073 0xe24130828f0ca9)))))) (q (q (q (q (q (w 0x7743b98593071e 0x540d381a50432 0xef40bb83bb0e76 0x210408183190cd6) (w 0x7762a480e6834b 0x14da0e3c621038d 0x1d441e08597077a 0x6b40c982d483d3)) (q (w 0x1774323850a83d7 0x7b630682af0552 0x7640ea88b51a21 0x7a60c681e883e7) (w 0x7d60bc81930759 0x7de154817f06d2 0x70c0cf85b90a39 0x17220cfc1790502))) (q (q (w 0x36620fcc3ab0e46 0x19c02a41fb9152 0xeac54581790ee6 0x6c0b384e1060e) (w 0x40c3af8369026a 0x1dcc0ee899680ab 0xeac545825b02f2 0x6c0b38307054e)) (q (w 0x40c3af8369026a 0x147202ac76100aa 0xbc40fa41fd8c2e 0x5dc2b881fd0e86) (w 0xda402a88970836 0x6c1e083bb02ce 0x1d84081875f026a 0x59c0bf81f480ab)))) (q (q (q (w 0x1a3c1b481350036 0x39c3b081030ebe 0x15240bc8a4c81cf 0x40c0fb81ed060e) (w 0x7d20f6c1670d1e 0x7fe0b381f78d1e 0xaac0e485df0089 0x96c35e8a98808b)) (q (w 0xc1c3238a4d0a1e 0x3640ff81dd008a 0x39c00a874303da 0x1a3c02a84bd06d2) (w 0x1d7c09a801b0c1a 0x1563b087570206 0x1b7c07d88990895 0x18941af87010d32))) (q (q (w 0x39e26f82dd013a 0x39c0e4c24f03b5 0x137c16e809d025a 0x1d843a280550ea2) (w 0x1cec081875f0eae 0xfd404840e78762 0x2942b881190b8e 0x5e40c983a5060e)) (q (w 0xb741ac89f90b1a 0x1543a884df02ce 0x40c09a801b0eae 0x7b60bb875f0ec2) (w 0x67c2db85b503f1 0x1d0c30b81c303fa 0x39c0bb81ed02fe 0xb742c6835902ce))))) (q (q (q (q (w 0x1543a884df13f2 0xf041dd81350036 0x1d5c3af87610206 0x15a00dc8410e8a) (w 0x15e41334055996e 0x364350869b1242 0x32dc4b8874f1062 0x13618c860d009a)) (q (w 0x99c13584bd02a1 0x1a6434d86a50dda 0x4046c980e101b2 0x24dc11e860d0632) (w 0x54630e81e881cf 0x1d0c073815f0eba 0x86c11e804d03be 0x24f43a881a5126e))) (q (q (w 0xec400d88410052 0xf041dd81030e76 0x6e3ab875f0ec2 0x13e421e849f0049) (w 0xbd434d8266804b 0x1d420cfc60502be 0xef40e3415182a2 0x7742a1875d034b)) (q (w 0x70e42083c10a82 0x6960c683c10349 0x43a0a3c1470ad9 0x1d7c00d8c110042) (w 0x31d40a58af6838f 0x1c2c0a38001038e 0xec438e86f50da2 0x13f403c801b0e76)))) (q (q (q (w 0x1d74040862501ea 0x40c30281c3034a 0x63af88410eae 0x164416e82531545) (w 0x11e459184e30bc2 0x1cec31280790002 0x6943ae84fd0036 0x40c302875f0386)) (q (w 0x1d12000c8410eae 0x1d4401cc0ad0072 0x1d5c420801b0002 0x1d5c00d80388003) (w 0x1b9201cc7511082 0x1c745a8847904a6 0x181427e808101ea 0x3d610486e70c4a))) (q (q (w 0x1d8426f86650285 0x10d4374875b01ea 0x2b43a28b5b0e3e 0x1d7c00d873b0762) (w 0x189400088410eae 0x543a180390206 0x1ed402787788003 0xe63d288708037)) (q (w 0x13e0bc81190121 0xd8a048c1930389 0x64c05b88c902da 0x40e28b82c081eb) (w 0x37c18b80a701b9 0x3764218883014f 0x51e0b58199042d 0x6960d68193139d))))))))) (q (q (q (q (q (q (q (q (w 0x38a0e1c0430f41 0xb5416d83590bfa 0x18840d6810b01ee 0xab4013818881c7) (w 0x1b7c188828f025a 0x3a4000410b8d9a 0x68447140e981de 0x6544c140ef87ca)) (q (w 0x3d20c5c18b0a02 0x5cc0d38217053a 0x6b40dd80b702c6 0x67410b40f5831a) (w 0x236c474829d05aa 0x1160bf8044832b 0x6ea072c15b01c9 0x24b20adc1ad031a))) (q (q (w 0xc4462141a18a92 0x12642208496834f 0x2630f8008838b 0x71e1ae85911415) (w 0xdb458d856b0c29 0x189427e89bb0cea 0x15d40c1850a83bb 0x137c07e41838c1a)) (q (w 0x7a600a88c483bf 0x2432180530379 0x4bc0bc8b110502 0x4c2029c36b074e) (w 0x4be19c84f3033a 0x42029c19300a5 0x6cc048413182da 0x3ba0b6c06f0232)))) (q (q (q (w 0x21c2077c1190b2e 0x5c40da41bd802a 0x3dc4c88a22836b 0x183a0f6cb6d01be) (w 0x1440a441f9802a 0x85a028c78706da 0x4c000414982c6 0x1492009c019002e)) (q (w 0x184c0cd834702e2 0x624367874a802f 0x62625088528033 0x3763d080dd0f7d) (w 0x4a00cc0190ca5 0x4cc016408d811a 0x64096402d834e 0xb407086550c52))) (q (q (w 0x42c376826b0852 0x18241c78389047a 0x195200cc3190436 0xb60d382ad02a6) (w 0x13f40af83dd1541 0xb4417b81b88217 0xab4205810882a7 0x33a408741fd8c12)) (q (w 0x1cc0a841ff8212 0x51c0da415180de 0x6b4464837511d2 0x51e0c682970336) (w 0x6d61c688a30711 0x3b607689f50581 0x152442e82bd10b5 0x9040d842058a8e))))) (q (q (q (q (w 0x6c60bf892d03b2 0x208a104c1a91851 0xc4453a420d86d6 0x13612e804c841f) (w 0x132108c06d0001 0x92026c38f0436 0x9618f8b0f0982 0x6e612d805b0371)) (q (w 0xb2210ac6090049 0x1e1209fc201027e 0x8063c7878d042a 0x5945cc808d0171) (w 0x4a10fc197011b 0x2e64046822188da 0x6745024225832e 0x8960b28224844f))) (q (q (w 0x2af4477821f0efd 0x85c14e82d8843f 0x89c1d34229990e 0x4a113c19305aa) (w 0x4c2116c4d10996 0xc8c371413180e6 0xda454542318622 0x8cc0b4821c8467)) (q (w 0x58c1b183a8843b 0x1b1a119c94302ce 0x29a43504235884a 0x8ee26f8862846f) (w 0x138c16e883b03b5 0x64c0a880f4849b 0x3d633581a5053e 0x89a0a8c18f0a7d)))) (q (q (q (w 0xc120d2c1790092 0x55404a422782ce 0xda41448b11022e 0x11d4061409582ce) (w 0x674039809082ab 0x6945028cb50123 0x69608c882106d2 0x5840ca814d1425)) (q (w 0xfb430f88eb106a 0xd542608985111a 0x7d41d381a51116 0x5e408c836910aa) (w 0x5863de88210326 0x1a4444680a91115 0x20843de81610d1e 0x244000416190aa))) (q (q (w 0xda40b0870f044e 0x5b40c981790232 0x24c10e40919042 0x92c3bf409388ea) (w 0x1e7c06f888b0126 0x1e7c08a888b0092 0x100a024c0911042 0x4344fc82130b1e)) (q (w 0x137c03386691346 0x4560aa877e8127 0xc1c6c680e10126 0x1e7c43f883f0756) (w 0x1dfa0aac85502ce 0x58612d8289132e 0x30c16981e30efd 0x1a041168abd078e)))))) (q (q (q (q (q (w 0xfb430f88eb1982 0x26cc4468b6f0b3e 0xda40b083ab02aa 0x21bc0bf85450f3e) (w 0x222c3878167002a 0x38404941558cbe 0xa24061409384aa 0x2234049877f08ea)) (q (w 0x1c3c44581550d1e 0x21bc02487bd0cbe 0x1e7c43f883f002a 0x24442a88791042) (w 0x56c0398cb48093 0xda40bc819303d6 0x2dcc36580308123 0x25408b8be1196a))) (q (q (w 0xe4c06983ab1622 0x59c310855106d2 0x34c410b4093802a 0x1ac2e385990b36) (w 0x4ec0a08abd022e 0x1ae00a85510252 0x166c0e0851f05f1 0x1aa069c39f1366)) (q (w 0x59c12a80d517ee 0x1ef404980d30122 0x44444684df161e 0x21543cf80db1116) (w 0x45441080490aa2 0x137c58787bd0e1e 0x20842a88111111a 0x215402480db1116)))) (q (q (q (w 0x1dfc07b894c80d7 0x18840358289012a 0x223426f8b0f0f7a 0x36c44585510222) (w 0x12404888550f3e 0x100a024c8631042 0x1c4469d406b8cd2 0x24e44680918d16)) (q (w 0xcaa04accc10d89 0x174c32540d39a12 0x2152088c625113a 0x13fc44641178476) (w 0xc5c103413b822e 0x4ec445886301be 0x4ee3cf80490f7a 0x134c11d86c51119))) (q (q (w 0x135c42a888b0c26 0x18c34d809e8283 0x30c4a48320813f 0x3e404f877f02ca) (w 0x43c08480f701f6 0x135c43f883f0e1e 0x1e7c0a081e1157a 0x215409d8117111a)) (q (w 0x100c25e80b2813f 0x20fc086821302ab 0x136418c860d10fe 0x54437885509ba) (w 0x38409d81410092 0x5520b0c79f013e 0x556306805d0d82 0x5543bf893f0119))))) (q (q (q (q (w 0x2af404f816100b6 0x137400a81e110de 0x215443f883f09b2 0x4ec0a083190f3e) (w 0x218c08b888d0092 0x45e1ae8d92813f 0x21bc04983170712 0x37c43f883f002a)) (q (w 0x1243de8b6d01f6 0x222a049c79f10aa 0x1ef404f8093161e 0x2bc1c4409390c6) (w 0x21bc43f883f0212 0x21543cf8049002a 0x4ee0cb80c2815f 0x1a820a0c10f0f3d))) (q (q (w 0xe6c673416180c6 0x18c34d86a10dc6 0x4ee23a813a82db 0x42407d816d0efe) (w 0xc2418a8d8b0282 0x20fc43f870f015e 0x1e7c02488550126 0x5fc2a28084815f)) (q (w 0x21fc41f80af0283 0x362c00a886f10f2 0x222c06d879f0092 0x34c44640af90aa) (w 0x222c2698613015e 0x45c49b40af8126 0x3ec43f883f111a 0x21bc42a83190212)))) (q (q (q (w 0x1e7c0578049002a 0x18340d383da822f 0x18c18c810901f2 0x20fc43f810f171e) (w 0x24c08b81e1043e 0x2bc00a886f10aa 0x30a057c0490f3e 0x22dc3bf829d0642)) (q (w 0x2af405781bf04aa 0x3dc387811703c2 0x24c3cf83810212 0xf8c02040af8092) (w 0x23c19b81288083 0x196c1f48059029e 0x32d40d98041106a 0x1c3c1e383cd0776))) (q (q (w 0x43402d8c4b0083 0x134c30980d5013e 0x1e7c42a8093015e 0xe24598839a80b3) (w 0x23c12d8114811f 0x16407d86a1071e 0x364070887f107e 0x223442a80930e1e)) (q (w 0x1663cf80af0092 0x11fc10f805d02d9 0x20fc02d8041091e 0x1dfa020c4d310fe) (w 0x8e41c6892f04c2 0x1a6c35086e30736 0xc24020810d01f6 0x21fc41f8059062a))))))) (q (q (q (q (q (q (w 0x184c06c80e101aa 0x215404980af09a6 0x1063cf8049111a 0x21e402080d90281) (w 0x21bc43f883f01b6 0x215444680af002a 0x243a020c0490f3e 0x17643c8059835a)) (q (w 0x21fc02e8ce10935 0x19a44d180d901c2 0x2bc04f8855111a 0x464020888b0f3e) (w 0x3ec35081fa80bb 0x20fc09d877f00ba 0x1c3c06c80e110fe 0x10444580930632))) (q (q (w 0x2bc42a8049111a 0x32dc350405d8f3e 0x24dc02e84350736 0x20fc020888b0c4a) (w 0x364070804910fe 0x1e7c057801510de 0x1064318855111a 0x184c26987110129)) (q (w 0x21e202ec0410126 0xf5c1ec8b6b03ce 0x10e441a849b078e 0x2540aa810c812b) (w 0x21fc41f84f5096a 0x215404f89a301aa 0x222c18c801510de 0x78410f804900ba)))) (q (q (q (w 0x24c020879f015e 0x20d421c806a812b 0x100a035c87f107e 0x84c03584191a86) (w 0x21fc41f821f012a 0x215404f89a301c2 0x2bc0f0805d1116 0x1ae02080930f3e)) (q (w 0xa0c1148d57019d 0x187c38780c304ee 0x78455e80d502ca 0xe040df80410126) (w 0x2bc03584f5096a 0x106024805d013e 0x104049c99b0efd 0x174445831900d6))) (q (q (w 0x314429c40418092 0x187c2cb81ad0a7a 0x10443140498232 0x8cc0b989b28083) (w 0x8b412b405d9286 0x792035ca5f07da 0xa3444f409586f2 0x2be06884f4813f)) (q (w 0x1c3c00081b30625 0x33e25b820e8187 0x1ce039806f0001 0x59452d82110171) (w 0x3460ae88308173 0x1e5a08ac29d0641 0x49c43d4117802a 0x1efc02187b0824f))))) (q (q (q (q (w 0x4ee0ce82d68253 0xe9414e81730291 0x5060c9836905ae 0x10430481cd0559) (w 0x29e05380408293 0x76c16e80cd1415 0x10402c8126819b 0x55623e8506829f)) (q (w 0x10419185750149 0x1d54583814282db 0x93c0d380cc8287 0x23220b9c0410c12) (w 0x21743d981ad013e 0x64c11c809d044e 0x27e442f409f86d2 0x62c65041978ac6))) (q (q (w 0x86421a8cef10b6 0x21741cd818d035a 0x47421980290cb2 0xc644e584270702) (w 0x62e02086251676 0x83c25b8155027d 0x1824147812d0592 0xfc4b1413f8082)) (q (w 0xc8c1118148807f 0x10430480328293 0x12dc38f86c68067 0x282a0aac6250e12) (w 0x29ec0d082430482 0xab20d2c6250082 0x104304828f061e 0x42401e810e8383)))) (q (q (q (w 0x4240878003039b 0x19ac02388148007 0x215c0f1c041008f 0x1d603a822483cb) (w 0x1020f2c1e50045 0x17d439c41e7824e 0x161409888c70002 0x6b40c6820b02d6)) (q (w 0xe2c2c185648263 0xf34083847f0652 0x33bc07b85130212 0x63438784d30262) (w 0x6b43108b09035a 0x79c0c688570f62 0x41e42881e5014e 0x41c098c11b0081))) (q (q (w 0x6340a785b0820f 0x36ca0a7c041024e 0x104428085a502a2 0x6b40c980f518ee) (w 0x223c0c68823041a 0x41c0218127029e 0x168c0be41518082 0x3a4024416b96ea)) (q (w 0x6b466680ef045a 0x544053812901d3 0x10c093814f111e 0x104083829b0e6e) (w 0x242d2821681df 0x6b40c6819301ea 0x41e23882208013 0x19bc27b872509e9)))))) (q (q (q (q (q (w 0x5d41c685e10c56 0x22840638acf039e 0x43c01e80570522 0x1cc406280a70212) (w 0xf602086090492 0x10409380db008d 0xb4c1a58532808f 0x407b83cd1a82)) (q (w 0x184269870f021a 0x35406c86a10076 0x49c01e824912e2 0x209c42880a70f62) (w 0xe040df884b0082 0x49c06d80ef008e 0x221442c403b8082 0x104093803b01b6))) (q (q (w 0x25bc11e80b08077 0x6a456781a1051e 0x154400a890f10e2 0x137c020888304aa) (w 0x1cf4263403d90ae 0x1b0441e84f5083a 0x15240ea8061020a 0x243c43881a902fe)) (q (w 0xf406f8551002a 0x210c09380ef09be 0xf601d804110ae 0xf402085b110ad) (w 0x94c02a403d8076 0xf42d8804789be 0x215c441884301de 0x49a01ec0410076)))) (q (q (q (w 0xf444780410946 0x1bfa01ec03b1046 0x1b6c0da81b10706 0x5fc2a488a10d42) (w 0x32dc4b8801510e2 0x220c42180ef0c12 0xf4020803b10ae 0xf600a884c8077)) (q (w 0x10402181e30045 0x15e14d885080ab 0x18627e8ab90215 0x3fc031829119ca) (w 0x1c6436786d70006 0x1b9c37186af0d46 0x262c084810f039a 0xe02086090066))) (q (q (w 0x4340348c6d011d 0x1a6451d86a10d56 0x36400a884d02be 0x209c01f800301c2) (w 0xf2001c0410086 0x10402180030a86 0x10402b803b00aa 0x216426980d28007)) (q (w 0x29c02186130252 0x10c413804100ae 0x1540208003007b 0x182445080848007) (w 0xaea01fc0410a8e 0x15c01f817f002a 0x1cdc413403f8082 0x15401d8041007e))))) (q (q (q (q (w 0x10402a803d0006 0xf60a280408007 0x43c0e680f902c1 0xc01e403f8212) (w 0xf606f812a8007 0x89c039819d0375 0x1560c983690e1e 0xf400187bf1046)) (q (w 0x210c41181790232 0xc42b81df1106 0x22bc1fb40698076 0x1cc1eb8119002a) (w 0x2c8c38789250b1a 0x2bc3df846108f2 0x29c349866509ee 0x220c42180690702))) (q (q (w 0xc42b84df0cd6 0x21652d800080d3 0x1e04144811f08ea 0x208c3df816704aa) (w 0x11e4218883008e 0x5fc4de81131569 0x1c3c023801510e2 0x94c034803d0f7e)) (q (w 0x182442b84df03be 0xec00188831086 0x64c061403d8082 0xc01e8864808f) (w 0x58c56c83a6807b 0x64c0f68195060e 0x2db41be80f70c3e 0x1a64118041111e)))) (q (q (q (w 0x1efc0c98ad900b9 0xc01e882300d2 0xbd401f86e680d3 0x5403a88710f02) (w 0x14840fc80331316 0x215c05387bf03c2 0x223c02088831086 0x6bc2ca8038807f)) (q (w 0x2ae434c86d50ea6 0x21c427e815f05ea 0x210c034803f002a 0xc01e852103f2) (w 0xc43280410076 0x21c411f81a0807f 0x1bbc00a80390dc6 0x70407c897111be))) (q (q (w 0x220c4218c3516da 0x47c04240398082 0x41c034c1690512 0xe43df81e10e1e) (w 0xe641182550f02 0x4c18384190089 0x541f6806b10e2 0x59c02081e10c12)) (q (w 0xe406a80df0f7e 0x223c29081f91046 0xf442b803b007e 0x201cc0030082) (w 0x8b40098d9d0246 0x3dc1838165099e 0x95408481fd0f02 0x1ae020870f03c2)))))))) (q (q (q (q (w 0xd8414781f10379 0x74a042c88318da 0x6ac12e838f054e 0x1a8438081b5010a) (w 0x25c403580d90d32 0xe0406e81bf196e 0x220c421837d0072 0xfc290888f03f2)) (q (w 0x10401e88570076 0x64c02e40038006 0x15201cc7b1102a 0xe4349803b82f2) (w 0x18f442787b1031a 0x19ac0018041026a 0x18240d381c88073 0x33c064403d8082))) (q (q (w 0xb740068665027a 0x65c26f809d13f2 0x1894304803916f6 0xa201cc0410006) (w 0xe41c0811d0262 0x216201cc0410006 0x4d442787b101d2 0xfe01c80410006)) (q (w 0x21f40c9868f00b9 0x10409a87b71036 0x3d40c78db280bb 0x1f043d580098012) (w 0x2ec0c980b680d7 0x1c3c03980e9104a 0x4d4035818d035a 0xc01c805d0082)))) (q (q (q (w 0x3ec63d877a80bb 0x78400c80e700ea 0x4d441987b710fa 0xc641c78381023a) (w 0x42035c0410436 0x1f040d6870f00e6 0x12d40358049031a 0x5dc0d380d5041e)) (q (w 0x24dc11e8655025a 0xc641c7825b0436 0x1741c0811d0c12 0x10409a8039007e) (w 0x78400940118006 0x11d4034403982d6 0x6c3bc87b5007f 0x12600a801b9032))) (q (q (w 0x205202ec187170d 0x4d408c87b10076 0xea034c0030082 0x209c014406b8232) (w 0x2160208381023a 0x150c27e8ab9027d 0x5dc2b8805d109a 0x4b416480d9097a)) (w 0x209c30481a7041e 0x5d8082 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,8321933337),(2,19275956037725488262696618093675855876),(3,819296),(4,1148544911524929576),(6,4612235521360111845453),(7,8412152194057900466201),(8,459420491862835225),(9,14631420108),(10,229),(11,139099831173160),(12,20937876534426411188105468447994216473),(13,1026875694917058576),(15,1677901829),(17,8456421440),(18,4612208489314906546205),(20,314474553374939047715043549237),(21,172884214057987323003660170750973211689004),(22,171523084468609113643848816946395962769428),(24,8117414157133615939717),(25,35738087759892),(26,144295842390978568464424461939687890853913),(28,9408884439712706052253),(29,127556302118952),(30,314474552821347555626837196820),(31,106113409368209),(32,983093),(33,16979533911),(34,287233524912152361977518661673),(35,106113409253416),(36,54979876585488),(38,20771641868170937266583504091796021273),(39,869295894159228968),(40,20937795367649191050651043086161362988),(41,77380661402825824176406568),(42,1044941228234481704),(43,8322490475),(44,8560329651540653170728),(46,2535563674878206214380693030764569),(47,127006345150599),(48,54172004156271720790790981161050243097),(52,3579055695055536062489),(53,12953296936),(55,9195020328),(57,9799016488),(58,119857304707112),(59,66527500754968),(60,38388007003775639980097581),(61,105011750051864),(62,21103644598786670438333199053748379665),(63,15052975560844552798236),(64,572025879065714767),(65,22541666254853),(66,4686035998007733264437),(67,2576175541247500678888233892323345),(68,77078282130749906077515828),(70,8043717261627418091656),(72,17114833016),(73,648584321401585705),(74,9371734207350239797384),(75,77076695566629534834950196),(76,12013690932),(77,2576175538225075449392166500515884),(78,572025878663061551),(79,32071195416875890801676140376119115801),(80,35062686146509020650971141),(81,119860929085644),(82,572025880273846332),(83,3911007016939516305433),(84,572025878663061533),(85,563009333559205917),(86,12953002036),(87,307041169856085833995996643356),(89,4612208491515674730556),(90,76473118312215738227761288),(92,7674638254519052542094),(93,17047003262),(94,37782916828106973918961705),(101,980486293957030775506220892177),(102,314474552821518692962768633900),(104,1416267480566111076446249475873965450614439942),(109,139103723774005),(113,8523224494210546327592),(114,45860840595782954125734022336192094212),(116,140203235975208),(117,10000425012),(118,604181237028121879175312220212),(120,10537312308),(121,10000310324),(122,9408879934463071920168),(126,463922444504342535),(128,563013731606028348),(129,846774597487591476),(136,21104030021520125131759170942168170524),(138,12013936785),(139,819224),(140,1908776),(141,991299),(142,105561505751093),(146,35737148137501),(147,126452159684710),(148,85770229456924),(150,68723436593188),(151,1107991623889223720),(153,4021840609816753848364),(154,4612231007312170688537),(155,1026917482600996964),(156,19948751929810361037955078),(157,9076653869361316356136),(158,33551455035463848864268334),(160,9076667382358416293928),(161,8032148676692188641883245681147970),(163,140203235115048),(164,68723033874452),(165,802221719743082816760656986121),(169,57733181584610906826932264),(170,172884213733461341704960838198020377264172),(171,9408911450314413629510),(172,12953526324),(173,1040432680804614184),(174,572025876515356719),(175,544992186538860551),(177,106114751766568),(181,1148545463832142014),(182,572025878931218477),(183,140202632290356),(184,95118829191208),(185,314474552821518692962433089556),(188,12953460776),(189,4280108551390592573478),(193,4612154448320548741165),(196,522471439086608434),(197,21104029986852060527208105597515014165),(198,15638257704),(200,90718635196456),(201,12953526312),(203,69827377848407),(204,11879702568),(205,12415565864),(206,11745419304),(207,170161290143531123540902929677074630328324),(208,4464566958540355608614),(209,1026915284114505769),(210,4686036000204541780009),(211,563013729055580180),(214,15503515688),(217,11208286248),(219,544994385696464934),(220,6789149506826500636681),(221,8560118009300832550952),(223,105565531840553),(225,68177841807384),(226,47834259382294),(227,572025879065534511),(235,12953296948),(237,3910998008641085620268),(238,172884213733463819398723349341585698930732),(239,4685936918815997894663),(240,17114554525),(244,126451958227040),(247,140754468184116),(249,20771337627079353500935763046810386440),(251,1148524020603551784),(252,1135033558257049705),(253,122106193817080500771586065),(255,15089828501747556057105),(256,58034195288669678150787096),(257,4501528025423478431763),(258,544993285715165225),(260,1148522370530721831),(263,563013731270221877),(265,15089828501747556081668),(266,37783396411908451522224157),(269,563016478237302829),(277,9371990951015598104741),(278,14832746653),(279,139102986444852),(280,14610384314609596538926),(282,2211045117290069521017846190424108),(283,8214633412139372890757624307531780),(290,68726725247027),(292,14905541226988472541225),(294,314474552821469166011654029356),(297,51682885181459),(298,22541666254865),(306,14610298719827592028177),(313,562979092895604761),(319,69825498669118),(329,4021840612566875078672),(330,1513262807285071888),(331,1466420),(337,35737148039185),(338,468430991934496847),(340,32988905898004),(348,846777896022474804),(349,139103522725988),(351,9002839868169239298100),(352,9002857882567748780084),(356,68726724976693),(357,311992928832496105195600969769),(361,138003474841748),(362,104465954029718),(366,69827377741886),(376,4612140932571314167849),(378,468430992873889839),(403,7121168360717880524824),(406,1134992873776128020),(407,1010191112170172821290177101890),(409,2576128489248662484062457617948697),(410,81922609283096),(415,53332421566486),(416,35738289135645),(417,140203236384913),(420,139100905775156),(425,1010196854899879905402200621122),(427,252569087675446006927650267140),(443,120960373006388),(450,3837386693622905667631),(471,1148524020200898612),(481,468430990793515055),(482,178125984538628),(490,31435797845041965414162437),(493,144294180267732053650733324581469184737284),(495,1468229558850871302),(502,17114456257),(510,32040297616812779986280454),(513,15053020595190753755202),(526,6510329933),(532,68725986926609),(533,21103644608692307258302842933522841644),(534,140203236368577),(536,1134989028707237940),(537,314474553374921016274036703285),(538,563017030409134125),(557,63475837256996001871011892),(558,562985690300915729),(562,1010196854899879903752933097489),(580,1148524020469547165),(582,9002857885867223064628),(594,68725986951197),(614,9335151509363181977757),(627,311992929976338370547801489474),(628,4095636594410358423596),(641,15436906723),(644,2109534022582507853443204684857350),(649,10134519894),(651,2007092),(657,164714279950016639465063052577125399937028),(658,1098981675520786484),(663,9076897063739315093556),(664,1148513574035103796),(699,103915527053364),(707,8117504253867792375965),(708,140200685781044),(728,68177841881175),(736,9002839868169843277876),(738,5111771392894879038907413972549684),(743,139100905914420),(746,139101174136884),(753,828760199649271860),(755,68723839320093),(758,1139548710005170348),(780,1148515222295814196),(791,9297906693159586332724),(792,7084297404314439647284),(794,1040435979876483124),(810,4649056922773817245740),(812,67294743390343628106073905321132367893),(818,69825498636367),(822,8523538499),(828,103366442246196),(835,140200685658164),(838,990912327699300404),(845,1787965337157812228),(846,77380550686333686760472748),(848,1823994134176776196),(850,1842008532686258180),(851,119989097627480888124260356),(852,19948751844240868136501252),(857,140200686092433),(858,14647255274312175951897),(859,563000534513197081),(861,3252501),(864,15089733919008555704326),(867,262470492037476332793191841836),(878,3350823),(879,1769972931565568044),(880,1787960941393371154),(881,1783483730447679532),(883,1819512527466643500),(884,1842030525603495980),(887,119989097627480888392753170),(890,14352044320389790793794),(894,563007134804615245),(900,572024229798355023),(903,1286291),(907,3252551),(908,3318087),(911,69827377504315),(912,14610298737421724516418),(923,68177841807427),(948,1126004373065261213),(958,15089828501748629839892),(963,544992186539229222),(974,391835709247488007),(978,544996034964398118),(993,53332421566493),(1003,572025878662783005),(1010,3984965149811403989012),(1016,1012666085185398941849200246788),(1028,4464575992130506661895),(1039,6567788573550718205980),(1052,906210194384828244073138995238),(1053,69827377741871),(1054,69825095983126),(1076,1035953266741813289),(1078,572025877991931983),(1088,98531217857769513719308294),(1096,463924093772251215),(1101,22541934731269),(1102,572025879938170940),(1103,562979093835128857),(1104,522446696249237523),(1107,140199679279254),(1124,1040435979876712614),(1140,17114325164),(1141,1153061708849963198),(1145,68723839180841),(1160,743151116342337574),(1175,9335043388883103547537),(1179,68723839320117),(1190,22541666271249),(1191,38387896237737305700835372),(1206,127005539819670),(1211,1148553160883396798),(1215,9999425558),(1216,1098999269451997332),(1218,69825498677335),(1220,29138735923205),(1226,1126035163149254803),(1229,35738154770449),(1236,68723839205405),(1238,157908300264026684373581145366796356141092),(1243,1148519071995133975),(1246,463926291520200745),(1248,14942159953224739758086),(1253,572025880273715260),(1265,1108016912322150575),(1267,648584321401495593),(1275,77077581316609641717039261),(1276,572025879535558743),(1292,138553766912117),(1314,307041168527758110209454997532),(1315,19949194611137382822494212),(1333,138546250604604),(1335,68727262240860),(1337,3837377657284981891077),(1339,563013731270221853),(1353,32039854998555396720312336),(1360,88859885128367218314510342),(1361,32038858743756181790359570),(1365,563013731270271035),(1366,1148547662855405744),(1370,4280131070491999150116),(1374,14631444600),(1380,4280113054993441464356),(1386,69825297129531),(1390,47833453633555),(1393,69827176439887),(1396,19949194611138482535448580),(1403,342311506509103110),(1413,14831853662),(1415,68725987065885),(1417,110016824845891427021455428),(1421,69827377872990),(1425,69826371084375),(1437,563017030878896181),(1448,2576128491667288936085707345477676),(1453,69823350825001),(1459,68725987041367),(1461,124809335308436),(1465,135255434215631),(1467,544991084745760809),(1469,69825498636355),(1474,1139548160517439645),(1477,35738288988177),(1508,101166815166614),(1515,119687567288493311217205314),(1522,572025878663061566),(1524,563013732344012859),(1527,32040297760945562395926534),(1534,468400752277233669),(1535,63778855731250),(1577,106113677393948),(1597,13745371881479),(1600,95669055627419),(1603,1564844),(1616,10134519904),(1626,10134519928),(1627,47831507476487),(1636,572013783364026447),(1640,109407715909714),(1643,3837386691973973352455),(1644,138548599619708),(1648,262474421489161483201370275844),(1702,35738289037353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b5400c854300c1 0x17437386df0e32 0xe3c10d823d010a 0xe0418c8937023a) (w 0x104008800300d2 0x8c425b89ca80bb 0x384360869b0806 0x94c16e800d007a)) (q (w 0x65c04e84df0052 0x18940ef8b7b0e12 0xd4a014c0410c12 0xa9427b403d897a) (w 0x1774550406189ba 0x8427b82af0926 0x7fc109872908ce 0x12dc01e86f50dba))) (q (q (w 0x42407d810f097a 0x1a602080610c12 0x841498245055d 0x86020860900c6) (w 0x8410984650d51 0x136424980510043 0x18403484f509f2 0x3ec08781a70052)) (q (w 0x104304810901f2 0xf40ff804880a3 0xaba031c041026a 0x13dc2ef84630272) (w 0x10430484dd1122 0x13e426c802080d3 0x1442a1806309ea 0x42407d80f900d2)))) (q (q (q (w 0x860a48041021e 0x384360821318f5 0x14401e832e80a3 0x335c08640518852) (w 0x1b043f882130bb6 0x12f425b803d19c2 0x18e03080d901c2 0x136454986fd0091)) (q (w 0x14403184f509f2 0x84020813500c2 0x4d4028804880d3 0x10403485430042) (w 0x13dc23180488043 0x1a42a1802109ba 0x1eb2010c041026a 0x4d4010881100d6))) (q (q (w 0x104008805d0006 0xc40b18c808043 0x50402383a5033a 0x12d4183861f02ce) (w 0x221c3dc83690326 0x8408e8a6f14d6 0xa409a863d0c12 0xc008805d0082)) (q (w 0x18c2a180188043 0x660208381023a 0x641db83b90bc1 0xa3c0d3820f0c52) (w 0xe3c10d823d0caa 0xe0418c8937023a 0x4402e80290042 0x4600180410c12))))) (q (q (q (q (w 0x3e434d40199096 0x205c00488668043 0x5e404f400990ba 0x260048173102e) (w 0x205c3d9818d0075 0xc00480df10ba 0x1ada004c0190022 0x216c3d981dd0986)) (q (w 0x1040f4801500aa 0x5e408c882b0a42 0x18240d3824d102e 0x1eca018c0410292) (w 0xc406f881700d6 0x71427384968063 0x177c25d84c3136e 0x64c44f86b7051a))) (q (q (w 0x11e415881710ce 0x219c1b48c5303ed 0x240188047102e 0x217c00880030032) (w 0x3ec1ef40098022 0x138c23c883d092a 0x21b44a7403187fe 0x5241568b510bbe)) (q (w 0x20ac219835b0316 0x18941c0811d0c12 0x272c052842702ba 0x1eca023c0410632) (w 0x20ac43380a701d2 0xe0408e804710ba 0x11e00180110012 0x100427180fd0009)))) (q (q (q (w 0x2a82002c0410c12 0x143638ce10016 0xa440c286d50a86 0xaa436f81330bba) (w 0x18240198149055a 0x2040e38381023a 0xc644e580a5084e 0x1d43bb40058082)) (q (w 0x44432c849d03f6 0x1406f87b31056 0x272c0528081084e 0xe0408e83190c12) (w 0x109c03f40058082 0xa3c16486c10312 0x3641ed819f02be 0x29c18c860901c2))) (q (q (w 0x60c1c0811d1056 0x7a400a885b09fa 0x2400880470a42 0xe22005c0410006) (w 0x13f40c1800b005a 0x1400a81e910b6 0x182408e80470a42 0xc641c080110082)) (q (w 0x1600c80030012 0x1dd2004c0851095 0xcb412a870f007e 0x2e004863d102a) (w 0x4b437382370199 0x5fc2a481a502da 0x21440208827109a 0x3640708009002a)))))) (q (q (q (q (q (w 0x9fc11a40098016 0x76c38489bd156a 0x6940b6812d019a 0x104312860902fe) (w 0xc00480048017 0x182418c80d08013 0x463ce81490082 0x2cec21386590491)) (q (w 0x18943048319113a 0x77406640198082 0x15240d287e50ae6 0x10430481a70292) (w 0x27401481728067 0x441268033000e 0x65c3048149034e 0x202434d40078082))) (q (q (w 0x5b409680cd0dc6 0x5442d817f034a 0x38402081970032 0x1c5c018401181b2) (w 0x19940068143027a 0x2744fc84df0052 0x4402086250c12 0x243368197000e)) (q (w 0xb2a003c0050006 0xc6449b838f0436 0x8c0bf8041025a 0xc4288015109a) (w 0x112004c007000a 0x152405e82f1084e 0x4618c80410c12 0xc64020882f0099)))) (q (q (q (w 0x140018011002a 0x12f402240198012 0x1042a4860905e2 0x97c29183fc8047) (w 0x26240ec81d5196e 0x1c3c01f878300ce 0x20943e080230646 0x9cc2a48b7710ce)) (q (w 0x18240bf812d1142 0x2b2402240238082 0x15240bf860905e2 0x148c3db40298082) (w 0x19c216898903b2 0x1acc47587670026 0x1eac1f683710d1e 0xc6020854902fe))) (q (q (w 0x1dbc02d84750119 0x2624353403383e6 0x96c019806704ca 0x4b4450854916ee) (w 0xfe020860902fe 0xb5c3b781150065 0x6840ec81a900ce 0x6fc0f0837d007e)) (q (w 0xc8c30f80310a92 0x1c0118029060e 0x5fc13988a1025a 0x182400c8b770006) (w 0xce00280410012 0xfe24486390ed1 0x187c018803306d2 0x8c01483070646))))) (q (q (q (q (w 0x5fc13988a1025a 0x1c002800316ee 0x6402086090012 0x1a6c23180ca8047) (w 0x262406c8051196e 0x4d400d806704aa 0x54011885b105e 0x2400280030032)) (q (w 0xfc3dc40058082 0x221c0558371060e 0x158442f811d14d6 0x1c001863d000a) (w 0x1e4c001c0410c12 0x1e0018794800b 0x26002811900b2 0x1e8407a80e90401))) (q (q (w 0xc06d8795002a 0x243d180050082 0x55444e40098006 0x1e3c02086090632) (w 0x1e3200cc0030f36 0x343c280190076 0x189403c87d7013a 0x45c03b81c309fa)) (q (w 0xc00487990232 0x1426f80410c12 0x9c0724019800e 0x1c8409686290d76) (w 0xe14214802d0caa 0x1d9403083890202 0x60c3cd81e100ea 0x1e6403b811709fa)))) (q (q (q (w 0x85418c82010012 0x1e8c0e1878f0f1a 0x1400380030032 0x2aa00dc0410c12) (w 0x11843c285cd0ae2 0xeb4029832713ee 0x6c34781790326 0x2408c861f00f6)) (q (w 0x1e8c0e18015000e 0x1402080030032 0x1e6c3c7800a8013 0x70c00480070022) (w 0x1e0208003000a 0x1ec003803f0f45 0x1e14008878d060e 0x70c0048029064a))) (q (q (w 0x45c0018041000a 0xd245c240038006 0x1f0c39040058006 0x1e41f887f0d6a) (w 0xc04c80eb057d 0x2e00185088013 0x66c4d481b9021d 0x6a400540118006)) (q (w 0xc0b280968033 0x1b403880008037 0x9e00182be8047 0xb02014c00302b1) (w 0xc15c402d8006 0xce00180f08063 0x3ca01dc00301d5 0xc28b403f8006))))))) (q (q (q (q (q (q (w 0x11600182968083 0x1492023c0030691 0xc29740498006 0x1460018576809b) (w 0x1702029c0030b11 0xc2e240558006 0x17600185ce80b3 0x1b82031c0030111)) (q (w 0xc2ea40698006 0x1b60018aa280d7 0x5ba038c0031489 0xc52340758006) (w 0x1e60018ae880ef 0x178a007c003001d 0xc1d7407f8006 0x226001848c810b))) (q (q (w 0x7ba046c0030c31 0xc317408f8006 0x2660018630812f 0x14c204fc0030c69) (w 0xc22d40a58006 0x2ae0018678814f 0x1a32058c0030d0d 0xc19a40b78006)) (q (w 0x2b600180ac817b 0x10c2061c00306ed 0xc11740c58006 0x32600181d6818f) (w 0x66a065c0030321 0xc0b840cd8006 0x5e0018016819f 0x4ba068c0030205)))) (q (q (q (w 0xc10240d38006 0x36e00180ec81b3 0x10aa001c003028d 0x37626f86650f86) (w 0x10405580890001 0xec01f80008113 0xfc06580268077 0x17404440df8082)) (q (w 0x321c16a819d0366 0x2260668045002e 0x1dd403981650129 0x1ec4043870f00fe) (w 0x215c312802515c6 0x33406f85130112 0x21343038793001e 0x114335882710aa))) (q (q (w 0x2054425801510a2 0xfc0658030812b 0x252018c0ab0002 0x1e7a01fc855015a) (w 0xfc04ac7a10086 0x3340ce8bc88157 0x3741518a928197 0x32c03f81290f86)) (q (w 0x18417a841d09ee 0x37c411887119b2 0x1cdc26f804303f2 0x5429080cd008a) (w 0x374071812681bb 0x37626f8057019a 0x6740d9805d0061 0x32d4044405d819a))))) (q (q (q (q (w 0x222c066804501be 0x2a4a044c03f01ba 0x261427b8087096e 0x34336819715c6) (w 0x1814312803f09be 0x1540cc869c810f 0x1eac2c6803300fe 0x137c5878b1b0232)) (q (w 0x10406680450c7a 0x1a4c043803f002a 0x21e33580890c7a 0x1bc2f883f1014d) (w 0x46434e81bb13c6 0x11402080550c7a 0x540cc819d019a 0xfc019807f130a))) (q (q (w 0x2c3c3de80cd008a 0x22431e8693010e 0x15601f84df0cd6 0x1254293817b00d9) (w 0x11e413f8b230312 0x1c82036c4fd09be 0x1be20e80af0dde 0x50c27483d50d35)) (q (w 0x1bc3158b2300da 0x2b543328985083a 0x15245ad8cb704a6 0x21c444188431432) (w 0x1b600a84df1116 0xfc405a89e70719 0x1334002801305a6 0x11c33585850456)))) (q (q (q (w 0x33441fb406f89a6 0x30c05b8477157a 0x1bc0d18037005e 0x54269804309be) (w 0x24bc0388092805f 0x21fc0d1820b0432 0x11c06884d30242 0x432037c015008a)) (q (w 0x1dfc033825500f2 0x1bc00e80db02ca 0x104017835d06b6 0x32dc0218521107e) (w 0x11c06884d30242 0xb4c002402f808a 0x134c01785b507de 0xc1c199402f811e))) (q (q (w 0x1f405a877e80df 0xb4c27a801307e2 0x161411586670c66 0x21fc26f806f0cd6) (w 0x13d2038c043107e 0x11dc6648007097e 0x137c03881a30186 0x1e00a80430a42)) (q (w 0x198a038c3ef05a5 0x1c03886670b6a 0x10c41f887f00de 0x1b8a003c4df1616) (w 0x342038c35d06b6 0xbc3de806f000e 0x10c43f883f0082 0x35343714007808a)))))) (q (q (q (q (q (w 0x1c409283330616 0xcc3de86b5024a 0x10c43f883f000e 0x160c5b980a2800f) (w 0x30c0028b6b016e 0x18840d185ed006e 0x11c06884d30aa2 0x4a017c015008a)) (q (w 0x17d42fb8b731302 0xbc2c284cd000a 0x16310804709a6 0x4941a08b5b0dc5) (w 0x21fc35a812500e2 0x1c0028878805f 0xbc3de80330082 0xfc036803f0086))) (q (q (w 0x20840218822800b 0xfc0558005000f 0x23cc015400580aa 0x1814312800d013a) (w 0xfc006c19709be 0x1543c6879f0f1e 0x19b4006402b800a 0x74010400d807e)) (q (w 0x110c0008cb70936 0x26c43c894f00be 0x11421a883f13f2 0x5431284df10de) (w 0xd641ad86e30e1e 0x1ef421a887f17ca 0x189426f886f161e 0x137c006883b002a)))) (q (q (q (w 0x2bdc050400d807e 0x19c12a86a509fa 0x19945498403027a 0x137c1298cb709ee) (w 0x5440e88111032 0x2c6c25b84bd048e 0x181c2a484f505ba 0xac00688191042)) (q (w 0x1401f805509be 0x122c0354005802a 0x14056888b018e 0x7605487bc801b) (w 0x72010c0ad0009 0x1400680210192 0xaec4384005807e 0x218a006c01510de))) (q (q (w 0x76002803f0b62 0x1b1c04f808110b9 0x57426184bb06b2 0x1ecc18f89cb0712) (w 0x37c65080cb00fe 0x10d442f882b019a 0x1c7c022885b0c4a 0xfc0028817003a)) (q (w 0x11e44d64021802a 0x1a40c08a730bc2 0x80c084402b8d42 0x20401580f908f6) (w 0x364305882b09fa 0x1b8c3738795196e 0x216c312843516b6 0x1440b871f10be))))) (q (q (q (q (w 0xf7a015c015007e 0x3e423d8add038a 0x2c041402f996e 0xff401786ef0d42) (w 0x1b9c37187190056 0x8406c8b5b196e 0x1e5442d84350e3e 0x74312885f1056)) (q (w 0x5401f8005102e 0x218a00ec00510c6 0x1600e8005015a 0xe3402d825b02b5) (w 0xd6416d80f7021a 0x33431081ad05ae 0x34c018401d808a 0x1441c87a48043))) (q (q (w 0xbe00287a28057 0x2ca018c4dd161d 0x10c3c940378c16 0x18c4ca403f8f42) (w 0x1fc05e80018002 0x187c16b819d0366 0x37c020807b0f46 0x11e0028045019a)) (q (w 0x14842818381007e 0x23a416b4055802a 0x216400b805d0c3e 0x14066804510ae) (w 0x1340d980c4802f 0x104066804505b6 0x3364002888f0c3e 0x33406f80170086)))) (q (q (q (w 0xdec09d4017808a 0x13630f80cd008a 0x42000c03b0001 0xcc01d87c10366) (w 0x11405d802701aa 0x460028041019a 0x630f80410001 0xb5c07b897f00b1)) (q (w 0x1fc00081b305b6 0x18f4008861f009a 0xe0402080df002e 0x33402285210a06) (w 0x122008c01500aa 0x12c47480cf02a6 0x40d982db05ae 0x11402080df00fe))) (q (q (w 0x6026861f019a 0x14842818011111a 0x4600a80050702 0x5e00a8503008d) (w 0x5c0d6807b1191 0x5e0668045007e 0x14281800110f9 0x4400b801d002a)) (q (w 0xc43c40178702 0x140088017111a 0x1cc0c9804e8023 0x2ec02081930012) (w 0x260028011104a 0x140c00080b10041 0x24066861f0006 0x9044884001802a)))))))) (q (q (q (q (q (q (w 0xbb41838655005a 0x41348b8b1336 0x8c00d4003800a 0xc3b2800988ea) (w 0x943c280330e1e 0x28642a4878d11e6 0x1e6c04a80ad0086 0x1e543c9879f0f2e)) (q (w 0xbc02280410f1e 0x2e2008c0150002 0x1e0c045827708ea 0xcc016800300a2) (w 0x9447987c10e1e 0x10c056888f104a 0x1042a48607001e 0x1144398847110e))) (q (q (w 0x223400a8001000a 0x219c00280bb0022 0x2ff403c4003800a 0x412a894d04d2) (w 0x10f426c8034802f 0x6e2528b0f0dfa 0x1e0200ec94d0001 0x152438780170012)) (q (w 0x10c0908cb7001a 0x8600a8001001e 0x1a8424983c30dcd 0xf403284f51556) (w 0x184005877d021e 0x23cc65b8547036e 0x54000800f01f2 0xf1c23785868047)))) (q (q (q (w 0x5ac01c80a5045a 0xdf4022855112da 0x5c004877a804f 0x6a4011802710d2) (w 0x11407b870f114e 0x3c0218a19196e 0x4400180210242 0x13e2013c0150002)) (q (w 0x1b1c01e802d8dfa 0xbd42f086290dd2 0x15245ff88f309fa 0x12f4016402f8002) (w 0x2ffc2a4802f17de 0x23409b402d8002 0x2b740e2802d0ef2 0x7c03b847b0182))) (q (q (w 0x9c5b38109129a 0x286465b80030042 0x484008800f0086 0x8608d8001002a) (w 0x42a482f50055 0x13dc5898880804f 0x4c20c8bd7078a 0x165c2a8897702d6)) (q (w 0x1d6c0d4802710f6 0xdf4389871b0e9e 0x3e410980970dde 0x15c65b861f01ee) (w 0x1524008800f1136 0x540028001001a 0x9c0e5814a8057 0xa52013c0010a92))))) (q (q (q (q (w 0x4c4c08419096a 0x165c1a1847712ee 0xdf4013887b06ae 0x1a943ac872d0e26) (w 0x35c4e087810dde 0x424086894d01aa 0x1efc006889b0056 0x32dc001861f0082)) (q (w 0x8400780431432 0x3600a80010022 0xfdc05383d702ad 0x4c20c83c7052a) (w 0xd0c399805b12ee 0x43c2cb855100be 0x8c00587b70efa 0x3dc07c881f0352))) (q (q (w 0xc1be861f008a 0x152400b876708ea 0x940108cb70f6a 0x4400780431432) (w 0x2e00a80050002 0x30456e81c50059 0xcfc00f807708f6 0x943da800b0212)) (q (w 0x10c50c8cb7001a 0x540088021001e 0xb2c2f3400b8002 0x23cc2608a771352) (w 0x2c41b87370f5a 0x3c0218a190042 0x5400080050022 0x3ec00c80988017)))) (q (q (q (w 0x9544a680bf01ee 0x48438780090ede 0x3600280011022 0x1524006801b0f55) (w 0x20440038819103a 0x3c05680030016 0x1e00a80010022 0x9a400e8a7300f1)) (q (w 0x1c3c004877704aa 0x32dc41580030242 0x2b440b885b01b2 0x400880071096) (w 0x8243c3400b802a 0x11ec0618ce11942 0x217427e85e108ee 0x12ec2618571155a))) (q (q (w 0xbcc53b8be9096a 0x1ddc23a86550c52 0x11741ac825b04ba 0x1ecc2f3889b1352) (w 0x205c30388f30016 0x216c42f884b0b62 0xc00880ad000e 0x540008005008a)) (q (w 0x1e048888a800b 0x229c0c081a903a1 0x253412a80f700f2 0x20fc4378045196e) (w 0x243bf80670242 0x9a400a80010e1e 0x3c38780090efe 0x5400080030022)))))) (q (q (w 0xc401b87208013 0x1bbc18f8b670982 0x20fc43f80f90017 0x54000800f10de) (w 0x42406b800a801b 0x21bc41f887f001a 0x1ef400a8001001e 0xc00380110012)) (q (w 0x5340424001800a 0x2084014805300ea 0x1c0008862800f 0x3000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h42 h56 h59 h64 h79 h81 h91 h100 h106 h108 h120 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4041 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u37 Z1882 37),(R u121 Z2945 121)⟩,⟨⟨Z291,(R Z4157 u124 124),Z291,Z291⟩,(R u120 Z1223 120),(R u121 (R u106 Z2100 106) 121),Z3259⟩,⟨(R u91 (R u79 Z550 79) 91),(R u85 Z1490 85),(R u121 Z2516 121),Z3608⟩,⟨Z899,Z1606,(R u120 Z2792 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u37 Z1909 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R Z379 u16 16) u136 136),Z1288,(R u37 Z2281 37),Z3325⟩,⟨Z671,Z1517,Z2594,Z3665⟩,⟨(R Z931 u81 81),Z1650,(R u120 Z2842 120),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4098 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z3167⟩,⟨(R u1 Z414 1),Z1339,Z2345,Z3424⟩,⟨Z723,Z1541,Z2647,Z3752⟩,⟨(R u91 Z980 91),(R u101 (R u65 Z1704 65) 101),(R u120 Z2903 120),Z3960⟩⟩,⟨⟨⟨Z149,(R Z4136 u112 112),Z149,Z149⟩,Z1190,Z2011,Z3206⟩,⟨Z473,(R u91 Z1421 91),Z2390,Z3519⟩,⟨(R u79 Z775 79),(R (R Z1579 u15 15) u27 27),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z1020,(R u100 Z1797 100),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4045,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u57 Z2950 57)⟩,⟨⟨(R u79 Z331 79),Z4161,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1228 120),(R u108 (R u106 Z2154 106) 108),Z3263⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1501,(R Z2562 u178 178),Z3613⟩,⟨Z906,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2797,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u37 Z1914 37),(R u57 Z3112 57)⟩,⟨Z387,(R (R Z1309 u28 28) u154 154),(R Z2299 u173 173),Z3351⟩,⟨Z705,Z1521,(R (R Z2615 u59 59) u179 179),Z3689⟩,⟨Z936,Z1655,Z2852,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u91 Z1374 91),(R u106 Z2361 106),Z3446⟩,⟨(R u79 Z754 79),Z1545,Z2662,Z3811⟩,⟨Z990,(R u100 Z1750 100),(R u120 Z2909 120),Z3989⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4141,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1199,(R u120 (R u100 Z2043 100) 120),Z3210⟩,⟨(R u106 Z492 106),(R (R Z1446 u76 76) u124 124),(R Z2408 u15 15),Z3525⟩,⟨(R u79 Z811 79),(R u91 (R u79 Z1585 79) 91),(R u101 (R u85 Z2736 85) 101),Z3898⟩,⟨Z1026,(R u108 (R u100 Z1846 100) 108),(R u121 Z2933 121),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u121 Z2977 121)⟩,⟨(R u79 Z344 79),(R u57 Z1245 57),Z2181,(R u120 Z3305 120)⟩,⟨Z625,Z1507,Z2574,Z3639⟩,⟨Z923,Z1634,Z2824,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨Z400,(R (R Z1314 u28 28) u154 154),(R u101 Z2317 101),Z3359⟩,⟨Z712,Z1530,(R (R Z2620 u59 59) u179 179),Z3694⟩,⟨(R Z962 u27 27),Z1659,(R u120 Z2890 120),(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4127 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R Z3183 u190 190)⟩,⟨(R u65 Z447 65),(R u91 Z1384 91),(R u106 Z2373 106),Z3495⟩,⟨(R u79 Z761 79),Z1549,(R u120 (R u100 Z2679 100) 120),Z3818⟩,⟨(R (R Z1010 u28 28) u148 148),(R u106 Z1755 106),(R u57 Z2917 57),Z4001⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4146,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1215 120),(R u100 Z2050 100),Z3231⟩,⟨(R u106 Z504 106),(R u21 Z1456 21),Z2437,Z3551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1589 79),Z2753,Z3904⟩,⟨Z1033,(R u108 (R u100 Z1859 100) 108),(R u121 Z2937 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z1905,(R u121 Z2981 121)⟩,⟨Z372,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u79 Z648 79),Z1513,Z2590,Z3649⟩,⟨Z927,Z1640,(R u120 Z2838 120),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,Z1129,Z1958,(R u121 Z3144 121)⟩,⟨Z404,Z1335,Z2333,Z3412⟩,⟨Z719,Z1537,Z2642,Z3746⟩,⟨(R u91 Z970 91),(R u37 (R u1 Z1678 1) 37),(R u120 Z2898 120),Z3955⟩⟩,⟨⟨⟨Z139,(R Z4132 u107 107),Z139,Z139⟩,Z1180,(R u101 Z1998 101),Z3199⟩,⟨Z462,(R u91 Z1390 91),Z2383,Z3503⟩,⟨(R u79 Z771 79),Z1553,(R u120 Z2686 120),Z3824⟩,⟨(R (R Z1015 u28 28) u148 148),Z1782,(R u57 Z2925 57),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4151 u124 124),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1219,(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,(R u85 Z1478 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3560⟩,⟨Z894,(R u91 (R u79 Z1596 79) 91),(R Z2776 u56 56),Z3910⟩,⟨Z1039,(R u37 Z1874 37),(R u121 Z2941 121),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2946⟩,⟨⟨Z293,Z4158,Z293,Z293⟩,(R u120 Z1224 120),(R u108 (R u106 Z2144 106) 108),Z3260⟩,⟨(R u91 (R u79 Z555 79) 91),(R u85 Z1493 85),(R Z2537 u81 81),Z3610⟩,⟨Z901,Z1608,(R u120 Z2793 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u37 Z1910 37),Z3105⟩,⟨Z381,Z1293,(R u37 Z2284 37),Z3326⟩,⟨Z690,Z1518,Z2600,Z3666⟩,⟨(R Z932 u81 81),Z1651,Z2849,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1142 21),(R u37 Z1970 37),Z3168⟩,⟨(R u1 Z417 1),Z1340,Z2349,Z3425⟩,⟨(R u79 Z751 79),Z1542,Z2649,Z3756⟩,⟨(R u91 Z982 91),Z1712,(R u120 Z2906 120),Z3981⟩⟩,⟨⟨⟨Z152,(R (R Z4138 u112 112) u124 124),Z152,Z152⟩,Z1193,Z2020,Z3207⟩,⟨Z476,(R u91 Z1422 91),Z2394,Z3521⟩,⟨(R u79 Z776 79),(R u79 Z1582 79),(R u37 (R u21 Z2716 21) 37),Z3870⟩,⟨Z1021,(R u100 Z1798 100),(R u121 Z2930 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4047 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u57 Z2951 57)⟩,⟨⟨(R u79 Z334 79),(R Z4165 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1229,(R u108 (R u106 Z2156 106) 108),(R u120 Z3292 120)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1503,(R Z2563 u178 178),Z3632⟩,⟨Z920,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2804,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4085 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨Z391,(R (R Z1310 u28 28) u154 154),(R u101 Z2304 101),Z3352⟩,⟨Z706,Z1525,(R (R Z2616 u59 59) u179 179),Z3690⟩,⟨Z943,Z1656,Z2858,Z3946⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4124 u107 107) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R Z1983 u167 167),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u91 Z1375 91),(R u106 Z2362 106),Z3488⟩,⟨(R u79 Z755 79),Z1546,(R u120 Z2674 120),Z3813⟩,⟨Z992,(R u106 (R u100 Z1752 100) 106),(R u120 Z2910 120),Z3990⟩⟩,⟨⟨⟨Z173,Z4142,Z173,Z173⟩,(R Z1205 u56 56),(R u100 Z2044 100),Z3211⟩,⟨(R u106 Z495 106),Z1447,(R u79 Z2424 79),Z3545⟩,⟨Z817,(R u91 Z1586 91),(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨Z1027,(R u108 (R u100 Z1853 100) 108),(R u121 Z2934 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u79 Z346 79),(R u57 Z1254 57),Z2188,(R (R Z3313 u112 112) u124 124)⟩,⟨(R (R Z644 u5 5) u15 15),Z1510,Z2586,Z3641⟩,⟨Z924,Z1635,(R Z2829 u56 56),(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨Z401,Z1325,Z2325,Z3373⟩,⟨Z713,Z1532,Z2627,Z3696⟩,⟨(R u91 Z967 91),(R u37 (R u1 Z1666 1) 37),(R u120 Z2893 120),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R (R Z3184 u64 64) u190 190)⟩,⟨Z455,(R u91 Z1387 91),(R u106 Z2374 106),Z3498⟩,⟨(R u79 Z766 79),Z1550,(R u120 Z2680 120),Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R u106 Z1756 106),(R u57 Z2918 57),Z4003⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4147,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1216,(R u120 Z2053 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z505 106),(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3555⟩,⟨(R u21 (R u1 Z847 1) 21),(R u91 (R u79 Z1591 79) 91),Z2770,Z3905⟩,⟨Z1036,(R u108 (R u100 Z1861 100) 108),(R u121 Z2938 121),(R Z4031 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4072,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R Z375 u16 16) u136 136),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u79 Z656 79),Z1514,Z2591,Z3651⟩,⟨Z928,Z1641,(R u120 Z2839 120),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨Z405,Z1336,Z2339,Z3415⟩,⟨Z720,Z1538,Z2644,Z3747⟩,⟨(R u91 Z971 91),(R u101 (R u65 Z1692 65) 101),(R u120 Z2899 120),Z3956⟩⟩,⟨⟨⟨Z141,(R Z4133 u112 112),Z141,Z141⟩,Z1182,(R u101 Z1999 101),Z3200⟩,⟨Z465,(R u91 Z1391 91),Z2385,Z3505⟩,⟨(R u79 Z772 79),Z1557,(R u100 Z2689 100),Z3825⟩,⟨Z1016,Z1785,(R u57 Z2926 57),Z4013⟩⟩,⟨⟨⟨Z284,Z4152,Z284,Z284⟩,Z1220,(R u57 Z2080 57),Z3245⟩,⟨Z521,(R u85 Z1481 85),Z2488,Z3598⟩,⟨Z896,(R u91 Z1597 91),(R Z2777 u56 56),Z3911⟩,⟨Z1040,(R u37 Z1875 37),(R u121 Z2942 121),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4043,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R u57 Z2947 57)⟩,⟨⟨(R Z296 u69 69),Z4159,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1226 120),(R u108 (R u106 Z2147 106) 108),Z3261⟩,⟨Z567,Z1496,Z2541,Z3611⟩,⟨Z903,(R (R (R Z1627 u16 16) u28 28) u160 160),(R u120 Z2794 120),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4078,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨Z382,Z1296,(R u37 Z2290 37),Z3327⟩,⟨(R (R Z693 u16 16) u142 142),Z1519,Z2606,Z3668⟩,⟨(R Z933 u81 81),Z1653,Z2850,Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u37 Z1971 37),Z3175⟩,⟨(R u1 Z420 1),(R u91 Z1369 91),(R Z2351 u42 42),Z3427⟩,⟨(R u79 Z752 79),Z1543,Z2651,Z3774⟩,⟨(R Z985 u81 81),(R (R Z1734 u36 36) u42 42),(R u120 Z2907 120),Z3983⟩⟩,⟨⟨⟨Z155,(R Z4139 u112 112),Z155,Z155⟩,Z1194,Z2026,Z3208⟩,⟨(R Z481 u42 42),(R u91 Z1425 91),Z2399,Z3522⟩,⟨(R u79 Z805 79),Z1583,(R u37 (R u21 Z2719 21) 37),(R Z3895 u76 76)⟩,⟨Z1022,(R u100 Z1801 100),(R u121 Z2931 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4048,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u57 Z2953 57)⟩,⟨⟨(R u79 Z335 79),(R Z4166 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,(R u106 Z2161 106),Z3294⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1504,(R Z2565 u178 178),Z3633⟩,⟨Z921,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2806,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨Z392,(R (R Z1311 u28 28) u154 154),(R u101 Z2310 101),Z3353⟩,⟨Z707,Z1527,(R (R Z2618 u59 59) u179 179),Z3691⟩,⟨Z946,Z1657,(R u120 Z2887 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u91 Z1377 91),Z2365,Z3489⟩,⟨(R u79 Z757 79),Z1547,(R u100 Z2676 100),Z3816⟩,⟨Z995,(R u106 (R u100 Z1753 100) 106),(R u120 Z2911 120),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4143,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3225⟩,⟨Z502,(R u21 Z1449 21),(R u79 Z2428 79),Z3546⟩,⟨(R (R Z829 u76 76) u112 112),(R u79 Z1587 79),(R u101 (R u85 Z2745 85) 101),Z3901⟩,⟨Z1029,(R u108 (R u100 Z1855 100) 108),(R u121 Z2935 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4069 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u121 Z2979 121)⟩,⟨(R Z349 u69 69),(R Z1256 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 Z645 79),Z1511,Z2588,Z3642⟩,⟨Z925,Z1637,(R Z2830 u56 56),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨Z402,Z1328,Z2329,Z3380⟩,⟨Z714,Z1533,Z2639,Z3703⟩,⟨Z968,(R u37 (R u1 Z1672 1) 37),(R u120 Z2896 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4130 u107 107) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z3187⟩,⟨Z459,(R u91 Z1388 91),(R Z2379 u112 112),Z3500⟩,⟨(R u79 Z767 79),Z1551,(R u100 Z2683 100),Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u106 Z1758 106),(R u57 Z2923 57),Z4005⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4148,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1217 120),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z506 u76 76),(R u21 Z1462 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3557⟩,⟨(R u21 (R u1 Z849 1) 21),(R u91 Z1592 91),Z2771,(R Z3908 u107 107)⟩,⟨Z1037,(R u108 (R u100 Z1862 100) 108),(R u121 Z2939 121),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z3036 121)⟩,⟨(R (R Z377 u16 16) u136 136),(R u121 (R u91 Z1274 91) 121),Z2276,Z3322⟩,⟨(R u79 Z660 79),Z1515,Z2592,Z3661⟩,⟨Z929,Z1643,(R u120 Z2840 120),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z3158⟩,⟨Z406,Z1337,Z2343,Z3417⟩,⟨Z721,Z1539,Z2645,Z3749⟩,⟨Z972,(R u101 (R u65 Z1698 65) 101),(R u120 Z2900 120),(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4134 u112 112),Z146,Z146⟩,Z1187,(R u101 Z2000 101),Z3204⟩,⟨Z470,(R u91 Z1392 91),Z2387,Z3506⟩,⟨(R u79 Z773 79),Z1562,(R u120 (R u100 Z2692 100) 120),Z3854⟩,⟨Z1017,(R Z1787 u36 36),(R u57 Z2927 57),Z4015⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,(R u120 Z1221 120),(R Z2086 u42 42),Z3246⟩,⟨(R (R Z533 u15 15) u27 27),(R u85 Z1482 85),(R u57 Z2490 57),Z3599⟩,⟨Z897,(R u91 (R u79 Z1598 79) 91),(R u120 Z2790 120),Z3913⟩,⟨Z1041,(R u37 Z1876 37),(R u121 Z2943 121),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4044,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u57 Z2948 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4160,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1227 120),(R u106 Z2150 106),Z3262⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z1500,Z2548,Z3612⟩,⟨Z904,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2795 120),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4083 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨Z385,Z1305,(R u37 Z2291 37),Z3328⟩,⟨Z702,Z1520,Z2613,Z3670⟩,⟨(R Z934 u81 81),Z1654,Z2851,Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z3178⟩,⟨(R u1 Z421 1),(R u91 Z1373 91),(R Z2354 u42 42),Z3428⟩,⟨(R u79 Z753 79),Z1544,Z2656,Z3810⟩,⟨Z989,(R u106 (R u100 Z1749 100) 106),(R u120 Z2908 120),Z3987⟩⟩,⟨⟨⟨Z158,(R Z4140 u112 112),Z158,Z158⟩,Z1196,(R (R Z2034 u36 36) u56 56),Z3209⟩,⟨(R Z484 u42 42),Z1431,(R Z2406 u15 15),Z3524⟩,⟨(R u79 Z806 79),(R u91 Z1584 91),(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨Z1024,(R Z1817 u107 107),(R u121 Z2932 121),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u57 Z2955 57)⟩,⟨⟨(R u79 Z343 79),Z4167,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1242 57),(R u106 Z2168 106),(R u120 Z3299 120)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1506,(R Z2567 u178 178),Z3635⟩,⟨Z922,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2823,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z3129⟩,⟨Z396,(R (R Z1312 u28 28) u154 154),(R u101 Z2311 101),Z3357⟩,⟨Z709,Z1529,(R (R Z2619 u59 59) u179 179),Z3692⟩,⟨(R Z957 u27 27),Z1658,(R u120 Z2888 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4126 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u91 Z1381 91),(R u106 Z2372 106),Z3491⟩,⟨(R u79 Z759 79),Z1548,Z2677,Z3817⟩,⟨Z1001,(R u100 Z1754 100),(R u57 Z2915 57),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4145 u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1213,(R u120 (R u100 Z2049 100) 120),Z3227⟩,⟨(R u106 Z503 106),(R u21 Z1452 21),(R (R Z2429 u107 107) u112 112),Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),Z1588,(R u101 (R u85 Z2746 85) 101),Z3903⟩,⟨Z1030,(R u108 (R u100 Z1858 100) 108),(R u121 Z2936 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4070 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z353,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u79 Z647 79),Z1512,Z2589,Z3645⟩,⟨Z926,Z1639,(R u120 Z2837 120),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z1957,(R u121 Z3143 121)⟩,⟨Z403,Z1331,Z2332,Z3390⟩,⟨Z718,Z1536,Z2641,Z3742⟩,⟨Z969,(R u37 (R u1 Z1677 1) 37),(R u120 Z2897 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3198⟩,⟨Z460,(R u91 Z1389 91),Z2382,Z3501⟩,⟨(R u79 Z769 79),Z1552,(R u120 (R u100 Z2685 100) 120),Z3823⟩,⟨(R (R Z1014 u28 28) u148 148),Z1765,(R u57 Z2924 57),Z4006⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4149,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1218 120),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1475 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3559⟩,⟨Z883,(R u79 Z1595 79),Z2773,(R Z3909 u112 112)⟩,⟨Z1038,(R u100 Z1867 100),(R u121 Z2940 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R Z378 u16 16) u136 136),(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3323⟩,⟨(R Z669 u69 69),Z1516,Z2593,Z3663⟩,⟨(R Z930 u81 81),Z1645,(R u120 Z2841 120),(R (R Z3937 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4097 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z3166⟩,⟨(R u1 Z408 1),Z1338,Z2344,Z3420⟩,⟨Z722,Z1540,Z2646,Z3750⟩,⟨(R u91 Z979 91),(R u101 (R u65 Z1703 65) 101),(R u120 Z2901 120),Z3959⟩⟩,⟨⟨⟨Z147,(R Z4135 u112 112),Z147,Z147⟩,Z1188,Z2009,Z3205⟩,⟨Z471,(R u91 Z1393 91),Z2388,Z3517⟩,⟨(R u79 Z774 79),(R (R Z1574 u15 15) u27 27),Z2700,Z3866⟩,⟨Z1018,(R Z1788 u36 36),(R u57 Z2928 57),Z4017⟩⟩,⟨⟨⟨Z288,(R Z4156 u124 124),Z288,Z288⟩,Z1222,(R u121 (R u106 Z2096 106) 121),Z3258⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1488 85),Z2511,Z3602⟩,⟨Z898,(R u79 Z1599 79),(R u120 Z2791 120),(R Z3915 u124 124)⟩,⟨(R u21 Z1045 21),(R u37 Z1879 37),(R u121 Z2944 121),(R Z4040 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
