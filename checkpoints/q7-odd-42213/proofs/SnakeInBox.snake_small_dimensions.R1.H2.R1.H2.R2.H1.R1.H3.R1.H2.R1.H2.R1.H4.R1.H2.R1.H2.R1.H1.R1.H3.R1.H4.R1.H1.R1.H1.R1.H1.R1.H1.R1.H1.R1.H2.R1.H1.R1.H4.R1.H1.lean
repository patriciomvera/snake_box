import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2721077 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 999903581216882830) (lf 2031811) (lf 999903581216882830) (lf 999903581216882830)) (lf 16845889723) (lf 136903762026697)) (node (node (lf 110510650499207) (lf 3522871) (lf 110510650499207) (lf 110510650499207)) (lf 88859811084653856798556166) (lf 1613893) (lf 193520556703776)) (node (node (lf 29138736029715) (lf 3457383) (lf 29138736029715) (lf 29138736029715)) (lf 12684992653) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 16644276252) (lf 18143619768329) (lf 18143619768329)) (lf 101716973740197) (lf 114912724066449) (lf 2056419))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 88521223381137) (lf 139652204838996) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138589) (lf 14967087323)) (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 125907571875973) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 1925327) (lf 1941739)) (node (node (lf 119309428007049) (lf 2031779) (lf 119309428007049) (lf 119309428007049)) (lf 1396149973036711958) (lf 14430134419) (lf 16577650871))) (node (node (node (lf 2617319431) (lf 3227941) (lf 2617319431) (lf 2617319431)) (node (lf 55528357437477) (lf 2031723) (lf 55528357437477) (lf 55528357437477)) (lf 12953575607) (lf 121510330736797)) (node (node (lf 11745239183) (lf 3391829) (lf 11745239183) (lf 11745239183)) (lf 97318121808009) (lf 98530627489893313900199942) (lf 61029808365607)) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 14698111123) (lf 16644472884) (lf 14698111123) (lf 14698111123)) (lf 101717107974313) (lf 972894631594852500) (lf 8255283261))) (node (node (node (lf 13745036271623) (lf 3178801) (lf 13745036271623) (lf 13745036271623)) (lf 125906229502117) (lf 12953575601) (lf 15101321431)) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925295) (lf 1646665) (lf 57731273498697)) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (lf 12550840499) (lf 13893165199) (lf 1941713)) (node (node (lf 8117414157133615939732) (lf 14228652116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 9076798002144061571270) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 1548349) (lf 123709622395033)) (node (node (lf 84122371432581) (lf 3277119) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 46734143692805) (lf 1859683)) (node (node (lf 15944596496389) (lf 3178861) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 1261025489527685128) (lf 12215148598) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973625493) (lf 14027399313) (lf 1859763))) (node (node (node (lf 10000343173) (lf 3473689) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 139652339056726) (lf 106113677861009) (lf 106113677861009)) (lf 864795044787683484) (lf 14967070931)) (node (node (lf 9887797121270329483268) (lf 3457353) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331929636) (lf 125908377182341) (lf 130307497681061)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 1679437) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 13087604776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 186922681647172) (lf 1121531562716496056))) (node (node (node (lf 4765048839) (lf 3375401) (lf 4765048839) (lf 4765048839)) (lf 55528894341157) (lf 12819325111) (lf 1008927826794610844)) (node (node (lf 13892968591) (lf 3539285) (lf 13892968591) (lf 13892968591)) (lf 6789194545579406164104) (lf 127007486189767) (lf 13208337187768711561254)) (node (node (lf 30238247673863) (lf 85771570872336) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 5436465223) (lf 16040911023)) (node (node (lf 33537319477275) (lf 109963377180726) (lf 33537319477275) (lf 33537319477275)) (lf 106115288719513) (lf 52232641372183) (lf 208915397443644))) (node (node (node (lf 22541129293829) (lf 3309875) (lf 22541129293829) (lf 22541129293829)) (lf 8412526040113757855906) (lf 12953559217) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3539297) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 44535120437257) (lf 1621353597059760200)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (node (lf 10805764239) (lf 15436611686) (lf 10805764239) (lf 10805764239)) (lf 9150418326558640242840) (lf 9076798002144061472918) (lf 2040033)))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 139651399532616) (lf 10805813393) (lf 10805813393)) (lf 4094074925) (lf 8265118743802991411352)) (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (lf 100617059360903) (lf 97926090784102505085681668) (lf 8634112179769926238370)) (node (node (lf 46730922074117) (lf 3162479) (lf 46730922074117) (lf 46730922074117)) (lf 4228243495) (lf 745551) (lf 16712016041)) (node (node (lf 101715631349911) (lf 13423108168) (lf 101715631349911) (lf 101715631349911)) (lf 846776247694688404) (lf 5704933395) (lf 16712130791))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 15772418144) (lf 417827) (lf 417827)) (lf 1564735) (lf 16846119067)) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331913224) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 99516071190661) (lf 3375485) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 5167947789) (lf 13429720636300764741676)) (node (node (lf 1270064576834265106) (lf 123156577386536) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 105015642742935) (lf 186922681532436) (lf 1007675))) (node (node (node (lf 13355786375) (lf 3506473) (lf 13355786375) (lf 13355786375)) (lf 88255274414894044026257412) (lf 140200551833775) (lf 53332690001999)) (node (node (lf 26940249612297) (lf 3473751) (lf 26940249612297) (lf 26940249612297)) (lf 8560118009301034123400) (lf 127007083520135) (lf 131407143297191)) (node (node (lf 47832446984199) (lf 13087408144) (lf 47832446984199) (lf 47832446984199)) (lf 1466419) (lf 7449731143) (lf 131407143362735)) (node (node (lf 10478020867438799912972) (lf 126456051843126) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 136901614297241) (lf 1540282755446259734) (lf 1720444884832075870))) (node (node (node (lf 22541666230281) (lf 3473717) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 565315) (lf 9371954918371161194702)) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (lf 7315234853) (lf 12101532526851584983048) (lf 136904835916005)) (node (node (lf 12282159239) (lf 10940022812) (lf 12282159239) (lf 12282159239)) (lf 33538661720085) (lf 53331750395977) (lf 811091)) (node (node (lf 14966546575) (lf 17047224446) (lf 14966546575) (lf 14966546575)) (lf 4228341787) (lf 136903762043093) (lf 139654621561024)))) (node (node (node (node (lf 872488965) (lf 3178773) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 126458065109076) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 6376087635)) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 125907840344261) (lf 59930430971941)) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 1794253) (lf 893035)) (node (node (lf 101715631349909) (lf 15302156388) (lf 101715631349909) (lf 101715631349909)) (lf 34638307680279) (lf 14430150867) (lf 17114783959))) (node (node (node (lf 13221798021) (lf 3244321) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 139653278580836) (lf 1466531) (lf 1466531)) (lf 1432213954964701230) (lf 121510733455517)) (node (node (lf 918828892453732493) (lf 3178833) (lf 918828892453732493) (lf 918828892453732493)) (lf 128104447402149) (lf 47833655336967) (lf 1892455)) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (lf 12953460911) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 102814874558611) (lf 12886376500) (lf 102814874558611) (lf 102814874558611)) (lf 9076626847213796245654) (lf 119311307415701) (lf 17114816731))) (node (node (node (lf 13355901063) (lf 3244331) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 106115691421881) (lf 69825364418639)) (node (node (lf 7674566190327676371080) (lf 3391835) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 10994736881380318609442) (lf 127008023044231) (lf 9076843046387410583718)) (node (node (lf 10268893331) (lf 16644177936) (lf 10268893331) (lf 10268893331)) (lf 3959873587) (lf 16040730831) (lf 1958121)) (node (node (lf 121508719763613) (lf 139650191573046) (lf 121508719763613) (lf 121508719763613)) (lf 101716973658265) (lf 119311441649815) (lf 17114816751))) (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56627600613383) (lf 1614019) (lf 1585320401457250336)) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (lf 12685025453) (lf 119310502125765) (lf 15638257865)) (node (node (lf 7896026202252887867526) (lf 116558702215196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387137825643986964) (lf 14027448521) (lf 2056439)) (node (node (lf 999887088542466190) (lf 15033983072) (lf 999887088542466190) (lf 999887088542466190)) (lf 12685107355) (lf 136903762043081) (lf 3227907))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (lf 12550824091) (lf 119311307448473)) (node (node (lf 92919001325703) (lf 3178813) (lf 92919001325703) (lf 92919001325703)) (lf 88859811120685952352403462) (lf 46734412161093) (lf 15101321437)) (node (node (lf 46730922074131) (lf 3506535) (lf 46730922074131) (lf 46730922074131)) (lf 15906349229) (lf 119310502109321) (lf 16712016101)) (node (node (lf 10330320810210796666888) (lf 139648446742556) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973740181) (lf 15101206733) (lf 2056403))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 106115557073053) (lf 14832853203)) (node (node (lf 7379454317793297612932) (lf 3375433) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786663433) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1794243) (lf 1958123)) (node (node (lf 6789122479188201341064) (lf 17046986878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146124410372118) (lf 14698569875) (lf 16712016089))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (node (lf 29139809902597) (lf 2031851) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117047) (lf 1008927827197329612)) (node (node (lf 13892722831) (lf 3424597) (lf 13892722831) (lf 13892722831)) (lf 101716168319113) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 14698373275) (lf 139650057355316) (lf 14698373275) (lf 14698373275)) (lf 101717107974297) (lf 990909030104334484) (lf 25502367852))) (node (node (node (lf 22541666164743) (lf 3211569) (lf 22541666164743) (lf 22541666164743)) (lf 125905692565637) (lf 12953575585) (lf 140202699612375)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 1532067) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 14429659287) (lf 12886147096) (lf 14429659287) (lf 14429659287)) (lf 12148170899) (lf 16040845519) (lf 1941681)) (node (node (lf 8117414157133615939724) (lf 14362869846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136902151184537) (lf 8191327264458147414166) (lf 2089209)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 53328528744465) (lf 125357748158536) (lf 53328528744465) (lf 53328528744465)) (lf 4094124085) (lf 136904298930329)) (node (node (lf 92918464454789) (lf 3309887) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707719) (lf 55530236715013) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 1261025489527668744) (lf 1572899) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163571364) (lf 1728595) (lf 1728691))) (node (node (node (lf 11074084997) (lf 3490073) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787617948) (lf 16846151899)) (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (lf 89464347790445215167578120) (lf 7822338331541218279556) (lf 128108474179749)) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (lf 26941189333009) (lf 5436448837) (lf 7315693645)) (node (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 186922681647124) (lf 2056315))) (node (node (node (lf 9597689991) (lf 3408169) (lf 9597689991) (lf 9597689991)) (lf 55528894275589) (lf 140200551866551) (lf 1826911)) (node (node (lf 927837190414786694) (lf 3359063) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034123428) (lf 113812943986823) (lf 13208364209366475784230)) (node (node (lf 47830433718279) (lf 10939924496) (lf 47830433718279) (lf 47830433718279)) (lf 12953460905) (lf 6376005711) (lf 16040714415)) (node (node (lf 33537051025429) (lf 117659958689846) (lf 33537051025429) (lf 33537051025429)) (lf 136902151184567) (lf 1540282755446358086) (lf 25502253116))) (node (node (node (lf 22541666164741) (lf 3375413) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 12953559201) (lf 14967038159)) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 57729796874249) (lf 13282128667113555558440)) (node (node (lf 12282159251) (lf 125354526933016) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 1712209) (lf 1007715)) (node (node (lf 14966841505) (lf 1572971) (lf 14966841505) (lf 14966841505)) (lf 9150449853405433495704) (lf 9076798001593970114710) (lf 2040001)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 117661971955796) (lf 12953329821) (lf 12953329821)) (lf 4094074909) (lf 9150593986187843141784)) (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 12175328519692063703106) (lf 15638012073)) (node (node (lf 119307817394327) (lf 14228414548) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 6107619411) (lf 16712130775))) (node (node (node (lf 13221601413) (lf 3490077) (lf 13221601413) (lf 13221601413)) (node (lf 811043) (lf 16644833376) (lf 811043) (lf 811043)) (lf 69823216705591) (lf 9224371956933029675162)) (node (node (lf 95118293049477) (lf 3244363) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 47834058006599) (lf 1044961022799544484)) (node (node (lf 117108257235077) (lf 3391869) (lf 117108257235077) (lf 117108257235077)) (lf 97318524493969) (lf 7315496973) (lf 15906676941)) (node (node (lf 10537361555) (lf 16644374568) (lf 10537361555) (lf 10537361555)) (lf 7010591510958326464662) (lf 121510599237843) (lf 8523833435))) (node (node (node (lf 11208351879) (lf 3522857) (lf 11208351879) (lf 11208351879)) (lf 99517413531813) (lf 17114325175) (lf 69825498701911)) (node (node (lf 44533509398537) (lf 3490135) (lf 44533509398537) (lf 44533509398537)) (lf 8560118009301034107016) (lf 127008023109831) (lf 9076870068535266394310)) (node (node (lf 10256632912558071889926) (lf 109960827043856) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3691421747) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 121506840682651) (lf 12214689846) (lf 121506840682651) (lf 121506840682651)) (lf 106115288703145) (lf 119311441748167) (lf 1720444884832075838))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 581699) (lf 1843297)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (lf 7315365933) (lf 12101532530700077023240) (lf 128108608659657)) (node (node (lf 14429642887) (lf 12886179868) (lf 14429642887) (lf 14429642887)) (lf 11363464594523139899412) (lf 53331750395921) (lf 811059)) (node (node (lf 12819030159) (lf 13423370312) (lf 12819030159) (lf 12819030159)) (lf 8254873627) (lf 119311441764505) (lf 3162371)))) (node (node (node (node (lf 1409359877) (lf 3227925) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 14227955796) (lf 15100813465) (lf 15100813465)) (lf 106115557187741) (lf 6376087579)) (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 1925325) (lf 909419)) (node (node (lf 101715094446217) (lf 15436374118) (lf 101715094446217) (lf 101715094446217)) (lf 30239992635415) (lf 14698586323) (lf 17114783927))) (node (node (node (lf 7231862348606289805445) (lf 3293473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1859747) (lf 15435915366) (lf 1859747) (lf 1859747)) (lf 106115691405495) (lf 123709890928845)) (node (node (lf 918828892453707908) (lf 3211601) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716705222823) (lf 56629748359175) (lf 61029942616103)) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (lf 11879702673) (lf 14832738501) (lf 1957999)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651826838) (lf 121510330671253) (lf 17114816699))) (node (node (node (lf 13356032135) (lf 3260715) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 12953575613) (lf 123710025195735)) (node (node (lf 7674638247921714299016) (lf 3490139) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433773) (lf 7896134315035445444742) (lf 9076870068535266164902)) (node (node (lf 100615582834835) (lf 10939990040) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 14027448463) (lf 1958097)) (node (node (lf 121508719730829) (lf 1572931) (lf 121508719730829) (lf 121508719730829)) (lf 136901614280873) (lf 122609976631495) (lf 17114816735))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239724199943) (lf 1630403) (lf 193520556818464)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 110514274869385) (lf 15638257833)) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 114912858284177) (lf 2023651)) (node (node (lf 999903581619568790) (lf 15302418532) (lf 999903581619568790) (lf 999903581619568790)) (lf 16845873339) (lf 119311441666201) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 16845856923) (lf 136903762026649)) (node (node (lf 110511187370119) (lf 3326269) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 55530505183301) (lf 15101304993)) (node (node (lf 46731190509587) (lf 3539303) (lf 46731190509587) (lf 46731190509587)) (lf 15906218125) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 1261025489527685140) (lf 11275624488) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103915996995749) (lf 14027432081) (lf 2056371))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938201) (lf 15772336214) (lf 123705863938201) (lf 123705863938201)) (lf 103915996946589) (lf 16846135515)) (node (node (lf 15944059559941) (lf 3408201) (lf 15944059559941) (lf 15944059559941)) (lf 57727112224777) (lf 117111747289221) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 16040452239) (lf 1925339) (lf 1925347)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973036613654) (lf 8043744303020015894674) (lf 16712016057))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 55528894308389) (lf 17047576702) (lf 55528894308389) (lf 55528894308389)) (lf 12953575599) (lf 1008927827197329564)) (node (node (lf 11745222791) (lf 3473749) (lf 11745222791) (lf 11745222791)) (lf 128104447385737) (lf 98531217821735768159698950) (lf 13208364209916567371846)) (node (node (lf 30238247673875) (lf 3506559) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 15906480269) (lf 17114718439)) (node (node (lf 981886983818403986) (lf 12886392886) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297269) (lf 990910679573102740) (lf 208915397443644))) (node (node (node (lf 40133852209159) (lf 3309873) (lf 40133852209159) (lf 40133852209159)) (lf 125906229436549) (lf 12953559225) (lf 14967070935)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430754) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 100615582834823) (lf 109961363914776) (lf 100615582834823) (lf 100615582834823)) (lf 12550856883) (lf 14966972559) (lf 1908945)) (node (node (lf 8117414155484147122316) (lf 15033958496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614182553) (lf 9076798002144061571222) (lf 17114800321)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1297054836503805968) (lf 15772221512) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 4094124061) (lf 136903761928345)) (node (node (lf 110510650499205) (lf 3326271) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 55531042086981) (lf 106993846205060452603936802)) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 101715094462613) (lf 1573027) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 5839167571) (lf 1126035161941164210))) (node (node (node (lf 13221568645) (lf 3522841) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 126458870415456) (lf 303139) (lf 303139)) (lf 851282596235411612) (lf 14967070875)) (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (lf 10920940888539839889416) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 7315529805) (lf 7315693613)) (node (node (lf 7969822190145161560200) (lf 116559507521576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 1531270608053633044) (lf 1040507))) (node (node (node (lf 10134560903) (lf 3424553) (lf 10134560903) (lf 10134560903)) (lf 88253503491431971867082756) (lf 17114325179) (lf 53332690034775)) (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 92368640737296) (lf 47832447000599) (lf 47832447000599)) (lf 11879653521) (lf 7449747535) (lf 140203773452495)) (node (node (lf 33537319477269) (lf 123157516910646) (lf 33537319477269) (lf 33537319477269)) (lf 101717107875993) (lf 1540282755446358038) (lf 2089087))) (node (node (node (lf 40133852209157) (lf 3391797) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113556504708) (lf 12953460897) (lf 17114587351)) (node (node (lf 10403094675) (lf 3342691) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 12101532530700077023300) (lf 1621353597059530792)) (node (node (lf 14429642899) (lf 126454038577176) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 53331750412361) (lf 1007699)) (node (node (lf 10403111055) (lf 1925312) (lf 10403111055) (lf 10403111055)) (lf 4228358203) (lf 123709622509781) (lf 16711950529)))) (node (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813469) (lf 123159530176596) (lf 15100813469) (lf 15100813469)) (lf 4094009373) (lf 9150593986187708924056)) (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427527) (lf 97926681115943859833552900) (lf 59930162520101)) (node (node (lf 46731190509573) (lf 3244399) (lf 46731190509573) (lf 46731190509573)) (lf 7449600047) (lf 1695949) (lf 136904835670185)) (node (node (lf 101715094462601) (lf 14362632278) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 5839151123) (lf 16712130743))) (node (node (node (lf 11074183301) (lf 3522845) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 123709890978005)) (node (node (lf 112711552966797) (lf 3293515) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335525) (lf 56630151028807) (lf 1062975421309026468)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 14027432133) (lf 15906676909)) (node (node (lf 12550643867) (lf 139649252048936) (lf 12550643867) (lf 12550643867)) (lf 9076653869361651925158) (lf 117112149942421) (lf 8523833403))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (lf 95119098552453) (lf 17114325167) (lf 69825498701903)) (node (node (lf 114908697059469) (lf 3539287) (lf 114908697059469) (lf 114908697059469)) (lf 483373) (lf 118211393151111) (lf 9076870068535266394278)) (node (node (lf 10256777027746147745798) (lf 116557896908816) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3959857203) (lf 14027448519) (lf 1958125)) (node (node (lf 103914386186381) (lf 15772074038) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703129) (lf 122610110881991) (lf 1720444884831944766))) (node (node (node (lf 40134926016521) (lf 3522869) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546759) (lf 680003) (lf 53332689952801)) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (lf 7315234829) (lf 12101532530700077006856) (lf 128108608659625)) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (lf 1387141674136125476) (lf 53331750363153) (lf 679987)) (node (node (lf 14966841487) (lf 14228676692) (lf 14966841487) (lf 14966841487)) (lf 12819341499) (lf 123709622509769) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 12953329809) (lf 15772319828) (lf 12953329809) (lf 12953329809)) (lf 103916399665309) (lf 8255135771)) (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 125908377215173) (lf 13134568226422340206660)) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11745419407) (lf 1695939) (lf 876643)) (node (node (lf 119307280490633) (lf 1925283) (lf 119307280490633) (lf 119307280490633)) (lf 34638307581975) (lf 14295916691) (lf 16577781975))) (node (node (node (lf 1105927) (lf 3326241) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 16644882534) (lf 1351717) (lf 1351717)) (lf 12953575611) (lf 123709890928797)) (node (node (lf 9731956871) (lf 3293521) (lf 9731956871) (lf 9731956871)) (lf 97318121824393) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 117110136283269) (lf 3359103) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766697) (lf 15906480325) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 990910679573217476) (lf 16846119099))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 106115691389105) (lf 15101321435)) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532077) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 92484965266054652776169490) (lf 14966972615) (lf 1958065)) (node (node (lf 6936696433977169445004) (lf 1597632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614280857) (lf 135804653068487) (lf 17114816703))) (node (node (node (lf 84122371432583) (lf 3473719) (lf 84122371432583) (lf 84122371432583)) (lf 56628540203047) (lf 1728707) (lf 1585320401457250336)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 126454307012636) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 14027448465) (lf 2023635)) (node (node (lf 999903581619568782) (lf 15436636262) (lf 999903581619568782) (lf 999903581619568782)) (lf 12819325107) (lf 136903762043033) (lf 3260675))))) (node (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 136904298930377)) (node (node (lf 110512261111943) (lf 3211583) (lf 110512261111943) (lf 110512261111943)) (lf 96218610196615) (lf 55531042054213) (lf 8302034753247350751392)) (node (node (lf 46732801122323) (lf 3228009) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488437388) (lf 7969930299079227113608) (lf 15638241449)) (node (node (lf 1261021641035644936) (lf 12080930868) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447589) (lf 15101206729) (lf 1859795))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893777) (lf 16644751446) (lf 106113677893777) (lf 106113677893777)) (lf 864795044787683500) (lf 14832853147)) (node (node (lf 24740957921293) (lf 3424585) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 125907840311429) (lf 128108474425509)) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715618958) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 7969822190145161576596) (lf 12886278184) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579116744491030) (lf 1744981) (lf 16711884985))) (node (node (node (lf 4764917767) (lf 3309863) (lf 4764917767) (lf 4764917767)) (node (lf 55528088969221) (lf 17047683198) (lf 55528088969221) (lf 55528088969221)) (lf 17114341567) (lf 1008927827197264028)) (node (node (lf 13892706439) (lf 3490133) (lf 13892706439) (lf 13892706439)) (lf 128105521160329) (lf 118211393167559) (lf 13208364209916567371814)) (node (node (lf 47830433718291) (lf 3539327) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 1695823) (lf 16040911055)) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 1761367) (lf 25502367804))) (node (node (node (lf 40134925950983) (lf 3326257) (lf 40134925950983) (lf 40134925950983)) (lf 6641602578041397330052) (lf 106115557105825) (lf 17114587355)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 57729796874309) (lf 57731139051561)) (node (node (lf 118207768879239) (lf 116558433779736) (lf 118207768879239) (lf 118207768879239)) (lf 12282388627) (lf 16040714383) (lf 1712305)) (node (node (lf 8117414157133615890572) (lf 15302393956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084382990303170461848) (lf 9076770979996205891734) (lf 2089153)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 16644636744) (lf 10805813401) (lf 10805813401)) (lf 33538661785629) (lf 9150593986187843240136)) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774343) (lf 55531042021381) (lf 15504023779)) (node (node (lf 29138736029701) (lf 3342701) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 119307280507029) (lf 1597603) (lf 119307280507029) (lf 119307280507029)) (lf 828761849185206420) (lf 6107603027) (lf 17114800375))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 15033262176) (lf 319523) (lf 319523)) (lf 864795044384964764) (lf 14698569883)) (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929608) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 1369121227842879504) (lf 7315497029) (lf 7315497005)) (node (node (lf 1270046982634954770) (lf 117659019165736) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 105015642841255) (lf 1531270608053633044) (lf 1007707))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (lf 88255274378863047984037892) (lf 12819292335) (lf 69825498701915)) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (lf 8560118005452542083208) (lf 118210990497927) (lf 127008828350631)) (node (node (lf 47832446984211) (lf 12886081552) (lf 47832446984211) (lf 47832446984211)) (lf 12953460881) (lf 6375989319) (lf 140203773452463)) (node (node (lf 10478020867438799962132) (lf 125356540198966) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614297257) (lf 1540278906820018198) (lf 69826438225983))) (node (node (node (lf 40134925950981) (lf 3424565) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 7121298999747529801888) (lf 17114587343)) (node (node (lf 12013707411) (lf 3375461) (lf 12013707411) (lf 12013707411)) (lf 4094009381) (lf 12101424440460528091144) (lf 15638257893)) (node (node (lf 118209782145171) (lf 16644243480) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 53331750412305) (lf 1007667)) (node (node (lf 12819062927) (lf 2031808) (lf 12819062927) (lf 12819062927)) (lf 4094124083) (lf 119311441764553) (lf 1843393)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 125358553464916) (lf 10805780625) (lf 10805780625)) (lf 11658617006051033448476) (lf 1794139)) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298439) (lf 117111747322053) (lf 59930430971973)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 1679555) (lf 9150634525732254580904)) (node (node (lf 119307280507017) (lf 15033720928) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680295) (lf 6107586579) (lf 17114783975))) (node (node (node (lf 13221666949) (lf 3211553) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 16644866148) (lf 1368227) (lf 1368227)) (lf 1432179320012849198) (lf 123709890977949)) (node (node (lf 918828891648401540) (lf 3342667) (lf 918828891648401540) (lf 918828891648401540)) (lf 92919941079177) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 99516339626117) (lf 3441021) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783057) (lf 14832771277) (lf 15906480301)) (node (node (lf 14698127515) (lf 100067638165556) (lf 14698127515) (lf 14698127515)) (lf 9076653869361651925142) (lf 121510599237829) (lf 8255135803))) (node (node (node (lf 11208417415) (lf 3195179) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 9371810785588751548590) (lf 69825364451415)) (node (node (lf 6493974569610265067656) (lf 3359067) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 127007486173319) (lf 8781695141208057757862)) (node (node (lf 10256777044238822162438) (lf 15771762704) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3557187603) (lf 14966989007) (lf 16040960177)) (node (node (lf 121506572230797) (lf 16644489270) (lf 121506572230797) (lf 121506572230797)) (lf 136902151184565) (lf 135804653084887) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 811075) (lf 193520556818512)) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (lf 11879686309) (lf 114912455614661) (lf 16712016103)) (node (node (lf 118209782145159) (lf 109961632350236) (lf 118209782145159) (lf 118209782145159)) (lf 1387141674136125460) (lf 12396576851988690042896) (lf 1666398938913718322)) (node (node (lf 855771900466610318) (lf 14362894422) (lf 855771900466610318) (lf 855771900466610318)) (lf 12685107379) (lf 123709622509721) (lf 3195139)))) (node (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (node (lf 15101075617) (lf 16644735060) (lf 15101075617) (lf 15101075617)) (lf 106115557138605) (lf 12765696389844703002650)) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 117111478853765) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 1794255) (lf 1007723)) (node (node (lf 119307817394313) (lf 2031651) (lf 119307817394313) (lf 119307817394313)) (lf 1396149973036711974) (lf 14698602707) (lf 16577781943))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (lf 101716168335497) (lf 56630687883271) (lf 61029808365639)) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 13758931085) (lf 69826438291503)) (node (node (lf 12550627475) (lf 12080472116) (lf 12550627475) (lf 12550627475)) (lf 106115288719541) (lf 990910679573217428) (lf 1144052309766652090))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 12953575609) (lf 123710025162959)) (node (node (lf 7674638256168252850312) (lf 3375457) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532079) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (lf 12282405043) (lf 16040714439) (lf 1941737)) (node (node (lf 8117288054694580748428) (lf 13423345736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288604825) (lf 122609976533143) (lf 17114783983))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 92918464454791) (lf 92918464454791)) (lf 56628540137479) (lf 1859779) (lf 1585320401457250336)) (node (node (lf 15944596496403) (lf 3424615) (lf 15944596496403) (lf 15944596496403)) (lf 15906218149) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 13745439023113) (lf 15771861020) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447603) (lf 14027432137) (lf 2023603)) (node (node (lf 999903581619536014) (lf 2031683) (lf 999903581619536014) (lf 999903581619536014)) (lf 12819325083) (lf 123709622493385) (lf 3293443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a524c4b70b95 0xeea525c4bd0ca2 0x238a1d9c3b30efe 0x19ec1ddc8271256) (w 0x293e0898185149b 0x4dc12f84250725 0x294e1af83b694a3 0x295609b82590725)) (q (w 0x173252bc7ad0fa9 0x1db42d44a598b1a 0x1db43ea4a5b8f86 0x214048801494bb) (w 0x298649a88f094bf 0x208c40788cb0ba1 0xdda532c18914c7 0xe32533c3530226))) (q (q (w 0x19a42f04a6987aa 0x24fc46546698f32 0xe8a536c8a314d7 0x240443f86c90ee6) (w 0x234446988091016 0x12dc37282770ba2 0x29c649f887694df 0x6141d08a739046)) (q (w 0x29de0898a7586a6 0x238453cc9351265 0x19ec53ec7c314f7 0x792540c72b14ff) (w 0x2541c53f0a76 0xe7a542c06300d6 0x93c16c843504e2 0x1fd43fd883f10b2)))) (q (q (q (w 0x2a1e00087f30ff2 0x1b52544c3250195 0x612545c77f0f12 0x29ac4114a8d829a) (w 0xe82548c5cd151f 0x250c43f87d50ede 0x233c46988071016 0x2a563ba85cc9527)) (q (w 0x16fc01b81270029 0xd4c1d04a978b7a 0x2a6e2c685aa9533 0x58c54ec7990bc9) (w 0x4840988014953f 0x17943ce84dc9543 0x24fc49e4aa38bc6 0x6cc09281dc954b))) (q (q (w 0x178c3be85e8954f 0x17a632f84c70bc7 0x4f4554c49f0b81 0x2ab608583769557) (w 0x2abe1b383650389 0x2ac64f783e5134d 0x2ace21e844505c9 0x1b1255ac2190355)) (q (w 0x18044f04ab78d16 0x281255cc9ef13be 0x287a55dc6050c1a 0x2aee55d8a0f0c06) (w 0x25bc4b2860112cd 0xf7c55a49679576 0x2afe49f88be957b 0x87c4f74ac19196))))) (q (q (q (q (w 0x24ac418421f9466 0xdcc0e88ac390de 0x2b161f18ab086e7 0x26ca563c92f1161) (w 0x2ac4564cac507be 0x2b2e49f88de9563 0x2b3e33f8acd927a 0x247e407891f0eed)) (q (w 0x2792568c92b10dd 0x6ac10d89b1157a 0x240448e88d0957b 0x2b56538886a95a7) (w 0x1a8256bc4530765 0x114c1db4ad98ee2 0x24d44604adb8f36 0x1aba56fc8e115bb))) (q (q (w 0x2b2c4654ae18e1a 0x239647388e49597 0xfcc0d8467d8cfa 0x1e841db43f38c3a) (w 0x27c456d89c48c3b 0x2014436837895c7 0x2b9e26685e695cb 0x25744b183e112dd)) (q (w 0x24ac461495d9562 0x7442d7883115d3 0x2bae3b687d08b5f 0x2512576c92d1105) (w 0x24e43e34aef9016 0x2bce24b85bc95e3 0x25ca57ac4cf0bc5 0x2bde0d58ab5041e)))) (q (q (q (w 0x7da0a9c81f02a5 0x186c33c481f841e 0x2be612982e48c37 0xb9257dc77f0719) (w 0x18344e04afd867a 0x125c2e24aff9376 0x2c0e10781f89603 0xde2582c877073d)) (q (w 0x4d450f4b0786a6 0x202c4194b099382 0x217446e88b49067 0xee2585c2d90a26) (w 0xd8c1c64b0d8516 0x52588c129161f 0x1c543d44b138252 0x2c5e2678014962b))) (q (q (w 0xeda58cc2530725 0x200c42f4b1b8862 0x16642df485f85b2 0x2c7e3cd83b6963b) (w 0x69254fc66d153d 0x19042934b21841e 0x14d42864b238c72 0xbdc1724b258a16)) (q (w 0x2ca649a886c964f 0x28064d08a010029 0x2cae46388e710e5 0x289a596c5ad06f2) (w 0x281a597c5fb0c1a 0x2cbe5978a0f0bfa 0x2cc647a891d1189 0x1a02599c6a10b5a)))))) (q (q (q (q (q (w 0x133c2f34b3595be 0x190409385c4966f 0x1e7c36d4b39892e 0xa141d94b3b851a) (w 0x112e22582e4967b 0x231a59acb350b61 0x11ec58b4b3f91ce 0x2d061a582d2962f)) (q (w 0x23ea5a1c6610bc5 0x2d1e4778b45927e 0xee25a4c7b30fa9 0x1b225a5c77d0f16) (w 0x8640d14b47968e 0x217642e82d8969b 0x2d3e310853b0a4d 0x2d462d181bb0c65))) (q (q (w 0x2d4e19e825305a5 0x525aaca5d0b99 0xee25abc16702ba 0x8e44c48b598f42) (w 0xd2c1684b5b846e 0x13245034b5d8e26 0xb7c1b54a0789a6 0x8dc1f083d70532)) (q (w 0x1e3407989df16bf 0x170429d85270c4a 0x2d861d68a0d0b7e 0x2d8e40788770745) (w 0x1e3416f86250f7d 0xf843f28b5f0532 0x5401b85bd13be 0x2a8c1d68b6101d6)))) (q (q (q (w 0x1ea42cc8a0d046e 0x2d96568893696c3 0x104c5b3c7c706ee 0x2c8c54b4b698216) (w 0x1eb43368a109647 0x24da5b5c35316d2 0x2d943e34b6d9256 0x9143d5837d16df)) (q (w 0xf3c1d489ab0f1a 0x26ae2098b6b1392 0x26ec589c13d1625 0x170450580fd1356) (w 0x149c2a0853b0d5e 0x2c8c4bb87a90c42 0x2dae11b8a0d0b32 0x149c25189ab1415))) (q (q (w 0x3bc4dd878d0c56 0x3f401b80150252 0x25dc5b585bf0b7a 0x16643d48b611646) (w 0x11ec50684db140a 0x1b3402d82370f22 0x1eb43e349ab8d9e 0x143c0158390940b)) (q (w 0x125c2e285370856 0x166c2ce8527002a 0x18943c64a0d8f16 0x54293836316c3) (w 0x17042df849f092e 0x1712506cb13141a 0x5432084970272 0x2c8c2cd859d0a4e))))) (q (q (q (q (w 0x2dc63208b0096d7 0x17125b9c59b0a4e 0x297c24b850f0a6e 0x297e2cd859d0a4e) (w 0x13dc5bac7390ed1 0x297c2e08497093a 0x48c00a4a5f88f6 0x11ec52f8b778266)) (q (w 0x2de604b81a494bf 0x1da25bdc7eb13c5 0x18943234b7d8e52 0x17042df8b23094a) (w 0x5745ab836b0f1a 0x2d3c2df418d831a 0x2d5e5bb8b4f8b82 0xb7c31587db0f7d))) (q (q (w 0x12945ba4b7785c2 0x5409e85c10952 0x2dfe2cc847b02da 0x2e062cc8b570bc9) (w 0x11ba5c1c7eb13c1 0x2a8a5c2c31b062e 0x24d44254b87969e 0x6b25c5c86d1713)) (q (w 0x18b43384b8d8256 0x7fc0fb855d171f 0x8dc2648a5e9723 0x297e36886cd00b6) (w 0x1e325c9c49d0d65 0x15fc2874b958f7a 0x2dca5ccc497172f 0xb7c5068b230276)))) (q (q (q (w 0xdd2506c29905b6 0x28325b9c41316de 0x8dc1eb83db078a 0x258a506c6010f52) (w 0x1dd41bb4b9b8796 0x2e7e46f867a973b 0x172c5d0c8cb101e 0x525d2c6531747)) (q (w 0x16fc2f2803701d6 0x1664312862b0b7a 0x3cc0778b86974f 0x16641d483e716be) (w 0x1f9416f87be96bf 0x2e1e11b83e70532 0x1d042898ac71225 0x203c49887c6958f))) (q (q (w 0x16645914ba99196 0x16c11b847b09b6 0x2eb63f583e69757 0x233a5d7c7910f52) (w 0x2ece4a18bb19256 0x238c5dac92b114d 0x19fc5dcc4f3176f 0x250c495887a9777)) (q (w 0x2ef63ea839f10f7 0x21645dfc9290ff1 0x1efc3c64bc18002 0x2f16495884c9787) (w 0x22ca5e3c2031721 0x2efe2898001177e 0x7fc1008211155d 0x1ca43e24aaf876e))))))) (q (q (q (q (q (q (w 0x2f2e49887c29793 0x237c33b4bcd901e 0xedc20087be979f 0x258a5e8c3670f1a) (w 0x29f433b4bd38fd6 0x201449987c697ab 0x2f6653d87c697af 0x2be41c74bdb8d02)) (q (w 0x2f761a9837495f3 0xe3a5efc76b0d3d 0x194c2e54be186be 0x230449a88a497c7) (w 0x2f9e1b082e497cb 0x1a825f4c353073d 0xffc22b4beb848a 0x20025f6c1ff03f2))) (q (q (w 0xd8c07d48019006 0x1ac43b182d29007 0xe2a5f7c3db04b6 0xb941b0878d07f6) (w 0x1a725f8c2d30682 0x230447885a90ee2 0xbec1724bf3900a 0x294c1c7838d0892)) (q (w 0x49400a4bf586be 0x2fe61b2878c97ef 0x2fee4a288e50ced 0x234a5feca6b1261) (w 0x300643f8bff91ce 0xaa2587c125161d 0x18bc3c64c03848a 0x301e1b282e4980b)))) (q (q (q (w 0x1a02604c1170b55 0x1a8253dc7c314f6 0x277a605c2450dce 0x1aba606c9e7090e) (w 0x2f6433d4c0f8e66 0xc5c15d82989823 0x30563dd82e49827 0x174460bcc010745)) (q (w 0x194c60cc14d06a6 0x2f1e3398bc69837 0x2144455c8e71155 0x20b6406882c983b) (w 0x19942f24c1f8316 0x308e24385a89843 0x24da612c56b0d01 0x1f0c2d88c2795d2))) (q (q (w 0x1ac435987290902 0x30ae3b685aa9853 0x24dc4638c2d8f8e 0x21bc43988071016) (w 0x1fec3fc8000985f 0x2c164078b049863 0x1dd440388c30b55 0x30bc3e38377126e)) (q (w 0x16ac5608be29867 0x2e244604c358b1a 0x121c37385b1055a 0x30de3ba85aa9713) (w 0x30e643688c106f2 0xeda526ca4d0315 0x2f942784c3b8882 0x30fe37384f0987b))))) (q (q (q (q (w 0x1f1a620c1b503f5 0x1c40c44c438812 0x311e29a84aa988b 0x50c325858b1545) (w 0x230c0c4867b0b52 0x2014403882511c2 0x311a551c933126e 0x311e35887690072)) (q (w 0x149c624c59f1729 0x1c8439a873305ca 0x311e62386ae9897 0x3092626c077187d) (w 0x1ca4403876911c6 0x2a8c27887c3114e 0x12c423d80770dce 0x313e42f891a9547))) (q (q (w 0x1a043e1856b16f9 0x201440388e1126e 0x2722628c8c11186 0x1f0a629c9cf090e) (w 0x301c1db4c558a5e 0x312a62bc2370526 0x8dc1498c57075e 0x2f4262cc7210e6a)) (q (w 0x5425585190a36 0x2f4635786b10072 0x3f42d84c5998b2 0x31761af838a98b7) (w 0xd9462fc4010f19 0xa4c11b82e518ae 0x214e406885298c3 0x2fc2440c80d1101)))) (q (q (q (w 0xace11b82b3057a 0x295415ec3630029 0xa241724bf1871a 0x31963f589b898c7) (w 0x1fac4ef8c0b134d 0x31a63f589e698cf 0x231440488f518ce 0x202663281130b62)) (q (w 0x20243d485d918b1 0x1e4423d858b0ee2 0x1b3c366805b046e 0x169c26984cd0f9a) (w 0x174c5e84c59851a 0x2f4623d87a90bb2 0x31a2633c7eb134d 0x1dcc08983790d2a))) (q (q (w 0x1ca45e8880918ca 0x202c49b88730f86 0x16a446188c7100e 0x16c11b879118b2) (w 0x1eb43e686cf0d9a 0x1a5614685a7099a 0x3032404c4310fa5 0x174c6304c598fd6)) (q (w 0x1ea439082ff0bb2 0x120462c86af0d66 0x1b3c36687910d2a 0x6d40f14695899a) (w 0x31b63f589c498d7 0x3194583c113160d 0x24dc403886f18da 0x1acc394823d0f86)))))) (q (q (q (q (q (w 0x21d2437c7ad0d5e 0x2324583880d901a 0x44c61485b1047a 0x21bc24087ad18ca) (w 0x2f0416c486f98da 0x5240a2824b10eb 0xe7c1d18b07086a 0x203c405887710e6)) (q (w 0x30342d888bf118e 0x279c4c589db13d6 0x30cc208840b0fd6 0x9bc0898c6d06a6) (w 0x1a544378c650f5a 0x1a5626686cf0d9a 0x1a64628818109e1 0xe8c3e18b070576))) (q (q (w 0x24dc43989df07ce 0x202c3f58877114a 0x231c4078805100e 0x16c445f88c11186) (w 0x31941a9811304de 0x1b346368c590f5a 0xaee5e984b10da2 0x277c03b82451711)) (q (w 0xaec14683cb134e 0x2f4c1378c650226 0x2f4c34a84cd18d2 0xa9c1948c468577) (w 0xa4c1d480771896 0x1fac4ef83e7134e 0xad461c88051096 0x1e440898c29047a)))) (q (q (q (w 0x169c3d6826f046e 0x11ec34a82bb18ca 0x2f4c36786d10d9a 0x1f0a15dc4d3099a) (w 0x98462e46958e52 0xb429e84aa8d33 0x96c5f786b10d66 0xa641e28bd090df)) (q (w 0x14643c687bf05be 0x5425585a106c6 0x11ec35786b10072 0x2f825e0c05b046e) (w 0xc5c06d4bd1878a 0x1fac14c894f063a 0x3f4016803317a2 0x16c4255856b0aea))) (q (q (w 0x1204356853d09de 0x16c11b84b108f6 0x229403b829f0b4e 0x201c4618933100a) (w 0x1eb439487c3126e 0x18c40b682009873 0xc7418d8b770f7e 0x1f3411b829905be)) (q (w 0xf140b78c60988f 0x16841b1878d188e 0x1acc1308265002a 0x269a623c2370f22) (w 0x311c3f589df1872 0x16c23d872110de 0x169c5e986cf0d9a 0x2f02437c2bb099a))))) (q (q (q (q (w 0xe412d84ab0a36 0xaec43786af0d62 0x1b343c8847b0f9a 0x21be26685a70d9e) (w 0x27c25e0cbb70d01 0x311e3f18c398fd6 0xdda625c7e313e1 0x31be3b78c59985e)) (q (w 0x311a638c7e31385 0xaec623486f90de 0x216416c4c7386da 0x31d661385aa90b3) (w 0x1db43e14c778f86 0x31e645f89310b56 0x35452a8aa70029 0x82c5f68973129e))) (q (q (w 0x1da46288203040e 0x17542ec85d30566 0xa3414483db0f52 0x16c11b879108f6) (w 0x1f3436786d10d9a 0x24dc3e1872913da 0x3563d688c3100e 0x269a159c07709e1)) (q (w 0x1f1c20480d5189a 0x201440388a5126e 0x277c2d888c11186 0x12c43f589e7181a) (w 0x144a06ac7ad099a 0x106417245d59166 0x311c06a82ba9167 0x2a8a06ac86f17a6)))) (q (q (q (w 0xa641d1831702fa 0xe4c5e887a7138a 0x1dd420486a1047a 0x24cc2d487c70ee2) (w 0x201443b88c111e2 0x13c445188a5101e 0x12c44d386e700ee 0x3f402d826f046e)) (q (w 0x1fac4ef8c0d13ce 0x109420e82e490ef 0x23c61ed8bf11187 0x27b44b988770512) (w 0x11ec3d682bb0fd6 0x1b44366805b046e 0x3f443784d3099a 0xaee5e980d5021a))) (q (q (w 0xe4c1c682590579 0x27b44618972857b 0x2a9e3f18a449547 0x2a9c46187e31305) (w 0x1e141fd8af8954f 0x2a9c15e4af98e4e 0x8dc23d828907b6 0x1db43e34aa780b6)) (q (w 0x201446089330b52 0x16a43b6887697db 0x13c445288051182 0x26d424386e700ee) (w 0x2a9c3f18a111472 0x133436886cd0962 0x31c408680fd09a6 0x21bc63980d50576)))))))) (q (q (q (q (q (q (q (w 0x24d441240d597a6 0x298442542bb90da 0x21de01a838c90df 0xde24dac2fb0719) (w 0x24744544aa78226 0xdaa5f8c8291153 0x2bc18340f781ee 0x31ce1e28c5c98a3)) (q (w 0x253603b80731299 0x62c63dc3bb0d01 0x31fe1e28a5298fb 0x1f52640c20712e5) (w 0x29cc0c44c838ede 0x321e56e8824990b 0x1fce3fa87f30001 0x1fd640288c10b55))) (q (q (w 0x2fda460cb850531 0x230c639838d006a 0x21aa5c2c35f078a 0x24744274bf794d6) (w 0x19ea644c829109f 0x305c2e74c8b840e 0x44c61a8c46991b 0x32460a185d0991f)) (q (w 0x31fa649c80d154d 0x305264ac1430862 0x321c0c24c158e4e 0x4340a18c978b56) (w 0x260c63f8c99840e 0x27c44e18b850882 0x32644b94c9b948a 0x2e141e2835f15c6)))) (q (q (q (w 0x326c3f289ed1372 0x8dc3c883950526 0x1dbc621838c9933 0x16ac1d180fd06a2) (w 0x202c45f893110fe 0x173c46588d3101e 0x270c4ec83d7029a 0x11ec64c87e313e2)) (q (w 0x12c42c6805b04de 0x105c57689109017 0x1c6418a854d0e82 0x295c3e882f307da) (w 0x250c33b87c70f86 0x203c40388df1262 0x2f8c08688cb119e 0x202c3d68653186a))) (q (q (w 0x202e2c686b90962 0x24463dc86670fc1 0x2dec2588c8f1015 0x2e1206acbd301aa) (w 0xa62405c2370526 0x622478c23711e2 0x2a140008aed8292 0x209a3fcc7fb0ff2)) (q (w 0xd9420347fb9256 0x2e162c68c96950b 0x2f8a609c2371825 0xf2c4e54c8f8b1a) (w 0xaec1bc49cb93c6 0x1b40c54c998316 0x32761a983a29937 0x2f8c2e88c9514b9))))) (q (q (q (q (w 0x325632988cb127a 0x27144dc8c1b13c5 0x11ec2648a0c9837 0x1b3c366805b0f22) (w 0x327e30087a8941b 0xd8c2e1802d0029 0xbe41c782d30f16 0x328658982bd04a6)) (q (w 0x1e3412c859d0029 0x32845f38b13071e 0x147c29088f10c8e 0x17c430084db0a2a) (w 0xf6c15e87a915f2 0x1b343c8828d0512 0x8dc02d8b130d9e 0x19cc63388f188f6))) (q (q (w 0x2f9e3f187be95f3 0x16c23d84db0a3e 0x328e25486b29943 0x1674652c01516ea) (w 0xdfc1c38ca10f1a 0x1b3c36886cd0f22 0xc5c16f82db046e 0x11ec26d85550a2a)) (q (w 0xdfe02d82e1141a 0xe3c650c3631949 0x136c2aa85151626 0x9945ba4ca588f6) (w 0x1674653c01516eb 0x136c2aa85150f1a 0xdfc652838508f6 0xb6c1708317141a)))) (q (q (q (w 0x16c36686d10d9e 0xb7c5f38791046e 0x283423d84db0a3e 0x10aa1bfc05b05c2) (w 0x166459187a907ae 0x11ec1bf84d30be2 0x1b3402d82370f22 0xdfe17082df05b6)) (q (w 0x238c340856b16fd 0x32040c48827100e 0x17941eb80770286 0x2c8c5a787a91356) (w 0x1e4426985f10b32 0x3545e986d10d9a 0x11ec11b805b1626 0x283418b82db15f2))) (q (q (w 0xd8c653438585c2 0x3282413c38d0726 0x1ab43b449ab8702 0x9ac2ce85c10d5b) (w 0x26ac1c88b75002a 0x1b4436688270f4e 0x23c411b8b130d9e 0xdfc18b82db0ce6)) (q (w 0xe1426d85550a2a 0x16c1708a0d08f6 0xe1603b818886ff 0x325440788231572) (w 0x31fc0a189e313e2 0xfec1fa8c810fc2 0x157440582e50832 0x17c430084db0a42)))))) (q (q (q (q (q (w 0x2f443d4838d05f6 0xdfc14c83c506be 0x11ec58988f115f2 0x8dc33987910962) (w 0x2f4c36886cd00b6 0x81c5cf437f81aa 0x3541bf8b829017 0x209e087818a86ff)) (q (w 0xab2478c0d51705 0x11ba4d5c2450dce 0x2c8c4b94a0d8426 0x11ec3f58af993da) (w 0xd4c5b4805b046e 0x1e345d38b869627 0x27544e283e116be 0x16c11b847b1626))) (q (q (w 0x1ea43d685990be2 0x1e4426684d30be2 0xdfc5e986cf0d9a 0x6cc0f049d591e2) (w 0x136c3008b6a9627 0x2c8e02d823708f6 0x12c44ea87eb1835 0x27561bf8bd304de)) (q (w 0x1f1a5a7c0af01b9 0x24cc5afc3770ede 0x2eaa402c80510da 0x21b659184cd0be2) (w 0x312a591c7e313b1 0x2e424eac7eb13aa 0x2b2c33f4b6b8882 0x2fc40c44b758ba2)))) (q (q (q (w 0x2da43ba8ba496ff 0x1cd43574b878f5a 0x162c4f3848118c2 0x229c2e589ab09de) (w 0x203c40388cb109a 0x1e4433f88df11c6 0xa344d389ed04de 0x203e1a380dc900f)) (q (w 0x6cc17280150166 0x2abc059c1f90892 0x201c2ba894f0422 0x15542ae8a650286) (w 0x136c03b851f0ac2 0x11ec30087a71572 0x16c11b87910962 0x3545e986cf0d9a))) (q (q (w 0x269c4f6829311e2 0x27c432989d5051a 0x2b2c5f140d593c6 0x2a5c2ba858b0cfe) (w 0x80410881d3129e 0xeb41d589df1722 0x1ea42b084c90aba 0x2e1c4b980d510da)) (q (w 0x19cc3c884b108f6 0x2f4c366805b046e 0x194c4ea89ed11e2 0x3563f589e313e2) (w 0x8dc23d80b3178d 0x320410189ed00b6 0xb92059c20b129e 0x540da80ab101e))))) (q (q (q (q (w 0x2cc1d8816b03fa 0x21b42b085550aba 0x80c1058c81129e 0x16c11b847b01aa) (w 0x275414988f117a6 0x2ce3f187eb13da 0x1e3441287ab17ad 0xea408584130316)) (q (w 0x1ea457c80771902 0x17c42cc89df10da 0x269c05984cd09a6 0x1e4423d87eb13da) (w 0x1b3c366805b046e 0x275414688f117a6 0x35625485c48167 0x15743ed862b0ce1))) (q (q (w 0xb743ee87be83a7 0x1e0c3938c61076e 0x194c33d43a98f0a 0x1f6e499893511c2) (w 0x1e323eec0771355 0x3ea403c59d06ce 0x21b6093884d8366 0x2ce1bf80b318c9)) (q (w 0xdfe4e2828d134d 0x19ec07e8c1f11d1 0x24e44398b5e914f 0x24ce07c85a491e3) (w 0x27563c885fd0f51 0x1ea254bc5a50f19 0x18343d44aaf8c0a 0x2d7e49f884895f3)))) (q (q (q (w 0x1e325c3c1b703c1 0x6aa5d5c1c501f2 0x45c62c4bc7842e 0x22041d34be78826) (w 0x307e08b8c329837 0x2e440d983af152d 0xebe23d820f1606 0xebc4bd8413183d)) (q (w 0x136c28f85610752 0xf443d485fd0c1a 0x1b3402d847b0f22 0x169c05986730d9e) (w 0x1efc499878c983f 0x2e440fc83ff01ee 0x8644f1493388f6 0x136c28f85611266))) (q (q (w 0x8dc2fe860d144a 0xdb4339805b08f6 0x16840e24c598b4e 0x83c4f185e50b3e) (w 0xc7418d81ff0402 0xf941f1829905be 0x16c11b8c590f52 0x192c3298c1f18b3)) (q (w 0x2cc36786cd0f22 0x207c4b94c618f5a 0x1e341a880f717ce 0xc6c62c85db16ee) (w 0xf8c14c82df063a 0x8dc2fe87a907ca 0x278a2edc36d00b6 0x136c30687a907c6))))))) (q (q (q (q (q (q (w 0x11ec2ed8c590aba 0x8cc62745db80b6 0x153418a87770e82 0x1c64179840b06de) (w 0x1f1c33b87d114ae 0x237c4a189250f86 0x24fc49588e71262 0x30d446588cf11a6)) (q (w 0x233e3d6858d191e 0x15742fe860d09b5 0x176c1e88c1f0f52 0x1e4435c8c61119e) (w 0x1b3402d847b0962 0x176e3d680b30d9e 0x30441018b6b13c1 0xea41d789790826))) (q (q (w 0x136c28f855d0ac2 0x2abc3d485fd0c1a 0x16c23d879107a2 0x2cc33986cf0d9a) (w 0x24cc10c89e096d7 0x183426d851f0ac2 0x2abc3d48a1d0bfa 0x19cc02d847b046e)) (q (w 0x1efc5d54b7786da 0x2eac3188c049757 0x2eae07b820f0c63 0xc7418d820103fe) (w 0xf9414c82df05c2 0xdb402d823716ee 0x1ea41f189e096ef 0x8dc2fe8b81180b)))) (q (q (q (w 0x18345ab8c04983f 0x307c33884db0c52 0x19cc02d847b046e 0xf945574b578aba) (w 0xb8450e8299183f 0x8dc5b58b7716ae 0x1b3c366805b0f22 0x2d5e2ed87ad0166)) (q (w 0x18145b5c5990bc9 0x2e02512ca1d144a 0x8025bbc47b09a6 0xc6c5bb8b911756) (w 0xf9414c82df063a 0x8dc3028aaf07a2 0x1b3c366805b0f22 0x30125bbc0b30ce6))) (q (q (w 0x28945bb8a130bfa 0x176c5ab864b0ca6 0xdb405986cd0f22 0x284e1b58bc28bb7) (w 0x194c2e88bcd1195 0x278c0a187ad0962 0x136c2aa87690e52 0x289602d8c1308f6)) (q (w 0x289426985990319 0xa6416d82df14be 0xf441f283e31826 0x1e4411b8605155e) (w 0x1b3c366805b08f6 0xdb405986730da2 0x1efc54b418d8bb6 0x7f41b58631036e))))) (q (q (q (q (w 0xc7418d816302b2 0xf940c8829905be 0x6461b6823707a2 0x101620284030f19) (w 0x10140fe83fd18bd 0xff60ac85a51426 0xff2318c653119d 0x136c28f856102c2)) (q (w 0x1ea42fe860d0326 0x1e4411b818d0322 0x1b3c366805b08f6 0x6362ed836d0166) (w 0xdac1f282df0531 0x5840ac878d0f52 0x19c426d86290c1a 0x8dc2ef855d03a6))) (q (q (w 0x2be20c8c05b08f6 0x58c14c84db07ca 0x634170852102c2 0x1e4411b85db0322) (w 0x1b3c366805b08f6 0x6361b680b30ce6 0x27c20c8c5710ced 0x64e0c680b307c6)) (q (w 0x50c4c1820f1265 0x8dc1378c8d17ce 0x1634522836d0962 0x27641a98a211452) (w 0x239c47841d38ce6 0x104c6048117118e 0x5841d483af1306 0x28a42c686730d9e)))) (q (q (q (w 0x15742b081d31442 0x17f430684db0a3e 0x6340c98aaf0f52 0x1b3402d847b0f22) (w 0x109a0c6c0b30d9e 0xc74065419387f2 0xf9404d81ac83a7 0x104c4b942e18c1a)) (q (w 0x6363f1818c8753 0x31941d7c3dd0f51 0x1b343c885fd07fb 0x26e2290c18d0166) (w 0x2cc1f1c3dd07c6 0x63463245db831a 0xd7c4608c0c831b 0x120415e838d0d5e))) (q (q (w 0x1f0c2d484090e52 0x24fc49888bf0f8e 0x2f8c5d288cb0406 0x12c42c68c390f5a) (w 0x11ec02d82371542 0x22ca15ec3af0c1a 0xaf45bd45df883e 0x1b340c685db0d9e)) (q (w 0x63629080b30f22 0x63215ec2fb0855 0x176c5578b830fc6 0x2ce05987910d9a) (w 0x63621482dd085d 0x1ac2214cad506ed 0xeba217c6b30a7a 0x307427845218c16)))))) (q (q (q (q (q (w 0x176e03b8487055e 0x28d2314c5550d0d 0x16a2366c0b30fd2 0x1702367c7cb184e) (w 0x83c17048b38b32 0x1b363f186cc9183 0x45c54d8c270f8d 0x17c43d448c78826)) (q (w 0x233e644818a9197 0x37a499c70f0f51 0x24ac4a149838182 0x28865778a569427) (w 0x1e44378868f0db1 0x28a605781e6944b 0x23ca51acbe509e9 0x297e3e28a4596da))) (q (q (w 0x31ca155c8530555 0x179a43bc35f10ee 0x2a5e3d0816f0b42 0x60a550c16f1401) (w 0x2b042d54aef8286 0x1c44a94b5794b2 0x108c172495380ee 0x1c243d4441b8836)) (q (w 0x2dde63a87c696db 0xe2a5c0c14315c5 0x2eae16e836104d6 0x2f0e02c805b0771) (w 0x317407580351401 0x2c2a5e6c35f071a 0x1b22602c73d0e7e 0x29b42784c1d8ee2)))) (q (q (q (w 0x313e34786d494db 0x12dc54d8ac10b9d 0xac1c74c598b1a 0x1f22630c131035a) (w 0x24ac4794c75984e 0x1f24522869e91e7 0x23da3e4c72d0482 0x2cc434e4c9591ce)) (q (w 0x284e50988fe9663 0x240249ecabf1279 0x10543e44901923a 0x23ee5af88fa8f93) (w 0x295a55fc0911719 0x297c3524b5f8862 0x23d648e88f49943 0x24760d58029034d))) (q (q (w 0x32963c886f10f51 0xe3c1c683f50579 0x9bc25886d8857b 0x32a614983b4994f) (w 0x101a655c4b10d91 0x110c1da4cad836a 0x17b45b54caf8f36 0xa401583929963)) (q (w 0x32d60da81e09967 0x16aa593c319164d 0x14436c4cb781fa 0x32ee09a85c09973) (w 0x1f0a65ec4691305 0x1e241c54cbf984e 0x330e3c4838e9983 0x2ea662c5991975))))) (q (q (q (q (w 0x20040004cc78a8a 0x332632d85e29003 0x1a3c377879d0db1 0x333603a84f49997) (w 0x112a667c0bd01bd 0xb7c215444b88a2 0x334e132838e99a3 0xee266ac31f0769)) (q (w 0x335e1af8a530636 0x32a266cc68b0d8d 0x1e7c5294cdb8f3e 0x337e268850c99bb) (w 0x1e324dac9b5071d 0xc740ff4ce187f6 0x294a671c44f0766 0x1a2c3644ce58896))) (q (q (w 0x335c5fa4ce7896e 0x33963cd8ce497eb 0x110e221879b14a5 0x1432469ca2111a5) (w 0x20aa510c5870df2 0x14c06b4c95992a 0xc0a04ce9809e 0x15c1da4ceb8016)) (q (w 0x23fe49588fe99db 0x33be39984990d5d 0x33c616d82df0859 0x2d5a679c68f0da5) (w 0xb42e04b578b1a 0x33de0b081a699eb 0x288267cc7ad0fa5 0x159c5444a2189a2)))) (q (q (q (w 0x74e02981d29513 0x1efa1b5c23906d5 0x1c8c3a947bf8e4e 0x137e23d84de8e47) (w 0x1a4226ec47b09b9 0x11ec26d469188fe 0x169623e85a489b7 0x12aa257c479095d)) (q (w 0x11e425644ab88f2 0x17a62fa85e8895b 0xa7214cc2370531 0x8dc14d429d846e) (w 0x1c8639087388537 0x99a135c23504d5 0x8d41364267846a 0x9a611a826884db))) (q (q (w 0x3da39cc79518fd 0x1e4c46540f78806 0x110e1df84428807 0x2c9a3a9c5f31989) (w 0x1c6439848cb846a 0xa0e11782828e63 0xd72117c22f0501 0x11c424a42318462)) (q (w 0xd7623884928503 0x1312249c4730981 0x11cc261449588e6 0x936116824c8983) (w 0x1242261c71b0e85 0x1c6c3a0449188e2 0x1a3638e868c898b 0x942127c22d049d))))))))) (q (q (q (q (q (q (q (q (w 0xf4c5a94251845a 0x1d0e4c68aa28e83 0x339a43bc3c510ed 0x1e7c62b4aa38dc2) (w 0x2d4e0a68b80964f 0x2e9a5c0c2e31755 0x1b9c2ed4ba78a46 0x2eae38d8c048bb7)) (q (w 0x2116c22d150d 0x1fdc00047ff8ffe 0x63fe80008fef 0xb623fec85505b1) (w 0x216c16c485590ae 0x8c6434823085b3 0x144a42bc8af0a25 0x22d4289485b9162))) (q (q (w 0x144e45b851290d3 0x187a457c8d70c3d 0x236c30f48b191b2 0x22d6475868c8c3f) (w 0x1dda346c8ed0d19 0x248c3bb48b79242 0x2366493877691af 0x22ba3bbc9250eed)) (q (w 0x24d445848af927e 0x22de49a88b69163 0x20aa46bc92b11ad 0x239c30f482b91ce) (w 0x20d644888348c3f 0x215a3fec92d0ff9 0x24bc3fb4857925a 0x215649788548fef)))) (q (q (q (w 0x204a42dc92f10b5 0x24a440d48139252 0x210649488409037 0x2252422c9291089) (w 0x24a444e48919252 0x22764948906912b 0x245ac9291169 0x245c16c4001922e)) (q (w 0x20ee46e883a85b3 0x227a44bc8dd112d 0x237445e489f91ba 0x1ffe46e87fe917b) (w 0x2232434c8dd10d1 0x223c442488d911e 0x20f6447883c910b 0x52433c88f10cd))) (q (q (w 0x11f400a451d8a3a 0x11e623c801488fb 0x5223dc47b0029 0x145c00a447f88fe) (w 0x148e29180148a2f 0x52447c9a90029 0x27cc00a48db93f6 0x239e4fa801491bb)) (q (w 0x52475c9dd0029 0x27dc00a48ed9406 0x245e4e38014920f 0x52490c9fd0029) (w 0x254400a492393f2 0x564ba8014924b 0x149a009c0130a4d 0x242934927931e))))) (q (q (q (q (w 0x3e00785268013 0x1a42293c99d124d 0x8e407b46918476 0x11fe11d847e81ef) (w 0x22d2346c2330d19 0x261444742338466 0x22d64cc88da911f 0x239a46dc99111b9)) (q (w 0x263447548dd9326 0x23ae4d188ec91cf 0x245a476c995120d 0x266c49049079312) (w 0x24864cb8922922f 0x52491c94b1249 0x2c9c1d9401592e2 0x249e3bc8ba6924b))) (q (q (w 0x239a494c70b17dd 0x2882495c16502b6 0x1274287492d810a 0x24d62c3892f8e0a) (w 0xe3c4da802b04d5 0x3c0098a00927f 0x28024a5ca430012 0x1b620adc16502b6)) (q (w 0x25d614689518f3e 0x26164a388810741 0x1eec4da842b0719 0x12042e049898f0a) (w 0xbb42978b0a931f 0x265e34f86a10e32 0x17442ca84b91861 0x9641c749998b9a)))) (q (q (q (w 0xe2a4cec35f1337 0x2e041b089a9806a 0x27764498490938f 0x27ce2c8858f177d) (w 0x2cd24fac10d0b61 0x321c2d849f7821a 0x4344fdc18b13f3 0x280e5e084f493fb)) (q (w 0x1dc41c9823d0d41 0x28862d885a901fa 0x30ca543cadd14c2 0x9e443a4b2798de) (w 0x271c1c64b8184e6 0xcdc17249c786c2 0x5146184ba78686 0x2f06218846e977f))) (q (q (w 0x61a5a4c64f1691 0xe925f7c2af073a 0x62a151c1870546 0x9dc66c4c058212) (w 0x6241ce82ae9867 0x31be1ac887498af 0x91c13a810310e9 0xac41578bef0482)) (q (w 0x16840b680fa97df 0x4940d9836318ff 0x290c5d38958990f 0x20b462b4cc59342) (w 0x44104c5790a6 0x27cc2d4415782ae 0x91c34d827519cf 0x200267dc2b1055e)))))) (q (q (q (q (q (w 0x4440818cfd8292 0x61267fc18b0312 0x2002680c1450206 0x33fc681c06b00c6) (w 0x2b3433d4cff9a02 0x341e3278b491a0b 0x20041ac81450741 0x90413a827110be)) (q (w 0x342615882af048e 0x342e0a2835b0741 0x340e6858d031a11 0xd7c1df81751875) (w 0x19ea61dc9d70f42 0x111c4ec4d098c9e 0xefc62e44478882 0x2a9452e85aa93b3))) (q (q (w 0x19ec47088df15ba 0x343e06180dc9a1b 0x25ca40ec0011039 0x239a688c94f0422) (w 0x3fc0c24d13827a 0x9dc3644d15828a 0x346609d85be9a2f 0x16fa334c4c70cd1)) (q (w 0x19944a54d1b827a 0x3fc3ff4d1d8cd6 0x3c00988e69a3f 0x1dbc1cf4d218012) (w 0x1dc24384f49a47 0x349e13a83a29a4b 0xe84088827518dd 0xa8e68582a3074a)))) (q (q (q (w 0x31be055808d01c1 0x11ba694c081199d 0x15ec0704d2b877e 0x34b6055808d0012) (w 0xeda697c0af01ad 0x11046954d31877e 0x2efe0a48bbe9a57 0x33f257ac17315e9)) (q (w 0x62c68a81890212 0x34ce552882299fb 0x1ff469ac883082d 0x4440818c309a6f) (w 0xe8c2d5885904ea 0x34e63b7876d0f62 0x34e43e383ed1a6d 0xb6444442a38546))) (q (q (w 0x12b216cc3ed0872 0x79c2e1853f0066 0x1c7c3e144398276 0x2cde0b98b369113) (w 0x1f1a69bc66b0bc5 0x34ee2068d398f62 0x34f66378d291401 0x1a7269fc6391295)) (q (w 0x28043458129131e 0x2aac26684cf147a 0x19044a5498f8b32 0x5b40b98a009a83) (w 0x2a860bb8aa09a87 0x3516186830f0fa5 0x351e23a84710b51 0x3526186830f0fad))))) (q (q (q (q (w 0x35126a5c23d0559 0x348e186830b1a46 0x218619787fd10c1 0x35362bb88571171) (w 0x353e3ce84cd0bc1 0x8c24888011131 0xefc1c6489988e2 0x17bc2f24d5186be)) (q (w 0xc2c1d24d538b32 0xa8e1518d55861a 0xab4431830b065d 0x16c4247869b0fee) (w 0x6040be81450292 0xa8e6a382ed0546 0xe7a34dc2470559 0x1c644444d57861a))) (q (q (w 0x1cac2468bf29113 0x47640e811c9ab3 0x336240ec0470d91 0x62a6adc30f0616) (w 0x27ca6aec06b0222 0x351c2d585b1091a 0x153c2a986c49a8f 0x2076022881c8aa7)) (q (w 0xef26afc68b0d39 0x1fda6b0c7a102ea 0x1f426b1c149028a 0xe8a6b2c71f0e36) (w 0xcbc1ac88631ac6 0x13343694d6390c2 0x35a6345881c9acf 0x13ca6b5c5990b85)))) (q (q (q (w 0x15343e84d6d80ee 0x1f126b7c6550cfe 0x34c26b8c72d05d6 0x15b42794d3186be) (w 0x35d6072811c9ae7 0x62a6bbc03908f1 0x15d427a4d7980ee 0x2f7e5ef8d709af7)) (q (w 0xab2576c06315d9 0x17bc5734d7d8042 0xa841d14d7f8b32 0x360e41581849b03) (w 0x27826c2c7a11a61 0x32241584d139a26 0x8746674d878316 0x36263b58d6e999f))) (q (q (w 0x35da6c5c4310fa9 0x27b46904d77846a 0x245648a84c49a43 0x1a726c6c6550fa9) (w 0x191a6c7c7190e3a 0x12ba6c8c5c10a76 0x75c06e4d9398de 0x3c335857d03f2)) (q (w 0x3726cac173017a 0x15a26cbc0c30afa 0x30c2be874709a6 0x4c23d45698cd6) (w 0x21a448687309b33 0x367648d84c49b37 0x19ec6cfc3bb0311 0x17842f3864b0286))))))) (q (q (q (q (q (q (w 0x1b526d0c5990bde 0x105a6d1c7490526 0x2edc27a4da58866 0x34f26d3c67f176f) (w 0x36ae6438da98422 0x7726d6c4091409 0x1a6c6184daf826e 0x144a34dc39d10b2)) (q (w 0x1f343f84db18e56 0x133c0bb85e68fe3 0x125c2834db38f42 0x198c026894b0afe) (w 0x1e6433485e10bce 0x1a026dac4cf0b32 0x9e43644bb99772 0x12c461e85a89b6f))) (q (q (w 0x121c2f285e30b16 0x30f65078a1f0c2a 0x1fe26dcc26f0559 0x220441685d51a16) (w 0x280c474848b090a 0x1fe603b86e70d02 0x36ee6a18d1d0bc5 0x108411386410871)) (q (w 0xbb41748bde9b7b 0x36fe53c8a6117bf 0x27bc6e0c7e7148d 0x144c6df885e9b87) (w 0x12144708433086a 0x1b9c50186810ff2 0x348c1974dc580ee 0x228c4408dbf154a)))) (q (q (q (w 0x13c2691c8ad114a 0x35541974dc78916 0x20944118dbf14e2 0x21bc1564dc98312) (w 0x21be34582770d42 0x91c24584f1092a 0x37240a281491862 0x144c44a88671a46)) (q (w 0x37142ba85710baa 0x23a2433c0770dce 0x1b9c34087f918ae 0x10d442f47f980ee) (w 0x1f0c681872d0866 0x20a453c8a71109e 0x315e3d688251046 0x5c50086391b29))) (q (q (w 0x10846438dbd0872 0x287c4c08d750b32 0x62c0c48cff19fa 0xd3c10e8c5715da) (w 0x15d42b889590a26 0x193c61d88670ff2 0x29044cf836d0caa 0x27bc51389ff1486)) (q (w 0x283c03b8a370dce 0x4ec6a847f99b86 0x8f46dc48678842 0x3f40a183930772) (w 0x20b4429818b0312 0x19ec60888e90812 0x33f63d0835f077e 0x1cb418a84330d35))))) (q (q (q (q (w 0x1f0c3e88a57028a 0x29e45528aed0312 0x238446f882d10a6 0x33f44eb867b11d2) (w 0x29044cf87ad0ff2 0x1b9c4f78a2713fe 0x370c5078077146e 0x1fe647d82ac8d37)) (q (w 0xe9267ec2770559 0x1cac65f4c85990a 0x200450f85131a8e 0x50c0a2817f1aa6) (w 0x340e4ff8a41133e 0x34543e188011b61 0x23a4470882d14f2 0x1a943b98d809a2b))) (q (q (w 0x24dc44088f30d3a 0x14b429587c31276 0x340c68a86811a9a 0x27fc520899f0f5a) (w 0x1c4031806b09c2 0x1f0c522869c8d4b 0x14b43458a458a56 0x1e743408a3d1a9a)) (q (w 0x29044cf86a51a2a 0x18c03584e113fe 0x1a8a352c7ad00e2 0x1b6449b868911e6) (w 0x14ac3e1879d099a 0xa946a6852d147a 0x1a9434086df0dc6 0x30414c87ad1a2a)))) (q (q (q (w 0x36ac06f8981017a 0x25641a78589043a 0x17c035806300e2 0x27fc520899f053e) (w 0xa961ca84e1146e 0x62c57681091a29 0x3682351c8e9105a 0x287c47985ef131e)) (q (w 0x14ac3e189fd126e 0x1a8c3408d4d0a5a 0x3342c48dab1302 0x13844ff8a41133e) (w 0x144c67f8a1e8d47 0x1f0c0a1872b1aa6 0x23844168a790312 0x27fc520899f11d2))) (q (q (w 0x123c08889fa8d4b 0x5246a98c31143e 0x27fc4cf8143028a 0x10cc1ac83a0931f) (w 0x29c46df8d5510ba 0x624412882318ae 0x17542898869131e 0x340e4ff8a41133e)) (q (w 0x15cc4ac834f0d45 0x1eb435286811a06 0x29163958a448d47 0x124c12387f90d91) (w 0x1a2c0a281491002 0x10cc42e47f984ee 0x29c46df8d55074a 0x624412882318ae)))))) (q (q (q (q (q (w 0x144c43488950ff2 0x29ea62bc2770baa 0x1a2c62b872b148a 0x1eb4351879d147a) (w 0x289c4ff8a41133e 0x1f3c61946a389c2 0x208c5388b45074a 0x1fe21d2c2770312)) (q (w 0x1fe62ea8513112a 0x193c32a864b0d45 0x1a8e6e08a271876 0x105c3ba84330741) (w 0x1cb434b89fd0b52 0x29e453887c70f86 0x33fc412882315ba 0x215c289898f1106))) (q (q (w 0x27fc520899f0baa 0x1e746d08a1f0f5a 0x105e3718a3d099a 0x25644c0834f1b55) (w 0x105c246857313fa 0x1a9450f86810ad6 0x1e741b687ad1b42 0x1a8c3718a3d099a)) (q (w 0x370432a864f054a 0x289c51b864b1876 0x1b22152c69b13de 0x1a2c3718c330aa2) (w 0x16646a7441784ee 0x10d442e46a38bde 0x1ffc39684330d4b 0x2a9468087c30faa)))) (q (q (q (w 0x238446f882d14f2 0x267c3d6867b11d2 0x124a441c9ff1482 0x33fc20b86c91142) (w 0x23a446f882d168a 0x36a4c7c2770d16 0x220a0f4c0e103d2 0x23a44168aed1aba)) (q (w 0x20b457648838cf6 0x315e474898f14f7 0x1432441c883143d 0x2172680c6f9099a) (w 0x1cfc2498433113e 0x105c36487d50e5a 0x2d1455287c31866 0x238446f87ad14f2))) (q (q (w 0x1384520899f0cf6 0x179a249c2770d16 0x16642f78aab1a86 0x252a681c4cd0f3a) (w 0x220a68ac5790afe 0x29ec47448839a06 0x28f4371867b0926 0xa9461d8a371106)) (q (w 0x370c51389ef0d36 0x10e46de8d3e854b 0x33ea249c4210b32 0x2b746ac8bf30546) (w 0x2ac06e42a394f2 0x3654061857d0a3a 0x10e42498dbd0c72 0x108452189a10b32))))) (q (q (q (q (w 0x37221cc34f190e 0x189c0f686430a6e 0x4dc05581dd03ce 0x28dc3398c3d1a86) (w 0xd3c3ce81ed8842 0x2d1465544938872 0x16c46a188bf0bc6 0x1dfc1c880fd026e)) (q (w 0x19cc30a842103da 0x1a2c5078a1f090e 0x9dc437823d146e 0x1b9c1a78493147a) (w 0x283c21c8a1f090e 0x36bc05141ed946e 0x37407080bd03e2 0x7b468e80b10b0a))) (q (q (w 0xa7c0bd8a0f00ee 0x34f20f6c34f0842 0x321c1a781ed0b12 0x26044f78c3b12b2) (w 0xa9410182070416 0xfec43b41ed944e 0x5bc493847b0f7e 0x17942f0878d02ee)) (q (w 0x1e4c2cc85f10fc6 0xfec4e342a586be 0x1e3431587bf0873 0x100c3f186f70d22) (w 0x12b2249c7930b32 0x1a6e2df85c10a76 0x1f0a437c0050252 0x220e2d486978d2e)))) (q (q (q (w 0x342a493cd0514ad 0x144c6188cff14e6 0x1dc4ef49c78baa 0x1bdc34882a494e7) (w 0xd7c1e284030926 0x29ec39282a494f7 0x29ee64a818a854b 0xab261ec7490db5)) (q (w 0x3f411e818b1912 0x170424084f0992b 0x11ec414813d1152 0x50c0b984b10312) (w 0x17c443785e50bc2 0x2f42655c7930b32 0x20a409b884f1a96 0x5bc137818911ce))) (q (q (w 0x294c1da814302ee 0x33ee1e2835f0f26 0x2fd462e826f1929 0x113c0ba87430772) (w 0x30344fe897319f6 0xa941af83c513c2 0x26344f689c50dce 0x277c3c9829f13ce)) (q (w 0x1e32152c1ed14e6 0x166424987270e4a 0x27841e2835f0f26 0x3f44fd4493853e) (w 0x27b4606817517ea 0x1e4c1e28493131a 0x1c9e45385c08927 0x12b2453c00f1aed)))))))) (q (q (q (q (q (q (q (w 0x170429d8c958012 0x124c4e24cfb8b7e 0xa9653981ed054a 0x2412249c6e71955) (w 0x193c4344cab9102 0x239433d4cff8caa 0x341668287d49a07 0x34f632a864f0ba9)) (q (w 0x26344ef849313c1 0x124e53981ed13ce 0x281e3a38a070db5 0x271a582cb051091) (w 0x27ec2b685710222 0x28e24e3cd071406 0x6bc4574a398fc6 0x20bc2898d3d117e))) (q (q (w 0x44008c310b52 0x358c15741af93e6 0x2fcc538884f0e5a 0x2bb441288231052) (w 0x15c40818111035e 0x280c4fd85750ada 0x10cc4fe86e70f5a 0x27ac4ed898b086a)) (q (w 0x32140a489c6835f 0x262c3f189f1035e 0x279c37389eb13b6 0x215412086a0835f) (w 0x125436c889b0d12 0x3494278856d0962 0x20944148a611152 0x1b9c219839d0312)))) (q (q (q (w 0x9d4138827704de 0x1bdc3f189f1138e 0x6bc13b827513d2 0x27ac4ef8c0d0dce) (w 0x124c4f3898b13b6 0xa9453981ed0f26 0x16642f88726835f 0x22a42588c3e873b)) (q (w 0x62c0b988290bce 0x16642f885be8927 0x3f42498d128e4f 0x1204332866b19f6) (w 0x27b43258793073a 0x17c443789df13ce 0x29cc0f689e10b32 0x2bb4673439d835e))) (q (q (w 0x2384088882d15ba 0x15c433d89fb11d2 0x262c3258da70ada 0x3482249c9eb13b6) (w 0x124a457c6650cd6 0x279c4ef8c0d0dce 0x29cc15281af073a 0xa960ba8ada835f)) (q (w 0x1f821cecc890311 0x15cc34044938abe 0x5243fc898f138f 0x19ec32a864f074a) (w 0xce417243a598ae 0x8d41c547f9868a 0x1fac0d7498f8472 0xeec33f41af83da))))) (q (q (q (q (w 0x155406c4a038316 0x1784055802d0186 0x18e445784ad1a42 0x4ec2e087270a76) (w 0x29ce3c985990be2 0x220441688530545 0x195427a88ad114a 0x1b9c10582070cea)) (q (w 0x2edc33b42a380ee 0x176c6918c4c976f 0x216c13a84b110c6 0x162c2c789f30bc2) (w 0x1b9c2d885a90222 0x1cb44308bee8bb7 0x1f543e18433086a 0x20b44298aa5126e))) (q (q (w 0x176c46488bf15d2 0xa8c5db856d0ae2 0xdb41e287a7138a 0x276c4c5820b0f26) (w 0x1eb403b86e713d6 0x2a1a2edc7e313e2 0x22940ba8cd70e86 0x19d415184f5138a)) (q (w 0x276c4c5820706da 0xa8e03b86e713d6 0x3f462e823d1711 0xee45fa874304de) (w 0x26341af817519ae 0xbac6504b8993da 0x2fbc43082410e5a 0x25043ea8433086a)))) (q (q (q (w 0x2fbe3d688251096 0x30fe543840917d9 0xa8c5c489c517de 0x276c4c5820b040e) (w 0xa8e03b86e713d6 0x9d44428da51779 0x1dd42c789f30a26 0x16c42d4872d0222)) (q (w 0x2b745f68bf30ada 0x22bc5f78bb70a52 0xf142ed89c50c96 0x1f8c4f887ad0546) (w 0x82c103879306da 0x1b9c4f589db1316 0x29cc4f08c0d00ee 0x32044f389df129e))) (q (q (w 0x52151c20b0406 0x5cc2edc13b027a 0x29ce2108392910b 0x6bc0f687eb0545) (w 0x25c4210898e835f 0x131c2678d988547 0x2e26094847a92e3 0x143a5f7c5991555)) (q (w 0x1f0a5f9c5810936 0x6dc0ee4c578f5e 0x131c33585e09913 0x18b424b89709943) (w 0x3ec2e08d530bce 0x16641b1812902da 0xd841c84ce797de 0x2c94257850a99f7)))))) (q (q (q (q (q (w 0x7b41e289c49a27 0x125c29384789a47 0x19940b688850b82 0x32845f785e10bce) (w 0x4a42ed48858b32 0x11ec31c85268bb7 0x25fc6734015802a 0x524bfc011190e)) (q (w 0x176c2e08727092e 0x16646508bef110a 0x563c985f912fe 0x1e4c2f3816d11cd) (w 0x18b428d86468bb7 0x3ec67387271aa6 0x441b1812902da 0x71c5f7867311ce))) (q (q (w 0x17e42cc8b37002a 0x23428640158f26 0xc7c14c451b8b12 0x253a316c6d90da6) (w 0xb92442c8e70a36 0xd1c01c874319f6 0x364070850f0182 0x162404681370156)) (q (w 0x27b44a789731a22 0x339e473897f800e 0x339e6738c8712e5 0x339a5f9c08d17e5) (w 0x1432673c7a50bf2 0x253c67dc0810b12 0x176a692c5f9099e 0x17e444280050b42)))) (q (q (q (w 0x255c00945db9a4a 0x120428785890afe 0x2b740c585b100be 0x19ec47488e1105a) (w 0x5b42f2864b0cca 0x167c69048858b42 0x19ec0a1864b0bca 0x2b7441688e1030a)) (q (w 0x143c24085b11192 0x253c2c4808d17e6 0x2784086888511ce 0x17e43c985db098e) (w 0x2b7c2d845db9a4a 0x34942ed8ce6910b 0x7b43d281af002a 0x1a4639286908bb7))) (q (q (w 0x1412392c09d1a25 0x14124abc50d005a 0x167c2f04ce7895e 0x15e42bf88af1a42) (w 0xa7c0bd872512ae 0x1b8c1d24725819a 0x27ac4f889e113d2 0xe964f3898b13b6)) (q (w 0x344c3c3804f0db2 0x13843928003166e 0x13341d2472580e2 0x13843c987e30e4a) (w 0x5469180710bf2 0x7b40d787a50bb6 0xe9609485c0802b 0x176e33d8adf0b55))))) (q (q (q (q (w 0x24ca392c9a90719 0x6bc2fc8793002a 0x18943df401583da 0x26a62d0847c8f4b) (w 0x1f42691c4091821 0x34fe33d8d25959a 0x526a5c7ad0fa1 0x239a00ac1ed0fd6)) (q (w 0x321c4a7851b19f6 0x133c4bf847a8a37 0x321c4c685f90a36 0x82c1038c810e1e) (w 0x7b40d780150fd6 0x6be05881e6802b 0xcec28dc0c101b9 0x32a62278ca892ff))) (q (q (w 0x353e09d88c30719 0x35a00ac01513c5 0x1fac00a4d53817a 0x1cc6bd401583da) (w 0x355608685aa83db 0x3566242872b0d39 0x19fa6b1c4b10bc1 0x225c48645538aa6)) (q (w 0x16a26bdc73106ba 0x1a743b688f7167e 0x1a76295872b148a 0x2b74395848d14b5) (w 0x9fc1d14a4594f2 0x21643ff8bbf14b7 0x15243624d8190ba 0x239a2a6c5530a9a)))) (q (q (q (w 0x37c07080bd0156 0x1fc04588e68aa7 0x130e48984c29b33 0x368606f802701b9) (w 0x17826d2c2850769 0x29e46164da78cc6 0x4442d84dab95ba 0x1cec3634daf891e)) (q (w 0x1f1c3d5876b0fc2 0x1b3636686d49b63 0x36e63c787cd0da6 0x191632485190c89) (w 0x19263fe89090e61 0x36f610585750cfd 0x37406f80270175 0x7e419080ca804f))) (q (q (w 0x157426f432183f6 0x24409881ac9b7f 0x37260b481a69b8b 0x32e26e5c05109b9) (w 0x1ccc35b4cb9809e 0xee402781a89b9b 0x19ec56585cc9b9f 0x1eb45eb89409ba3)) (q (w 0x30425ebc41314ae 0x2b7460484130eda 0x7da6e9c67b11c2 0x1bdc3d44dd58182) (w 0x5a45a585e69baf 0x3766042847c9697 0x179c2f2855d09b9 0x37763c985a11bb7))))))) (q (q (q (q (q (q (w 0x85c6efc15f0355 0x1340d64de180fa 0x1db46e84de3834e 0x69a6f3cc111bcb) (w 0x224c1ae4de982c6 0x26d4135435d8fe6 0x30745244deb871e 0x1cd413086b0983b)) (q (w 0x1b4c05986d49bdb 0x29245608c229bdf 0x37c634786b09583 0x37ce09580890345) (w 0x37d6378868f0d5d 0x179a66ac32319a9 0x33b439c4df78b32 0x27d2676c35f0f2a))) (q (q (w 0x12dc2e84df9890e 0x37f602b829a9bf7 0x1e44378868f1bdd 0x51c0a588009bff) (w 0x38062ea85131332 0x380e2e88ad30d89 0x1412702cad30d91 0x1ea2703c5f9099a)) (q (w 0x382e3848e098bf2 0x2cca706cc250a11 0x2e9c2374e0f890e 0x12742de4e11843a) (w 0x17b458e4e138bfe 0x385e45184f29c2b 0x1a62509ca130fa5 0x4dc6694699884a)))) (q (q (q (w 0x386e0bb8df69c33 0x374270ec4870b61 0x16aa70fc64d0b26 0x5342e74e218c32) (w 0x3896347878c9c47 0x21ca713c35306ed 0x38a61bb8d839b06 0x38ae2de80370b7d)) (q (w 0x38b628787610d6d 0x6124fec20713f9 0x2b742d449f993f2 0x38c610386809c5f) (w 0xe4c1c683631aed 0x38d608581849c67 0x7fa595cb2b06ed 0x127c2e24325864a))) (q (q (w 0x20540544e378272 0x38ee26486d29c73 0x38f61ec825b0725 0x2a7e2cc85f3153d) (w 0x359a314c65f0c51 0x1e742f34d678f3a 0x390617f82669c7f 0x6b2721c219034d)) (q (w 0x26c0d44e458432 0x2b9e3ce8ae69c8f 0x142a724c49d0b81 0x255c6734e4b899a) (w 0x39363838ca299cf 0x23e258ac3e51629 0x15742f34e4f901a 0x17c42f24e518bca))))) (q (q (q (q (w 0x80c0f34e538f26 0x2de610b8b789cab 0xe3272bc3dd0719 0x22dc43c4e5987ae) (w 0x85c04a81a29cb7 0x16fc29d85c09cbb 0x39861a682d09cbf 0x2c926c8cd910b7d)) (q (w 0x22da731c4cd0dfa 0x1642f24e6586a6 0x13542f14e678bc2 0x17c473344d582e6) (w 0x276a734c7930b32 0x167c0074e6b8fd6 0x2c942f385e30aae 0x15c3c985f90a1a))) (q (q (w 0x5cc2f54e6d809e 0x39c625586b29cdf 0x622739c7451b71 0x183458a4e7580e6) (w 0x20c1ef82d0962b 0x39e6559846e9cef 0x12bc73dc5790a1d 0x39fe268850a9cfb)) (q (w 0x2bd2063c0c703fd 0xa3c6654e818cc2 0x57c0d14e8389b2 0x4d424e85c49d0b) (w 0xd8c2d080fa9d0f 0x16fa744c15d0242 0x16747244e8b8b3a 0x3a3e34786b29d1b)))) (q (q (q (w 0x3a463ce84cd0db5 0x2b9a749c6ff0f51 0x39b436c4e958b42 0x1bf426687930c5a) (w 0x24fa74bc68f1cdb 0x16e41c74e998136 0x3a7605880e09d37 0x39ac4ff4e9f8b0a)) (q (w 0x3a8626e85e09cd7 0x2c72743c6031d0d 0x308258ec1350be6 0xf443d44c218b3e) (w 0x3a962cf85e49d47 0x39063598e410d5d 0x48c7464ea78f0e 0x3aa604281aa9d1b))) (q (q (w 0x5946e74eab82ca 0x3ab639a86b69b9f 0x1aba757c7a10779 0xa341dc4eb18eaa) (w 0x3ad609a838e9d67 0x3ade01680370351 0x1e8402780511695 0x1e541e88aae9697)) (q (w 0x2dae3d08b6a9d73 0x18343ca87091d45 0x3af63aa86b09d77 0x3afe12d8121071d) (w 0xa0a74cce990351 0xbf41334845908a 0x3b0e39a86b09d83 0x1aca762c3c10719)))))) (q (q (q (q (q (w 0x2342834ec78b72 0x3b2e54a83a29d93 0x3c004801311b9 0x13644d448dd943a) (w 0x28763ce85e30bca 0x1e8438185fd1d45 0x96c1b0838a9d9b 0x2bf61988afc9d9f)) (q (w 0x3b46144833505a1 0x1b4a57cc79115f1 0x1e746bf4ed38f2e 0x2fe63cf8bf89aff) (w 0x3b5621984351615 0x99a76bc7ad14fd 0x1abc17d8ed98072 0xb4c18b82ce9db7))) (q (q (w 0x3b7e3d68d3e9dbb 0x3b8608381191001 0x3b8e2ce81291005 0x29c40a68a950741) (w 0xe0c1b54ee594d6 0x5841d9438381de 0xd401482c89dcf 0x1e642cf8da69dd3)) (q (w 0x2c860af8b208f33 0x369e3d684130f8d 0x1f1a775c85f1b39 0x15942f54eed8822) (w 0x183a777c0cb09a6 0x3bc60d181a7012e 0x93a579c63b15e5 0x1ffc42081511a4e)))) (q (q (q (w 0x1302779c85d10b2 0x2b4c2e84ef58a92 0x174277bc4b71546 0xbe47744ef98962) (w 0x3bee21f8da49dd3 0x266a77ec4b70d91 0x5dc586499b827a 0x2fbe2f78bee961b)) (q (w 0x313a77fc6031555 0x1e7c6544c4f8526 0x3c062668cca9953 0x62a575caeb0b99) (w 0x2d2c0d54f0380e2 0x3c1e3298ef69e0b 0x1732784c8810745 0x17bc7244c17982e))) (q (q (w 0x21ec3e94f0b8b32 0x3c3e29e84aa9e1b 0x30a2788cb450d8d 0x1dfc75a4f1381fa) (w 0x194c3e84f15955e 0xf6472e4f178f5a 0x1acc39984aa9e33 0x30404f4f1b8d62)) (q (w 0x30f61448c3c813f 0x39e278ec1430bd5 0x10647674e798432 0x157c26d4ecf87a6) (w 0xb42790c6d51e3f 0x170a791c34b0df6 0x1bdc5574f25893a 0x1fac4c54f278f22))))) (q (q (q (q (w 0xd2c237498b933e 0x1e541e787a8933f 0x68c04d860e9e53 0x1e547514f2b834e) (w 0x15243b68be29d47 0x1e7c6274f2d9ade 0x39ce37b8e72989f 0x11ba74ac15d1d29)) (q (w 0x11dc1194f2f878e 0x11de23b868c8467 0x394a346c3c519d9 0x17d47404ced8b32) (w 0x3a063018e8c9ca7 0x24d2746c5fb1d29 0x182449649358bfe 0x24b63c88dee8c13))) (q (q (w 0x38926f7c5f91cc5 0x1e8470d4e638f22 0x2c363d08b0c9c37 0x2be274ac6fb1da1) (w 0xf6475f4af98dfa 0xf761ee8f149d7f 0x377261ec6fb1879 0x17bc6da4ddd8016)) (q (w 0x3b463ce8eee9b6b 0x154a4fbc20713ed 0x8446ca45538422 0x1b5c3bd86da9b2b) (w 0x1b6e1b18ebe8daf 0x21ba619c6e31865 0xdc689486f8b3a 0x2644ac4ebf8a16)))) (q (q (w 0x21c5004eef9366 0x14fc0f14f159366 0x1a2c5f54f318a76 0x262c0848d1e97d7) (w 0x229e00988a69a3f 0x21d2799c1751389 0xc341f680e5103a 0xe8c154837906ea)) (w 0x2204429880d17d2 0x21d64c5827706a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,8412530502476195242009),(19,515044718053547161499015979150),(79,60452748025783024715088004),(89,1121523314164293729),(99,8191286718314249896071),(106,8449599696438547349637),(123,100067639189659),(142,1703885830509216145507382959587332),(169,14462490561363849658374),(171,212945636025510543657585917956),(173,1116993323170717828),(198,105565801316508),(200,1585320401457225801),(201,864795044384964763),(215,66498484090639526938181777),(233,113260906021007),(244,7674638251220450508936),(246,99135754568056224505602065),(271,16644317280),(278,28318010464902690997973752619012672195767316824068),(279,10847144907794660253702),(280,14905230450026009223186),(281,218259904036963),(294,10773132750418941878276),(295,10773348923201055662084),(296,10773348927599370608644),(307,810742502202318980),(308,1026919682631073957),(309,1026915284316102788),(310,1026919682631049348),(320,11953940565911115702276),(321,10847144912193109417990),(332,819750800968704134),(333,1035923583082487942),(334,1035927981531652230),(337,869295895300300828),(338,1148536114828992690),(341,130870057112246264401264648),(345,99135754459968184181399577),(349,2531609),(350,58035486826500206619754644),(364,38085074311364760144543778),(368,9187383865151929393300),(400,67102983767830900373586054),(402,8818543570815791923350),(430,2028429149014349121198275170451460),(437,837769598330101906),(441,148568824826192081376132628492),(447,1040437078246473768),(449,837771247731761301),(450,10330505466592283009046),(462,1337586683192983560),(466,7969952822025031950483),(468,105563585749045),(471,9187586561773535666329),(473,855785096552431766),(477,2892057),(494,9187523500931043066009),(497,136901614051380),(505,155039394127890),(510,9187586561773535436852),(513,1121523864994226360),(514,1108009767241474203),(523,13208332683068297371689),(525,8633945525139679756445),(532,1400652473018236948),(535,1044961022799618212),(540,9261292448533922095272),(545,1148524020133961878),(547,106115690905654),(549,9408893424920318804130),(571,224307217989731),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(584,11953868503918762827780),(585,77078245480477032680317118),(586,12027736550504854511622),(597,954875284611965060),(598,1026932878649892996),(599,1026937276964839556),(608,12027736546106405347334),(609,1765480330611507246),(610,1648378493358686254),(618,999917878962151559),(621,963883583378350214),(622,1035941177416278150),(623,1035945575865442438),(649,15053020595190753755202),(651,923326993851793540),(653,7674638264415596716172),(654,932334193106534532),(656,9187586561774139646105),(657,986377388634980484),(659,119860593524899),(678,886471457437845056170932953120),(681,62871226962404877431611528),(692,127008023109777),(722,981902380739747986),(727,210474592166844174227206209548),(746,14610298737421724516418),(749,3579091735399373209620),(751,8633945525140149616802),(753,999917878962077846),(756,1013428127551529110),(772,1040455222470844551),(781,12986944727088527310875),(782,7932955736791659724950),(783,15827855906080488570906),(788,68010194893611054185111712),(790,609136625549358428175966994566),(792,38387158345452511361024053),(802,123160135106716),(804,269902968788123807803653849122),(820,9408812373322977894601),(830,1932097572764778528),(838,1121500773102297223),(840,15436906723),(842,25503309946),(843,1711434935657340997),(844,8449437548707872874653),(845,68916741670855888258367620),(846,3837377684775725834317),(849,1040453574143418569),(850,1000293939048353528887267131426),(854,71939646587759314225987749),(870,616568497283720817802066059390),(871,486435494503678012),(875,1071984270166769830),(877,1031423831812808851),(912,130307430383788),(913,1144045712428351662),(914,846777897163571333),(915,1121517267924459668),(920,1639370194458083372),(924,1121500773102297238),(928,8560158544446727987336),(929,864795044452089884),(937,968391031027835033),(955,1927607717301207090),(972,1148538315999994054),(978,139654822863034),(991,139654822838458),(996,36876074875930962869690397),(1005,1715941283526795296),(1006,89464237222577360865640473),(1016,136354475802751),(1017,14351864145614343290884),(1018,229253879316500),(1019,14499438098204019703812),(1020,1053948428160475298),(1021,3449113),(1022,14352044302795457003554),(1023,14942159955973048942596),(1024,15089733908562725355524),(1025,7748447747163028619411),(1026,229252201357332),(1027,9224480046622218576019),(1028,1720480069539807342),(1029,1855536379099062297),(1030,3547445),(1031,7674624745369370738828),(1033,3252489),(1037,3252501),(1038,13208337187768711176199),(1039,7010469897823791005838),(1043,10330415389651463372805),(1045,3514649),(1046,3547417),(1049,3514653),(1050,3547421),(1053,3318049),(1054,3350817),(1056,3252517),(1058,14647174191377277050886),(1062,7748434238013413949587),(1063,3481897),(1065,3547433),(1066,14499618255385133416482),(1067,14352044320389790793794),(1068,14610298719827390726178),(1069,14499618272979467206722),(1070,14905446625006743552034),(1071,15089914065743839068194),(1072,32038674262801896899362832),(1075,959372835784401053),(1076,14942340130748496445506),(1078,7859258829189088985235),(1079,8412688192242479177875),(1082,39555880037955102833183513466901188723910413418500),(1083,1121499673590669445),(1085,3137847),(1088,3547447),(1089,114860497198856779770536018),(1090,194069507112980),(1092,3113067),(1094,3350847),(1095,756685010740740136),(1096,3252549),(1098,3252551),(1099,3318085),(1100,207996898847158477818943389702),(1102,3252585),(1103,3318087),(1107,8634058124478226407589),(1108,3481929),(1109,3514697),(1111,122609976574144),(1112,15385134048311459332122),(1113,972895731307806868),(1114,1026900988382969956),(1115,1878068121400131634),(1118,3318097),(1120,9187383865151728066708),(1121,8633927506343123763357),(1123,549486988999696413),(1125,1053947328648847525),(1127,1337586683192967176),(1129,188574767759422),(1131,1896082519909613618),(1132,1945622115810689074),(1133,900800198816596040),(1134,981901280825409620),(1138,3514721),(1139,105562915258500),(1141,1143994578694602878),(1142,963850593599782998),(1144,235299515310100),(1145,3449189),(1146,3481957),(1149,2941225),(1151,3449191),(1152,3481959),(1155,819735405523927094),(1160,1148553160883396798),(1162,1783486482179801134),(1163,1035908187637710950),(1166,7969822190145161576581),(1167,1860053722890649650),(1168,1008886589873487968),(1169,657604719426961424),(1170,70730683699002957085638806),(1171,572010485298741280),(1172,9187509997278986576008),(1173,864791744037970052),(1174,9187550532977523703905),(1175,8449581680390435315848),(1177,1121531561642631352),(1178,1031448024021803144),(1182,3137877),(1183,68915560935102388437680265),(1189,136354073264332),(1190,756683907134595081),(1192,8560329705973257527462),(1193,900799093062967305),(1195,8560262142083443769477),(1198,12415467544),(1203,119302649348120),(1208,579421832775745762476176982148),(1210,8560329705973257527465),(1215,936844940499099788),(1217,7674638264415596716168),(1218,1724912745834758166),(1220,77078282130749907755303060),(1221,35),(1223,103366442524835),(1227,3969674219586581375372662935562599130225475618),(1228,8052963392049551181626759792738308),(1229,7859141737249454235781),(1230,6789226077374068719749),(1231,7121298999747529744544),(1236,968389929234120836),(1237,89464237222577360865640456),(1242,828761849185280148),(1251,1585320400316006417),(1253,1121513967375269942),(1258,9187523510828929581209),(1260,869298094457921700),(1262,14315051745353585434628),(1273,2150145892881844370974053398265860),(1274,1531270607113789465),(1275,3579051200253008257049),(1276,3136252754899148914708),(1277,3136252754899148898312),(1278,3579051193653321211912),(1280,136349240836228),(1281,29319919473846178935898120),(1282,25502408764),(1283,74357498235995219993215048),(1286,7121298999747529801885),(1289,1616862093402554430),(1294,69823657410009289765077124),(1296,7221379674953011468427563125874756),(1298,1121523316177813670),(1300,66497856833787026402869393),(1306,12581147876616525348872),(1308,136904499511396),(1314,229254953082957),(1316,12618036868861838114889),(1317,12618036870511105556559),(1318,3579091706258489769992),(1319,29319919496375722414645270),(1320,828761848849604741),(1321,9076653869361651949718),(1322,6936804533563372576901),(1323,210015244501054),(1324,1540282755446382614),(1325,11437445226701466550279),(1326,1720444882952806462),(1327,196271013724220),(1328,3416421),(1329,1265563178176659478),(1330,28412966809682178847457288),(1331,11363577188362450542617),(1332,7121289988699581522068),(1333,3383639),(1334,12654934849062871531528),(1335,31133308234815862091358230),(1336,3383607),(1337,7121271974300132548756),(1338,18740379584583234373206036),(1339,25691961310803128658108438),(1340,3416445),(1341,1607802660835196936),(1342,23690428524),(1343,549498534677430304),(1344,4501460470880117825568),(1345,7564052382712138514580),(1346,9224227824150620070042),(1347,1032498819066746064676133183556),(1348,131401304367238),(1349,1071984270166614182),(1350,10330568524683647590420),(1351,2810137),(1352,1265563178176757782),(1353,12655038443398636167190),(1354,1540282755446104086),(1355,972895730301067411),(1356,1396149973036736534),(1357,186922815889428),(1358,9408839395470833500310),(1359,140202162692249),(1360,1117010917370028164),(1361,13208332683068834390054),(1362,3383679),(1363,11363577184513824161817),(1364,7969952822025367224453),(1365,7969952822025367494789),(1366,11363464594523139842073),(1367,9187586561773334364313),(1368,12416393256),(1369,1053948428495978658),(1370,7969862735735947444360),(1371,13208364209916567396422),(1372,119309897203784),(1373,119307279958088),(1374,65288783350142316036489256),(1375,65289410679057909577621637),(1376,31133566520765790011670601),(1377,2531613),(1378,136901614051368),(1379,274854729019115366590001463342),(1380,106115288473640),(1381,2892119),(1382,3137889),(1383,1724931989905735712),(1384,3449141),(1385,2941271),(1386,2548021),(1387,1148519072331514006),(1388,13134550210373355077668),(1389,1148519072331612310),(1390,3416405),(1391,2892117),(1392,8707894651363880632489),(1393,7084378484502506225718),(1394,1878030185027371028),(1395,8523368657784919367830),(1396,3449173),(1397,115465033918161135642271766),(1398,10330424401798990340103),(1399,10330856742414945779720),(1400,28723593276),(1401,8302007727800893153481),(1402,999917878962102407),(1403,7969822186296669437980),(1404,1121523314298650777),(1405,1112492474403037332),(1406,8633945523490613698722),(1407,977380085454143540),(1408,8117540287063462060180),(1409,8191061518541202309262),(1410,1337603177880895526),(1411,11363577185613537116185),(1412,1116976830227316788),(1413,2150158270771006118241827568320546),(1414,7932928714643804070023),(1415,846777897163399315),(1416,959370087072440467),(1417,8117414157133615890579),(1418,1121531560635736217),(1419,7933005284632488460420),(1420,6936804533563641110676),(1421,9076626847213796114495),(1422,990910129817165977),(1423,9408695262688423854230),(1424,7969700589106596216967),(1425,136901412503606),(1426,8560262140434176327816),(1427,46733271146516),(1428,3416373),(1429,1535760461839351828),(1430,25692699239112873404039188),(1431,119307279974472),(1432,12581165904211053658180),(1433,257522057164249056065618214932),(1434,3579051200253008281620),(1435,9076770979996205916295),(1436,7969952819276588228755),(1437,8781695141206178586793),(1438,7010591510958125162646),(1439,3514709),(1440,8560158546095726952584),(1441,1013428677844189334),(1442,3383655),(1443,13171443699621292458022),(1444,1720444883154198590),(1445,65289927187904617560219783),(1446,7121271958906030162056),(1447,62870636653085369849487502),(1448,9224371956933029240979),(1449,58035228545031334244065303),(1450,115465033918152339079282710),(1451,423386199433068564),(1452,7932928714643804045462),(1453,968375085894385718),(1454,7416460413525734768776),(1455,210019539738718),(1456,9076816019291618558130),(1457,1860016886029533206),(1458,3121461),(1459,549472143445213204),(1460,549468294953017369),(1461,8191327264458348617878),(1462,9187586560124268388536),(1463,20737638460),(1464,7969952819276588228756),(1465,549468294953074717),(1466,29319919505397767626555414),(1467,549485889286799380),(1468,7969898747490334834833),(1469,16711860310),(1470,1071984268623085677),(1471,1481701871268839432),(1472,17614360195764927671581866039235985412),(1473,16711843924),(1474,3210116292387652419604),(1475,8117553784115428565140),(1476,64382642513860942950875268),(1477,2531625),(1478,65288783381671362859958405),(1479,9371954918370892693659),(1480,628941247698974383220416757902),(1481,8560320698775009566884),(1482,9076816018191502762162),(1483,8560262140434176311432),(1484,8560262144832491298952),(1485,1121498024322990104),(1486,1387154318989631508),(1487,226505905651744),(1488,188572754493472),(1489,3579091736498885148704),(1490,4685909891720340357152),(1491,8633945523490613641361),(1492,23019339836),(1493,2576140873485644109582156943425570),(1494,9187311814706059346072),(1495,616564265785025665032860795032),(1496,3449175),(1497,3137879),(1498,3449161),(1499,31435650401713008532815880),(1500,31435650338658765257310216),(1501,257520848090832965900962103304),(1502,38387896201690914952200230),(1503,119988322814686348131360772),(1504,7121289990348714803263),(1505,9076694401758298259591),(1506,3449129),(1507,7969822186296669511816),(1508,208923115077692),(1509,27649851500),(1510,74960337620641672521244806),(1511,226505905651792),(1512,1121496924677243028),(1513,16711352344),(1514,549498534677430352),(1515,572008833883742237),(1516,23690428476),(1517,549492486222348320),(1518,1387141674270367780),(1519,14021128834667986165805),(1520,828762948898160788),(1521,12618144956902162448454),(1522,2793801),(1523,46732801359901),(1524,1396149973036736550),(1525,107598235332395619655786537),(1526,229253879201852),(1527,968391031363379333),(1528,2695449),(1529,8560262140434175893637),(1530,609137228278080628430688403604),(1531,2810165),(1532,9224412492627606724791),(1533,210562987049040),(1534,3121495),(1535,3514711),(1536,2810167),(1537,89464348029142593159110694),(1538,10330320812410021150725),(1539,8633900483645847994530),(1540,1531270608053510173),(1541,107598124629397786098835497),(1542,1026930679088848965),(1543,1044961022799618244),(1544,549492487161872416),(1545,833265998501306502),(1546,1148555905367113890),(1547,28412966863738020437475350),(1548,28412966809694825110355993),(1549,15975159621249294188566),(1550,7261949420530040974526888299511846),(1551,9187586561773334241433),(1552,1108005919353659542),(1553,1531279404348096585),(1554,193528073035808),(1555,3121493),(1556,70126147164337935034785812),(1557,186925231808532),(1558,1711554781082255380),(1559,169880251236372),(1560,14647012050793696116740),(1561,13208364209366676987945),(1562,4685909891720541683732),(1563,186922681393172),(1564,17047691390),(1565,1117010918041362486),(1566,1108012515215138985),(1567,126037305911852930515509316),(1568,8191210155471317213334),(1569,25502916730),(1570,10330361346455935041553),(1571,2039934),(1572,9076816018191838306482),(1573,16711680126),(1574,99135643779503741924089881),(1575,8781695141208258961583),(1576,71333560125763489279221905),(1577,8412616117598292582454),(1578,208915397189701),(1579,25502253147),(1580,3800421139085892173844),(1581,186926976639044),(1582,846777897297813668),(1583,9076816013242425368754),(1584,65288783476258500376731781),(1585,70730683680981960566825122),(1586,16711581748),(1587,16711483432),(1588,16711975012),(1589,8117414171977224265868),(1590,16711598134),(1591,62871559003799854209179781),(1592,136901278285876),(1593,1121499673590669476),(1594,187474920702012),(1595,549498533872025620),(1596,226506643775508),(1597,154487893917728),(1598,3579028655863706583048),(1599,968371786755506323),(1600,864776896871931929),(1601,1720444882952634419),(1602,18740379517029239962648584),(1603,118209647976595),(1604,8080520668986196787340),(1605,1585320401456832537),(1606,26297162157928486757777430),(1607,12618144956902162473030),(1608,1540314091997552710),(1609,15975263202941212065817),(1610,70730573144651400432124101),(1611,3136315805293932101652),(1612,16020111946448387969286152),(1613,10330505461644010881029),(1614,1396146124611698710),(1615,9187586561773334503608),(1616,9076770979996205965513),(1617,8560320698775009263749),(1618,1121523316177961144),(1619,9076843046387409543207),(1620,1040432681274720431),(1621,2941239),(1622,9224227824150620029085),(1623,9408708773487305965734),(1624,9076811516241478590614),(1625,846777897163235461),(1626,8117414171977224265876),(1627,186926976639058),(1628,9076843046387410083975),(1629,7969952822025031950489),(1630,62871263914449716550705288),(1631,22885122156),(1632,1022420481855627428),(1633,1022418282630906004),(1634,1116998822943662096),(1635,1067447680156934276),(1636,8302021240249378193558),(1637,1040457422433992870),(1638,99135754491495030840434705),(1639,7674714826158011121799),(1640,864795044049420444),(1641,8449437547608159715461),(1642,9076874545743393079471),(1643,9076626847213997645974),(1644,13208364209916567396390),(1645,8523251547150365376687),(1646,8523251547150365401238),(1647,70126220906302428157116551),(1648,9076816013242291151026),(1649,8191183131675536392342),(1650,631420148985217473379543826582),(1651,574473094970082798742581878982),(1652,6494006103054195196039),(1653,954848893111279751),(1654,1121518367436087446),(1655,1044961022799618249),(1656,103915929854108),(1657,9076870068535266418886),(1658,7969952822021810364549),(1659,7969822202790015082644),(1660,210015244632126),(1661,8560262138234951311495),(1662,89464348038150891455676424),(1663,122408425186410819356295234),(1664,8523368657784785150088),(1665,235851754487840),(1666,4686022487209387999264),(1667,572010485097414688),(1668,1585336894333083680),(1669,1396149973036507155),(1670,38386973864499874327953428),(1671,7674777876553801015436),(1672,105563921022992),(1673,574473094970082794893887996036),(1674,136354073288905),(1675,108202698242201285109932073),(1676,8117540287063797440669),(1677,8117540287063797440645),(1678,136354408882380),(1679,14942159953224739758086),(1680,119860593524928),(1681,851247406292647968),(1682,1589840495638331486),(1683,11437229051169969717255),(1684,7674750854956036792455),(1685,7121289989799294664864),(1686,4746623650774252489188737853563013),(1687,53199119357155448965939336),(1688,9076667383459068944534),(1689,3137817),(1690,14314948152665208881180),(1691,972895730905170070),(1692,25501859899),(1693,25501851677),(1694,119688342092277903713206338),(1695,4686022494356415168544),(1696,9150580475938649784477),(1697,136353871487108),(1698,1720444884831576111),(1699,6896281739058409687821725311483908),(1700,1720444882952527919),(1701,210015244632158),(1702,262470492148165809933201719312),(1703,579420320474669516182225436829),(1704,869298094457921684),(1705,6493974569610130817159),(1706,1531270608053313561),(1707,11437229051170506792998),(1708,13134550210374361784393),(1709,13208337187768912715823),(1710,10330559509787811454981),(1711,13134568226422474448964),(1712,968378385771675814),(1713,9076798002144061571143),(1714,210015244607582),(1715,8781695141208057897161),(1716,13208337187768912502791),(1717,990910129817288852),(1718,99135754491495030974652441),(1719,115465402853049207104331808),(1720,1711434935388479533),(1721,99135754568059523376398344),(1722,1703885830509216145508482672541700),(1723,108312969494662),(1724,10330505466592283009044),(1725,32946918275626545650696196),(1726,89464347758918367367462917),(1727,1040449725718405270),(1728,28317776302989068642130713059196548773031746617348),(1729,1391629878721429524),(1730,7932969250889076744342),(1731,257506036793989633953746812936),(1732,115465402853036562720612384),(1733,1720480069539807326),(1734,14093884496543492988990),(1735,1603340298196131908),(1736,67707889651730002742575252),(1737,37887298265750795507885342006801834129),(1738,4746631082646245205065238886621319),(1739,932341890627543180),(1740,864784046986764425),(1741,269902968788186869195566759980),(1742,1837529677708247086),(1743,1589788262325731336),(1744,7674638256168252850309),(1745,9076843046387410460847),(1746,74355948497810652570968233),(1747,208915732537373),(1748,74961075566961964667256977),(1749,229253879136276),(1750,25502916735),(1751,1531279404347629573),(1752,63145591533845388425602958209833205798),(1753,7969961829224622252167),(1754,9408956488511255027847),(1755,108202698242201285109817351),(1756,9408961004756541432034),(1757,9150557956290641444996),(1758,12986944728737324933137),(1759,1035950524204638342),(1760,16644579454),(1761,2031742),(1762,65289410679069454651039877),(1763,99135754586070623149162501),(1764,65289927187904618030112916),(1765,1035941177416278153),(1766,1044961021390258340),(1767,609131788111892360949530787975),(1768,3579091736498884837398),(1769,3579091735397427052573),(1770,7010550965915685666961),(1771,1121531562649387192),(1772,63778253305456582278062212),(1773,609136020532996765652469596294),(1774,75264118746180302954217619),(1775,7969822190145161461895),(1776,972878684850626695),(1777,7969822190145161560199),(1778,4538335942979289874454),(1779,3579091736497408442390),(1780,7969961814928219381908),(1781,68915560935102388437680260),(1782,1044961022799421613),(1783,9187518998432538239112),(1784,1062977070912282788),(1785,55616491367525793297211525),(1786,1121526065091354820),(1787,9076770979996407218326),(1788,12544240880419002884121),(1789,12618036868861838041110),(1790,1035923583082487959),(1791,1121527164602982497),(1792,3813571724292565617873350145786860462323998724),(1793,272378244514564324466885181462),(1794,12654934865557425012774),(1795,75264192600710592740270276),(1796,9187586561773468721336),(1797,9187586560124201279672),(1798,871579912770928300139842641952),(1799,257522057164249056065953759252),(1800,579414276066963901516975718545),(1801,8449622216635707965641),(1802,1013430876867567764),(1803,15200585535083281694728),(1804,8449437547608159789189),(1805,7969961830873688367239),(1806,1531279404348022804),(1807,436899197472735254),(1808,1531276106215890964),(1809,12617964804669589348377),(1810,9224480049372071608498),(1811,1387141674270367764),(1812,18135842874288826065534996),(1813,990910679573217413),(1814,70126147119322284692897928),(1815,229253879316548),(1816,1585320400517308441),(1817,7268863942938726662278),(1818,10330415389651731947542),(1819,8117540287063193264261),(1820,14315015698960621871108),(1821,74357719601440902302261449),(1822,8449455562006065258644),(1823,8523368657784919343254),(1824,70126147164355531113824388),(1825,7969862735735947444372),(1826,7969862735735947427976),(1827,65289410679062857111486612),(1828,8449581680390569533588),(1829,70126220906306276448305288),(1830,8449626716384091472005),(1831,2924853),(1832,9076770979996205965462),(1833,123709488177287),(1834,8117414155483744403489),(1835,9187325324955051303060),(1836,9187347846801680384148),(1837,1400686560898859058),(1838,6789163011584847675537),(1839,972894631594926228),(1840,8560118005452541927560),(1841,9224493560170953719986),(1842,15385134050509878386741),(1843,9076798002144061571207),(1844,1121518367436087431),(1845,67),(1846,616564870247980526487073112232),(1847,9076798001593970114695),(1848,574473397570472581674774593668),(1849,140204444541154),(1850,10330505461644010897425),(1851,70124818773587398310961287),(1852,579414275993158905325264584857),(1853,8560262141533687939208),(1854,4706083593994918282795631124742276),(1855,70126220906298579530875015),(1856,1031441426146336915),(1857,1040457422433755271),(1858,6789122479188067025031),(1859,8449599694788474871961),(1860,968373436022988947),(1861,990910679572709523),(1862,1040449724912705683),(1863,1044962122512498852),(1864,8781695141207319584934),(1865,9187586561223779877033),(1866,1040432680737775752),(1867,616564870247994037285955223720),(1868,4624924240484863793642370216673428),(1869,65592084914379326806704292),(1870,62871706577752443885592712),(1871,7563957791726800871560),(1872,4990042282019735149658621567631494),(1873,1121523865061089433),(1874,9076798003793396162710),(1875,70126147096801536703266948),(1876,65289410679057909309161607),(1877,65289410679070554162667655),(1878,1044961020786090148),(1879,7932955736241568268438),(1880,1076487869660152004),(1881,74357461130824696754151574),(1882,7859141737249454194841),(1883,7969880750134456926341),(1884,1121523864859762841),(1885,1121522214787014809),(1886,1076487869660151972),(1887,574473094970082794893888102536),(1888,810740302977540228),(1889,1044961022799356068),(1890,6936800029964349284500),(1891,70126147164367078200475797),(1892,65289669010057028514750597),(1893,103374594981762691779313686),(1894,1121522215726538905),(1895,1031430430090764457),(1896,571993285661066193087746924678),(1897,9408911461862038323398),(1898,21103644591356310488466181658901839906),(1899,572016532814282784),(1900,887308094182588581),(1901,584377824689863841435209760933),(1902,8560118008751278293128),(1903,572017632325910560),(1904,123615801299355078483943430),(1905,959366236768223379),(1906,15237433991081979469849),(1907,855785096552431769),(1908,57128534157826009028796549),(1909,274854729019061312397343293474),(1910,208915396993069),(1911,1117003217700716560),(1912,41210611658986026705897795244264685713),(1913,231979223440663917566649080893901694027242964015792132),(1914,12027736547755672788998),(1915,31133566520765789206003734),(1916,1540340480276619286),(1917,74356059178275094828277929),(1918,108202698242201286250930214),(1919,7859258841835083341957),(1920,1040457422434017446),(1921,10330361346455935025169),(1922,534855083523314630902685024391),(1923,314467903545020866412465668118),(1924,1950088878576943126),(1925,1031442526463664276),(1926,1400689311288770622),(1927,1067469673342738564),(1928,15237506058024618049574),(1929,70126147164337936847028309),(1930,9150490364358582894632),(1931,1720444884026662999),(1932,6678482547142590365841),(1933,70126147164364328548991108),(1934,9076798001593970114583),(1935,1076477972109123718),(1936,4990047236500344315685013342699654),(1937,8523265057948307865736),(1938,8449599694789079015572),(1939,1121523315103957145),(1940,1121523865061089449),(1941,41210611658986026705938331489403060372),(1942,7748752081750438496603893685411872),(1943,58337681405931214381326496),(1944,7564052382712339865754),(1945,118210386124854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721077,get4 s2721077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d415482eb06e9 0x9dc1a98853101a 0xc5458282a890eb 0x30cc13b86e31ab6) (w 0x207407287fe960b 0xde435083a30046 0x21245948a6114e2 0x1a2c73583531096)) (q (w 0x262c13b86e3048a 0x21d400d83789ab7 0x21d67358353101a 0x12443d7859111b1) (w 0x7c272852f0ffe 0x23e4350869f132e 0xab4154804310ea 0x39ac42e88971ab6))) (q (q (w 0x9dc37186c9082e 0x9141a98b050d16 0x225e4c58c330e36 0x265e3db859711b1) (w 0x1ec424889f311b1 0x262c29785d51122 0x1fcc2c789dc8923 0x12443db899711b2)) (q (w 0x139429782ed112e 0x21d447c86a10d3e 0x30cc38d84171cd6 0x1b2415680430552) (w 0x262c34582770dc6 0x21645d58232882f 0x1f44179831507da 0x251444487c314ae)))) (q (q (q (w 0x2ffc53c88b71162 0x53c0738a59119a 0x262c2c68e6b06b6 0xc541f6885881cf) (w 0x1f0c52b87d105e6 0x2ffc53c89451112 0x12e40a885cf119a 0x39ac40c881b0fe6)) (q (w 0xfb435242339316 0x22243e18a5705e6 0x23345ff8a79128a 0xbcc42c44919316) (w 0x25044988d650f86 0xfb421a88b7123e 0x187a272c98b0732 0xdbc289811b0396))) (q (q (w 0x251453c88b71112 0x11dc27287d51282 0x12442e584b3096e 0x53461887ff1002) (w 0x262c1198e6b02a2 0xfb421a86488397 0x22243e18a5705e6 0x23345ff8a79128a)) (q (w 0x163407381cb14b2 0x262c2418489090e 0x200423b891e81cf 0x12e425b814f0732) (w 0x2a942e585cd14ae 0x72e4c58e6b14d6 0x22fc3e380e70b55 0x121c24481cb1262))))) (q (q (q (q (w 0xbcc77540e78b1a 0x12cc25b83ed086a 0x1f446b287c30f8e 0x2a9449c85cb14ae) (w 0x16a445f8b3f14d6 0x39e4c5858d01ce 0x16a20e5c24b06f1 0x262c1ae4233946a)) (q (w 0xd7645e890c8497 0xe665388a6b1d95 0x1a8223bca8f1c45 0x24aa248c3791c9e) (w 0x1dd45bb44e58262 0xfbc1cf46498ede 0x1aac25646a587da 0x20c23e46ab8072))) (q (q (w 0x8d43c5802b127e 0x1ede25b86c48f63 0x5340c3481b8d16 0x624072889890eb) (w 0x142a444c98b0316 0x12dc2e748918df2 0x236609e8b88917b 0xe8a49fc24b0b51)) (q (w 0x16a24cbc14f06b6 0x277653c8add18aa 0x262c3f988190235 0x20661ec8f2a8237) (w 0x69a128c2e904a1 0x3bda547c15d0242 0x1c445194b058286 0x1c5188afd05a6)))) (q (q (q (w 0x266c12c8361011e 0x23c7224b7787aa 0x289a5c4c3d5026a 0x30ce3d68c110ca6) (w 0x25dc4bd8f0712f9 0x30cc104895892ef 0x25fc5238a3712ee 0x9bc37d8765053a)) (q (w 0x11a416482d30fce 0x108420482590006 0x290c55949778286 0x266c1af897692f7) (w 0x7f24bbc2590726 0x188431385df063a 0x170c2a186470a4a 0x11a416489770066))) (q (q (w 0x10844cd897b0f16 0x1c12c8393083e 0x39345bb82190346 0x3bfc5c485f30c0a) (w 0x9644cd8cc30f16 0x25de1ea8135011e 0x11e44bdc6470b85 0xb224bec5170a46)) (q (w 0xd8c4be80570696 0x10841c782390f16 0x57c0ac897c9337 0x65c4cd82350842) (w 0x2dde09a83d512ee 0x2ddc2ce815f08f9 0xf5409a899b046a 0x2d320cbc19712ee)))))) (q (q (q (q (q (w 0x8e43c5897d0106 0x4d436d825b071e 0x65c210897707aa 0x20c23581a29337) (w 0x8e43c5836312fa 0x25dc1ea8135071e 0x18145214b778842 0xf5409a8b4c9713)) (q (w 0x1ec44be4b4d832e 0x25ea3d8c235026a 0x1f643c6497b895a 0x19c419247d98fbe) (w 0x14dc192c7e70ed2 0xc923efc5150a82 0x1f7c2e1853d0a6a 0x704559897b0a2a))) (q (q (w 0x20c3d8859d1dc6 0x2bf45a6819f058a 0x2ddc11a8b890bbe 0x106421081971336) (w 0x25dc1ea8135083e 0x39e20cbc5f30c06 0xe4c129834b1712 0xf5409a8197131e)) (q (w 0x67e14382c8832f 0xf541688e770f61 0xc9612d842112ee 0xb0623382c10359) (w 0xb44192809b10dd 0xf540cb82c104b6 0x67c17242c1826a 0x25f4292808315fa)))) (q (q (q (w 0x8e43c583631b22 0xe3c20f84190842 0x25dc1ea81350726 0xadc722419f832e) (w 0x67c0cb83d5026a 0x12b40418b5c864b 0xd8c72f85c108f2 0xf5409a838d0f16)) (q (w 0x96c11a819712ee 0x3912233c325033e 0xc9423382c1058a 0x65c1ea8135033e) (w 0x19dc5658a58832f 0xb061af8ec4833f 0xe841cf804502a9 0x13402885e282ab))) (q (q (w 0x119e24f8ec8864b 0x14963d986570fa1 0x170a3d8c8a10981 0x262c5d547df8f0e) (w 0x25ee4c58b8092ef 0x23f9c98b0fe5 0x262c3fb40019316 0x25f64c589f28fef)) (q (w 0x30c2400c98b1001 0x262c3ff499b9316 0x21764c5885c8fff 0x216242fc98b10bd) (w 0x262c3fe48599316 0x21564c588548ffb 0x351a4ccc98b1331 0x262c0ab49f39316))))) (q (q (q (q (w 0x2b2e4c58b0a82af 0x472430c98b10c1 0x262c6ba411d9316 0x22664c588989617) (w 0x2efa16cc98b05b1 0x262c6c04b4d9316 0x2e064c58e0096ef 0x3b825c4c98b1da9)) (q (w 0x262c7794bab9316 0x2efe3858f289317 0x30c64b785f3144d 0x30c42f8860512d1) (w 0x30c614582d092d3 0x30ce08f812b1401 0x8ba62ac49f0a15 0x2e4a6a3c7ff108e))) (q (q (w 0x1ffc42e4d5b8e0a 0x1c5404d82d29aeb 0x380639187689b03 0x391617f82f70ed1) (w 0x383a408c7f31021 0x1e4451f4e0f8d16 0x3c4904e4d8f1e 0x28c651880130012)) (q (w 0x2fa2727c8010a25 0x9f439f84351e1a 0x1e840b785e49cef 0x9141bc4ec58b42) (w 0x3b2e3958aca9d93 0x3b56168802b0595 0x3b86182830303cd 0x1b5c631c23718c5)))) (q (q (q (w 0x5a41e483b69dd7 0x2daa779c78b0efa 0xf546e24b6b82d2 0x54e3fb81529dff) (w 0x175262ec3c118b9 0x301a783c6510c9a 0x1e541d983b7050a 0xf0c6694c07879e)) (q (w 0x112c3f04f0d8262 0x3cde18280b89e6b 0x3aca79cc4831c9d 0x180c2e24eb38f3e) (w 0x101a79dc49f0266 0xe8279ec7810f12 0x24b279fc353029a 0x14426d4f418dee))) (q (q (w 0x3d1637786d49e87 0x32ea7a3c2450561 0x378c1c68e330f16 0x16c3694f49826a) (w 0x22542604f4b8daa 0x136473748958baa 0x3d360b483b89cdf 0x39e3d6865301cd)) (q (w 0x2fa256acad506f1 0x44c0c34f4f84ee 0x382e3c98e0a9ea3 0x1e4c73485991d41) (w 0x10cc17988969d43 0x2ca41a98f4f06ea 0x1a7c4248b4514e2 0x1a2c122884b14c2))))))) (q (q (q (q (q (q (w 0x37f41db4f538dc6 0x37f41da4f55876a 0xaa2698c35f1a62 0x2e2c1ba4dfd9ea6) (w 0x2e2e12283530562 0x17427abc14d0731 0x20043d84f59829a 0x367642f8d9c8f63)) (q (w 0x32461de84b11921 0x1aba7adc0370955 0x22da76cc6b11db2 0x53c2e64f5d8b2a) (w 0x3d8609181a69ebf 0x11ea6e4c3c91b91 0x3b9a7b1c03701da 0x58c0d14ee7879a))) (q (q (w 0x3d9e18a8aca9ecb 0x29ac5528a5d1491 0x9dc1228dfc9ed3 0x25c2864dfd8dc6) (w 0xd541ab897a9ed7 0x3dbe4cd8d3c9edb 0x2faa7b5c5fb1ed5 0x12dc60e4f71890e)) (q (w 0x1e64088078983b 0xeca408c277073d 0x1dfc1c54f7382d2 0x3dde03b82b09eeb) (w 0x30720a9c10702a5 0x246a60eca6b168a 0x16c26e4f7990be 0x27b63f589ec9ef7)))) (q (q (q (w 0x3df63d686531821 0x23fc52487710f6d 0x194c78b89431762 0x3dfe32986768f6f) (w 0x26127c0c12f034d 0x308a4c2ca93152a 0x309e3e18a93984e 0x13727c1c24506e9)) (q (w 0x121c2d64f8580aa 0x3e265a688589f0f 0x6127acc6531eb1 0xefc6984f8b828a) (w 0x3e361aa83749a63 0x3e3e32a873d0fa1 0x17b633085ed0d0d 0x17b27c8cbdf1ae9))) (q (q (w 0x195c2e545ed8c7a 0x24227c9c4b70b26 0x5ac4364f958ffa 0x1a02436c59d06ce) (w 0x2d340c24f978ae2 0x3e6e03b84f49f33 0x3e7642c82751335 0x20027cfc5951335)) (q (w 0x21627d0c1470296 0x13b203dc07b1026 0x21544214485890a 0x27727d1c22f1027) (w 0x9bc77e4fa58b1a 0x35609c80d49dfb 0x30727d3c76b0d8d 0x5444cd4fa984ee))))) (q (q (q (q (w 0xc4418a86c69f57 0x55400088209f5b 0x208601684aa82ab 0x9b2723c5fb1c8d) (w 0x88c7c0426d8e0e 0x2b662438ad89f03 0x1540fc4faf9846 0x3ece243824e9f63)) (q (w 0x290a7dac1191335 0x52c0c349ed93da 0x5444004a4380c6 0x172c2a88d4a9f6f) (w 0x49407d4fb98cb2 0x158405e84de9f77 0xa0a7dec50901be 0xa0e15682b10616))) (q (q (w 0xab27dfc063030d 0x9441574fc18092 0x6d40fb4251855a 0x8c63ff82309f87) (w 0x1b62422c84510b1 0x362c1db4fc5852e 0xb926c5c7790f56 0xee421d843f046e)) (q (w 0x35f27e3c9ed076e 0x1c7448f4d7d8036 0x210c1414fc98e3e 0x3f3619588589f97) (w 0x54e735811902a5 0x8b23d9c7b30a25 0x8b61228353047e 0x1f527e7c0bd00b9)))) (q (q (q (w 0x3b4a7e8c7b507da 0x3b4e37787450d1e 0xab2196c32d1f99 0x2164196830b00f2) (w 0x3e3203cce6b1336 0x1e4154432d8816 0x1f0a03cce6b12f6 0xf541c94f8d8ede)) (q (w 0x3f060218fc09f9b 0x173c022803f0559 0xc47604fc19f82 0x8e411b83b49d83) (w 0x3f5629787309fa7 0x1e5c34787451e89 0x1a3c37786ae9e8b 0xb964f682e49faf))) (q (q (w 0x2492559c9ed1565 0x27b45fa492593da 0x230e4f688c297eb 0x106a2efc9ed0bbd) (w 0x27b4465441b93da 0x112e4f6844a9197 0x22672c9ed19c9 0x27b45d3400993da)) (q (w 0x3e4f6800e974f 0x3652009c9ed0025 0x27b46964d9593da 0x32564f68c949a5b) (w 0x1fe26a7c9ed1a9d 0x27b44b847f993da 0x38464f68e1092e3 0x2bf2736c9ed1cd9)))))) (q (q (q (q (q (w 0x27b474b4afd93da 0x39e64f68e789d2f 0x301a453c9ed114d 0x27b479a4c0793da) (w 0x3bae4f68eea9e6b 0x21824f6c9ed18c5 0xf544b04c6385d2 0x3f662ef8393077e)) (q (w 0x2e227edc2f30e61 0x5c41d94fdd85e6 0x34d63fe8d349fbf 0x3f627f0c12111cd) (w 0x84c4a44fe384b2 0x14124a4cd11043a 0xa142ef4fe58e02 0x1c1c12b8ec29fcf))) (q (q (w 0x1c1c12b8eac9fd3 0x2acc57e846e9d5b 0x3fb6345869e9fd7 0xea22ac45505c9) (w 0x1bd47474fef8156 0x8e411a838e9d1f 0x3fce34586a09fe3 0x36927fac25b1d1d)) (q (w 0xd7c21287430896 0x2c623a1c98d0f36 0x112e228844b1186 0x6227fbc0c101ad) (w 0xd041724ff980c2 0x6d41724ffb866a 0x3ffe12d8c5c9ffb 0xe4c57d82531f8d)))) (q (q (q (w 0x113c22482e4a003 0x401604d8af6a007 0x3172803c11f034d 0x31402e500984a6) (w 0x1ebc458405d850e 0x2d4c2238b1e9163 0x10ec17244478286 0x2d4e1af8eb2963f)) (q (w 0x1c04759878912e9 0x8be188822ea017 0x4036329817d0cf5 0xed27f5c1b51fd5) (w 0x3fac0f0500f8f12 0x150c1a480b6a023 0x2acc80881dd08de 0x3fec16845439fd6))) (q (q (w 0x94c0b08fc69fd7 0x40461af839315f6 0x3b3c3868afd05a5 0x20c7424afd84b6) (w 0x2c7e21f8b1e9d0b 0x9b6164826d05a1 0x2482767c4891e71 0x200279cc16b02e2)) (q (w 0x236a809c1030222 0x1bd41675015811e 0xc5426246f5851e 0x13f41b28feaa02f) (w 0x1c4c146900b1d66 0xbc617883749fd7 0x31d2805c2ef049d 0xb0263acc090826))))) (q (q (q (q (w 0x2f444d050199186 0x36924c3c235130e 0xe344da88c32006 0x280280dc35f0f2a) (w 0x294a80ec17102d6 0xe4c1298afb2006 0x406c80e8ce31186 0x3c8436c499d933a)) (q (w 0x1c5430387a899c7 0x2604086896e9e43 0xed41429018a03f 0xd7c523879b0896) (w 0x22f656988bc8897 0x406a569c70b0f51 0x403452c5019930e 0x4042806cbff11ca))) (q (q (w 0x110480f8ee71fce 0x3f410f89ef133a 0xed47f388e6843f 0xd7c0b8900302d6) (w 0x26d412c8bf5133b 0x87c3ca8bd1071a 0xd7c07e864b0ca6 0x94c80e8fc6843f)) (q (w 0x10841c98afb14aa 0x94c7ec4ee786be 0xd7c1ca8fc719ae 0x80c6918afa9fb3) (w 0x28cc0b088191fb2 0x260480f810d0fde 0x169c4f787ad1dce 0x206610f80fd0b8e)))) (q (q (q (w 0x29644668a791b59 0x1e541c68bf50286 0x261c1af821f1032 0xbcc69a421f81fa) (w 0x1f0c1f683151033 0x1eb452b8d4b0f8e 0x319663289c09a47 0xa147f1421f843e)) (q (w 0x110c657810d02b6 0x112c4f78981203e 0xd7c07e8395148e 0x10843a189f082b7) (w 0x24ac4b1444b838e 0x27c44b98ce5021a 0x339677d85de8e87 0x26d412c844b0e86))) (q (q (w 0x56c3ca8bd1071a 0x27020adc0fd06be 0x261c10f815b18e2 0x230c804415b81fa) (w 0x36c210fc44f2006 0x2cfc3258b451272 0x10242d58b57117e 0xa3451e87250b1a)) (q (w 0x50422983b504de 0xd7c2d3814301d6 0x87c1da444b8f36 0x1e541af88c3050a) (w 0x15ac329819e843f 0x236c79085091e72 0xae415b89171c1e 0x11ec45a83b5051a)))))))) (q (q (q (q (q (q (q (w 0x16340b890031aee 0xd7c11e81430f2a 0xa1460a419f84a6 0x11fc23e83b50f1a) (w 0x94c0b8900311d6 0x1e541af821f18e6 0x3f4a15cc137024a 0x1e5415c89a308a6)) (q (w 0xec477490028573 0x2c5462c88da8763 0x1d0e2d38141122e 0x3ac00181650281) (w 0x108452a901c922f 0x268e1af9000930f 0x3dd46d8c253163d 0x280414583b90766))) (q (q (w 0x29544c389a3024a 0xd7c4d089ef0842 0x3ffc0cf82b8930f 0x4dc092821f18e6) (w 0x87e151898c833f 0xa2c6398db111cd 0x1ce466b83b91186 0x49409b821f033e)) (q (w 0x71c4c387952032 0x291a0cfc35f02b6 0x1f1c14287ad195e 0x26841af84090bbe) (w 0x16ac59f89390582 0xa8e3f78a32843f 0x112c5238b570ca6 0x3ac48b8a010262)))) (q (q (q (w 0x27bc10f85a70286 0x2c7c59e42b98b1a 0x2802160c41f0bbe 0xb94145840701da) (w 0x2c7c3bc8b3d0766 0x1c9462e82531f8e 0x27bc10f82b90582 0x87e1af858d1342)) (q (w 0xe344da82591339 0xae63ca835f17a2 0x27942588c811c19 0x238438a8f210b9e) (w 0x22fc56e89df14d6 0xa344f485ab18b2 0xa401b83b1076a 0x3ac4b1814110ee))) (q (q (w 0x16342d382b909ca 0x50c10f879506be 0x177c58f8da48573 0x1e541af8e59136a) (w 0xec61af8ce48583 0x63c1d786ff0e85 0x245c1d888770282 0x169c15c82c101d6)) (q (w 0x63e0a1821f0f2a 0x26347e9845b131d 0x63e10f8795031e 0x24e43e387ad15c5) (w 0x163420485ab167e 0x3c462f82e48573 0x3ffc47382530d22 0xaf415c887718e6))))) (q (q (q (q (w 0x335c39c8b53072a 0x1e541dc828b046e 0x31ca15cc35f043e 0xae41d88fc704a6) (w 0x1e540c783b9046e 0x56c1af819f043e 0x63e3298b5682b7 0x67e38883351da9)) (q (w 0xb4210fc7e91379 0xb941a08feb1e86 0x25d43d483230abe 0x1e241d986ff1516) (w 0xae63ca83b906ca 0x30a215ec0170ffd 0x1b24160c76b0d12 0x56e0ad8c648763))) (q (q (w 0xf061e783c11381 0x57c500415b82b6 0x1fbc4f7444b82b2 0x1f1c0e68d2288b7) (w 0x23345ff8a79128a 0x194c5ab8a591ba2 0x150a272c7ad0b1a 0x150e2108a551632)) (q (w 0x13943a1c45b1465 0x1d2436a49178286 0x263e31b894a930f 0x295c6d6834b1781) (w 0x22fc59f8aa51272 0x25bc10c8f2b196e 0x28cc32984e5029a 0x169c48b89ef0fde)))) (q (q (q (w 0x56c2e389d70b1a 0x26763f389ee922f 0xb424d1ce051c45 0x370a52ac335050e) (w 0x20c5004917922e 0x199e333894a95c7 0x280258cc20b12b1 0x2b7454d4b53809e)) (q (w 0x2a4c3e34c5990f2 0x31761b190149527 0x267a62fc7e9122d 0x271420484310406) (w 0x194c5498a570cf6 0x2504591858d0f5a 0x314c4e68c3f11c2 0x1a4c48b815b1392))) (q (q (w 0x1c4476e499f98be 0x1fac4f249cd811e 0x68a629c0e71647 0x31761c78e8518ba) (w 0x314c65bc7eb13bd 0x20c4754c53922e 0x1c443f18ffb05a6 0x314c623891699cb)) (q (w 0x1b3a4cfc99f18be 0x1acc35884810e52 0x96c71e8cc30812 0x4b42c689cf0e16) (w 0x314e0ac88b48d9f 0x330c490808f1251 0x83c12d86db1d0a 0x3172691c12d1456)))))) (q (q (q (q (q (w 0x282c0a1825b041e 0x4b469180e709ca 0xd8c4e68ce498bb 0xe4c1c788c3083a) (w 0x28e24e6c12d1fe2 0x1fa462e89cd04b6 0x267c48b815b0d9e 0xc0c3f5842a8d9f)) (q (w 0x330c1c786b106c2 0x273612d870b1c7a 0x274413784b70761 0x20c5a286f5059e) (w 0x4c42d58907117e 0x96c36d89cd01fa 0x16344e489cf0e16 0x28ac0738a388763))) (q (q (w 0x273450587e9120f 0x20c0af8abc9393 0x1ac245ac29f116a 0x1dec78d49cd9e1e) (w 0x182c45a870b0a42 0x282a290c5a70ce6 0x11a46604907920e 0x20c61489e505a6)) (q (w 0x277a234c7ad1242 0x3304041805d0bbe 0x236c0a184b10476 0x39c2728c351852) (w 0x28fa02ec7ad08d2 0x20c37a82cf1dfa 0xb043f18a1111d6 0x1742d588bf168a)))) (q (q (q (w 0x4c429089070e16 0x16344e480fd0242 0x245c4cf86cf0762 0x314c0d3405d82b6) (w 0x48445a42c19d0a 0x19cc305821b0582 0x17412d8259120e 0x245c0ad86cf0762)) (q (w 0x266c783405d933e 0xec628a8e7c8583 0xc5c75f805b0539 0x1c546c082cf071e) (w 0x1e443bf860d0136 0x2e947264469962a 0x1204599868b145a 0x163410d87670a1e))) (q (q (w 0x279c10187910c1a 0x3a640d580fd08da 0x137c02d805905a2 0x96468984b10762) (w 0x1e444948469047a 0x26c306877b0efe 0x169c02e8715162a 0x17648b815b0b8e)) (q (w 0x308a10dc73b0da9 0x1e4474943b195be 0x1ac401b8f0e88d3 0x1dfc1c7846d8d66) (w 0x2f4c48b45218ef6 0x94c172405d80ba 0x230c1c6839306c2 0x5342728b228c17))))) (q (q (q (q (w 0x317c48b815b18da 0x1f8c48b8c3900ba 0x82c33d405d922e 0x87e10f89c08d9f) (w 0x270410f80e718e1 0x1744dd815b136e 0x1ea43c789c2843f 0x22d63f689b88deb)) (q (w 0x13940a18ab51371 0x23ae59885a891b7 0x236c4e087150de9 0x2bfc04d88b5137a) (w 0x87c270805d1382 0x27042728c70843f 0x26f40ad89b7029a 0x17410f895f18be))) (q (q (w 0x56e02c8fb080bb 0x27ba10fc3130fa5 0x139602e83db07a6 0x28f237ac9390f85) (w 0x29b471148b58dae 0x241e02f8c8491b7 0x1744e083e11371 0xa2c500405d89ca)) (q (w 0x18fe31f898e89cb 0x245e39984990d6d 0x23aa333c66f0ccd 0x3f45ab466f890e) (w 0xb944f6898691d7 0x263e032818692bf 0x137a4cfc05f030d 0x26de285850f0aaa)))) (q (q (q (w 0xae24dcc73b0dad 0x12f470142b9851a 0x3e8428946598cb2 0x26f68018c069377) (w 0x29624e0c77b0d65 0x270e3298a0517fa 0x11ea4e4ca1319b1 0x163456049cf9786)) (q (w 0x27b613783a293a3 0x6aa502ce2f1281 0x282e306809b041e 0x2c8a508c75d1da9) (w 0x28e63a18a138fd2 0x1f1c52b84091781 0x29e44a2895d147f 0x80c4668bff0226))) (q (q (w 0x374452c8b570696 0xa7c2c687ad0ca6 0xc4416c4a6d93de 0x50c5368dc085b3) (w 0x2af651c89ef00ba 0x2cfc5528939147d 0x3cac07e85ab117e 0x1eb42c685c70b4e)) (q (w 0x88c6e98980947f 0x194c1a58a3f0406 0x25bc3f38673148e 0x28e455e829f12ba) (w 0x275a51fc9ef00ba 0x10c420482031e5e 0xd2c3e3867b029a 0x1eb43298a6d14ae))))))) (q (q (q (q (q (q (w 0x22fc55289ef148e 0x2cfc49c8add11c2 0x1f9c2c681130b56 0x28e44f7805d147e) (w 0x29b67ca8730947f 0x277c243840b062a 0x1f0c7768f1714ae 0x251417085a90f8e)) (q (w 0x80c56e8a791f4a 0x374407e88cd17fe 0x1eb42c68b5714b2 0x15d45e742e18ca6) (w 0x230464789df14d6 0x39744b98047129e 0x194c07e811702a6 0x4012460c14312c6))) (q (q (w 0x24e44ef8da70c1a 0x16ac61a8b3f096e 0x50c4b1858d1182 0x171c1ca82b913d2) (w 0x25744f8898d00ba 0x25ca460c143053e 0x39c5f389df1416 0x50c46089c506a6)) (q (w 0xa7c4ae896305c2 0x1da2170c9f100ba 0x26f439d856b0682 0x23844e28f170cee) (w 0x1ca40a1814d154a 0x31dc5ab88bf15ba 0x194c17081130b56 0x16344f887110f5a)))) (q (q (q (w 0x28e44c68a3f00ba 0x28fc3f58a3f0fc6 0xb862268c4080bb 0x23062d58adf0ced) (w 0x77a4dec16113ad 0x8dc1654a0b836e 0x13f41684a39846a 0x393a27ec28d12ea)) (q (w 0x26e225ec4bf097a 0x7427849b98962 0x2af606180de947f 0x2b0613f84bf1919) (w 0xb9256fc4b7141d 0xf3c15c4aff930e 0x2c560d981e28573 0x2cc60ac815f11cd))) (q (q (w 0x105a5e7c8230309 0x21ac2478bfd968a 0x1a2c7a983790922 0x8b2603c353048a) (w 0x544560422d8486 0x310655981fa9583 0x314e13a84b91919 0x33321d8c3b10ced)) (q (w 0x214c5fe4c5d8aea 0x91434f88f911de 0x18b25fec3530d16 0x401c4734c5f9e3e) (w 0x31c67558abf1256 0x6ac0d380851fc1 0x3112642cdc51662 0x82c7814c458416))))) (q (q (q (q (w 0x33963b98b32999b 0xeca691c4711d9d 0x1cec4964d81863e 0x36c63a386d69b4b) (w 0x99a6e2c22d06f1 0x3141724dd385f6 0x38362a3894a9c07 0x383e0a88275182d)) (q (w 0x2802717cef112b1 0x9943594e3d810a 0x15c36c4e5d8942 0x128412e8e8e9cfb) (w 0x3a3e47086769d0b 0x299a749cb1f13ad 0x26fa755cb072016 0xaec1be49bf9cca))) (q (q (w 0x36c62648db09ccb 0x283a75fc73b1a7d 0x260a767c6f70df2 0x2d44a549838676) (w 0x3b760f081e7036e 0x38ea71ec0911c79 0x1b8c7f64e3b8e8e 0x3b6417b86b09dcf)) (q (w 0x26e613789b89dd3 0x115277dc26f1355 0x368c172444d889a 0x3bf62588a6488ab) (w 0x37c2781d00303fd 0x1b8c6034df18dde 0x3c1e8018924980f 0x3c3e1e881610355)))) (q (q (q (w 0x62267bc3d119ed 0xb841724f1b80c6 0x3c7e11f837485c3 0x1692717c1431c5d) (w 0x101c07cc0f90c5e 0x314a317c36517f2 0x151479b4bf982a2 0x2dae2f98b6a98a7)) (q (w 0x245a786c35f1e19 0x1be46d849178e0a 0x2fae3718bea9b63 0x368a10ac2150bd9) (w 0x1be471d45ed8f3e 0x25f623a897c9b47 0x92a08dce6b0235 0x1e6c79a424b88e2))) (q (q (w 0x38ee2f88ea088e3 0x1ec2750c6e71ee1 0xf4c57e47b188e6 0x54e089815295fb) (w 0x2fd2305cff10c15 0x11cc44a4bf59fe2 0x150e1e98542912b 0x12f227ec70109f9)) (q (w 0x1e146c544bd88e6 0x111e1ca84469b17 0x105a5fec6e317f9 0x25f449f4417848a) (w 0x206e370881a927f 0x111a2a1c2130a85 0x1dc43a44478f9a 0x3c862aa86d290eb)))))) (q (q (q (q (q (w 0x3ca2795c4ab0d6d 0x213c20b4f2f8c22 0x2142864f35968a 0x3dc665586c89e6f) (w 0x208a7cac58d0bb5 0x6dc0fd4b6396c6 0x3f4e12183789f63 0x5344d187731919)) (q (w 0x62402f85089347 0x3f8604481a49fb3 0x1a3c378874d1b71 0x36e60d981dc8e9b) (w 0x12aa7f1c6532019 0xeda7f3c4f70a6a 0x37c27f5c77b0f12 0x18ca76dc68f1db6))) (q (q (w 0x10c43eb41c38386 0x1b5c3c4873b077a 0x173425881430db2 0x1e7c5358aa517c6) (w 0x3d0c7754fed8ca6 0x3bae16f87491d2a 0x3c009800908fd 0x3fee03889589fe3)) (q (w 0x1dc64cc2451931 0x2a465488184a003 0xd5c0a38d8306f1 0x16540a38a909b07) (w 0x298e53181849523 0x13440b880811f9d 0xeec0c25005852e 0x328c01a85c4a00f)))) (q (q (q (w 0x8dc1dc50098952 0x15447b342398472 0x1e7c11c8f069ecf 0x2ac09c81e69e0f) (w 0x403606181fea017 0x404634786f31725 0x30c0ff855701bd 0xc6618c82e4a02b)) (q (w 0x324280cc4db0dad 0x10c439d86d71516 0x3fb43b68a5d0fa2 0x2a94535879f0ca6) (w 0x11fc23d89749923 0xa3437d8c909fdb 0xd561aa8376a037 0x2baa6a3c5951a8d))) (q (q (w 0x3d641cc89b99372 0x2c4e0938b12a043 0x351a811c1271401 0x3b941cc85cd086a) (w 0x351e0a68e6b14d6 0x5345358aa52041 0x1bf464f50218ca6 0x17342ca8dc4a04b)) (q (w 0x9d473586530866 0x4082813c3530746 0x26455e50298dee 0x40b602485d0a057) (w 0x149c007801308f1 0x170a817c4a90946 0x2464a801308fa 0x172a64ac527001e))))) (q (q (q (q (w 0x2452239c47308ea 0x174457589990aa2 0x19425c8a6488eb 0x3f2e3fb8fca922b) (w 0x245278dc14b1e35 0xc5452e49158296 0x11d623a8aeb0b9a 0x262e122823f1315)) (q (w 0x5341cc902d1a8d 0x194c5cf4a5d94d6 0x166c293847a973f 0x134424f84970b3a) (w 0x143428785bf0992 0x11f26a3c6fd0c02 0x167436c8cb9046e 0x171401684fb0f0e))) (q (q (w 0x1bf43008d470b7e 0x2a9423a4d478f22 0x2d3c559447594d6 0x262a22ec22708ba) (w 0x3624c5ce6b06a6 0x40b62568033005a 0x40c632b85930b99 0x2fa27afc5951ebd)) (q (w 0x362819c43504e2 0x23c57140d9817a 0x14d42ac800e95c7 0x349e0a88d26a06b) (w 0x11a2492cb1f1249 0xd4c7c1503787ca 0x61415d8e26a073 0xf7c04d8b5ca077)))) (q (q (q (w 0x3b6e3778edaa07b 0x7fa242c5710909 0x30480a81f7171e 0x40fe0a68c44971f) (w 0x41064ac8073141d 0x214c4068d7d1d91 0x9145fe8ee711f2 0x23e613b83530dc6)) (q (w 0x2c125fec77517c5 0x2c161da83b704de 0x29c453590271dc9 0x3b9641288231652) (w 0x26aa813c30b10c1 0x62a47dcaa311f6 0x410e0858e659cca 0x13ca5e7c399179d))) (q (q (w 0x1dc47b84b7f96fe 0x1b627b8cc8d0746 0x3b9443a49ed93da 0x3dc2772c14d0ca6) (w 0x2a8a4d1c9a30eea 0x4d4534504584ee 0x91c24586a094d3 0x15e428642478dce)) (q (w 0x41260a6903aa08f 0x9dc4d1c14d1345 0x9dc25b89a2a097 0x393e2c98e4ea09b) (w 0x3cfa827c0eb027d 0x2e241d044298852 0x149e293847ca0a3 0x4132829c0fd030d))))))))) (q (q (q (q (q (q (q (q (w 0x1540ff504d8dca 0x3cde3018f36a0ab 0x9e06e8301004d 0x2a3282bc33b05c9) (w 0x25c2874a8d840e 0x180c2de50598c06 0x32e4070505b893a 0x3d261ea8f48a0bb)) (q (w 0x3e8282fc07d0345 0x3d7c7db506180d6 0x1ac6024f5f88e6 0x3ede0358826980b) (w 0x2a945358f2d0cfd 0x226644c8ec89e5b 0x225280bd0170fa1 0x172e2e585cd008e))) (q (q (w 0x2e3a831c6f30a1d 0x40f44c8433b8676 0x15c42894991846e 0x3eae0a78faaa07b) (w 0x28ee38d881b1475 0x2a8c42d83130985 0x27b2189ca3b1036 0x38d2261c4b10b92)) (q (w 0x40440045c9829a 0x15ec55e49ed821e 0x211e44f88468af7 0x227e386849d0a11) (w 0x3263a580c9064d 0x3a9a159c4b70565 0x4bc2df4abd8266 0x143c02885049c6b)))) (q (q (q (w 0x217425f87fea0cb 0x15e42bf8008a0cf 0x371e0368dc6a0d3 0x41ae0a584bf0ba1) (w 0x143a45ec8bd0d91 0x10ec542506d8586 0x347c64d87fe8877 0x18c25f8a64950b)) (q (w 0x164c5d140638296 0x1ed421987d49937 0x41be31386428f6b 0x41c626687010db1) (w 0x2cca839c5fd1d45 0x1b9c24384910eea 0x3dec1d94b33848a 0x334e09e8cd29ef7))) (q (q (w 0x363a83ac7eb13d5 0x1d1c6794d8f890e 0x41de5ce85aa99e7 0x1b4a83cc1130309) (w 0x104c608507b8dfa 0x391283fc20720fb 0xb6c28a857f0e46 0x3e761388f9ca103)) (q (w 0x2af62e28abd0b79 0x1372841c5330151 0x136a842c5e70cd6 0xee43a385d91786) (w 0xe8a5e1c6d50db2 0x4040878f9d169a 0x9f44e4508786a6 0x39c4f1427d886a))))) (q (q (q (q (w 0x1b4c02d82989393 0x2cac60450898daa 0xf1c59e4b2b822e 0x115e1918456967b) (w 0xac2845c05b0779 0x91403b89ab0616 0x357e2438d5ea11b 0x423e35882fd1db1)) (q (w 0x78c0f0802f016d 0x155400784dc805f 0x367e03b8d9ea123 0x4440c5801f0b61) (w 0x238456e88e9105a 0x127438686b6a127 0x9fc25f89a2a12b 0x16241a380e09347))) (q (q (w 0x1a3c37886d2a12f 0x56449150998f22 0x1872491c0970122 0x16c7a2461d8882) (w 0x104478f509b9da6 0x9946618ca29e3f 0x385609d8e14a13b 0x427e23d847d0bc1)) (q (w 0x4286406893b1b4d 0x68a851c6f10d65 0x15d45dd50a58142 0x145429a8e00a14f) (w 0x10a61a984289c03 0x26ba854c7210ed1 0x1dc47c350ab802a 0x8ec36c4f879666)))) (q (q (q (w 0x1c0c72050ad846e 0x1c00888e69c83 0x32ac82250af801a 0x1d5436a50b19e9e) (w 0x8dc0068ce2a167 0x8d43584ce38476 0x42145b550b58476 0x17cc2cc87a102d2)) (q (w 0x41c08c8154a10b 0x153c565415586a6 0x3ed60838fb4a16f 0x11ba85cc5910b55) (w 0x1fac85750bb869e 0x8d46ad50bd9342 0x192c6b14d5b8476 0x42fe2aa84dc9ac7))) (q (q (w 0x10be11d8235085d 0x19da860c4b30ba1 0x44c7c34885910a 0x21ac79a88709f0f) (w 0x2fdc7114f3586a6 0x430e7a982ac97ef 0x29ca838c79d20e1 0x256c85783d5025a)) (q (w 0x18f470a495b846a 0x5d422083bc8c7b 0x58c5a14a738f42 0x4443ff4b438bee) (w 0x17c42e041038206 0x3d4603b8f509c2b 0x43163c886fd0c59 0x173a863c6010b79)))))) (q (q (q (q (q (w 0x1dac33750c98eda 0x4cc2e0466f8eda 0x110c02b8caea197 0x1f0a866c35f077e) (w 0x4043fb466f8cde 0x433e04080d88fef 0x2fde2c68bf714cd 0x1aae72f86ab0b81)) (q (w 0x30be617864906f5 0x16a2595c4131655 0x2b6656e8a6115b2 0x291a730c7111cc1) (w 0x1e4481250d19872 0x434e2698cf2a04b 0x327286ac05f0a19 0x12747534c9d84ee))) (q (q (w 0x3842ad80d6a1af 0xaec0c4455b844e 0x303a86cc14d17ba 0x435c72450db8e06) (w 0x4376834850ea1af 0x3dc613b84b71ee1 0x2dd2864d0c90f85 0x62286fc6510ada)) (q (w 0x4386032827f16c6 0xb9270ac5991c29 0x40ba871cfc706ca 0x28742f386210aba) (w 0x1782872c79d0b32 0x439e3ce86d30ac6 0x62267ec07719f9 0x18b2874c065008a)))) (q (q (q (w 0xe744d54e7d9cfa 0x18e4004439d80ee 0x1a2c24850eb8c82 0x42c209837ca1db) (w 0xe962ce83a4a1df 0x15da878c40b1f39 0x152e340867b0a96 0x64e0ef819303cd)) (q (w 0x3c12140c52b0501 0x9148764f058792 0x43ce32d8ea4a1db 0xeba851c68f2145) (w 0x199481750f58bfa 0x432e24f90caa1ef 0x16fa87cc7610a1d 0x9dc5a350fb8c72))) (q (q (w 0x2d1e371868b17d6 0x3e0c5a3848b1e69 0x16547274b4786a6 0x39243c386b29c9f) (w 0x43f6300849d0e12 0x2e445c783171f9d 0x4a42df4b8f817a 0x1dd463a50ff8b3a)) (q (w 0x1b3484c476f8ede 0x11ea366c68f1c9a 0x137a63ac03501de 0x3936001809120c6) (w 0x418e28a851f0c8d 0x34fa0e4c1c90f8d 0x131c0044de59bca 0x367c33f497192e2))))) (q (q (q (q (w 0x3d5c65385d08cff 0x692653c14d14d6 0x165472d4d9f8256 0x27f22cac35b132e) (w 0x239447b499780ee 0x5cc0b6909e9cb7 0xc09f509f943a 0x440e26c8e1aa203)) (q (w 0x34d25eccbd90ced 0x1ea2882c433086a 0x10247be51078f22 0x26164c28a56a213) (w 0x2612885c1b703f9 0x772886c653029a 0xda407d510f836a 0x1794315878c81f7))) (q (q (w 0x1e32888c0eb01de 0x170431290e501e6 0x1e742cc91110b7e 0x1e7486940f38d1e) (w 0x43963998fd6a1a7 0x401c3405111a05e 0x444e00280f2a00f 0x44560ba87a10bd5)) (q (w 0x445e03680651335 0x44660ba821303f5 0x1e4c2fe81631d49 0x17c42cc85e0a237) (w 0x1cd47eb511d8f26 0x155488e8642a23f 0x296a890c5370a3e 0x304013481d903a)))) (q (q (q (w 0x3762013c337043a 0x1bbc8694a5b8122 0x405e80b87d49bb3 0x15b43e8855109d9) (w 0x1f406c50d38caa 0x13d40218494a247 0x15b433b404389da 0x1f9c39151258caa)) (q (w 0x136471f47238ed2 0xd9c0b783b89c7f 0x132c44f51278f42 0x49c2e1489f810e) (w 0x1752894c49d0b3a 0x194c39e8a491f3e 0x33d60998cf49f3f 0x1794258864b1775))) (q (q (w 0x3ac23d512b8bce 0x39a688e8e6919da 0x1664896c1731c7d 0x44c60df8c7ea25f) (w 0x352c18a8fd1086d 0x21a444587ad0faa 0x440600591009117 0x3d8e2de8f630c65)) (q (w 0x39d2505c6391415 0x34f433d4e758416 0x44d60e08c7ea267 0x37289bc41b08dd) (w 0x106c6355139817a 0x35aa19bc337174e 0x39a43934c6b8952 0x1c9e2cc85f11c56))))))) (q (q (q (q (q (q (w 0x302283ec7ad20f9 0x203408b8b9d973a 0x44ee4708add11d2 0x12aa89ec9690b7d) (w 0x428a019c0330a7e 0xafc16186d909f6 0x13ee3c8868f0e12 0x2ad23fbc10f0fed)) (q (w 0x194c796513f82c6 0xfd417c83189e5b 0x179c27f8dca85f3 0x160486743199ca2) (w 0x2e9c21e8fc289ff 0x9bc10d45818422 0xef40e981f68437 0xc4a7e1c365036a))) (q (q (w 0xc547bc43138d72 0x149452b90171fa2 0x42a2292c7ad0cae 0x30f477585150aaa) (w 0x24b43c48d4f066a 0xf6c81287110806 0x35a47cf4eeb8f22 0x29242e8848b0b26)) (q (w 0x2ec447f8d590d42 0x194c4a0894314c2 0x1b843db84b70d16 0x3e7c2458a3e9ad3) (w 0x17446ac80450b26 0x1b845518a491036 0x298432984b71ad2 0x23fc5da8bb11282)))) (q (q (q (w 0x259a40dc68b1286 0x2ec43618a3f991e 0xfbc1cd82309547 0x1f1c1b8802101ca) (w 0x296425f85ab11ae 0x39ac4b386c50b1a 0x29e456e86530f5a 0x2a8c47f8bb11282)) (q (w 0x1af451f40219286 0xe6c1b782308d7b 0x1f1c24780e507de 0x12fc35085ab11ae) (w 0x1b14010858d14b2 0x39ac55186bd12ce 0x298456e86530f5a 0x23fc5d8894114f2))) (q (q (w 0x46a010c68b1286 0x3941b7848f039a 0x16ac46b85a90f8e 0x163433d8a59097e) (w 0x29e456e89670d92 0x250c47f8bb11282 0x46e345894511ca 0x46c4b3858d1105)) (q (w 0x2b7432987ad0042 0x206a010c94114f2 0x39ac35c80211476 0x124a010c94311fe) (w 0x3f1208dc4db0aba 0x2d82118c79f09a2 0x168c5ca436f8b46 0xe341d688028737))))) (q (q (q (q (w 0xc8c1de43ef86be 0x124e3cf8293189e 0x1af60098cef09b5 0x2c34789510abe) (w 0xe32362c5a30b42 0xeae1af83f50756 0x12ac40dcda30025 0xe1c35986b10a7a)) (q (w 0x1a3c3cf862f19ba 0x16842ce8783000a 0x1b5207ac5a301ea 0x3c407a83ab0d8a) (w 0x1af2078c68f0f3e 0x1b541de855f02de 0x10043de800b12a2 0x1a3c1af80f10f1a))) (q (q (w 0x14f440d40f58f3e 0xe2423686b30d62 0xfbc09480eb19ba 0xfec3de840101ea) (w 0x1e7c078878d080a 0xb92078c35f0d1e 0x4434782931bda 0xe2476140f581e2)) (q (w 0x3ac24983b905ca 0x3d4078801106be 0xe420b7c79f0d1e 0xeae13086b10606) (w 0x3c407a816f15fe 0xd7c347879f0022 0xb942d28ce081e3 0x11b439a851f0722)))) (q (q (q (w 0x99472e86b109b6 0x8dc14b847b0006 0x1e7c36a86d3189e 0x3d6078835f0d1e) (w 0xdc236823108f1 0x1a3c13083ab0d66 0x3ac20b7c0f106be 0x1e342d285190956)) (q (w 0x254402c83bd0802 0x1a3c3cf8231052e 0x8c607a80f106be 0x1a3c11884791d61) (w 0x5bc17280f501e2 0x8c41328ebc8463 0x136a118c0f50d1e 0x254402c847b1cba))) (q (q (w 0x8c414987510926 0x3d4078835f0d1e 0x8c411a8ebc8463 0x338a07ac68f01ea) (w 0x303c00742319ab6 0x10043c6859b205e 0x1b4426d8059077a 0x17b46f682e506be)) (q (w 0x1e7c07a82310d1e 0x328c23c43ab8e8e 0x35dc75843ef8d66 0xeac36c829707de) (w 0x3d411880f10d1e 0x9941f743ab8f3e 0x1b54369829708f6 0x3d411880f10d1e)))))) (q (q (q (q (q (w 0x127475842318f3e 0x1a3c07a82310756 0x1abc3aa86d281eb 0xfbc1328d7708f6) (w 0x8c63cf868f01e2 0x8c411b90b32169 0x3f12118c79f0d1e 0x2211bc79f09b2)) (q (w 0x3ac423c84a70e8e 0xa4c0b782e51892 0x1e7c36c86d3215a 0x8dc11880f106be) (w 0x11521d5c68f01ea 0x1acc25380091892 0x1e7c0b7847b04ca 0x8dc11880f106be))) (q (q (w 0x3d41d584d30d1e 0x8d42178e7081e3 0xeac26680f1000e 0x1a3c07a82370462) (w 0x99425386b481e3 0x3c637780f081eb 0x2c7c2ef826113b1 0x8c601986b482df)) (q (w 0xeae5f381170c91 0x44021f7d02f0d5d 0x166c2e085bd0c72 0x151429f8df48803) (w 0x124e1b288ca88ab 0x169609181331401 0x99a317c49d223d 0x18bc6d185051c9a)))) (q (q (q (w 0x180c3479011093a 0x11ec23c88908c93 0x1af61f688188d6b 0x1b162608847045d) (w 0x1d4628a85190ce1 0x206610c83d508dd 0x206e6028f1b1335 0x417a366c6f10d99)) (q (w 0x8bc1d1484782be 0xc546a5422f8742 0x18ec4a5488394ae 0xbd484148918c6a) (w 0x232e3c990f485eb 0x31d2366c6b90d99 0x199488d48d7846a 0x25461b4913091ff))) (q (q (w 0x248a4ecc43f1679 0x4f484e4923809a 0x28fe2ff8af29477 0x41ea30ec1750c39) (w 0x1bbc6794aa38f22 0x5be21f816e95e7 0x427a57fc4d321cd 0x1b941594b3d8f3a)) (q (w 0x5960b28f048567 0x44825b0c4412231 0x104c1d54b958aae 0x1af638c86bc8757) (w 0x3672362c0490d89 0xd4c20b4be78e36 0x196639e8658882f 0x437a29ec53d1c01))))) (q (q (q (q (w 0x1b9467e4c0f8966 0x2b662438ad8989f 0xcda63ac6e321d9 0x11cc4cc4337844e) (w 0x26660808d8288e7 0x3dc25e7c14d179d 0x4345c24cdd8dca 0x2f0e3cf8bc2970b)) (q (w 0x552670c14921c1 0x359444541559cd6 0x2c060938b009117 0x1c7c38e89bf13a5) (w 0x64c17d81e68e3b 0x6f421d41939d82 0x43920dec7bd0836 0xc5c844443b8932))) (q (q (w 0x2caa38fc7690daa 0xd34815476f8ede 0x305418b86d4937f 0x273218bc7970f02) (w 0x27363478ff504b6 0x246c2898657202d 0xb6c66847b38f66 0x6240a4901293a7)) (q (w 0x144c88b8cd18316 0x3e2a677c6551a7a 0x1b403288012026 0x2c7c1da4cd199a2) (w 0x355c1544cf3877e 0x2ab62098aac8553 0x282267ec1311f99 0x43f45118a2d209a)))) (q (q (q (w 0x12a409e8e152146 0x135c5794a2d84ca 0x1e4434790db001e 0x13fe05884fe95e7) (w 0x106c6abc0af03c5 0x12426b4c4451566 0xab479a801f0036 0xd4c13b8f5317ba)) (q (w 0x3a2a00dc2450d16 0x3f9c38f4491824e 0x1e74369826504b6 0x1bbc7eb8df10d1e) (w 0x360e1ed84688e3f 0x4460358111030d 0x1e241b28fe905c9 0x38061f68be69b3b))) (q (q (w 0xa06279828109e1 0x1432279c20f1f61 0x1b9c7a34e4d857e 0x3a2e65c8b209ce3) (w 0x105a6cfc0911b3d 0x21e45948ec9021e 0x240643e8901109e 0x1dcc6494eb18746)) (q (w 0x9147c38b331192 0x33945964c938226 0x6dc31b863299cb 0x166c31a8e128c67) (w 0x384e18a885c8c6f 0x2f0a761c6c315d5 0x3cb227ec28d09fa 0x2f0e411882d11d2)))))))) (q (q (q (q (q (q (q (w 0xb4a782c0af212d 0x32a44614f2d84ba 0x3dc602c8b909e8f 0x123c5358f5f14b1) (w 0x2eac7648b2d10d6 0x9141a9858d1c1e 0x2eae26d862c965b 0x1ea279ac48f1e69)) (q (w 0x13347b54f79878a 0x20463ba88109ed7 0x348a7c3c217108d 0x16c42d5858f0b22) (w 0x6ac33083249f17 0x59c2fd8ea89f3f 0x2d661af8b589d53 0x18b27d8c2e9055d))) (q (q (w 0x1dc5264fc58dee 0x614830818a949b 0xc142a287209fa3 0x3f9e32988828a8b) (w 0x35ca703c6fd1c0d 0x12942e24d738966 0x335666a8f54a04b 0x25da1a3c34720ad)) (q (w 0x147c3214f558e56 0xac5c9502b8a2a 0x18b282bc7871d4e 0x1e327a1cf431972) (w 0x3e5a07bc0f901ee 0x334428940f991c2 0x3e652280f899a3 0x315a64dc64d1935)))) (q (q (q (w 0x315e48785130e62 0x203a82fc6bd0f8d 0x1b443f0480f815e 0x4ac7f046d18bd6) (w 0x19dc29687c28257 0xd3c2c48d288fc3 0x27646ce83b69a53 0x3cb60498f2c93b3)) (q (w 0x3f862b884831f35 0x331a677cd0b19dd 0x13c14e4305860a 0x342e03684f4998f) (w 0x3e124c7c149131d 0x32f42ef4f858ac2 0x101e3de8406997b 0x39661b181211cb1))) (q (q (w 0x2dca830c7eb144d 0x214c1544b738f5a 0x389a154c2711102 0x177c632507b822e) (w 0x4766be811c8bbf 0x37b26a4cd4910c1 0xe4a841c68f0dde 0x3fda763ccc11d8e)) (q (w 0x12b27fbc41b066e 0x170e2df85c30c02 0x106a5c3c639170d 0x75610881d51baa) (w 0x106a6eacc591e7d 0x44446905097888a 0x38fe0b38e3ea13b 0x3ad24c4c98918c9))))) (q (q (q (q (w 0x172a1e1c35f0786 0x2f6a2e5c6531f72 0x2b742098c090eda 0x377a75ac68111c2) (w 0x1b0c7ac4ddf810a 0x3b2479a8c748d87 0x1c44304c7586a6 0x3ee609c8aa89e6b)) (q (w 0xb62593c113164d 0x10440c783a31f92 0xd4c713814d1e7e 0x232440688810b1a) (w 0xb660898a9b117e 0x3902758c2771d61 0x12747248b93006a 0x3cd27e4c6010e1e))) (q (q (w 0x1c6417690330d4a 0x3d4c480801b055a 0x91437188f91bfa 0x40fa480c27706a6) (w 0x194c0a683991046 0x1d5e3ab8ee89e6b 0x3bb2366c7450d99 0x3f4a3a2cf1f16ca)) (q (w 0x2d5c4648fab101a 0x16347078fb51536 0x14b43984b6586a6 0x3a3a774c8c118ee) (w 0x3a3e3988fa50a5a 0x15bc2b98ae9127d 0x1f0c5ea820d126e 0x41c08c8e8f1dae)))) (q (q (q (w 0x2d9441c890b1dd2 0x1eb432987451c1e 0xd4c2c68b2b1cd6 0x46421980789217) (w 0x31d47a98bbd0b2a 0x91413b868b0dc6 0x34947bf407986a6 0x18c42608ef50aa2)) (q (w 0x1d1470788a100f2 0x16347358353165a 0x2d5a03cc6530f5a 0xc6c14e48a18226) (w 0x2cae3ba8c96927f 0x26bc4d282d91359 0x1dd457249a59362 0x44c83c8c97104a))) (q (q (w 0x2b963298f94935b 0x102c18a80471ae9 0x41c08c8d050822 0x1eb47be8edf1ba2) (w 0x16343298ae5174a 0x37443b68d04965b 0x9dc5e74b658ca6 0x2f3e85090ee974b)) (q (w 0x18ca692c3531d61 0x2d4458b46338cba 0x35ea32ec7b90cc6 0x132c282452f8a5e) (w 0x198e71988b28997 0x2d46090815d1c8d 0x15960fd856503ed 0x3c6c33d80e50581)))))) (q (q (q (q (q (w 0x82c62289c7199a 0xb061df8c6481cb 0x1c821abc3571eb9 0x13344ab43bf8a82) (w 0x1341d94d758df2 0xb6c3904d7b809e 0x3c1c1a2846e8e43 0x38ce1e4844102c2)) (q (w 0xc9a433c86718c9 0x10da05fc291017e 0x106c65a4e47910e 0x32d610983390ff2) (w 0x14b42bb835d0e61 0x97e12f8cfc86bb 0x391a747c0290a39 0x1640ff4e4790aa))) (q (q (w 0x2ec45fe83749d63 0x3c5c4a38943101a 0x2f965f285b097fb 0x1d7451c8d9d09f9) (w 0x1a3c37885ed079e 0xe6e1cd801289fb 0x398a51cc5f91c95 0x8dc6bb83670b42)) (q (w 0x3c5a6cec6f10d1e 0x36744f1858d140a 0x12ac16e85190f7e 0x1ac476c84810072) (w 0x24b439d87550d5e 0x1a3c73989f10de2 0x28163f589e101e2 0xb9227ec4fd177d)))) (q (q (q (w 0x79c0f080af080a 0x2efe8058e410b72 0x2efc2048bc91db5 0x36f431c894f1a22) (w 0x41fc53c88e512e6 0x3c5c3298941128a 0x1cec3c885f113c6 0x1d1c84e859b131a)) (q (w 0x1eb463286f1125a 0x2efe3478e7313e2 0x253c688905d08f1 0x25cc6de86390922) (w 0x194c4a2907f11ca 0x2f263d6898d1e2e 0x272c11b80f31aed 0x1ac484784a91792))) (q (q (w 0x32943aa875b0d5e 0x3ae484e8963177e 0x31943c889df140a 0x27c43a385ed0e76) (w 0x3c43ab898d1ce6 0x1bc4347892d09fa 0x179a502cc6d0fd6 0x13342cf83ad875a)) (q (w 0x1e442fc8e0b1e02 0x2f260898a9a977f 0x2f244f0859b1f91 0x278c78b894115ba) (w 0x10ec4b18d21177e 0x27c427e8a051d76 0x319473987eb0e8e 0x24b439d8c6d01e2))))) (q (q (q (q (w 0x2227ec6f10d1e 0x188c73144a7894e 0x2792502c7bd0c47 0x13f45094bbf8fd2) (w 0x2e865d085d089fb 0x277a5cdc3d11735 0x34464f389e11926 0x3eba21fc43f19b5)) (q (w 0x21cc59f887111ea 0x19fc6b18b7e99b7 0x2dfe03b912b0286 0x33926b1c01518c9) (w 0x3f7a599cb330ee2 0x82483e4ce58882 0x36763c38ae69aef 0x61c52181471f95))) (q (q (w 0x344668889629c97 0x269a76dc29f1759 0x194c1d84ef59a22 0x35c442243b18b1a) (w 0x3ddc4d5832d1f82 0x203453c8bb1211a 0x251c4a0894310a6 0x211603b82450dce)) (q (w 0x1b5a775c7491dd5 0x21c147850d0eb6 0x1da27aec4d107ce 0x1c8660982990e42) (w 0x44c4f8818f13c5 0x2a6c49e8f169827 0x3e9608989f113c6 0xf2e5c183cb1736)))) (q (q (q (w 0x3ebe33d8f9719fd 0x284c3c880b30759 0x91459943ad98da 0x3242599c4870dce) (w 0x22b445188531df6 0x5c7d084749df7 0x405c14b891b11ce 0x194c35c8aa51922)) (q (w 0x35c44304fc193b6 0xcb46b888129f93 0x21ac8468f770506 0x21b47e089311092) (w 0x12cc25c907f12e6 0x1eb44f586b90ca6 0xa0e12286e700ee 0x38ac3a390eb12e5))) (q (q (w 0x192c47386d720fe 0x447454b8e1b075a 0x12c414189cb0b32 0x284c3d689e70dee) (w 0xf146328d110f4e 0x5ec27087eb18da 0x43ac715481389fa 0x1d1c26986d69c37)) (q (w 0x239c093869a9f97 0x104c821505d9c36 0x392a821c9731902 0x371c725c8231092) (w 0x3f44e58efb1922 0x417434d82972206 0x276c37b86b91c36 0x138468887a70dce))))))) (q (q (q (q (q (q (w 0x914821881302f6 0xf1463284fd13ce 0x284c3f5807718da 0x1cec4228f16a0bb) (w 0x1e1c2cc892d1396 0x279c37b86b90b16 0x344450987ad13d6 0x1fac63683c518ca)) (q (w 0x211627e817b09c2 0x17047e080fd1c95 0x13c46e3848110da 0x1dc4ed86b91df6) (w 0x3f2a725c2450dce 0x151c72589cb075a 0x204c821884520ba 0x1e9c6328d11048a))) (q (q (w 0x279c63686f7078a 0x5ec3f587ad09fa 0x204e03b8a1309c2 0x384a422cca91a9d) (w 0x341469d84151a3e 0x304469f8915149a 0x276c4b98c810fb6 0x1f6e32987ad13d6)) (q (w 0x3f22422c35f1089 0x21ac8468f77065a 0x21b47e089311092 0xa0c6b98d6d0aea) (w 0x211463282451df6 0x1bdc20189e30fb6 0x1eb44f5898d18da 0x279c37380771426)))) (q (q (q (w 0xa0e40984fd0fd6 0x543d485c70c21 0x204c1418ef518ca 0x19cc37b84fd0f22) (w 0x13840bd87eb1426 0xc545f34283853e 0x39840b58d988fb7 0x194c46f8dbd129e)) (q (w 0x100c15c89e32036 0xdfc509898d0dee 0x1fac14189a7079e 0x1bdc797481398da) (w 0x21166368a130ce6 0x8dc3ae8ed508f5 0x284c37b892d12ea 0x245663683cf224e))) (q (q (w 0x17647f68a111675 0x1e247948eb3161a 0x204c4229127122a 0xa0c4d3837f079e) (w 0x263463686f709c2 0x381a141c17b0fd6 0x34843ad88e70936 0x167c49682371b46)) (q (w 0x284c37b87910f0e 0x31b42668a970fd6 0xeb436b42378bf2 0x239c4ab875b220e) (w 0x133454b82371b66 0x1fac63686f70bf2 0x269c6d780e4846f 0xae441188bf11be))))) (q (q (q (q (w 0x40140b88c91129e 0x263463686f7052e 0x27ac27e89e713b6 0x277c11b89e31426) (w 0x3f9a072c7eb0506 0x15445f388bf154a 0x2c9c20882b98816 0x319431883cb1792)) (q (w 0x1e4435c87a9078a 0x284c3f18c6d0dee 0xa0c4ef823713c6 0x2c9a1bfc7eb13c2) (w 0x18c45e48fa50572 0x295c49e8a9a8573 0x294c5fa843101fa 0x3c1c17382b918ca))) (q (q (w 0x3d1a15cc6530d72 0x3194640887706be 0x5ac6098dd111ce 0x26343f18c6d0286) (w 0x1fac4f18a130b1a 0x3941bf87a70572 0x1f8c636879113c2 0x8dc4f18a130ca6)) (q (w 0x3963f5828313be 0x38dc3c38da321d5 0x237c36742b99f72 0xa5c8028c91129e) (w 0x25cc15c886d11ce 0x327c1e28c6520fe 0x278c3298c6d0dee 0x18043d68a13046e)))) (q (q (q (w 0x1fac14189df01ca 0x2be44b140e58f22 0x1fac63680e51736 0x220c70087c6846f) (w 0x2a9449c8a571e2e 0x308c39688bf167e 0xec42c6856d184e 0x278a141c7ad0ca6)) (q (w 0x8dc4ef828320e6 0x2e6c4b18f271706 0x13f435c89e701ca 0x1fac6368a130dee) (w 0x54e023815281cb 0x1fac3f180e513e1 0x8de3c88dd681cb 0x153c261835b0f61))) (q (q (w 0x329c52181111c46 0x232445f882d14d6 0x163435c8c590b5a 0x1d6c2864111829a) (w 0x2894862804f052f 0xdfe34780e5072a 0x21621d6d06f03b9 0xcb44648f1f0552)) (q (w 0x1b9c1228c2319b6 0xb449442a986a6 0x1bc434789cd1fea 0x158c34186708763) (w 0x125c29b8fe48797 0x13f641588f08937 0x16b61b181290721 0x1f1a341c3e108d1)))))) (q (q (q (q (q (w 0x17c42de46cf8ed6 0x43045c047a78b32 0x25cc6408b848f63 0x104c27e85c89027) (w 0x25cc64084fd8216 0x211670d869a8b93 0x21de00490eb2049 0x142c36b90350a19)) (q (w 0x245612d8ec691e3 0x1a3c6ff825b1d79 0x25d607b82009253 0x2f4a4e5cef91449) (w 0x1bfc3c88b83183e 0x28460738c46939b 0x28444ef4a4381ca 0x40dc30687eb01ca))) (q (q (w 0x1fac4f18a13139a 0x5560228154939b 0x27363f589cd12c5 0xd4c1d08155073d) (w 0x27344ea8bd282ab 0x273614f895d0dfe 0x43c2331c66318c9 0xdd44eace6b0822)) (q (w 0x272646589c89423 0x3840c9819b0f51 0x25cc4f182210bfa 0x1d5c1a98b7301ce) (w 0x30e411e89c918ca 0x277c4f086b10a76 0x1ccc87284551ce6 0x1a3c6ff843b213a)))) (q (q (q (w 0x284c4e680e50f22 0x161428c85150dee 0x300c81988608337 0xcb47ce88791096) (w 0x41c08c8ad90e8a 0x1b9c59987ad19b6 0x3dac3f189df1872 0x33437b89eb1cd6)) (q (w 0x115612280e506a6 0x2ccc5fc8fb50551 0xaa62c683531cd6 0xaa61548079188d) (w 0x269c509845513c6 0x115607289cd13d6 0x2c424891230a2d 0x2dcc4b982210c82))) (q (q (w 0x278430287e31872 0x3941a9824508aa 0x16144e689a7215e 0x277a3abc19b13ce) (w 0x278c61c89e10506 0x232c3f18f2715f2 0x284c35c8c6507c6 0x1e1c5d549c98dee)) (q (w 0x18142e08e1520b2 0x27840018133094a 0x279c4e484550eae 0xe543c885850336) (w 0x145437b89cd01ca 0x145c3c38e8a8337 0x4bc24885bf10ee 0x9145b989730c82))))) (q (q (q (q (w 0xf8c4f38c3906a6 0x1814793909d0fc6 0x145437b80e50f22 0xaa450944558a32) (w 0x3944e689eb134e 0x1e1c0ca85e68553 0x1e4473684cd1bde 0x6562fe80e5072a)) (q (w 0x1d5e62e8ad91149 0x6544ef8c0d0dce 0xaa44f185fd0f52 0x66c4a786f70f22) (w 0x284c857845513c2 0x27344d382450d26 0x192c07e8884832b 0x83c2fe8b3d0326))) (q (q (w 0x2dcc073897313c6 0x14ec61c8575047a 0x39cc4ef86b10902 0x10ec39990e5094e) (w 0xd4c0ca89e70d1e 0x145437b80e506da 0x27840cd894f0a32 0x42bc4e689a708aa)) (q (w 0x39c4ef41939426 0x1f8c57c89e31872 0x64c63283e31196 0x284c072845513c2) (w 0x1bdc4e689a7215e 0x21842ba8f7e8327 0x214c1228e71065a 0x25144728947101a)))) (q (q (w 0x37fc3a38f42832b 0x17c0ca89e70d1e 0x4bc10781a51e3e 0x25cc0a18271101a) (w 0x2f5c4c28bbd128e 0x269c1ca879114ae 0xd4c37b89eb139a 0x30e432987ad07c6)) (w 0x3c9c07286050fc6 0x278c4ef8a4313c2 0x1959426 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,8412530502476195242009),(13,314468205850280745918492221481),(16,948327659004252305221149712408),(19,62871669760841434258440337),(23,544755279439118145865691381904),(25,116561655931021),(33,6653437518339196800118881595760708),(46,761166618121920597),(49,31133308234798268361678855),(60,172881056715544446208423200011018247151640),(61,17613731421256547063769279142847102980),(79,60452748025783024715088004),(89,1121523314164293729),(95,71938096854073946101915783),(99,8191286718314249896071),(100,932349588282925222),(106,8449599696438547423365),(108,7674566190327542120583),(114,16711999542),(115,4685909891720541708343),(120,127008962437301),(121,4685803661178187157829537433280644),(122,8707894651364148945029),(123,619044376919488645341228990619),(124,3726679198787596525600),(125,7748474768760792842387),(129,14942245541958624911366),(136,2743307479841811695590117632745086421089591316),(141,631424986976031819071848169606),(142,402911604102222175156457729655256865980422),(149,65287897924442826694860933),(169,3136266277794537988117),(170,767548819398283230912360677397),(171,25994340335139282386731012),(173,999908529421893767),(178,65289927228437014676447367),(183,8449478085502700003490),(198,105565801316508),(199,4685909891720541290516),(200,1585320401457225801),(201,9187518992934107291672),(202,616563962926309410771149766680),(203,8265100717857529208985),(207,9187307307257403064453),(215,66498484090639526938181777),(222,66195809909387146512580765),(225,9224371956933029675195),(228,1711434930824912923),(229,11363649242107861958661),(233,113260906021007),(234,477902286114187410320435323021),(244,7674638251220450508936),(246,99135754568056224505602065),(266,1013428127954239645),(269,9076843046387409870887),(271,14093884496541143916583),(278,421971238626495623837783361260723659489286),(279,767611684168060962188527058950),(280,71335072983978957723697293),(281,31435207625812043975131144),(283,136904701575352),(284,1107986675685154966),(291,13134536697924534214661),(293,30225949719762040749342724),(294,10773132750418941878276),(295,10773348923201055662084),(296,6004316231099598000573751083728900),(303,7121289988699245977733),(307,810742502202318980),(308,1026919682631073957),(309,1026915284316102788),(310,455616342612931225477283119236),(318,314473646274736963223181254703),(320,6653432566578965862610439078215684),(321,38387158363472407562985545),(331,8818588621107461931144),(332,819750800968704134),(333,1035923583082487942),(334,1035927981531652230),(337,16644579424),(338,1148536114828992690),(341,130870057112246264401264648),(345,99135717629532080812924953),(348,74357461274956379047829637),(349,2531609),(350,1824030971037630470),(352,106115288719412),(364,3579060210200169848857),(368,631416521838774197975761789078),(370,102266259734690),(376,11363685274753373192237),(378,1207024624592855044),(380,105016045478050),(386,130302598029444),(393,59485508650031222213458178638443257922),(395,631425288912419899384035377314),(396,609136927743874817037295599753),(400,67102983767830900373586054),(402,999917878961578119),(406,169328750534692),(411,66498041319243261519470732),(413,5152286701149666038394332898271368),(419,102266460979345),(426,1387141674538803220),(427,15385134050510213914643),(430,32946918298147842523758608),(437,837769598330101906),(439,9076816019291618295955),(441,148568824826192081376132628492),(447,5050911796774265312187888711549096),(449,837771247731761301),(450,10330505466592283009046),(460,15237433991081509568534),(461,74357276762474696936931475),(462,250085952787394322802864758806),(466,972894630655205523),(468,105563585749045),(469,5704687645),(470,4543806984795933870967810870640780),(471,9187586561773535666329),(472,75264155698213596261949609),(473,855785096552431766),(477,2892057),(479,130307430523052),(480,101717107875892),(481,959367338091905177),(485,9372022472365773111510),(494,9187523500931043066009),(497,136901614051380),(503,71335183677961896652873934),(505,155039394127890),(510,9187586561773535436852),(512,66196658576715274691739783),(513,1121523864994226360),(514,1108009767241474203),(515,8080529691580627828890),(523,886454532439467932373360123908),(525,869298643609600157),(532,26296424243129542303227924),(535,127558718431395),(540,9261292448533922095272),(541,127008962617545),(543,8523265057949247488175),(545,1148524020133961878),(547,77075810226508329184862231),(549,136349710737540),(550,140200551743650),(555,9372022455321329352886),(557,2031841),(558,515041394061004091374806638734),(563,65289853509024612403519621),(564,1121523315305283753),(566,70126147164364328548991125),(568,77078245444448234050519202),(569,119998505593084561550655492),(570,8376949633909195151592244694401028),(571,10367462027677024051225),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(578,99135754586083817758990406),(584,990910679572783251),(585,860288146155643045),(586,12027736550504854511622),(589,571995099271332214541886472361),(595,1031444175261311109),(597,954875284611965060),(598,1026932878649892996),(599,1026937276964839556),(606,262474421489161483201370275844),(608,12027736546106405347334),(609,51512574883901990418802218112551149618),(610,1648378493358686254),(613,70125667467950870096281735),(618,999917878962151559),(621,963883583378350214),(622,1035941177416278150),(623,1035945575865442438),(626,9150409312211687325828),(633,8191340761509577040022),(637,75264155698207547941265545),(638,3209981195944173215769),(639,7564070381717485133959),(649,15053020595190753755202),(651,923326993851793540),(653,7674638264415596716172),(654,932334193106534532),(656,611612505554079163135789801636),(657,986377388634980484),(658,7748194937405214353991784328568876),(659,65894242622850078675615876),(663,4021840607618468773892),(670,76775349870719781284741294),(673,7121258456904046452884),(674,15906668685),(677,106397868774995850321723408),(678,886471457437845056170932953120),(681,62871226962404877431611528),(685,62569032400989367489888392),(690,932349587209011350),(692,127008023109777),(701,7637857366808617689224),(704,58337201673477412225163406),(714,4501446954581060010003),(722,1117009815845118086),(726,959370086870974611),(727,210474592166844174227206209548),(737,616563056453364185377967079556),(740,58034195162550194068168729),(741,520008283728142271108881156262292670218312),(746,14610298737421724516418),(749,3579091735399373209620),(751,869298643609600052),(753,999917878962077846),(756,1013428127551529110),(758,1044962122311065775),(772,1040455222470844551),(773,6789217066326523355284),(781,12986944727088527310875),(782,968380035106267314),(783,15827855906080488570906),(785,75567051244920453612658866),(788,68010194893611054185111712),(790,609136625549358428175966994566),(791,1040457422299799725),(792,38387158345452511361024053),(793,1126023616599310493),(795,1031448024424554697),(798,1013428127954018461),(799,1117016417478754461),(802,123160135106716),(804,334876401347884870275193995432623504425113),(812,38387232159456451411697686),(814,5172559208745083154613084496306308),(817,534855084593248318369779728436),(819,140204377366732),(820,9408812373322977894601),(823,14020011941960398577737),(830,1932097572764778528),(831,240188780329932554224498057238),(833,1121523315305357481),(838,1121500773102297223),(840,15436906723),(842,25503309946),(843,1711434935657340997),(844,8449437548707872874653),(845,68916741670855888258367620),(846,3837377684775725834317),(849,1040453574143418569),(850,1396149423549374502),(853,70427898945374174726889620),(854,71939646587759314225987749),(858,571993587560425658023180025988),(862,4021673968383801278492),(865,6936898554770341732061924385153049),(866,30830486416546752706707495),(870,1148554809681158270),(871,25502179388),(872,42374213577181429352227435052864430230),(875,1071984270166769830),(877,1031423831812808851),(890,28723593324),(910,1878101112252096594),(911,589330793846625478553500041397),(912,39549238958192823990284829948118360198),(913,584377824726676274136057512110),(914,846777897163571333),(915,9187478468785342161058),(920,1639370194458083372),(924,1121500773102297238),(928,8560158544446727987336),(929,2031712),(930,549468294953148457),(934,1148554809681158351),(936,1144037465621446861),(937,968391031027835033),(939,2109620691987296771853490812387345),(951,486435494503555101),(955,1927607717301207090),(972,1148538315999994054),(978,139654822863034),(979,1121517267924459716),(984,465523892125557326400481637227177852452868),(985,8276168942867201505423600160178242),(986,1720444882952609847),(987,38387453524891685003911241),(991,139654822838458),(996,36876074875930962869690397),(1004,1148549311787319474),(1005,4095636594410694066220),(1006,89464237222577360865640473),(1007,1022438075987951764),(1008,14021110830164813267021),(1016,136354475802751),(1017,1751936540138848260),(1018,229253879316500),(1019,14499438108649850052614),(1020,106115355779234),(1021,3449113),(1022,1751958533056086060),(1023,1823994134176776196),(1024,1842008532686258180),(1025,7748447747163028619411),(1026,229252201357332),(1027,9224480046622218576019),(1028,1720480069539807342),(1029,1855536379099062297),(1030,3547445),(1031,7674624745370176069774),(1032,11437445242095434915881),(1033,58034195162550196081205270),(1036,7121298999747328475289),(1037,8052809885368284702762095335383058),(1038,886458763716739102561779728391),(1039,7010469897823791005838),(1040,954875284611965065),(1043,10330415389651463372805),(1045,3514649),(1046,3547417),(1049,3514653),(1050,3547421),(1053,3318049),(1054,3350817),(1056,3252517),(1058,564565947767651439914572292244),(1059,6789122479188067098759),(1062,7748434238013413949587),(1063,3481897),(1065,3547433),(1066,1769972931565568044),(1067,14352044320389790793794),(1068,1783483730447679532),(1069,14499618272979467206722),(1070,1819512527466643500),(1071,1842030525603495980),(1072,3910970979345934680080),(1075,959372835784204340),(1076,14942340130748496445506),(1078,117110270566547),(1079,8412688192242479177875),(1082,84628017435285879810891796),(1083,65894427121817113412665477),(1085,3137847),(1088,3547447),(1089,210015244501039),(1090,3579091735399239286804),(1092,5679282685921314877181950060199942),(1093,7748194933777994114737284500135990),(1094,3350847),(1095,756685010740740136),(1096,1117016417478811854),(1098,262474119257666047147497807878),(1099,886396201694690895436865437737),(1100,419244659253953566905695262797196106547206),(1102,3252585),(1103,69218862422775455957721223),(1104,3468379745757778092054),(1107,981897982156251301),(1108,3481929),(1109,3514697),(1111,122609976574144),(1112,1878052727767580698),(1113,972895731307806868),(1114,9150657044827889516646),(1115,1878068121400131634),(1118,2109625644049759195789689912344598),(1120,3579091735399373602836),(1121,851279847053607069),(1123,549486988999696413),(1125,1121523864993964185),(1127,1337586683192967176),(1129,188574767759422),(1131,896314743211597958),(1132,7859209291242790887558),(1133,2109586025132282222282367259844616),(1134,981901280825409620),(1138,3514721),(1139,105562915258500),(1141,671088027363876886),(1142,963850593599782998),(1144,4706091022239764451812286135337095),(1145,3449189),(1146,3481957),(1148,3984960646211910934569),(1149,255046176679795866753950859272),(1151,136903896260761),(1152,38387195256937462955843609),(1155,41407996965785061592080406),(1157,172881056695262036604771529587070995865624),(1160,1148553160883396798),(1162,574473397238435683150463410345),(1163,125907840344228),(1166,7969822190145161576581),(1167,1860053722890649650),(1168,1008886589873487968),(1169,905307647875555344),(1170,69822587354720235020370070),(1171,572010485298741280),(1172,75264192600718287509463137),(1173,864791744037970052),(1174,9187550532977523703905),(1175,8449581680390435315848),(1177,1121531561642631352),(1178,1031448024021803144),(1182,3137877),(1183,1035932929870848134),(1188,10804756496),(1189,136354073264332),(1190,756683907134595081),(1192,118210050556051),(1193,900799093062967305),(1195,8560262142083443769477),(1197,99516742344728),(1198,12415467544),(1199,609136625549358421578226147490),(1203,119302649348120),(1204,119311306506264),(1208,8043748802220925706402),(1210,340323245266183130114540248806916369858702),(1211,314470321470415540720478142508),(1213,2150190453584585897409895756611588),(1214,32039670540121858879045636),(1215,936844940499099788),(1217,936844940499099784),(1218,4685896380920115945494),(1219,9076843046387410395302),(1220,77078282130749906077515828),(1221,421967749017621098016838501415330152333316),(1223,10330505474288394600455),(1224,869287647755051080),(1227,29319587400947447055491097),(1228,3209972179399069605907),(1229,1787965337157812228),(1230,2089208),(1231,1261083213888143380),(1233,3837386685925652897799),(1234,554661822953438980563219578905),(1236,968389929234120836),(1237,89464237222577360865640456),(1238,3136185203104231399446),(1242,828761849185280148),(1243,574473699433001609407595872390),(1244,63477573957288180182837350397078986774),(1245,2150158273491163044391430960373764),(1246,136349710737462),(1247,7674777890298300465297),(1248,1112516666678870180),(1249,4685909891720541601814),(1251,1585320400316006417),(1253,846826251026898296331381170198),(1254,136904701190168),(1255,609126650177158998776142250116),(1256,3800484194429417726025),(1257,105565801275548),(1258,262461726476630302804435681284),(1260,4990039797373985016373743017279638),(1262,1878068120527716429),(1270,15089733919008555704326),(1273,841831266974903526344485814276),(1274,1531270607113789465),(1275,3579051200253008257049),(1276,3136252754899148914708),(1277,3136252754899148898312),(1278,3579051193653321211912),(1280,136349240836228),(1281,29319919473846178935898120),(1282,75264155698218545339392178),(1283,74357498235995219993215048),(1285,8080633258976881049740),(1286,7121298999747529801885),(1288,51177427909326672617222310703468265476),(1289,2039904),(1294,69823657410009289765077124),(1296,7221379674953011468427563125874756),(1298,1121523316177813670),(1300,66497856833787026402869393),(1302,41376866595266262354723307043678396441),(1304,1008926177124515936),(1306,12581147876616525348872),(1308,75264192600710592270467208),(1309,8560320691626237665413),(1311,1013427028241260745),(1313,9187518933553432404041),(1314,229254953082957),(1316,12618036868861838114889),(1317,12618036870511105556559),(1318,29319919442325929816432660),(1319,29319919496375722414645270),(1320,828761848849604741),(1322,8560118008751278063751),(1323,210015244501054),(1324,1540282755446382614),(1325,7785431311701242953865),(1326,8376949633909195151582347344945156),(1327,196271013724220),(1328,3416421),(1329,28412966809682178847457300),(1330,28412966809682178847457288),(1331,11363577188362450542617),(1332,7859182273494592667801),(1333,3383639),(1334,32947139744644019507281964),(1335,31133308234815862091358230),(1336,3383607),(1337,968380035039117478),(1338,18740379584583234373206036),(1339,25691961310803128658108438),(1340,3416445),(1341,1607802660835196936),(1342,23690428524),(1343,549498534677430304),(1344,4501460470880117825568),(1345,7564052382712138514580),(1346,8215069157966257656968425051930630),(1347,1032498819066746064676133183556),(1348,131401304367238),(1349,1071984270166614182),(1350,84628386433217747979804692),(1351,65289927187903518518485139),(1352,3468379716618840866835),(1353,4501460464282242719804),(1354,1540282755446104086),(1355,972895730301067411),(1356,1396149973036736534),(1357,186922815889428),(1358,9408839395470833500310),(1359,140202162692249),(1360,1117010917370028164),(1361,9187550532427432140998),(1362,3383679),(1363,11363577184513824161817),(1364,7969952822025367224453),(1365,7969952822025367494789),(1366,1387137825643929625),(1367,9187586561773334364313),(1368,12416393256),(1369,106115691282594),(1370,7969862735735947444360),(1371,13208364209916567396422),(1372,119309897203784),(1373,119307279958088),(1374,4706086071084070274140598082797721),(1375,65289410679057909577621637),(1376,3800421137435417001991),(1377,2531613),(1378,136901614051368),(1379,274854729019115366590001463342),(1380,106115288473640),(1381,262470492037476332793191841836),(1382,3137889),(1383,1724931989905735712),(1384,3449141),(1385,9187586560124268249257),(1386,1400648624526098452),(1387,1148519072331514006),(1388,15385052987366054633508),(1389,1148519072331612310),(1390,3416405),(1391,1117002665663586375),(1392,8707894651363880632489),(1393,1116985626589282441),(1394,4685909891720541372436),(1395,8523368657784919367830),(1396,3449173),(1397,115465033918161135642271766),(1398,10330424401798990340103),(1399,10330856742414945779720),(1400,28723593276),(1401,9187519006129992007815),(1402,999917878962102407),(1403,7969822186296669437980),(1405,1112492474403037332),(1406,69218419633349396719222920),(1407,70126220951342823417462991),(1408,66498890031623881197068435),(1409,8191061518541202309262),(1410,40877614983828106289944744062851145801),(1411,11363577185613537116185),(1412,1116976830227316788),(1413,207993875794555024665588318212),(1415,846777897163399315),(1416,959370087072440467),(1417,8117526762517664342163),(1418,8117414157133615882380),(1419,7933005284632488460420),(1420,1116971878934913049),(1421,9076626847213796114495),(1422,990910129817165977),(1423,869299743725289634),(1424,7969700589106596216967),(1425,16711942240),(1426,8560262140434176327816),(1427,46733271146521),(1428,3416373),(1429,3136176193705483616276),(1430,314468810091766587698415312928),(1431,119307279974472),(1432,105563385159812),(1434,3579051200253008281620),(1435,9076770979996205916295),(1436,7969952819276588228755),(1438,8523395679932774629508),(1439,3514709),(1440,8560158546095726952584),(1441,123709488152729),(1442,3383655),(1443,255046176163273525740431646761),(1444,1720444883154198590),(1445,65289927187904617560219783),(1446,14647012062339038109700),(1447,62870636653085369849487502),(1448,64987179224165797961343123),(1449,1116984526607818884),(1450,115465033918152339079282710),(1451,423386199433068564),(1452,7932928714644005372054),(1453,968375085894385718),(1454,7416460413525734768776),(1455,210019539738718),(1456,8191322748762079862938),(1457,1265541735216627734),(1458,4685909891718997868566),(1459,549472143445213204),(1460,549468294953017369),(1461,999917329071923353),(1462,9187586560124268388536),(1463,20737638460),(1464,7969952819276588228756),(1465,571986293089927197),(1466,29319919505397767626555414),(1467,3456759802610970293228846808983953707041439748),(1468,7969898747490334834833),(1469,16711860310),(1470,1071984268623085677),(1471,334873742567327671813788356026367459196953),(1472,465523892125557326400555437718122614956036),(1473,16711843924),(1475,8080633274370245238932),(1476,2576128490155799620174094440783916),(1477,257522055762161382530610438152),(1478,65288783381671362859958405),(1479,42207532655818064186526375102639046791),(1480,628941247698974383220416757902),(1481,8560320698775009566884),(1482,9187487476534352683215),(1483,8560262140434176311432),(1484,8560262144832491298952),(1485,136901614297112),(1486,102770058244431842166153236),(1487,1855552871975280672),(1488,3579091736498079531030),(1489,3579091736498885148704),(1490,255044061059530469761928601620),(1491,869296994543485073),(1492,23019339836),(1494,9187311814706059346072),(1495,616564265785025665032860795032),(1496,3449175),(1497,3137879),(1498,3449161),(1499,31435650401713008532815880),(1500,31435650338658765257310216),(1501,257520848090832965900962103304),(1502,38387896201690914952200230),(1503,16711680096),(1504,7121289990348714803263),(1505,10367642179909597126688),(1506,3449129),(1507,7969822186296669511816),(1508,1531271707766464537),(1509,27649851500),(1510,74960337620641672521244806),(1511,571986292150345753),(1512,1121496924677243028),(1513,16711352344),(1514,549498534677430352),(1515,572008833883742237),(1516,549492487162036284),(1517,549492486222348320),(1518,1387141674270367780),(1519,14021128834667986165805),(1520,828762948898160788),(1521,12618144956902162448454),(1522,180875367579668),(1523,4095636594410358423596),(1524,1396149973036736550),(1525,13134545706772720951337),(1526,229253879201852),(1527,968391031363379333),(1528,2695449),(1529,8560262140434175893637),(1530,9076626847213997441172),(1531,26297272838395678129823769),(1533,210562987049040),(1534,314470019017586194080850157604),(1535,3514711),(1536,2810167),(1538,10330361346456203501573),(1539,314467903544966805623409025044),(1540,1531270608053510173),(1541,107598124629397786098835497),(1542,1026930679088848965),(1543,3579060206902842753046),(1544,549492487161872416),(1546,1148555905367113890),(1547,28412966863738020437475350),(1548,28412966809694825110355993),(1549,15975159621249294188566),(1550,124825428261900238379884582),(1552,1108005919353659542),(1553,1531279404348096585),(1554,193528073035808),(1556,70126147164337935034785812),(1557,186925231808532),(1558,1711554781082255380),(1559,382838957232390164),(1560,70124486763723117422510215),(1561,1116979029519540358),(1562,4685909891720541683732),(1563,186922681393172),(1564,17047691390),(1565,1117010918041362486),(1566,1108012515215138985),(1567,126037305911852930515509316),(1568,67102504206532578171371670),(1569,25502916730),(1570,10330613552982870114321),(1571,2039934),(1572,9076816018191838306482),(1573,16711680126),(1574,99135643779503741924089881),(1575,89464311009554755215458329),(1576,71333560125763489279221905),(1577,130302598054029),(1578,70125667490465569496432773),(1579,1010273923920893840564498743340),(1580,170979897286676),(1581,186926976639044),(1582,99135754568056224505733137),(1583,40878608940755437874414784485063458950),(1584,65288783476258500376731781),(1585,3910970979345934622736),(1586,1474612),(1587,16711483432),(1588,16711975012),(1589,8449599695888791535749),(1590,16711598134),(1591,62871559003799854209179781),(1592,534850852578098401124407287961),(1593,1121499673590669476),(1594,31133566480215799031472148),(1595,549498533872025620),(1596,226506643775508),(1597,154487893917728),(1598,3579028655863706583048),(1599,968371786755506323),(1600,864776896871931929),(1601,1720444882952634419),(1602,65289410715099902346789017),(1603,118209647976595),(1604,8080520668986196787340),(1605,1585320401456832537),(1606,26297162157928486757777430),(1607,12618144956902162473030),(1609,3726625148993387438105),(1610,564567156877952006079993413780),(1611,3136315805293932101652),(1612,250079908047615781915729231880),(1613,436899197473046560),(1614,11437445226701668032534),(1615,9187586561773334503608),(1616,9076770979996205965513),(1617,8560320698775009263749),(1618,1121523316177961144),(1619,8377244302933689243461209767206937),(1621,2941239),(1622,9224227824150620029085),(1623,9408708773487305965734),(1624,9076811516241478590614),(1625,846777897163235461),(1626,8117436684477937197204),(1627,16711745608),(1628,9076843046387410083975),(1629,7969952822025031950489),(1630,515041393987199100681660276872),(1631,22885122156),(1632,1022420481855627428),(1633,1022418282630906004),(1634,1116998822943662096),(1635,1035927981531652233),(1636,8302021240249378193558),(1637,1040457422433992870),(1638,10330613552982870097937),(1639,7674714826158011121799),(1640,381133865048022566926482104952647709884441),(1641,8449568153646822473861),(1642,609138741132487128346504085672),(1643,9076626847213997645974),(1644,13208364209916567396390),(1646,31133049917338539434254358),(1647,70126220906302428157116551),(1648,31132533327436932286980103),(1649,9076843046386605293731),(1650,869295895434543239),(1651,574473094970082798742581878982),(1652,6494006103054195196039),(1653,954848893111279751),(1654,1121518367436087446),(1655,1900504003150281260461612803593658154167908996408043372569),(1656,103915929854108),(1657,609124836751527081486377599138),(1658,7969952822022145908869),(1659,9187451426842921345172),(1660,210015244632126),(1661,8560262138234951311495),(1662,7121289988698641997957),(1663,122408425186410819356295234),(1664,8523368657784785150088),(1665,235851754487840),(1666,4686022487209387999264),(1667,572010485097414688),(1668,1585336894333083680),(1669,99135754491495030840303621),(1670,38386973864499874327953428),(1671,7674777876553801015436),(1672,68916594038346604599484457),(1673,574473094970082794893887996036),(1674,136354073288905),(1675,108202698242201285109932073),(1676,8117540287063797440669),(1677,8117540287063797440645),(1678,136354408882380),(1679,14942159953224739758086),(1680,119860593524928),(1681,262470492295739760873408970758),(1682,31133566345106709893292054),(1683,11437373169107428777991),(1684,905329638712156295),(1685,7121289989799294664864),(1686,539803519761609985081052635269),(1687,53199119357155448965939336),(1688,609136019684333933426464112808),(1689,3137817),(1690,32038784983802034472189980),(1691,972895730905170070),(1692,25501859899),(1693,25501851677),(1694,119688342092277903713206338),(1695,4686022494356415168544),(1696,9150580475938649784477),(1697,136353871487108),(1698,1720444884831576111),(1699,75264155657681749908463764),(1700,945824577319936408379751497744),(1701,210015244632158),(1702,262470492148165809933201719312),(1703,64382089111547529435299997),(1704,869298094457921684),(1705,6493974569610130817159),(1706,1531270608053313561),(1707,66497856833787026402918545),(1708,13134550210374361784393),(1709,125908377215139),(1710,10330559509787811454981),(1711,107598382910852910686052425),(1712,968378385771675814),(1713,8412152194057900466201),(1714,210015244607582),(1715,8781695141208057897161),(1716,544751955003749634081444544657),(1717,990910129817288852),(1718,99135754491495030974652441),(1719,115465402853049207104331808),(1720,1711434935388479533),(1721,99135754568063921825587208),(1722,8523368657784785150085),(1723,4685909895566684561425),(1724,10330505466592283009044),(1725,855785096552194183),(1726,10920940888539839766533),(1727,1040449725718405270),(1728,8818399452329718177942),(1729,1121523315305259177),(1730,7932969250889076744342),(1731,257506036793989633953746812936),(1732,115465402853036562720612384),(1733,115461676867485035196833886),(1734,14093884496543492988990),(1735,13134563722822712729673),(1736,67707889651730002742575252),(1737,37887298265750795507885342006801834129),(1738,547235391754325861582085693575),(1739,932341890627543180),(1741,269902968788186869195566759980),(1742,8523418197930911801494),(1743,65289410570969868984828037),(1744,7674638256168252850309),(1745,1108012517094449353),(1746,9187523510829667180641),(1747,208915732537373),(1748,74961075566961964667256977),(1749,229253879136276),(1750,25502916735),(1751,1531279404347629573),(1752,127007486189734),(1753,7969961829224622252167),(1754,9408956488511255027847),(1755,108202698242201285109817351),(1756,6936696433976766783628),(1757,9150557956290641444996),(1758,12986944728737324933137),(1759,1035950524204638342),(1760,16644579454),(1761,2031742),(1762,28320028710927873761723731219455199240286527176710),(1763,99135754586070623149301765),(1764,65289927228437014676447380),(1765,1035941177416278153),(1766,1044961021390258340),(1767,609131788111892360949530787975),(1768,3579091736498884837398),(1769,851279296895164548),(1770,26297272802364132197343252),(1772,127008962699471),(1773,609136020532996765652469596294),(1774,75264118746180302954217619),(1775,7969898764533436194951),(1776,972878684850626695),(1777,7969822190145161560199),(1778,38387453493361539138453526),(1779,3579091736497408442390),(1780,7969961814928219381908),(1781,68915560935102388437680260),(1782,1044961022799421613),(1783,9187518998432538239112),(1784,129757876101284),(1785,55616491367525793297211525),(1786,1121526065091354820),(1787,9076770979996407218326),(1788,12544240880419002884121),(1789,12618036868861838041110),(1790,38387195256937462955900969),(1791,1121527164602982497),(1793,837764099563708551),(1794,12654934865557425012774),(1796,9187586561773468721336),(1797,1121522215726686392),(1798,136354073247823),(1799,28412966863738020437499911),(1800,58337681405932864185581713),(1802,1121514519011033236),(1803,15200585535083281694728),(1804,8449437547608159789189),(1805,7969952822025702842501),(1806,1531279404348022804),(1807,436899197472735254),(1808,1531276106215890964),(1809,12617964804669589348377),(1810,9224480049372071608498),(1811,1387141674270367764),(1812,18135842874288826065534996),(1813,990910679573217413),(1814,70126147119322284692897928),(1815,41210611658986026705897795244129443856),(1816,1585320400517308441),(1817,8523265060148270596249),(1818,8117540287063797244057),(1819,8117540287063193264261),(1820,14315015698960621871108),(1821,75264118773201901591314632),(1822,1117003218775326857),(1823,8523368657784918974599),(1824,75264081897717705106325636),(1825,7969862735735947444372),(1826,1071984268623061157),(1827,3910993502292410744876),(1828,8449581680390569533588),(1830,574469467897426504580970389671),(1831,262469585527588075255755751428),(1832,9076770979996205965462),(1833,123709488177287),(1834,8117414155483744403489),(1835,9187325324955051303060),(1836,9187347846801680179347),(1837,2924897),(1838,8560320698774204096645),(1839,972894631594926228),(1841,9224493560170953719986),(1842,18135842811238431282331656),(1843,9076798002144061571207),(1844,75263823593770421912248452),(1845,67),(1846,75264155684704446714396840),(1847,9076838537839242788999),(1848,89464237222577361335427080),(1849,140204444541154),(1850,10330613570575056158737),(1851,4686022490505305563183),(1852,58337607600936672474448025),(1853,8560262141533687939208),(1854,609136625549358428175966994583),(1855,70126220906298579530875015),(1856,1031441426146336915),(1857,1040457422433755271),(1858,1040457421494231173),(1859,8449599694788474871961),(1860,968373436022988947),(1862,1040449724912705683),(1863,7637681711578803675270),(1864,8781695141207319584934),(1865,9150454360302924611638),(1866,1040432680737775752),(1867,75264155698215245596508328),(1868,4624924240484863793642370216673428),(1869,65592084914379326806704292),(1870,62871706577752443885592712),(1871,7563957791726800871560),(1872,107598198429891477224464425),(1873,1121523865061089433),(1874,9076798003793396162710),(1875,70126147096801536703266948),(1876,7933005276386017091719),(1877,6247705145133938837241673724141572),(1878,125907236135081),(1879,7932955736241568268438),(1880,8191250689517230866567),(1882,3579051200252001648669),(1883,7969880750134456926341),(1884,1121523864859762841),(1885,1121522214787014809),(1886,1076487869660151972),(1887,8818115691462561349664),(1888,98967322140813),(1889,7748727257969004527485739950465046),(1890,999917878961954963),(1891,574473397238435683150463410340),(1892,11363649242107862130708),(1893,2211045120615058287348242096439340),(1894,1121522215726538905),(1895,15638257736),(1896,571993285661066193087746924678),(1897,140203236565190),(1899,572016532814282784),(1900,71335183677961894102401192),(1901,9187311814706059214889),(1902,614084758006532751171349880980),(1903,572017632325910560),(1904,8744747577974843482260),(1905,959366236768223379),(1906,21103644608690191010825628886476464148),(1907,13134568225872583925796),(1908,7383099183325518249205003595382804),(1909,338959623536549805855018107787811065405537),(1910,208915396993069),(1911,1117003217700716560),(1912,41210611658986026705897795244264685713),(1913,7933050317332106633369),(1914,68916594038346605674037301),(1915,31133566520765789206003734),(1918,60147527905544420282515464),(1919,65289410719601851297374341),(1920,1040457422434017446),(1921,67102135271651103980306574),(1922,7416370328338242347144),(1924,1950088878576943126),(1925,1031442526463664276),(1926,1031424932129742981),(1927,9187451426842921345160),(1928,15237506058024618049574),(1929,70126147164337936847028309),(1930,9150490364358582894632),(1931,1720444884026662999),(1932,6678482547142590365841),(1933,10330568516987066195975),(1934,9076798001593970114583),(1935,1387137825644060713),(1936,74357719601440902302277839),(1937,8523265057948307865736),(1938,8449599694789079015572),(1939,1121523315103957145),(1941,584377824689800799288105926788),(1942,70126147051758943091368069),(1944,7564052382712339865754),(1945,118210386124854),(1946,314466089639593433929370247185),(1947,70125556787483129102409863),(1948,1008906931979452512),(1949,990909029500002437),(1950,1022421581635739802),(1951,11437373172956055117849),(1952,1121527164602957921),(1953,40878466961410820634118651451989622921),(1954,140203236565158),(1956,65289853441463470026653849),(1957,9076870068535266394247),(1958,74356870835014338048475289),(1959,11437445230550093045801),(1960,84627943648308485461057558),(1961,89767428043307229095829545),(1962,2576140875299512566953202514608172),(1963,15237433991081509568537),(1964,103367843486942513972305945),(1965,954875284611965077),(1966,38552297649231856428181240738798043271),(1967,123625283051928447866822660),(1968,65289853400915678338400403),(1969,340319257460493890709275695937201821098118),(1970,7932928701997742456968),(1971,2251609936497299083896645445173292),(1972,124826276812127629019258942),(1974,2150190453584401461496005454520324),(1975,2576128492272046993798198600974340),(1976,628941247698974383220416692359),(1977,7932955736791659626649),(1978,1112492474403037348),(1979,89464347903039054343864345),(1980,9187586561773535682741),(1981,569514685130579030131716055190),(1982,572010484828962848),(1983,1585336894333050960),(1984,65289853441461269392728214),(1985,11363649245956354228265),(1986,126457260597391),(1987,828746454008995975),(1988,2150098843603716468584700197396484),(1989,102762605759835960454053894),(1990,25502253107),(1991,14093884496543895789647),(1992,4237626167425694378096510758657176719948038148),(1993,12618144960200965808201),(1994,3579091736499086163988),(1995,1585320400316342304),(1996,983009018435182895615164186628),(1997,99135754491495030840434713),(1998,2150098843603716459575852614696964),(1999,557138307605609015677782507655),(2000,15089828501747556081668),(2001,262474118076930293647676858374),(2002,628938224572367735905099096089),(2003,13208422760010325221414),(2004,1022569908321486752808014635049),(2005,14647106643980540108804),(2006,13208337187768711503919),(2007,1002837821979234539649605582880),(2008,89464347776934416285474824),(2009,722982675309864298738874621956),(2010,14647097636781151133702),(2011,10330415394599735599109),(2012,7969952822025367298181),(2013,63475284052849770200481939),(2014,38552277361872608571644550915801882760),(2015,10330361342607443001351),(2017,4989982851225372839189438702731408),(2018,616568497025439361027473211526),(2019,74356059178275094828253334),(2022,7121289988698641997972),(2023,7305658333200229924999),(2024,1012719580152844817852717539348),(2025,11363433067675876753413),(2026,1639370194458026028),(2027,129757876101316),(2028,5679649156072255238051612384763926),(2029,1639370194458083389),(2030,21103705478202829551900480125868154935),(2031,855785096552431751),(2032,812120101421570639296444309529),(2033,129661980063560699528552469),(2035,1720444883154165807),(2036,125909249401001),(2037,1022421581367271574),(2039,59243416400319521383055493),(2040,124809201172684),(2041,13134550211474074664996),(2042,1040457421158785193),(2043,4462608014786254092587878518456456),(2044,10330320810210796642311),(2045,1116971875176751113),(2046,783720904035377307),(2047,1031427681043259561),(2048,250085952787434856848778534932),(2049,105015642783906),(2051,3579028655863706599444),(2052,70126147164368727669645445),(2053,66498779238544706290983045),(2054,8191286718314249896081),(2055,9076820505846466666662),(2056,1040457422299799716),(2057,15089819494548301324294),(2058,62568921720526574835605640),(2059,115465919361883271307444302),(2060,589329584920738304981307015302),(2062,136351724003460),(2063,1116978479696093205),(2064,1022608598670229528097451335705),(2065,9150544413602230616196),(2067,3910970979345800421392),(2068,1022613736604962890271443836953),(2069,123160135106767),(2070,564563529583925776382690467982),(2071,1031444175731146949),(2072,1540300897656692758),(2073,11437553313092724973609),(2076,11363649245956488470569),(2077,18135916674775919785852948),(2078,1010191112170163810792387452994),(2079,84628386433217748785111057),(2080,1117002668414541833),(2082,108202661339699891323461673),(2083,8560262141533687955592),(2084,26296350433634148407255060),(2085,31435871731111196889522201),(2086,3800421132487614603289),(2087,6641530511650326749316),(2088,421971238626555051005072979392653101989910),(2089,1261089810957910024),(2090,8191250689517230932103),(2091,4706086068968265568331064403099785),(2093,8449599694789079015577),(2095,114852454359870754217377820),(2096,14362878038),(2097,123160135065756),(2098,8560262142083443753095),(2099,17614360247762339142214889415664353284),(2100,119860794826885),(2101,12618036868861837647879),(2102,574469467897426503481458761893),(2104,8523413693780588830886),(2105,1121523864993980569),(2106,2039915),(2107,12545173125540996358164),(2108,10330559516384881221654),(2109,11363577188362450542621),(2110,4685909895566684586013),(2111,4501442454829589045273),(2112,76775349870719781553152165),(2113,127008962420909),(2114,69521167687169556727668870),(2115,540419908405385789073630399235132445892629),(2116,609138438975003871658447847592),(2117,74356280566225577106915463),(2118,732891939054826197901163962393),(2120,8486484173537817460935),(2121,1589817399853654021),(2122,8707894644217054830756),(2123,869299744127860893),(2124,1121527164602982598),(2125,140203236565127),(2129,1121523316177797284),(2130,33234432273986184608004848207092826244),(2131,257520848090801439051752808456),(2133,68916667739741308687400985),(2134,1108013067185733795),(2136,255046176679795871702692831273),(2138,129757943210147),(2139,2150170653798176453410861072367660),(2140,186922681139219),(2141,7121298999747529670801),(2142,163),(2143,1035942826683719814),(2145,21103604058730494755186195042805252104),(2146,616563963369035775440288284806),(2147,9187469457737461080260),(2148,14021065786471286882326),(2149,7969952822025367265413),(2150,1148524020133961863),(2152,2080894),(2153,7748692595648605558154338106941508),(2154,8560262142083443769353),(2155,4706086069875033720009534223843460),(2156,215419702752330945951726510088),(2157,1121522216464916676),(2158,70125741290952663082532997),(2161,609124836788429574634028155030),(2162,127008962617540),(2164,10330505465492771381255),(2165,995412629462950021),(2167,1387137824704405529),(2169,9076811514592278274198),(2171,8449613206687674122437),(2172,8744801644812623708296),(2173,8080646798916378140820),(2175,990910679572979859),(2176,810733705035423879),(2178,314468808837270880602240155676),(2180,851250155071660064),(2181,8191340761509778399374),(2182,4685909891718998056985),(2183,6936818032816577216652),(2184,8523427206229543993549),(2185,571997517233665424539738456211),(2186,999917328870719671),(2187,14647043593583743614985),(2190,1121518367436087494),(2194,1585336894332985417),(2195,968375087236694163),(2196,8449599694788474675347),(2198,1040450275608510599),(2199,1040450275608535175),(2201,980554901272097694701622673440),(2202,986406527840714899),(2203,477902285929783029324777259165),(2204,7674638256168252833927),(2205,1589817401732931613),(2206,8117526774611486359576),(2207,7969961819877632319624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c16e836b1c49 0x34840058ed90c56 0x37fc3a38c5f0eaa 0x3941ca87910d1e) (w 0x66e37b8a13139a 0x1d1c62f8f431641 0x3941ca8791125a 0x9c637b8a13139a)) (q (w 0x50c137839911dd 0x12040d286d71816 0x170467a87470aba 0x1e1c344869b108a) (w 0x25cc097820f04e2 0x66c4f3824516e6 0x1bdc1d789cd134e 0x194c1f183530f22))) (q (q (w 0x39430287e31872 0x277c52189e11e4e 0x66e509819313c6 0x302c0a1847511dd) (w 0x5c67a8481034a 0x4bc107869b0b82 0x279c1228b7312e6 0x1ae43c386890d1e)) (q (w 0x25ca138c65313be 0x25042798a791b4e 0x317c78b8d2102be 0x9c4496873b0e8e) (w 0xd4c0ca84310336 0x3c9c3f183e31872 0x277c52189e10c0a 0x3941ca8e6b0f22)))) (q (q (q (w 0x1bdc4e689a71426 0x351a0afc9e30326 0x369c07e89730c72 0x279c4068a791d92) (w 0x3c5c32489471282 0x368c39d875b1a42 0x64c4d38a13125a 0xd4c3f18c3913c6)) (q (w 0x57c30683af18ca 0x1bdc3c880e5139a 0x36c479b8720832b 0x34843a385790992) (w 0x4bc15c85c30c72 0x279c1228b7312e6 0x3c9c0ca87870d1e 0x30e40c989a7072a))) (q (q (w 0xebc63283530fc6 0x1e4437b815f0c1a 0x242a0cac0e5139a 0x31940ca89e100f2) (w 0x18343f183af1872 0x1e444f1815f09c2 0x27344d38a1301ca 0x178203cc6f713d6)) (q (w 0x23fc690415f915e 0x1e1c0af84d3032b 0x1e42fe81930f22 0x24b43a3819482bf) (w 0x1bdc0c9807902be 0x58c69b40799426 0x64e5108c6482bf 0x1e65e987eb00f1))))) (q (q (q (q (w 0x44720cac6891b49 0x27520cdc4d30cd6 0x43ea083c1070232 0x32e466f42718b36) (w 0xae672b8c648553 0xe542fc8d9d1cd9 0x322c82f43af81ca 0x24c446f84350f86)) (q (w 0x1eb43299021130a 0x170e6238455829a 0x18ae37e807901ca 0x10ec3a4839b05c9) (w 0x43141b1855f2106 0x3941ca879111da 0x1bf43478e5d132a 0x1924268837e8c93))) (q (q (w 0x18ac4d780151bfe 0x319437e8d8300f2 0x18ae0868c7686ff 0x1bf43d483d7177d) (w 0xdfe632837f0f22 0x199449090691ae9 0x1e1c2f0817302da 0x1e4426683951cda)) (q (w 0x269a1d7c0e5075e 0xf5c03c8649802a 0x3a5c2e386fd0f52 0x1e446c180e5072a) (w 0x1c843f483ae8e43 0xdfe6328d8306fe 0xebe2688cb90a15 0x311a293c0090a4d)))) (q (q (q (w 0xf5c4f247218ca6 0x40845cf48ed8f52 0x13402b88f09217 0x23c663d8a8c80af) (w 0x524d7d021188d 0x1b542e38755216a 0x11ec05986f719c6 0x1e44490888f08fe)) (q (w 0x236a059cd8300f2 0x288c51580770dce 0x3d04447c9b11412 0x136c24084a90abe) (w 0x162c3c385990b8a 0x12c40598d1b027a 0x43fc6c1807901ca 0x346c3c38fc48167))) (q (q (w 0x360c07283950f22 0x11fc7e244db8166 0xe543c880b309b6 0x2ce87f8d8301ca) (w 0x136e37b879111d9 0x4084411838513bd 0x42ac2afcc47029a 0xf5c6408d8301ca)) (q (w 0x269c03c87910f52 0x360c3c887a907ae 0x80c2af89a691b7 0x1b6414a88c303ce) (w 0x17143c384ad0a7e 0x42ac46d813b0d36 0x360c03c80e509b6 0xf5c0598003001a)))))) (q (q (q (q (q (w 0x44bc37b87910f52 0xe2475e44ad8166 0x1a3c3c887a90b7e 0x1d1c8178af289b7) (w 0x17141c490a28abf 0x136c2cd855e91db 0x2cc37b84ad2132 0x329481788ec895b)) (q (w 0x6244a989a691db 0x9ac17b820301b6 0x254e0a6839103ce 0x236c4a989871185) (w 0x14402a800d0f22 0x14fc29a878700b6 0x16d46f583d7001e 0x235441680030f16))) (q (q (w 0x120444790ab1c46 0x136426b859b11da 0x162c25684b10166 0x1bdc03c80e51b06) (w 0x288c23b8874801b 0x1bdc46d89b11412 0x342e280fd0276 0x3942c5859b11da)) (q (w 0x135c2588d8300f2 0x3605984ad09b2 0x28ac43a8bf11899 0xf5e4d88a091446) (w 0x3941eb86f711b5 0x13642588d8300f2 0x16f424080b3095a 0x342df813b01fa)))) (q (q (q (w 0x1bc426d86d487af 0x16c00683d70d1e 0x363c880b3095a 0x32059c4d90dad) (w 0x361bf8c650fd2 0x28121ebd0ab1445 0x37c41f782e50702 0x1bdc3a48755216a)) (q (w 0x27921c0d0830d1e 0xfbe83183811bfe 0x2794640890b0c91 0x1bdc3f18c3907de) (w 0x343f587e9046e 0x3946328d8300f2 0x15f4061902c846f 0x82c3c3894f0b82))) (q (q (w 0x1d1c485892d0406 0x1e44d38d21002a 0x30e437b80e51b06 0x1fac3f489e50fc6) (w 0x16743d28e6287df 0x422449082df06c6 0x28b451887471e96 0x3941ca87911362)) (q (w 0x11de34786f700f2 0x11dc6ff87470701 0x1bdc3f187a907de 0x19043f48d830f22) (w 0x3411b813b0c72 0x428a006c37f18ca 0x279211bc265094e 0xe0663283d708aa))))) (q (q (q (q (w 0xe042e3864913c9 0x1e437b87eb0fd2 0x31943f18c391b06 0x99459e438181ca) (w 0x37fc3aa8df1046a 0x1fac3f489e50c96 0x3b7c72a897287af 0x12044f089df132e)) (q (w 0x269c255853b0066 0x37c41328389070e 0x37fc39d87551bea 0x1fac3d483d71426) (w 0x360c03c87910dee 0x278a1c3c7e31872 0x39403c87eb08aa 0xe1c37b87e31872))) (q (q (w 0x34632837f0702 0x363f587e913ca 0x96c4af83f71d35 0x1a3c84189151fea) (w 0x9061208f7686ff 0xe064118385134d 0x1e43d189af01c9 0x1fac1c08a13001a)) (q (w 0xe0603c80e5029a 0x9063738d710481 0x1eb412091050f8d 0x9060a68653130a) (w 0x1d242af88c3170d 0x279c3478dff18be 0x408449888490482 0x1e4437b87e31872)))) (q (q (q (w 0x4ec0e380e5072a 0x269c4f5898d0406 0x19cc0bd85c70c22 0xe04632800d09c2) (w 0x9063f580791426 0x338c16d837f1dd5 0x1e4437f83db0c16 0x5ec2e386110276)) (q (w 0x1384509867300f2 0x9041bfcc65001a 0xd8420284068483 0x157c46182e50b36) (w 0x420c6ff8c5f0e92 0x17c44ca90ab0d1e 0x1e407283950f22 0x1bdc509800d18ca))) (q (q (w 0x62c69987d08703 0x80c07e8211129a 0x1eac7988a830c96 0x1cec3c684050bd6) (w 0x37640078af31186 0x420c17283611892 0x39f46ff874918ca 0x1e40bd861109b2)) (q (w 0x13845098673001a 0x1bdc3c880e5072a 0x1e0c65643878d1e 0xe041b088c3070e) (w 0x420c17284e10482 0x284c6ff874918ca 0x11ec2028fba870f 0xe1c31685d30bb2))))))) (q (q (q (q (q (q (w 0xb941b08c49046e 0x1bdc07283950f22 0x376463290830d1e 0x5ec12083810c22) (w 0x1384339800d00f2 0x8de5098dff0e92 0x8d421784ab2145 0xe0437b8237000e)) (q (w 0x319432484e10482 0x9043f580791426 0x44143e94237988e 0x1f0c3e3873b0e5a) (w 0x136455289390dae 0x239c45f8b3f051e 0x3f409b81250b62 0x1eb44f581c718ca))) (q (q (w 0x136404f83268703 0xcd43a48e95033e 0xe043058289187a 0xec44f08c0d13ce) (w 0x5ec07289e30be2 0x1fac270800d00f2 0x31941ed87910482 0x8dc37f87e31872)) (q (w 0x11fc14780b2813f 0x284a059c6ff125a 0x8de37f8c651252 0xa24191819f0165) (w 0x30e464383810c16 0xec460689e70fc6 0x3944f185f113c2 0x1fac2708a13001a)))) (q (q (q (w 0x31941bf83db013e 0x3cc486d40b38dfe 0xd841ff8c491a42 0x37643a484571186) (w 0x544f1868f1bfe 0x80c4c689a7221a 0x10c45098c650f22 0x30e4072839500f2)) (q (w 0x20b42948cee833f 0x31244a38d211102 0x341c76f87d306c2 0x1eb44f0873b08ae) (w 0x17c46ec868f1bfe 0x27ac4d389e3002a 0x346328e6b0f22 0xe5403c84311426))) (q (q (w 0x1f8c0cf80e51872 0x2ce3f5809f0166 0x2ca0cfc00f0a4d 0x10c43f18c39221a) (w 0x284c03c80e5013e 0x208c37b89ae813f 0x1fac04f8c81070a 0x39403c814d1426)) (q (w 0x1fac4f187eb134e 0x9063668c388167 0x348417283611891 0x9843a3874921ca) (w 0x27844fe84812146 0x1a3c6ff898d12e6 0x31943c88077002a 0x284c03c87eb013e))))) (q (q (q (q (w 0x3405985f10b8e 0x363c899401598ce 0x13ac47a88e1222e 0x231456e81450ae2) (w 0x38744fc89fb166a 0x25ca059c4871cd6 0x279c64080b3021a 0x17c448589e28167)) (q (w 0x1f8c61c80b313c2 0x320400680e5046e 0x284c03c87eb013e 0x284a00ac0150dfe) (w 0x17e44f186f70b86 0x543f5800d13be 0x3e62006c0e500f2 0x39ac5768d5d2026))) (q (q (w 0x27e56e8f8a802b 0x1b441382bb0395 0x21fc41581868167 0x2ce08780b2846f) (w 0xaee0a482750739 0x29c4764817d0745 0x26ac42588491652 0x37d2191c07706a6)) (q (w 0xf9c27d86fd21f2 0xdb407283950fd6 0x329403c817b001a 0x13dc3ad909886ff) (w 0xda61b4839a8703 0xaa4473801112be 0x3a147f4837f0702 0x1fac21d8da307ce)))) (q (q (q (w 0xe543c8868f194a 0x394006836d02f6 0x242a154c6fd00f2 0xdfe4f289e31902) (w 0x1fac03c80e504e2 0x298a1c0c7e31872 0x278c640814d0ca6 0x3f409389e5070f)) (q (w 0x39425884cd0702 0x30e43f586fd00f2 0xafc14b43818fc6 0xf9c1c08aa30db2) (w 0x5ec07283950fd6 0x1ea4006836d00f2 0x9c214bc6fd0f22 0xa5c2574381824e))) (q (q (w 0xa5e00980050552 0x431c2e0838306dd 0x1e443d480e5072a 0x27821c1c5a30dfa) (w 0xe6e00680791f4a 0xe6e1cd87cd188d 0x1bf483882bf1471 0x27946d2839a873b)) (q (w 0xe541f3839d0737 0xdb403c817b01ca 0xe0c3f586fd001a 0x1ea40098369052e) (w 0x339a14bc6fd0f22 0xda637e8aa30eb6 0xaa41b484cd0735 0x27921b4c6fd0fd6)))))) (q (q (q (q (q (w 0x127c287875b125a 0xa5c26888e70126 0x3941ca87eb07ce 0x1e443d4800d06da) (w 0xda403c817b0dfa 0xafc62a86b48707 0xe0c85686d9051e 0xa5c3f583e706d2)) (q (w 0x1e40bd80e5072a 0x1e443d4800d06da 0xa5e3c88da30dfa 0x3e8a1b4c6fd0735) (w 0x61c76483110082 0x2204416880d1532 0x3234208840b11aa 0x44c2c68bf70b9e))) (q (q (w 0x28bc5158a15029a 0x3b6a020c3531446 0x341b6817b072a 0x26921c1c07901ca) (w 0x1e407283950d06 0xb644f0439b801a 0x341c1839b13ca 0x1e443d4807901ca)) (q (w 0x28c21c1cb7b0dfa 0x199446e439b8cca 0x20b44cf850a873b 0x19dc44288e90902) (w 0x155c1cd839d0226 0x339c0a1864b0ad6 0xe0c2668ae70bc2 0x1bf403c800d0f22)))) (q (q (q (w 0xaa614b87870552 0x1b5c28682bf1759 0x5ec1ca85630aae 0x1e4072800d06da) (w 0x13342f086fd0f52 0x19947f8439b8f22 0x1e4426685e10736 0x1fac7ae439b8f0e)) (q (w 0x1e443d480e5072a 0xdb403c817b0dfa 0x18e41bf439d801a 0x278a1bfc07901ca) (w 0x1e407289e50b92 0x38ac23c8381001a 0x1fac623837f0b7a 0x8ec37e8ff1073a))) (q (q (w 0xa5c154839b0f0e 0x36c42bc8e4c8477 0xe543f583e70992 0xdb403c817b01ca) (w 0x1bf43c887a9001a 0xe1c623423b8476 0x126c32084b1099a 0xa5e72f90c701fa)) (q (w 0xaa683882bf1bdd 0x3bc1c387d91871 0x167472f80fd024e 0x24c36c88e70962) (w 0x24b403c80e5057e 0xaa41b48497075e 0x1bf411d87eb08d2 0xda424b8b970f22))))) (q (q (q (q (w 0x1fac11d86fd0552 0x125c14b42a988d2 0x1fac11d807901ca 0x21c0b6847e852f) (w 0xe0c6f78ae70126 0xaa411d8787052e 0x8ec34189e48477 0xdb40bd8395175e)) (q (w 0x1bf403c80e5001a 0x130c653423b8fd2 0x2fdc533886b14e2 0x2cfc5e4429786a6) (w 0x2dec154cb0710e6 0x8ec2fc807901ca 0x2ae21b4c00d048a 0x8ec1b4837f8fd6))) (q (q (w 0x1f9455c436989c2 0x1eb43e08c3918f2 0x29c43fb88b70852 0x1a241d0889b10f2) (w 0x153c36c86c50982 0x1ae42e785cd0962 0x1bf41a98e6b0f22 0x9bc00684e10476)) (q (w 0xe060728079029a 0x389c124840b1f45 0xc4442187f706f2 0x22044068f3f045e) (w 0x39ac35c838111aa 0x5341b4800d06a6 0x22da1c1c0e500f2 0x311c3d68f17032a)))) (q (q (q (w 0x388c4668bff128a 0x1e41a986b90082 0x17e430086070dfa 0x394349800d0476) (w 0xe0c38e88cc8083 0xe5402080490702 0xda4006836d01ca 0x8ec2fc8b7a8083)) (q (w 0x2b7408985aa8093 0x6543908a14832b 0x1041d18c1710f2 0x341a98049029a) (w 0x1804303807901ca 0x16341bf40418476 0x138411d80410092 0xe8c13789ca8083))) (q (q (w 0x251c4a188811762 0x311c39d86531e2e 0xd4c50a8a171bfe 0x8ec3008607001a) (w 0x39403c814d0082 0x2274375805c832b 0xa5c208840b10b2 0x375434783a30622)) (q (w 0x28bc4d88a2b18b2 0x5340ca811305b2 0x3941a987910d72 0x8ec30386fd00f2) (w 0x176020800d09c2 0x120408841958092 0x8f451590a30d1e 0x1e4408982a905b2)))))))) (q (q (q (q (q (q (q (w 0x1bf403c80e5001a 0x104270823b0c0e 0x37a088c049032a 0x25541018ab90b02) (w 0x21fc415903f030a 0x39f413780530746 0x13e42818a250c5a 0xd4c1ca87910a02)) (q (w 0xa7c37e84e1001a 0x1e4024814d032a 0x181c50a899301ca 0x44450b868f12f2) (w 0xa5e020823b0c02 0x29ac49d84b12191 0xc435880d0c5a 0xbfc11e826706f2))) (q (q (w 0xa5c6fa90a30e52 0xd4c1b683950f22 0x65414f800d0dfa 0x39403c8049029a) (w 0x18040888a170d1e 0xb8214bc0410476 0x192c61c82110e9e 0x1240a685d11eb2)) (q (w 0x25e44c980e500f2 0x285c3038a151bfe 0x10411d86010222 0x203450883a285c3) (w 0x25d2188c3531102 0x2a243a7844d182a 0x3d64170864b1872 0x5e431684b10ba2)))) (q (q (q (w 0x1e4413380050006 0x1bf41b6817b072a 0x37fc4c9829f0bf2 0x285c3478607142a) (w 0x8f418888d50082 0x286c14b8101021e 0x1240a686010222 0x3403c823b032a)) (q (w 0x188c0f2400581ca 0x1ee400580f706d6 0x126427c88a70c5a 0xbec61c8df50e9a) (w 0x1478b82dd05fe 0x8f47608311128e 0x1bf41b683950f22 0x5340ca829f0bf2))) (q (q (w 0x25e450d80e50092 0x28546ff873b0d1e 0x18040888a170c0e 0x40407e80410476) (w 0x1e40068297021e 0x251c78b8240800b 0x289413783a31102 0x1cec00290a309f2)) (q (w 0x44450a8a171bfe 0x341a98049029a 0x1804303807901ca 0xaa2002c0410476) (w 0xe8c0c38a150542 0x181c0a6805d151a 0x21ac538810b0c02 0x1455688731056))))) (q (q (q (q (w 0x394006823b06a6 0x2da2002c04900f2 0x64000882f07e6 0x7440e781450292) (w 0x20ac419818b030a 0x39ac556841310e6 0x3408580e506a6 0x1065098079040e)) (q (w 0x16642f8819b1c35 0x18642418b888093 0x1f4c2d585b1224a 0x2a9459f88e51a96) (w 0x8f41bc886b10e6 0x39cc61c87ad1852 0x37fc39d8b270822 0xd4c735868f0de2))) (q (q (w 0x144ef811301ca 0x176006807913d6 0x1f0c32784351d95 0x1eb48928d4b0fa6) (w 0x24b4739873b1872 0x2a6207bc0e51cd6 0x163c2ea8b89169a 0x44943e187770e56)) (q (w 0x23844408e6b0f5a 0x72c59f893915ba 0x2034583824906a6 0x4460898e1d1192) (w 0x27ac07b8689188e 0x2b7447088bf154a 0x2c1c1248b3f1272 0x23244068a670816)))) (q (q (q (w 0x44c00289df1c3a 0x1bfc00680e500f2 0x169c02e89e71dea 0x14006807902f6) (w 0x49c89688e680bb 0x1402485990d36 0x190469040f78be2 0x3a0c47380f30922)) (q (w 0x1bc46528aff07ce 0x166402480f70d1e 0x27844b9898d0be2 0x1e40bd80e5072a) (w 0x10402e800d06da 0x84c64440418fd6 0x2dec0208a128093 0x421c60084728083))) (q (q (w 0x43c0a68e6b10b2 0x1fac4ef89eb10ea 0xd4c411886b1e3e 0x1040728005001a) (w 0x10cc329902900f2 0x1e4020910d086a 0x3004117405d81ca 0x534036806508e6)) (q (w 0x1cec2a3901880cb 0x3c5c3d9826f01e7 0xf425c89451832 0x2164239899b17fe) (w 0x171c73586b910be 0x443421a8433029a 0x194c3d689310fc2 0x43c080902111be)))))) (q (q (q (q (q (w 0x104417887c481ef 0x3dc032818682f3 0x208c329814d0d72 0x5e442a884310b2) (w 0x1eb4810893110d6 0x4434219843506a6 0x1bdc3f589eb13be 0x1e4072800d00ba)) (q (w 0x30e45098041000a 0xf6c63240058fc6 0x5b40b988e6801b 0x126483689168083) (w 0xd1c6d0405d8afe 0x167c33281c280cb 0x3962108c6480f3 0x137a07bc3fb0f7d))) (q (q (w 0x107c1c5415b82b6 0x10f4656419584c2 0x1e9a0cdc42106c2 0x81c6f241c38c82) (w 0x390a0f2c653029a 0x4bc5b8422f82c6 0x89c1a78e9c8477 0x19042f78b008483)) (q (w 0xa860d98564852f 0x61a154c72518c9 0x57a170c06d021e 0x3a42178c4c70bf6) (w 0x36bc5a643478df2 0x295c5c4888a86d3 0x35c02890be86d7 0x35e7c280af169e)))) (q (q (q (w 0x3821bfc73b16f9 0x282c64a43818b0a 0x2ac6b58c6b094a 0x2af21c1c21121d6) (w 0x31921c3c603093a 0x4ec632439b8c7a 0x4b60968c648277 0x31921cec73918c9)) (q (w 0xf446e7436386c6 0xebe3d78c108743 0x35a21d8c3d518c9 0x2acc1a18b4f03de) (w 0xf567a48c6483df 0xf5e464893b1859 0xf6e1eb883503a1 0x31921f7c42518c9))) (q (q (w 0xe2c632425384a6 0xe3e1c78c648717 0x31921f9ca5118c9 0xf14632438d871a) (w 0xfee20c8c64878b 0x31921ffc41f18c9 0xe446324135826a 0xe4e1c98c648723)) (q (w 0x319209fc36d027d 0x4946324137826e 0x4860908c64824b 0x3192094c12918c9) (w 0x4f463241318262 0xe261c48c64827b 0x31921e9c3d318c9 0x96463243d987b2))))) (q (q (q (q (w 0xd7e1af8c6484b3 0x3192202c36d0859 0x1074632436186c2 0x96e12d8c64880f) (w 0x3192130c26118c9 0xdb41f4426584ca 0xf9e1b683e687d3 0x9a2133c36d04cd)) (q (w 0xdb40c6426986da 0x10661b68426831b 0x319220ec74118c9 0x2fd4632441f98e6) (w 0x10964618c648843 0x3192213cbd118c9 0x32cc63244298886 0x10be65d8c64885b))) (q (q (w 0x319221ec75318c9 0x2f346324443936a 0x115666b8c64889b 0x319222bcc6118c9) (w 0x330c63244699982 0x126e1b68cf088ef 0x3192252cc3b18c9 0x2a1c63244ab990e)) (q (w 0x13066c28c64895b 0x3192261cd5118c9 0x2aac63244d190de 0x13ae6958c6489b7) (w 0x319227bcd4f18c9 0x3a1c63244f98d1a 0x140634c8c6489f7 0x3192281ce8918c9)))) (q (q (q (w 0x3a64632450d9c32 0x14d64018c648a4f 0x3a9a29fcee318c9 0x2fbc632454f86da) (w 0x157e5f08c648aaf 0x31922b1cb1d18c9 0x3c6463245818db6 0xf761ee8c648b47)) (q (w 0x31920cbc19718c9 0x236463245b5951e 0x172677f8c648b87 0x31922e7cd3118c9) (w 0x3c3463245d39eea 0x181e57e8c648bb3 0x3192136c36d04d9 0x3ffc632460b961e))) (q (q (w 0x188e57d8c648c33 0x31922a1c54318c9 0x321463245218a42 0x18f672e8c648c5b) (w 0x3192324ca6918c9 0xdb472046839476 0x1a661b6904e8d1b 0x319235acfcd18c9)) (q (w 0x43fc63246c59196 0x1b561b68dd28d9b 0x319236dc95b18c9 0x2c4463243a5874a) (w 0x1bc61b68ec08dd7 0x319237bd0cd18c9 0x3c463244398872 0x5be0b78c6481e3))))))) (q (q (q (q (q (q (w 0x319237ec81918c9 0x37b463240f581ea 0x10061b684008dff 0x319238ec36d2201) (w 0x33cc632472199a6 0x1c7e38f8c648e4b 0x415a39ccb5918c9 0x33f4632474186da)) (q (w 0xf0e1e18c648e9b 0x31923a7cf7918c9 0x3b1c6324753997a 0x16b62d68c648eab) (w 0x319212fc25f18c9 0xdb486b47839cb2 0x1e8e5a88c648f23 0x31923d2d08318c9))) (q (q (w 0x346463247a7987e 0x6560ca8c648f57 0xe1a0cdc19b18c9 0x1450c436d86da) (w 0x5247df4387943e 0xdf611f837c8f5f 0xd4c1d190331f11 0x16ac3b886c68f73)) (q (w 0x8de11b83a28d8f 0x1ee23e0c10f1fa5 0x90c11f8be90866 0x29c44278c4f0f73) (w 0x2da23ecc86b10e2 0x101c1c847e58f5a 0x9c2ef480386c2 0x1ace23b86b2804f)))) (q (q (q (w 0xce410c8d972149 0xb9405d842b1296 0x14d41fc81b30382 0x2ee50089a10896) (w 0x1f921fccd79141d 0x38dc811442b86a6 0x16642f786688a6b 0x209e07f8a909033)) (q (w 0x210e71b81270a2d 0x1a62437c599147d 0x16642fa8cb11c56 0x447b1801290eb) (w 0x1a6409f85e90bc6 0x16642fa87791c56 0x1fa4500401190de 0x17a4664800e910b))) (q (q (w 0x3a92447c4cf0bea 0x17a4009865b0022 0x17d400586cd01d6 0x38ac500401190de) (w 0x394c2cc85f50f26 0x155c44240eb8022 0x198407588751ca6 0x59c44740118022)) (q (w 0x48c85e85bd08f2 0x21bc2cc85f51e76 0x442c3821481d7 0x16642fa85bf01d6) (w 0x4c0b685e88023 0x3ae008863b0c6a 0x16ec28383251d1d 0x854554851c842b))))) (q (q (q (q (w 0x394c4d084c70b32 0x161c07580110bea 0x1fa4448865f0fd2 0x26e42e840118022) (w 0x3ae5528a6b0732 0xffc62980f50171 0xec23b82230452 0x172404884a10d6a)) (q (w 0xe3a01dc3b104ca 0x411c69040b98efe 0x34ba07ac98d12e2 0x85616e8959198a) (w 0x11e656e8e1d146d 0x131e5948add20ed 0x6b40b381311401 0xf642da8ae30356))) (q (q (w 0x1ccc38286ae87b3 0x59c0d245078932 0x99a2ddc0850bf6 0x1abc2e0803505fe) (w 0xbfe3bd877d1382 0x12ba2e0c70521b9 0x23d47f945c98a7a 0x17d683089e28bd3)) (q (w 0x356c52d8603125d 0x14dc32346359d02 0xdb6382836c8c77 0x196e29b8579033d) (w 0x197e740859b0c6a 0xdb2366c4131009 0x15540cf436d8cbe 0x1c34570850b0a72)))) (q (q (q (w 0x166c3c38603093a 0x18d47408d5b14b6 0x196c27d436d86da 0x3a042cd863506da) (w 0x13ee3798e7e86db 0x143c282808508f5 0x142c04d868c8a73 0x356c23d8a0108fe)) (q (w 0x432c24e842f1d02 0x1556382860306da 0x3ab41f2876704d9 0x56e0cc815a84db) (w 0x10bc13682ff0f52 0x189c31084fb1c92 0x14e42bc8537001e 0x416c6ad8e812196))) (q (q (w 0x142c02d84cf06da 0x12743828603010a 0x56c55a89ee8333 0x189c26780590332) (w 0x3c27d850b0c42 0x14dc7248555010a 0x1c1429c857920b6 0x3a04301836d2196)) (q (w 0x291a0adcd5b093a 0x2b820ccc9d70f36 0x4362136c49d0ec2 0x26044eb82070826) (w 0xadc5b683b912de 0x1d8484a823d0586 0x28ca15bc05f02b6 0x17d415b82ff9646)))))) (q (q (q (q (q (w 0x178c136877b0b0e 0x4fc04e869901de 0x166c3108e490052 0x14dc2c385890c8e) (w 0x56c24e850b0a0a 0x1a644ec409d8e0a 0x356c1e38b1f1e5a 0x1274756870502b6)) (q (w 0x1a140fc426d8696 0xa43a08e48856f 0x38b21b6c49d0126 0x1c1424e8029006a) (w 0x10ac52343e59e16 0x2a744b7898113ae 0x11ec34c8e691d8a 0x3c2c0ad8d5b07ca))) (q (q (w 0x8f45e743e58b32 0x19b4868442b922e 0x4431086470856 0x420402e82668857) (w 0x245c38287e30f52 0x25bc215898080bb 0x245c287802b00ba 0x18842ee86470c76)) (q (w 0x127400884cd07ca 0x4604e870502b6 0x17628a843b09bd 0x27426f845b20c5) (w 0x1e5c71243e58022 0x39247be88d721a2 0x28cc2cd8625040e 0xf9426488910c8e)))) (q (q (q (w 0x25bc04e805d0826 0x44513898102b6 0x1a6407682b680bb 0x15848318e4908f6) (w 0x36fc26f878706da 0x1748088b93136e 0x1c140ad849d1ab6 0x418a02ec011013a)) (q (w 0x17400284df0fd2 0x191a008c09d0022 0x1e1c0438507126a 0x1c742008e490f22) (w 0x56c24e80110006 0x402409f40118e0a 0x16f42e287870b3a 0x1c140ad849d0022))) (q (q (w 0x21c73d800e8023 0x166c2a7847d0a0e 0x16f406a84910f0e 0x44382849d1ab6) (w 0x11f42bc889e80bb 0x356c2ce819f0a9e 0x132a04ec705093a 0x1aba06ac00f0af2)) (q (w 0x11fc282813f8ec2 0x274724812708f6 0x190431c80d51ab6 0x1274382801100ba) (w 0x2741b685c0813b 0x1274008805d0c72 0x18f428e40118e0a 0x9c43c3819f01aa))))) (q (q (q (q (w 0x356c09d8b711c92 0x127400883a50e0a 0x16f42c3864680bb 0x11ec28b847d0a0a) (w 0x441d287051ab6 0x419204ec05d093a 0x136a06ac0d50afe 0x2720cfc63d0f0e)) (q (w 0x440cf849d01aa 0x2d14365409d8e0a 0x275c10388f0856f 0x17d44c0896f1466) (w 0x1adc1c489cf02b6 0x3f431b805d0ec2 0x1e24832856b1c92 0x67c291877b1cce))) (q (q (w 0x18841d28d5b0e0a 0x166c24e80110b7a 0xe2435b405d813a 0x1741b6c7a90ec2) (w 0x67c29190650ef6 0x166c72483a51ab6 0x12743828011013a 0xe2610181f880bb)) (q (w 0xe241f2cc7b1999 0x3c544b78a3312b2 0x174285804d0096 0x18dc0ad877b06da) (w 0x189c3108e4901fa 0x16242b5859b0b7a 0x67c04e852320ca 0x1c1400883a51ab6)))) (q (q (q (w 0xf944b7404b893a 0x28cc4ac89b3040e 0x4fa02ec98112de 0x27429190650096) (w 0x356c00883a5033e 0xef2008c705093a 0x12e284804f009a 0x1ada02cc0592115)) (q (w 0x261a04ec73504c2 0x3b0c52e413f852a 0x194c0a68f571eb2 0x29fa0cfcaa514d6) (w 0xa563d68d3f06fe 0x400c025c0590095 0x12744e0809d1ab6 0x1663828b930f12))) (q (q (w 0x181a1b6cab313dd 0x3cd46e0437f810e 0x37c11383048713 0x204284805501b6) (w 0x9dc1c48959069e 0x259c6ad837f1366 0x17fc51985a709c2 0x127435b85ef144e)) (q (w 0xc8088a3d0e0a 0x2ae4008860113ae 0x442d384e100b2 0x169c2708ab880ab) (w 0x11941c740598022 0x36e3c485ad0252 0x1a0c09e84650721 0x15402c80db1402))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c3c480110c02 0x1c1435b87610e0a 0x10246f34055893a 0x14fc4f781430986) (w 0x280409487df0c4e 0x345402a8265093a 0x259c2c489590416 0x28cc32985a709c2)) (q (w 0x18042f78a270bfe 0xa4439240db8022 0x36c55c835f0b9e 0x1c1404e8d5b2006) (w 0x15412d80f1093a 0x1dec2d384e10022 0x199c3ad847081b7 0x356c3c080db148e))) (q (q (w 0x15fc24e8705013a 0x17206dc0110c02 0x27ba02ec0fd0276 0x29e43e584090986) (w 0x1ca402e868111c2 0x256410580db0d5e 0x259c0ad856b0b12 0x17fc51985a709c2)) (q (w 0x127438280110c02 0x29fa02ec05504b6 0x370410387ad0ca6 0x1ca44f788671302) (w 0x259c382849d0d5e 0x17fc51985a709c2 0x4430085ef144e 0x335419c876881b7)))) (q (q (q (w 0x3c40b782c10b9e 0x1dec354805906be 0x15412d805d01b6 0x370202ecd5b0e0a) (w 0xa4651380db8ca6 0x18042ff8a330bde 0x20b47ec43058022 0x19ec5d088e90962)) (q (w 0x534382820706ff 0x5341bf4389944e 0x127438289ef060a 0x17bc513805d13ae) (w 0x13844b385ff1466 0xdfe00886010b4e 0xf9613782771169 0x1ca41f28f571795))) (q (q (w 0x7f41e5855d0ed2 0x1eb4320894b0186 0x36a45238b130366 0x25641a787e7170e) (w 0x3941bf82030416 0xc141c489810276 0x26cc1b6896713de 0x1744eb805504b6)) (q (w 0x289c24e8705013a 0x18042ff8a330bde 0x13842d38d5b0022 0x23a41058c24860b) (w 0x16244ac8c45105a 0x15412d89b3060a 0x289c02e89d7029a 0x17fc3008a330bde))))) (q (q (q (q (w 0x442d384e112ce 0x1767be8dc080ab 0x28cc0e38207031a 0x1da20c6c409144e) (w 0x106c19c83058e96 0x190468a894b1572 0x1aa40c689810c72 0x13844b387051ab6)) (q (w 0x18042f785ff0b4e 0x25620c6c0550022 0x291c7be820b1a1e 0x252c20d83390fce) (w 0x18e40ec81db1a2a 0x6643c641d98812 0x42c1fb8f7d2092 0x7644c08405040e))) (q (q (w 0x356c0c685071572 0x28cc2d384e112ce 0x16cc2f78a270bfe 0x102402a80110c02) (w 0x76420c418d85f6 0x3dc3dd85070c8e 0xbec0c687810c4a 0x169c27089671ab6)) (q (w 0x17bc51385ff1466 0x3de02a80110c02 0x26040c6c20700b9 0x2ae42048a3303b2) (w 0x259c6ad80f7122e 0x289c2ff85a709c2 0x3de00886010bde 0x2acc237886d07d1)))) (q (q (q (w 0x252c4df834f1b52 0x80c105863912b2 0x41fc53f856b1302 0x291c3d6865317aa) (w 0x1ca439a89ef0fce 0x12746ad89170d6e 0x13844b3870502b6 0x289c2ff8a330b4e)) (q (w 0x15400886010bde 0x34b413340f781ee 0x82c4ac89bf069e 0x6664a58d150406) (w 0x29ac83589990579 0xc545f3885d04ce 0x102c208834b11be 0xa5433d8d051a7e))) (q (q (w 0x29044ff81991efa 0x1eb483f8981047a 0x252c2a38d150ca6 0x82c06e89588333) (w 0xbf414a85670406 0x252c0cc82f71c8a 0x260431c86411a2a 0x291c3d6865320fe)) (q (w 0x289c02a80f70fce 0x259c2ff8a330bde 0x4430085a709c2 0x81c27e40f78e0a) (w 0x138407b8ab883b3 0x36a207bc0110b4e 0x16746d441db824e 0x30c20edc1db1e4a)))))) (q (q (q (q (q (w 0xf1c14f8a011e2a 0xd2c52a9136852b 0x3cf428380b6857b 0x142205bc1b503c6) (w 0x314193875b1ee2 0xad423280b705ca 0x10c41098d29057a 0x3c5414a89d7221a)) (q (w 0x41fc4c091291402 0x1f9c52387ad0ca6 0xa7c756825d0696 0x169c27089671ab6) (w 0x17bc51385ff1466 0x1c1407b805900aa 0x2de0088601093a 0x345410981b703c5))) (q (q (w 0xa561f4845f0096 0x275c1a98ad51e9d 0x283215ac4310882 0x1bc48948a01052a) (w 0x1e243bd82f70daa 0x28f415a87350d5e 0x3c9407e82670c5e 0x56c05b89b30a9e)) (q (w 0x16424e870501ee 0x443008055047a 0x41241de89d6852b 0x1a6410384130536) (w 0xad414a89810e3a 0x28f4357877b0f12 0xb6c317873501fa 0x259c2a782671e4a)))) (q (q (q (w 0x17fc51985a709c2 0x16411e85ef144e 0x56c24e870501ee 0x180405b89b300aa) (w 0x66452340b78022 0x1f7c2cd85070fce 0x2dc01a82631e4a 0x259c382849d00b2)) (q (w 0x17fc51985a709c2 0x442f78601144e 0x280a05bc0f700aa 0x12c2b585891ff6) (w 0x76a025cba513ae 0x25644c08589069e 0x13844b3820b040e 0x17fc3008a330b4e))) (q (q (w 0x1720ccc0f70022 0x49c02ec9810826 0x17602e8a2683b7 0x194c0258ba51d25) (w 0x4e450087e7148e 0x28f451381db00ba 0x356c0cc89b301fa 0x28cc2d384e112ce)) (q (w 0x40444e085ef0bfe 0x1f7c35b87350f12 0x127438280b71726 0x44300805501ee) (w 0x442d384e11572 0x3cb489484e48097 0x2c7c1e3826d076a 0x15400886011ab6))))) (q (q (q (q (w 0x2e4c3ef87891382 0x2dc35b873501ee 0x12c1a58705093a 0x6141378b6280bb) (w 0x44a409c8f15059a 0xd4c82484131302 0xd2c02e89d7029a 0x169c270896700b2)) (q (w 0x18042f78a2700aa 0x2e4c3ef80fd0022 0x3dc24e8705016e 0x27ba025c04b053e) (w 0x44300804b0332 0x3f4478d89ec8023 0x29ac3298aea8097 0x53421b4055954a))) (q (q (w 0x1ecc2c9888d0b9a 0x9841c84059958e 0x2de5e08a9880bb 0x6ba07bc3b1045d) (w 0x5cc06341998c82 0x6be63389b2818f 0x79a0edc7950e9d 0x26a2131c0ab026e)) (q (w 0x12c424a85eb007a 0x9b63ce86b90b8e 0x13b20aac11302a9 0x3e9a14ac4830ae2) (w 0xe4215acd450616 0xf47c542bd86a2 0xcc29d83ac85ef 0x3ed47c542fd8c8a)))) (q (q (q (w 0xc9e38486c48617 0xbd219ccc5b0721 0x37ec51342f5902e 0x1ee4583436d941e) (w 0xe262ac8f2086ff 0x121c37085e91189 0x87c5f443ad9c3a 0x87e21a8a71154a)) (q (w 0x141dac7eb13d1 0x22c03f8a008797 0x4e41c143e5835e 0xfde01488b28707) (w 0x391220cc619035d 0x357a215c6f90b12 0x5243f9442f8dc2 0xf7c5a0443b828a))) (q (q (w 0x11ee1048eb487bf 0x1a0217ec2fd03cd 0x129c6e6447f8412 0x74c40f44958012) (w 0x399224ec20f0aca 0x313a035c10f00d6 0x44ca253c077119e 0x6147cb806d169a)) (q (w 0x1b641588e50316 0x4032261c1131c51 0x17cc11744c9842e 0x191a265c1350762) (w 0x3e0411583250c42 0xec40b38de30352 0x10f429d85f3026a 0xb4c0d741a98ac6))))))) (q (q (q (q (q (q (w 0x3de09880f689bf 0x17d407b85fd1465 0x3dc2fb822e81ef 0x3de2fa83b10262) (w 0x8ac2da87ed1401 0xe4a272c5f70762 0x11ac2da44ed81ca 0x248451985fd0f06)) (q (w 0x17d41d880f709ca 0x13963c4838c81ef 0x6ba27dc26f1995 0xa3c79144fd8696) (w 0x148e12d81ae8a2f 0x3e7a29cc7eb1465 0xec411585f702ce 0x3de2fa80f70a72))) (q (q (w 0x8ae09680e50d69 0x14e60908363071d 0x44fa12fc3ff04bd 0x8647b2453b8bf6) (w 0x155658f84c08a9f 0x13022acc2650e99 0x6a433144c182de 0x6a61d881350be6)) (q (w 0x181c12c8b171a25 0x26c389899107be 0xec427087a30bf6 0x1b6c096854287bf) (w 0x8c4183454382f6 0x34ec7aa423188d2 0x28f466c8b49085e 0x2d1455288f51272)))) (q (q (q (w 0x2cfc28b86df04de 0x107416488bf118a 0x4840ce8e1d1402 0x94c12f839301fa) (w 0x11bc73c843105ce 0x287c4d083b11cd6 0x11fa164c673032e 0x3f42d189590aea)) (q (w 0x238449b8ae91c3a 0xb242048bed0f8e 0x65c50f87ad090e 0x2b8c16942c98ce6) (w 0x96e2c0825b0e0e 0x58c10c82c907b1 0x150c4c0825b146e 0xf7c3f58a47141e))) (q (q (w 0x65c2fa83b10696 0x345a0cbc0f70ce6 0x5a4260425b9956 0x3aa42da8a008593) (w 0x1cd411842d38bf6 0x11841698ab304c2 0xec40d489a108c6 0xaac47442318ab2)) (q (w 0x1a0411e86e504ee 0x15d4104838b147a 0x25641b0871f00ea 0xd3c3fc875d0ec6) (w 0xb4c2378a0f0652 0x268416489d70762 0x260410c81a90ab2 0x1bf20d4c231025a))))) (q (q (q (q (w 0x6a41c683610ff2 0x3dc2fa83b10462 0x28dc4d08197035e 0x1cec35387688353) (w 0x16143998d4b0f1a 0x7fc05d864b0bae 0x1efc05080c1174e 0x16d40e0838f0346)) (q (w 0x4841b185a10a06 0x177c1fd8a471402 0x268455983b105a6 0x19940e240bb87fe) (w 0x2c06281ff03ee 0x24c45598aa50176 0xfec1ff87c702c6 0x39410c87ad0bbe))) (q (q (w 0x2e52389a10812 0x2564104857517b5 0xec405dc54f0112 0xea062c1310f5a) (w 0x4c40628a0f165e 0x102407289810016 0x3dc2fa8a370352 0x8ba005ca47032e)) (q (w 0x2ec507403b8bf6 0x102407289810076 0xee3d681310762 0xec401d842d0a9d) (w 0xee09880f70bea 0x283c5978b170bcd 0x2ee50081671342 0x31624385751669)))) (q (q (q (w 0x31405d878b0715 0x260407e81210412 0xec411585d30726 0x17d42658a1f01ee) (w 0x5740b38a008177 0x1b9c243875682cf 0x283c10c82d28353 0xec405d823d0352)) (q (w 0xec2658a1f035e 0x65c00585f5148e 0x317205dc95901ee 0xb4c50786e7090e) (w 0x1f1c49b8bb50432 0x256405d84090f5a 0x132c50f81af0762 0x2c2fa8a470076))) (q (q (w 0x1ed205dc0f7032e 0x35640ff8acb0c96 0x2acc06090d30f92 0x25043b8858f11e6) (w 0x2a4c4eb8937114a 0xc243d687c717da 0xffc2ef89810aaa 0x2904735840901ca)) (q (w 0x121c37382291342 0xec41a78e788457 0x2ba447981928463 0x48405e8a008327) (w 0x13c402f854f01be 0x28f4021826d0ad6 0xb4c50781671342 0x10e2fa83b10452)))))) (q (q (q (q (q (w 0x34ec3b4820d1849 0x10c35c89770e2e 0x144c42d883d1136 0x1cec33787290e56) (w 0x1eb452b87d30c96 0x334520817b1cd6 0x24dc4709125114a 0x2d241a182e70326)) (q (w 0x8c416e8e110862 0x8ac25689411342 0x1a4c0d786e702ce 0x8a41698a0f090e) (w 0x287c07b83b10176 0x291c005803b0996 0x1f9c3f585f5032e 0x80c1048e2e8017))) (q (q (w 0x169c3398ae5031e 0x419c5f3403b8b8e 0xbcc1f68551062a 0x341469f8ba31efa) (w 0x194c3d6858d1dae 0x3bc449187528087 0x2a4c2b58a0f0462 0x8240e6895917b2)) (q (w 0x268452082190086 0x171c2d3867313fe 0x45432987ad0b1a 0xec4523803b020a) (w 0x1d4422581fe8177 0x2c2e3802700ca 0x177c06083fb01ca 0x4422013c2191342)))) (q (q (q (w 0x39400589810412 0x15ac5ec40cd948e 0x1eb40668959004e 0x268420483ff1566) (w 0x291c00586530ce6 0x3bc43758a00804f 0x2c22066c44b108e 0x2b7406680fd1536)) (q (w 0x97c21887d51282 0xd3c73c846f0f5a 0x194c2e382190ce6 0x291c4d083b10016) (w 0x1d6436c40cd804e 0x1440278a3d0dba 0x28dc3ea81a30042 0x984218844b1402))) (q (q (w 0x1fe473c846f04be 0x1bac32483d506c2 0x1ad410c817b1342 0x194c1d884e50c46) (w 0x3de52387ad0016 0x68c0d380850c1d 0x28cc2258a0101ee 0x2c2e383b10432)) (q (w 0x94c1a58e78810b 0x41635a82350762 0x26043fc84390335 0x156473c8a370176) (w 0x8d408283b104be 0x3dc50f800b0d6a 0x45402140bb9466 0x182c4c082090076))))) (q (q (q (q (w 0x287c05d808501c6 0x28cc06680f712b2 0x2c7358a41148e 0x2b4c0d7403b8762) (w 0x1f9c3f5803a8087 0x9c519403b8fde 0x1fac01d87ef0fce 0xee10c8dde804f)) (q (w 0x2564523820915c9 0x280410c8d290fce 0x4c407e8a331302 0x1fac0138121025a) (w 0x1fac584800b0fde 0x2c240134085804e 0x2b7c61a40bb8fd6 0x2ec01380fd1b82))) (q (q (w 0x28cc3f5800b010a 0x6ba042c7ef0fd6 0x105453640838106 0x31dc3e387e11a76) (w 0x1eb43298fe70506 0x163404287e7148e 0x238445f8aa51482 0x2a6c59f893915ba)) (q (w 0x4b44c080fd141e 0x2ee151800b004e 0x80c1048d2912b1 0x3f43048a3315ca) (w 0x21451e812d1302 0x9c09081311402 0x2c3f38a470176 0x2140138135070e)))) (q (q (q (w 0x1c440d7400b8fd6 0x21612281a8804f 0x23bc08c8b45082d 0x2ee7508c071ea6) (w 0x17f4002815d1bb9 0x3de16781ae819b 0x3dca082cb5d035d 0xd1418341158792)) (q (w 0x4861038bda8233 0x78206cc0b101b1 0x6ba098c1b3024a 0x1ef403c41938e26) (w 0x65e33584d480f3 0x6f20cdc0051c75 0x88409541a985c6 0x6f61108df28257))) (q (q (w 0x13fa0e6c21d1a51 0x4e443b42298422 0x8c628a91108457 0x423211ac5850481) (w 0xd7c39242418dce 0x98610c8e3284bf 0xe8211cc23921c5 0x1c032426d8f2a)) (q (w 0x19638c8a6c800f 0x9f2141c00b0c59 0x1b947d4427d8e7e 0xb2638d8ac68557) (w 0x752167c7191b35 0xc3c15a41d5a12e 0xb4e2248fc2856b 0x6a171c7970da1)))))))) (q (q (q (q (q (q (w 0x8747fb401b8dc6 0x90e121898a8653 0x231a1a1c5110a49 0xcf40d7434b8f5a) (w 0xcfe19f81ae867b 0x6ba1a0c341035d 0x94c0d7425584aa 0xcc619881ae84a7)) (q (w 0x6ba1a4c349035d 0x1c540d743878e16 0xec638381ae8743 0x6ba1eac70d035d) (w 0x1c040d743d98df6 0xf3e1e781ae87bf 0x6ba1f0c3e1035d 0xf4c0d743c7878e))) (q (q (w 0xd361a681ae87a7 0x6ba19ac335035d 0x2540d743338666 0x26604c81ae812b) (w 0x6ba04dc09b035d 0x22c0d7408f811e 0x1fe03f81ae8117 0x6ba043c087035d)) (q (w 0xf340d7425984b2 0xf061e081ae879b 0x6ba163c2c7035d 0xa1c0d74285850a) (w 0xa2614481ae850f 0x6ba147c28f035d 0x95c0d7428d851a 0x97612e81ae84af)))) (q (q (q (w 0x6ba049c093035d 0xb140d742bf857e 0xb0e16181ae858b 0x6ba145c28b035d) (w 0xb2c0d7400d801a 0xb4616881ae8597 0xa620d7c2cd035d 0xa7c14d4299853e)) (q (w 0x9ae14f826a8537 0x9a2133c29f04cd 0xa7c1f54269853e 0x28614f80a0859b) (w 0xfa2051c29f0145 0xa7c1f343e9853e 0xdae6b2836a853f 0xf9e50087eb11cd))) (q (q (w 0xb421f5c93b0f85 0x2b143d4441789fa 0x10e63c985fd083b 0x2782224c28d0db1) (w 0x11864f389df02b6 0x387218dc31b0531 0x2b7456c8bed06e2 0x1e7c2244463890e)) (q (w 0xa5614a83128893 0xc4e56e81131c39 0x39c419680451f21 0x1dc12287dd0482) (w 0xa341e383b2808b 0xab45ef902688ff 0xa1420d44ad8562 0x11045ad83b308de))))) (q (q (q (q (w 0x13061ca83c702ea 0x43c0c3801d06f1 0x105e1e384168997 0x13563d083cd1e99) (w 0x2b419f808b01c1 0x13fe14583e6815b 0x1e547f583b3100e 0xd341c04503879e)) (q (w 0x40c85c87fe8703 0x27cc274824a8207 0x20bc0d885110c36 0x6074803f0002) (w 0xb5433c856f0151 0x14c44be80011a7a 0x21cc59f89f51812 0x1fcc4cd8a67102a))) (q (q (w 0x20940c5803f02ae 0x3a4089913b098e 0x7445618a668003 0x62c01f800102ae) (w 0x3a408984c7104a 0xdcc3ba85ae8003 0x6600e801f0032 0x20c45748ad11739)) (q (w 0x62c00c8001039e 0x608984c7104a 0x200cd0751481 0x35ba000c2070826) (w 0x2e243b68aa511d2 0x1234411882d081e 0x41e42618a77192e 0x4341a9800113f2)))) (q (q (q (w 0xd0426f401d840e 0xd0419a82e4803f 0x3c00483e6807f 0xcdc89c40098026) (w 0x4e199851a801f 0x28a054c13b09d9 0x47c1f340298052 0x88c6e4891d02ca)) (q (w 0xeca074c1690792 0x3dea0b2c28b02ee 0x1e842cc8df71ca2 0x92e8758e368363) (w 0x92c3cc86390cb9 0x6e407d42d59032 0x24c04383e681f7 0xcce09c8e688373))) (q (q (w 0xcde32084a30b89 0xf9a0d8c1690361 0x9b63c5859d04da 0x2d1449d86cf1a2d) (w 0x10721b9c86b101a 0x137a207c0270f1e 0x974651441d869a 0x12a625488b28947)) (q (w 0x130e1e48b4b227d 0x13a62f18f8503fd 0x99a12dc25b1e9d 0xd9401f44eda102) (w 0xf361e684d505a2 0x126624c8705172d 0x1aaa26ac52307b9 0x76c09a83c304da)))))) (q (q (q (q (w 0xf3c1d087a884db 0x35620080d48787 0x37da06cc58501b1 0x142cc8ddb00a2) (w 0xb41fb40518f26 0x400c0fa880e87ef 0x14462ec826c8803 0xb4226ac38709a9)) (q (w 0x124e1d983b90926 0x6cc0da8e0307cd 0x157a28bc1fb03fe 0x2540d1451b8a46) (w 0xa341ec82d08a4b 0xd5620583548a63 0x354a2a1c3a1193d 0x22c20e455580fe))) (q (q (w 0x1e5430083c2883b 0x156612583e68787 0x42da2aec0bd0186 0x1f4c55b8d4b1f5a) (w 0x157e3d6868b12ee 0x297c39682490d3d 0x97a124c4110e5a 0x97e1ff85df050a)) (q (w 0x105a1ffc255035d 0x158e04381930516 0x13c172825309bd 0x26c29d4567850e) (w 0xf6414489868a77 0x159e2b382ca8adf 0x1dd42c987c11701 0x23c1f3457f9492)))) (w 0x95427f408f8106 0x5dc39c44938926 0x14920bbc3c10516 0x4ff81fa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,21103644608689889222142122593307795479),(2,2040039),(3,7674683292164526555269),(4,14631420108),(5,12953264180),(6,136901613223976),(7,4462645154196358473610754666889351),(8,15369674953),(9,7674633752568625463336),(10,1012754948353597334298070089753),(12,107),(13,38387195256940211869229097),(14,1416241616613740110767345801322333400021049369),(15,8560118007651430891560),(16,948327659004252305221149712408),(19,16712015912),(20,7379382258549992243241),(23,544755279439118145865691381904),(25,116561655931021),(29,7969898769482849132679),(31,102266460979240),(32,118210386124932),(33,9187586560124268249128),(34,2329659641079797816247663598083420716136366833920909656068),(36,8080543202377496428684),(37,1012719580152844824450391343129),(40,75263602232841539947774089),(42,15237582622516415488022),(43,574474001738252496559116836999),(44,2341909112827688447965376896526818049441653630340134453273),(46,8449455560357066211380),(49,31133308234798268361678855),(50,4021840609816753848364),(53,18135842833758628912242693),(54,71282427402458384919758670520266203156),(60,120960977658043),(61,17613731421256547063769279142847102980),(63,79723788034088),(65,84121834545192),(66,30528955996465790372356113),(67,110510113611816),(69,79723788017704),(71,84122438541352),(73,110510113595432),(74,84122371432488),(76,110510650499112),(77,110511187370024),(78,1044961020786090036),(79,126034427787417572067147782),(80,7379346223155702169641),(81,7379382251952721133609),(84,7859182271294428389428),(86,7674624745369370665000),(89,30528070408622418444886021),(91,6288024878813484704637954325651478),(92,1112490274037334068),(93,314467903544966815519147991081),(95,71938096854073946101915783),(98,30528955996465788962897937),(99,8191322756459131043975),(100,932349588282925222),(102,1121514518138265747),(106,574469468081893944216339406901),(107,569512871704852527901645709457),(108,7563885732482690121863),(109,1116998816970301527),(114,106115556941876),(115,4685909891720541708343),(116,7969961819877565243545),(117,1022608598670229526448183894038),(120,127008962437172),(121,574474001590606467129653715023),(122,574470072655547270769302569096),(123,8560118003803140194344),(124,3726679198787596525600),(125,7748474770410060284051),(129,122416283404793580322078724),(130,7416460413525533196328),(131,262468980252917933260457435157),(136,21103644618597036756691445838835523609),(138,7932969250889076621465),(140,8707732500884695056524),(141,631424986976031819071848169606),(142,402911604102222175156457729655256865980422),(144,4501442447133477412889),(146,86321663205428),(148,117107988783156),(149,7969700589106730508421),(150,86321931657268),(152,8117414157133615882292),(154,117108257234996),(155,86321663090740),(157,117108525670452),(158,117107988668468),(159,9076843046387410395271),(169,3136266277794537988117),(170,93694924242954495960981525),(171,25994340335139282386731012),(173,125908377215129),(175,972895730905170073),(178,7932955736791659372584),(179,1117010915356762244),(183,8449478085502699847732),(187,968374534258720808),(188,14020912671778255814701),(198,74960521696216457356222489),(199,4685909891720541290516),(200,1585320401457225801),(201,15638011944),(202,8449478081654073696308),(203,118761685901447),(204,64382863906313925882445969),(205,9187478466036428816584),(207,1022576859423557065249462099972),(212,8080543201829485658269),(215,8560081975006121230376),(216,4665489063924477499872734055162009),(220,110510717607976),(222,6789108968389319204997),(225,9187446939738988642461),(228,1711434930824912923),(229,11363649242107861958661),(230,110513871790215),(233,113260906021007),(234,58337644395335181254402189),(236,3579060193707361017881),(237,1121523865061089332),(242,38387453493357688700248089),(244,7674638251220450508936),(246,99135754568056224505602065),(247,544756488549490770724594622609),(266,614076596539639133972722679824),(269,9076843046387409870887),(271,15237582629110666403887),(276,923348435066822791),(277,8043753310768690602117),(278,421971238626495623837783361260723659489286),(279,7969961819877632319636),(280,1040457422635442381),(281,31435207625812043975131144),(282,923344037020311688),(283,16624574865259053319356424),(284,74356059178275094559817878),(285,7969952819276588228761),(288,89464237222577361268318233),(289,51509734987502575441508606129801043986),(291,13134536697924534214661),(292,4501473983878291431469),(293,7969952819826344042629),(294,10773132750418941878276),(295,10773348923201055662084),(296,6004316231099598000573751083728900),(297,95118829191208),(298,95118829854760),(299,125905692565544),(300,90718635196456),(301,257522661627091298389806456873),(302,125905155432488),(303,74356059200793091890380840),(304,1040437629412630681),(305,66497856775238581174181940),(306,125905155432500),(307,774709854475821097),(308,1026915284113858601),(309,1026915284114505769),(310,616559429417592362816523763764),(312,986407079945412756),(318,38387896246749454301323311),(320,6653432566578965862610439078215684),(321,7969898764533436194868),(322,100617059360808),(323,96218475716648),(324,127005338427432),(325,100616522227752),(326,127005875298344),(327,127004801294376),(328,1117010368284860511),(330,267917366304858986892813368242517855957049888458981442),(331,7933059331129169125523),(332,819750800901324841),(333,1035923583015108649),(334,1035927981531652230),(335,7084382990301290471465),(336,7637807818416422305939),(337,16644579424),(338,1148536114828992690),(340,846777896961876020),(341,124825391327875845084078121),(345,99135717629532080812924953),(346,115465624213968196416708655),(347,15237506057474526461990),(348,9187325323304106098740),(349,250085952861235343942498852871),(350,846766899831668787),(351,101716033871912),(352,106115288719412),(353,101715899654184),(354,128104178720808),(355,128105520898088),(356,33551455035463848864268334),(357,8560118009300832780328),(358,9150449853405433364521),(359,32946918338680239438708780),(360,8560118009300832550952),(361,609128765908023778923515134096),(362,631415616694129672019758039197),(364,3579060210200169848857),(368,10330505473188882989061),(369,5172633488774476053746941877870742),(370,102266259734690),(376,118211393167513),(378,1783485376896278532),(379,102763675765571676409503764),(380,105016045478050),(382,4543784698248191020861943228563596),(383,1835104),(386,8707908152267560583343),(389,8052958443916097734495101457440774),(392,8782545818294187353427780193894404),(393,15385039467770274029593),(395,631425288912419899384035377314),(396,609136927743874817037295599753),(397,860287595594170409),(400,67102983767830900373586054),(401,250085952861235343942901571609),(402,999917878961578119),(403,9187509991233014669364),(404,544751954929962656136533475464),(406,169328750534692),(408,106114751782952),(409,75263823593770421912314005),(410,11879702568),(411,8449581680390233628820),(412,102765631444746093971669044),(413,5152286701149666038394332898271368),(414,106114751766568),(415,97318390079528),(416,11879686184),(417,945824577319972455321262596140),(419,1071983719337238694),(420,106114751537192),(421,572004987136548893),(422,11879456808),(426,169328750534676),(427,15385134050510213914643),(430,32946918298147842523758608),(431,12282388532),(432,12550823988),(433,12013690932),(436,983027153613884326894985486359),(437,7748194933777994114737284500135980),(438,103372308125991632708026390),(439,9076816019291618295955),(441,93393356951906683885903913),(446,11363464594522804396052),(447,422001312835929902599890839002511841738777),(448,7563885725885284810792),(449,64987622045113203347824773),(450,10330505466592283009046),(451,136904835899432),(452,9076843046387410673871),(453,846777896962129972),(454,846777896961998900),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(460,15237433991081509568534),(461,1013428127953821748),(462,1121500773102043188),(464,136904835670056),(466,972894630654926900),(468,105563585749045),(469,5704687645),(470,3800484189480675475476),(471,436900847008841760),(472,15638241320),(473,855785096552431766),(474,16711991398),(477,2892057),(479,130307430523052),(480,101717106917416),(481,1121513418693992488),(482,136901614297140),(483,106115288719400),(485,2039910),(486,574469164743476751457884110888),(487,136901614297128),(489,106115287646248),(490,128108474212392),(491,237500216344596),(492,15638257704),(493,3136216726102398369804),(494,9187523500929902125108),(495,128108608430120),(496,136902151184424),(497,136901614051380),(498,1116972981668618280),(499,9798992004),(500,9150418326556760252457),(501,28992028780),(503,103915459944500),(505,828757449729155124),(507,972895731307323525),(508,84633957858827069777190932),(509,106115557187636),(510,9187586561773535436852),(511,70124191570776442023223336),(512,552184128711380047282132197521),(513,1121523864994226360),(514,851282595698409525),(515,103916399468596),(519,1148554808673902632),(523,8560158545545769582632),(524,1031427681042202664),(525,869298643609600157),(526,8560118002702353473576),(527,1121499673590530100),(528,9076626847211917049908),(530,851275997957562420),(531,1121496923536261172),(532,1148524020133707828),(533,8781690621112198930577),(534,846777894210412596),(535,13134568225872584286281),(540,1121523864993734696),(541,14351864157159685283844),(542,968391031027605556),(543,8523265057949247488175),(545,828760199582089268),(547,77075810226508329184862231),(548,8560329705973257527336),(549,136349710737540),(550,74960337620641670507839540),(554,9076626847213594787892),(555,65288783462737805420044340),(557,2031841),(558,515041394061004091374806638734),(560,864775247806234696),(561,15385052987366054633525),(563,65289853509024612403519621),(564,1022420481855488052),(566,70126147164364328548991125),(568,77078245444448234050519202),(569,119998505593084561550655492),(570,8376949633909195151592244694401028),(571,1022418281489924148),(572,15385701575531384348692),(573,3579051200252001624081),(574,950348591616016516),(575,8523265061247782141992),(578,99135754586083817758990406),(584,990910679572783251),(585,40878466845031459475914359228731555880),(586,8560320694376492990597),(588,1031443075682607240),(589,103915594154037),(590,57430138351365318950174864),(593,8560320698775009009704),(594,1117010918040322100),(595,255037713018322819097787834388),(596,8449581681490282053765),(597,118208037281844),(598,517288354369494610625694382331703815438344),(599,1026937276964839556),(606,262474421489161483201370275844),(608,64986884071754269598130216),(609,7969961819877565210759),(610,1648378493358686254),(611,1878047777884643348),(612,8191286718313780134033),(613,93097618525725993520513029),(616,8412688192242478899252),(618,9187509990130280988712),(621,7969952822025367101492),(622,1035941177416278150),(623,8560118009300698333224),(626,1022420481855356980),(628,569519521424225362099119063190),(629,7121289989798958989364),(630,5152306513026551402355797151621161),(633,8191340761509577040022),(635,64382089098034530724585524),(636,1121500773101920308),(637,1040457422433992743),(638,12953460776),(639,55616491349509745183883285),(640,8449437548707335872564),(641,619045283134129908060538306600),(643,125909249663177),(646,8449437545957482864692),(648,616563358537245130946616959028),(649,15053020595190753755202),(651,549702807765550169408197017732),(653,8449437548705657290792),(654,932334193106534532),(656,611612505554079163135789662260),(657,125905154768936),(659,4624924240484863780117827237871668),(663,4021840607618468773892),(664,8523224525002375233576),(666,614084758375580238029186572422),(668,828752501658509364),(669,7933005281335430029352),(670,76775349870719781284741294),(671,959351393092788276),(673,9187586551327168593960),(674,15906668685),(677,106397868774995850321723408),(678,886471457437845056170932953120),(679,7932969247588528324744),(681,62871226962404877431611528),(682,6493974569610130808872),(683,968391031362986036),(684,65289853500017410397323398),(685,62569032400989367489888392),(686,65289853477475222266454159),(687,4259929638372424429939190039788397352238661676),(689,905329640255578152),(690,932349587209011350),(691,4705979597358883394684320961953832),(692,127008023109777),(695,1108012517094187048),(701,7637857366808617689224),(703,31243031957005462884253126987209399862195376168985),(714,4501446954581060010003),(722,1117009815845118086),(726,959370085729984564),(733,7933005263191407755399),(737,7859209280796557885492),(740,5152306513027400002140378831896708),(741,520008283728142271108881156262292670218312),(745,1112492474402897972),(746,14610298737421724516418),(748,1031424930250530868),(749,3579091735399373209620),(751,869298643609600052),(753,999917878962077846),(758,1044962122311065775),(762,1753174),(773,846777895552704564),(781,12986944727088527310875),(782,968380035106267314),(783,15827855906080488570906),(785,1112492474402766900),(788,68010194893611054185111712),(789,4501491989479633952793),(792,38387158345452511361024053),(793,1126023616599310493),(798,8560320698774203703348),(799,1117016417478754461),(802,123160135106716),(812,38387232159456451411697686),(820,9408812373322977894601),(830,1932097572764778528),(831,240188780329932554224498057238),(833,8560320691626237272116),(840,15436906723),(842,25503309946),(843,1711434935657340997),(844,5756068781163868618805),(845,68916741670855888258367620),(846,3837377684775725834317),(849,1040453574143418569),(850,1396149423549374502),(853,70427898945374174726889620),(854,71939646587759314225987749),(857,70126147029240944149037108),(862,4021673968383801278492),(865,6936898554770341732061924385153049),(866,1121523864993734708),(867,886467830881751647515524251668),(870,229251731398676),(875,1071984270166769830),(885,959370087072161844),(890,28723593324),(891,1148524020133584948),(895,1044961022799355956),(911,589330793846625478553500041268),(912,8449568153646620778548),(913,584377824726676274136057512110),(915,9187478468785342161058),(920,1639370194458083372),(924,7932928714642998607924),(929,2031712),(930,549468294953148457),(938,574473397238435683150463270964),(951,486435494503555101),(955,1927607717301207090),(978,127008962355252),(979,126037305565074108866658356),(981,8117540287063797243956),(983,10330424401798520537095),(984,465523892125557326400481637227177852452868),(986,1720444882952609847),(987,38387453524891685003911241),(992,11363433067675876794373),(1004,420610109158903482080714641909616730226713),(1005,4095636594410694066220),(1006,89464237222577360865640473),(1008,14021110830164813267021),(1010,571986293089869849),(1016,136354475802751),(1018,229253879316500),(1019,14499438108649850052614),(1020,106115355779234),(1021,3449113),(1022,1751958533056086060),(1023,1823994134176776196),(1024,1842008532686258180),(1025,842263300809064500),(1028,1720480069539807342),(1029,1855536379099062297),(1030,3547445),(1031,7674624745370176069774),(1032,11437445242095434915881),(1033,58034195162550196081205270),(1036,1148536116775346377),(1037,8052809885368284702762095335383058),(1038,886458763716739102561779728391),(1040,954875284611965065),(1043,3468379716619109343251),(1045,3514649),(1046,3547417),(1049,3514653),(1050,3547421),(1053,3318049),(1056,3252517),(1057,4462664967283202742408972254486662),(1058,564565947767651439914572292244),(1062,7748434238013413949587),(1063,3481897),(1065,3547433),(1066,1769972931565568044),(1067,14352044320389790793794),(1068,1783483730447679532),(1069,14499618272979467206722),(1070,1819512527466643500),(1071,1842030525603495980),(1072,3910970979345934680080),(1075,959372835784204340),(1076,14942340130748496445506),(1078,117110270566547),(1085,3137847),(1088,3547447),(1089,210015244501039),(1092,5679282685921314877181950060199942),(1093,7748194933777994114737284500135990),(1098,262474119257666047147497807878),(1099,886396201694690895436865437737),(1100,419244659253953566905695262797196106547206),(1102,3252585),(1104,3468379745757778092054),(1108,3481929),(1109,3514697),(1111,122609976574144),(1112,1878052727767580698),(1115,1878068121400131634),(1118,2109625644049759195789689912344598),(1120,3579091735399373602836),(1129,188574767759422),(1138,3514721),(1139,105562915258500),(1141,671088027363876886),(1145,3449189),(1146,3481957),(1148,3984960646211910934569),(1149,255046176679795866753950859272),(1151,136903896260761),(1152,38387195256937462955843609),(1155,41407996965785061592080406),(1157,574473998380409084106561028121),(1160,1148553160883396798),(1163,125907840344228),(1166,7969822190145161576581),(1167,1860053722890649650),(1170,69822587354720235020370070),(1171,572010485298741280),(1173,864791744037970052),(1177,1121531561642631352),(1182,3137877),(1183,1035932929870848134),(1188,10804756496),(1189,136354073264332),(1192,118210050556051),(1195,8560262142083443769477),(1198,12415467544),(1204,119311306506264),(1208,8043748802220925706402),(1211,314470321470415540720478142508),(1213,2150190453584585897409895756611588),(1214,32039670540121858879045636),(1215,936844940499099788),(1217,936844940499099784),(1218,4685896380920115945494),(1220,77078282130749906077515828),(1223,10330505474288394600455),(1228,3209972179399069605907),(1229,1787965337157812228),(1230,2089208),(1233,3837386685925652897799),(1238,3136185203104231399446),(1243,574473699433001609407595872390),(1245,2150158273491163044391430960373764),(1246,136349710737462),(1249,4685909891720541601814),(1251,1585320400316006417),(1256,3800484194429417726025),(1257,105565801275548),(1262,1878068120527716429),(1270,15089733919008555704326),(1273,841831266974903526344485814276),(1274,1531270607113789465),(1275,3579051200253008257049),(1276,3136252754899148914708),(1277,3136252754899148898312),(1280,136349240836228),(1281,29319919473846178935898120),(1283,74357498235995219993215048),(1285,8080633258976881049740),(1289,2039904),(1294,69823657410009289765077124),(1300,66497856833787026402869393),(1306,12581147876616525348872),(1314,229254953082957),(1317,12618036870511105556559),(1318,29319919442325929816432660),(1319,29319919496375722414645270),(1323,210015244501054),(1324,1540282755446382614),(1325,7785431311701242953865),(1328,3416421),(1330,28412966809682178847457288),(1333,3383639),(1335,31133308234815862091358230),(1336,3383607),(1337,968380035039117478),(1338,18740379584583234373206036),(1339,25691961310803128658108438),(1340,3416445),(1341,1607802660835196936),(1342,23690428524),(1343,549498534677430304),(1344,4501460470880117825568),(1346,8215069157966257656968425051930630),(1348,131401304367238),(1349,1071984270166614182),(1354,1540282755446104086),(1355,972895730301067411),(1357,186922815889428),(1359,140202162692249),(1360,1117010917370028164),(1362,3383679),(1363,11363577184513824161817),(1367,9187586561773334364313),(1368,12416393256),(1369,106115691282594),(1370,7969862735735947444360),(1372,119309897203784),(1373,119307279958088),(1375,65289410679057909577621637),(1376,3800421137435417001991),(1378,136901614051368),(1380,106115288473640),(1381,262470492037476332793191841836),(1382,3137889),(1383,1724931989905735712),(1387,1148519072331514006),(1389,1148519072331612310),(1390,3416405),(1394,4685909891720541372436),(1395,8523368657784919367830),(1396,3449173),(1399,10330856742414945779720),(1400,28723593276),(1402,999917878962102407),(1403,7969822186296669437980),(1409,8191061518541202309262),(1410,40877614983828106289944744062851145801),(1411,11363577185613537116185),(1413,207993875794555024665588318212),(1417,8117526762517664342163),(1418,8117414157133615882380),(1419,7933005284632488460420),(1420,1116971878934913049),(1421,9076626847213796114495),(1426,8560262140434176327816),(1427,46733271146521),(1428,3416373),(1429,3136176193705483616276),(1430,314468810091766587698415312928),(1432,105563385159812),(1435,9076770979996205916295),(1436,7969952819276588228755),(1438,8523395679932774629508),(1439,3514709),(1441,123709488152729),(1442,3383655),(1443,255046176163273525740431646761),(1444,1720444883154198590),(1446,14647012062339038109700),(1447,62870636653085369849487502),(1449,1116984526607818884),(1450,115465033918152339079282710),(1451,423386199433068564),(1455,210019539738718),(1456,8191322748762079862938),(1457,1265541735216627734),(1458,4685909891718997868566),(1459,549472143445213204),(1461,999917329071923353),(1463,20737638460),(1464,7969952819276588228756),(1465,571986293089927197),(1466,29319919505397767626555414),(1467,3456759802610970293228846808983953707041439748),(1468,7969898747490334834833),(1469,16711860310),(1471,334873742567327671813788356026367459196953),(1473,16711843924),(1475,8080633274370245238932),(1476,2576128490155799620174094440783916),(1477,257522055762161382530610438152),(1478,65288783381671362859958405),(1479,42207532655818064186526375102639046791),(1480,628941247698974383220416757902),(1482,9187487476534352683215),(1484,8560262144832491298952),(1485,136901614297112),(1488,3579091736498079531030),(1491,869296994543485073),(1492,23019339836),(1496,3449175),(1497,3137879),(1498,3449161),(1499,31435650401713008532815880),(1500,31435650338658765257310216),(1501,257520848090832965900962103304),(1502,38387896201690914952200230),(1503,16711680096),(1505,10367642179909597126688),(1506,3449129),(1507,7969822186296669511816),(1508,1531271707766464537),(1511,571986292150345753),(1513,16711352344),(1514,549498534677430352),(1515,572008833883742237),(1516,549492487162036284),(1517,549492486222348320),(1518,1387141674270367780),(1521,12618144956902162448454),(1522,180875367579668),(1523,4095636594410358423596),(1524,1396149973036736550),(1525,13134545706772720951337),(1526,229253879201852),(1529,8560262140434175893637),(1533,210562987049040),(1534,314470019017586194080850157604),(1535,3514711),(1538,10330361346456203501573),(1539,314467903544966805623409025044),(1540,1531270608053510173),(1542,1026930679088848965),(1543,3579060206902842753046),(1544,549492487161872416),(1547,28412966863738020437475350),(1548,28412966809694825110355993),(1549,15975159621249294188566),(1550,124825428261900238379884582),(1552,1108005919353659542),(1553,1531279404348096585),(1556,70126147164337935034785812),(1557,186925231808532),(1559,382838957232390164),(1561,1116979029519540358),(1562,4685909891720541683732),(1563,186922681393172),(1564,17047691390),(1568,67102504206532578171371670),(1569,25502916730),(1570,10330613552982870114321),(1571,2039934),(1572,9076816018191838306482),(1573,16711680126),(1575,89464311009554755215458329),(1576,71333560125763489279221905),(1579,1010273923920893840564498743340),(1582,99135754568056224505733137),(1585,3910970979345934622736),(1588,16711975012),(1589,8449599695888791535749),(1590,16711598134),(1591,62871559003799854209179781),(1592,534850852578098401124407287961),(1594,31133566480215799031472148),(1595,549498533872025620),(1598,3579028655863706583048),(1599,968371786755506323),(1600,864776896871931929),(1601,1720444882952634419),(1605,1585320401456832537),(1607,12618144956902162473030),(1609,3726625148993387438105),(1611,3136315805293932101652),(1612,250079908047615781915729231880),(1613,436899197473046560),(1614,11437445226701668032534),(1615,9187586561773334503608),(1616,9076770979996205965513),(1617,8560320698775009263749),(1621,2941239),(1623,9408708773487305965734),(1626,8117436684477937197204),(1627,16711745608),(1631,22885122156),(1635,1035927981531652233),(1638,10330613552982870097937),(1639,7674714826158011121799),(1640,381133865048022566926482104952647709884441),(1646,31133049917338539434254358),(1648,31132533327436932286980103),(1650,869295895434543239),(1652,6494006103054195196039),(1653,954848893111279751),(1654,1121518367436087446),(1658,7969952822022145908869),(1659,9187451426842921345172),(1660,210015244632126),(1661,8560262138234951311495),(1663,122408425186410819356295234),(1664,8523368657784785150088),(1665,235851754487840),(1668,1585336894333083680),(1669,99135754491495030840303621),(1670,38386973864499874327953428),(1672,68916594038346604599484457),(1674,136354073288905),(1678,136354408882380),(1679,14942159953224739758086),(1681,262470492295739760873408970758),(1682,31133566345106709893292054),(1683,11437373169107428777991),(1690,32038784983802034472189980),(1692,25501859899),(1693,25501851677),(1694,119688342092277903713206338),(1695,4686022494356415168544),(1696,9150580475938649784477),(1697,136353871487108),(1700,945824577319936408379751497744),(1701,210015244632158),(1702,262470492148165809933201719312),(1706,1531270608053313561),(1707,66497856833787026402918545),(1708,13134550210374361784393),(1712,968378385771675814),(1713,8412152194057900466201),(1715,8781695141208057897161),(1717,990910129817288852),(1718,99135754491495030974652441),(1721,99135754568063921825587208),(1723,4685909895566684561425),(1725,855785096552194183),(1726,10920940888539839766533),(1727,1040449725718405270),(1728,8818399452329718177942),(1731,257506036793989633953746812936),(1732,115465402853036562720612384),(1733,115461676867485035196833886),(1734,14093884496543492988990),(1736,67707889651730002742575252),(1737,37887298265750795507885342006801834129),(1738,547235391754325861582085693575),(1739,932341890627543180),(1743,65289410570969868984828037),(1744,7674638256168252850309),(1747,208915732537373),(1748,74961075566961964667256977),(1749,229253879136276),(1750,25502916735),(1751,1531279404347629573),(1752,127007486189734),(1753,7969961829224622252167),(1754,9408956488511255027847),(1755,108202698242201285109817351),(1756,6936696433976766783628),(1757,9150557956290641444996),(1758,12986944728737324933137),(1760,16644579454),(1761,2031742),(1762,28320028710927873761723731219455199240286527176710),(1763,99135754586070623149301765),(1765,1035941177416278153),(1768,3579091736498884837398),(1772,127008962699471),(1773,609136020532996765652469596294),(1776,972878684850626695),(1779,3579091736497408442390),(1780,7969961814928219381908),(1784,129757876101284),(1787,9076770979996407218326),(1788,12544240880419002884121),(1790,38387195256937462955900969),(1794,12654934865557425012774),(1796,9187586561773468721336),(1797,1121522215726686392),(1798,136354073247823),(1799,28412966863738020437499911),(1802,1121514519011033236),(1803,15200585535083281694728),(1806,1531279404348022804),(1807,436899197472735254),(1808,1531276106215890964),(1811,1387141674270367764),(1816,1585320400517308441),(1818,8117540287063797244057),(1819,8117540287063193264261),(1820,14315015698960621871108),(1822,1117003218775326857),(1823,8523368657784918974599),(1827,3910993502292410744876),(1831,262469585527588075255755751428),(1832,9076770979996205965462),(1837,2924897),(1839,972894631594926228),(1842,18135842811238431282331656),(1845,67),(1847,9076838537839242788999),(1850,10330613570575056158737),(1851,4686022490505305563183),(1852,58337607600936672474448025),(1862,1040449724912705683),(1871,7563957791726800871560),(1873,1121523865061089433),(1874,9076798003793396162710),(1877,6247705145133938837241673724141572),(1879,7932955736241568268438),(1880,8191250689517230866567),(1883,7969880750134456926341),(1884,1121523864859762841),(1885,1121522214787014809),(1887,8818115691462561349664),(1890,999917878961954963),(1892,11363649242107862130708),(1894,1121522215726538905),(1895,15638257736),(1896,571993285661066193087746924678),(1897,140203236565190),(1899,572016532814282784),(1902,614084758006532751171349880980),(1903,572017632325910560),(1904,8744747577974843482260),(1906,21103644608690191010825628886476464148),(1907,13134568225872583925796),(1908,7383099183325518249205003595382804),(1910,208915396993069),(1911,1117003217700716560),(1913,7933050317332106633369),(1915,31133566520765789206003734),(1918,60147527905544420282515464),(1920,1040457422434017446),(1921,67102135271651103980306574),(1922,7416370328338242347144),(1924,1950088878576943126),(1927,9187451426842921345160),(1928,15237506058024618049574),(1929,70126147164337936847028309),(1930,9150490364358582894632),(1931,1720444884026662999),(1934,9076798001593970114583),(1935,1387137825644060713),(1941,584377824689800799288105926788),(1944,7564052382712339865754),(1945,118210386124854),(1948,1008906931979452512),(1950,1022421581635739802),(1954,140203236565158),(1959,11437445230550093045801),(1960,84627943648308485461057558),(1961,89767428043307229095829545),(1964,103367843486942513972305945),(1965,954875284611965077),(1967,123625283051928447866822660),(1968,65289853400915678338400403),(1971,2251609936497299083896645445173292),(1972,124826276812127629019258942),(1974,2150190453584401461496005454520324),(1975,2576128492272046993798198600974340),(1982,572010484828962848),(1983,1585336894333050960),(1984,65289853441461269392728214),(1985,11363649245956354228265),(1986,126457260597391),(1987,828746454008995975),(1989,102762605759835960454053894),(1990,25502253107),(1991,14093884496543895789647),(1993,12618144960200965808201),(1994,3579091736499086163988),(1995,1585320400316342304),(1997,99135754491495030840434713),(1998,2150098843603716459575852614696964),(2000,15089828501747556081668),(2001,262474118076930293647676858374),(2002,628938224572367735905099096089),(2005,14647106643980540108804),(2007,1002837821979234539649605582880),(2008,89464347776934416285474824),(2009,722982675309864298738874621956),(2010,14647097636781151133702),(2011,10330415394599735599109),(2012,7969952822025367298181),(2014,38552277361872608571644550915801882760),(2019,74356059178275094828253334),(2023,7305658333200229924999),(2024,1012719580152844817852717539348),(2026,1639370194458026028),(2027,129757876101316),(2029,1639370194458083389),(2030,21103705478202829551900480125868154935),(2031,855785096552431751),(2032,812120101421570639296444309529),(2033,129661980063560699528552469),(2035,1720444883154165807),(2037,1022421581367271574),(2039,59243416400319521383055493),(2044,10330320810210796642311),(2046,783720904035377307),(2048,250085952787434856848778534932),(2049,105015642783906),(2051,3579028655863706599444),(2053,66498779238544706290983045),(2054,8191286718314249896081),(2055,9076820505846466666662),(2057,15089819494548301324294),(2058,62568921720526574835605640),(2059,115465919361883271307444302),(2062,136351724003460),(2063,1116978479696093205),(2064,1022608598670229528097451335705),(2069,123160135106767),(2070,564563529583925776382690467982),(2071,1031444175731146949),(2072,1540300897656692758),(2073,11437553313092724973609),(2076,11363649245956488470569),(2077,18135916674775919785852948),(2078,1010191112170163810792387452994),(2079,84628386433217748785111057),(2080,1117002668414541833),(2082,108202661339699891323461673),(2084,26296350433634148407255060),(2085,31435871731111196889522201),(2086,3800421132487614603289),(2088,421971238626555051005072979392653101989910),(2089,1261089810957910024),(2090,8191250689517230932103),(2095,114852454359870754217377820),(2097,123160135065756),(2101,12618036868861837647879),(2105,1121523864993980569),(2106,2039915),(2108,10330559516384881221654),(2109,11363577188362450542621),(2110,4685909895566684586013),(2111,4501442454829589045273),(2114,69521167687169556727668870),(2120,8486484173537817460935),(2121,1589817399853654021),(2123,869299744127860893),(2125,140203236565127),(2131,257520848090801439051752808456),(2136,255046176679795871702692831273),(2141,7121298999747529670801),(2142,163),(2145,21103604058730494755186195042805252104),(2154,8560262142083443769353),(2164,10330505465492771381255),(2167,1387137824704405529),(2169,9076811514592278274198),(2171,8449613206687674122437),(2178,314468808837270880602240155676),(2180,851250155071660064),(2181,8191340761509778399374),(2182,4685909891718998056985),(2183,6936818032816577216652),(2185,571997517233665424539738456211),(2186,999917328870719671),(2187,14647043593583743614985),(2194,1585336894332985417),(2195,968375087236694163),(2201,980554901272097694701622673440),(2202,986406527840714899),(2204,7674638256168252833927),(2206,8117526774611486359576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c420480fd05f9 0x2b74240803317da 0x1496061800885fb 0x3fba2c0c2231719) (w 0x94c00f45878942 0x12043c48338803f 0x279a19cc6b70d62 0x22231c9df08c6)) (q (w 0x56404745838b06 0xd841c54159835a 0x2bc19f80e08717 0x5cc7e7433f8422) (w 0x166e26c828f00fe 0xb6c2288d8108e1 0x11c618e829a88a3 0x1e1456b878b05c5))) (q (q (w 0x172171c2a502ea 0xd84624405d87de 0x161e046858687df 0xd6e1ad8591123d) (w 0x6f45d38ce907cd 0x20fc128459d8162 0x5fe6be843b02fe 0x2582029c05308e1)) (q (w 0x14ba128c9c50016 0x36ac5f687cb0046 0x2bc08c443b94f2 0x3d1484d831a88e3) (w 0x168e1a98f1e8637 0x34e22d7c40918a1 0x1943e145b38816 0x16f60f881dc8b6b)))) (q (q (q (w 0x15fe03b8d730afd 0x22c0ef81b307cd 0x3a7c32080b100fe 0x2c42aa45c1869a) (w 0x17361c1800907ce 0x13767c28eb109b9 0x24c1ea825d09bd 0x2524058838084bb)) (q (w 0xa6a1c0c973129e 0x1e1402d845105c6 0x5d488a82a515ae 0x4cc1f3405b88a6) (w 0xb8e8178d6a854b 0x397a110c2211d3d 0xf562cc85f3026a 0x14dc2df88430d31))) (q (q (w 0x142c28280570126 0x17bc2cc84cd1afe 0x59202bd0bd092e 0x449c04741658882) (w 0xf361ec828d079a 0x84474f852501bd 0x254228c34d01bf 0x37c2be800888a7)) (q (w 0x8e224bc34d1d3e 0x8e619e833102ea 0x1ada19ec61710b5 0x1cd412b81190066) (w 0x14160da849c8067 0x142e1118ac908dd 0x30c407866b1e05 0x42f410881750afa))))) (q (q (q (q (w 0x19c13c82ac8a4b 0x9e618a8e4680cf 0xc5678f8f8300c9 0x1e841d083cf1c11) (w 0x14de10884968743 0x15321e6d0bd0799 0x23a448289471b12 0x15d422989588a9b)) (q (w 0x11444ac44538ad6 0x2d32228cd151dde 0x20b440690790396 0x2f9a2dfc11306a6) (w 0x2dc44a5430f861e 0x36d433482d50a6a 0x14d685e85990bde 0x171c4b789691c69))) (q (q (w 0x2cc5a645cf8b32 0xb941b283b68baf 0x16a1dbd0bd2006 0x252a02dd0bd0cda) (w 0x28da118cdd90462 0x43a41f387dd18d6 0x3f40808157007a 0x1fec7db83850316)) (q (w 0x1dc4ff85c7178a 0x1776332800882af 0x35822f3c66b21ed 0xf9c76283670802) (w 0x2fcc114897f0536 0x149410880090162 0x5d461090bd0b12 0x8a63878793000a)))) (q (q (q (w 0x18ca200c07f07cd 0x160c2cf90f30ef2 0x2d0c0b186870c52 0x89611285f70cc2) (w 0x20345308a790089 0x2384087810110a6 0x36f4501867f11d2 0x9dc3ec40458aea)) (q (w 0x62c18988248b07 0xedc14283b28627 0xe541e78f332006 0x2b2a2f4d0bd0f26) (w 0x10441be45f78822 0x2fac03b8a7a86fb 0x2acc68e85168bff 0x5961e381648c0f))) (q (q (w 0x7fc0a18b6320f1 0x18261a9826f063a 0x359c53b87871e39 0x1e74325873b0f9e) (w 0x2bc3034619899a 0x2c4c84b81fa8c0f 0x42f4109816d0366 0x29d42088b888c43)) (q (w 0x5e48284625a076 0x208c5948a7914e2 0x40488b8189104a 0x1eb40598b4d0c4a) (w 0x2bd41f3462586a6 0x15b45678f8e8c4f 0x188458b85e28c53 0x188685e85ef1c6e)))))) (q (q (q (q (q (w 0x347414b8f151731 0x38dc0c98d430c42 0x18942ea42978bde 0x445c5a681888bab) (w 0x2ac04583288c43 0xca685e82132016 0x6cc58981d503bd 0x77e85e8213024e)) (q (w 0x429a260c2130981 0x189650789592082 0x89e21182271aad 0x1994316c79d1cdd) (w 0x4452317c5990462 0x2c40074633a0aa 0x3e85e82130b0a 0x1c410586e70089))) (q (q (w 0x213c19684ac808b 0x20a45948a6114f2 0x8d482044ad904a 0x2104755463580be) (w 0x18ee2448d0a8c6f 0x74000858f192d 0x137a000c10b040e 0x22c2ad401d8126)) (q (w 0x30c0ff8d430156 0x17aa1a4c3490426 0x8e4260455b82da 0x15a11cc3c70f42) (w 0x1a8c1ef8d1d0cca 0x350c0ef83e680af 0x36ea260c32907bf 0x3702323cd1512ae)))) (q (q (q (w 0x19261a989810fca 0x15d442b8e3903a1 0x193c32a88350ae2 0x1eb483e893b17b6) (w 0x283c6e084131b4e 0x7232dc9ff1482 0x954173865b0326 0xa141f382e5002e)) (q (w 0x18741d9836706ca 0x13f40ba81650882 0x81c00ed0bd078e 0x42c519864913ae) (w 0x389a324c96f1302 0x175c53a465b96de 0x18e400445d786a6 0x197e260865d8c82))) (q (q (w 0x33fc5a690931f2d 0x217442c8d0d14ee 0x1eb432d840b0822 0x22c0f982148cc3) (w 0x84c68e8dbb0bc6 0x7ce85e89591566 0x2564820857518f9 0x2f42604215941e)) (q (w 0xd24004910b0c72 0x1302331c2131a3a 0x1302333c641001e 0x1cd412b86b70b6e) (w 0x28dc2aa85e30762 0x175c06b80af0286 0x198c2188ab314ea 0x27fc10a86671a3a))))) (q (q (q (q (w 0x42f4507821309fa 0x2431c84c08b6f 0x2acc0578d970aaa 0x82c4ac86670cc6) (w 0x42f410984fd0b6e 0x26b47d989f88983 0x178c6dd8143002e 0x84c68e834909ba)) (q (w 0x3f5453f4555941e 0x18d467f89fb0626 0x85421885550a52 0x210442e89ff0cc2) (w 0x287c50787fd1212 0x39dc20888590982 0x1eb432d840b147a 0xc4e3f38a471482))) (q (q (w 0x38401a8765035d 0x22c06081dd053a 0x442c0db81730156 0x137400485e31b76) (w 0x84c27e8d1d0692 0xf9c2a08b1489bb 0x1fc04580130e46 0x8d40588585058e)) (q (w 0x13f423784dd0a2a 0xb1418340138426 0x8d42c287370e46 0x35c0578d9703e6) (w 0x256400984451566 0x130430a83130416 0x1024109839509fa 0x28f473b841110b2)))) (q (q (q (w 0x291c3d6865b0816 0x25bc51986490fce 0x191a009d0bd1482 0x17bc320863912e2) (w 0x7ce85e8193052e 0xba064c6090191 0xffa017d0bd1ffa 0xa841f342978126)) (q (w 0x31c14e82971a86 0xe5481580c9005e 0x31e68e8a1f0326 0x5c127848d19fd) (w 0x350c4d689f9149e 0x93e4ff8a410286 0x6dc4a58349018d 0x84c27e8d1d03f6))) (q (q (w 0x424c5a640c783e6 0xcfa14bca4f0cf6 0x271c2b589591dde 0x29d45a690930d02) (w 0x14a406384311566 0x27fc127829719fe 0x2164420885d0812 0x102c51e8e770822)) (q (w 0x1f9c52387ad0cb6 0x7cc50f8a411466 0x5b462040c7a17a 0x36a433281b7067e) (w 0x25642288eef0b12 0x25bc00980c70416 0x192410984fd1466 0x199c3314013a17a))))))) (q (q (q (q (q (q (w 0x3842b59006818f 0x3a94055808b0286 0x1e7468e8009167a 0x87c2da42a1a17a) (w 0x2094411848714f2 0x14a431a818b13f6 0x13f450f86150542 0x196c208840b0426)) (q (w 0x8542b48a0f0f5a 0x28cc32487e7148e 0x166c32f801312de 0x19244b782150ad2) (w 0x21e210ac0131466 0x1d841d186b708f2 0x3d6c01a81af04de 0x22c0ee814301c2))) (q (q (w 0x2cf40db8ea50156 0x84c27e8d1d0012 0x287c50783d90f3a 0x42f42b4859b0cbe) (w 0x1f4449e8e1c806b 0x1da435b873b146e 0x3cc40f182c30a82 0x192c0fa81f108de)) (q (w 0x2c406e808b167a 0x185401a8585046a 0x15a42cd865f143e 0x283c10a820b12b2) (w 0x1024109835309fa 0x1f9c52387ad0cb6 0xf644b78a330c92 0x12ba01ad0bd0026)))) (q (q (q (w 0x1da42848ee1006e 0x37643a3802f057e 0x40ac2bc8a070192 0x13841ec879d0b8e) (w 0x2a241a3402f899a 0x167c8858e6f03a6 0x13f4237802f0012 0x1fd2017c79d0426)) (q (w 0x1f4c2f589410b16 0x249c53a86190286 0xde266879d0f5a 0x31bc19f824f0a2d) (w 0x21742c480991082 0x10c421a802f10b2 0x13f45208d1d006e 0x104420584090426))) (q (q (w 0x1f9c52387ad0cb6 0x42f450f83d91466 0x217467f8296805f 0x192c01b40c990b2) (w 0x14a40648435124e 0x102c4ff8a41005e 0x291c3d6865b0822 0x287c1ec8a330fce)) (q (w 0x167c332855a805f 0x256422885891b52 0x15c266802f0416 0x25bc009879d006a) (w 0x4e32484fd1466 0xbe205841110b1 0x30445ed85711a79 0x39dc670899b005e))))) (q (q (q (q (w 0xba01ac7ad06a6 0x20b410f8e75169a 0x2f6c34088e911be 0x197a01bc7ad0aea) (w 0xdc4ac85690b36 0x27fc5208035147a 0x7cc50787e7148e 0x2bc6cb894a80af)) (q (w 0x31c84b8ab3170e 0x15c10589590cce 0x44c0878101143e 0x28cc4b7801301fa) (w 0x42f4324821309fa 0xb5432080088027 0x42f42f785351032 0x4c11c89d680af))) (q (q (w 0x1b3441240138c92 0x4e00989ee818f 0x2ca456e8c371d91 0x1dc063818a835f) (w 0x28cc1038013141e 0x370a063c96f0216 0x4451b8245179e 0x4c4b78981018e)) (q (w 0x2b2c12082ce818f 0xdf41aa87c31f2e 0x2ca453c884f11d2 0x19544128829105a) (w 0x1dc526818b0c9e 0xfa405b41d38f5a 0x190400740b793ae 0xe0c1f386331a3a)))) (q (q (q (w 0x21b429281750882 0x37120f1c2130b32 0x2dc1a98149028a 0x25bc4ff8a4113ae) (w 0x7ce0f189d683e3 0x1f9c52387ad0cb6 0x2acc11e847083eb 0xfa41a9846f06f2)) (q (w 0x42f41a7821313ae 0x29e43e1872903c6 0x1f9c52387ad1652 0x202210ac1f50812) (w 0x40cc237858317ce 0x29044eb83e903e2 0x44940f1896f13fe 0x85443c88e11282))) (q (q (w 0x7d4204840b0822 0x74c1058959069e 0x1f9c1098a470f5a 0x31c50789ff1482) (w 0x7d64b78a330026 0x21b46d98ca10ab1 0x8562f785990f42 0x35fc650824b1a85)) (q (w 0x275c4808a3d0f3a 0x28dc2f78599042a 0x15e02b8a470022 0x4c4b789ef03ea) (w 0x18e41ef41f5818e 0x15a4118862f0706 0x8e612284ac842b 0x21643ee821f1091)))))) (q (q (q (q (q (w 0x906080810f1f3a 0xb5c205832f1715 0x1fdc4cd88630482 0x85451b86e70576) (w 0xd43a28959147a 0x27fc5208353006e 0x283c03b8101021e 0x27bc3f38a470f5a)) (q (w 0x7fc2b085ea806f 0x2e1c3208d1d0012 0x2f6c471840902ae 0x1e8450785990d02) (w 0x55e4eb817510da 0x55c2ba81e312b1 0x3f401b89d70882 0x291c3d68213141e))) (q (q (w 0xaba01bc9ef0fce 0x29e442785b310c2 0x39dc372887910fa 0xd4c3a28277193a) (w 0x24ec2d941578f5a 0x91419183111f3a 0x55c51e8215146e 0x27fc52083530e8a)) (q (w 0x291c3d68a0f00ee 0x7cc4ac89ef0fce 0xdc105817d12b2 0x15c4f78101021e) (w 0x25bc06381f51466 0xeac50f40378026 0x1f0a063c03700af 0x15b4553823f059e)))) (q (q (q (w 0x388434087750eda 0x2b7453c88e90b56 0x209441684831652 0x27fc1fc8a4d13f6) (w 0x283c64980770226 0x163c24182ce82af 0x16c43e1912503c7 0x2b7453c88e90b56)) (q (w 0x7ce3d68825105a 0x16ac2d881e30f85 0xb920f1cadd14f2 0x77401581b50232) (w 0x44e44bf80290146 0x8d42c280b10e66 0x22014d0bd069e 0x1e84292802b9842))) (q (q (w 0x365c3ce802a83eb 0x11bc55980af01ae 0x34742f181f507d2 0x7cc7a881430052) (w 0x291c59384110812 0x82c4ac87e7069e 0x324c51b81570406 0x4c4ff8a0f0c2a)) (q (w 0xdc50f81131466 0x27bc063898112de 0x195416740d7a17a 0x19ec3408d090a56) (w 0x29e447485b10f86 0x1eb4412882d15ba 0x384637860682af 0x17c2c4834f046a))))) (q (q (q (q (w 0x33340c5814312b2 0x42f4109811320f2 0x20940d7815681c3 0x291c08989ff01c2) (w 0x38659384110fce 0x1f0c3ba87c10a5d 0x2b7453c85ab0b62 0x1ba20f9c1131652)) (q (w 0x10c444e82b11e9e 0x604116885910c2 0x2dc0a4903308de 0x27fc52089d707d2) (w 0x1f5a0c0c9ef12de 0xa9c39d8861061a 0x17c11e82670856 0x8d448b826f0536))) (q (q (w 0x192c68e8a730182 0x11045b0836703ee 0x21e442589410302 0x25bc5208a3703e6) (w 0x1f9c52387ad09c2 0x38c1098c6f039a 0xd3c6d4816d0366 0x38e4ac858913de)) (q (w 0x21cc42c8b3f06d1 0x275c05b81f12066 0x6bc43c89ff1482 0xa9a05bc96f0226) (w 0x8d4137805f1a92 0xd9c3258d1d14e6 0x212c4a080b716c2 0x6cc0718245035e)))) (q (q (q (w 0x25642c4834f1b52 0x104420480e10416 0x84c5238b270816 0x28cc0098a410fce) (w 0x25bc01b8a1f0226 0x35c4f780c71302 0x2b7461581f28027 0x1dc478840378226)) (q (w 0xbc2448636816f 0x2ca456e821f0b62 0x44c32d88251046 0x2f9431d40c78f5a) (w 0x122408140d78912 0x87c59f885d0b62 0x386089886b10e6 0x44543c580531d5d))) (q (q (w 0x42f417240539f0a 0x60685e8ab281c7 0x177a0f8d0bd0849 0x42f420d41f3a17a) (w 0x87e85e847c842b 0x13da11ad0bd0a39 0x42f43fc423fa17a 0x93e85e89708483)) (q (w 0x39e2133d0bd1439 0x42f42e14297a17a 0xac685e90028543 0x249215dd0bd08b9) (w 0x42f459e42bfa17a 0xb1685e91128587 0x296a0b7d0bd02dd 0x42f417c42c7a17a)))))))) (q (q (q (q (q (q (q (w 0xb9685e872685ab 0x32d217cd0bd062d 0x42f40ea4307a17a 0xc3685e909683ab) (w 0x2c5a0f7d0bd03dd 0x42f428b4311a17a 0xc5e85e83328627 0x159a01fd0bd007d)) (q (w 0x42f412f4323a17a 0xcce85e859c84bf 0xf9a009c45b0025 0x14c0ff42c5858a) (w 0x8bc091808e80a7 0x12a219fc163156a 0x24741f343478266 0x17ec0b182190076))) (q (q (w 0x25a4558833e8693 0x372a19fc5c702f6 0x44f40d28dbb20c6 0x28dc07e83471cbe) (w 0x86419f801b1c4e 0x369c49d880d02c6 0x287c2cc89690826 0x2604009817b0b8e)) (q (w 0xda651e89d713de 0x139c04a847b12b1 0x12ec1d886c909be 0x3e2c3b88a3704fe) (w 0x44942d88c091c3a 0x238447e823d15d2 0x369c6d58c2f126e 0x290455884fd0826)))) (q (q (q (w 0x260408b89ef0026 0x12d44be43839466 0x120c3b8881d0d92 0x2cfc2d88c090912) (w 0x41ec43c88fd10e6 0x104c08b8353098e 0xe0c13b86e507bf 0x283c4c08a4106d2)) (q (w 0xda66e18a3d13ae 0x6fc0c08d1d0401 0x1cd439980cb01c6 0xf41448095011e) (w 0xb2c26f8dd90d6e 0x163c51b84811a46 0x16c4892823d0b22 0x45c61785ab1c3a))) (q (q (w 0x23940b1833f143e 0x369c49b893915d2 0x1f9c1ec8a470826 0x4c5208ab109fa) (w 0x32e51989ef1302 0x38fc11883470589 0x16642e3817b12d2 0x2dcc54f8a46837f)) (q (w 0x4c0df8a37048a 0x32c02b83531302 0x283c4c089d706d2 0x25a4261908480af) (w 0x1072065c17b0b8e 0x256412a80ad0eca 0x11bc10483e7080a 0x45c27e8165003a))))) (q (q (q (q (w 0xd9c22082191302 0x4c1e4861d06ca 0xa6c1808ce8803b 0x35dc24d840512b2) (w 0x9043258a4708de 0xd9400e805300b6 0x110430e8ef3022a 0x26040658a1f0432)) (q (w 0x7600983c902d2 0x16e1a88b1b1905 0x16c1bd80fd045d 0x24ec498880d154a) (w 0x25a41e48a471b4e 0x5a43d085c702f6 0x104c0098b6b0c96 0x6fc51b82450fce))) (q (q (w 0x28cc00e83cd1302 0x30ba065c0130792 0xbec6f88a37048a 0x45c13084090606) (w 0xf3415f80cb143e 0x15c0b483c9003a 0x27bc4c080131466 0x14ec00ec9ef0fde)) (q (w 0x4c0bd895d0026 0x41ec50f405793de 0x24ec51b880d0022 0x275c2098da70036) (w 0x15c51e801d1302 0x3bc1174057948e 0x15c1e4861d0692 0x27bc009801d0bf6)))) (q (q (q (w 0x13b202bc9ef0fce 0x1c1424c89170122 0x34541638d008197 0x17ec0b18c2115ce) (w 0x15c077ce8d0f3a 0x2c0a00ec013003a 0x16840d985eb1f0a 0x2134047405782c6)) (q (w 0x1dfc3be81630a9e 0x3f417b8c32822f 0x47c04741659482 0x16020b4c1ab034e) (w 0x5a40ae8167011e 0x28dc1d8803282bb 0x25dc204872b052e 0x1f1c2d987c31dda))) (q (q (w 0x2a9449c8cf91692 0x13f44ff88bf167e 0x2b3489240338f5a 0x2fec52b41679f1e) (w 0x15c4ac864b0aea 0x153c08b808f012a 0x17cc50f803302ca 0x4c00e87ad02ce)) (q (w 0x2f62019ca3d141e 0x256432581a78aea 0x45c047809500ae 0x24dc57481650a9e) (w 0x10c423784090f8e 0x287c27e82230066 0x743d681670be6 0xce51e8a0f0026)))))) (q (q (q (q (q (w 0x4c00e822302b9 0x15c0198dc080af 0x27bc009817b12ba 0xbc033830a8067) (w 0x78c42787c706e2 0x21e443e8add14f2 0x2dc45140678dca 0x33fc2418c5d0466)) (q (w 0x15d403a86e50f9e 0x2edc7ea8bd4816f 0x1b9403a8575016e 0x13cc4a540b78f5a) (w 0x88480a81179a3a 0x242405b8959069e 0x10c4219885d0ffa 0x59c73b80671e9e))) (q (q (w 0xd4c05d87ad0e8a 0x6841e489d704ee 0x741118a4113fe 0x4c0b185f3143e) (w 0x3044325831282bb 0x6f423784090846 0x2dc4ac820d069e 0x21743fe88371212)) (q (w 0x3d3c218843310aa 0x2ec3a28e7700ce 0x29044ff827706a6 0x1eb40b381c702f6) (w 0x69a0b2c9ef0446 0xccc23789590812 0xd9c3258d1d0482 0x187408a805306ca)))) (q (q (q (w 0x1eb40b289d70882 0x283c51e816302ba 0xcc00e89ef0446 0x14e00985f3143e) (w 0x3e1484882bb0991 0x33d40af81970142 0x18e4320894b1a3a 0x58c11785cf034a)) (q (w 0x88c0bd812f0b32 0x3b5c29487308143 0x834274864b1a3a 0x1ff441b8909016e) (w 0x10c4219885510ba 0x39dc0b380671e9e 0x27fc0b187ad0e8a 0x88c0e3817b1482))) (q (q (w 0x28450f80bb04ee 0x275c0198a3d06a6 0x4c00e805301d2 0x27bc6e08a0f13de) (w 0x3e1c0de8a008067 0xce0198a3280a7 0x4c0bd895d00ad 0x32c51b405793de)) (q (w 0x287c1888c071b76 0x367c07e812f023e 0x3a44eb8a4702c6 0x27bc1118a3d00ae) (w 0x4c01985fb003a 0x91437190c28143 0x1e2468e8507146e 0x17c0d98c7f0642))))) (q (q (q (q (w 0x2de42dd81a51402 0x58c1788d9f0142 0x275c13b8223148e 0x15c00e89ef01d2) (w 0x28f400980330bf6 0x27bc3f789ef0fce 0x30cc14782d08067 0x2d468e40a1833a)) (q (w 0x38c76881dd03f2 0x31fc3c4856f042a 0x2542d080fb0366 0x1e740d1808f0106) (w 0x27bc27e80a10446 0xf6402b817b12ba 0x58c009801d0066 0xc3c67c40578026))) (q (q (w 0x19544278947054e 0x5545de887d1102 0x1adc11e8379020e 0x1f1c2d987c30e52) (w 0x1d145948a7905fa 0x33e2041c7ad06a6 0x21e44a08be90436 0x1ae4377868f0106)) (q (w 0x23e0b181168107 0x14a40328cff17a9 0x10d4219885d011e 0x28dc6ec80830862) (w 0x171c03a8575010a 0xcc3ce8a4113fe 0x741078a33141e 0xd4c3a28a1f0026)))) (q (q (q (w 0x122041c7ad00ae 0x60431680af1866 0x252c047859f061a 0x8546dc40499a3a) (w 0x6740d0897f00a6 0x12411085850162 0x58c1078569069e 0x9842f68214811f)) (q (w 0x275a050c68f0dde 0x21451b80a10106 0x17cc50f808f12b2 0x28cc50780330026) (w 0x743f38a4700ae 0x173c7288d4080af 0x23e3ce8c210b32 0x37461982150b79))) (q (q (w 0x1614058807d12fe 0x4ac02482670442 0x58c1078569069e 0x12404189588093) (w 0x15c07489d7011e 0x740bd87e7148e 0x27bc00981630066 0x2d0c269863e8093)) (q (w 0xcc00e8013044a 0x3bc019401d8092 0x382009c013003a 0x760898eab131e) (w 0x39dc20584110191 0xba019c7ad0cb6 0x1eb400e8e771082 0xad4157401d8816))))))) (q (q (q (q (q (q (w 0x12ec7b7404984e6 0x16ac6b686790b22 0x20b456e88a911d2 0x62c24188251052) (w 0x15e06b807713f6 0x16ac7c587711b6d 0x208c2b68add168a 0x62c02b84e3104a)) (q (w 0x31da02bc07713f6 0x12ec327897d059e 0x3e6c6b686770906 0x20e3d6816701ae) (w 0xdfa047ca350b61 0x286406888104ee 0x1b1a058c1970469 0x28413b88c9120a))) (q (q (w 0x266c1ad88be8193 0x93a06bce6b0206 0x3caa06ec36706de 0x315c3e185290e52) (w 0x2c1c59f823d1272 0x217c00b80e10616 0x1044017801d131e 0x44c59380c70816)) (q (w 0x27ac4ed869313c2 0x277c3d681671cee 0x1042f38cec803b 0x31e2f884a91c2a) (w 0xc5c2f381c3115d 0x1f944b9801d018e 0x1fac4f4802706a6 0x14f4410401d800a)))) (q (q (q (w 0x1cd412b84df0d6e 0x17a4070c2db0682 0x744e283cf0806 0x143f589f1004e) (w 0x1fa43f5896313ca 0x82c24b894e803b 0x9c401a83f70406 0x3f4080810f0d36)) (q (w 0x16644ef89eb1cd6 0x17542cb88b681d3 0x401c0c28571104a 0xd4c0598035169a) (w 0xbc0b3868b1cd6 0xd63d68e770cb6 0x2e54061902d1c29 0x22bc0cd82e5062e))) (q (q (w 0x170409385cc8167 0xd3405985150a32 0xd4101820b129e 0x27844b985f101d2) (w 0x27ac4f881110fca 0x19cc1f0895d13be 0x4c1e5868b06a6 0x27c408889e0806b)) (q (w 0x1fac4ef896313d6 0x1a2c01380350806 0x4c1e5801d18d2 0x1ca42d78972806b) (w 0x10bc6d387c7069a 0x23d449c894f0bd2 0x231459f823d03da 0x118c70e83ad114a))))) (q (q (q (q (w 0x100c4f08113181a 0x27143d686e1079e 0x277c4b189f113ce 0x9c01a83cb0fd6) (w 0x4c5098013003a 0xb2c66384de803b 0x4c3f1801c806b 0x3db442787dc803b)) (q (w 0x400424582eb1052 0x17fc7328d870316 0x3e2a074c077048a 0x324050873d1192) (w 0x8dc0a486e51cd6 0x28613b835300ee 0x3a2064c7eb0025 0x276c4b98c810216))) (q (q (w 0x362074c6e513d6 0x253c6ed80b300a2 0x14101820b1e66 0x17c42cc86730f26) (w 0x2114292894e8167 0x74c5bf80fd0aea 0x24044e280e90166 0x27ac4ed879313ce)) (q (w 0x144f486e513e2 0x3244ef8963003a 0x2ce00985f10b32 0x376c02880d903e9) (w 0x82c6408f33129e 0x16643c980050406 0x31a06cc3950be2 0xa7c06c81d301fa)))) (q (q (q (w 0x4c05987030806 0x744f889eb13b6 0x2ce06489df12c6 0x352c3ea873f1c8d) (w 0x23844a080830cea 0x102c20881e3114a 0x15c3d68b2702ce 0x278434981130142)) (q (w 0x27ac4ed80b31a22 0x277c00e86e512c6 0x1406489e913e2 0x4c0648bbf0026) (w 0x3d200ec0130fc6 0x14a402f81431842 0x55c019818b20f2 0x2c9c208811313b6))) (q (q (w 0x31bc0208c208107 0xd342c4849901ea 0x80c105894f0132 0x2c9c4e283a90106) (w 0x4470589e1079e 0x17e438787930d26 0x27c400289e90032 0x22ba041c0130fd6)) (q (w 0x1041f38ced1672 0x2cdc65089730496 0x16644e283530fca 0x27c42fc87930786) (w 0xfaa020c0130fd6 0xbc01985bf0e56 0x1eb473b81130cb6 0xe046c9850e8067)))))) (q (q (q (q (q (w 0x253c04c834d0b12 0x25cc01982030416 0x279c4ed89c50002 0x20c02083a113c2) (w 0x27a400c85f90e1e 0x171c3f589f1000a 0x2ce406e40018026 0x3ee41f38a970922)) (q (w 0x9146d98bcf12e6 0x327c34889e7053e 0x1e4c00280110b32 0xce3f585f90e1e) (w 0x20941148ccd129d 0x382c01b829f0083 0x25cc08985f90d26 0x2c9c20887eb0756))) (q (q (w 0x1044e2403789c2 0xdc4f38901035e 0x278408983ab12e6 0x27a42fc80010066) (w 0x4c3f589f1000a 0x4c3f58bbf003a 0x4c3f1801317a6 0x2b1401387a88003)) (q (w 0xdda00ec5fd0f26 0x27a41a983a906e6 0x7ac0d84033800a 0xcc4e283d11e1e) (w 0x12c472f80fd025e 0x33b46fb8051115e 0x1b942fe87930b32 0x144f489df003a)))) (q (q (q (w 0x3b5a019c1630fd6 0x14a405b8731041a 0x192c457883b121e 0x10cc274885d10be) (w 0x19c1078f4f0862 0xf7c73b816712e6 0x9dc05d87ad0e8a 0x5ec73585fd06a6)) (q (w 0x27a400e86e513d6 0xcc4f08163000a 0x33da01bc7eb13be 0xeb44a780fd042e) (w 0x3b344f38245010a 0xcc4f08037138a 0x144f489df0bfa 0x1fac4f8801d0fd6))) (q (q (w 0x96c3b58bbc803b 0x1f8c00e8a128067 0x743878438803b 0x240c67f867c806f) (w 0x225c42e80d101a6 0x3d4c2058861055a 0x914371801b1bfa 0x2429480cb13ce)) (q (w 0x39dc3a282f111fe 0x39ac2fe835304ee 0x27ac00289e9006e 0x743f589f10f5a) (w 0x1063879072806f 0x1043f580371389 0x43f18a13003a 0x8140c140018026))))) (q (q (q (q (w 0x38a009c9592082 0x220c723401d836a 0xde32b8aa514ae 0x20ac5ff84cb0f61) (w 0x10643c887f1652 0x1464ac820b0c49 0x132c360835716ed 0xd4c1d187b502f2)) (q (w 0x19e6a58a790f5a 0x10dc24b833d110d 0x61c1aa805f00ee 0x159405f801c8107) (w 0x203c6d0901d1402 0x282a00ec57d0186 0x11bc4a5901d03aa 0xacc1e385c10652))) (q (q (w 0x7432e85c50902 0x275c436808301fa 0x1cec218834f00ce 0x352c52b8f8f12b2) (w 0x84c3f08dbd1fce 0x29e445488df128a 0x2604440882d101a 0x23344688a6b17fe)) (q (w 0x184c1b6907f11aa 0x29044ff86730ca6 0x28f43d6896f13de 0xa8c5078001144e) (w 0x27bc3f38a4713de 0x39d41dd8dbc810b 0x305c2c980408143 0x263c0bc8fa30746)))) (q (q (q (w 0x208c43588df0fc2 0x3b941ec80eb1262 0x194c3d683530d72 0x1068868433086a) (w 0x352c13783d901e5 0x251460c8d27202e 0x2ffc01e84b91102 0x11cc4cd891b11aa)) (q (w 0x21ac0bc885910be 0x43c08084751262 0x443421a84330082 0xd4c35c87ad0ca6) (w 0x29044ff89d71b82 0x4513896f141e 0xf6480784488083 0x2ce3cf83c7051a))) (q (q (w 0x1f845aa8fe700b1 0x2a9402a88e906aa 0x20b45948a7914d6 0x1dc0c388251046) (w 0x1ae425884b30166 0x14c202cc6530f5a 0x61c02f8077078e 0x1642e888d5105a)) (q (w 0x27fc0508959069e 0x25bc50789ef1482 0x45138a470ca6 0x2ce04583e680b3) (w 0xf1c146853119ca 0x2ecc81840b7869e 0x27b44898513202e 0x2ee25984b90fee))))))))) (q (q (q (q (q (q (q (w 0x15b477685b317cd 0x19742e2848109de 0x3f9c6a5873b003a 0x2ec2e88bff128a) (w 0x237c3f080b700ee 0xd3c23a89311146 0x1644ac80fd021e 0x2604109886d0142)) (q (w 0x291c3d6865320fe 0x25bc5078a4113fe 0x19cc3098a270d72 0x21402084410002) (w 0xa8c4f787e713de 0x63c6e0404193de 0x4513896f0226 0x27bc0208a1f0546))) (q (q (w 0x84c10a846e8083 0x216209818c80b3 0xa1402c80b79302 0x50c27e83c70766) (w 0x1040a689d70882 0x451389ef12de 0x23a43f0857e8177 0x2ca453c8a6b1152)) (q (w 0x20944118829105a 0x3c50040bf8dca 0x3e32e822b1296 0x7dc06081a901c5) (w 0x197400781b7044e 0x874436801d001f 0x14439d8981069e 0x1eb432987b720fe)))) (q (q (q (w 0x2ec37287e7148e 0x50c5078a3d096e 0x1040a689d70882 0x184c4f78a2712de) (w 0x289a028c0010ce6 0x2164b78001010a 0x9040da856505a5 0x2ee1098441069e)) (q (w 0x31e2ba820b1405 0x110400787470039 0x1e7c05d886d0426 0x9c47069016801f) (w 0x1fdc55283371226 0x31c51b88df01fa 0x1eb432980451b7a 0x289c52089ff148e))) (q (q (w 0x1f9c4b780770002 0x2144c0800f12b2 0x184c02886b908fe 0x52c0a18a0f0ce6) (w 0x1040a689d70882 0x27bc0008a2712de 0x3702007c9ef0546 0x25bc08989ef186a)) (q (w 0xa8c0008a27096e 0x287c4f78a0f147a 0x15c41b5401d801e 0x230455284110686) (w 0x194c45f84b3164e 0x16340898bc90c62 0x1ae43f38a470546 0x283c0078a1f003a))))) (q (q (q (q (w 0x45138a4113fe 0x275a007c9ef12de 0x760008a2703b2 0x412470f8a810bed) (w 0x147c2a384510416 0x275c0a68a4113fe 0x1060008a2712de 0x2a042088bc31595)) (q (w 0x53482481851c3e 0x10cc21a86530f5a 0x77c6d44045a21a 0x11410589590b12) (w 0x29044ff80410cba 0x1eb40088a3709fa 0x443421984350ca6 0x451387e7148e))) (q (q (w 0x41aa028c9d712de 0x2ddc3ff887f17fe 0x24c4435817910ba 0xd4c0878101033e) (w 0x10cc21a86530f5a 0x15143914085a21a 0x3bbc2c481e91306 0x114028820b12b2)) (q (w 0x10d421980850082 0x291c3d6910d0ca6 0x289c52089ff0fce 0x28f44b789d70002) (w 0x4451b84fd0326 0x25bc00e89810426 0x28da00ec9ef001e 0x287c008801d1a4a)))) (q (q (q (w 0x275c0a6800f05b2 0x28f40008a2712de 0x36a200ec9ef0546 0x256458980518b12) (w 0x104204820b0cba 0x29044ff8e27008a 0x4451b81d91302 0x194c3d682d9143e)) (q (w 0x289c8868433086a 0x1064eb896f0002 0x852063c20b1ff1 0x3bbc2c48b871306) (w 0x1ffc063895908a2 0x217402080fd0202 0x208c43584cb02f2 0x10d421990211262))) (q (q (w 0x1f9c52387ad221a 0xd4c52089ff09fa 0x287c2708ecf029a 0x7644c0821305b2) (w 0x4513896f13ae 0x256420490ba8083 0x208c4358c451f06 0x291c88690210862)) (q (w 0x28dc02083e90fce 0x287c4c080110426 0x5341a982d903b2 0x1384767896f13ae) (w 0x741518001144e 0x105a00ec00f13de 0x27ba020c2850126 0x4513896f016e)))))) (q (q (q (q (q (w 0x16402083e6816f 0x64c22080b710da 0x27bc2b183c709fa 0x3702020c01d001e) (w 0x287c51389810696 0x36b452340b78002 0x2dc10987e708de 0x287c5e48b3f1272)) (q (w 0x289c27e83c70082 0x74220896f0002 0xbd40e8404193de 0x20cc0388ee71036) (w 0x399403588f51056 0x43bc209887110e6 0x91410389990216 0x451389ff00d7))) (q (q (w 0x2de0208a3d12de 0x2ff47d0873d0a25 0x2a041d784bd14ca 0x1eb4122820b00e2) (w 0x1444ac40c78ca6 0xcac01b8aca80a3 0x361c4118bc30816 0x1c41058ccd1cca)) (q (w 0xdc2a6888a8193 0xab44248853154a 0x43c063840b12f6 0x1c44cc8a810192) (w 0x92432982450416 0x31e34586e30f5a 0x25642c4834f1b51 0x21b43f38a47018e)))) (q (q (q (w 0x4451b80b71302 0x27bc4b78a4113fe 0x28f400e8395001e 0x2de0208001144e) (w 0x14cc0e7861b0a25 0x104c7e881d106ba 0x20d4103876f00d6 0x20b46668add11c2)) (q (w 0x44c464880d06fa 0x2f2445f8a6b1496 0x1f844bb406b8b1a 0x19c43d68f170c2e) (w 0x7ec32587e7148e 0x36a480e81b30aca 0x874035898118de 0xd544ac8589069e))) (q (q (w 0x238449c8ccd06fa 0x2cfc416880d154a 0x2f2446488bf15ba 0x10405b8a1f0226) (w 0x138452089ff147a 0x27bc00e8441001e 0x4513896f0ce6 0x14c4049901c8083)) (q (w 0x110427e83c708fe 0x2a9401b85ca80d7 0x102c208877514d6 0x33347328c991046) (w 0x82c5408071048a 0x38a049c6530f5a 0x1da43a387491dba 0x79c68a81b50a8a))))) (q (q (q (q (w 0x13847678b8703c2 0x2a2c21f40b78022 0x119410a87490526 0x102c20887da8193) (w 0x3df44938d3f0a8e 0x24c07e80b70cba 0x1ae41ca8a410416 0x4451b806b0426)) (q (w 0x194c83f89810192 0x25bc3f38a470f5a 0x13847678001144e 0x27bc00e8041001e) (w 0x41fc4c0886d00a2 0x1f9c52387ad0ca6 0x25bc4f7801d001e 0x3bf2028c001144e))) (q (q (w 0x1b4c0a1820b00e2 0x2ec4ac81b51e7a 0x1441a782410eba 0x26043cf84410192) (w 0x291c3d6865320fe 0x25bc2708ecf0fce 0x1040358001144e 0x1464f7800f003a)) (q (w 0x152429680371129 0x22fc023840b0822 0x228459388c118ee 0x44c2c68bc90c62) (w 0x1eb43298051143e 0x10435c87e7148e 0x25bc0008a271482 0xe5400784e113de)))) (q (q (q (w 0x3e4f782a3003a 0x41ac54a872b1131 0x29845358beb1dce 0x91441288231652) (w 0xde196897a803b 0x2ad40d681330895 0x64416440418432 0x174481888830aa2)) (q (w 0x2a9402a88e506da 0x369c498893914d6 0x291c3298a0f13fe 0x11d2023c001144e) (w 0x1f1c4988a6b06da 0x27fc0d1844b002e 0x289c3298219141e 0x4bc52387ad0002))) (q (q (w 0x3c3f380471302 0x2540d3895880a3 0x289c3298a0f00a2 0x1f9c52387ad0002) (w 0x26f40b44051801e 0x14450f860f01ce 0x1f9c52380471302 0x3c0008a270432)) (q (w 0x102028ca0f0ce6 0x2962035ca1f1576 0x194c3d6806b1752 0x138404d87e7148e) (w 0x45138ab100a2 0x28a2028c9ef001e 0x270c523407188b2 0x2aec7c089808127))))))) (q (q (q (q (q (q (w 0x24c3298d77143e 0x3c0008a27148e 0x1f143f083148177 0x326498886b11be) (w 0x17442a8874517cd 0x10cc0648a6b00aa 0xd4c3d68985086a 0x36c065cdc10193)) (q (w 0xf244eb835319ba 0x45138a0f001e 0x34e000829081a3 0x275c064ca6f0191) (w 0x287c09781a302c2 0x291c02380931302 0x45138a0f001e 0x34c00782190fce))) (q (q (w 0x307470b40d981a2 0xa4c51e84b70dca 0x6d42ba824100b2 0x14c137849d12b2) (w 0x584220886d0766 0x287c09780c913ae 0x291c02380931302 0x34c06c805f001e)) (q (w 0x283c0008a2701a2 0x4450f40478fce 0x40e42d18a370876 0x275c64e88791652) (w 0x11c270800f0792 0x1ae406540c9947a 0x289c1e480c913ae 0x326069800f0002)))) (q (q (q (w 0x2444ac844b0175 0x289c049806b012e 0x1f9c270800f0002 0x2802023c0470192) (w 0xec048844b1ec2 0x14201dc2190082 0x68a020c9ef008e 0x13fc4ac40478b4a)) (q (w 0x239433b857506ee 0x1f1c49d8939101a 0x1f9c52386530f5a 0x45138a0f06a6) (w 0x50c0078ab10432 0x11a028c9ef0082 0x35dc50f8959012a 0x291c4c086530696))) (q (q (w 0xa1427e87e700b2 0x275c22083b30516 0x50c4f7821900a2 0x289c0078ab10082) (w 0x3f461740478002 0x3c10c806b0346 0x13f40c984df047a 0x2ac402384e10136)) (q (w 0x1040a189ef001e 0x1f4044821e808f 0x1b9413b803280a3 0x385a019c353096e) (w 0x1d425b86e50556 0x1c40c040598aea 0x2f743da822c80d7 0x24c4440880d154a))))) (q (q (q (q (w 0x194c3d687c71276 0x53c52089ff148e 0xf244eb807182a2 0x1f9c0008a27001e) (w 0x2264f78041008e 0x1f9c0008071144d 0x12dc3728bba80e3 0x25e3728c1c8123)) (q (w 0x244c17383f110a9 0x131415f85930c3e 0x9bc04b8a3d0592 0x449421885710766) (w 0x295c6a588831efe 0x24c449c8aa511ca 0x291c32987ad0f8e 0x283c0a18a4113fe))) (q (q (w 0x1c44eb8001144e 0x27bc02080470112 0xdd2038c9ef0fce 0xd4c0a787b50486) (w 0x3c301803a812f 0x2a6c0a98c8e8177 0x220c04b80bb143e 0x20345358aa515d2)) (q (w 0x24ec49889371102 0x291c32987ad0f8e 0x27bc0008a271482 0x1c404480470082) (w 0x35ca020c9ef0fce 0x3ac5da90170dbe 0x3dfc46f88e3154a 0x194c53780750aea)))) (q (q (q (w 0x303c5f38d3e808f 0x246c41d8047041a 0x28f421a885f10ba 0x283c5208a6f130a) (w 0x11e52387ad0ca6 0x1647bf8acd202d 0x38a038c6530aea 0x1ac057807d171e)) (q (w 0x5c1f3807112b2 0x217c42e891b0ffe 0x8643398a4113fe 0x275c0738a1f025e) (w 0x291c5138a0f0792 0x3f9c43d903280d7 0x1f60c0831280eb 0x1ac2a386711dba))) (q (q (w 0x2c4c0f381e1036a 0x8640978b870ce6 0xf244eb80e7143e 0x5c5238a27141e) (w 0x27fc520885d0ffe 0x75c0c081f680d7 0xd3c6cb80af0186 0x19742a3807112b2)) (q (w 0x1d442f891b00d6 0x11c0a1814f02a2 0x104c20584111302 0x39c50f82190f5a) (w 0x290455883c913ae 0x10244f7800f02f6 0x289c5238a0f0082 0x114c7bf406b8002)))))) (q (q (q (q (q (w 0x104c4c0812f170e 0x295c4a288e5143e 0x3c10c846f0862 0x10420489ef09fa) (w 0x283c073865300d6 0x2260008a27148e 0x104c4c084410a15 0x3c04489d709fa)) (q (w 0x226020840913de 0x256476e854700e1 0x2c4c1838053052e 0x287c09782190f5a) (w 0xa5a029ca0f01ce 0x25641a78d97015e 0x14c32e854700e2 0x11c42f81431236))) (q (q (w 0x102c20880751302 0x287c10c87ad0826 0x3c0bd8a4101ce 0x283c020840913de) (w 0x1ac0008a27148e 0x141412040478112 0x5841d9846f069e 0x2604029c2230882)) (q (w 0x1ac02389d70826 0x10420489ef001e 0x2ef2023c9ef0fce 0x142c168843104de) (w 0x2ac427e809b0326 0x104c4c080470812 0x194c00789ef0082 0xd4c3d68001144e)))) (q (q (q (w 0x225c6558c9c80d7 0x251c1378f0880e3 0x1c451e90171b62 0x1592044c54706a6) (w 0x69471e81b308be 0x2e1c4a580890286 0x4bc11d803b146e 0x3c11186030022)) (q (w 0x20340e5403b948e 0x3eac464857300ca 0x63c54d88c118ee 0x2cb4707820d1f6a) (w 0x27fc01d8a1f0b1a 0x10244f7800f02f6 0x194c2098981008e 0x246c42c83530f5a))) (q (q (w 0x1d442e883b10be 0x45138a4700d6 0x1042058a410822 0x275c1e480528077) (w 0x104c4c084090076 0x267400789ef0082 0xee09182a4801f 0x6b2020c44f0675)) (q (w 0x1d0a01dcde10076 0xc74100400f801e 0x2b14302803a808f 0x5a201dc94f012a) (w 0x33da029c20f02b2 0xf9a035c12f041e 0x15c45dc408982e2 0x326c025903c812b))))) (q (q (q (q (w 0x2dea025c0770122 0x18a2048c00f0002 0x282c29b40978caa 0xe62057c08b0156) (w 0x194c53580550d86 0x22044a2806680ab 0x23345ff882310d6 0x5347ac805511aa)) (q (w 0x19e3d686531cee 0x137c0208493076d 0x22c2004041869a 0x20a020c0410117) (w 0x1f847f38a571f1e 0x203453c88df128a 0x2ffc4a78949105a 0x28446a88cd14d6))) (q (q (w 0x1eb483f89730ba2 0x27c425b80670ca6 0x144f489eb0fc6 0x24400787eb13b6) (w 0x5c405783e68107 0x21b44a789490082 0x22402040af92e6 0x253c05789490272)) (q (w 0x128a020c97310da 0x279c21885031fd6 0x1b845528f691b16 0x2dd45dd88df0286) (w 0x1cc10585751b7a 0x144f484b70ca6 0x1e541e78041079e 0x425b8067138a)))) (q (q (q (w 0x27a44f589db004e 0x1eb483f800f000a 0x279404889f10ca6 0x61c0e5807a8083) (w 0x208c435820b02f2 0x10cc02284bf1262 0x2140338e7700aa 0x27141a9814d221a)) (q (w 0x277c00883c313ce 0x27ac4f887ad0082 0x27944ed89e113d2 0x3c00287e30fd6) (w 0x10600787e90122 0x247c3ca83cf00b5 0x50c4e286bf154a 0xb643298fa5117e))) (q (q (w 0x1eb42d5818f186a 0x1fac4f889e513d2 0x163408987e30fd2 0x3c00280010082) (w 0xf2c00740418122 0x3da443587c0808b 0x10440178e471336 0x31b202dcb670816)) (q (w 0x1040078045209a 0x444f340678122 0x53416c8d2513c2 0x1fac4ef89e9138a) (w 0x244007800500ce 0x19e0078a130082 0x39c7eb001d 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(2,2040039),(3,7674683292164526555269),(4,14631420108),(5,12953264180),(6,136901613223976),(7,2031669),(8,15369674953),(9,693321382779975224727099850772),(10,1012754948353597334298070089753),(12,107),(13,38387195256940211869229097),(14,3133394913512134186746978414513706838962389010),(15,8560118007649551155240),(16,948327659004252305221149712408),(19,16712015912),(20,38053309768546318775953336081402961961),(21,9076770979995937505430),(23,1783483730649063470),(25,2576121063724821755387402550419497),(26,574473698252265859756737200168),(27,419245490406791950403391823703691338334212),(29,75263491448765166047789072),(31,12483698728),(32,3557097497),(33,9187586560124268249128),(34,835637),(35,8191210148874717184150),(36,7748766923128263027132948168384520),(37,209530558324725982488399486192127168977297123949412377),(40,950343643813781641),(41,7969822188495894118440),(42,1022576859644963047723443101718),(43,1416241617112322320975169039502359455408005140),(44,255044968012293730547548889105),(45,52250896796097220903621234825515552064610637222798144417980104710),(46,8449410521610939695156),(49,31133308234798268361678855),(50,4021840609816753848364),(51,12214247449),(53,9187451443337139298457),(54,71282427402458384919758670520266203156),(56,255046175609803645685705547798),(57,1581109),(58,38386973832958183658086441),(60,120960977658043),(62,67102504206531478458384516),(63,79723788034088),(65,3578997142211187097620),(67,110510113611816),(69,80274080735272),(71,31435207616800996093755400),(72,704565),(73,76775939567486510846935062),(74,31435650325147966375198728),(75,38387896242242554662821920),(76,110510650499112),(77,110511187370024),(78,1044961020786090036),(79,126034427787417572067147782),(80,3579091728798478155793),(81,7379382251952721133609),(84,7859182271294428389428),(86,7674624745369370665000),(88,972895730904744068),(89,657605269384118312),(91,41210753650708835597785641771852865684),(92,1112490274037334068),(95,3133420775802970241884030570331616611811008537),(98,30528955996465788962897937),(99,1416241616946128256683451456649889363169320977),(102,1121514518138265747),(106,574469468081893944216339406901),(107,8215358850745972556557750150152196),(111,8043717261627418091656),(112,5152306513027436895630176055304232),(113,12483674284),(114,106115556941876),(115,4685909891720541708343),(120,127008962437172),(122,574470072655547270769302569096),(123,8560118003803140194344),(124,3726679198787596525600),(130,7416460413525533196328),(140,8707732500884695056524),(141,631424986976031819071848169606),(142,402911604102222175156457729655256865980422),(144,4501442447133477412889),(146,86321663205428),(148,117107988783156),(150,86321931657268),(152,8117414157133615882292),(154,117108257234996),(155,86321663090740),(157,117108525670452),(158,117107988668468),(159,9076843046387410395271),(171,5699671565622822417277286172852244),(173,125908377215129),(179,4686022490508124348489),(180,65288783381671362860073000),(183,1031430430359216180),(187,968374534258720808),(191,402911604426740729721984663035303086448661),(192,12953575596),(199,4685909891720541290516),(201,15638011944),(202,8449478081654073696308),(203,118761685901447),(204,64382863906313925882445969),(220,110510717607976),(228,1711434930824912923),(230,110513871790215),(237,1121523865061089332),(242,38387453493357688700248089),(246,99135754568056224505602065),(247,66498594793639009963974801),(248,103915527053364),(249,106115557081140),(280,9150625517982573060309),(281,31435207625812043975131144),(284,695754342449981162200198414344),(287,7859141735599918260276),(288,12953534641),(291,13134536697924534214661),(292,4501473983878291431469),(294,10773132750418941878276),(296,100059182432280),(297,95118829191208),(300,90718635196456),(302,8449514110450958114856),(303,9076667382909312073768),(305,66497856775238581174181940),(306,125905155432500),(307,8523395679932774531204),(308,1026915284113858601),(309,1026915284114505769),(310,616559429417592362816523763764),(312,986407079945412756),(316,4095654600562530762796),(318,38387896246749454301323311),(320,6653432566578965862610439078215684),(321,7969898764533436194868),(322,100617059360808),(323,96218475716648),(325,100616522227752),(327,127004801294376),(330,267917366304858986892813368242517855957049888458981442),(332,819750800901324841),(333,1035923583015108649),(334,1035927981531652230),(336,959376132037197876),(337,16644579424),(340,846777896961876020),(341,124825391327875845084078121),(344,12819292332),(347,15237506057474526461990),(348,9187325323304106098740),(350,846766899831668787),(352,106115288719412),(353,1040453574210543748),(356,33551455035463848864268334),(357,8560118009300832780328),(358,9150449853405433364521),(359,32946918338680239438708780),(362,12819341489),(368,10330505473188882989061),(369,69219120722232883017269396),(376,118211393167513),(380,77078282337941882249027756),(383,1835104),(386,8707908152267560583343),(387,990898032773144724),(392,968384434159108228),(396,609136927743874817037295599753),(397,9408879935012694573097),(401,574460400068223070638363279400),(402,999917878961578119),(403,9187509991233014669364),(408,106114751782952),(410,11879702568),(411,8449581680390233628820),(412,841870561897736527933711491124),(421,572004987136548893),(422,11879456808),(431,12282388532),(432,12550823988),(433,12013690932),(437,7748194933777994114737284500135980),(450,10330505466592283009046),(451,136904835899432),(452,9076843046387410673871),(453,846779546632224820),(454,846777896961998900),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(461,1013428127953821748),(462,1121500773102043188),(466,972894630654926900),(470,3800484189480675475476),(472,15638241320),(474,16711991398),(479,130307430523052),(480,101717106917416),(481,1121513418693992488),(482,136901614297140),(485,2039910),(489,106115287646248),(490,968391031631585332),(491,237500216344596),(493,3136216726102398369804),(494,9187523500929902125108),(497,136901614051380),(498,1116972981668618280),(499,9798992004),(503,9076816018191838306356),(505,828757449729155124),(508,84633957858827069777190932),(509,106115557187636),(510,9187586561773535436852),(513,1121523864994226360),(515,103916399468596),(519,1148554808673902632),(524,1031427681042202664),(526,8560118002702353473576),(527,1121499673590530100),(528,9076626847211917049908),(531,1121496923536261172),(532,1148524020133707828),(534,846777894210412596),(542,968391031027605556),(545,828760199582089268),(547,77075810226508329184862231),(550,74960337620641670507839540),(554,9076626847213594787892),(555,65288783462737805420044340),(557,2031841),(560,864775247806234696),(563,65289853509024612403519621),(564,1022420481855488052),(566,70126147164364328548991125),(571,1022418281489924148),(578,99135754586083817758990406),(586,8560320694376492990597),(588,1031443075682607240),(594,1117010918040322100),(595,255037713018322819097787834388),(596,8449581681490282053765),(597,118208037281844),(616,8412688192242478899252),(618,9187509990130280988712),(621,7969952822025367101492),(623,8560118009300698333224),(626,1022420481855356980),(629,7121289989798958989364),(636,1121500773101920308),(637,1040457422433992743),(638,12953460776),(640,8449437548707335872564),(643,125909249663177),(646,8449437545957482864692),(648,616563358537245130946616959028),(649,15053020595190753755202),(653,8449437548705657290792),(656,611612505554079163135789662260),(657,125905154768936),(659,4624924240484863780117827237871668),(667,981871040161447976),(668,828752501658509364),(671,959351393092788276),(673,9187586551327168593960),(677,106397868774995850321723408),(681,62871226962404877431611528),(683,968391031362986036),(686,65289853477475222266454159),(687,4259929638372424429939190039788397352238661676),(689,905329640255578152),(690,932349587209011350),(695,1108012517094187048),(701,7637857366808617689224),(707,69218419502731811976519813),(714,4501446954581060010003),(721,1387138925357015081),(726,959370085729984564),(729,25501851701),(730,114852454319345504799277100),(740,5152306513027400002140378831896708),(745,1112492474402897972),(748,1031424930250530868),(749,3579091735399373209620),(750,122609976590540),(762,1753174),(773,846777895552704564),(784,8052809881137044397161287738605572),(785,1112492474402766900),(787,8191327264457543008388),(789,4501491989479633952793),(790,1040453574143393927),(798,8560320698774203703348),(802,123160135106716),(812,38387232159456451411697686),(814,121510330744989),(833,8560320691626237272116),(842,25503309946),(843,1711434935657340997),(845,68916741670855888258367620),(846,3837377684775725834317),(850,1396149423549374502),(853,70427898945374174726889620),(854,71939646587759314225987749),(857,70126147029240944149037108),(862,4021673968383801278492),(866,1121523864993734708),(875,1071984270166769830),(885,959370087072161844),(890,28723593324),(891,1148524020133584948),(895,1044961022799355956),(911,589330793846625478553500041268),(912,8449568153646620778548),(913,584377824726676274136057512110),(924,7932928714642998607924),(929,2031712),(930,549468294953148457),(938,574473397238435683150463270964),(955,1927607717301207090),(978,127008962355252),(979,126037305565074108866658356),(981,8117540287063797243956),(983,10330424401798520537095),(986,1720444882952609847),(987,38387453524891685003911241),(1008,14021110830164813267021),(1016,136354475802751),(1022,1751958533056086060),(1024,1842008532686258180),(1025,842263300809064500),(1029,1855536379099062297),(1030,3547445),(1031,7674624745370176069774),(1032,11437445242095434915881),(1033,58034195162550196081205270),(1043,3468379716619109343251),(1046,3547417),(1056,3252517),(1063,3481897),(1065,3547433),(1068,1783483730447679532),(1069,14499618272979467206722),(1070,1819512527466643500),(1071,1842030525603495980),(1072,3910970979345934680080),(1075,959372835784204340),(1076,14942340130748496445506),(1078,117110270566547),(1088,3547447),(1092,5679282685921314877181950060199942),(1102,3252585),(1108,3481929),(1109,3514697),(1112,1878052727767580698),(1115,1878068121400131634),(1118,2109625644049759195789689912344598),(1120,3579091735399373602836),(1129,188574767759422),(1138,3514721),(1139,105562915258500),(1141,671088027363876886),(1145,3449189),(1148,3984960646211910934569),(1149,255046176679795866753950859272),(1155,41407996965785061592080406),(1157,574473998380409084106561028121),(1160,1148553160883396798),(1163,125907840344228),(1171,572010485298741280),(1173,864791744037970052),(1177,1121531561642631352),(1183,1035932929870848134),(1192,118210050556051),(1198,12415467544),(1211,314470321470415540720478142508),(1215,936844940499099788),(1217,936844940499099784),(1218,4685896380920115945494),(1220,77078282130749906077515828),(1228,3209972179399069605907),(1230,2089208),(1233,3837386685925652897799),(1243,574473699433001609407595872390),(1245,2150158273491163044391430960373764),(1251,1585320400316006417),(1256,3800484194429417726025),(1257,105565801275548),(1262,1878068120527716429),(1273,841831266974903526344485814276),(1274,1531270607113789465),(1275,3579051200253008257049),(1289,2039904),(1314,229254953082957),(1318,29319919442325929816432660),(1323,210015244501054),(1324,1540282755446382614),(1328,3416421),(1336,3383607),(1340,3416445),(1342,23690428524),(1343,549498534677430304),(1344,4501460470880117825568),(1346,8215069157966257656968425051930630),(1360,1117010917370028164),(1362,3383679),(1367,9187586561773334364313),(1372,119309897203784),(1375,65289410679057909577621637),(1376,3800421137435417001991),(1378,136901614051368),(1381,262470492037476332793191841836),(1389,1148519072331612310),(1390,3416405),(1394,4685909891720541372436),(1396,3449173),(1399,10330856742414945779720),(1400,28723593276),(1402,999917878962102407),(1403,7969822186296669437980),(1410,40877614983828106289944744062851145801),(1413,207993875794555024665588318212),(1420,1116971878934913049),(1426,8560262140434176327816),(1427,46733271146521),(1429,3136176193705483616276),(1430,314468810091766587698415312928),(1432,105563385159812),(1435,9076770979996205916295),(1439,3514709),(1442,3383655),(1443,255046176163273525740431646761),(1444,1720444883154198590),(1446,14647012062339038109700),(1447,62870636653085369849487502),(1449,1116984526607818884),(1451,423386199433068564),(1455,210019539738718),(1457,1265541735216627734),(1458,4685909891718997868566),(1464,7969952819276588228756),(1465,571986293089927197),(1469,16711860310),(1473,16711843924),(1475,8080633274370245238932),(1476,2576128490155799620174094440783916),(1480,628941247698974383220416757902),(1485,136901614297112),(1488,3579091736498079531030),(1496,3449175),(1498,3449161),(1502,38387896201690914952200230),(1503,16711680096),(1507,7969822186296669511816),(1511,571986292150345753),(1513,16711352344),(1515,572008833883742237),(1517,549492486222348320),(1521,12618144956902162448454),(1535,3514711),(1538,10330361346456203501573),(1542,1026930679088848965),(1544,549492487161872416),(1547,28412966863738020437475350),(1549,15975159621249294188566),(1552,1108005919353659542),(1553,1531279404348096585),(1556,70126147164337935034785812),(1562,4685909891720541683732),(1564,17047691390),(1569,25502916730),(1571,2039934),(1573,16711680126),(1575,89464311009554755215458329),(1582,99135754568056224505733137),(1585,3910970979345934622736),(1588,16711975012),(1590,16711598134),(1591,62871559003799854209179781),(1592,534850852578098401124407287961),(1594,31133566480215799031472148),(1595,549498533872025620),(1600,864776896871931929),(1605,1585320401456832537),(1607,12618144956902162473030),(1613,436899197473046560),(1616,9076770979996205965513),(1617,8560320698775009263749),(1623,9408708773487305965734),(1627,16711745608),(1631,22885122156),(1638,10330613552982870097937),(1639,7674714826158011121799),(1640,381133865048022566926482104952647709884441),(1646,31133049917338539434254358),(1653,954848893111279751),(1660,210015244632126),(1661,8560262138234951311495),(1663,122408425186410819356295234),(1665,235851754487840),(1668,1585336894333083680),(1674,136354073288905),(1678,136354408882380),(1679,14942159953224739758086),(1690,32038784983802034472189980),(1693,25501851677),(1694,119688342092277903713206338),(1695,4686022494356415168544),(1697,136353871487108),(1702,262470492148165809933201719312),(1706,1531270608053313561),(1708,13134550210374361784393),(1713,8412152194057900466201),(1715,8781695141208057897161),(1723,4685909895566684561425),(1725,855785096552194183),(1734,14093884496543492988990),(1736,67707889651730002742575252),(1737,37887298265750795507885342006801834129),(1738,547235391754325861582085693575),(1739,932341890627543180),(1744,7674638256168252850309),(1749,229253879136276),(1751,1531279404347629573),(1760,16644579454),(1761,2031742),(1763,99135754586070623149301765),(1768,3579091736498884837398),(1772,127008962699471),(1773,609136020532996765652469596294),(1779,3579091736497408442390),(1780,7969961814928219381908),(1784,129757876101284),(1788,12544240880419002884121),(1790,38387195256937462955900969),(1794,12654934865557425012774),(1797,1121522215726686392),(1799,28412966863738020437499911),(1807,436899197472735254),(1816,1585320400517308441),(1831,262469585527588075255755751428),(1837,2924897),(1845,67),(1847,9076838537839242788999),(1850,10330613570575056158737),(1851,4686022490505305563183),(1871,7563957791726800871560),(1873,1121523865061089433),(1883,7969880750134456926341),(1884,1121523864859762841),(1885,1121522214787014809),(1887,8818115691462561349664),(1894,1121522215726538905),(1897,140203236565190),(1899,572016532814282784),(1903,572017632325910560),(1908,7383099183325518249205003595382804),(1910,208915396993069),(1915,31133566520765789206003734),(1920,1040457422434017446),(1922,7416370328338242347144),(1929,70126147164337936847028309),(1930,9150490364358582894632),(1945,118210386124854),(1948,1008906931979452512),(1961,89767428043307229095829545),(1964,103367843486942513972305945),(1967,123625283051928447866822660),(1971,2251609936497299083896645445173292),(1972,124826276812127629019258942),(1982,572010484828962848),(1989,102762605759835960454053894),(1990,25502253107),(1993,12618144960200965808201),(1994,3579091736499086163988),(1995,1585320400316342304),(1997,99135754491495030840434713),(2002,628938224572367735905099096089),(2005,14647106643980540108804),(2007,1002837821979234539649605582880),(2008,89464347776934416285474824),(2010,14647097636781151133702),(2014,38552277361872608571644550915801882760),(2019,74356059178275094828253334),(2027,129757876101316),(2029,1639370194458083389),(2030,21103705478202829551900480125868154935),(2031,855785096552431751),(2032,812120101421570639296444309529),(2033,129661980063560699528552469),(2035,1720444883154165807),(2039,59243416400319521383055493),(2054,8191286718314249896081),(2057,15089819494548301324294),(2059,115465919361883271307444302),(2062,136351724003460),(2063,1116978479696093205),(2070,564563529583925776382690467982),(2079,84628386433217748785111057),(2082,108202661339699891323461673),(2085,31435871731111196889522201),(2086,3800421132487614603289),(2089,1261089810957910024),(2095,114852454359870754217377820),(2106,2039915),(2110,4685909895566684586013),(2125,140203236565127),(2136,255046176679795871702692831273),(2141,7121298999747529670801),(2154,8560262142083443769353),(2178,314468808837270880602240155676),(2180,851250155071660064),(2182,4685909891718998056985),(2183,6936818032816577216652),(2194,1585336894332985417),(2201,980554901272097694701622673440),(2202,986406527840714899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef45f1826f1c09 0x1ee1a887730eea 0x52c0a3873f00b5 0x1edc39e804b02fa) (w 0x12dc3d680bf0dca 0x3bb43fe404b8ca6 0x22a414088930b66 0xb8446688d114f2)) (q (w 0x234a02dc0770ba2 0x1dd403d8be30862 0x1e541ca81430096 0x276c32984b70dca) (w 0x203401b404b93d6 0x91434588fb0492 0xb8402d810111aa 0x1cfc02580830ba2))) (q (q (w 0x27ac3d687b7017e 0x19c329807313b6 0x1b9403b85a7001e 0x11404884b70082) (w 0xdc0398bbe806f 0x740c44037801e 0x23da00ec2451332 0x31c11c404b9a06)) (q (w 0x17c00e814b1112 0x1a8424080d5136e 0x140008a810096 0x276c00c839502f6) (w 0x91438785a71572 0x279c34580410dc6 0x194c3d680450022 0x19c4ef87e913ca)))) (q (q (q (w 0x24400780370fd6 0x119c67d83e6803b 0x4e47f7404b8b12 0x5c41f3849f011a) (w 0xac4134804b1722 0x21b42c4855d101e 0x74101820b129e 0x9144f28bcf12e6)) (q (w 0x1c3c00889e70fd2 0x10400089df1572 0x1fac2d387cd00ce 0x30d200ec00f006e) (w 0x12dc03989e10226 0xde00e8091008a 0x102c20887fd1171 0x1cf4593852d0aee))) (q (q (w 0x31dc460820b0e7e 0x44c5968fa50f5a 0x27a44ed89e10b1a 0x1f3400280010032) (w 0x1fac0488653003a 0x3a00cc00f006e 0x312a00cc0191426 0x6600c800f00e6)) (q (w 0x14a00ec7e9001d 0x80c01d4037825e 0xdc4b9907d1aee 0x3c3f589630c0a) (w 0x642fa865312ba 0x3c5c18c390002 0x10cc21a8860806f 0x23e48588dfd05e6))))) (q (q (q (q (w 0x12dc83a8b4700b2 0x17d4329800f0796 0x2f4c007403b8002 0x10c403d40418032) (w 0x1163298b7317ae 0x584022806b12e5 0x91401d89c50f2a 0x17d41e584b70dca)) (q (w 0x3c30287eb0002 0x1f8421985b48077 0x1eb42d1803300ea 0xaac498886b11be) (w 0x31a43818ea3138a 0x1043f586050076 0x3c61c86530796 0x3c5c180010bea))) (q (q (w 0xce00787e3006e 0xee4b283c312c1 0xde00787e3006d 0x258a022c70f1d71) (w 0x1a47d5404b8032 0x102c017886100e2 0x1b8c47c82ed055a 0x3d4c03a801b048a)) (q (w 0x30e423082771bfa 0x17d473590750796 0x3c3f5804b0002 0x258c02289c48097) (w 0x3c02587eb196e 0x1f8c01b80190066 0x3c3f589e1001e 0xa52019c00f1426)))) (q (q (q (w 0x19343288b451152 0x308c4e888bf118a 0xf2c63484b70dc2 0x19201bc58d1cd6) (w 0x16cc77687c31fce 0x2ffc53c89dd128a 0x30e464787ad119a 0x17d42c6800f0fc6)) (q (w 0xda022c0330002 0x11434989d10ca6 0x17d400783cb096e 0x3c50980330002) (w 0x2bdc55f8b30806f 0x25cc306809b158a 0x3ed44878ee8808b 0x2ef4219885910be))) (q (q (w 0x80c02282770e8a 0x2cb41a58ac11cee 0x30e41a987ad0ca6 0x31a475d87e3138a) (w 0x39ac65b90750796 0x3c01b87eb0b1a 0x42fa804105fe 0x50c47540458066)) (q (w 0x25cc1018169035a 0x30e4329834b165a 0x39ac562809b081e 0xcc00085f50fd6) (w 0xdc65b860d20ea 0xba025c041001e 0x383c63a801b1f6a 0x1634735835300ea)))))) (q (q (q (q (q (w 0x12c1e59075008a 0xbfc329800f0066 0x31c200dc0010bea 0x2712017c60d1736) (w 0x25cc101802f0036 0xcc735834b165a 0x42fa82ff0fd6 0x41d401b8cb70082)) (q (w 0x3c623800f0032 0x81c0364001803a 0x19ac806400f9cd6 0x73463783e68033) (w 0x6e2c4821d069e 0x17ec0b182f10055 0x2e1c0cc8008803b 0xbe00084d48057))) (q (q (w 0x4302815b0a21 0xde00083ee8067 0x10a020c17f0709 0x1e4c021c001001a) (w 0x4f425440458be2 0x14e2dc809c8097 0xe4202dc00b12dd 0x44d2032c351047a)) (q (w 0x394015406786c6 0x16c4f7402b8002 0x994651405b8002 0x42440040698002) (w 0x4a41c7406b8a26 0xf4c054406d86c6 0x402540718002 0x1b6000806c8097)))) (q (q (q (w 0x1a0c26f8b530595 0xf4c03683b109fa 0x1ce4f780010a46 0x6ec071813f07cd) (w 0x197417181e1006e 0x1a43d2813b01ca 0x1e746ec868f0dde 0x408e40378002)) (q (w 0x36540f7801880eb 0x15ac1a781990056 0xf9c62e84f512b2 0x214400b80231156) (w 0x39ac2d3817f1616 0x9dc1cd8a3300ee 0x4ec5c384ab0dca 0x50c4c080e50426))) (q (q (w 0x2e2200bc0010292 0x3e5c1cf82e91a12 0x213c4748351055e 0x20a4416839114e2) (w 0x129c0c5823d1046 0x9dc03b8e6b012e 0x8e00087ad0dca 0x15f400c880f0301)) (q (w 0x82c4ac802b0186 0x29040a180170046 0x28cc10980e50276 0x5e00089810736) (w 0x213c1d18065189d 0x9dc411882914e2 0x350c03e40198002 0x30c2be880f1b42))))) (q (q (q (q (w 0xd3c0cc802b1a3a 0x5c00c8e7512b2 0xe6c519813b0426 0x3704000898101ca) (w 0x28f41098036802f 0x1cc34989ef002e 0x4402d8981141e 0x3e5c69e8c8a802f)) (q (w 0x5fc5a6885111ca 0x1dc735818b180a 0x43728277040e 0x15d4432832e8033) (w 0xabc3408faf05d2 0x213c4748049189e 0x20a44168b45154a 0x81c03b8e6b1046))) (q (q (w 0x622011c6e504ee 0x81c03b80230032 0x1a4c4f78dc10033 0x283c02d80171482) (w 0xf9a00bc0730022 0x39bc2f582a100ce 0x8c403486651a86 0x1e7434785990dde)) (q (w 0x289c00b8a3d0002 0x135c36b40178e86 0x37a011c0a3009e 0x2844ac834f0afa) (w 0xde0a6865313de 0x1b41d282f90d59 0xb341c488e70236 0x1e5c84d8ed30636)))) (q (q (q (w 0x8c01b8a470fce 0x1e94377874700d2 0x413451e868f072a 0x9c40048a0f00e6) (w 0x171c3398613066e 0x4402d817b002e 0x8e3a180010276 0x27bc15182071215)) (q (w 0x28f401189810dde 0x445078017209a 0x46a032c05b00e6 0xc6c16682a11312) (w 0x1f9c3cb909b1da6 0x5ec1ca8065148e 0x5c8268a3d0b8e 0x44507807300b6))) (q (q (w 0xf9a00bc0010046 0x137c1658683009e 0x3dc16a8d7a8047 0x414583c10596) (w 0xec427e802280cb 0x8e000852300da 0x6547e387211541 0x289c3d089ef0582)) (q (w 0x400b89d706be 0x209c0358a4c80cf 0x25c64d809500c6 0x1b9403b82070ca6) (w 0x290415187ad096e 0x19c02d807313fe 0x3c451e8011141e 0x275c4f788671302))))))) (q (q (q (q (q (q (w 0x10a2031c001002e 0x1c840318a47203a 0x275c1af89ef0582 0xdaa00bc001002e) (w 0x237c6088aa5082a 0x25c64d80951916 0x81c25b87ad0ca6 0x1fac362896280c7)) (q (w 0x17d400b80010e06 0x12ac058865c80cf 0x1a600085990f56 0x4ec4e987630069) (w 0x174c3bd80b90d62 0x148c00683870086 0x10e0008017000a 0x114006802313c5))) (q (q (w 0x25ca022c001002e 0x27ac4f4801900d2 0x27944f889c513be 0x1fa43f1804b0fd6) (w 0x19c00286930be2 0x2dec02280170022 0x214c0204045802e 0xc8a020c8e9105a)) (q (w 0x40f88407066a 0x19e62380168097 0x33743b987751179 0x258a034c4b704ee) (w 0x5c017800d0046 0x94278402f8002 0x228c424806f055a 0x23340e488b0804b)))) (q (q (q (w 0x83428985931f26 0x20e433b867b0ae2 0x237c0128fab1002 0x164155873d1262) (w 0x12dc3d686530f6e 0x53c0a886e504ee 0xbc372806900ce 0x1147358011196e)) (q (w 0x9600b83cb20ea 0x12c02a880b12e5 0x27c41f387550ca6 0x1b434189e90086) (w 0x148c00680230fc6 0x114012814d000a 0x8e00080170e06 0x8c65b904d0769))) (q (q (w 0x9400b80050022 0x284c00b4023808a 0x31b400b40238046 0x1941f340238046) (w 0x1c84291841900da 0x400b83c506be 0xf9c15884f8804b 0x18c4b9886d0a02)) (q (w 0x276c4f886e500ee 0x278c5e98cb713d2 0x1fac3f18403004a 0xcc00280110e06) (w 0x8c1e2835f0e42 0xac2008c001002e 0x3ce41ce842100a6 0x1e5438187e903b6))))) (q (q (q (q (w 0x5c1e2835f0e42 0x4600080110046 0x17200bc49901e9 0x8e00086ff0f12) (w 0x394305842d07cd 0x342466840258002 0x29e434a8338805f 0x3c4a019c00115ba)) (q (w 0x11b2021c39308d2 0x11a426f8025010e 0x39427e83d30726 0x41d885230022) (w 0x4021402593de 0x1f0c7ed87c68087 0x12e4128a79008b 0x33fc289890d002a))) (q (q (w 0x6c4ac89c71a7a 0x194c32a8a270956 0x1eb4520867b1a12 0x3f8c37a40158002) (w 0x24c0c784350d7a 0x1eb43e6814d221a 0x6c58c40538002 0x24340254015802a)) (q (w 0x19ec7cb8cff005e 0x3ec2017d1250f5a 0x2e2413b8c4f0dca 0x214c5528a57202e) (w 0x2464022893b1262 0x1dc3d68869121a 0xc9413180a28097 0x12c30b80df0c86)))) (q (q (q (w 0x1a4c33b856b0ae2 0x44940bd86730022 0x5f460d404b8002 0x8cc04788ad0eea) (w 0x16624180771fc2 0x3f5c6f880390585 0x9dc37280588073 0x1cbc8828039147a)) (q (w 0x29043e187c70e52 0x43d68011143e 0xe8c27d8a3c8073 0x1dd40be86e50962) (w 0x16a42d88f9b09de 0x24dc4408ae9176a 0x287c24180391276 0x3e2a01cc0770022))) (q (q (w 0x99415e4059a026 0x9d41f390530746 0x2ba402c803d0292 0x24ec49b8881105a) (w 0x33fc289890d008a 0x12c32786750072 0x25641a780291a3a 0x1dc892802f0416)) (q (w 0x12ac00a8a0f0c2a 0x1eb41098053144e 0x29040bd86730d26 0x27bc0728025038e) (w 0x37040008011143e 0x204451e401593de 0x1cec167871f13ba 0x44145a48cf91b1a)))))) (q (q (q (q (q (w 0x1f1c513872905e6 0x1a4c3d680530f86 0x4450f81c71482 0x238453c88e91102) (w 0x9400a88df154a 0x4735805b13ae 0x11a00ac9ef1b82 0x24fc14e8d4301da)) (q (w 0x1a3c23b80870372 0x137c165825d1a3a 0x13f41e989171852 0x1c140088a1f0a46) (w 0x10546d540258002 0xa6103882502ae 0x1cd4004807901c5 0xa6478087230e66))) (q (q (w 0x7342c4857b1306 0x17c4ac834f043a 0x1c14103818b199a 0x287c80f89ef0c8a) (w 0x5402d898102f6 0x9401480110ce6 0x39ac4f786930f5a 0x26041038ae5144e)) (q (w 0x16c0bd8015203e 0x376a012c011143e 0x1a3c02f804f15de 0x137c16585210f0e) (w 0xec427e83d31852 0xfe400080110a46 0x9430a87ad0052 0x19cc3498ae5144e)))) (q (q (q (w 0x287c80f89ef040e 0x544c0817b0022 0x566e18e6b00b6 0x960c28b2b16c5) (w 0x2e0a01cc95107cd 0x102415c40458022 0x80c7ca8f7d01fa 0xf8c30686530506)) (q (w 0x1dfc61c80478002 0xc9c3f185f507fa 0x5402287090c1a 0x65c2ee404b8002) (w 0x141c31e83e715ea 0x12c4b1404f8002 0x32da025c0150fd6 0x1f8c61c805981ce))) (q (q (w 0x1b142fa804b008a 0x94400080150e06 0x2f4c00a40458002 0x241c2874045808a) (w 0x1adc61087610286 0xf9c13284a1092a 0x13c3c38b371942 0x101c1c5404b8002)) (q (w 0xb4359405d8002 0xc8c26f83e7026e 0x148c255805d007e 0x444f0402d8002) (w 0x10247f18af0807f 0x194c0a6804316ae 0x382c4f889e30f5a 0x1c0c291800d0fc6))))) (q (q (q (q (w 0xadc49840678002 0x30443e384b10f9e 0xe4433284090bc2 0xf9c1328137092a) (w 0x1e1c3448b371942 0x12ac027804b0f12 0x5a025c0010f5a 0x62c0a1805f1842)) (q (w 0x25cc0868029004a 0x161a00bc6930096 0x2cdc1f38265026e 0x253c255804f0f0e) (w 0x27c400b820b1902 0x1c0c3c985f90fc6 0x27a401f806704ee 0x5e00087eb000a))) (q (q (w 0x10d4498905f1f19 0x194c8868055182e 0x96000814d0f5a 0x163440981c71896) (w 0x9dc00b89e3029a 0x1401f89e900ce 0x39ac3f589c50fd6 0x253a00bc015008a)) (q (w 0x2f6c01a8575069a 0x10240168c8113a6 0x27c430887ad0086 0x343f185210f52) (w 0x1fac4f080050a46 0x19cc00a817b0e06 0x15a014c0010022 0x1b9413b802f0082)))) (q (q (q (w 0xbbc69a402d8002 0x25043528c4f0092 0xcc43c884b11fa 0x1b9413b80770812) (w 0x3e2a017c0010f5a 0x24dc4168ae90f5e 0x27a019c7c707ae 0x313c1f3884b007a)) (q (w 0xcc017823d04ca 0x318a019c0010f5a 0xe8c62782af06b2 0x24ec184888110a6) (w 0xbc40187c701c6 0x1eb4372827700ee 0x243c7ed402f8002 0x404c3e187c71fc2))) (q (q (w 0x214401e8a791156 0x99462783e71096 0x5f4011802f047a 0xb4105803301fa) (w 0x1eb44b981670956 0x27844f586930032 0x41344f186e50022 0x27a40148c4b0002)) (q (w 0x1fac0028e6b196e 0x540228703002e 0x5600a87eb138a 0xc6200bc5fd1bd1) (w 0x58c4a781ab00a2 0x80c00589730412 0x4b400b40198002 0x1b142fe80cd0032)))))))) (q (q (q (q (q (q (q (w 0x80c1f180050f26 0x2341f340178002 0x41c740198102 0xa600083f28047) (w 0xb02016c0010719 0x41fd402f8002 0xd600083928067 0x4a201fc0010275)) (q (w 0x409e40418002 0x116000824c8087 0xd82024c00106bd 0x420f404b8002) (w 0x15e000839c809f 0x7c202fc0010841 0x421340678002 0x1ae00081f280d3))) (q (q (w 0x10f2036c00107f9 0x4221406f8002 0x1e6000844c80e7 0x115a03dc00108a9) (w 0x4252407d8002 0x20e00084aa8103 0x136a042c00109a1 0x427540898002)) (q (w 0x23e0008d62811b 0x13e2048c001047d 0x415440938002 0x26e0008500812b) (w 0x149a04ec0010a19 0x429f409f8002 0x2a600085568147 0x174a057c00107b9)))) (q (q (q (w 0x42ec40b18002 0x2ee000860a8173 0xa0a05fc0010c45 0x436240c78002) (w 0x32e00086ea8193 0x5ba068c0010ded 0x407840d38002 0x366000873881ab)) (q (w 0x16b206dc00103b5 0x443340dd8002 0x39e00087aa81bf 0x1e9a074c0010249) (w 0x41e240eb8002 0x3be00083e281db 0x392078c0010269 0x409b40e58002))) (q (q (w 0x36000800c81e7 0x2a07ac0010a45 0x41e9400b8002 0x3ee00084e481ef) (w 0x4c2080c00104b1 0x41e041038002 0x42e0008252820f 0x14e2087c00104d9)) (q (w 0x420c41118002 0x456000851a8227 0xc8a00fc001003d 0x40bb41178002) (w 0x476000825e8237 0xbfa000c00107a9 0x3cc1f34015802a 0x543f4845a81e7))))) (q (q (q (q (w 0x47e072802c802b 0x3d405c811107cd 0xf9a088c015020e 0x454024809d01d2) (w 0xb2a091c015020e 0x49627e806b050a 0x3d400889e10762 0x49e00a8113020e)) (q (w 0x44c3d0811d13dd 0x3ccc02b4129802a 0x1f8c07080e307ea 0xe5400881291c16) (w 0xec44e9810701aa 0x1e8408e811b0246 0x492070c0150226 0x2b944f8411b820e))) (q (q (w 0x49608d89ee823b 0x5407a81130762 0x32043f1811c8253 0x278c4f2812912c6) (w 0x19408881230236 0x3f408980f50762 0x49c00a8107022a 0x1fa4092406581c2)) (q (w 0x5408980f50762 0x26c158406580ca 0x3b3400a801119d6 0x17c06c807b0536) (w 0x19406a817500ae 0x33aa06cc0ed0f42 0x1ec158829b0136 0x3f4204802c80f7)))) (q (q (q (w 0xee403d805e8137 0x354024801100ae 0x54076879500ca 0x2b9404d8c1080af) (w 0x1eb400a80490ca6 0x27bc0408a2680f7 0x42ea04dc015072a 0x82c4c0895901ca)) (q (w 0x28cc03d8203040e 0x34c04d805b0fde 0x287c00a89ef005e 0x11ac0fe40e18022) (w 0x407c0e28b570c96 0x27416f831d1222 0x407414d8079063e 0x344657844702d6))) (q (q (w 0x384523879b15b6 0x27bc069802f143e 0x4402d817b0136 0x19400a80d50092) (w 0x278c00a80d900b7 0x12dc07e8c3480cb 0x3aec49589df00be 0x16c07687950172)) (q (w 0x279400a80d513d2 0x1e600889e100ca 0x5c40b5809d07cd 0x1e44b180571902) (w 0x1243f489e500f6 0x19400a805b01da 0x16c625801113c2 0x189a008c05b0fd6)))))) (q (q (q (q (q (w 0x14da00ac0a90bde 0x2f403f81f9036e 0x27a02bc21102e6 0x3adc34d801d0efe) (w 0x1bc00085f302c6 0x6008859901e2 0x3e5c08486212265 0x3c07f88e5001e)) (q (w 0x7604a826a801f 0x8e02181010045 0x17202dc08f12c5 0x76008804b003a) (w 0x11ba02ec203018d 0x19607282130302 0xb402580e30662 0xfc03880e50216))) (q (q (w 0x3dc082406f81ee 0x1ee080803480f3 0x1fe043828700f1 0x3642007c82d001d) (w 0x10c03d409b8382 0x1fc071404387ce 0xfc016804b0216 0x2ec038810107ce)) (q (w 0x47a025c0f701ca 0x32c021407b807e 0x3f40a1805e8087 0x64c00f8064813b) (w 0x3dc04181b909fa 0x21c1478078803f 0x15bc01c80e280f3 0xd407d810b0202)))) (q (q (q (w 0x1a5c2d840358f3a 0x50201ccadd14f2 0x1e1c04a85eb02da 0x29c1ed40958f12) (w 0x3a4079409f882a 0xc445928d1c814f 0x560548f15002a 0x54020809b0145)) (q (w 0x2d408c40159a86 0x65c610875f0012 0xf9c05881171a86 0x185416e810b0052) (w 0x7c03780650106 0x13f407b800b01ca 0x17bc0c98014803f 0x4a00ac5990152))) (q (q (w 0x8745428d1f028a 0x1cb4416846f10ba 0x29fc4748431086a 0x27fc6458a570f6a) (w 0x81c51b87ad1482 0x44507800b12de 0x356472d8f968027 0x1054206885e8053)) (q (w 0x24ec00789388083 0xa428980410f8e 0x18b451e868b04fa 0x4c325864f0caa) (w 0x28dc3d68a4113fe 0x283c005896f040e 0x3e5a007c011007a 0x3a009c72b14fa))))) (q (q (q (q (w 0x25bc64588df154a 0xf94667400f8016 0xa62b5857512b2 0x193c316855f1479) (w 0x29044ff800f0c96 0x25bc1038a0f0026 0x4451b87ad0016 0x192c75f86d6801f)) (q (w 0x28f426c862d051e 0x2a9400786df0dc2 0x237c20a840d168a 0x10c0148e310242) (w 0x3dc51b87ad0196 0x1664005896f040e 0x7fa007c011141e 0x87406080071a86))) (q (q (w 0x15ac2ba864b12b2 0xcc0908c11088a 0x283c007840900d6 0x81c27e87ad002a) (w 0x7c4c0800b12de 0x1840c1400f9466 0x162406b8b4d12b2 0x1da442e88591b5e)) (q (w 0x10cc21a882d15ba 0x1ca4396873b0ee2 0x176c49388e911c2 0x27fc6458ed71dbe) (w 0x81c51b87ad1482 0x172428440138022 0x21c267807900fe 0x440c984fd0006)))) (q (q (q (w 0x1a743b8862a8007 0x25401a40158e56 0x28f43ce84cd1ace 0x2b2c67c873f0e76) (w 0x64c52089ff1712 0x1ca4022869e8053 0x1da434580a511e6 0x1cec16483db126e)) (q (w 0x33e416b840d1a76 0x210404f8b890052 0xc00a8d3d1a9a 0x29044ff87cd0ad6) (w 0x81c07b8a370f5a 0x1954327864b09c2 0x287c80f81930026 0x2c4b784fd1302))) (q (q (w 0xf44f940158022 0x10542068add0052 0x484246848f11c2 0x290400a89f70d02) (w 0x81c07b8a370f5a 0x4c32a864f0c96 0x260450f901f0326 0x44005896f09fa)) (q (w 0x2e2413d83a6802b 0x10545a687751596 0x35544f98d3b1a7a 0x29e45228dab1b5e) (w 0x251c4a0888115ba 0x27d2019c6550c9e 0xd6246872b197e 0xf6c1d380a51699))))))) (q (q (q (q (q (q (w 0x33e41ac840d0d76 0x27c0018b890052 0x2384718854b0ad6 0x5401c86ed10f2) (w 0x138410380f70f9a 0x34f444e80330c96 0x1eb401a885b1176 0x4c32a864f146e)) (q (w 0x260450f901f0326 0x2904005896f09fa 0x60a001c01113fe 0x33c0528825169a) (w 0x4841ed8dab1a9a 0x195469e80030812 0x13840c980130c9e 0x81c27e8a4113fe))) (q (q (w 0x260450f8035203e 0x28dc005896f0f5a 0x350c13340038022 0x6044bb80ad147a) (w 0x10245c4846f19f2 0x1f0c3e3864b0e5a 0x24e46458d091a76 0x15b410e8aa511c2)) (q (w 0x22fc56e8b3f0ad6 0x3146fc89f712b2 0xc5078615090e 0x3c50f901f006a) (w 0x13f400f8981040e 0x2c4b78a4113fe 0x3dc5198a370f5a 0x28cc04780810022)))) (q (q (q (w 0x1fc4005896f144e 0x40420e40038022 0x258a007c05707ce 0x279a009c0270192) (w 0x3ac47040158022 0x121c4f486e10cf6 0x3400289e1196e 0x154a00fc0150006)) (q (w 0x238433b856b0116 0x253c370834d01d6 0x27a44f08cb7181a 0x20c00a801f0416) (w 0x1ea42fc8403000a 0x4c013800d0f26 0x32da014c0110006 0x343c987a90bf2))) (q (q (w 0x2cc2a94033804e 0x253c041834d00ae 0x23840f686810ad6 0xcc24380eb114a) (w 0x100c00989e1002a 0x27a201ac00d004e 0x192c01980350dc2 0xc0028029002a)) (q (w 0x253c041800e8067 0xa432580330416 0xc013800d0026 0x3ef474f8d92801f) (w 0x3e00789e28027 0x144c49c80410f8d 0x25c3278b3f04fa 0x7c6fc86e101f2))))) (q (q (q (q (w 0x258c65b89731902 0x279c4f589e913c2 0x3240028e6b0f5a 0x1ea42fc800f0806) (w 0xc013800d0f26 0x310c027401f8022 0xeb459f823d1272 0x27144b9810d1bf2)) (q (w 0x27a44f08963196e 0x17e400f87ad13ce 0x1e4c20180c90f52 0xc013800d000a) (w 0x27944f18011001e 0x7e0b18bc6801f 0x3e00787eb0005 0x44014c0ef00b5))) (q (q (w 0x3c01480028067 0x402d40298022 0x44001800f0066 0x24ca000c0030fd6) (w 0xc2fc87930052 0x443c003403393be 0x84405383e70156 0x7c02885e4800f)) (q (w 0x19ec4a7864b02c6 0x3ac45288e118ba 0x279c00b89e1090e 0x17f406480cd0dbe) (w 0x16c00884e10f26 0xc00780330052 0xc3f580110002 0x17d400187eb13ca)))) (q (q (q (w 0x41c1458fde8003 0x3e22780908007 0x19741df85790609 0x39c039869b066a) (w 0x44011803f0122 0x1a6c02e8f7c802f 0x2fc3be81010812 0x18140788aaf015e)) (q (w 0x34000802712c6 0x2e2200fc7f10022 0x7945b284150e7a 0x25cc70f8a811efa) (w 0x39ac3d686531902 0x444f389eb029a 0x1df43bf80168053 0x9c00686010a86))) (q (q (w 0xe5c7278776802f 0x25146ac8dc714ae 0x23445ff8a611152 0x19647ac827f119a) (w 0x277c37084b71dee 0x27a43458029002e 0x7c0a689e713d6 0x1fc400280010ca6)) (q (w 0x5e0088e6b0f5a 0x1ea400fc77f008d 0x258c4f080590c1a 0xce013800d0002) (w 0x22dc4c283970049 0x163452c81c7119a 0x27a44f0868b0052 0x4329814d002a)))))) (q (q (q (q (q (w 0x5c01980158f5a 0x2d7a00bc7f1000a 0x1e5406d8b050042 0x25b44b0803b0092) (w 0x34002865312d6 0x3ae44e240218022 0x26ea010c0270042 0x1f846e385d11f26)) (q (w 0x24c445188df1762 0x1cf452b8f691286 0x12dc58287b70862 0x1e541e189df0dc2) (w 0x27ac4e289e90092 0x194c01089e713b6 0x1eb400680050002 0x8600b87f10022))) (q (q (w 0x3a8c4e8860d196d 0x279c4b183cb138a 0x9600886531706 0x1634572809d1ba1) (w 0x26400940338ca6 0x82c4a7834d0b12 0xcc30882031902 0x27144f0879501b6)) (q (w 0x171c013802502f6 0x4400680050002 0x363f880170042 0x4e2c581431ba1) (w 0x5e07780bf155d 0x1df417d808904d5 0x180455780af002e 0x1c3c00880f101de)))) (q (q (q (w 0x17c00986aa802f 0x36c076879500d2 0x3e4c7af85128027 0x3bdc5ff8485048e) (w 0x9dc48188a311de 0x1a2c32990450556 0x1f2010c4b70dc6 0x12408780130406)) (q (w 0x1edc39e8021138a 0x1814078801713be 0x27ac4ed865301de 0x279c00289e90dc6) (w 0x15e486a40138022 0x212403a8009030e 0xfc5b882711046 0x268c2ca84b1038e))) (q (q (w 0x412c13b802900aa 0x1c3c06d89c5029a 0x276c3d685a70c02 0x144f486e30d16) (w 0x44009896313ce 0x3b40078b048013 0x27144b980490f2a 0x277c03b904d00c6)) (q (w 0x1b8c00989630012 0x194c4f389db13d2 0x27bc002800d0002 0x7c03640098022) (w 0x3e4f089630c1a 0x19c135803112fd 0x124034802d00e6 0xac2009c01101da))))) (q (q (q (q (w 0x29c00c80931e0a 0x253c2c4801301d2 0xcc1018c810416 0x544e2879501da) (w 0x274465b870f001e 0x244f389e113d2 0x194c00689ef000a 0x25ba002c0110002)) (q (w 0x10547b340098016 0x249c69f8ba107da 0x81c70f8de71502 0x1a6a006c7ad0ca6) (w 0x404309800f8f16 0x1c401f804b00f6 0x290451b800d1302 0x171c7358009029a))) (q (q (w 0x1407b80010016 0x442402140138022 0x275c4c08563040e 0x5607b80090096) (w 0xfc03d8101001d 0x3e00880f700e2 0x249c1f384310005 0x260402482070046)) (q (w 0x184c042800f13ae 0x3dc0098009002a 0x1400586530b8e 0x12001c0110002) (w 0x3f7453f400f8012 0x194c5408e1f1efa 0x208a009ce6b0f5a 0x256451e903f00aa)))) (q (q (q (w 0x40c183801b016e 0xfc0728213029a 0x2d3c055826a802b 0x6c0618d9701ba) (w 0x4c1058959069e 0x345400a865d0a8e 0x84c5c38653130a 0x344c0803f01ca)) (q (w 0x39ac0a68a41146e 0x75c2b240138022 0x1c816804d0b8a 0x30c6cb80370afa) (w 0x25641a7802b0332 0x184c50780850142 0x39401f8b870026 0x10c400689810426))) (q (q (w 0x5344c28a41146e 0x194c2e38e6b001e 0xc00080050016 0x105413c40038022) (w 0x3df469f892707da 0x275c06f8981040e 0x1eb400180091482 0xe00080050ca6)) (q (w 0x28dc50f800d00a5 0x440a68e6b1482 0x407c1038f94800f 0xd1400e400d9302) (w 0x84c04684fd0482 0x287c017800d01ca 0xc004800713ae 0x1400580010ca6))))))))) (q (w 0x617f80050fd6 0x600087e908b6 0x312c001c99d148e 0x1fac00140018002) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h32 h44 h46 h58 h59 h62 h64 h79 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721077 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z776 79),(R Z4098 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,(R u85 Z1488 85),Z2263⟩,⟨⟨Z174,Z3579,Z174,Z174⟩,Z959,Z1712,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z462,Z3789,Z462,Z462⟩,(R u85 Z1110 85),Z1855,Z2683⟩,⟨⟨Z570,(R Z3958 u60 60),Z570,Z570⟩,Z1316,Z2050,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z814,Z4123,Z814,Z814⟩,Z1538,(R u101 Z2304 101)⟩,⟨⟨Z190,Z3651,Z190,Z190⟩,Z992,Z1754,(R Z2565 u58 58)⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,(R u85 Z1169 85),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z611,(R Z4012 u60 60),Z611,Z611⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2106 121),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z896,(R Z4156 u60 60),Z896,Z896⟩,(R u79 Z1585 79),Z2373⟩,⟨⟨(R u79 Z334 79),Z3708,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1027,Z1787,Z2607⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,(R u120 Z1221 120),(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨(R u79 Z657 79),(R Z4047 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1422,(R Z2167 u122 122),(R u62 Z3167 62)⟩⟩,⟨⟨⟨Z146,Z3545,Z146,Z146⟩,Z927,(R u128 Z1641 128),(R u79 Z2415 79)⟩,⟨⟨Z405,Z3759,Z405,Z405⟩,(R u85 Z1068 85),Z1818,Z2650⟩,⟨⟨(R u79 Z544 79),Z3924,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z720,(R Z4068 u32 32),Z720,Z720⟩,Z1438,Z2217,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z4105,Z792,Z792⟩,Z1500,Z2267⟩,⟨⟨Z178,Z3610,Z178,Z178⟩,Z969,Z1727,Z2488⟩,⟨⟨Z470,Z3810,Z470,Z470⟩,Z1129,Z1867,Z2687⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3986,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1328,(R u120 Z2056 120),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z820,Z4132,Z820,Z820⟩,(R Z1549 u126 126),(R u101 Z2313 101)⟩,⟨⟨(R Z270 u5 5),Z3656,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1011 u28 28),Z1758,Z2574⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,Z1182,Z1905,Z2753⟩,⟨⟨Z615,Z4021,Z615,Z615⟩,Z1369,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,(R u1 Z104 1),(R u1 Z104 1)⟩,Z901,(R u79 Z1591 79),(R Z2381 u126 126)⟩,⟨⟨(R u79 Z346 79),Z3715,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1036,Z1797,(R Z2618 u59 59)⟩,⟨⟨Z520,Z3896,Z520,Z520⟩,Z1225,(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨Z674,Z4053,Z674,Z674⟩,Z1426,Z2188,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩⟩,⟨⟨⟨Z153,Z3560,Z153,Z153⟩,Z931,(R u128 Z1647 128),Z2425⟩,⟨⟨(R u1 Z417 1),Z3764,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1077 21),Z1831,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z548,Z3930,Z548,Z548⟩,(R u121 Z1280 121),Z2009,(R u120 Z2908 120)⟩,⟨⟨(R u79 Z755 79),(R Z4072 u32 32),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1444,Z2221,(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z805 79),Z4113,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u62 Z1518 62),Z2271⟩,⟨⟨Z182,Z3620,Z182,Z182⟩,Z979,Z1734,Z2537⟩,⟨⟨Z474,Z3818,Z474,Z474⟩,(R u21 Z1140 21),(R u37 Z1879 37),(R u120 Z2691 120)⟩,⟨⟨Z597,Z3994,Z597,Z597⟩,(R Z1339 u122 122),(R u57 Z2074 57),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4136,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1553,(R u101 Z2322 101)⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,(R Z1015 u28 28),Z1765,(R Z2589 u122 122)⟩,⟨⟨Z499,Z3873,Z499,Z499⟩,Z1213,(R u37 Z1912 37),(R Z2776 u56 56)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4025,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1384,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3514,(R u65 Z118 65),(R u65 Z118 65)⟩,Z908,Z1597,Z2387⟩,⟨⟨Z370,Z3721,Z370,Z370⟩,Z1040,Z1801,Z2639⟩,⟨⟨Z532,Z3905,Z532,Z532⟩,Z1235,(R u37 Z1970 37),Z2851⟩,⟨⟨(R Z697 u46 46),Z4058,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1430,(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z158,Z3568,Z158,Z158⟩,Z941,(R u37 (R u1 Z1666 1) 37),Z2429⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1083 21),(R Z1842 u44 44),Z2675⟩,⟨⟨(R u79 Z555 79),Z3942,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1305,Z2022,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z765 79),(R Z4078 u32 32),(R u79 Z765 79),(R u79 Z765 79)⟩,(R u21 Z1461 21),Z2252,(R u128 (R Z3313 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z809 79),Z4117,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1527,(R u37 Z2287 37)⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,Z983,Z1750,Z2554⟩,⟨⟨Z479,Z3824,Z479,Z479⟩,(R u85 Z1157 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z603,Z4002,Z603,Z603⟩,Z1353,(R u121 Z2093 121),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3471,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4147,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1577 u15 15) u32 32),Z2362⟩,⟨⟨(R Z297 u69 69),Z3689,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1019,Z1774,Z2594⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,(R u120 Z1217 120),(R u101 Z1934 101),(R Z2804 u126 126)⟩,⟨⟨Z650,(R Z4035 u32 32),Z650,Z650⟩,Z1391,Z2158,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,Z1633,Z2399⟩,⟨⟨Z401,Z3735,Z401,Z401⟩,(R u21 (R Z1059 u5 5) 21),Z1811,Z2644⟩,⟨⟨(R u79 Z539 79),(R Z3915 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u57 Z1248 57),(R u101 Z1987 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z713,Z4064,Z713,Z713⟩,Z1434,Z2205,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z163,Z3574,Z163,Z163⟩,Z946,(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u65 Z450 65),Z3783,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1104 85),Z1846,(R u120 Z2679 120)⟩,⟨⟨Z562,Z3950,Z562,Z562⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2043 120),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z772 79),Z4086,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u85 Z1481 85),Z2257,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,Z4102,Z777,Z777⟩,(R u85 Z1490 85),Z2264⟩,⟨⟨Z175,Z3598,Z175,Z175⟩,Z962,Z1723,(R u128 Z2464 128)⟩,⟨⟨Z463,Z3791,Z463,Z463⟩,(R u85 Z1111 85),Z1859,(R u120 Z2684 120)⟩,⟨⟨(R Z587 u44 44),Z3960,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1317,(R u120 Z2051 120),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z815,Z4124,Z815,Z815⟩,Z1540,(R u101 Z2307 101)⟩,⟨⟨Z191,Z3652,Z191,Z191⟩,Z995,Z1755,(R Z2566 u58 58)⟩,⟨⟨Z489,Z3837,Z489,Z489⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z612,Z4016,Z612,Z612⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2109 121),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z897,(R Z4157 u60 60),Z897,Z897⟩,Z1586,(R Z2376 u126 126)⟩,⟨⟨(R u79 Z335 79),Z3710,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1029,Z1788,Z2613⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1222,(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨(R u79 Z660 79),Z4049,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1423,(R Z2168 u122 122),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨Z149,Z3546,Z149,Z149⟩,Z928,(R u128 Z1642 128),Z2420⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,(R u85 Z1069 85),Z1819,Z2651⟩,⟨⟨(R u79 Z545 79),(R Z3925 u32 32),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z721,(R Z4069 u32 32),Z721,Z721⟩,Z1439,Z2218,(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,Z4106,Z795,Z795⟩,(R u62 Z1507 62),Z2268⟩,⟨⟨Z179,Z3611,Z179,Z179⟩,Z970,Z1728,(R u57 Z2490 57)⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,(R u21 Z1130 21),Z1868,Z2688⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z3987 u32 32),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1336 u122 122),Z2064,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4133,Z822,Z822⟩,(R Z1550 u126 126),(R u101 Z2316 101)⟩,⟨⟨Z284,Z3658,Z284,Z284⟩,Z1012,Z1760,Z2583⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,Z1188,(R u37 Z1906 37),(R u62 Z2770 62)⟩,⟨⟨Z616,Z4022,Z616,Z616⟩,Z1372,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3105⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,(R u65 Z115 65),(R u65 Z115 65)⟩,Z903,Z1592,Z2382⟩,⟨⟨(R Z349 u69 69),Z3716,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1037,Z1798,(R Z2620 u59 59)⟩,⟨⟨Z521,Z3899,Z521,Z521⟩,(R u120 Z1226 120),(R u37 Z1960 37),(R u120 Z2842 120)⟩,⟨⟨Z677,Z4055,Z677,Z677⟩,Z1427,(R (R Z2191 u44 44) u59 59),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨Z155,Z3563,Z155,Z155⟩,Z932,(R u128 Z1648 128),(R u79 Z2426 79)⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1078 21),Z1837,(R Z2671 u60 60)⟩,⟨⟨(R u79 Z550 79),Z3932,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1282,Z2011,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z760 79),(R Z4073 u32 32),(R u79 Z760 79),(R u79 Z760 79)⟩,Z1445,Z2222,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z806 79),Z4114,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u62 Z1519 62),Z2274⟩,⟨⟨Z183,Z3632,Z183,Z183⟩,Z980,Z1735,Z2541⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2692 120)⟩,⟨⟨Z598,Z3996,Z598,Z598⟩,(R Z1340 u122 122),(R u57 Z2076 57),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1566,Z2325⟩,⟨⟨Z290,Z3665,Z290,Z290⟩,Z1016,Z1770,(R Z2591 u122 122)⟩,⟨⟨Z500,Z3874,Z500,Z500⟩,Z1214,(R u37 Z1915 37),(R u120 Z2791 120)⟩,⟨⟨(R u79 Z645 79),(R Z4031 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1388,Z2144,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R u65 Z126 65),(R u65 Z126 65)⟩,Z920,(R u79 Z1598 79),Z2388⟩,⟨⟨Z372,Z3722,Z372,Z372⟩,Z1041,Z1808,Z2641⟩,⟨⟨(R Z533 u15 15),Z3906,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u57 Z1239 57),(R u37 Z1972 37),Z2858⟩,⟨⟨Z701,Z4059,Z701,Z701⟩,Z1431,Z2198,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z159,Z3569,Z159,Z159⟩,Z943,(R u37 (R u1 Z1672 1) 37),Z2435⟩,⟨⟨(R u65 Z446 65),Z3778,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1085 21),(R Z1843 u44 44),Z2676⟩,⟨⟨(R u79 Z556 79),(R Z3946 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1309 u28 28),Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z767 79),Z4080,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u21 Z1467 21),Z2253,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z810 79),Z4118,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1529,(R u37 Z2291 37)⟩,⟨⟨Z187,Z3644,Z187,Z187⟩,Z985,Z1751,Z2560⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,(R u85 Z1166 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z605,Z4004,Z605,Z605⟩,Z1355,(R u121 Z2096 121),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z87,Z3473,Z87,Z87⟩,⟨(R u85 (R u65 Z875 65) 85),Z4148,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1580,Z2366⟩,⟨⟨(R Z298 u69 69),Z3690,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1020,Z1775,Z2601⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,(R u120 Z1218 120),(R u101 Z1936 101),Z2806⟩,⟨⟨Z651,Z4038,Z651,Z651⟩,Z1392,Z2161,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,(R u128 Z1636 128),Z2409⟩,⟨⟨Z402,Z3739,Z402,Z402⟩,(R u85 Z1060 85),Z1813,Z2645⟩,⟨⟨Z541,Z3921,Z541,Z541⟩,(R u57 Z1251 57),(R u101 Z1988 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z717,(R Z4065 u32 32),Z717,Z717⟩,Z1435,Z2207,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,Z953,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,(R u85 Z1107 85),Z1848,(R u120 Z2680 120)⟩,⟨⟨Z565,Z3951,Z565,Z565⟩,(R Z1313 u58 58),Z2044,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z773 79),Z4088,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u85 Z1482 85),Z2258,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z4103,Z788,Z788⟩,(R u85 Z1493 85),Z2265⟩,⟨⟨Z176,Z3604,Z176,Z176⟩,Z967,Z1724,(R u128 Z2477 128)⟩,⟨⟨Z466,Z3792,Z466,Z466⟩,(R u85 Z1112 85),Z1865,(R u120 Z2685 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3982,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1319,(R u120 Z2053 120),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z816,Z4128,Z816,Z816⟩,Z1543,(R u101 Z2310 101)⟩,⟨⟨Z258,Z3653,Z258,Z258⟩,Z1005,Z1756,(R Z2567 u58 58)⟩,⟨⟨Z491,Z3840,Z491,Z491⟩,(R u85 Z1171 85),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z613,Z4018,Z613,Z613⟩,(R (R Z1366 u28 28) u59 59),Z2112,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z898,Z4161,Z898,Z898⟩,(R u79 Z1587 79),(R Z2378 u126 126)⟩,⟨⟨(R u79 Z343 79),Z3712,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1031,Z1791,(R Z2615 u59 59)⟩,⟨⟨Z515,Z3885,Z515,Z515⟩,(R u120 Z1223 120),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨(R Z669 u69 69),(R Z4050 u32 32),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1424,(R Z2169 u122 122),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨Z150,Z3550,Z150,Z150⟩,Z929,(R u128 Z1645 128),(R u79 Z2421 79)⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1822,Z2657⟩,⟨⟨Z546,Z3928,Z546,Z546⟩,(R u121 Z1274 121),(R u101 Z1999 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z722,(R Z4070 u32 32),Z722,Z722⟩,Z1440,Z2219,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z798 u15 15) u32 32),Z4109,(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,(R u62 Z1510 62),Z2269⟩,⟨⟨Z180,Z3612,Z180,Z180⟩,Z971,Z1729,Z2511⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,(R u21 Z1131 21),Z1869,Z2689⟩,⟨⟨Z594,(R Z3988 u32 32),Z594,Z594⟩,(R Z1337 u122 122),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1551 u126 126),(R u101 Z2317 101)⟩,⟨⟨Z285,Z3660,Z285,Z285⟩,(R Z1013 u28 28),Z1761,Z2586⟩,⟨⟨Z497,Z3866,Z497,Z497⟩,Z1194,(R u37 Z1908 37),(R u62 Z2771 62)⟩,⟨⟨Z617,Z4023,Z617,Z617⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R u62 (R u57 Z3106 57) 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R u65 Z116 65),(R u65 Z116 65)⟩,Z904,(R u79 Z1595 79),Z2383⟩,⟨⟨Z353,Z3718,Z353,Z353⟩,Z1038,Z1799,Z2630⟩,⟨⟨Z522,Z3900,Z522,Z522⟩,(R u120 Z1227 120),(R u37 Z1961 37),Z2849⟩,⟨⟨Z683,Z4056,Z683,Z683⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z3211⟩⟩,⟨⟨⟨Z156,Z3564,Z156,Z156⟩,Z934,(R u128 Z1652 128),(R u79 Z2427 79)⟩,⟨⟨(R u65 Z437 65),Z3774,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1080 21),(R Z1839 u44 44),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u79 Z551 79),Z3933,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1288,Z2016,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z761 79),(R Z4074 u32 32),(R u79 Z761 79),(R u79 Z761 79)⟩,(R u21 Z1449 21),Z2250,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 Z807 79),Z4115,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u62 Z1520 62),Z2275⟩,⟨⟨Z184,Z3635,Z184,Z184⟩,Z981,Z1737,Z2548⟩,⟨⟨Z477,Z3821,Z477,Z477⟩,(R u21 Z1144 21),(R u101 Z1889 101),Z2693⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1341,(R u57 Z2080 57),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1571,Z2356⟩,⟨⟨Z293,Z3668,Z293,Z293⟩,Z1017,Z1771,(R Z2592 u122 122)⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R u79 Z647 79),Z4033,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1389,Z2152,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,Z921,(R u79 Z1599 79),Z2390⟩,⟨⟨Z383,Z3724,Z383,Z383⟩,(R u21 Z1046 21),Z1809,Z2642⟩,⟨⟨(R Z534 u15 15),Z3907,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u57 Z1242 57),(R u101 Z1985 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z705,Z4060,Z705,Z705⟩,Z1432,Z2201,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z160,Z3570,Z160,Z160⟩,Z944,(R u37 (R u1 Z1677 1) 37),Z2444⟩,⟨⟨(R u65 Z447 65),Z3780,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1086 21),(R Z1844 u44 44),Z2677⟩,⟨⟨(R u79 Z557 79),Z3948,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1310 u28 28) u58 58),Z2029,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z770 79),Z4082,(R u79 Z770 79),(R u79 Z770 79)⟩,(R u85 Z1475 85),Z2254,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z811 79),Z4119,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1532,(R u37 Z2296 37)⟩,⟨⟨Z188,Z3645,Z188,Z188⟩,Z988,Z1752,(R Z2562 u58 58)⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,(R u85 Z1167 85),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z606,Z4008,Z606,Z606⟩,Z1358,(R u121 Z2100 121),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z88,Z3475,Z88,Z88⟩,⟨Z883,(R Z4151 u60 60),Z883,Z883⟩,(R u79 Z1582 79),Z2368⟩,⟨⟨(R u79 Z331 79),Z3694,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1021,Z1782,Z2604⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,Z1219,(R u101 Z1937 101),Z2823⟩,⟨⟨Z654,Z4041,Z654,Z654⟩,Z1393,(R Z2164 u122 122),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,Z925,Z1637,(R u79 Z2412 79)⟩,⟨⟨Z403,Z3756,Z403,Z403⟩,(R u85 Z1062 85),Z1814,Z2646⟩,⟨⟨Z542,Z3922,Z542,Z542⟩,Z1256,(R u101 Z1995 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z718,(R Z4066 u32 32),Z718,Z718⟩,Z1436,Z2213,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z172,Z3577,Z172,Z172⟩,Z954,(R u101 (R u65 Z1703 65) 101),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,(R u85 Z1108 85),Z1853,Z2681⟩,⟨⟨Z566,Z3954,Z566,Z566⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2047 120),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z774 79),Z4090,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u85 Z1484 85),Z2259,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,Z4104,Z790,Z790⟩,Z1496,Z2266⟩,⟨⟨Z177,Z3608,Z177,Z177⟩,Z968,Z1726,Z2483⟩,⟨⟨Z469,Z3795,Z469,Z469⟩,Z1128,Z1866,(R u120 Z2686 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3984,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1325,(R u120 Z2054 120),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z817,(R Z4130 u60 60),Z817,Z817⟩,(R Z1548 u126 126),(R u101 Z2311 101)⟩,⟨⟨Z261,Z3654,Z261,Z261⟩,(R Z1010 u28 28),Z1757,Z2571⟩,⟨⟨Z492,Z3841,Z492,Z492⟩,Z1180,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z614,(R Z4019 u32 32),Z614,Z614⟩,(R Z1367 u59 59),Z2117,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z899,(R Z4166 u60 60),Z899,Z899⟩,(R u79 Z1589 79),(R Z2379 u126 126)⟩,⟨⟨(R u79 Z344 79),Z3713,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1035,Z1796,(R Z2616 u59 59)⟩,⟨⟨Z516,Z3886,Z516,Z516⟩,(R u120 Z1224 120),Z1958,(R u120 Z2838 120)⟩,⟨⟨Z671,Z4052,Z671,Z671⟩,Z1425,Z2170,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨Z151,Z3551,Z151,Z151⟩,Z930,Z1646,(R u79 Z2424 79)⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,Z1830,Z2663⟩,⟨⟨Z547,Z3929,Z547,Z547⟩,(R u121 Z1277 121),(R u101 Z2000 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z723,(R Z4071 u32 32),Z723,Z723⟩,Z1441,Z2220,(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z804 79),(R Z4111 u60 60),(R u79 Z804 79),(R u79 Z804 79)⟩,Z1517,Z2270⟩,⟨⟨Z181,Z3613,Z181,Z181⟩,Z972,Z1732,(R u121 Z2516 121)⟩,⟨⟨Z473,Z3817,Z473,Z473⟩,(R u21 Z1133 21),Z1870,(R u120 Z2690 120)⟩,⟨⟨Z595,Z3992,Z595,Z595⟩,(R Z1338 u122 122),(R u57 Z2070 57),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4135,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1552 u126 126),(R u101 Z2320 101)⟩,⟨⟨Z287,Z3661,Z287,Z287⟩,(R Z1014 u28 28),Z1763,(R Z2588 u122 122)⟩,⟨⟨Z498,Z3868,Z498,Z498⟩,(R (R Z1206 u32 32) u56 56),(R u37 Z1911 37),(R u62 Z2773 62)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4024,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1378,(R (R Z2142 u46 46) u58 58),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,Z906,(R u79 Z1596 79),Z2385⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,Z1039,Z1800,Z2636⟩,⟨⟨Z528,(R Z3903 u32 32),Z528,Z528⟩,(R u120 Z1228 120),(R u37 Z1969 37),Z2850⟩,⟨⟨(R Z694 u46 46),Z4057,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1429,(R (R Z2194 u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨Z157,Z3566,Z157,Z157⟩,Z936,Z1653,(R u79 Z2428 79)⟩,⟨⟨(R u65 Z440 65),Z3775,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1081 21),(R Z1840 u44 44),(R u120 Z2674 120)⟩,⟨⟨Z554,(R Z3937 u60 60),Z554,Z554⟩,Z1294,Z2020,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z764 79),(R (R Z4076 u32 32) u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,(R u21 Z1452 21),Z2251,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨(R u79 Z808 79),Z4116,(R u79 Z808 79),(R u79 Z808 79)⟩,(R Z1521 u32 32),Z2276⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,Z982,Z1749,Z2553⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,(R u85 Z1156 85),(R u101 Z1890 101),Z2697⟩,⟨⟨Z600,Z4000,Z600,Z600⟩,Z1352,(R u57 Z2083 57),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4145 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1574 u15 15) u32 32),Z2359⟩,⟨⟨(R Z296 u69 69),Z3670,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1018,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z502,Z3876,Z502,Z502⟩,Z1216,(R u101 Z1933 101),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z648 79),Z4034,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1390,Z2154,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,Z1601,Z2394⟩,⟨⟨Z400,Z3733,Z400,Z400⟩,(R u21 Z1050 21),Z1810,Z2643⟩,⟨⟨(R Z538 u15 15),Z3913,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u57 Z1245 57),(R u101 Z1986 101),(R u120 Z2889 120)⟩,⟨⟨Z706,(R Z4062 u60 60),Z706,Z706⟩,Z1433,Z2202,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,Z945,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u65 Z449 65),Z3782,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1103 85),Z1845,(R u120 Z2678 120)⟩,⟨⟨Z558,Z3949,Z558,Z558⟩,(R (R Z1311 u28 28) u58 58),(R Z2034 u56 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z771 79),Z4084,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u85 Z1478 85),Z2256,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z813 79),(R Z4121 u60 60),(R u79 Z813 79),(R u79 Z813 79)⟩,Z1537,(R Z2299 u46 46)⟩,⟨⟨Z189,Z3649,Z189,Z189⟩,Z989,Z1753,(R Z2563 u58 58)⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,(R u85 Z1168 85),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z609,(R Z4011 u60 60),Z609,Z609⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2102 121),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1584,Z2370⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,Z1023,Z1785,Z2606⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,Z1220,(R u101 Z1938 101),Z2824⟩,⟨⟨(R u79 Z656 79),Z4044,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1421,(R Z2166 u122 122),(R Z3155 u126 126)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,Z926,(R u128 Z1639 128),Z2413⟩,⟨⟨Z404,Z3758,Z404,Z404⟩,(R u85 Z1066 85),Z1817,Z2647⟩,⟨⟨(R u79 Z543 79),Z3923,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z719,(R Z4067 u32 32),Z719,Z719⟩,Z1437,Z2214,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z173,Z3578,Z173,Z173⟩,Z956,(R u101 (R u65 Z1704 65) 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u85 Z1109 85),Z1854,Z2682⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,Z1315,(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z775 79),(R Z4097 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,(R u85 Z1487 85),Z2260,Z3325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
