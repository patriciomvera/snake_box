import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243471) (lf 9002984002601856041108) (lf 1153058410315284712)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 1135028616763703500) (lf 17249050849)) (node (lf 12550627475) (lf 69823216672815) (lf 9003056068993060733092) (lf 3227975)) (node (lf 56627600613383) (lf 1679437) (lf 140203773452495) (lf 123157382692916))) (node (node (lf 10000343173) (lf 35737416605737) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 5704425491) (lf 4228341787) (lf 140202833862871) (lf 3318163)) (node (lf 855771900466610318) (lf 140200551833775) (lf 9076870068535266394310) (lf 3342687)) (node (lf 1384489) (lf 6376005711) (lf 1153052362061512880) (lf 1572928))) (node (node (lf 11208351879) (lf 12953460881) (lf 8255168603) (lf 9335178535360133824700)) (node (lf 1252030384766599174) (lf 4362575931) (lf 53332622934096) (lf 3227941)) (node (lf 15101075617) (lf 1153027620231151776) (lf 15638257833) (lf 3187075)) (node (lf 1044928033423917192) (lf 1712209) (lf 2023635) (lf 2080894))) (node (node (lf 1216014783430647814) (lf 1482805) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 118209782145159) (lf 139101174472891) (lf 57731139264549) (lf 3227955)) (node (lf 99517145063557) (lf 56630687883271) (lf 16980484269) (lf 98967321215016)) (node (lf 7315365933) (lf 14430150867) (lf 16443547861) (lf 136354475212896)))) (node (node (node (lf 1106053) (lf 16040468655) (lf 52232641372183) (lf 1153058410180968664)) (node (lf 3422740499) (lf 30239925518358) (lf 53332690001999) (lf 17249018049)) (node (lf 4093911067) (lf 12953575611) (lf 61029942616135) (lf 3162443)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 17248936173) (lf 138550545711156))) (node (node (lf 11074183301) (lf 11215908654132681342992) (lf 136904298930391) (lf 68726792364093)) (node (lf 5704687637) (lf 12819341499) (lf 17114603743) (lf 3326217)) (node (lf 999903581619536014) (lf 35738356260913) (lf 9076870068535266164902) (lf 3309923)) (node (lf 57727649128487) (lf 5302181903) (lf 1007667) (lf 125357211287616))) (node (node (lf 13356032135) (lf 3959857203) (lf 14967070875) (lf 69826438225983)) (node (lf 14429642899) (lf 8389107771) (lf 53332488618016) (lf 3211559)) (node (lf 1351717) (lf 1613893) (lf 136904835899561) (lf 3342715)) (node (lf 483373) (lf 15101206735) (lf 2056371) (lf 126458065109076))) (node (node (lf 11745222791) (lf 29140413874196) (lf 68725718556749) (lf 141304359002361)) (node (lf 14563942551) (lf 139101174472877) (lf 57731139018789) (lf 3244351)) (node (lf 125906229502117) (lf 118211393151111) (lf 1135037413527748780) (lf 116559507521576)) (node (lf 11879686285) (lf 14430134419) (lf 16712130791) (lf 136354743648356)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 51682885550102) (lf 8389615675)) (node (lf 14161191059) (lf 1107989974220161174) (lf 69825364418639) (lf 3162371)) (node (lf 6241394709) (lf 140200686117047) (lf 495453140528414790) (lf 3342667)) (node (lf 100616656707719) (lf 14027432133) (lf 17248936113) (lf 116560447045686))) (node (node (lf 1543577607) (lf 12953460911) (lf 15101272277) (lf 563017030879117372)) (node (lf 117110136283283) (lf 12819325107) (lf 140202699579599) (lf 3227927)) (node (lf 6509830161) (lf 35738289143856) (lf 57731273498665) (lf 3309933)) (node (lf 468400752277372964) (lf 14966989007) (lf 67076786634802) (lf 139650862661696))) (node (node (lf 1188959098322862084) (lf 11289668611578937106450) (lf 1810525) (lf 69826371108926)) (node (lf 12282159239) (lf 4362575917) (lf 9445746397716005126304) (lf 3162411)) (node (lf 55528894308389) (lf 1459221259950268420) (lf 68726792429645) (lf 116557896908816)) (node (lf 1532079) (lf 123709085556881) (lf 9224480056518695862450) (lf 123159664394326))) (node (node (lf 1187857) (lf 1098981675319574692) (lf 123709890978005) (lf 17249067257)) (node (lf 87970997764232) (lf 1135011022429913260) (lf 468429893160960036) (lf 3350935)) (node (lf 1026915284316102788) (lf 647245) (lf 1648378493358686254) (lf 126455112319016)) (node (lf 12684992653) (lf 50583239802948) (lf 17114783959) (lf 138553901154406)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 14161240211) (lf 4228358203) (lf 123710025195735) (lf 3227907)) (node (lf 6241624085) (lf 12819325111) (lf 131407277777063) (lf 3211615)) (node (lf 127005875298439) (lf 15906480325) (lf 1153052362330144976) (lf 126456051843126))) (node (node (lf 4765048839) (lf 106114751766673) (lf 1794139) (lf 9445872513900345131228)) (node (lf 954862087049461892) (lf 16845856923) (lf 9371954918371161194702) (lf 3277083)) (node (lf 1319057) (lf 106115691421873) (lf 15638257893) (lf 3309935)) (node (lf 97318121808009) (lf 13893165199) (lf 2007251) (lf 1867876))) (node (node (lf 11342520453) (lf 12550856883) (lf 68725718605909) (lf 140204578824415)) (node (lf 118209782145171) (lf 68723570810925) (lf 194620404039779) (lf 3309867)) (node (lf 10773348923201055662084) (lf 116561924366468) (lf 16980484325) (lf 126453501706256)) (node (lf 4094042157) (lf 6107603027) (lf 16712114357) (lf 138552827412566))) (node (node (lf 2951695233922430500872) (lf 1098981675319459988) (lf 139103322218709) (lf 141304358772929)) (node (lf 118757994446984) (lf 35738356211759) (lf 128108474179749) (lf 3293509)) (node (lf 25841275035655) (lf 1695949) (lf 16040911023) (lf 105565196386356)) (node (lf 4228259887) (lf 121510330671253) (lf 16577650871) (lf 139654889193596))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 9003002017000365523092) (lf 1153058410315284696)) (node (lf 1204243) (lf 34638307581975) (lf 1826911) (lf 17249050817)) (node (lf 14698373275) (lf 11732417495893935570990) (lf 9003074083391570215076) (lf 3260743)) (node (lf 56628540203047) (lf 5436448837) (lf 140203773452463) (lf 125356405981236))) (node (node (lf 11074084997) (lf 26941055115281) (lf 123709622509781) (lf 1144052860663316666)) (node (lf 46732801122323) (lf 8254906427) (lf 15101321431) (lf 3326211)) (node (lf 999887088542466190) (lf 17114325175) (lf 9076870068535266394278) (lf 3162467)) (node (lf 26940786663461) (lf 7449747535) (lf 1153051262549885104) (lf 116561118134336))) (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 8255135771) (lf 9445872510601273245884)) (node (lf 1252047976952643590) (lf 68723839311931) (lf 436900847076114464) (lf 3309861)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 136904835915945) (lf 3195259)) (node (lf 1044931881915957384) (lf 53331750412305) (lf 2023603) (lf 117661971955796))) (node (node (lf 9731956871) (lf 33538661720085) (lf 6510321749) (lf 9445881521099197104318)) (node (lf 10805764245) (lf 139100906021045) (lf 59930162520133) (lf 3309875)) (node (lf 125906229469349) (lf 1468220762757849094) (lf 15906480301) (lf 100066832859176)) (node (lf 3984766962290204639244) (lf 14698586323) (lf 16443547829) (lf 138553498501216)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 51682885648454) (lf 2056315)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 69825498701911) (lf 141303956119745)) (node (lf 4093861909) (lf 140200686117051) (lf 61029808365639) (lf 3195211)) (node (lf 100617059377319) (lf 7315497029) (lf 16040960209) (lf 139650057355316))) (node (node (lf 13221666949) (lf 106114751783081) (lf 15101272279) (lf 68727664902236)) (node (lf 46732801122309) (lf 12685107379) (lf 140202699612375) (lf 3211535)) (node (lf 999903581216882830) (lf 35738356260897) (lf 9076870067985174806694) (lf 3342691)) (node (lf 57727649128485) (lf 7449862223) (lf 811091) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 14698569883) (lf 69827176546398)) (node (lf 1237127) (lf 35738221977645) (lf 9445746397716005191888) (lf 3227943)) (node (lf 29140078370853) (lf 55531042086981) (lf 16712016041) (lf 100065222246416)) (node (lf 163831125229612) (lf 123709085573265) (lf 1859795) (lf 136353669906516))) (node (node (lf 13892706439) (lf 32988905898004) (lf 6241820749) (lf 17249067261)) (node (lf 14563860617) (lf 139100905971885) (lf 59930162274341) (lf 3277119)) (node (lf 125905692565637) (lf 127008023044231) (lf 1957999) (lf 117659019165736)) (node (lf 15906250925) (lf 981902380739747986) (lf 16712130775) (lf 138553766936676)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 122610110881991) (lf 8523833435)) (node (lf 10403111059) (lf 1107986125593821334) (lf 12913153249393756520526) (lf 3187075)) (node (lf 6241624097) (lf 12953575599) (lf 495453140528414758) (lf 3178833)) (node (lf 127005875314855) (lf 14832771277) (lf 16040730801) (lf 117659958689846))) (node (node (lf 4764803079) (lf 11879702673) (lf 16711885013) (lf 68726725247036)) (node (lf 12147925125) (lf 12819325083) (lf 14967038159) (lf 3277079)) (node (lf 6510092321) (lf 35738289143840) (lf 66527500754985) (lf 3342701)) (node (lf 468396903785332744) (lf 14027448463) (lf 2023669) (lf 1736788))) (node (node (lf 9731907719) (lf 12282405043) (lf 53332555817045) (lf 141304358985967)) (node (lf 14429642887) (lf 68723839311917) (lf 9445746397715736690848) (lf 3195179)) (node (lf 55528088969221) (lf 125908377247941) (lf 68726792429613) (lf 117657408552976)) (node (lf 12483674284) (lf 15101206673) (lf 16980582645) (lf 125358687682646))) (node (node (lf 26940249612297) (lf 1098981675319574676) (lf 139103322218715) (lf 141304358969569)) (node (lf 972865490509791368) (lf 1564735) (lf 486444291670442020) (lf 3178821)) (node (lf 1026919682631049348) (lf 745549) (lf 1648386740299874350) (lf 138549740404776)) (node (lf 15906349229) (lf 50583239802900) (lf 17114783927) (lf 139653412798566)))) (node (node (node (lf 4630683653) (lf 35737416622121) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 140202833862875) (lf 3252619)) (node (lf 414364153214615564) (lf 140200551866551) (lf 128108608413863) (lf 3277151)) (node (lf 819750800968704134) (lf 15906611405) (lf 1153052362330144944) (lf 136351656640566))) (node (node (lf 10134560903) (lf 12953460909) (lf 6376104027) (lf 9445872513900345131196)) (node (lf 1237015) (lf 9224227824150620029082) (lf 1843297) (lf 3211553)) (node (lf 1581217) (lf 141300197728433) (lf 136904835916005) (lf 3342703)) (node (lf 792726454291169416) (lf 16040845519) (lf 2007219) (lf 1884262))) (node (node (lf 11342585993) (lf 12282388627) (lf 6241869909) (lf 140204578824383)) (node (lf 12282159239) (lf 8389107765) (lf 15504023779) (lf 3326251)) (node (lf 10773348927599370608644) (lf 125358017388676) (lf 15906676941) (lf 136349106503696)) (node (lf 7315267629) (lf 5704933395) (lf 16980549861) (lf 139652339056726))) (node (node (lf 2951695242168969052172) (lf 1499191) (lf 139103322218701) (lf 17249050873)) (node (lf 118757994430600) (lf 69823350956087) (lf 9003074085041039229124) (lf 3342661)) (node (lf 56628003282983) (lf 1794253) (lf 17114718415) (lf 1474612)) (node (lf 7449485359) (lf 9003002018649834406084) (lf 2039929) (lf 7449485359))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 9003002018649834291348) (lf 1121531563521933528)) (node (lf 1543675923) (lf 34088551858214) (lf 53332690034775) (lf 141304224555201)) (node (lf 119859250946194) (lf 11732696719620923932718) (lf 9003074085041038983332) (lf 3293511)) (node (lf 56628540137479) (lf 6241787981) (lf 1144045712428351662) (lf 126455917625396))) (node (node (lf 13221568645) (lf 35737416605713) (lf 136903762043093) (lf 2072701)) (node (lf 3556941829) (lf 8254873627) (lf 140202833862863) (lf 3350935)) (node (lf 999903581619568790) (lf 17114325167) (lf 8781695141208057757862) (lf 3195235)) (node (lf 22542605918217) (lf 6375989319) (lf 1007715) (lf 117660629778496))) (node (node (lf 11208417415) (lf 1466419) (lf 4501428942933745877018) (lf 2089087)) (node (lf 1237139) (lf 4094124085) (lf 53332622934048) (lf 3326245)) (node (lf 15100813457) (lf 1153027620231053472) (lf 16712016101) (lf 3219847)) (node (lf 1044931881915941000) (lf 53331750395921) (lf 2056419) (lf 123159530176596))) (node (node (lf 11745239183) (lf 32988906012708) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 14563860629) (lf 106115557138605) (lf 55531981545509) (lf 3326259)) (node (lf 125905424130181) (lf 1468229558850871302) (lf 139104127590573) (lf 105564391079976)) (node (lf 11879686309) (lf 14295916691) (lf 16443416757) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 51682885648406) (lf 8523849851)) (node (lf 10134659219) (lf 855784546461073558) (lf 69825498701903) (lf 17248821441)) (node (lf 6241624091) (lf 106115691372719) (lf 56631493189671) (lf 3244363)) (node (lf 96218610196615) (lf 5167947789) (lf 16040960177) (lf 105565330604086))) (node (node (lf 13221798021) (lf 11879702697) (lf 16711885015) (lf 68727664902204)) (node (lf 12147925139) (lf 12685107355) (lf 14967070935) (lf 3244303)) (node (lf 1318945) (lf 35738356162593) (lf 1908841) (lf 3211625)) (node (lf 57727112224777) (lf 6375989263) (lf 811059) (lf 136352327729216))) (node (node (lf 1122313) (lf 3959873587) (lf 16846119067) (lf 69827176546366)) (node (lf 1499287) (lf 4362575925) (lf 8302034753247350751392) (lf 3309863)) (node (lf 55528357437477) (lf 55531042021381) (lf 1117020816129425576) (lf 105562780467216)) (node (lf 1433773) (lf 14027448465) (lf 1859763) (lf 138552693194836))) (node (node (lf 13892968591) (lf 103915996881045) (lf 8389369941) (lf 141304359002337)) (node (lf 14563942549) (lf 864795044787683500) (lf 486445941139456068) (lf 3309887)) (node (lf 125906229436549) (lf 117661570228358) (lf 69826438291535) (lf 123156577386536)) (node (lf 12684992677) (lf 1744981) (lf 16712130743) (lf 139653278580836)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 122609976533143) (lf 8523833403)) (node (lf 14161207443) (lf 1107989974220062870) (lf 12913288357932669026382) (lf 3195139)) (node (lf 4093812749) (lf 140200686117039) (lf 468430992672604198) (lf 3293521)) (node (lf 127004935774343) (lf 15906513101) (lf 15906513073) (lf 123157516910646))) (node (node (lf 2617434119) (lf 106114751766697) (lf 16711950553) (lf 141304224522429)) (node (lf 14295408773) (lf 16845889723) (lf 17114587351) (lf 3293463)) (node (lf 53330676293649) (lf 35738289045536) (lf 66527500738601) (lf 3211631)) (node (lf 468400752277372936) (lf 14966972615) (lf 2056437) (lf 1753174))) (node (node (lf 11342520455) (lf 12550840499) (lf 68725987057755) (lf 141304358953199)) (node (lf 14429905047) (lf 8389140541) (lf 9445746396616225063072) (lf 3244331)) (node (lf 55528894341157) (lf 125907840311429) (lf 1639370194458083372) (lf 123154966773776)) (node (lf 1417261) (lf 1728595) (lf 16712114405) (lf 126458199326806))) (node (node (lf 44533509529617) (lf 1098977826827436180) (lf 139103053766869) (lf 17249067233)) (node (lf 118757994446996) (lf 35738356244535) (lf 486445941139210276) (lf 3195205)) (node (lf 1368103) (lf 745551) (lf 17114718439) (lf 139649252048936)) (node (lf 1433647) (lf 46734747664404) (lf 16577781975) (lf 138555109113976)))) (node (node (node (lf 4630814725) (lf 26941189333009) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 1220629) (lf 8254890043) (lf 15101321435) (lf 3260675)) (node (lf 14966841505) (lf 17114325179) (lf 127008828350631) (lf 3293535)) (node (lf 1035923583082487942) (lf 14832738445) (lf 1071986469257216176) (lf 138550679928886))) (node (node (lf 11208302727) (lf 11879686289) (lf 8255152219) (lf 9445872513900345000124)) (node (lf 47832446984211) (lf 1548349) (lf 53332690051105) (lf 3178789)) (node (lf 1843361) (lf 869299194305052832) (lf 128108608659625) (lf 3252619)) (node (lf 1044931881915957412) (lf 14966972559) (lf 2056439) (lf 2031736))) (node (node (lf 756683911430455428) (lf 12550824083) (lf 8389369947) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 8389107757) (lf 15436906723) (lf 3178801)) (node (lf 99517413531813) (lf 1630279) (lf 15906676909) (lf 138548129792016)) (node (lf 4094009381) (lf 6107619411) (lf 16980549845) (lf 125359358771296))) (node (node (lf 7674566190327676371080) (lf 34638307680295) (lf 139103053717709) (lf 141304224751841)) (node (lf 1269787) (lf 69823350956079) (lf 9003074085041039229092) (lf 3162439)) (node (lf 30239321546759) (lf 1794255) (lf 17114718383) (lf 116560312827956)) (node (lf 4228243495) (lf 8117540287063797563540) (lf 141303956283609) (lf 4228243495))))) (node (node (node (node (lf 141838207991812) (lf 12819243183) (lf 1761367) (lf 1153058410315186392)) (node (lf 3422724115) (lf 34088551858198) (lf 69825498701915) (lf 17249018081)) (node (lf 2214813717) (lf 106115691405495) (lf 1892455) (lf 3342663)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 16040960233) (lf 136351522422836))) (node (node (lf 10000375941) (lf 35737416572945) (lf 14564384981) (lf 68727732019293)) (node (lf 5704425477) (lf 4501284810151336230938) (lf 15101321423) (lf 3178761)) (node (lf 999903581619568782) (lf 1581121) (lf 9076843046387410583718) (lf 3228003)) (node (lf 26940786663433) (lf 7449731143) (lf 1007699) (lf 123158187999296))) (node (node (lf 13355901063) (lf 3691421747) (lf 14967087323) (lf 69827243532351)) (node (lf 12282159251) (lf 68723570860085) (lf 53332622835744) (lf 3162407)) (node (lf 15101075617) (lf 1153027620096835744) (lf 15638241449) (lf 3309947)) (node (lf 385069) (lf 1513254010252525584) (lf 2056403) (lf 125358553464916))) (node (node (lf 13892722831) (lf 32988906012692) (lf 8389402717) (lf 9408965512754617893054)) (node (lf 10805764233) (lf 139101174472885) (lf 59930430971973) (lf 3211583)) (node (lf 99517413499013) (lf 127008023109831) (lf 130307497500845) (lf 1376296)) (node (lf 12685025453) (lf 14698602707) (lf 17114800375) (lf 126459138850916)))) (node (node (node (lf 9798992004) (lf 16040452263) (lf 47834259308566) (lf 8389615707)) (node (lf 10403094675) (lf 1107989974220161190) (lf 69825364451415) (lf 9482770506747171569856)) (node (lf 4093911061) (lf 12953575607) (lf 61029808136231) (lf 3293515)) (node (lf 127005338443943) (lf 7315628109) (lf 17248936145) (lf 1490998))) (node (node (lf 1105927) (lf 106114751783057) (lf 136904298930389) (lf 68727664771132)) (node (lf 14295408787) (lf 16845873339) (lf 17114587355) (lf 3211543)) (node (lf 4362346513) (lf 35738221944865) (lf 66527500755045) (lf 3178861)) (node (lf 216195324652584968) (lf 14027448519) (lf 679987) (lf 138551351017536))) (node (node (lf 22541129293831) (lf 3691405331) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 1761431) (lf 68723839311925) (lf 9445746397716005191840) (lf 3326247)) (node (lf 29139809902597) (lf 1459212463857246212) (lf 1941613) (lf 1179664)) (node (lf 1532077) (lf 15101206733) (lf 1728691) (lf 139652204838996))) (node (node (lf 927837190414786694) (lf 846776247694688404) (lf 8389369933) (lf 141304359002305)) (node (lf 14563844233) (lf 1135012671898730668) (lf 486445941139456036) (lf 3326271)) (node (lf 810742502202318980) (lf 126457663250566) (lf 69826438291503) (lf 125355600674856)) (node (lf 15906218149) (lf 51132995510293) (lf 17114783975) (lf 136354877866086)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 13946306041455445753914)) (node (lf 12013756563) (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 3219847)) (node (lf 6241296397) (lf 17114341567) (lf 495453140528185382) (lf 3342673)) (node (lf 127005875364007) (lf 14832738501) (lf 15638077617) (lf 125356540198966))) (node (node (lf 4764917767) (lf 11879686313) (lf 1117015867454570708) (lf 139104127525053)) (node (lf 14295670933) (lf 12550824091) (lf 17114587343) (lf 3326231)) (node (lf 1297089473536073744) (lf 35738154827808) (lf 13282196222757368004648) (lf 3285391)) (node (lf 468400752277356552) (lf 16040714439) (lf 2007267) (lf 1835104))) (node (node (lf 9731907717) (lf 12148170899) (lf 6510321755) (lf 141304358756543)) (node (lf 14429642899) (lf 4094074925) (lf 6913040483) (lf 3260715)) (node (lf 55528894275589) (lf 125908377182341) (lf 1639378441399271468) (lf 125353990062096)) (node (lf 3288703013) (lf 5839167571) (lf 16712114389) (lf 136353804124246))) (node (node (lf 1771031555610981269512) (lf 9002857884217955877012) (lf 123709890928845) (lf 17249067201)) (node (lf 118757323341960) (lf 69823350956091) (lf 130307766132901) (lf 3227973)) (node (lf 30239724216359) (lf 181425459019852) (lf 16040911055) (lf 100067638165556)) (node (lf 3288719399) (lf 50583239688212) (lf 16577781943) (lf 139654620758136)))) (node (node (node (lf 9463472261) (lf 35737416622097) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 3556941843) (lf 4228341811) (lf 123710025162959) (lf 3293443)) (node (lf 14966841499) (lf 12819292335) (lf 131407143297191) (lf 3318163)) (node (lf 1035927981531652230) (lf 5436465223) (lf 1153052362329948336) (lf 139650191573046))) (node (node (lf 13355786375) (lf 12953460905) (lf 6376087635) (lf 9445872513899808129212)) (node (lf 47832446984199) (lf 35738222026805) (lf 53332689952801) (lf 3195173)) (node (lf 12953329809) (lf 1153027620231151792) (lf 16712016103) (lf 3162491)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 2023651) (lf 2064508))) (node (node (lf 112161729912964) (lf 837769598330101906) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 14429905047) (lf 106115557187765) (lf 1876069) (lf 3211569)) (node (lf 125905692598437) (lf 56630687948871) (lf 16980484301) (lf 139647641436176)) (node (lf 7315234853) (lf 5839151123) (lf 16980549813) (lf 126458870415456))) (node (node (lf 7674638256168252850316) (lf 34638307680279) (lf 1008927827197329612) (lf 141304224751809)) (node (lf 1270064576834265106) (lf 69823216705591) (lf 8707908163813707907236) (lf 3211591)) (node (lf 56628540153895) (lf 14631420108) (lf 16040714415) (lf 117659824472116)) (node (lf 7449468967) (lf 9003002018649834406036) (lf 9445854497302812360920) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fee1af84890815 0xa3614685c30529 0x9be13785bb04f1 0x193a14ac2530521) (w 0xf5c20647fd8c1a 0x20062d383f08fff 0xc540e948038c56 0x169c327430b8616)) (q (w 0x190c2da863e900b 0x13fc2db85048c7f 0xc040bb828489ff 0x1af436a81590396) (w 0x1a4434c86930d36 0x8540374505800e 0x170c2e685228c87 0x17042e3865c900f))) (q (q (w 0x1564015835a9013 0x186c31c83fb07fe 0xa1a405c3e30bba 0x16bc206480d8b52) (w 0x10142dc83fc901f 0x1016123828687fb 0x20462ee86190c71 0x106a409c3d707e5)) (q (w 0x3a40ac0cf0be2 0xdba40bc0ad0166 0x206620c841b0bea 0x206e06280cb001d) (w 0x106620c85c1083d 0x1e0a20fc5b304e5 0x18e240ec7890ab2 0x5043d7481f8b7a)))) (q (q (q (w 0x4f407c48218fc6 0xc2418981d29047 0xc4e09d80f88613 0x1eca412c4d70a21) (w 0x20a63de88278866 0x20ae3de84350f6d 0x20b630c866f0c79 0x102a417c0b707fd)) (q (w 0x179c3e0483187ae 0x181a41ac6031067 0x2042304c6090b66 0x1dd43b9876f0ab2) (w 0x1d1438547698ed2 0x20de18b81208edf 0x20b241cc6190c79 0x74a41dc2e70bbe))) (q (q (w 0x10c43d9483d864a 0x10ac3da483f8f6e 0xc4c3d348418f6e 0xa32421c0f9027a) (w 0xc8c14848458646 0xa9407f48478be6 0x17e414840ff8886 0x110e2e98602854b)) (q (w 0x192a424c4a30835 0x4ec41b484b8b4e 0x213630c863a906f 0x74a417c5e5105d) (w 0xbec327484f82ba 0x20e6336883890a3 0x302429c52f0fb9 0x1abc06148558d5e))))) (q (q (q (q (w 0x216611a81d290af 0x9a242dc23f068d 0x2dc3bd485d848e 0x1f2a430c7b310bf) (w 0x18fa431c787016e 0x1a8435a48658ab2 0x16ec2e4863a8d43 0x174c2ee87ca8d6b)) (q (w 0x1b6438f870e90cf 0x74a434c1cb06ee 0x21ae17082e90afa 0x1ef43da85eb0c05) (w 0x21be2f6860290db 0x1ef4438c5d90ef5 0x2c412b827290e7 0x21de11f833e90eb))) (q (q (w 0x18f243cc57d0b35 0x21f62ef887b85ce 0x21fe09d83170689 0x1b6e0e586a50db5) (w 0xa42440c3e107fd 0x64414648838be6 0x13c2443c30f110b 0x12d440a48898b5a)) (q (w 0x1ac639e86b0902b 0x1ada445c25304e5 0x7940e946b78d4a 0x223e2af863e911b) (w 0x22463de842d0f69 0x1802449c31b03a5 0x51c3bc48958cd2 0x8fc0e248978f02)))) (q (q (q (w 0x226e1eb83f49133 0x193a44ec4a30831 0x173c149489f8c26 0x186c22748a18b82) (w 0x229609d80f09147 0xa4a453c47b0995 0x16bc1fa48a98be6 0x1b6636c81ca9157)) (q (w 0xdfa456c5e70c05 0x18e2457c447072e 0x5740e248b18b76 0x8fc1a248b3846a) (w 0x22de402840c916b 0x3a45cc5f90525 0x99a45dc0d1018e 0x22fe12388bd859a))) (q (q (w 0x119c460c2db0c5d 0x231625a87c09187 0x1f6a463c15104d5 0x91c13348c98ce2) (w 0x2336233862e9197 0x3a467c5690b39 0x234e05a88d1815e 0x2326317860d1191)) (q (w 0x18ba46ac6890f49 0x22bc1ff48d788a2 0x18ba457c8d30802 0x22bc20d48d98c1a) (w 0xbec14248af87c2 0x237634487a291b7 0x236246fc62f08c2 0x112425c48e1859e)))))) (q (q (q (q (q (w 0x11260948121076a 0x99a471c5a90c5d 0xbcc14248e58b5e 0x23a6245840a91cf) (w 0x23ae1bb876f0e69 0x19c42ff48ed8ae2 0x236c2d4885091df 0xb3419b48f18916)) (q (w 0x23d630c865c91e7 0x1b5447bc73d0d31 0x188c2e848f9800e 0xb8c17581d291f7) (w 0x1c47b870c91fb 0x740d948f786ee 0x1a5434b885491ff 0x91c1324697800e))) (q (q (w 0x240639e870c90ab 0xa12481c3d711d1 0x5442784905848e 0x1a8e35286a2920f) (w 0x18aa352c09d07ed 0x16ac27649098a9e 0x1834484490b87e2 0xc640f681d2921b)) (q (w 0x94c14a827504e6 0xfc41a484fa921f 0x244e0a881b09223 0x241248ac25903a5) (w 0x2a41f9491785f6 0xa1248dc4631233 0x5d446d491d8b52 0x18ba490c247123f)))) (q (q (q (w 0x12d432e4923859e 0x249e1798904924b 0xdfa494c2bd0685 0x16842cd83af0ac6) (w 0x16840f585989257 0x16d4209865c925b 0x15a2209c6010c12 0x74a2b4c599125a)) (q (w 0x245c3d1492f8c42 0x24ce256841a9263 0x18aa49ac3c10991 0x176430049378c1a) (w 0x183423089229273 0x1a6c34c80069277 0x1a6e2ea84fa8d33 0x24f61058205067d))) (q (q (w 0x200a49fc30f0521 0x13f4280854f0692 0x250e05d828a9283 0xcd24a2c38b0c55) (w 0x245414849478432 0x9c24a5c1971293 0xad42e8494d84a6 0x254612b800e929f)) (q (w 0x1de24a9c18f03a5 0xbcc32649558d12 0x25661a687b892af 0xd6247cc8f90395) (w 0x1a243d8495b8732 0x257e2d4826692bb 0x72a4b0c6710f15 0x16b414246d58daa))))) (q (q (q (q (w 0xfcc2d3862a92c7 0x259e2d4862a92cb 0x74a386c70d06ed 0x5844a8496985be) (w 0x18ba4a8c27904e6 0x25b61f8896b8b4e 0x25be338867b0ff1 0x9ca4b8c55909f9)) (q (w 0x25c12f497383da 0x15962b284fc812f 0x1a4bac5a90c9d 0x204a348c6930d22) (w 0x118c262469388c6 0x25e605d841092ef 0x197a4bdc4830989 0xf5c207497d8c32))) (q (q (w 0x2606123828892ff 0x233a4c1c3570a01 0x9bc12b800f02da 0x1312467c5d904e6) (w 0x19c43e789858916 0x26264718266930f 0x11224c5c24504cd 0x1834461498d861e)) (q (w 0x26461228290931f 0xfaa4c9c31d0ccd 0x2a434949958132 0x1f6448187f8932f) (w 0x17f42e9865d0f9a 0x174c3df45fd8b6a 0x146c2f4842d0c0a 0xd74481896e9333)))) (q (q (q (w 0x25be33d89990fb2 0x25be4b7867b0f99 0x10b41b683b50bf9 0x17a44b786070c02) (w 0x147c28d804906ba 0x10cc2eb86048bfb 0x2666216860492df 0x146c2f4896f0bf9)) (q (w 0x266e1da836c8bfb 0x10b4304499d8cba 0x268605d8288933f 0x268e16d80a904cd) (w 0xb6c46f49a5848e 0x2741f948df8bae 0x26a6230862e934f 0x233646f82cf1199))) (q (q (w 0x16a430689a30f9d 0x23362fe85d7119a 0x23062fe84611181 0x25c31189950ba1) (w 0x25e22481230566 0x11262fe860d1181 0x4b4099898d0f45 0xdb41dc8467098a)) (q (w 0x17a44b78605085a 0x17f425d851b0092 0x4ec49848c1919a 0xdb41be83b9012e) (w 0x25bc3028791085a 0x98425d804902ea 0x1244cc836c812f 0x17a44608097076a))))))) (q (q (q (q (q (q (w 0x2334312851d0a36 0x106a04bc4490bfa 0xd9c45748c187c2 0x146c2f4896e915f) (w 0x237c4cc87c291bf 0x17a422480970916 0x23ea04bc8cd0a36 0xadc2e8444984be)) (q (w 0xac44a742b78572 0xfac22482b7024e 0xdf41dc80cd018a 0x181421680e906da) (w 0x146c02485e911be 0x9842fe86250a3a 0x266a074c097119a 0x3a402482b1882a))) (q (q (w 0x89c19b4097812e 0x1f3c4cb87da81d3 0x25c4b78605085a 0x25e28d85e9119a) (w 0xae61bb876f0e31 0x18844c94415892e 0x1476106806e8893 0x25a3b7c5a70815)) (q (w 0x176430240978ce2 0x237e09984c4919b 0x16e406788190906 0x10b423080490c0a) (w 0x206621688cd12aa 0x1df42eb80cf115d 0x10b41b388cd1032 0x17f428d80490bd2)))) (q (q (q (w 0x240c4b04819812e 0x146c4b7877d06ba 0x25c40c877f0bd2 0xf5c474895c812f) (w 0xb944b4477d86ba 0x20643be88d48eff 0x22be0f682ee8efb 0x25bc46e86710ef9)) (q (w 0x261a3bec5e90a36 0x1df42fe84670266 0x146c4b788190f86 0x814467477d8bd2) (w 0x94c007819b02ce 0x2544137827304ae 0x153c31948cf8bb2 0x232623088c891ab))) (q (q (w 0x19c446489030f81 0xebc46782bd0efa 0x25c40b836d06f2 0x146c024835d1032) (w 0x25e2fe86250a3e 0x15a23bec1310989 0x10b41b68379075e 0x17a430086070baa)) (q (w 0x189428f851b0092 0x182204bc0970bfa 0x181e3f285fd886a 0x180420985b51339) (w 0x9aa209c0490c0e 0x17a420946078292 0x104e04b851f0a36 0x233240cc39909f9))))) (q (q (q (q (w 0xd241fe48c9886a 0x23761d784cc919f 0x104c04b86870fc9 0x24c61f0840091f7) (w 0x104e209867111f5 0x18ba47dc0cd0521 0x254616d894f88da 0x255613485ad09dd)) (q (w 0x166a4aec46d1025 0x18121cac5a1072a 0x1dfa4b0c5d7084a 0x25a61a28341045e) (w 0x170c31d84f704e1 0x176430486030b7a 0x261e2a2860089ef 0x18ec2e481e504e1))) (q (q (w 0x8c41a241eb83d6 0x264e23683f2931b 0x17a429d84db0a4d 0xf9c24c8416932b) (w 0x3641f4841c9333 0x14642d1499b8bf2 0x1284330499d8b3e 0x19824d1c5f90622)) (q (w 0x8ec0e949ab8952 0x26be11d8346935b 0x253a37ac7450de9 0x5c4138494f8c1a) (w 0xa4a4d8c1cf04aa 0x21a24d9c0470092 0x14524dac56d0ade 0x14fc30449b78b56)))) (q (q (q (w 0x3ec01182749373 0x1a1c30449bb8166 0x26fe118877e937b 0x18ea4d7c2e5135d) (w 0x8ec18449c18a9e 0x134a4e1c341068e 0x128c26949c58792 0xf2424f84d2938f)) (q (w 0x814068819c9393 0x14aa4e5c28f0522 0xa3a4e6c56b06ba 0x1466188865f0a32) (w 0x273e07c802101e9 0x18124e8c0b507fd 0x1a1c4dc49d38baa 0x9cc15488ae93ab))) (q (q (w 0x10d44ea48af84ea 0xc24102834493af 0xc224ecc2e50efe 0x8e61a083470472) (w 0xc241178065042d 0x8e4172877f13b2 0x18f42e4827280cb 0xfc41fa8451013a)) (q (w 0xc1c18689ac842f 0x103a117c341068e 0xc4414749ad936e 0x8c13749b78be6) (w 0x19e44d149d98042 0x276e29987ba9347 0x22324eec5590c75 0xfc293488d840e)))))) (q (q (q (q (q (w 0x9e412a888c93bf 0x100213cc34704e6 0x171432f49e1816e 0x2636185898c93c7) (w 0x27962db85cd04e1 0x9d24f3c5750cb9 0x27824f4c5b70b9a 0x1a4f5c5e507c2)) (q (w 0x84c2cf46a38d46 0xa4a4f6c231068a 0xc343bf49ef8332 0x224a4f8c347068a) (w 0x74417748938642 0x178c0b6827493e7 0x27de2b5865e93eb 0x94c14a820b0525))) (q (q (w 0x16f430e81d313f3 0x27f626b851293f7 0x9d24ffc5f70529 0x814146497392e6) (w 0x280e44982949403 0x243a502c4d70a29 0x17cc501490f93f2 0xc442f982949407)) (q (w 0x2826497865e940f 0x504505c3090689 0x283e24184ce941b 0x284617482e103a5) (w 0xbc2509c0a91325 0x25f250ac1cd03a2 0x197a104ca110412 0x136c2904a178b92)))) (q (q (q (w 0xc3450083449433 0x286e01284009403 0x17042d980b501f6 0x287e187828c943b) (w 0x1932507c451141d 0xb543ce4a218c1a 0x19842be892e9447 0xb543f84a258cca)) (q (w 0x28a616a87be944f 0x1bde1bb89010ded 0x334423490186a2 0x20f45124a2b84a6) (w 0x28b62f785750892 0x27c64f889bf045d 0x18e4517c5c50a05 0x74c18e86609463))) (q (q (w 0x9e41a04a33925e 0x16f4332427985ce 0xefc32146638cc6 0x1476020851c8c87) (w 0x24e2332c5d91299 0x17ac4b04a358bda 0x27ae21389ea92c3 0x221a20fc5c3083d)) (q (w 0x176c2b240db81b6 0x221e2f688fa8acb 0x278247dc5e11305 0x176c51849838bca) (w 0x7ae17581ea93c3 0x8e24a5c5f71295 0xcec1044239827e 0xcee2f985188413))))) (q (q (q (q (w 0x85a032c13f00c9 0x1a7c00342178bbe 0x1a5634a80068a33 0x72a003c69d000d) (w 0x1b4c0e5469d8da2 0x72e36b81ca8d3f 0x942368c6e104a1 0x1b9412846d38dc6)) (q (w 0x1b5e384837684a3 0xdda370c70b06ed 0x1c441bb46e38e1e 0x1b9639384d886ef) (w 0x1362384c72b09b1 0x1ca426c470b8e4a 0x136639184d88e1f 0x185a388c7490c2d))) (q (q (w 0x1d1c30b47238e86 0x185e39f86168e4b 0x1bf2363c7410d8d 0x1d0434e46fd8e82) (w 0x1b5e3a086d68d3b 0x185a26cc74109b1 0x1d1435f46178e82 0x1a563a286948d7f)) (q (w 0x1b8234fc7450d3d 0x1d1438546e18e8a 0x1c8e3a287228e17 0x1b2a360c73d0d81) (w 0x1cf438046cb8e7a 0x1b4639e86d08e03 0x1c0a372c73d0dc9 0x1cdc00347038e6e)))) (q (q (q (w 0x72e39b81ca800f 0x1c1237cc71f0df1 0x1c7c38a47058e3e 0x1c7638f871c8e2b) (w 0x1b8a28cc71f0a31 0x1bc437746e38e3e 0x1b1637886c48ddf 0x1aa2367c6f10d9d)) (q (w 0x1bc412846a98de2 0x7ae2ef81ea84a3 0x202a378c94b0519 0xce4104471f86f6) (w 0xce60a889548413 0x1c9e319854f0a05 0xff420084510b96 0x222413247298bc2))) (q (q (w 0x14d43dc472b82a2 0x92c12488f88e6f 0x1cf61358267029e 0x9d44b9802302e1) (w 0x1d062fb85268e7f 0xf3c2cc47438326 0x7cc31e47458ab6 0x7040f281728e8f)) (q (w 0x202e44988828e93 0x1504444c5750b35 0x94c0b082749297 0xf2426549558bbe) (w 0xd1251bc4a51463 0x8265088209062a 0x100a51cc30d0689 0x8241a04a3b8692)))))))) (q (q (q (q (q (q (q (w 0x28f601482708413 0x74c4d8c9b104aa 0xd1c1a081eb040e 0x16943154a3f84f2) (w 0xf6447b4a4189de 0x120c2104a4387b6 0x5ec0c088f8948b 0x292630c8660948f)) (q (w 0x28fe17385df147d 0x9cc01481ef02e1 0x18fc31e85c904e2 0x9544d882729497) (w 0x2936179833c9363 0x227a527c17f0a25 0x5fc4fe489f890e 0xfa406b809a94a3))) (q (q (w 0x29561c583f694a7 0x24fa52bc24f050d 0x24fe2fc825301be 0xfc252cc4e30b61) (w 0x121c2624a5b88a6 0x292252fc45314bb 0x298e2f88a61896a 0x1e7a532c5f11491)) (q (w 0x1312533c30f062e 0x12ac1bf4a6988a2 0x29b630e863c94d7 0x19bc25a831714c9) (w 0x297622b8a5c94df 0x1452538c1e502e1 0xe6c31e4a7382fe 0x12cc256837e94eb)))) (q (q (q (w 0x29e60be828894ef 0xcf253dc45107e5 0x72c3754a7d861e 0x29fe14c81cb860a) (w 0x16c2540c09d07fd 0x12cc20c4a83849a 0x2a1e308862e950b 0x17c43334a898592)) (q (w 0x35c06e800e9517 0x7e40fd864c951b 0x7e40fd8650951f 0x2a4e337884c9523) (w 0x76c36b872f0aad 0x7dc48e8a8e952b 0x1a7436e491d83f2 0x6c27a46dd8452))) (q (q (w 0xf1c36b8712952f 0x1c4e17f82848daf 0x1c4a54cc1db0aad 0x1a8c37d4713849a) (w 0x23d254dc01b069e 0xc8c5244a9d8cd6 0x2992550c66b153f 0xb945124aa38cd6)) (q (w 0x2a9633b8311067e 0xa2a553c5ad0a29 0x16c2554c1f903ee 0x7e41424aab8536) (w 0x2abe26b85b0955b 0x242a558c1d90c65 0x2a1a559c5510696 0xdc28a4ab58586))))) (q (q (q (q (w 0x7ec0fb89fc956f 0x198c2ba87f09573 0x2af617382769577 0x144255fc4d709dd) (w 0x222a560c3a50756 0x2ada561c5df05ce 0x12d43304ab7806a 0x1e3430c83230be2)) (q (w 0xd3a562c7af0f62 0x12d43fc434f8706 0x2b261518304958f 0x2a5a565c5750b41) (w 0x23f413b4a9782a6 0xb9c4a64acd8bbe 0xe3c27a4acf8bbe 0x37c14b4ad18712))) (q (q (w 0x172431e4ad38bf2 0x1b6c3994ad584ee 0x18543274ad79532 0x1ec256dc2f715b3) (w 0x1fe256ec66b0d06 0x2b7656e87af0cee 0x2b5256fc38f09d9 0x15d43314ad58bbe)) (q (w 0x2b8e26b8ab695c3 0x2982572c2bd0665 0x192a530c5f10cd6 0x2b9e24684c70746) (w 0x3a574c2f70665 0x15840b84aeb805a 0x2bbe00c81b295db 0x2ac2578c38b06ed)))) (q (q (q (w 0x15d43334ab183b6 0x1864335863c95e7 0xa5257bc5df15eb 0xbcc3274af98bf2) (w 0x13d60a484f495f7 0x242e1c183871215 0x1d7a57ec23d0b3d 0x18543264aff8482)) (q (w 0x2c0e2bd88f49603 0x177c17585611099 0x2bf62b58afc960b 0x2c1e1c183871005) (w 0x18ba584c73b0ae1 0xb0c5744b0b8c1e 0x86c11086d895d3 0x2c3e17e8334961b))) (q (q (w 0x2c462bc81970a45 0x2892589c66b1609 0x17cc1888aa50476 0x15443194aa58cee) (w 0x2c144498660962b 0xcca58bc6190cd6 0x2b6c4344b198582 0x42e08584449637)) (q (w 0x190258ec3d907e1 0x29dc20c4b1f8c3a 0xc2c5124b21951a 0xc2c5044b238cee) (w 0x282633b823b0462 0x18aa592c7390ae1 0xe9c28a4b27870e 0x5fc26b853114a2)))))) (q (q (q (q (q (w 0x10041cb835a9653 0x2c0588b2b87fe 0x2c646c87c08017 0x28ca596c61d0c75) (w 0x2c1453288f50426 0x2cbe17d87fc960b 0x74c47e85610c75 0x2cce23384c49663)) (q (w 0x2cd632e85c50a41 0x18ba59bc3251449 0x236a59cc46705aa 0xf6452d4b3b8b52) (w 0x2cf625a87ce94b7 0x2cfe1f0842507fd 0x211a5a0c4610989 0x19a44264b4381be))) (q (q (w 0x25a4109877e968b 0x19609f823900ca 0x74a09fc3c50991 0x1e7211cc23b0462) (w 0x1943a743c588c2 0x25a616a833280cb 0x66a5a3c60f0c55 0x2d262938521041e)) (q (w 0x2d1251eca3d04e5 0x250c20c4a7594ea 0x270615e89c09287 0x192a5a5c3e9001d) (w 0x94c5a14b4d8c1a 0x15a62bd85689687 0x20425a7c57d0cbd 0x197a5a8c55f08fa)))) (q (q (q (w 0x23ba5a9c57d064a 0xfe413b48ef8bce 0x28f4576827087f3 0x2bb62de85c30c76) (w 0xfc25aac2d3066d 0x2b042634b5789ce 0xd4437c87309583 0x78400d8b598aaa)) (q (w 0x139c58e4b5b87e6 0x15441a5880296bb 0x6fe0cf81be96bf 0x2d8617c81830509) (w 0x14420c2c1850511 0x2b04288c3a3073e 0x2d8e25584169583 0x144a06bc0d7001d))) (q (q (w 0x182c2d286670ad6 0x104c2914b658c5e 0x104e2f386450a42 0xdba5b3c2cf0c59) (w 0x11c41bf4b69876e 0xac25b6c47716d7 0x10b430142b1808e 0x1cbc2aa4b6f8bd6)) (q (w 0x7c02f4b718d3a 0x25da00fc07f0102 0x8440374b738266 0x110a108c1250246) (w 0x19cc45644438cfa 0x9c1ce805e8ce7 0x9e03e808103d2 0x25f202fc5df04f1))))) (q (q (q (q (w 0x1a0431c407d8be6 0x10d42f684428103 0x176c2ac863883d3 0x2804508834084f3) (w 0x8221cec0cd061e 0x27ba104c3110be6 0x15d450448ad8bee 0xfc1b749ef8bde)) (q (w 0x106c20e849f1413 0x10ac067884896eb 0x277e01e89de9093 0x23ea5bbc55b09fd) (w 0xf407b4b798046 0x19ec3014b7b8526 0x2dfe06a841a96fb 0x284419f858d1525))) (q (q (w 0x8225c0c97d0afa 0x1a0c1ce42098cde 0x2e0e02b80fa873b 0x2e162e9867f0c05) (w 0x18225c3c053001d 0x174c5be4b898ce2 0x354450841c96fb 0x106c1da836e9143)) (q (w 0xfa45c6c41d1717 0x32c02b800e971f 0x32c07c4b91818a 0x18225c9c0530272) (w 0x17ac5be4b958a8a 0x26bc1858340972f 0xb427c81709733 0x2e762a2896e9737)))) (q (q (q (w 0x2e7e07a803b01f5 0x2e8634886f306a1 0x6725d1c6430ccd 0xd925d2c20d0bee) (w 0x1bc0944ba7874e 0x2e8e2e48ba280df 0x13f25d4c5e504e5 0x18025d5c55d02d2)) (q (w 0x14fc3004bad8bd2 0x161c32e4baf8bd2 0x148404b85228b0f 0x2ec618f8886812f) (w 0x261a5d9c4db09f9 0x136c34d4bb58ce2 0xf8420e469b8a76 0x2ee633d8986976f))) (q (q (w 0x65c2c18a17136d 0x285e022819c936f 0x2ed62f385d51769 0x17a429d84db012d) (w 0x17a429d86009777 0x261e2ea8986977b 0x17542ac881f1771 0x2e6e4b98b9a977f)) (q (w 0x13125e0c0e1176d 0xcda5e1c455090a 0xfca5e2c2d31562 0x174221fc43b087e) (w 0x27425e3c5d509b6 0x5fc1444bc98bae 0x2f3616a894e9797 0x9bc139825715d5))))))) (q (q (q (q (q (q (w 0x2f4634384ca979f 0x23625e9c13d099d 0x122c5b94bd585aa 0x2f662be866297af) (w 0x85633182150251 0x13425edc431105d 0x2bca5eec68107a6 0x1b40944af38bde)) (q (w 0x2f7e0b1826e80db 0x2a0a4f3c5ef13cd 0x109c40a4be1853a 0x91c2d8481587c2) (w 0x237624f88dc97c7 0x198a5f2c3c906fd 0x2fa62bd8be7894a 0x91c5f5c0a91179))) (q (q (w 0x2fbe1d9812897db 0x10724eec5db13b9 0x8fc43f4bf18bea 0x3d25fac67717e7) (w 0x129c0364bf78276 0x15ec25b866280db 0x2fee30c8b5297f3 0xd025fec2fb0661)) (q (w 0xed420e4bff8276 0x109420d4c018836 0x16c0784c038bd6 0xbec1994c058272) (w 0xffc1cb8400980f 0x302e2ec82729813 0x1a2e21a868b0c11 0x30362f4853f0bfd)))) (q (q (q (w 0x106a607c47707f9 0x1062608c417008e 0x17fa1b4c0dd06d2 0x19ec2e985eb085a) (w 0xf842128c109827 0x1a1c2ff4c158bd6 0x13522ffc5eb0852 0x15d42094c17879e)) (q (w 0x14fc30085b70827 0x23c60bf88f09833 0x1ca260dc48b165d 0x9941338149013a) (w 0x187422681048e53 0x307e184833c983b 0x2f62610c2db04cd 0x4b42624c2385e6))) (q (q (w 0x171c6084c2588a2 0x32c0784c278b7a 0x30861238c209853 0x2192615c23f0b45) (w 0x216a616c68505ce 0xfa404d4c2f85ce 0x30c606480ad04ae 0x2cb2619c4a10995)) (q (w 0x129c2694b2d8ab2 0x30de103859e986b 0x21ea451c4991145 0xbec143487b8d0a) (w 0x30ee1f38c109873 0x49261ec5430c09 0x19ac5fd4c3f85e6 0x2c163358b0497f7))))) (q (q (q (q (w 0x1532620c09d1195 0x4cc199454d8342 0x311623083f09887 0x220605b84271101) (w 0x24ca5dcc5d51771 0xbcc14b493387ce 0x31261f3841a988f 0x13fa5bdc0d116f5)) (q (w 0x1a044324c4b8aba 0x313e2fc8296989b 0x18642ac866b0c71 0x19a43014c518bb6) (w 0xc441464c538ba6 0x315e0c9829298ab 0x316605b85e504e9 0x3da62dc13d01e9))) (q (q (w 0x228262ec0250056 0x22862fc803d007e 0x230262fc5ed12dd 0x17b45ce48c18bf2) (w 0x2a862f98aa0973b 0x318612985e304e9 0x178c0b180ad04e9 0x2c0e2528b0298c7)) (q (w 0xcca632c2a30661 0x58c6304c678546 0xde41e4856898d3 0xdac5a545698cea) (w 0x2d2e2fa84190836 0x17e42a2842d13a5 0x58c12a827093a7 0x8ae115885898d7)))) (q (q (q (w 0x21660c7822d0385 0x1482636c5f7051d 0x10ec1bb4c6f8bde 0xc044344c71871e) (w 0xb40b74c7385fe 0x28c05586a298eb 0x31e6230896c98ef 0x228e23983e71145)) (q (w 0x1f263dc2b30209 0xaa40e9407d9126 0x31f631e863903e6 0x147463fc0cd0519) (w 0x17c41f38b629903 0x320e63d812296c7 0x3d2642c2d90c5d 0x7434b4c87886e))) (q (q (w 0x99c13582470496 0x10ac20c4c8987de 0x29e40ac4c8b81aa 0x1b5428c86c1017e) (w 0x77c3194c8d8db2 0x103a647c2d904ca 0x324605f82890072 0x22da649c39f06c9)) (q (w 0x1ffa45bc2fb0916 0xf5c2d84c958916 0x326605989f4992f 0x19ca64dc2f30665) (w 0x114446c4673886a 0x327e0998b32993b 0xd3a650c4a11915 0x37c149434f8dee)))))) (q (q (q (q (q (w 0x212e425840c8def 0x2132651c8a101f1 0x11e44404ca58abe 0x173c13a4ca78bbe) (w 0x15d42f7897c9953 0x2dbe2ec8b6e9957 0x152c656c6710c01 0x32c62e38420995f)) (q (w 0x51c1a24cb38cce 0x25bc2e18c58996b 0x1834245864a996f 0x32ee2f786609973) (w 0x4f406789cf1695 0x307e09d8c1e997b 0x1dfa65fc12d12f5 0x26365cc89af131a))) (q (q (w 0xdb25ccc3111169 0x330e2918cc1876e 0x3316068805501e1 0x331e2f4853f12dd) (w 0x321a664c46107e5 0x17b43004ccb8176 0x333e2198608999b 0x1352467c09d119d)) (q (w 0x169c4744cd18762 0x131a669cae7073e 0x19c460c4cd58782 0x104e29f84129833) (w 0xd62549c55f1525 0xf3c2d14cd7805a 0xf4c2694cd98abe 0xaf41a34cdb828a)))) (q (q (q (w 0x2d162e98b4499bb 0x300a59fc5d7167d 0x19ac6554c0387c2 0x314e2f38c529957) (w 0x3062440c5e51101 0x19d451b4c198bde 0x28162978a04946f 0x2b8a66fc52f13f9)) (q (w 0x17a404b4ae38a5e 0x2cb62ed8b2c812f 0x2f025e3c5e9178d 0x19ec5df4bc18bf2) (w 0x21ee2ef887a977f 0x31aa42cc54110b1 0x11d438f4c6b8bc6 0x33862978abe8e3f))) (q (q (w 0x2d7a005c5e50015 0x186453a4b5f88d2 0x2c5e2f98b1694eb 0x292a576c5b315d9) (w 0x19dc4c64a4b8bbe 0x26de2fb89b6931b 0x2942598c5df1661 0x19bc5c04a518a62)) (q (w 0x14942df85289703 0x14a612b8c628a4b 0x29d2005c3e50015 0x11a45594a758cd2) (w 0x242e1c2890a9567 0x2c1a190c321136d 0x17c458249b788d2 0x14cc29a87e6960b))))) (q (q (q (q (w 0x1d5c2978758960f 0x318e0a8885c8eaf 0x338e229845f06ed 0x1d9a483c4d7120d) (w 0x14bc4834ce593b6 0x21455b88f899cf 0x9a413281f90532 0x91c48282890362)) (q (w 0x7641324ce982fe 0x5fc1238ce90362 0x33a4009826899d3 0x5fc29881b3048e) (w 0x16c2674c15109ae 0x55c1344ceb8e12 0x33be33688f499db 0x170c39f813d01f5))) (q (q (w 0x33ce38a873099e3 0x316267ac3990c7d 0x17042e189831736 0x2e6e21980b70c06) (w 0x13f467bc39719ad 0x2efe2ac8bbf09f6 0x2a7a666c54b1999 0xa6c1424a9f8be6)) (q (w 0x258c2894cf98532 0x33ee0fd81f912c7 0x302401684f906b5 0x33f602a800e89f3) (w 0x32ee30c866f1975 0x33fe30c85f30ba1 0x34062b082eb0c7d 0x336e250842b19b5)))) (q (q (q (w 0x1e243ce8a2b0ff1 0x1540c881c09a07 0x3400480b89a0b 0x1b8438c84949a0f) (w 0x4ae082812a9a13 0x2e841bb845907e1 0x93c1444d0b8d46 0x25141f84d0d817a)) (q (w 0x75c0ad494588d2 0x344635e815a9a1f 0x3d25c1c0b31705 0x3ea689c0c9015a) (w 0x236268ac431028e 0x194c2e84d1788ce 0x160c33346538caa 0x2bee57d833c8cab))) (q (q (w 0x133a68cc23f183d 0x12842104cd199a2 0xc5c4d54d1b8be2 0x3476169862e9357) (w 0xa1c14280350185 0x11402484189a3f 0xec01f84189a43 0x184c247864a9a47)) (q (w 0x2036406864c9a4b 0x21a2693c70706c9 0xdfa694c48f0922 0x2a7a1e5c3d10796) (w 0xe1426243d18cda 0x109c3eb4385898e 0x10b43e14d2b8866 0x34be33d8ccc9a5b))))))))) (q (q (q (q (q (q (q (q (w 0x34c628c86cd030d 0x34ce3cb852f0f31 0x34d636b822510d1 0x34b269bc4c7070a) (w 0xa4a696c5fb1a56 0x16142ce4d39900e 0x34f634886a69a77 0x34fe0ac85190d85)) (q (w 0x1942697c5d31a5d 0x122c3284d418922 0x35161cf88f69a87 0xccc19b82f51619) (w 0xa242d685129a8f 0x17e406c841a9a93 0xe5c67a4d4b87d2 0x35360a8826899eb))) (q (q (w 0x353e0e180230379 0x1352458c5c91161 0x14926a8c1470856 0x348c0794d5392a6) (w 0x3541484d5581a6 0x23026abc5cf0b82 0xdbc20c48c181aa 0x6469f4d599696)) (q (w 0xbb26adc26504ce 0x9926aec1cd03a2 0xdac293415582aa 0x1c320cac5f5032a) (w 0x15c26afc489090a 0x62c48a4d6183f6 0x26226b1c28d1016 0x315a6b2c46d0152)))) (q (q (q (w 0x17b45be4c578bee 0x35a624587fc9acf 0x148a6b5c03f06d9 0x173c4c14d6d8a72) (w 0x2dc5cf8273179e 0x12429049838bca 0x1c041b24d6f8a46 0x5fc1424d718e1a)) (q (w 0x35d60bf81b49ae7 0x23da6b9c2471ae5 0x5fc4894d77817e 0xa3c50b82909af3) (w 0x345605a8d14942f 0x349a6bdc5ef0cbd 0x1b6c5844d278d46 0xa5c1ae89789afb))) (q (q (w 0x35fe015835892f3 0x360627e8c7509f5 0xa526c1c0bd0819 0x4aa6c2c5f7019a) (w 0x361e00680470086 0x3402280410255 0x362605780f48257 0xa126c5c0d501f1)) (q (w 0x10241454d8d92ea 0x13ba6c8ca051b1f 0x3c26c9c1dd03c2 0x174c44a4d95819e) (w 0x19ec30448958bce 0x1640b081c09b2f 0x366e2dd828e9b33 0x291a6bcc5311af1))))) (q (q (q (q (w 0x236a6cec2490496 0x21226cfc17f154e 0x1c1a6d0c3e10bf2 0x1a5442b4da38d46) (w 0x1426d2c24f10af 0x2fc4d64d3d9a7a 0x116431549ad86c2 0x2a9c1424da78c1e)) (q (w 0x33c20c4aa782fe 0x36ae2418d8c9b53 0x282620e8a0901e5 0x36326d6c0a30d2d) (w 0x5fc17d8d9f1b1e 0x36be024836e9b1f 0x18b26d8c14904c9 0x5441324db38c1a))) (q (q (w 0xd6e1ad83fa9b6b 0xdba6dbc3d707e1 0xc3c1a240438086 0x12342b6864a9b73) (w 0x36f652385149b77 0x36fe0a68221036d 0x13c60a9834d09e1 0x37060c083611409)) (q (w 0x370e36a817d0d31 0x3716307843b0c55 0x1b626e3c2f30cc5 0xcca6e4c2fd05ee) (w 0x23ac6b04dcb825e 0x373e571897e9b9b 0x31026e8c3d71289 0x941fe4dd3857a)))) (q (q (q (w 0x375e1d383769bab 0x2d026ecc67910fd 0x89c4794ddb825a 0x4fe232813e9bbb) (w 0x144a6efc0bf0d31 0x992289c1fd0406 0x91c19889050346 0x347c00386b29bc3)) (q (w 0x378e53483fc8d67 0x246a6f2c2d51885 0x24126f3cbeb0b5e 0x6d26f4c2f302ea) (w 0x37ae1b280330072 0x37b619b82d11b91 0x37be0098153036d 0x6da1e8c4a907a1))) (q (q (w 0x43c1984df1803a 0xe942074df3866a 0x368e6d18c929beb 0x2c726fbc66d1491) (w 0x1bec1bb83510876 0xa7c14d83309bf3 0x2b7c1f8429b8da6 0xe9c2b94adf8696)) (q (w 0x33840d189fd140a 0x2ae4399873b1532 0x102c1d38b4c9573 0xd846e74dfb8922) (w 0x37f6649840a9b9f 0x2c026ffc3231955 0x38066e484911ac2 0x11645854e038daa)))))) (q (q (q (q (q (w 0x381e2a9862c9c0b 0x38260bf8d0d11ed 0x20b43f989ff0f3d 0xf443d84e0b94ce) (w 0x382a706c7a70f1a 0x382e2ef8e0d05ce 0xa52707c29f0da5 0x1e743d785f7061e)) (q (w 0x7dc0c44e118fe2 0x3832709c1b3036e 0x2ec7054e158922 0x382e1d28491081e) (w 0x292a70bc0390365 0x32ea70cc2e70d0a 0x7243694cbb862e 0x18443164e1b82b6))) (q (q (w 0x6d40e381889c3b 0x387e7098d0f02b6 0x1e7253ec2e714f9 0xe0c2644e21943e) (w 0x1854287864c9c47 0x343c586832d0366 0x191c1984e258d86 0x14340ad85b103ba)) (q (w 0x38940da81b70536 0xe9428c8d270d86 0xccc2858aaa8537 0x2c346e486151602) (w 0xbec3264aab8442 0xa2c0be8d269c4b 0x103c1d282fb1b1e 0x343c0d94e2787ae)))) (q (q (q (w 0x349c361817f1aea 0x20ec3cf4e298a32 0x343c0da4e2b8f3a 0x80c1824e2d8366) (w 0x38c600b8ba09c5f 0x2c346f6cded0669 0x1e2a71acadb1c67 0x1ddc3c4878107a2)) (q (w 0x38e6166826a9c6f 0x7842ab4e3b82a2 0xe9c4344e3d84d6 0xd7c4344e3f969a) (w 0x390e28c86d29c83 0x12443068dd106ed 0x10f46eb4e45891e 0x14646e4864f0ca2))) (q (q (w 0x1ff41018e3e9baf 0x1bbc1814e3f969a 0x2c92723c20306ee 0x135c592c3650e0a) (w 0xbf434b80890b62 0xdc3278d2510a2 0x10f43d083750816 0x21461a687ff07ae)) (q (w 0x1441988dbf1b91 0x2c3471a812f0226 0x2b6c1bb86e30d52 0x381e1698e069c93) (w 0x94c14885f70f75 0x39360a681b09c97 0xbcc17d8e4b0f1d 0x39241d3835f1a82))))) (q (q (q (q (w 0xdc1c480bb0f42 0xd343ff83d70816 0x22455783649c93 0xddc38686a30e02) (w 0xdc5a6860d074e 0x2144724877a955f 0x21461eb83f507e6 0x17bc2c1832512f9)) (q (w 0x1e3c1e887c09c93 0x33840d189fc9c97 0x1f924feca950ae6 0x392c727c7951456) (w 0xddc35180bd1a06 0xd3401b83f30712 0x23d2728c3d707ea 0x1eec2f785750952))) (q (q (w 0x394e3df87c10cda 0xfcc22d8e5106be 0xf5c20587ff10a2 0x395e056800e9cab) (w 0x2d4c47e4e598332 0x18642f7866b15ee 0x39543f287e30fbe 0x102c3ff8e5106be)) (q (w 0xfcc428845b08a2 0x1e3a428c77b07ae 0x25744284e519456 0x395670c87be90a3) (w 0x17dc1498a3d1cb1 0x292a72cc2531116 0x39543f182e70d06 0x21444ae877b09be)))) (q (q (q (w 0x21461eb83f308a2 0x34941b2850b0b61 0x14272dc375087a 0xd7c71a8e1f025e) (w 0x1b143548e5b1202 0x1bec37c86c70dfa 0x2e841a880890de6 0x1aa620580370712)) (q (w 0x1aa271ac61904f1 0xdc1c48ba1017a 0xf5c3ff87a10816 0x62472d8e408d53) (w 0x1a7c36486d50da2 0x363c5d386508313 0x2c34382818905f6 0x7dc3d08adb0442))) (q (q (w 0x5c00e81b70366 0xdc1c486a90006 0x6263ff83d70816 0x2e8405e8e4b1a05) (w 0x38dc7278389006e 0xdc1c48ba1017a 0x1c3435880c08d53 0x1a8635080c0974f)) (q (w 0x2e9c1af8e130d9a 0x1c3a5d3c03708b6 0x10f41b285b10e0a 0x394c3db4e4186ea) (w 0x740d98ba702fe 0x1ffc3548003002e 0x6241eb840b0712 0x1aa60ad81b08313))))))) (q (q (q (q (q (q (w 0x38c40bf88ff1741 0xfd44ae818891ff 0x62642883d707e6 0x16c4362850d1c59) (w 0xd44044843d0df6 0xdc1c48ba11202 0x1dfc500879c974f 0x51c346834705ce)) (q (w 0xb9c34188649ca7 0x1dec72987dd0fc6 0x394e00e81b70432 0x1ffc22880bb174e) (w 0x2e9e1eb840b06be 0x10f42d8850b1a49 0x5c71889010112 0xdc1c4835f174e))) (q (q (w 0x2e9e3ff83d70816 0x1bec36386c51c3d 0x2ec72983510de6 0x1b1e01b838908a2) (w 0xb9c3ca8e590fbd 0xc9c708887b0bbe 0x13642d8860b0ef6 0x38c41a880890de6)) (q (w 0x2ec5d386c7002e 0x102c01b838908a2 0x3502044c7ff07ae 0xa047208d71074e) (w 0x2e8400e81b30506 0xdc05e88ff1c62 0xf5c20580890712 0x16f443d40898ffe)))) (q (q (q (w 0x281c14987e50ff2 0x1dda363ce2b04a6 0x1b1e363878b18aa 0x1bee36186f906a1) (w 0x38dc41d8e4b0fc9 0xd1a43dc4511a06 0x1fe247fc2e70d0a 0x2e9e0a388ff1bb2)) (q (w 0x2e9c3f1883b0fc9 0x740db82190ef6 0x21ec05e8e311742 0xdc1c484510112) (w 0x25743ff83d70816 0xf5c1f983f50312 0x1a8c6eb408990a2 0xd7c0bd88688313))) (q (q (w 0x214672686d482f7 0x1b8c6b8873913f9 0xa74632487b8436 0x68c27749fd8e4a) (w 0x93415382850b4a 0xa9e586832d065e 0x1b64198829d0b61 0x5dc141828109ca)) (q (w 0x155c15381b5036e 0x5c6f842a79b7e 0x36fe188829098cb 0xf5c1f984630111) (w 0xc1c18681d28113 0x13d26ebc291061b 0x13d631f8ad50a9e 0x29c22d846b11ed))))) (q (q (q (q (w 0x2bbe0098aee95ab 0x6da6ecc0a70d2d 0x2b526f8c0130032 0x21417d8651074e) (w 0x1ffc1eb840b006e 0x37c43508b0c9c3f 0x1a8634b8037010a 0x3762454c2531151)) (q (w 0x102c01b8dd9810a 0x351a715c7ff07ae 0x29c28c81190222 0xf5c2058037010a) (w 0x2243d08e2b0ffe 0xb9c34182169c63 0x11b43df83d707de 0x85e13080891c62))) (q (q (w 0x102c720c0370d2d 0xbec5868df29c9b 0x146472687a115b6 0x85c1f8801b010a) (w 0x1ffc1eb840b006e 0x1b52729c2610112 0x2a2416e8e598406 0x396e4a78b4d0ffa)) (q (w 0x39363ff83d71c99 0x1e540a3868500bd 0x87436a4e5d9586 0x23fe0a388fe9cbf) (w 0x23fe47f813b190d 0xb9c13982550472 0x101c1f685fb0bbe 0x2ec1308089013a)))) (q (q (q (w 0x3962730ce530ffe 0x2d343fe8a891562 0x396e72d87e29cb3 0xdc34c8e590f7d) (w 0x39663ff83d70816 0x1efc0da82830ff9 0x51c078804d1cb2 0x393472d87ff0176)) (q (w 0xdc34c8e531cc2 0x2141f8840b0036 0x22404e83d70ffe 0x9aa10bc21704c2) (w 0x25d2729c14b0596 0x9a413581b70652 0x36b272cc017003a 0x39640c44dad8156))) (q (q (w 0x6261fa8e530712 0x1b5458682cb17f9 0x1a8272cc6990a32 0x1a8656d8085006e) (w 0xe9c72dc01b1a4d 0x363c70f865107e2 0x1de404286a105f6 0x102c01b82170112)) (q (w 0x9aa350c7ff07ae 0xdda70fc14b03b2 0x194432783a70c26 0x2fac62687a89cc3) (w 0x9a41338151057a 0xfcc2288e4d0496 0x5445d04e6387ae 0xdc05e885d1ccb)))))) (q (q (q (q (q (w 0xfd41c487ff0816 0x2faa733c3d707e6 0x398c3d381890496 0x1ffc20580371cce) (w 0x3132731c3d707e6 0x9ac3d387a9057a 0xc0a7834d0312 0xfcc1fa84511cc6)) (q (w 0x1ffc1eb840b006e 0x245c0bb8e588313 0x102c01b87a115b6 0x28c05587ff07ae) (w 0x1a840c48dad0d42 0x1ffc1eb840b006e 0x85e10b877a8313 0x1a860a88e3d0671))) (q (q (w 0x38f642e814f1ccd 0x51c626822f0f2d 0x544626c2bd0d0a 0x3934125826904ce) (w 0x39661eb83f308a2 0x53c1a68c4d04d5 0xfcc22883f51cb2 0x1e5a626ce3d07ae)) (q (w 0x1ec69e4e59873a 0x1412731c1b700f7 0x3132733c2470296 0x313610b81890152) (w 0x1e54734c13b0739 0x5447334e6b9c7a 0x31340548e6a9ccf 0x38fa0c4c189042e)))) (q (q (q (w 0x99c3df8459058e 0xfd41c4840b0496 0x5ea626c3d707e6 0x1b543658e1308b6) (w 0x9240bdc1f71c3e 0x5c13481b3036e 0x1ffc2058037029e 0xf5c1f983f50712)) (q (w 0x9a40a58c4c8d97 0x36b43658e4d0496 0x1ffc1eb840b006e 0x1b2c0548e3c8d97) (w 0xf1a0c4c189042e 0x1304098839f0706 0x118c4bb871707e2 0xf5c20580370d46))) (q (q (w 0x373210bc7ff010a 0x5fc22f8651074e 0x6cc1f88a5b0506 0x4c00d80191be2) (w 0x1ffc0448e2b042e 0x85e0c483d70816 0x1b2e30a82990c9d 0x114e22f84531ae1)) (q (w 0x6241eb891b042d 0x15d426d8c6e8313 0xf443f642178a72 0xdfa38bc7970fba) (w 0x37361e48c4d879e 0x39926dfc5f31b7d 0x155a70fc389029e 0x2e8419c8d930c52))))) (q (q (q (q (w 0xfd41c486a30e66 0xf5c205803707e6 0x9a42d6826b0ffe 0x6cc0bd81b68673) (w 0x9a41248339002e 0xfcc1fa83891c3e 0x1ffc1eb840b006e 0x185c38785b082f7)) (q (w 0x240437986f906be 0x284c22d82c506a2 0x92c134826702a2 0xfd41c4817b0006) (w 0x2241eb840b07e6 0x17cc14b417b8312 0x11a422c870c8673 0x88e1118e5e8aaf))) (q (q (w 0x88c0fb8d3d0365 0x18c230bc6990daa 0x1e3a314c6110592 0x281e3d0877b140e) (w 0x1a5a03dc07b0369 0x38ac0bd4d93810a 0x6c40bb86d482f7 0xfd41c48ba09c3f)) (q (w 0xa743884e3d87e6 0x53c42e443d887a 0x318c71e4e3f8156 0x182726ce3f07ae) (w 0xe2c3194e5f8402 0x1a642ab8d0b07e2 0x2f40548e4c9ccb 0x12a45164e4d817e)))) (q (q (q (w 0x3c2735c7ed0fce 0x2e841c1807b025a 0x2b540bf804d07e2 0x2ec6938e2900c2) (w 0x1ab404e83d70816 0x1ffc05f80bd0d32 0x26ae2f789aa8d5b 0x1f943c0883b0fc5)) (q (w 0x349c2b98a509cdb 0x16c2737c6a30e76 0x1f8a151c2850546 0x23fe3d3878111fe) (w 0x13ac0bb86290da9 0x39c60db81b5029a 0x1e84738804d1149 0x2f434c809d0176))) (q (q (w 0x11b41f887ff017e 0x4dc08d4e7187ae 0x5fc0e386a89ce7 0xdc41c68d270d5a) (w 0x1b0c1eb840b1742 0x1ffc05f80bd0a32 0x16c40e487108d5b 0x398c387828102b6)) (q (w 0xe7c1d4835f00f6 0x45c22d811115aa 0xf5c20586ad07e2 0x2f428c86c30d46) (w 0x2e8208bc7ff017e 0x38c471483f106e2 0x2f419382271a7a 0x39340448117017e)))))))) (q (q (q (q (q (q (q (w 0x5ec3ff83d70816 0xa8408d43a98312 0x88c1268cf9050a 0x38a40bf8d3d00e6) (w 0x2e841b8838d1a4e 0x26aa039c69907de 0x1e143c486190cf2 0x2b545d3835f0f16)) (q (w 0x23fc03983f10f42 0x17ec08b82190752 0x2f405d840707da 0x3934044809d017e) (w 0x6243ff83d70816 0x183c085411782f6 0x42e23683d71c0a 0x39940bf82dd0d51))) (q (q (w 0x2e8403983711bd6 0x22408b846d07e2 0x1c1c1eb840b1c9a 0x2f428c86c30d46) (w 0x45e0bd87ff017e 0xa0c17c82f510a1 0x26fc43f42839be6 0x6dc0a487c104de)) (q (w 0x1e84452877b009a 0x27405d828315ba 0x393404481170d32 0x1ffc05e80bf0312) (w 0x41c15342a182f6 0x34f417a82c10666 0x1ccc28c8227161a 0x2e9c3bd41078d46)))) (q (q (q (w 0x41c153c8ff0f42 0x101c1f685fb0696 0x22408b809d0176 0x2fc1eb81891c9a) (w 0x8640bd87ff017a 0x351c15341078542 0x41c1f881190222 0xfb42fd82a10432)) (q (w 0x146404e80bb080e 0xf5c0c48e4d0112 0x5ec3ff80bd017e 0x1a641418e70820f) (w 0xa0e3ff80bd017e 0x13ac150c9670509 0x1b7430b817703f2 0xa0c5588223161a))) (q (q (w 0x41c23683f11512 0x2f434c8519022e 0xf5c7268089017e 0x224053817b0ffe) (w 0x41e0bd87ff1c9a 0x45e3d78e350f51 0xdfa0bdce590f51 0x265c0834283896e)) (q (w 0x1e0c6288788854f 0x118c08343a98f16 0xdc00d8d928d53 0x21f408b87b08d5b) (w 0x34f208bcadd0752 0xe0c71484c30262 0xdc3568ba106e2 0x2141f8840b0036))))) (q (q (q (q (w 0x22408383d70ffe 0x1a821d4c6a9054e 0xd3412586a30e66 0x1de456687ae8987) (w 0x1c1c64984c08d43 0xfc41a680370d46 0x224042840b0d52 0xf5c08383a9054e)) (q (w 0x284454946ad8ffe 0x198c1de85b306fe 0x1e2418b883712fa 0x20de3bf826e877b) (w 0x3f441b83bd0f15 0x9142d486a1088a 0x6c40fa82850292 0x39bc21c856b0406))) (q (q (w 0x2ae47048a5102fe 0x2b7472086ad0ff6 0x237c05d809d0312 0xd34351834b020e) (w 0xdc1d486a907e2 0x1ffc04283d70816 0x351207ec2a70112 0xfc4260834d0216)) (q (w 0xdc07e846116be 0xf5c3ff80850816 0xa9c04483a9020e 0x3f61248b0c8113) (w 0x41e6288aa10f2d 0x15d419c80410339 0x198433185c90afa 0x181c4f0410b8be6)))) (q (q (q (w 0x6262ac8865057a 0x120c3358a9f0f1d 0xc8c0858128854f 0xa9c3df410b819a) (w 0x1e52153c7c10112 0xcc70b4339953e 0xd401881b28753 0xcc21d4c3a9081e)) (q (w 0x37241668beb01fa 0xfd472983890dc6 0x123c24880a907e6 0x3f61eb82a70112) (w 0x5ec3ee81470f51 0x41c3f6417b8312 0x4ec08541078312 0x41c3fc87af0f3a))) (q (q (w 0xfcc1fa84510692 0x2a456e848307ae 0x1a0434187a6820f 0x4a20bdc17b054f) (w 0x3341e983c91902 0x208434684d1061e 0x5ec3d7879d0fc6 0xfcc1fa84510692)) (q (w 0xf5c083848b0152 0x2b4426141078906 0x5441f983f504d2 0x41c0a883a90152) (w 0x3f61eb808901fa 0x1f92083c3390fc9 0x19b43d3417b8d0a 0x5ec3d843398cde)))))) (q (q (q (q (q (w 0xb5c135417b8672 0x2f404543398296 0x38fc0868e3d0117 0xfcc12382671922) (w 0x5fc69343bd87ae 0x191c67544c38512 0x181e144828702fe 0x35ea261c4090985)) (q (w 0x2a41de46a18aea 0x2a442e43bd81fa 0xef4356c1510d53 0xe2c2aa40fd81fa) (w 0x35b23fdc633077b 0x20de2f784db0aea 0x21462f983110cc1 0x3f61eb8a1301f9))) (q (q (w 0x386a452c17f0a2d 0x2b3c3c048ff8d86 0x25f63f187950f4e 0x1e7a4cbc3891a11) (w 0x38d4680827913f6 0x19ac34087e49357 0x340c05d87171356 0x265c1d2840f1c6e)) (q (w 0x1a043c0471788a2 0x89c0978dec932f 0x2a4e1c489009357 0x2c342878dc91601) (w 0x6dc0d9840f0442 0x7400b80c11c26 0x1abc54986cd0006 0x12441eb86e30dc2)))) (q (q (q (w 0x3f438b83890112 0xfcc1fa8089087e 0x1bec71640c187ae 0xe942078031006a) (w 0x448086af8002 0x22c42de82908e2f 0x176c040830f019a 0x1ddc40e8779132e)) (q (w 0x1e324cbc7810f06 0x2ae63cb8795185a 0xfd421f8a9307e5 0x4ec53e4a9387ae) (w 0x8643d089971572 0x2a4c00e8017036e 0xf5c1fa83f308a2 0xa540208ba4932f))) (q (q (w 0xc3c06681291c42 0x1e243ce87af1042 0x1c5c0608483132e 0xfd421f83f30712) (w 0x265e1eb808901fa 0x385428b81750d8d 0x38dc68180bb1c16 0xe941d58491081e)) (q (w 0xe2438b80c1132e 0xfcc1fa843f08a2 0x30607e808907ae 0x30228bc46307e5) (w 0x22ec50140c18d26 0x178c12989f512e6 0x1e243f5879d0ff2 0x38dc58b878e8d8f))))) (q (q (q (q (w 0x120c3e0809d0d8e 0x1de430c88508d8f 0x24024b9c78b0eee 0x171427d49978036) (w 0xa6c55581b693eb 0x26ac207805106ca 0x146434b86a70dfe 0x5241d486910d2a)) (q (w 0x124404e82750142 0x6c2ef83d704a6 0x28456a40518f1e 0x9d40a483a90537) (w 0x94c2ef809d07ae 0x1443c783d707e2 0x1463bd86c70922 0x2743bd8e5d0f41))) (q (q (w 0x3f404487bf00a2 0x2a843bb40518182 0x1a9e24584830f16 0xe0c363c1330991) (w 0xfbc2428489132e 0x2a8623183f09527 0x1ec2549c3d71526 0x2ae65618aab9456)) (q (w 0xb9c09d866f0681 0x2ae43c6879f14ce 0x122c04e86a71526 0x1de433789728d4f) (w 0x1a9c68149738f16 0x22406080510916 0x191c2d8405181fa 0x17bc2c18cee8183)))) (q (q (q (w 0x9e473546a791fa 0x186431e863903e6 0x9e43ee4a938bbe 0x2a4e30c866b1526) (w 0x156455cc53909f5 0x2a4c3f687f309b6 0xe941d588a50bbe 0x2f452b4ac39a12)) (q (w 0x8847008b0c94af 0x1a8c00e8017036e 0x1c5c37183770e72 0xbec6c78a570922) (w 0x1eaa566c3491586 0x177c41d88390d4e 0x93c0608a568d4f 0x18e42ac87a88183))) (q (q (w 0x103a567c5df10fa 0x5c0d983650502 0x3042d886a3003a 0x2c0624883d70e1e) (w 0x1a8c00e80170365 0xa9c5674ba59a1a 0x5fc580860b159f 0x1b841bb86ff174a)) (q (w 0x12441eb87170dc6 0x10fc3bd8acd1586 0xfd41c4834908a2 0x10fe3df83d707e6) (w 0x1f943d8814700bd 0xcc7164ac382f6 0x103a566c17d0067 0x1a5405f817d0066))))))) (q (q (q (q (q (q (w 0x3f43bd40338d7e 0x2e9e0bf83649603 0x1bcc5668ba50dfa 0xdcc6fc83510d8a) (w 0x198a616c01b0dfb 0x14542b585ad11ce 0x2e82640c17f114a 0x30b42078085017e)) (q (w 0x3f404483d706e6 0x2e9c2074c2d8036 0x1c0c00280bd1a1a 0x125438c871b0066) (w 0x3f404483d7185a 0x2145d04ba78036 0xdc41d286af081e 0xf5c00d8ba7185b))) (q (q (w 0x22407e8051087e 0xe942358d08974f 0x29c0194c938876 0x21421d84950e32) (w 0xf5c1f88c93081e 0x2a4c3e04ceb887e 0x324c67583ab114a 0xf5c5d383f108a2)) (q (w 0x2c0404480fd00a2 0xbec52b8e269527 0x86c1108e029603 0x2fc34c85191be6) (w 0x6c01987351602 0x363c17d8a5707ae 0x4640888332974f 0xbec5d383f10233)))) (q (q (q (w 0x12525d3c43f07ae 0xcc38c8c938dfa 0x2a4c3df4ceb87ae 0x22407e8051174e) (w 0x2b0e561878a9527 0x2e9e00d80a119d5 0x33ae2f7857519dd 0x1c6424a83731741)) (q (w 0x103c04280bf0066 0x30b400d83d7174e 0x2ae25d3c01b07ae 0x20742ed8ab989b6) (w 0x1b7240ec7830f0a 0x1b04554822303ae 0xea45668deb049a 0xcc37f8e5b1922))) (q (q (w 0xd92616c01b07ae 0x14060870f0e0a 0x12441eb8c2d19f3 0x351621f8ba70812) (w 0x18641f88451022d 0x2a4c1eb8ac3174e 0x1894028843f013a 0x45e0d0808901fa)) (q (w 0x103c04280bf15a9 0x45c24880fd087e 0x189402883f10112 0x2032561c3d70342) (w 0x182c2b885b104fa 0x1c14567870b0e72 0xd940d98aa90dfe 0x400980191be2))))) (q (q (q (q (w 0x2aa40eb86d48367 0x2b346f5824d0d82 0x349c37f8c910752 0x45c24881b30066) (w 0x10241eb83f108a2 0x14421f8a931586 0x68404480fd0c4a 0x14408b849119f2)) (q (w 0x22456183d70c4a 0x68407e877b0342 0x69c38982228367 0x39ca0d3c6991a7a) (w 0x3fc30b822303b2 0x38b414085b10c2a 0x1ae434c8d0f034e 0x76634886bd000e))) (q (q (w 0x1b64731810f03c5 0xa140bb81a500c2 0x14642d886150c8e 0x52455e87a0834b) (w 0x177c12282810362 0x46c03c813683c7 0x14140bb81dd00c2 0x185407f81b7036a)) (q (w 0x7640f185b1034a 0xddc1c1838b071a 0x1ae435183ef013a 0x207400d8085000e) (w 0x1a8c35586bb0e12 0x103c04280bf0066 0x6cc1a4801b1a8a 0x3f4028843f07ae)))) (q (q (q (w 0x124424786251526 0x1860d08089022e 0x130c14286491149 0x1e841738277048a) (w 0x177c0d381b10292 0x45c248809d1526 0x26b434886bd1c5a 0x6c030817f1a1a)) (q (w 0x14404480fd087e 0x3f43bd81a10c4a 0xa6c1f840798342 0x1840bf89ad00f2) (w 0xf5c21f81170922 0x189402880fd0112 0x93415140618342 0x88c0f185b080f3))) (q (q (w 0x38b469e80790e22 0x1af434c86a30c4a 0x8a40db41178d22 0x56c08d81311a7a) (w 0x1c4407f81c9053a 0x45c0bb82810b62 0x1c35c86a30c4a 0x103c1c686910d7a)) (q (w 0x1a8c72d870906ee 0x184242848b0912 0x1b7c1f7809d0112 0x1894028801b0066) (w 0x1e1eb81a101fa 0x1c05f8c2d081d 0x189402880fd07ae 0x68404480610912)))))) (q (q (q (q (q (w 0x1e2c65d8784800f 0x2b242d840ff8ef2 0x1c1c38586ef022f 0x103c0bb83650dfe) (w 0x2f40438d0d14ae 0xf5c07f8007000a 0x1894028848301fa 0x224030848b0912)) (q (w 0x80c14240078342 0x229428a85730b5a 0x397c03d411b82fe 0x46c20480730516) (w 0xe0c1c68d3d0262 0x1214245848906ee 0x2e9439d808900c2 0x38b41eb80330d56))) (q (q (w 0x34344d686910d7a 0x14400d817f01fa 0x2a8400381a10c4a 0xf5c28b806107ae) (w 0x388c1bb400780c2 0x1ce00d86a30266 0xe0c264832d1bd5 0x5f438b840f0516)) (q (w 0xcc37f8073017e 0x189402880fd07ae 0x68404484850912 0x6c1f78061000e) (w 0x1c2c39185b0826f 0x69437f8364834b 0x21c52b840f05ea 0xf5c09b8005017a)))) (q (q (q (w 0x122c244862500a2 0x6840448061090a 0x9f42d84137800e 0x2f845868725066a) (w 0xf5c09b8aa0834b 0x6945d2413780c2 0x1b8c38b870f1a8e 0xfd425e845f19c6)) (q (w 0x3f41eb813707e6 0x122c244862500a2 0x1c0d08089090a 0xe0c5d0413780c2) (w 0x118c09983f10992 0x2e941bb41a595de 0x6941f983f508be 0x4dc0bf8d0d135a))) (q (q (w 0x1842448485000e 0x2241eb862500a2 0x45c52b40078342 0x2e943518177010e) (w 0x1c5c030c6ef0036 0x12241bb8d5f0dca 0x132208bc4850916 0x1efc09bc633021e)) (q (w 0xfbc00383830716 0x3f404483d7022e 0xe2c09b41178342 0x1444cb81378706) (w 0x2242428489022e 0xf5c55083ef0342 0x136447f85b0822f 0x6c1a886f30df2))))) (q (q (q (q (w 0x265a0d2c3a9000a 0xf5c35781a50882 0x6960d080fd0112 0x21c37984d90b61) (w 0x265c2208d0b06a2 0x684028808907ae 0x37d20d3c1a50036 0x2240d281a71b26)) (q (w 0x6961eb81a10036 0xd40d3c0311c59 0xea46878deb081e 0x7661b2840e8367) (w 0x1afc38181b31b26 0x24dc24a87190e36 0x6941b883730716 0x14407e808907ae))) (q (q (w 0x45c00d83ef0342 0x3342fb890e834b 0x88e23683f083c7 0x6841eb8051034a) (w 0x1c5c37e840e834b 0x3f404483d7017e 0x7842aa42298342 0x224220862b1c0a)) (q (w 0x1a8c39983770342 0x1abc5d042298452 0x3f41eb80a10452 0xfbc0d281a10112) (w 0x160c3bf42298036 0x19e418b86630682 0x1a8c37280c084fb 0x124438b83770e1a)))) (q (q (q (w 0x208413e87f9091e 0x1e243d787f10fc6 0x120c07e83d70452 0x45c00381a10112) (w 0x182060c01b034a 0x1afc38587030366 0x125438c871b0e42 0x24dc3df40618036)) (q (w 0xdc41b9838b00c2 0x3f404483d70182 0x69408b80070342 0x1efc1eb822307de) (w 0x18445414061800e 0x122409b89008183 0x11840d08089090a 0x45e1eb8c450036))) (q (q (w 0xcf40a482190361 0x4ec4c6413784de 0x1e243d787f9034b 0x3f4044848b022e) (w 0x1e3208bc0070342 0xaf470241b39556 0x4de09d8a67026e 0x342409b81811741)) (q (w 0x28404e81a10112 0xf5c23683f1014e 0x6040d3840e826f 0x60635f869506c2) (w 0x22424a8373026d 0x28405381810e32 0x4de1eb81a101fa 0xe943578d93081d)))))))))) (q (q (q (q (w 0x4dc0d9418186e2 0xfc40c0811700c2 0x22407e80a708da 0x42a09bc3d70342) (w 0x1de444b878b0cf2 0x3f409b87810eee 0x45c0d080890906 0x18346e889968217)) (q (w 0xfc4085848f0922 0x68404483d708da 0x22941d5811a8217 0x46c1d28c928237) (w 0xcc39a8719022e 0xfc404486a31c8a 0x68407e8aef08da 0x1840bf8d0d135a))) (q (q (w 0x1c3df83d70216 0x18672787808067 0x10fa085c03312b9 0xf5c08580510a2e) (w 0xcc0d080fd0112 0xe2c38b8ba08067 0xb541f88e050c66 0xf5c05080a708da)) (q (w 0xcc0d080fd0112 0x1b9c37a83508067 0xce019895c80a3 0x42e1f9899707e1) (w 0x1e01980070f7d 0x103a019c21d0dad 0xcc6f581b50062 0x18cc0bc810f0992)))) (q (q (q (w 0xea40a684eb10d2 0x357c38086991b82 0xce5448489090a 0x138c1d48e430b61) (w 0x45e2208dc509d6 0x103c05d8a070f81 0xcc08b8d09074a 0x2840d0808901fa)) (q (w 0xfc40038ab3014e 0x2962019ca8907ae 0x1834722893704a2 0xf5c1f88a890066) (w 0x1c0d080fd0112 0xce1eb83f30142 0xca08bc62714b1 0x7f436a403388da))) (q (q (w 0x185c34c8df30362 0x29c27585530752 0x25741f886330142 0xf5c23682d51512) (w 0x18b2019c033000e 0x185c70f411b8b52 0x138c2a980c1026f 0x1a6409b41798d32)) (q (w 0x169416e8630826f 0x5e431484ef026e 0x371438641378752 0x1a640448ab309d6) (w 0x264c05080a7026e 0xf5c0d0846d07e2 0xbcc033000e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,4464580495180378578985),(5,1026939476591943827),(15,62871669684270893737582734),(19,66800826099900788803485832),(25,37783396443445195128094761),(33,126457663250575),(40,1436703261813415940),(47,9445872482560035258516),(48,1008875592206434356),(50,140750441848848),(54,8301967182757513920662),(55,549707644132965457773498335366),(57,1967621539725149485282229760442374),(60,441397847418920998),(61,141570757892725433503970415326413419757572),(62,9445881522748464226476),(64,9335178535360133865692),(68,50779349004306307181355049),(69,26297162090371741957390355),(75,9187550532977523703905),(88,139646366089276),(96,563003834994483255),(107,118207634522244),(109,106115154387079),(116,292766963879641105),(126,50779349004302458756177961),(127,76472749255711231345950772),(131,77380587516765934992490550),(133,30226540096645993136242764),(139,37782953708079925550424114),(140,51131653275669),(141,68726724984883),(149,8191336257911895941255),(155,1393938149156172700641234365823451917214433284),(159,563003284902903825),(170,454896551270432813),(188,309521583664703038490962894854),(189,1157564200911634496),(194,463901001544548359),(196,77380587539282838314983444),(202,8560329705974398263431),(210,17114341557),(217,864790642713690166),(223,4706088535477877643381044008779910),(229,4648867771589467684908),(236,98531217826241567279726598),(241,1099005314953814164),(244,139104932864183),(245,1153060604975915181),(260,1148557006153900192),(264,67102983767830900373586054),(266,77380661294717441678770326),(267,140203236565190),(273,68725181661252),(277,106115355779241),(279,1153027620096893088),(284,12953534641),(311,103366241058964),(316,1153060609606852828),(318,77077544409626638602903712),(321,140202699604172),(326,104465886920854),(330,1107989974220185750),(333,418881499824300038),(336,4612172457768839995430),(338,968378385771675798),(339,141304223498304),(344,14966907031),(347,9076897086833086128283),(348,192970331111500),(388,12953575596),(389,140200686117036),(390,106115691372716),(393,118760209039496),(400,9445881510650816422063),(412,29140078370836),(413,633902378359536635932738773170),(423,27203930359167995506892804),(429,604183656060523895077528502404),(436,999917878962151559),(443,224306412503116),(450,53332622811168),(458,1153052362061488304),(462,139101174423712),(468,3837314625581896466439),(478,1639370194458026028),(482,9297978721614351212598),(485,123709689569425),(488,140204712927415),(508,604181540181999570305777287332),(510,990910679573102740),(514,34088551882774),(521,140204444541154),(522,4649007398023202455628),(524,999917878962077846),(527,135802303979668),(542,15053110685878018875453),(545,1139547611433017560),(548,1148553160883421371),(553,30831187487404843432730630),(632,3837377684775725506565),(634,5192923322692562900758818080989252),(635,77380587629359780008001717),(636,604185167070210948325298184340),(639,1062977070777794724),(648,468430992672694351),(649,468430992672546863),(652,222652312633348),(654,113260906021007),(658,1071984270166769830),(660,125906229469331),(678,1117020816129425449),(683,1783494178157273166),(690,9335097462319832473764),(692,9408974512256620175567),(707,77380661420849021732069598),(766,140754200363233),(767,1121530463204942039),(771,8275537585286510760625446454632470),(772,140754200363224),(799,1153060608667254972),(801,131401304367238),(809,77682892848727232232439986),(810,77078245480481981489201327),(817,1153061708313116862),(818,1121499673590669476),(825,140204444647649),(837,136904768757953),(840,213856219611140),(841,53332153114644),(842,216055242866692),(843,243207025469734916),(844,218254266122244),(845,1121526065091354820),(846,213858904293420),(847,216057927548972),(848,1153061709118496958),(849,224851335888900),(850,81919790981188),(851,631425892895669318738854592576),(852,46732935602212),(854,454910295300022313),(856,3252503),(857,25994192765705135744663556),(858,1153060608666992819),(859,3350807),(864,3252517),(866,3350821),(867,53332488618049),(869,69825297096763),(871,3350823),(872,14646976032994075500562),(873,14905230450026009223186),(874,217707194990636),(875,405368501919383568),(876,222105241501740),(877,224854020571180),(878,2361444477154332344336),(880,216060075294796),(881,222657145061452),(888,1040435979809554582),(890,3219781),(891,1108003718115508390),(893,1319609671501783044),(896,3252551),(897,3285319),(898,3318087),(901,216060880781411),(902,217709342736460),(903,222108194734179),(904,15053110685878018850874),(906,3318097),(910,3318111),(911,1153060607526371541),(914,14905536733288342437946),(915,604183958513249628683049336892),(916,567041827846159105529970335794),(917,3837377668281373466665),(923,125352446599209),(926,18135842856281025699545094),(927,73752887527039391577047177),(928,8560329705973257527462),(929,8560329705973257527465),(930,9445804950009323200717),(931,77380587633871627382128813),(932,574473093641759578005508784260),(939,8486529173794392449040),(948,633891797232867035848850964520),(951,67626274054214),(958,53332622934033),(959,106115557138606),(1021,110016861721360227189096492),(1022,69827377741886),(1023,51682885672982),(1024,67626139820100),(1025,563009333223923780),(1026,69825297276990),(1027,1071984270166614182),(1028,1153061708313116883),(1029,1148518522240204950),(1030,572017629976780822),(1031,51682885394454),(1032,9445881522748330311893),(1033,50583374045204),(1034,17114521813),(1035,12147925126),(1036,73753035317191154129739940),(1037,1237124),(1039,9445872512251077689564),(1040,1134995625105686592),(1041,123709554868360),(1042,495453140528439366),(1043,16711884884),(1044,14563606612),(1045,14563606624),(1046,9408979022452780179644),(1047,990910679573217461),(1048,51682885673030),(1049,16712130686),(1050,1153058410180837502),(1051,140203236565158),(1052,9408979022453115945148),(1053,1148557007965921461),(1054,140200551858348),(1055,14563410004),(1056,14563410006),(1057,972859992011702336),(1058,140200014823574),(1059,140200014921878),(1060,135255031472338),(1061,572017632124526614),(1062,9445881522748867313852),(1063,837769048171552933),(1064,9445881521098123124919),(1065,8412724170455587283040),(1066,32989040255012),(1067,387322213545590788),(1068,127005338443912),(1069,1153027620096778400),(1070,30240126828564),(1071,14295408692),(1072,9999908916),(1073,1116974629257904180),(1074,1153060608197492924),(1075,139104663568468),(1076,3320765255823988736044),(1077,1148557009240989885),(1078,1153055659521933398),(1079,1153058410180837559),(1080,16712114228),(1081,16442654772),(1082,1098995419684708499),(1083,1153027620231151785),(1084,9445881513402212679855),(1085,11510708204897116981914436247542481110901239128070),(1086,9445872513898734166197),(1087,140754602696880),(1088,120960709206197),(1089,1148522370866495638),(1090,855784545856962695),(1091,136901949841586),(1092,9445881513402213130416),(1093,1098981675453816980),(1094,105015844151461),(1095,1153060607593390268),(1096,14563606614),(1097,140200551833772),(1098,140204713124072),(1099,810736450055700532),(1100,1044941227764777096),(1101,47834460618772),(1102,1013428677844189334),(1103,69825498669118),(1104,972895729294057607),(1105,1139534415481462938),(1106,4058752127206894788649),(1107,77380587521269540660576461),(1108,1148518522441482390),(1109,46733808001044),(1110,1040432131183132807),(1111,76171329511625752231428244),(1112,1153060608667254963),(1113,8560158544446727987336),(1114,1153027620230996128),(1115,4685909891719199383574),(1116,968374537145335958),(1117,12282159236),(1118,35737685082132),(1119,35737819324436),(1120,999917878962200759),(1121,68727664812085),(1122,14967038078),(1123,454896551270359060),(1124,1121531562716569781),(1125,32989040254996),(1126,1121531562716496053),(1127,990910679572062229),(1128,117107988676740),(1129,14295408774),(1130,130300517253180),(1131,121504424476732),(1132,69827377725500),(1133,571992890495352870),(1134,68010194893611054185111712),(1135,53332622934081),(1136,572025878327337013),(1137,68725651243059),(1138,45633759518740),(1139,105007051849766),(1140,572010484829143110),(1141,201766424133708),(1142,4095636601008770613294),(1143,1148554810553598168),(1144,38387195238940657437827113),(1145,35737685065760),(1146,9445881522749001547998),(1147,3320765255821304053764),(1148,2140029502323630850052),(1149,8560320698775009263749),(1150,139100905971886),(1152,3689754181594427990020),(1153,572010484829167686),(1154,34088551882790),(1155,3837386693623106936873),(1156,130300517498972),(1157,468429892288651341),(1158,130300651741276),(1159,9076897063191639670932),(1160,604186074354943536038968729682),(1161,3837377660034230853670),(1162,100617327853740),(1163,571992890495377446),(1164,50583239802933),(1165,53332018872373),(1166,69822679752751),(1167,752170961121763378),(1168,752170961121763381),(1169,563017029805154357),(1170,9445881521099734106327),(1171,105007051874342),(1172,9445602264932790042685),(1173,77380034150470326601253037),(1174,1153052362061512877),(1175,140204578291884),(1176,9002984003701568995476),(1177,1108005919353659542),(1178,114905475416096),(1179,69827377856604),(1180,1153058410315186357),(1181,4686035998007666155573),(1182,1153027620096827559),(1183,118210453495989),(1184,604184865318429912086008791125),(1185,67103352950434537419497510),(1186,563017029335531597),(1187,97311141642272),(1188,9076653868811292082326),(1189,9445881513402145570985),(1190,1098981675453816996),(1191,69827377668156),(1192,68727664713781),(1193,1040433780048076967),(1194,9334876759545986842757),(1195,105011884277870),(1196,125350030385157),(1197,130306356584580),(1198,68725315903508),(1199,67623992074260),(1200,136904768676053),(1201,4058752127206357917734),(1202,563009333223923732),(1203,68726725247027),(1204,68723839320096),(1205,68725651431484),(1206,563000536661000252),(1207,136905708339413),(1208,9335151507164830122148),(1209,76472749255711228795732020),(1210,69825297104947),(1211,53332622876704),(1212,609126650398519927660924878935),(1213,122602056810528),(1214,67705896988974545163960372),(1215,47834460635158),(1216,30240126844950),(1217,972894630118334624),(1218,572010485164728352),(1219,140754200477925),(1220,563000534983155732),(1221,98410317651988),(1222,140200686035104),(1223,69827377766453),(1224,1107989974219931699),(1225,68725181661204),(1226,1121523316177813670),(1228,9076811514592278274246),(1229,972895730301067411),(1230,9445795942258902958247),(1231,140754200363223),(1232,83016819294246),(1233,9408965501208202059959),(1234,68725181440053),(1235,81919790981202),(1236,563017030140862524),(1237,1819524072808456209),(1239,1153027619627049120),(1240,9003038032051945513128),(1241,1107994922022486151),(1242,38387490413869084560539692),(1243,68725181653069),(1244,140754200355032),(1245,9002983985007522218117),(1246,136904768757976),(1247,106115557138609),(1248,9445872513900344090685),(1249,140750441906336),(1250,9445746397715736682656),(1251,9445746394417134698656),(1252,9445746394417134690464),(1253,74357424264358147099336872),(1254,9076838540034976899143),(1255,118757994446981),(1256,9003002018649834406021),(1257,136904567349431),(1258,136904701649112),(1259,16711999713),(1260,103366240837765),(1261,126451958226985),(1262,1153060609606852796),(1263,9076843046387410083975),(1264,77380587570812985120686244),(1265,9445881518900173889726),(1266,124807187701924),(1267,1153061709118496990),(1268,124806717800596),(1269,118211795779765),(1270,9445795929613512597664),(1271,140203236270257),(1272,1153027619761332384),(1273,1135012671898640556),(1274,9261364533069216522436),(1275,9445881521099733713007),(1276,1107986125795221654),(1277,9335183005420965167254),(1278,122106156919098101251711024),(1279,1040435979809628310),(1280,9445602261084432236694),(1281,1148518522441531542),(1282,544992186539229222),(1284,4990042280206309504228330138943636),(1285,1153027619291496608),(1286,1153045212618424492),(1287,9445746394413442785373),(1288,139101174472878),(1289,68725181661237),(1290,138551150149807),(1291,74357424264358147099312296),(1292,9076870068535266418886),(1293,73752444949314401467441285),(1294,1112507869511811205),(1295,106115154362518),(1296,69827377872958),(1297,1135007166018068534),(1298,9445881518899099844780),(1299,1135033556780195901),(1300,16911966269),(1301,17114259637),(1302,1153061707843354796),(1303,9261364533069014925476),(1304,9445746397716005191887),(1305,9445881518899099713708),(1306,1153058409375260853),(1307,1148541614803321039),(1308,9445602261084499468448),(1309,9003002017000365129797),(1310,1098981675319574661),(1311,77380587534764394274947232),(1312,4612172464368527310884),(1313,3136320334185749331972),(1314,9076766473646993752159),(1315,31131979875570177766735876),(1316,9445881522749001416894),(1317,77380587534779238151790760),(1318,869298093987987519),(1319,4058752127208773836841),(1320,495452590638030889),(1321,968371786755506323),(1322,490942942623146004),(1323,47832917008403),(1325,53332421550148),(1326,69825498669088),(1327,572010485097603104),(1328,140204712845502),(1329,1153061709319692478),(1330,9445881522747390746814),(1331,106115690905654),(1332,121502545199136),(1333,1148540514956067020),(1334,9445872510600199241915),(1335,140204712845505),(1336,1026918033095172228),(1337,3837386691973973729321),(1338,9408979025203169960124),(1339,14967038156),(1340,247725470047715335),(1341,121501739794452),(1342,9334921796642577711264),(1343,4648867771589669011500),(1344,9003002018649834405909),(1346,972895730905170070),(1347,68725651243067),(1348,8389361723),(1349,9408965508355497582782),(1350,14429642884),(1351,69827176046639),(1352,69825296998447),(1354,4575283472122610548785),(1355,3984965149810598518789),(1356,1639378441399271473),(1357,3099395315889445421062),(1358,1148557009711120606),(1359,1153061709319749815),(1361,1148557008100319422),(1362,1148539963723669685),(1363,3837386676580274069545),(1364,30239858483222),(1366,247725470584791078),(1367,21104029984378296954341960026960355332),(1368,68725651152941),(1369,563007134804648013),(1370,68725651284027),(1371,468430992672219143),(1372,1099008066954502340),(1373,77380661429843023692267622),(1375,486445941273698340),(1376,3837386691975785865248),(1378,77379185420048368298098742),(1379,1135029716073300092),(1381,9445881511203122577584),(1384,468429892825489444),(1385,968378385771675814),(1387,37480722140567033904218156),(1388,69825297104955),(1389,69825297129531),(1390,141295700901952),(1391,3837377684775725842509),(1392,1153061707843354814),(1393,544992186538844167),(1394,103908211408928),(1395,572024229395554336),(1396,572025876515348512),(1397,108312969494662),(1398,77380587620352029118341288),(1400,1837528577391312965),(1401,1148555359436914878),(1402,1148557009576755388),(1403,1148557007965880501),(1404,968378385771700374),(1405,58337607564899076342235230),(1406,9445795929612170174575),(1407,1144020420103487504),(1408,21103604038919223993110154757191942148),(1409,9445881522749001441487),(1410,1148557008100319413),(1411,1035953266741813289),(1412,1837529677708247086),(1413,68725651497020),(1414,1819489987478298665),(1415,571992890025566240),(1416,9076843046387410460847),(1417,140204712566957),(1418,563005484933161020),(1419,1148557008100057269),(1420,35738289135648),(1421,314465183056012789434441646124),(1422,50583642480708),(1423,9335151509363249086651),(1424,972895730703843460),(1425,1148553159809441964),(1426,4095636594411230838790),(1427,563017029805285453),(1428,463926292258414633),(1429,73752887684684622807072900),(1430,1153060608197230779),(1431,572025878461554743),(1432,9445872513896452366510),(1433,68725987065888),(1434,633902378211985201893505482950),(1435,9445881518899099721900),(1436,68727664812097),(1437,572024777003687974),(1438,1004420928631717972),(1439,1121517267924459668),(1440,563003286044188704),(1441,140202162446517),(1442,1148557009912430780),(1443,68726725247067),(1444,609136625549358428175966994566),(1445,8523395679932774531204),(1446,69827377872990),(1447,9445881521099733713071),(1448,1153061709319676109),(1449,1153061709118619823),(1450,562985690770808864),(1451,4021863141561068068946),(1452,4021840609817492029444),(1453,269901155104287026273338302525),(1454,4021863141561068118101),(1455,68726255427661),(1456,463906499438460975),(1457,1148538315999994054),(1458,42374132388109497791028127430919815206),(1459,563017030878896181),(1460,131407076188294),(1461,1013431426489106636),(1462,123709890928846),(1463,140754200223925),(1464,4021840609816753848364),(1465,53332622876737),(1466,609136020865042665328319053961),(1467,1044961021390258340),(1468,8560320698775009042565),(1469,9076770962401871954055),(1470,139104933036248),(1471,9076798002144061571255),(1472,9408979023553902420158),(1473,972877036052947077),(1474,1139547611432943809),(1475,80274080735364),(1476,140204444549336),(1477,609136020532996765652402487430),(1478,74357424381469331744276614),(1479,74357424381469327717720198),(1480,10134626441),(1481,14496702599),(1482,140754200338648),(1483,139104932790487),(1484,9445881489759424290976),(1485,77380440032891391016607912),(1486,136904567333047),(1487,118757994430599),(1488,3689691126247949647876),(1489,631423777164660390964994629766),(1492,959370086871089300),(1493,9003056068993060610221),(1494,1153058410180968679),(1495,140754200461543),(1496,136901480038575),(1497,9003074085041173471396),(1498,17114800357),(1499,9076770979996407218326),(1500,139104933036261),(1501,1121527164602982497),(1502,1153058410180960485),(1503,76473745668179870453874900),(1504,7969961830873688367239),(1505,563003285842878496),(1506,563000535318634528),(1507,9224493560170953719986),(1508,9187469459386929922181),(1509,463901001544704022),(1510,69827377668161),(1511,9002898420463094104198),(1512,9187491980684071469264),(1513,1153045214564942040),(1514,69827377725505),(1515,572010484829167681),(1516,1153061707239112879),(1517,1013430876733325493),(1518,9335065933273747423377),(1519,1031427680908943508),(1521,549493036112338997),(1522,123709689569484),(1523,9445881514501254799550),(1524,1153061707440578750),(1525,46733606690866),(1526,46733606707253),(1527,8191295734861366821014),(1528,8523368657784919343254),(1529,140754602696873),(1530,17114341545),(1531,118760209039508),(1532,140754602811582),(1533,140204713099439),(1534,571992890830938160),(1535,140750441922748),(1536,9076770979996205965462),(1537,1121518367436087446),(1538,92918800089233),(1539,571992890830938144),(1540,9002984002601856114836),(1541,1121499673456427156),(1542,1153058410180960472),(1543,8302007727800557535380),(1544,9076798002144061571207),(1545,139104932921559),(1546,1121518367436087431),(1547,9445746396616225038496),(1548,17114800359),(1549,4686035998007800373303),(1550,139105066508434),(1551,106115489988780),(1552,68723168157716),(1553,1153061707238989887),(1554,121506840191070),(1555,1130525566757953671),(1556,87970863448199),(1557,9445795942808658911401),(1559,9445872482560035332256),(1560,118209647952019),(1561,77380661308244735987212496),(1562,9445746394416664928416),(1563,9445804952206936891567),(1564,571992890495352854),(1565,9076798003793396162695),(1566,9187586568371612352681),(1567,999887088542466111),(1568,81917643251765),(1569,53330676531260),(1571,9076622340864584368191),(1572,9076798003793396162710),(1573,1044961020786090148),(1574,123709689569486),(1575,7932955736241568268438),(1576,140204712960220),(1577,140204713124056),(1578,1148524020133838998),(1579,1040432131183288470),(1580,117110136520868),(1581,123709554868372),(1582,118760477474949),(1583,136904768659639),(1584,1031424932129833108),(1585,454893802491289620),(1586,468412297619251205),(1587,553978492321488928),(1588,1031424932129874068),(1589,1031427681311695017),(1590,1040435979809603750),(1591,9408911461862038323398),(1592,1837528577726980174),(1593,38386715538020300621275180),(1594,887308094182588581),(1595,1842018980395655174),(1596,563003285440069692),(1597,119859586490514),(1598,77380587633871626241040558),(1599,12752183462),(1600,633902377325937933076073472041),(1601,67103426629303556386209934),(1602,563017029805056045),(1603,74961665921338909939384468),(1604,28110661563314022130049030),(1605,1013431976379072695),(1606,16617114660564635238629881849370001412),(1607,563000534513369133),(1608,391858251249369095),(1610,572010484829167638),(1611,549493036448129074),(1612,125906229543045),(1613,105007723020320),(1614,121504558719036),(1615,68725987065921),(1616,1148541614467629239),(1617,7969961814378463543431),(1618,9445881522748867059900),(1619,1139534415213011125),(1620,1098994319703179412),(1621,140204712976574),(1622,1148554810687914216),(1623,1148554810687914153),(1624,9261373532570748764310),(1625,631423777755100336306609701014),(1626,1153045212618539184),(1627,1121523864859746468),(1628,572025879535558743),(1630,1040455223880646871),(1631,122606351818844),(1632,131406002446470),(1633,609136625549358436973200851078),(1634,824251651279978631),(1635,16711999701),(1636,563003285440184340),(1637,74961665921338909939367959),(1638,1153058410180567209),(1639,140754200363221),(1640,9445746396616225054880),(1641,4685909891720273322016),(1642,114905475432480),(1643,116561924366501),(1644,9445872504003465158832),(1645,1153061707440644241),(1646,1153027619291398205),(1647,544996034964398118),(1648,544994935452770340),(1650,126455112474729),(1651,4464575992129231691817),(1652,463926290647785513),(1653,1148557008704381150),(1654,454892702778163205),(1655,9408979023553500029150),(1656,611616132294703074466942222484),(1657,2990417),(1658,1153060606586691772),(1659,121510263562405),(1661,3837386668333064380454),(1662,92918531563652),(1663,77078356151936474907336882),(1664,1153060607593193645),(1665,1134976383651856436),(1666,1044935730206638215),(1667,116560313360519),(1668,4649011904371877331020),(1670,47832447107091),(1672,14315123789751604518916),(1673,972895729160028307),(1674,1013427027099844741),(1675,69827377766460),(1676,106115489956009),(1677,9408852905719624155286),(1678,563017029805154349),(1679,10256777048639016419346),(1680,999917878961823879),(1681,999917878961578119),(1682,69826371084375),(1683,3763487110841554223108),(1684,38386900045993434027507756),(1685,119311306784854),(1686,136903760986196),(1687,139104932520105),(1688,30829305680793252013326340),(1689,8486529194685113376822),(1690,222853690697250030531020988462),(1691,1967626491485306608785084436037664),(1692,74357719601440899416244374),(1693,628944875140655635248625090734),(1694,81073589989720068),(1695,30224768984008543076139012),(1696,572017631654699070),(1697,572017632325853246),(1700,4058752127205888016406),(1701,999917878961954963),(1702,454892702778335252),(1703,1044931881915957381),(1704,9445746396616157954241),(1705,71939646596761015184359593),(1706,8191327264454791561351),(1707,118211661512887),(1708,67103352950438941372235908),(1709,247606143699950350403966746630),(1710,105565801316527),(1711,1783478785128718412),(1712,1648378493358686257),(1713,9408695262137929769110),(1714,68725181481013),(1715,139104932790455),(1716,572025878663061566),(1717,117661570228361),(1719,9076870068535266394247),(1720,3763541157889266212870),(1721,463904850171043881),(1722,3837386668332997222408),(1723,222855504085979446974875844612),(1724,3800484172986658979881),(1725,9445881521099197178046),(1726,4095636594410358423596),(1727,116561924366485),(1728,604186074354943536044875022504),(1729,423386199232012307),(1730,127006345191605),(1731,8191336262859966857351),(1732,972894628239032467),(1733,972895729294246024),(1734,572008833883758630),(1735,38387232159450402621153321),(1736,299612623073587295913683378214),(1737,243207025671061508),(1738,118208238616712),(1739,139104932921560),(1740,1044934630695026821),(1741,1108020211259728038),(1742,31131795439656287464644612),(1743,38387232159441056772317225),(1744,123709488275639),(1745,3763500621640436334596),(1746,3173087706696638316548),(1747,68726725238869),(1748,122060287959238),(1749,1004372540053184550),(1750,3136189716049103593478),(1751,126457663250599),(1752,90713736257586),(1753,69827377856572),(1754,454896551270432809),(1755,50583374045252),(1756,1153027619761291424),(1757,572024229798355023),(1758,2109625644049131898388847865774084),(1759,1148524020133937302),(1760,4464575992130506661895),(1761,143617668984422448746939432964),(1763,1153061708313116735),(1764,1819524072808636460),(1765,35738289143825),(1766,15101280465),(1767,4464575992130507022343),(1768,563017029469773901),(1769,103913848496181),(1770,8117540287059636330629),(1771,9076667379610442629270),(1772,382835656684118022),(1773,725148265993715797),(1774,292763115588943889),(1775,14647106637931078631428),(1776,2398355985748178935849),(1777,65289853454952273038524448),(1778,68725986828350),(1779,53332018733109),(1780,105014568083509),(1781,98531291680769657035685929),(1783,3837377657284981858309),(1784,468400752277233669),(1785,35738289045525),(1787,9408979023552627589310),(1789,572025877991931983),(1790,98531217857769513719308294),(1791,140204712976567),(1794,68725584339004),(1795,563017030409134125),(1796,2089311044680208033113542966165508),(1798,9334917261701163778102),(1799,14905252968024146075666),(1800,76169005032684441536299062),(1804,76472970819353782246613160),(1806,68726724984891),(1810,572024230267854903),(1813,423386199433330709),(1815,11732696745459514335290),(1817,14905541204448014311456),(1819,6641395388264651079732),(1820,35737684967444),(1821,454899300049428500),(1822,30226281806164425760096260),(1823,382836208453361669),(1827,274849892430330134443007098934),(1828,1153061709319823535),(1829,139103321440310),(1830,3210116305033915342871),(1832,17114243126),(1833,292763115857453076),(1834,68917073743765065298149500),(1835,99515802632324),(1838,9334921795540850835510),(1840,15053115172981817532478),(1843,2576009637333004807194080471728132),(1844,16980123831),(1846,67707963335075671623598132),(1847,20937389650122500408114298656015826948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa820c0c46d0c65 0x43c08a807b03f2 0x5e41d083ad0302 0x22434c86d502ee) (w 0x13ac27280c1029a 0x264c05080a7026e 0x11b41eb83f10342 0x324203dc0070066)) (q (w 0x4dc275807b12ce 0x264c1f880a1014e 0x1c01983d708da 0xf5c05083f28067) (w 0x524173826e80f7 0x1a644b983a90366 0x120c2458d5f1a06 0x38dc72e8e0c8183))) (q (q (w 0x384209bc0c11a06 0x1dec72e879d019a 0x1eac2ef81e282f3 0x5e43bc87af0f1a) (w 0x124438686991b82 0x1ec0608137091e 0x3f4044834d0696 0x27401980070342)) (q (w 0xf5c1f883d707e6 0x2f470481d880f7 0x7e436c40c1800a 0x934145814d1bd6) (w 0x5f41d48dc1081e 0x30434c80bf1922 0x12146af86e30e02 0x3fc3c441378912)))) (q (q (q (w 0x1e47178d9081ff 0x5e626b8a5102fe 0x1f8c3fc827d0fe1 0x69c0bd8a3e834f) (w 0x5e43d080ff0276 0x137c24181a107ae 0x3fa0bcc6e901ff 0x37ac0fc869f0dce)) (q (w 0x934145814d074a 0x5f41d48dc1081e 0x1c0434c80bf1922 0xd3409b80a102f2) (w 0xf5c1f983f10696 0x3f4019807b000e 0x34a207fc1a10112 0x934145814d0602))) (q (q (w 0x2fc648817d0752 0x123c248870d0d32 0xd341a580a101fe 0xf5c03d83f307e2) (w 0x1ee00381a10112 0x1f8a07fce6d0f4d 0xa453841799caa 0x38643ca897d14fa)) (q (w 0x1dec09d81791cba 0x3f423184df0f42 0x114401980070342 0x118c03d417b80f6) (w 0x1c26f8e5482fb 0x1ec228817d01fe 0x1dec0d080fd0066 0x38220d3c1a101fa))))) (q (q (q (q (w 0x2ca46e08adf09e2 0x76600383d709ae 0x1de43d786a70f61 0x120c07e80ff034e) (w 0x7640be84510066 0x22403d843b02f6 0x137c0bc40ff8342 0x1c03d84510066)) (q (w 0x9c20bcc1a102fa 0x32441d482450292 0xd34060869882fb 0x1c040be829b07ea) (w 0x10ec1eb846b0e1a 0x1244003817b00f6 0xb9c0d0808901fe 0x3f43bd81790bbe))) (q (q (w 0x16c203dc7a10342 0x21ec6b884d713fa 0x364c039840f010e 0xb0463340c18dc6) (w 0x383c58c40ff8e4a 0x4cc07f85b10da2 0x30400283a909ca 0xd341a58d5f0dc6)) (q (w 0x3f41eb83f307e2 0x122c2448033000e 0x1ec0d08089090a 0xd2c09b400588c6) (w 0x2241eb83f1069a 0x30600281a1000e 0x2241eb834d026d 0x117c00280070342)))) (q (q (q (w 0x2a6454b40ff8182 0x3fc1fa81371bde 0x30422f86e30e62 0xf5c2448485000a) (w 0x68401980070112 0xcc07e8d02800b 0x392c03040c18342 0x3040d0800501fa)) (q (w 0x3c409c87548183 0x94c066873f1356 0x3fe2ef81a10f2a 0x5241d480a10d31) (w 0x177c3c7825304ea 0xd2c248870d069a 0x3043df848f07e2 0x1c1eb83f3013a))) (q (q (w 0x1dec0d080890066 0x1efa09bc1a101fa 0x158432040338066 0xc6460e88fd03a6) (w 0x18c0948123063e 0x2cc3aa800f0272 0x1b8c07f89ab015a 0x11443ca80cd08d6)) (q (w 0x2f743a740638bbe 0x11ac37189ab027a 0x1c26f848300c6 0x4dc21d8451000a) (w 0x3040d080890922 0x3f43bd803300f6 0x2c4c51640638342 0x7643ef80c18cd6)))))) (q (q (q (q (q (w 0xcc03180890906 0x1f940d080fd0f02 0x39bc64040ff800a 0x23f43ef81f51b82) (w 0x2c4c57b8137945a 0x21320bcc7e50cd6 0xe6c3358b13026e 0x10e4050817908fe)) (q (w 0x1f942ef80ff06ea 0x120c07e83ed0f02 0xcc03180050112 0x6841f8834d07e6) (w 0x364207fc00707ae 0x29440bf856b1b8e 0x33ac3dd41378906 0x1f04241866d026e))) (q (q (w 0x1c01980630112 0x30207fc1a101fe 0x1e043ef87e50906 0x198c19288fc8183) (w 0x20e409e84d10b16 0x18642ef866d0c72 0x3f400280c10f82 0x3fc228843b03b2)) (q (w 0x22424180630066 0x33ac3c241378342 0x76406081370f16 0x3f401980ff0876) (w 0x140d080890906 0x35dc580400580c6 0x123c003834d0696 0xbec52b80890922)))) (q (q (q (w 0x18c0d0807b000a 0xfc408c83f4800f 0x18c00282fb000e 0xd02002c3d700f6) (w 0xb7c11540078efe 0xc5c33c83450682 0x2841b086988067 0xfcc386840f014e)) (q (w 0x1d82031c3d71566 0x324203dc0050152 0x2fd403d4089848e 0x1ee3d08813034a) (w 0x2832060c08918ed 0x3f6346823f135e 0x204a03dc07b0f81 0x8d418540ff813a))) (q (q (w 0x225a08cc341068e 0x57c62541378152 0xaf439341798a8e 0x58c2f1826f13d2) (w 0x5f61918d6282f7 0x172433041a7819a 0x17cc0668323108e 0xd6402c81c483b3)) (q (w 0x30145d1812883c7 0x33140668323108e 0xb84115421d8be6 0x4ec08cc87f0232) (w 0x143b342298cde 0x9f6115834484a3 0x8aa08cc66f0231 0xa061a38341060e))))) (q (q (q (q (w 0xb84508822b1471 0x2d4c519429d8502 0xc1e1928bd88547 0x170c139832d91fa) (w 0x177c30c8b130546 0x5745fd8a328547 0x177c139826f0b86 0x1ac641812886c3)) (q (w 0xf5c060406b8196 0x1a6405f8aa88183 0xdd617c8a57066a 0xe3655a8bc50db1) (w 0x153c2d48db109fd 0xdd41c643ad8c5e 0xdd41c687be8873 0x1b8c515801b0f1e))) (q (q (w 0x12241c184bf1abe 0xf5c1f88813090a 0x56221fc07b0d8e 0x323c360844189d6) (w 0xe2c2d48d5f04ca 0x1d8416786330c5e 0x7e419944958ee6 0xb3c261c38d066e)) (q (w 0x14163bb879d09b3 0x3041ba838d0f11 0xf5c1f8801b0a0a 0x2d943c243759026) (w 0x211416a81750326 0x17cc3c480cd0646 0x1b8c1ba8de7071b 0xe0c25f8d5f06ee)))) (q (q (q (w 0x125424284890906 0xf5c1f888130036 0xb3c3194375800a 0x10fc1ba86c68707) (w 0x4cc21c437580f6 0x10fe2d482648873 0x12246af86e30871 0x1fb221cc01b090a)) (q (w 0x27421c834b02f6 0x1dd41eb83f10692 0x2bc41c1417b8ff2 0x1e7c0bd878b0182) (w 0x204c00283750ff2 0x122424283d707e2 0x2b8c03940c180f6 0x315c3f980a100c6))) (q (q (w 0x1dd463480cd0fda 0x9841298d0306ea 0xfc4409809d000a 0x1ec244848507ae) (w 0x1d7a031c0c104f6 0x33426c8c05026a 0x2741ba87f90f16 0x6c03184950182)) (q (w 0x1ec1eb83f11026 0xe2c1c14073800a 0x1cc3fc878b0dc6 0x12141f8806306ea) (w 0x18e03d83d70912 0x4b4078805b0e9d 0x1464261812f04a2 0x2ec04280bf05aa))))))) (q (q (q (q (q (q (w 0x6c04e83a5081e 0x1ce40983d707e2 0x1cc68482d51c09 0x1efc031807b0f1e) (w 0x1ce16a863280c7 0x1efc1eb83f10716 0xcc2031c07b00c6 0x3061328d5b03ae)) (q (w 0x1f020bdc50d030d 0x18ba1bac0631456 0x10fe2758439887e 0x12563bd8383059e) (w 0xdd4241838d0f15 0x18e031825100f6 0x323c13286fb02b1 0xb3c1c5862f0b52))) (q (q (w 0xdd424a80630706 0xf5c40983f10036 0x18e3df807b000a 0x1ee2a3855909fd) (w 0x2741bac66b0545 0xfcc03184830f82 0xc9410a406387ae 0x17bc1928654842b)) (q (w 0x1256054877a871b 0x18e1eb806307e6 0xcb6335832d15ed 0x1f8a25fc46300c5) (w 0x23f2261c483065a 0x177c336863d042a 0x103c05d87bf0c32 0x4f424183d7074a)))) (q (q (q (w 0x11b42358d090986 0x12fc031843b08a2 0x344442446b8ef6 0x8b411b81d28987) (w 0x18c23087b689b3 0x120c33581068a0b 0x41e28284bf0fc6 0x91c5f582290f4d)) (q (w 0x12fc3b687e3020e 0x41e23580050a0a 0x76225fc6bd02b1 0x2744c545058cf2) (w 0x876066821d108e 0x1d8a28ac13d020d 0x1e7228bc77307a2 0x1eba08cc78d0232))) (q (q (w 0x145c08c85051c1a 0x41c24180050976 0x141628a806308da 0x1e3a28bc0050a2d) (w 0x14141668517043a 0x18c241846d0a2a 0x16c2083c10708d6 0x13940ac417b82f6)) (q (w 0x1a4438886bd0b62 0x43416b808b0d46 0x99c1fa801d058a 0x91c054846d10ba) (w 0xf5c23581070112 0x18e031843b000a 0x22e2f181631299 0x41e18f831903a5))))) (q (q (q (q (w 0xa72031c0630f81 0x58c03d410d828e 0x8761db865c82b3 0x274262812d190d) (w 0x17ec20383ed1026 0xa763ff80bb0976 0x1a8c272843d0b61 0x118411487be8633)) (q (w 0x8a60318251053a 0x167a141c4af0505 0xb8c47e84d90afa 0x157c31c863b0726) (w 0x1e8221ec5df0c32 0x33b418c42298452 0xc661fa826904ce 0x12e0c680690095))) (q (q (w 0x10f4034c2830659 0xdc6d6446b8cd6 0x8a2282c40b09cb 0xca114c06316e6) (w 0x8540034515828e 0x19e405d84a9062e 0x1d943b087ff028e 0x321a003c0050eda)) (q (w 0xfb4409809d0066 0x1e8409d85fb080e 0x1f8a019c7ff0176 0x114441d851508da) (w 0x8a400380330f42 0x19e45f9403380c6 0x1c01987790f02 0xa8a003c22900c6)))) (q (q (q (w 0x37641f940338952 0x7dc142421587ae 0x1b5410a82f91be6 0xe2c2d48ba10aa6) (w 0xb5434c86330c5e 0xfc455a8085014e 0xf5c205803707e6 0xa0a10ac46d0ffe)) (q (w 0xa8e33582a3087a 0x1db43f183f3013a 0xca21ec00507ae 0xfcc04e87bf0cda) (w 0x1c10a83d7087a 0xce3bd80630452 0xa8e00282a30ed9 0x15402588fd15ed))) (q (q (w 0xa8c05680b3001e 0x1ffc05d840b06ba 0x141eb876d0fc6 0x12a4196404b88a2) (w 0x114423542a38ee6 0x12c15187bf087b 0x8a40038215000a 0x1dec019845100c6)) (q (w 0xce1eb8a12800f 0x552025c2290f6d 0x2a400341558596 0xc4411a8344842b) (w 0xcc00342298cf2 0x1dcc0a38208846b 0x1e82104c7650ec6 0x8a43d042a3828e)))))) (q (q (q (q (q (w 0x4643ff80bb02fa 0x46600282090546 0x740ee83191a7d 0x217413383f307ea) (w 0x91c04487ff017a 0xf5c10a82350232 0x12c0038063000a 0x15d411b859a8233)) (q (w 0xb3464442098a82 0x12c01985168453 0x315c3dd404b800e 0x1a64386878f06be) (w 0x914125826b003a 0x12c5f582cd08b6 0x1ffc20580370176 0xfd41f9838900c6))) (q (q (w 0x1c08c83d7042a 0x741658d3e8097 0x2f442e82670632 0xfcc1fa804b048e) (w 0x102c01b8033042a 0xf5c00381190ffe 0x3f2003c063000a 0x15043a1404b828e)) (q (w 0x2842031cc570b9a 0x1f0208cc2811402 0x94c62b4007800e 0x8d63428c2e842b) (w 0x62c18f88bb0519 0x177c4aa888b11fa 0x191c180817a8503 0x1c3a0bdc2870512)))) (q (q (q (w 0xa7c08b85b10a16 0x183432586cb1c3a 0x16c42858d70822f 0x192c1d38e46853f) (w 0xa7a165c3d70816 0x1b8c08b82cb04fe 0x102c3258037074e 0x1ffc234845907ea)) (q (w 0xf5c30687fd1026 0x1a14086427f800e 0x12c40d8c86821b 0x101c1f6826f02c2) (w 0x253a14fc13b0bf6 0x1c14f82cb857a 0xb9c07e87e28633 0x27418c829f01fb))) (q (q (w 0x2574003848b0276 0xc6615389c2853f 0x1c245813b0fc6 0x12c3f182e7053e) (w 0x94414f80070916 0xa7e02a8c288097 0x12e3bd804b0f41 0xcf214ec4630539)) (q (w 0xb2c0dcc26f0372 0x1ffc17980bb01e2 0x12c09d80070ffa 0xc240dc42cb84a2) (w 0x9bc0ae80bb01e2 0xa7416580fd0ffe 0x3f6128804b0276 0xa743f1829d0631))))) (q (q (q (q (w 0x6e411a87be8373 0x63402a81ba8373 0x1dfc136800f0456 0x2cc13f81b905be) (w 0x4ec07e809d015a 0x1dec3d0804b04a2 0x61c3678b088097 0x143c0ff803901fb)) (q (w 0xf5c207880d0516 0x1400382fb0922 0x143c0ff80fc8373 0xbec3288d8d074e) (w 0xf5c2058037000a 0x1b4a07ec0070ffe 0x24dc27185b1010e 0x6c1f78901156a))) (q (q (w 0x37441eb86e30c1a 0x123c1eb82230c1a 0x21e003804b0922 0x3c4111c059001d) (w 0x21e043895c8457 0x8d63df82810f1d 0x41a043c251010e 0x23f4261894d02ba)) (q (w 0x3c261831f0bbe 0x2cc4ae878f0f7e 0x21c13fc09d015a 0xa7c115408784a2) (w 0x2f7c15e8333025a 0xfc41a587b90a52 0x29c35183770536 0x8ae05f80bb07ae)))) (q (q (q (w 0xccc096829f001d 0x1ee42948bdf057a 0xddc3518011069a 0x8ac40983f50712) (w 0xbec52b825107ae 0x21c02581b9017e 0x46003848f0922 0xd243df815912b1)) (q (w 0xe241bb86a308da 0x4404e881307ea 0xbec0dc8a57017e 0xf5c2478491010e) (w 0x4612880070096 0x1ee4043cc690f1d 0x6e60088e2a82b3 0xd3411a8459155d))) (q (q (w 0xe241eb840b02b2 0xf5c0dc881307ea 0x94400380110ffe 0x4407e825104fe) (w 0x1f8a008c77b0096 0x1e82025c7a71cd2 0x2a41fa40fd821a 0x56600883d7021b)) (q (w 0x6e63268d610661 0x240434c8dcf0f75 0x914125801d18ae 0x441668beb04d6) (w 0x3f41c4870d07de 0x1244066846d0f7e 0x3f6003848f02b2 0x204a115ca8f0661)))))))) (q (q (q (q (q (q (q (w 0x3f400882358152 0xce019801081fb 0x1a8c4808dcf0fbd 0x914125801d18ae) (w 0xddc1668beb04d6 0xe2400880cd0096 0x122c248848f07de 0x3f40198235000e)) (q (w 0xce3c781590022 0x9ac0ef801d0881 0x1d9a07ec2cf0c5a 0x155a019c0050066) (w 0xfc405180ab0d32 0x3f4181415987ea 0x1b8c36086e7022e 0xfbc22c85570dc2))) (q (q (w 0x564101860d1ba2 0x102c01b8b4d074e 0x2ac47c40fd87ae 0xfcc64286cb0146) (w 0xdc10180fd11b2 0x1ff43ff840b169a 0x1c00283d70c1a 0x1e8207ec0330022)) (q (w 0xfd208bc7bf0232 0x441eb87ff0a0a 0xdc11441198066 0x8a61eb840b02b3) (w 0x1efc08b86850f41 0x1ffc05d82290546 0x46407e80330022 0xf5c48d804a822f)))) (q (q (q (w 0xf5c3ff840b02b2 0x46407e80330022 0x1ffa025c78f022e 0xf5c1f980330a0a) (w 0x143b380110096 0x16c428683648067 0xa1c36686470e0a 0x1244204817b0512)) (q (w 0xe2400e88f68097 0x2f405483f504d2 0x123c248804b081e 0xf5c0448247000a) (w 0x160198011000e 0x1a6436a83011cc1 0x1b2c00e81dd0d46 0xfbc1c48c8904d2))) (q (q (w 0x20c43ff80bd021a 0xf5c0448247000a 0x24640198011000e 0xd0a002c01107ae) (w 0x33462d40078472 0xce066890e8023 0x12e2a18cc30a4d 0x261207ec0050f79)) (q (w 0x23f4457410d88c2 0x35ac0e1411784e6 0x5662a18bac8233 0xdfa0bdc5790a45) (w 0x15fc2cf4229894e 0x23f431b822d046b 0x9fe340827884a3 0xa062ac854709f9))))) (q (q (q (q (w 0x31ac4f2856503a5 0x7040e2820511fa 0xa762a589bc8537 0xa72111c2570445) (w 0xb2e07e82a3886a 0xc663e085e7195d 0x3c21afc68910b5 0x88e13a829f0446)) (q (w 0x3c2a580551131 0x176411180ad0166 0x1df43a742238276 0x9b41af429f980a) (w 0x1e8409d8223053e 0x122c64a80bb17ae 0xc6407e87b708c6 0x88e16580fd0bb2))) (q (q (w 0x110a14fc05919f9 0x58c14d4319886a 0x152c6cb429b853e 0xd7e2f48c3c853f) (w 0x140427e802b12b5 0x16fc2e182750713 0x9bc12a884e8883 0xd341fa445b84e6)) (q (w 0x88e111877a88d7 0x50450681ed068d 0x138e3a481c28923 0x942282cb371465) (w 0x151c14d42518792 0x9540e9429b8a52 0x70c10586628a1b 0xb8c47e84d90afa)))) (q (q (q (w 0x111c23f436186c2 0x1584184439b8736 0x11cc23d837e8a2b 0x155e1238c388a2f) (w 0x201c1db84d90231 0x64c62b806304b2 0x46617e822a80c7 0x3f2115c56b0a49)) (q (w 0x2f406045658d0e 0xb3c17d8557017e 0x16fc2804571848e 0x13ac1c1458b8b66) (w 0x11841678c7904ca 0x24ec3e045b1848e 0x159411187b70c2f 0x3a2b2c0fd0ce2))) (q (q (w 0x15943df46279366 0x67e102819e8acb 0x1eb2314c93b0f3d 0x18c600287e10d1a) (w 0x18c434386890f4d 0x116443446318aca 0xaf4526463788d2 0x19260fe8a7e8c8f)) (q (w 0x2ec64a86770fed 0x18c400285650f5a 0xfb44d38c868cab 0x122c6ed83d7080e) (w 0x1fd423084bb0fee 0x1eb431886550cee 0x1e82318c0050aca 0x159631886890aca)))))) (q (q (q (q (q (w 0xa5a318cdfd0981 0xf246b54655863e 0x1a9e09d8db88cdf 0x24ec3e08323110d) (w 0x144158ccd0b76 0x3f42a586090446 0x1e3a355c7a10aca 0x16c611187b70b62)) (q (w 0x18042f385710fc9 0x1f743ca85490baa 0x175430045718342 0x1e5c2a4c5e70a92) (w 0x15243e046298c52 0x15c43148c1b0f72 0x88c2b280fd0b62 0x1efc3d086ab0596))) (q (q (w 0x152660c87c08597 0x325a025c5e90095 0x26943c74571848e 0x1594111823f0d4e) (w 0x8aa165c7bf0596 0x1a0c3d6422b86ba 0x38f400e83f48acb 0x15840e9426984d2)) (q (w 0xc2413e45b18c7e 0x4ec42d82e905c2 0x9fc2e2828084fb 0x173414046298bb6) (w 0x3340d3884702be 0x5ec0e946a78bb6 0xa5c2e682590d57 0x3f2357c5f7020e)))) (q (q (q (w 0xa7a35cc2cb0cf6 0xb2c002829f9056 0x2a411146bb81fa 0x3f4697878e8d7f) (w 0x122c73046c18596 0x226c1a588e90d46 0x91c1eb826908d6 0x325405e80bf05f6)) (q (w 0x1afc11186bb0d82 0x11ae2a588948447 0xb2c23582230f81 0x9f43d0422381fa) (w 0x399a235c6b90597 0x2fc13446b9829e 0x318c12383d7017a 0x1d9c726840c84d3))) (q (q (w 0xa2235dc3d70916 0x9a60bf824704d2 0x27409b89a101e9 0x20ac3b3817f04d2) (w 0x98423585fb0d76 0x17a43dd4137848e 0x17ec415860304d3 0x11ac09b86bb0ba6)) (q (w 0x4dc734878e826f 0x54427741378f42 0x111c2c346bb89ae 0x213453a882d08fe) (w 0x2e02223c6190ba6 0x1f0422382e90616 0x174c1f686010632 0x4de3d081371066))))) (q (q (q (q (w 0xc663bd813b00bd 0x28fa223c2e70ef5 0xc643bd80ed1772 0x2bb43bd4319970a) (w 0x111c18c85bd13ba 0x28fa09bc13708d6 0x4dc3d043198276 0x11ae6608b48826f)) (q (w 0x2bb209bc67b026d 0x1cf223fc67f05ce 0x158418543398672 0x14b42e986008617) (w 0xcfa2c3c67b026e 0x1d9a28ac63b0a2a 0x4dc13485310596 0x2efa134c5870cfe))) (q (q (w 0x16fc3dc82cb8ba6 0x161c09b83ed0a5a 0x33d209bc7a104d2 0xb463a835905d2) (w 0x156429c84fb09fa 0x8ba134c4db0bb6 0x4dc07e45878276 0x7ac59681d281fb)) (q (w 0xb9c1a08347040e 0x4de09b87bc83d7 0x15d4655830b0b35 0x7ac51f430b93de) (w 0x7ae341827d0276 0x33d41ac46018f0e 0xba418446bf82da 0x18c463b87068d83)))) (q (q (q (w 0x1482318c3d707e6 0x9a439b46c78b6e 0x14d43ee42698ece 0x176c4b846cd8eda) (w 0x3f41f682688d9f 0xd1a134c13704c2 0x5ca368c23f0276 0x6f46a7859b0ab2)) (q (w 0xb8450889530af2 0x98411f86d105d2 0x1eec07e852d04d2 0x9a62c1852282e7) (w 0xb84508823910f1 0x14b4583855913ba 0x14d43b046d18c32 0x51c3db46d38f06))) (q (q (w 0x292c0968451130a 0x1dea36fc6d3147e 0x156427e84fb0d7e 0xfb436f85db09b6) (w 0x5cc09b80fd0a5a 0x8e42bc859a8d7f 0xb9c3698a110ab2 0x3f429686bf05c2)) (q (w 0x1eec13e8173026e 0x14b418587c082e7 0x1fcc36887708617 0xe6c426430b8616) (w 0x5cc13e830a8737 0x368a07ec13701fa 0x130404280a7006e 0xf5c1f988e90ffe))))))) (q (q (q (q (q (q (w 0x3f20b9c4630916 0x9f43b340fd8d06 0x4dc00285330d06 0x2a446540fd81fa) (w 0x11442e28910826f 0x176c2ac886513ba 0x1e18480068617 0x1442e84e91135)) (q (w 0x1b4622881888d7f 0xdfa369cb2d0471 0x3f43d046df8aee 0x8262b0820881fb) (w 0x17bc0e9895304d1 0x1b8614189e684d3 0x171430e8b110b61 0xc740e945b18c7a))) (q (q (w 0x1bbe5d687bc8dcb 0x1bbe377853f0f79 0x1ef237cc5f71a71 0x166a377c6ef0cf6) (w 0x174c3de459b840a 0x14c435d46ef8dde 0x153c3dc87bb0d77 0x1dec37787c1168a)) (q (w 0x1bf62988abe8df7 0x1eda380cbd701f9 0x7a637d870103d2 0x1e3c382c2fb1ae5) (w 0x3f40f487bb0e13 0x3f20f4c6fb0dde 0x7a43bd46ef91e2 0x1ee405488c683d3)))) (q (q (q (w 0x7a60f482bd0df7 0x1dea107c20f0b35 0x13f20f4c7bd03d2 0x16fc4ee8d8103da) (w 0x19ec2ac85db0b7a 0x7a60f48bb90a8a 0x7966c081e509f9 0x1ef22cdc1750455)) (q (w 0x20f20f4c76703d2 0x174c5d6470f863a 0x2eca388c53f0cf6 0x33407c47138a72) (w 0x1c661418a9e8e2f 0xbb238dc6b904c9 0x65c32a47218552 0x1c8e0a582648cab))) (q (q (w 0xfaa32ac5f70ca9 0x230204cc0990896 0x94c64c444b884e 0x19b63368b028e4b) (w 0x336a393c531120d 0x1a0466c47318cea 0xa062ed82808e73 0x2c1239dc5f71621)) (q (w 0x76c56b473f896a 0x1d562eb8b9a8e93 0x2e623b9c5331ae9 0x128c65e477d8cee) (w 0x1ae006806a8eff 0xb2a220c5b30881 0x60c67d42cb8a8a 0x18e2a080628307))))) (q (q (q (q (w 0x3592128c68104a1 0x10ac3bf478785b6 0x1ae1be806a8eff 0xb2e5dc85bf0595) (w 0x20aa3c4c31d1661 0x20363e08c530d26 0x204e30c83250f11 0x2034380882b1acd)) (q (w 0x1c4437787ba903b 0x13411381b48ddf 0x32c5c988230e9e 0x5c413a80ad001e) (w 0x2bb4175813d1376 0x20ac3db8b7d0b86 0x1ee40bf85310dde 0x19ec38882cb0f76))) (q (q (w 0x3f43c785d307da 0x1bbe0f4880d103a 0x1d9a40ec057170d 0xebc29046ef8dde) (w 0x20ce29682229063 0xa7a41cc35909fd 0xa7e377880d0e02 0x1e5c336851718a1)) (q (w 0x20361798d728ddf 0x190214fc29f0f79 0x20ee228834913ea 0x32aa41ec70f0cc5) (w 0x19ac30c8e490f12 0x40e08182ba908b 0x1f0215dc133180d 0x26c2423c7b70e02)))) (q (q (q (w 0x2cc2427c5df05c6 0x19a42f3861917f6 0x211c0f48bb5109e 0x82c41b48478f7a) (w 0x15e02b80f2909f 0x174c21a8cf10885 0x7a4423829f013a 0x7a63de83ed0596)) (q (w 0x1f0214fc67b1819 0x1c0407e8833112a 0x17f2165c1e90f6e 0xb2c33e80fd1066) (w 0x116a0f4c7bd03d2 0x1cdc3b342cb91fa 0x226c41d83f28887 0x7a4002852d07ae))) (q (q (w 0x36b4195895e88b7 0xe9c263864b0ca2 0x10344748037073e 0x18c2195c3d70916) (w 0xf5c206803708a6 0xf5c24588e90656 0x36342cd86508657 0xd62229c48b11d2)) (q (w 0xbec229459b8722 0x7a422180048c63 0x79444487c09067 0x176c0f480050a5a) (w 0x19ac41984db0ab2 0x16f40bd483b8f82 0x23f4228820f04f2 0x13ec1a4830b07e2)))))) (q (q (q (q (q (w 0x83e2ac85db09b6 0x83c423c66b0f81 0x1429683d71076 0x14672883303d2) (w 0x141c0b9483b83d2 0xa420b9c83b0f6e 0x339241dc5bf0b9a 0x5ce0f4800502e6)) (q (w 0x136c38981ed1b01 0x176c2968ce510b7 0x83c67248798ab2 0x5cc340830b10f2) (w 0x1429683d71066 0x18c4195417383d2 0x83e002852d07ae 0x19ac65582091125))) (q (q (w 0x136449582688413 0xc7463784af04d3 0x19ac655857513ce 0x1429687c10c32) (w 0x252a185c17303d2 0xc7426c81d30ac2 0x1f043358cab17f6 0xc2e18585bf02e6)) (q (w 0x1d0c05d835d12fd 0x1429681930d5e 0x1fb429787f28657 0x1abe29787ba89b3) (w 0x1ee43a1c1e9000a 0x214c3ef48338616 0x141c10787b690a7 0xa5c179865090f3)))) (q (q (q (w 0x149c29285cd0ad6 0x23a4206835d0176 0x1e04293c48b0bee 0x64c002852d07ae) (w 0x31c4279487990f2 0xddc2d2834b07e2 0x19446a0864d04c6 0x24740ff8bfd1a4a)) (q (w 0x295c0558c771a62 0xbec48b86bf0112 0x141c1eb820f0f2a 0x1ddc31887808113) (w 0x1f743188796841f 0x14b41eb820f0112 0x5cc0d08879000a 0x2260f480fd1066))) (q (q (w 0x16c42b085b70655 0x114413582bd0c7e 0xf5c44d83f309d2 0x17dc0b980050a5a) (w 0x1dec34080a903d2 0x2a435f40898112 0x1dec0f480890f1e 0x101c06680628113)) (q (w 0x2243dc420f82e6 0x168a044c7b90e86 0xcae19b8219126a 0xd24135814900f5) (w 0xf5c22d83f5057a 0x1ee2ac85db02e6 0xdfa22dc5090815 0x13a6239847b0cda))))) (q (q (q (q (w 0x1dec044849500f5 0x2262ef82ca80f7 0x120c3ab805b06c1 0xf0426484c1026a) (w 0x224116857d0b42 0x214c21e83f3013a 0xf5c18584d90cd6 0x7a407e80050a5a)) (q (w 0x1e3a165c07b02e6 0x1429683d70c62 0x83c3db81e901fa 0x1c0442940fd8596) (w 0x3f416581e9000a 0x3f603d81730536 0x177c47e8a6d03a5 0xb2e35787b8841f))) (q (q (w 0x21646a9866f0b41 0x7460e8822d0af2 0x101c53d8d01041e 0x3f4340852d07ae) (w 0x7a4002817300f6 0x2240e681d08617 0x101c165830b013a 0x5cc0f480050a5a)) (q (w 0x74607e868100f6 0x17144ee825106fd 0x18a4140847308f6 0x3f434081d102c6) (w 0xdfa03dc17300f6 0x5ce23a80fd88fa 0x2042014c02907f9 0x7462ee86190e8e)))) (q (q (q (w 0xccc13382f31321 0x120c53481d083d3 0x186465589e71126 0xa0610d8b0e84a3) (w 0x203c20783a51a4d 0x74a185c5af0496 0x19fc0ac4207840e 0xd863a484ee82b3)) (q (w 0x15ac292880712f1 0x169c402864b05e6 0xff62fb848b0a4e 0x10f616082d10db1) (w 0x123c1ee86130889 0xb1416b86d8888b 0x123e124826685af 0xbcc29585cd18d9))) (q (q (w 0x212c402835d0ad6 0x12562fb840d0822 0x114a279c2e10471 0x1042229c48b100a) (w 0xe605f82890072 0xff2208c35306fd 0x52c64643fd8326 0x3f2284c24702a2)) (q (w 0x2d4c63e84af096e 0x18643358cab13ce 0xab417640fd8bde 0x24740d181868a4b) (w 0x1b241668df304ca 0x245c17d82470d2a 0x149e1ef8d828347 0x19440ba822b11d1))))))))) (q (q (q (q (q (q (q (q (w 0xbec24588db100a 0xc040bb89048457 0x19444e6840a8603 0x7f436d45b1900a) (w 0x343452b85270c0e 0x318c35c83df017a 0x217446581dd048e 0xf7e05f8a7883fb)) (q (w 0x31320fec24703fa 0x11e426a8cd10e3e 0x4f4303c6810862 0x18a603d883e8c27) (w 0x54439588cf04d5 0x1db43ee86cd0c63 0x9ac2e38a808cdf 0x1c4c42d81490c82))) (q (q (w 0xb3433785590a72 0x1a5c18546418bba 0x16bc125801b0752 0x5446da872b04d6) (w 0xc2e3b687dd0d9a 0x14e40f288310b39 0x15dc18584db0ab2 0x11d423e837f059a)) (q (w 0x101c03186290c82 0x17dc13d85dd0a0e 0xc3437841e5819a 0x79473487a68617) (w 0x99400c81a283cb 0x2fc16682471196 0x141c17d855714ae 0x68e3f081e50f2a)))) (q (q (q (w 0x18fc30e8561000d 0x29428c40078c7a 0xb5c0fe8557813e 0xc0412383df058a) (w 0x1f742ac871283fb 0x7f41328db50292 0xa9c3d3827d0eda 0x7943ca82470346)) (q (w 0x184c3f287e10bba 0x68c30987808347 0x68c219829e8347 0x1ec3d941a38bba) (w 0x155c16b41a38346 0x7f62ed871283cb 0x182214fc2471b69 0x92c54d42a78eaa))) (q (q (w 0x91c5e542c584d6 0x20b4435866285af 0x17741bf8173095e 0x155e18b8bf916a2) (w 0x173c14746298f42 0x16ac20546418b82 0x1d7c1e6859e8cdf 0x281436987ec8cff)) (q (w 0xa2417984090686 0x1e7c123817f1ae6 0x1dd43f9813b1cd2 0x1a560ae82708813) (w 0xfe60b483f90a05 0x145418485c90d29 0x1456173823f10ee 0x2fe234ac5570f81))))) (q (q (q (q (w 0xc76598837f063a 0x17e09d80b700bd 0x1a5e2b081e70b3d 0x1a5a357c2cd0f19) (w 0xc9463e46bf8762 0x8e450543258c32 0x1aec4e08db48d9b 0x10cc15346bb848e)) (q (w 0x180c27b847e854f 0x51c303447f85ce 0x21741ef81e489ef 0x622303c2470602) (w 0x6262ee8403013a 0xb8450882390469 0x1f435f88f4846b 0x279a170c57b0be6))) (q (q (w 0x31443e046bf8936 0x1c0625b83068de3 0xb9c2ee8a3b09e9 0x2fe227ac87d0b8e) (w 0x51c6684743862e 0x24c08247478862 0x21ba049c129024e 0xf2461a41278866)) (q (w 0x1d560a3839c8e93 0x36d2107cd01041d 0x1b923abc2bd058a 0x1d9a372cbf90e02) (w 0x1ee430c85dd0d76 0x153c3ab884c8d77 0x37046738ce10716 0x1c063b3807b02a2)))) (q (q (q (w 0x1aec38087190f2d 0x36d235dcb510bba 0xc92380c771059a 0x279c65584b702e6) (w 0xc9630c85dd0e02 0x91c19286e10fcd 0x2132192cb510c32 0xf8c2a7837f05c2)) (q (w 0x9142d68cff09de 0x1dc4380879902a2 0x2d442ee84dd19ca 0x158403e86ae85c3) (w 0x1f62ee82bd109a 0x6c58683a90a31 0x9ac2d782490496 0x14d40a88db50e56))) (q (q (w 0x13746ff876289bb 0x15d4179807d0662 0xc942ab82e11956 0x94203ec6290d76) (w 0x1f743f387970266 0x18a435d832500fa 0x198c183878880fb 0x1dec141856b04a3)) (q (w 0x2d4430c876714a2 0xc1c23a831c85c3 0x18643c28283065a 0xb8407e830796a2) (w 0x12bc19640fd8bba 0x204c5fc837f08ea 0x2d4407e878305c3 0x1864141825081fb)))))) (q (q (q (q (q (w 0x96418d810284a3 0x2cc447e837f0f1e 0x1864128857d0af6 0x1f407e8b510ef6) (w 0x36d430387c080fb 0x3f6123876702a2 0x40e3d88e690f3d 0x3f43c78e690f41)) (q (w 0x23ca07ec7b900fa 0x1d9c09982cd09ba 0x3f63dc87b701fa 0x1d92128c6950f61) (w 0x28fa02fc76100be 0xa0e05b84f5184a 0xc760e68233003d 0x14d43bd82830f41))) (q (q (w 0x3f4128848b00be 0xc643d3405f80fa 0x17e02f80fd0f02 0x334c52e86e31c65) (w 0x2b6c0998385098e 0x1d9c3e0848b01fb 0x17e3db805f00fa 0x1ee203ec43d066d)) (q (w 0x155c3bc405f80be 0x2d44170428384a2 0x2944594857285c3 0xe9c59243198e6a) (w 0xa14474850f03fe 0x2fc402865112ea 0xc9624588b705f6 0x1b4c2d185390811)))) (q (q (q (w 0x18a43d8837f046a 0x1bc423e84750ab2 0x131426483c10506 0x1fca204c6f108a2) (w 0x8d436f8343101a 0x2bfc1e6859f0206 0x1ec41bf81310ebe 0x11f423a85590c52)) (q (w 0xa0c204812d0de2 0x40c17082508207 0x149c17f871a8207 0x24a128c24707be) (w 0xecc1d884c7025a 0x10443d082350782 0x18742e385590312 0x193c17988650c36))) (q (q (w 0x40c24582790c16 0x1e8422388648127 0x2b6435c40938126 0x149c128826507be) (w 0x27b45084251848e 0x1b4c2cf4283825a 0x2774305864b0ad6 0x122c2ac828305c3)) (q (w 0x1fc0f8801e8507 0x1c841568120803f 0x33400f823d05da 0x98415e82510f1a) (w 0x74c57e864a80ff 0x1fc4ee8b2d0c16 0x4c43a68067063a 0x122c2ac828306fe))))) (q (q (q (q (w 0x1fe096847d08ea 0x1564170823506fd 0x74a0f8c47d08ea 0x2cb42e285c907f2) (w 0x19c18e88fd13ba 0x1de41bf81310e9a 0x4b41e0807f03e2 0x11d423e84c50982)) (q (w 0x15642ee809308a2 0x17c3b381030916 0xf0410c859e80ff 0x4a2049c4c7066e) (w 0x40e1d983b11036 0x4b4081869705d9 0x192c179856b0126 0x10443e0848b0c9e))) (q (q (w 0xc9c130818906ae 0x182c2e3855918a2 0xaf413c861b0c3a 0x9b4201410390ca) (w 0x19fa0c4c5dd13c2 0x15fc19b8219044e 0x83c09981890822 0x137c31287690f16)) (q (w 0x186c2e38c510ab2 0x62643282bd04f2 0x192c2b581330125 0xaf408181890916) (w 0x1ec13c88650c16 0x326c5fc40938ab2 0x40e3ba81730266 0xefc3af8139003d)))) (q (q (q (w 0xf042cf837f0af6 0xcdc2648219044e 0xaf40818133057a 0x114423e84750ab2) (w 0x21343e0401f8126 0x7e2ac85dd003e 0x114400f848b11bd 0x7e02f807f0126)) (q (w 0x1eda02fc23303a5 0x4ec1a1401f803e 0x50c1a2407f862e 0x40e0668a1e8127) (w 0xca0c4c17f1a91 0x1a0c3d041f1816e 0x1caa107c4bb003e 0x8ce0a88db5058a))) (q (q (w 0x7a128ccd3098d 0x3f400fc4bb108e 0x7a07ec767041e 0x94200fc0fd0916) (w 0x88419b40fd8916 0xdc6b8420f85a2 0x1312136c40b081a 0x1f02141c48508ae)) (q (w 0x9f400f42ad8916 0x444465427d8d06 0x23e2089c4c10226 0x640fc81d705ea) (w 0x232c13283370666 0x18643e041d7848e 0x1e840eb82bd0c7a 0x149c2ee82470072))))))) (q (q (q (q (q (q (w 0x1dea01cc4c508a2 0xe43e08b5100d2 0x211c262845104fa 0x1a609987a08073) (w 0xe601c81d784fa 0x9f401c83250f41 0x1e7c65587988073 0x13b40ab834e858b)) (q (w 0x135c5608a9519c2 0x69c33581d085c3 0x5f20d3c7970fda 0x64c3f9866b03a2) (w 0xb841628c7f019a 0x23cc19982f3034e 0x1ec3128283059a 0x9f401c87a1003e))) (q (q (w 0x13142288385098e 0x5f613e87a10266 0x1f040d3ce510ef5 0x34d201cc03902fa) (w 0xb34479833303f2 0x9443d08adb14ba 0x1f20bec385098e 0x2dc04481f51a6a)) (q (w 0x94452e86e30ef6 0x1e8456d84c7070a 0xe400f827d02fa 0x301201cc27d00d2) (w 0x1a63c7874f019a 0x15643d086831855 0x2261e0807d8a8e 0x5f600f8039098e)))) (q (q (q (w 0x7d662883250f81 0xe4262845102fa 0xf04089877882fb 0x7c14d807d04fa) (w 0x44e0be81330072 0x1f600f81f500f9 0x3c1668c9b0985 0x5f605a80af10c2)) (q (w 0x31443718dc90f81 0xccc03483c3044a 0x31a43bd88f3059a 0xe1403d845702fa) (w 0x1144089878f0112 0x7c01c84c7098a 0x1a406d88d28073 0x4cc098878f0f42))) (q (q (w 0xe600f81130072 0x1a63bd8861010d 0x113a043c0bd1bbd 0x29241bf85c10a4a) (w 0xaf419982f317f2 0x19ac5a88af503a2 0x98419385dd0c32 0x114415e832a8113)) (q (w 0x1864628866b13ba 0x9f43d040bd8ab2 0xbcc5fc837e81b7 0xb343358b510666) (w 0xe4241808908ea 0x22606d813301b6 0x1ec3bd886106e9 0x1f0404480390906))))) (q (q (q (q (w 0x7a201cc0390916 0x1a0c28a4089813a 0x14b405e82ca8227 0x168205ec0db0072) (w 0x120c19a821919aa 0x15d465589e705e6 0xe4296866b017a 0x34ca05ec61901b6)) (q (w 0x5f628384d9064a 0xf04228807d0f1d 0x5f415684c7098a 0x1f605e803901b6) (w 0x14b4123822b0f81 0xe4165878f0072 0x1fca0bec0db017a 0x9920e8c799064a))) (q (q (w 0x5243c78247059a 0x5f42ac81d10e26 0x1f405e80db0bba 0x7a617d845282fb) (w 0x5f43bb878b0f0a 0x2f406d80390a5a 0x19ac18340bd80fa 0x1f020bec261108a)) (q (w 0x74401c852d03d2 0x36c03e80bd02fa 0xb2c01c407d8f1e 0x1f60eb807c817b) (w 0x34dc1ee845b1a49 0xb3419b8a9115b6 0x4cc07e87bb00d2 0x9ec03d87c10916)))) (q (q (q (w 0x1f406d80bd0d4e 0x1f02034c039003e 0x82401c852d07fa 0x1edc00f807d00d2) (w 0xbf4198401f8c26 0x1a633d85648073 0x1f66a681e51b69 0x193a05ec01f0f79)) (q (w 0x99206dc61505fe 0x1b240ab869f057e 0x2fc0aa81871a62 0x91c4828a57050e) (w 0x148449581d2817f 0x171430f86210e76 0x19dc2ba89ef1af6 0x36bc14641558622))) (q (q (w 0x3a609a80e882af 0x2dd209ac4830ca1 0x15dc50c417d87d2 0x7462dc8416830f) (w 0x370a0ebc8e507e5 0x11c426641e982ee 0x2fbc26641f5893a 0xe843374209894e)) (q (w 0x12cc1b742258a22 0x1240cd422b883a 0x2832128c5230a42 0x9f64d789c3137e) (w 0xdba14dc47317a5 0x4bc6ee42c59822 0xbb6024829685c3 0x2142183c5b31b35)))))) (q (q (q (q (q (w 0x17c4677431d8936 0xcae1d7837e864b 0x51c34289c90a2d 0x31346a8434f8856) (w 0xd3c267849919a2 0xd3e342842b028e 0x35a1bac5b3103d 0xa6a06bc0f5173e)) (q (w 0x16cc0e8429b8932 0x16041b38c6e83a3 0x64c6cc88ba8763 0x34140074215842a) (w 0xb2c29481630e4a 0x2d5210ac52d042a 0x12846fb43b38442 0xc3c15243bf8be2))) (q (q (w 0x85c0248836854b 0xf3616c87228787 0xf762dd85cf1811 0xdda1fcc1311665) (w 0x87c36b43fd88aa 0x96c06c809a843f 0x1ec3c8440387d2 0x143d244098f26)) (q (w 0x10f638887cc8817 0xcea227c53b0a01 0x79c0e9892f0556 0xc4419083450682) (w 0xc8612c82388557 0x82c0ce8d0716f5 0x21bc2dd82910526 0x17b421a86870546)))) (q (q (q (w 0x115e344886e8677 0x116e1bc83911a75 0x11ce03d801f0f89 0x1bfc03cc0790d3d) (w 0x6c2242c3631486 0x130e0a686fd03b6 0x1cd4144824d0d3d 0x142428573156e)) (q (w 0x13662168b96890b 0x124a0fec55903f9 0x128419242b98572 0x354115844a864b) (w 0x8ae21383e10bf2 0x2772249c01b1b39 0xae226ec6190cd6 0x2ac35942b98ada))) (q (q (w 0x21a2276c2470146 0xf6c1f944ef874a 0xee409144f58146 0x48a108c4190422) (w 0xdbc2104105820a 0xebe1d7836e8247 0x2d1a28ac96b07e5 0xe4c267451988aa)) (q (w 0x149e23884ce8a4b 0x14a621580cf1139 0x25ba2abc4b50841 0x1aa2b2c5e90a86) (w 0x3042035c4a7027a 0x9a463745778932 0x15042e2861f0c42 0x9a633a89e70aea))))) (q (q (q (q (w 0x36d205bc0b71751 0x162434d457f91c6 0x61e1b381868b13 0xa2200c4f90801) (w 0x1a244c34029805a 0x24546eb402d8bda 0xedc1dd841889f3 0x125e24b84c08777)) (q (w 0x1d022d0c477182d 0xe841e3460789b6 0x8e230ac4c9098a 0x206c07a46219362) (w 0x18f63438b948c53 0xfd41f983490da1 0x194624c8c488c97 0x113a337c3c917a1))) (q (q (w 0x2332227c5d509b6 0x12b4208467f885a 0x1a5616a8c068d0b 0x2b2a34dc4a31ab1) (w 0x26dc26446a78cea 0x32420e46af88c2 0x1aee1a98c0e8d73 0xd7a364c5cf1091)) (q (w 0x2a345a546d1885a 0x1b7e25184ce8daf 0x1b7c4e485a116d5 0x1b860a086df8846) (w 0x25a378c36b1781 0xada37ec5e713c6 0xd744a140998132 0x25c2db86048dff)))) (q (q (q (w 0x1a244dc46058bd2 0x1c662ea8bbc8e03 0xadc2e8844d0c45 0x8c450886d2856f) (w 0x61e2fa81868463 0x1044226c55b1571 0x2d8c61d836e8da7 0x1c860998ae48e37)) (q (w 0x1c8e06f85f90841 0xdb239dc5f916fd 0xa2210bc2170786 0x1d362d783db03d2) (w 0x31223abc67713cd 0x1d862f5842d019e 0x8c20c2cab70309 0x17c454e42318d06))) (q (q (w 0x1d962bd84b10ec7 0x16120c3c539030d 0x1da62ce85a30cee 0x2fc23b6c5f11645) (w 0x364149477186d6 0x286a3bac5f904b6 0x2d46ea4777816a 0x300c046800e8ef3)) (q (w 0x3743b84781982a 0x11de23b837e81bb 0xc0a080c10114a5 0x80c365886905a6) (w 0x1bb4306864f169a 0x1a342d043038dc6 0x1dc633b8ae08d97 0x23d23c1c66b16a1)))))))) (q (q (q (q (q (q (q (w 0x18643308c7d0426 0x2f243c08b3e8427 0xffa3c0c3e1084a 0x33c18947859a56) (w 0x8961cf82248f13 0x79e15481e7040d 0x12c004805509c5 0x17a45d689390b6e)) (q (w 0x9ca025c543085a 0x27fa103c2530552 0x178c0488207012a 0x222c04689fe8123) (w 0x2442e882af056a 0x178c12984db0bee 0x25616a87a28123 0x136c0cb8bab03a5))) (q (q (w 0xa4a0cbc0910bc6 0x17dc0cb8253011a 0x13f40f98276811b 0x23435585e302d2) (w 0x136c2fb8091032e 0x1abc434408d84a6 0x6644d987408123 0x3c12984db0bee)) (q (w 0x2eaa046c725011a 0x14e404641978bc6 0x81e06888ac811b 0x138e2f0841109f5) (w 0x17463e5807b0fad 0x7ec1d5843b11d9 0xe3c198864f0c9a 0xb3c46c860d16ce)))) (q (q (q (w 0x1d0612c888c8d57 0x21a20f8c5e503e1 0xccc31981f9070e 0x1e2e5e28ab5066e) (w 0x12e61bc837b0971 0x156455c8cf703f9 0x6e41c788ea83fb 0x10ec30688d90c5a)) (q (w 0x1ff41d5860d0c5e 0x19441e541b99442 0xcc40ed862c8faf 0x80c5a641db85a6) (w 0x10d438b480f8ffa 0xb541984811827a 0x5662e981589027 0x49a3a1c6770e85))) (q (q (w 0x17ac33f41278bae 0x207e2f288748cff 0x4023b0c4ad0ec1 0x187c18e410184ba) (w 0xa9606f82a484bb 0x1ae218ec3e70aed 0x174c23f457787d2 0x5562f9815488ff)) (q (w 0x8d235cc0d11945 0x1a3413e42358d06 0xe661cc845a84fb 0x282222dc5310985) (w 0x87c69a44c39802 0x85610a877a843f 0xd241f783ad0705 0x153c55c43ad859e))))) (q (q (q (q (w 0x369c5ad8b1c905b 0xf5c1b984591c0a 0x148c102825086e7 0x187c35f42518b3a) (w 0x37ec08546bf8cea 0x224c51248319ba2 0x2d741b948338be6 0xdce00284591b4e)) (q (w 0x42e0858b57126d 0x171449782050a45 0x373449642058bde 0x19d429685750d7e) (w 0x168c1e781e288b3 0x8dc2ae817902be 0x14b422c8ce50596 0x12a441941798cea))) (q (q (w 0xfb400281790cea 0x110c427892e83c7 0x15d413489e70cc6 0x19d441e42698cea) (w 0x141f681790952 0xfb40bc870e88b3 0x1aa43bd483d800a 0x3394354c14902c6)) (q (w 0x9a40f1878f0596 0x1425483ed02f2 0x163400481be908f 0x162c27e8359004a) (w 0x28942d985bf108e 0x78c33a852d107a 0x12a413482cb19ca 0x15f400283ed02f2)))) (q (q (q (w 0x4f426841bf88b2 0x12a40df8675079e 0xe5c35484fe88b3 0x1e3c0df855b08b2) (w 0x12a41348ce50596 0x14b41f6817903c6 0x1ec3df4179800a 0x1dec0a0827c837f)) (q (w 0x236046877a83c7 0x11b408542698f1e 0x37ec3068dd106e6 0x143df81790f82) (w 0x27ca085c3d700f6 0x1c9c3ef4179839a 0x1a2449c43978fba 0x10ec31744598a96))) (q (q (w 0x364091443b8c1e 0x1e9206cc5f9001a 0x48e3d687a30216 0x35f2268caad0361) (w 0x13044da82030746 0x9ba101c7fd169a 0x49c19d458b8166 0xa7c3c7833b819a)) (q (w 0x270c31e82bd0f72 0x1a1c3b384350e02 0xcea2c6c261027a 0x283c327433b8d0e) (w 0xcec3c782fb11b2 0x4f4343860d086a 0x16343d082cf04c2 0x1e8219dc43513aa)))))) (q (q (q (q (q (w 0xa9c13e87b3179a 0x1a1c09e833b0ef6 0x21b43d9807b0f7e 0x17ec14e8687054e) (w 0x176433987c1086a 0x166c128427d8ef6 0x136c2fa816d02c6 0x178c29c8ab90e26)) (q (w 0xa762a285fe84a3 0xcee2518525138d 0x273c07c803f0d35 0x33c294842b027a) (w 0x163624f866e8a4b 0x2d322cdc49f1461 0x149a1d1c3a30742 0xe4c269449d893a))) (q (q (w 0xb140e84527899e 0xcec19589c6858b 0x17fe50a893c8677 0x221a327c6891385) (w 0x15d437e466f861e 0x173c4dd46738ce2 0x79442e469b8eee 0x19dc56541e590aa)) (q (w 0xf8c2388bda8d53 0x2cc056862688e3 0x16e4654462784a6 0x3e42518d228dfb) (w 0x211e12988b8907b 0x347a425c5390fd5 0xf6c1bb8c730d6e 0x2362426c5af07b2)))) (q (q (q (w 0x115422284c50212 0x122c40741098916 0x203e18b8770888b 0x132a02fc23d00bd) (w 0x175414e423d8946 0xb162dc82c4853b 0x1b8a427c0cf1801 0x11846db46e388ca)) (q (w 0x17542a288ee90a7 0xddc2aa8da690b3 0x178438943778e66 0xd9c24f8c8a90b7) (w 0x7f62ed81fc90d7 0x132243ac67904b9 0x119c16a878b8f16 0x119459384c090ef))) (q (q (w 0x21ee17c869c90f3 0x21da3a1c743042d 0x1bfc6cf48778266 0x1bfe17d817f0a66) (w 0x321a021c3b90085 0x2e0c5c9881b1cae 0x4b40988753086e 0x118c1f685fb098a)) (q (w 0x26fc1a2487d8fa2 0x1882442c6890682 0x8fc17385df0462 0x1c9445d82948c43) (w 0x13460bb84d09113 0x1dea11ac2350c75 0xc844e5488b931a 0x32ac3ea4321868a))))) (q (q (q (q (w 0x5fc59d864c911b 0x14e40cb489585f6 0x118c3e6489789b6 0x227634088a69137) (w 0x229e2dc85c1121d 0x179407580e70d35 0x1a6e1298c5881cf 0x9b62458dfb04d9)) (q (w 0xf5c03d8a130f7d 0x1dec41385fb1122 0x22de6b487c0915b 0x4ec442898d05e6) (w 0x1ec3df882b115a 0x209e41385fb1122 0x209c22b85bb0cdd 0x86466e829e88af))) (q (q (w 0x221613e81471af2 0xa7c15e8927067d 0x1d9c0bf8d790432 0x1940988984867f) (w 0x21b43db84610d12 0xa9c23f87b30f7e 0x221419f877b10e6 0x1d9c38087bb0bf6)) (q (w 0x18242a287b90a96 0x1ab43d940658d12 0x19441a85d710e6 0x1d9c3dc84570f1e) (w 0x1a24304854b0a8a 0xd1a032c8270bf6 0x1c9a153c2e70c42 0xef41fb42e78692)))) (q (q (q (w 0xef61888a16867f 0x2d6222bc2c7150d 0x18cc275847f8716 0x2ac1f88c8f0872) (w 0x11844d489890b4e 0x13ac5ac4621848e 0x21744b283f7003a 0x17c42558c488d5b)) (q (w 0x17945e78930904f 0x21b6357861490bb 0x13e2439c4a11065 0x17e457c828d0bfe) (w 0xb6c6d9430d861a 0x1f6c08587ce8bff 0x22b64f8877a910b 0xee01e803b0519))) (q (q (w 0x1f2245cc451126d 0x1dea460c7d50216 0x10c42d048cf954a 0xdfa46fc68d0282) (w 0x976346825d17d2 0x16fc50e8d8106b5 0x1b1c4e8435b8b66 0xc8427c88bb0562)) (q (w 0x165c2ca83e306b6 0x1354267837f0b26 0x12ec1f6883f0e8e 0x27c43aa822f142a) (w 0x1a341a2823b116a 0x9743e0860d11ae 0x50411782bd061e 0x1d543df868d11be))))))) (q (q (q (q (q (w 0x9763c3877a8283 0x2dd2158c93f0ef5 0xfa43ba83cf133a 0x3c1bf823b03e6) (w 0x273c07c8651061a 0x10ac35c89c9045e 0x1ed42fc814701aa 0x1a340a087b30216)) (q (w 0x9743df41418eaa 0xba62c382e905ca 0x97612e813b13e1 0x97612e8e690f7d) (w 0x14221878704d1 0x18e13d87b500c6 0x18c134c7870561 0xc2c17486830f7e))) (q (q (w 0x339448d821480c7 0x9a43da800507ae 0x18c12e86830f7e 0x18e0a087b7019a) (w 0x1f040a0898f0f6d 0x1dea10ac39d0f7e 0x18c3d9821503e2 0x5520f8c6770bee)) (q (w 0xaf423380b10556 0xe743df81f1045e 0x7c609d81410f6e 0x1f0410ac2bd1a2d) (w 0x94c4c680b704bb 0x1efc3d987b70ef6 0x17cc1de4269873a 0x1efc4c78a150f82)))) (q (q (q (w 0x4ec1ce826904c2 0x7c40a087b700c6 0xaae4c787c083e3 0x9a40f8822f0cee) (w 0x1edc09d839d0f7e 0x9a20f8c0630282 0x4ec1ce87bf0556 0x18e0a087b700c6)) (q (w 0x18c18886770689 0x4ec0f882590472 0x8fc12e833c80c7 0xc3c1ce87bf0efa) (w 0x5043db813b00c6 0x7c6598877a80c7 0x1552117c1df04d5 0x9a61c383c719e6))) (q (q (w 0xb2408488790405 0x119c30688d905ba 0x59e0b3858a8213 0x80e3fe864711b1) (w 0x1e92155c4730fa1 0x10a414d42c99972 0xd541bf42e98cfa 0x99c2d48b668617)) (q (w 0x37c3eb84cc861b 0x11442bf43218946 0x275c3db435b8c62 0xef6167835a873b) (w 0x19bc30b82c90f61 0x1e3c51a877b0f66 0x25c2b584130b76 0x1efc29f839d0b6e))))) (w 0x4bc5d30bae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,77380587606836832525320352),(5,1026939476591943827),(8,123709555138708),(15,139102516093015),(19,66800826099900788803485832),(20,990910679572848773),(22,136904567169207),(25,1108019661034135700),(28,571992890830880815),(29,104465886683271),(33,15436669071),(37,77380439974341847350059174),(40,1436703261813415940),(43,7969714098256210960517),(47,12483698833),(48,1008875592206434356),(49,12953510009),(50,2040001),(52,141304223694912),(53,15101190279),(54,8301967182757513920662),(55,549707644132965457773498335366),(57,68726725247041),(60,118780577708301172588511270),(61,16979255381),(62,3726481021160458100742),(63,1153061705292939440),(64,9335178535360133865692),(67,1787976884513071108),(68,609121813219348758730610483232),(69,1031427681043259561),(70,127008962437172),(72,2535541388028047405901083754987552),(73,1153027620231053457),(74,954868682508107837),(75,9445854496752183984182),(76,74357940935338842264133787),(88,139646366089276),(91,117110606307506),(94,139104865656919),(95,2069055869756940962659333069717544),(96,2028401911310838193864330094723078),(107,972895727750643844),(108,69521425950599287018021011),(109,69825297080375),(110,1040450275608510599),(115,959366236566790277),(116,436884902009708561),(126,572010484829118496),(127,81919790997589),(128,118210050556051),(129,12953510054),(130,67103426606785558249357454),(131,12819292332),(132,572025878663118935),(133,123703179010133),(134,4686035998007800537120),(137,1139544859096817833),(139,73751559406503730701779092),(140,572024227247915055),(141,68726724984883),(145,9150598488138068787264),(147,140754200207543),(149,8191336257911895941255),(154,122604070223934),(155,46733271162933),(159,563003284902903825),(160,123708011634809),(170,1148545463832027319),(171,8486430124843791212694),(172,1139547610426122409),(179,103366241132677),(185,139103053717710),(188,138551351550127),(189,9076843046387410395302),(190,609136020865042665324292497545),(192,68726725189692),(193,468430989786751023),(194,3837386691972967055367),(195,127008962699471),(196,4058752127205888040982),(202,8560329705974398263431),(203,1044961022799421613),(207,1035927981732978822),(209,9372085527155850346583),(210,17114341557),(211,17113202740),(217,864790642713690166),(220,4686036000755103023164),(223,8322211925),(229,4648867771589467684908),(232,1103503968993730758),(235,414377898989232148),(236,140754602934455),(237,563017027993190445),(241,15101075508),(242,247727119650816006),(243,12819341489),(244,17531453724441157293981700),(245,16980123829),(248,9445872513896452309044),(250,8302021240249244057760),(254,1139537714687484116),(257,58337164770965571198763100),(258,77078282337941882249027756),(259,127005875388551),(260,68010194893606654997430422),(263,35737148137504),(264,549710667369788644338594611334),(265,77380661434359821083853020),(266,103912372674657),(267,1148544913942167758),(270,77380661420849020725223623),(271,27203819665191654117556273),(273,761165517469425729),(274,468430991934496847),(276,123710025187532),(277,1035946126090887302),(279,490925348289355796),(280,139103590424753),(281,257522056647699677509469937670),(282,633901773896676370963838394561),(284,12953534641),(286,9445746396616225120464),(296,589330793846625478553500041397),(302,139650661326945),(308,4021840612566875078672),(310,314474552673922236670552981580),(311,103366241058964),(316,1153060609606852828),(318,16711950388),(319,1139548160047980764),(320,571992889958408224),(321,53332421566496),(326,104465886920854),(330,1107989974220185750),(333,9445872500154771898583),(334,136904567431383),(335,454896551404675113),(336,4612172457768839995430),(337,16711950505),(338,118210453495986),(339,1153060605781254304),(341,1139533865389334624),(342,139644487065687),(344,118210453495860),(347,628949711360505988119847649435),(348,314470321470442572765213671500),(349,572010483352567863),(354,74357977846845786507894990),(357,126459139006569),(363,463901001746030614),(368,35737685008401),(371,887265758219247657),(372,1139547610023682263),(374,74356280566225577106915463),(384,571987392802971689),(385,314474552378742799696000426038),(387,134702926586022),(388,12953575596),(389,1031444175261311109),(390,4612172442925298786324),(393,118760209039496),(396,118479379365666524575940649),(398,9076811514592278274183),(400,609134509523300706302943297681),(402,1148557009174143191),(405,119860794851527),(406,1148557008100360373),(412,2213848004916915896326),(413,77379554472072916932026528),(415,110016271425549869557055508),(423,139103322169537),(429,534854476883333206077973372969),(431,1121530463137759401),(432,2515276312909971341079932716826660),(436,999917878962151559),(441,563016479982411861),(442,1153060609405583580),(443,123315045737117300424278060),(449,563009333223759925),(450,53332622811168),(452,73753035317191154599231637),(454,1148555359436914863),(458,1153052362061488304),(459,69521647351997886754103337),(460,76775349870719781284741294),(461,5192928284428424283132887354212540),(462,16711999584),(465,69827377635407),(468,3837314625581896466439),(470,574473393843658247406673633301),(471,126457864577158),(472,9408884439714182652111),(473,562985690569449504),(477,1076479072627450006),(478,534854476883333206078308917289),(479,1148557008301646014),(481,140203236565127),(482,9297978721614351212598),(485,123709689569425),(486,562979093835259945),(488,140204712927415),(494,972894631259168916),(495,391843407506776071),(508,68725987065873),(510,15053106167432971141196),(512,73753072152125359902728340),(513,968374535534575763),(514,34088551882774),(516,1139528367697477686),(517,7896071221203576725568),(520,1031444175731146949),(521,140204444541154),(522,4649007398023202455628),(524,999917878962077846),(527,135802303979668),(540,563000534983155748),(541,68725852823612),(542,1121523315036356692),(543,37782953708079374922121269),(544,9113736533434378395812),(546,572025878663061551),(547,139101174472756),(548,1148553160883421371),(549,122060220833975),(550,1099005318041018564),(551,1121523316177797284),(553,70126220505421030774784055),(555,68725651234869),(556,1121531560098963625),(557,463926289976598566),(565,4990064567963310287404147288637574),(568,123709756711093),(571,1013431426824708302),(575,490947339595644932),(578,772468305686171296656277982380905747113042722044642639876),(583,32989308690452),(584,1153045212618424485),(585,255036504018761268568699232277),(586,69822218338743175975985174),(587,866596112242166784197556568142),(590,9445746396066469290144),(604,1144037465621446861),(607,14315123785353289572356),(609,609136020532996765649785241748),(616,3837170492802037260324),(620,16980582615),(622,140204712960188),(625,71335183677961896652873934),(626,3136266277794537988117),(628,1148557009711014109),(630,25995041347460474903633926),(631,28715308972093318854197292),(632,3837377684775725506565),(633,139101174472881),(634,50583239565331),(635,139103322153153),(639,1062977070777794724),(642,1153061708849987756),(644,1764713253186938012756388855562244),(646,99517816225964),(648,468430992672694351),(649,468430992672546863),(650,563000536660934676),(651,139103322218702),(652,68726725288027),(654,113260906021007),(658,15101255886),(659,9445746397715736666272),(660,15101255878),(676,16711999614),(678,1117020816129425449),(683,9408947481311798935702),(690,136904701550761),(692,9408974512256620175567),(696,4501446954583073415221),(699,1108004270018969747),(703,4612140932571314167849),(708,9482747981601068327108),(709,103366241058949),(710,9187491979584291397839),(717,9445746396616225120463),(720,9445746394417000456352),(728,609136323133165828765366542398),(744,1139547059529613432),(766,140754200363233),(767,69827377856565),(768,1139547058119573556),(770,9187550532977523621985),(771,8560329707622524969126),(772,140754200363224),(777,16980386005),(778,12396648917279309037584),(779,9371508992729892266037),(784,4612122914324514005045),(787,1107994922022510741),(788,118757994430596),(795,37782363340203724858834988),(798,136904567431384),(799,1153060608667254972),(800,116011228913830),(801,131401304367238),(804,4648867771589668995111),(805,77380587539208613629698068),(807,136902151209120),(808,9076811514592278274198),(809,77682892848727232232439986),(810,1040432131183337622),(817,1153061708313116862),(818,1121499673590669476),(822,1148557009711014095),(825,9408961001457939103841),(831,136904768676021),(834,8449613206687674122437),(837,136904768757953),(840,213856219611140),(841,53332153114644),(842,572025876515315744),(843,9445872507300859060397),(844,218254266122244),(845,117110270763172),(846,213858904293420),(847,216057927548972),(848,1153061709118496958),(849,224851335888900),(850,81919790981188),(851,9408884439714115485872),(852,9408884439712974512304),(853,4686036000755103023157),(854,309512818251485001538230124564),(855,563003285440143392),(856,3252503),(857,25994192765705135744663556),(858,1153060608666992819),(859,3350807),(861,8449622214436684669076),(863,140203236532443),(864,139101174489277),(866,3350821),(868,135255031472307),(869,8302007727800557510816),(870,1153027619962585248),(871,1139538264443338916),(872,1121530463137751209),(873,73752998423698609201070285),(874,217707194990636),(875,1040453574210543748),(876,222105241501740),(877,224854020571180),(878,2361444477154332344336),(879,1153045214095122592),(880,1153045214095122625),(881,14942425702990713929806),(882,140754602811564),(887,77078356160943122526535734),(888,8523368657785120546951),(890,3219781),(891,1108003718115508390),(892,8781695141205171814550),(893,1026867448311619625),(894,116010624778388),(895,4503229787092090940668270696914985),(896,136904701575361),(897,3285319),(898,4685936901221664596009),(900,6715186856612164182057),(901,216060880781411),(902,217709342736460),(903,17114325164),(904,16980582631),(905,1099008066954502308),(906,3318097),(907,118759538032776),(908,140754200355045),(909,631423777459952433327488295118),(910,3318111),(911,1153060607526371541),(912,103910358917182),(913,999917328870719671),(914,125906363785349),(915,463926291520200745),(916,567041827846159105529970335794),(917,3837377668281373466665),(920,140202833797265),(923,125352446599209),(924,1139538264174731440),(925,999917878962176183),(926,18135842856281025699545094),(927,140204712845493),(928,860288146155643045),(929,1148544913942167745),(930,9445804950009323200717),(932,1153045214162182304),(934,210474894029341685010047090692),(939,1148555359436914881),(944,16711901399),(945,1148557009174118615),(946,140204712845519),(948,584377824726676274136057512110),(950,1148539965200146604),(951,67626274054214),(952,1148544913472233662),(953,4464575966839121977352),(954,118209782268051),(955,9002984002601855557765),(956,990910679572619397),(959,15503990999),(960,1121518367771648213),(961,140204712829133),(962,73752592523266991143714902),(963,8389304373),(964,118761685786760),(965,309514329667076999896604573728),(1021,110016861721360227189096492),(1022,69827377741886),(1023,51682885672982),(1024,67626139820100),(1025,563009333223923780),(1026,69825297276990),(1027,1071984270166614182),(1028,1153061708313116883),(1029,1148518522240204950),(1030,860244157368016937),(1031,140203236507841),(1032,136904298651784),(1033,68723839320112),(1034,17114521813),(1035,12147925126),(1036,73753035317191154129739940),(1037,1237124),(1038,9799082121),(1039,117110606307475),(1040,1134995625105686592),(1041,123709554868360),(1042,495453140528439366),(1043,1148538315999994006),(1044,14563606612),(1045,14563606624),(1046,1099005318040944749),(1047,990910679573217461),(1048,2576175541549510750351607013744722),(1049,1153061707239055532),(1050,1153058410180837502),(1051,140203236565158),(1052,71335183677954199131553924),(1053,124807321936022),(1054,8302007728897048887431),(1055,14563410004),(1056,14563410006),(1057,972859992011702336),(1058,140204712976565),(1059,968374537346662550),(1060,135255031472338),(1061,1135035214705164388),(1062,314462765019928638537383469100),(1063,1108004270019068111),(1064,9445881521098123124919),(1065,563003285574426692),(1066,32989040255012),(1067,387322213545590788),(1068,140204444524760),(1069,1062976521022120100),(1070,65289927318511757412171910),(1071,14295408692),(1072,9999908916),(1073,1116974629257904180),(1074,1153060608197492924),(1075,139104663568468),(1076,3320765255823988736044),(1077,1040455223410811063),(1078,101554380970547025157554192),(1079,1153058410180837559),(1080,16712114228),(1081,9445881507353757933740),(1082,1148541614736023735),(1083,563003285775695937),(1084,563017030140936269),(1085,14351859657960319279148),(1086,67707741920100840788115541),(1087,140754602696880),(1088,120960709206197),(1089,1148522370866495638),(1090,9371959417022582866041),(1091,136901949841586),(1092,1108011415166705845),(1093,140200685862964),(1094,9408979005958091751510),(1095,1153060607593390268),(1096,14563606614),(1097,140200551833772),(1098,4685968447310448222249),(1099,127008962420909),(1100,1044941227764777096),(1101,1135023662652203101),(1102,9335065933273479381197),(1103,69825498669118),(1104,972895729294057607),(1105,1139534415481462938),(1106,4058752127206894788649),(1107,950360138837049492),(1108,1148518522441482390),(1109,46733808001044),(1110,1153027619761160244),(1111,76171329511625752231428244),(1112,1153060608667254963),(1113,8560158544446727987336),(1115,1143983031339114558),(1116,121504558719084),(1117,12282159236),(1118,35737685082132),(1119,35737819324436),(1120,8486515701484524347494),(1121,68727664812085),(1122,14967038078),(1123,454896551270359060),(1124,1121531562716569781),(1125,32989040254996),(1126,1121531562716496053),(1127,1148539963723669556),(1128,117107988676740),(1129,14295408774),(1130,130300517253180),(1132,69827377725500),(1133,571992890495352870),(1134,68010194893611054185111712),(1136,572025878327337013),(1139,105007051849766),(1140,572010484829143110),(1144,38387195238940657437827113),(1146,9445881522749001547998),(1149,8560320698775009263749),(1150,139100905971886),(1153,572010484829167686),(1154,34088551882790),(1156,130300517498972),(1157,468429892288651341),(1158,130300651741276),(1159,9076897063191639670932),(1161,3837377660034230853670),(1165,53332018872373),(1166,69822679752751),(1167,752170961121763378),(1168,752170961121763381),(1169,563017029805154357),(1170,9445881521099734106327),(1172,9445602264932790042685),(1173,77380034150470326601253037),(1174,1153052362061512877),(1175,140204578291884),(1177,1108005919353659542),(1179,69827377856604),(1181,4686035998007666155573),(1184,604184865318429912086008791125),(1186,563017029335531597),(1187,97311141642272),(1188,9076653868811292082326),(1190,1098981675453816996),(1191,69827377668156),(1192,68727664713781),(1193,1040433780048076967),(1195,105011884277870),(1196,125350030385157),(1198,68725315903508),(1200,136904768676053),(1201,4058752127206357917734),(1202,563009333223923732),(1203,68726725247027),(1204,68723839320096),(1205,68725651431484),(1206,563000536661000252),(1207,136905708339413),(1210,69825297104947),(1211,53332622876704),(1213,122602056810528),(1216,30240126844950),(1217,972894630118334624),(1219,140754200477925),(1220,563000534983155732),(1223,69827377766453),(1226,1121523316177813670),(1228,9076811514592278274246),(1229,972895730301067411),(1231,140754200363223),(1233,9408965501208202059959),(1234,68725181440053),(1236,563017030140862524),(1240,9003038032051945513128),(1241,1107994922022486151),(1242,38387490413869084560539692),(1243,68725181653069),(1245,9002983985007522218117),(1249,140750441906336),(1250,9445746397715736682656),(1252,9445746394417134690464),(1255,118757994446981),(1256,9003002018649834406021),(1257,136904567349431),(1259,16711999713),(1260,103366240837765),(1261,126451958226985),(1263,9076843046387410083975),(1266,124807187701924),(1267,1153061709118496990),(1268,124806717800596),(1269,118211795779765),(1271,140203236270257),(1275,9445881521099733713007),(1276,1107986125795221654),(1277,9335183005420965167254),(1281,1148518522441531542),(1282,544992186539229222),(1286,1153045212618424492),(1296,69827377872958),(1297,1135007166018068534),(1298,9445881518899099844780),(1299,1135033556780195901),(1300,16911966269),(1301,17114259637),(1302,1153061707843354796),(1303,9261364533069014925476),(1307,1148541614803321039),(1310,1098981675319574661),(1312,4612172464368527310884),(1313,3136320334185749331972),(1314,9076766473646993752159),(1315,31131979875570177766735876),(1319,4058752127208773836841),(1320,495452590638030889),(1322,490942942623146004),(1323,47832917008403),(1325,53332421550148),(1327,572010485097603104),(1328,140204712845502),(1329,1153061709319692478),(1330,9445881522747390746814),(1331,106115690905654),(1332,121502545199136),(1333,1148540514956067020),(1335,140204712845505),(1336,1026918033095172228),(1337,3837386691973973729321),(1339,14967038156),(1343,4648867771589669011500),(1346,972895730905170070),(1348,8389361723),(1349,9408965508355497582782),(1350,14429642884),(1359,1153061709319749815),(1361,1148557008100319422),(1363,3837386676580274069545),(1368,68725651152941),(1369,563007134804648013),(1370,68725651284027),(1371,468430992672219143),(1372,1099008066954502340),(1373,77380661429843023692267622),(1378,77379185420048368298098742),(1379,1135029716073300092),(1384,468429892825489444),(1385,968378385771675814),(1390,141295700901952),(1395,572024229395554336),(1396,572025876515348512),(1397,108312969494662),(1401,1148555359436914878),(1403,1148557007965880501),(1405,58337607564899076342235230),(1411,1035953266741813289),(1413,68725651497020),(1414,1819489987478298665),(1417,140204712566957),(1418,563005484933161020),(1419,1148557008100057269),(1421,314465183056012789434441646124),(1423,9335151509363249086651),(1424,972895730703843460),(1428,463926292258414633),(1429,73752887684684622807072900),(1430,1153060608197230779),(1431,572025878461554743),(1433,68725987065888),(1434,633902378211985201893505482950),(1436,68727664812097),(1438,1004420928631717972),(1439,1121517267924459668),(1440,563003286044188704),(1441,140202162446517),(1445,8523395679932774531204),(1446,69827377872990),(1447,9445881521099733713071),(1455,68726255427661),(1456,463906499438460975),(1459,563017030878896181),(1460,131407076188294),(1462,123709890928846),(1463,140754200223925),(1464,4021840609816753848364),(1465,53332622876737),(1467,1044961021390258340),(1468,8560320698775009042565),(1469,9076770962401871954055),(1470,139104933036248),(1476,140204444549336),(1477,609136020532996765652402487430),(1478,74357424381469331744276614),(1479,74357424381469327717720198),(1480,10134626441),(1481,14496702599),(1486,136904567333047),(1487,118757994430599),(1488,3689691126247949647876),(1495,140754200461543),(1496,136901480038575),(1498,17114800357),(1499,9076770979996407218326),(1501,1121527164602982497),(1505,563003285842878496),(1507,9224493560170953719986),(1508,9187469459386929922181),(1510,69827377668161),(1514,69827377725505),(1516,1153061707239112879),(1517,1013430876733325493),(1521,549493036112338997),(1522,123709689569484),(1523,9445881514501254799550),(1524,1153061707440578750),(1525,46733606690866),(1526,46733606707253),(1529,140754602696873),(1530,17114341545),(1531,118760209039508),(1535,140750441922748),(1536,9076770979996205965462),(1537,1121518367436087446),(1539,571992890830938144),(1540,9002984002601856114836),(1541,1121499673456427156),(1545,139104932921559),(1548,17114800359),(1549,4686035998007800373303),(1551,106115489988780),(1552,68723168157716),(1553,1153061707238989887),(1555,1130525566757953671),(1560,118209647952019),(1561,77380661308244735987212496),(1563,9445804952206936891567),(1567,999887088542466111),(1568,81917643251765),(1569,53330676531260),(1571,9076622340864584368191),(1574,123709689569486),(1575,7932955736241568268438),(1576,140204712960220),(1578,1148524020133838998),(1582,118760477474949),(1583,136904768659639),(1584,1031424932129833108),(1585,454893802491289620),(1586,468412297619251205),(1590,1040435979809603750),(1593,38386715538020300621275180),(1596,563003285440069692),(1597,119859586490514),(1600,633902377325937933076073472041),(1601,67103426629303556386209934),(1602,563017029805056045),(1603,74961665921338909939384468),(1605,1013431976379072695),(1607,563000534513369133),(1608,391858251249369095),(1610,572010484829167638),(1613,105007723020320),(1614,121504558719036),(1615,68725987065921),(1616,1148541614467629239),(1618,9445881522748867059900),(1619,1139534415213011125),(1621,140204712976574),(1622,1148554810687914216),(1624,9261373532570748764310),(1625,631423777755100336306609701014),(1626,1153045212618539184),(1627,1121523864859746468),(1631,122606351818844),(1635,16711999701),(1636,563003285440184340),(1637,74961665921338909939367959),(1639,140754200363221),(1643,116561924366501),(1647,544996034964398118),(1650,126455112474729),(1652,463926290647785513),(1654,454892702778163205),(1667,116560313360519),(1670,47832447107091),(1672,14315123789751604518916),(1673,972895729160028307),(1674,1013427027099844741),(1676,106115489956009),(1677,9408852905719624155286),(1678,563017029805154349),(1680,999917878961823879),(1681,999917878961578119),(1685,119311306784854),(1686,136903760986196),(1694,81073589989720068),(1697,572017632325853246),(1701,999917878961954963),(1702,454892702778335252),(1703,1044931881915957381),(1706,8191327264454791561351),(1707,118211661512887),(1708,67103352950438941372235908),(1709,247606143699950350403966746630),(1710,105565801316527),(1714,68725181481013),(1716,572025878663061566),(1719,9076870068535266394247),(1721,463904850171043881),(1726,4095636594410358423596),(1727,116561924366485),(1730,127006345191605),(1731,8191336262859966857351),(1732,972894628239032467),(1733,972895729294246024),(1734,572008833883758630),(1735,38387232159450402621153321),(1738,118208238616712),(1743,38387232159441056772317225),(1744,123709488275639),(1746,3173087706696638316548),(1747,68726725238869),(1748,122060287959238),(1749,1004372540053184550),(1751,126457663250599),(1753,69827377856572),(1754,454896551270432809),(1757,572024229798355023),(1758,2109625644049131898388847865774084),(1759,1148524020133937302),(1764,1819524072808636460),(1765,35738289143825),(1768,563017029469773901),(1769,103913848496181),(1776,2398355985748178935849),(1777,65289853454952273038524448),(1778,68725986828350),(1779,53332018733109),(1780,105014568083509),(1784,468400752277233669),(1795,563017030409134125),(1810,572024230267854903),(1820,35737684967444),(1821,454899300049428500),(1823,382836208453361669),(1833,292763115857453076),(1844,16980123831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ebc04b853f133d 0x25c34487a0812f 0xf1e49d877a8593 0xe74164878f04a6) (w 0xce40b80328887 0x17a401989230ef5 0x1e3c103839d08c2 0xcc2ec83c68067)) (q (w 0x110c1ce860d0592 0xcc66387b28067 0x25c33d87be8067 0x25c33887c10066) (w 0x150c34385fc8067 0x81e2ec835e812f 0xfea164c2cf1195 0xf1e2eb83e1084a))) (q (q (w 0x1f120fbc1f7017d 0x25bc46c868708ce 0x10962a185e9059e 0x1c6430489210095) (w 0x15242a18033084a 0x10962458c9e8097 0x81c6968c190f82 0x12c3bd88c90f8a)) (q (w 0x17a44b785430bd2 0x159421e404b8a86 0x17a422c404b8096 0x10f44c7877a887b) (w 0x5643e68c190f82 0x12c3d1868b0f8a 0x150c2f4896f0a86 0x56630685708097)))) (q (q (q (w 0xb3c0ac84e110a9 0x1cb43858be282b3 0x17ec11181590a6e 0xf5c01981a10a0e) (w 0x56660c87c10c1a 0x5643bd882b040d 0x17ec04b87d10f4e 0xd7a04bc0650096)) (q (w 0x174c03d87d1086a 0x25e02580970f7e 0x12c23088d90a91 0x1943d082d5012e) (w 0x56601a84ec812f 0x25c103c7110f7d 0x25c2a1867e812f 0xbec09a84168447))) (q (q (w 0xa1c0ac828486bf 0x104c3e04159848e 0x148a209c6d10b6e 0x16dc12385e9123e) (w 0xcc20985430da2 0x32409a8b4a887b 0xd7c28f8d4f001e 0xbec21e856b0b22)) (q (w 0x16dc2dc81950826 0x1dec21686d10c12 0x150c01985e90446 0xaf463c40c9812e) (w 0x23c3218120826b 0x273c07a805b001e 0x33c2b5895701f2 0x106c2418b41025a))))) (q (q (q (q (w 0x1ebc3e0860d019e 0x12c2f487011832 0x16dc0ca85d30b72 0x25c21686050da2) (w 0x1e9a025c0c90a86 0x1c0402580c913ae 0x2f9a025c097085a 0x176430140978b02)) (q (w 0x361c09589948193 0x4ae1678de08243 0x91c26883df00f9 0x21743bd407d82a2) (w 0x88e0678a84832b 0x4aa1afc0650f41 0xd642c4441385f6 0x14ec2f4871912de))) (q (q (w 0x194a21ec39d1776 0x302a221c5830a1a 0xad4157812501da 0x74c12a8099178e) (w 0xfac22184b90af2 0x5bc466871912de 0x175425d804b0bd2 0xe745dd853b09b6)) (q (w 0x1964090409986f6 0xfac5e386230cb6 0x159c0b4825f09c6 0xcc13d8099039e) (w 0xe745dd853b09b6 0xdec1bc80cb001a 0x3440c844e801b 0x9ec2f4846b087a)))) (q (q (q (w 0x1754312804b0066 0xe745dd853b09b6 0x34004846a801b 0x17a426d853b1776) (w 0xe74025803304f6 0x12c3b58db50f72 0xd7c1678033048e 0xbec33987c08013)) (q (w 0xd7c1ce803305e6 0x2244466400d8a7e 0x17ec29f80090ef6 0x306445b40098bd2) (w 0x19fc0068009073a 0x310c1ce40098a7e 0x34004877b059e 0x84a004c20706be))) (q (q (w 0xb543d2400d8cd2 0x1e8c03d87a48067 0x74410e82c48097 0x44413340998b6a) (w 0xb54123869511b2 0xde424084ca8197 0xbd443d412186fa 0x7462f58998824b)) (q (w 0xdfa103c73f0ef5 0x87624e86cb0e92 0x1dea12fc41107f5 0x154438642b59306) (w 0x29464886991ab6 0x18cc2d3860f013e 0xb6c647862f1196 0x6943bd42c5848e)))))) (q (q (q (q (q (w 0x18bc1cf876e834b 0x2fda1bdc2db058a 0x27bc43f439d819e 0x167c3058908873f) (w 0x28f43bd43eb8cba 0x13542528b6c887b 0x126c267444389a6 0x110c1e48b6d06fe)) (q (w 0x13cc1a044438b42 0x13ac1fb4341868a 0x1ff46398302868b 0xe8c24684c08607) (w 0x116609e8442889f 0x2ae2235c3cf1139 0x11ce2f085590822 0x12062be8c370cbd))) (q (q (w 0x1dea24dc4b50a09 0xb3c4c444b996de 0x10841ea8cc88997 0x15e09c8056899f) (w 0x134e1be84ab0e35 0x131212bc2570ef5 0x16d4517445588aa 0x13862f086d289ab)) (q (w 0x350c402850f11d1 0x5760ae877a89c7 0x1dea138c2710ef5 0xa543bd427584ea) (w 0x9ce139877a852b 0x1dea16fc2df0ef5 0x9dc3bd42e585ca 0x9be137877a84ef)))) (q (q (q (w 0x1dea05cc2610171 0x2cc3bd40ad815a 0x13b62ef877a8167 0x1dea279c5e50ef5) (w 0x5843bd44f98bc6 0x94e129877a82c3 0x1dea178c26105e1 0xb8c3bd425584aa)) (q (w 0x58e0b1877a85c7 0x1dea0b4c1690ef5 0x9840b7416d82da 0xbae175877a82df) (w 0x1dea282c82f0ef5 0x25343bd450d9166 0x14de332877a8a1f 0x1dea29dc90f0ef5))) (q (q (w 0x28ac3bd453f93b2 0x15264f5877a8a87 0x1dea2a8c8af0ef5 0x280c3bd456591fa) (w 0x16064fc877a8ae3 0x1dea2c1c9bb0ef5 0x27a43bd458793ca 0x16464d8877a8b13)) (q (w 0x1dea2c9cb170ef5 0x2bdc3bd45959626 0x2e005877a8b2f 0x1dea2dacb430ef5) (w 0x30c43bd45b797b6 0x1756653877a8b7f 0x1dea2ecc8170ef5 0x22043bd45df98c2))))) (q (q (q (q (w 0x107e20f877a8bc7 0x1dea2f2ccb70ef5 0x98468345e99a26 0x1816392877a8bfb) (w 0x1dea311c2611ab9 0x22a43bd463193f6 0x6ce0d9877a8c87 0x1dea196c32d0ef5)) (q (w 0x22c3bd4117822e 0x1106220877a8117 0x1dea323c8450ef5 0x9840d140b7816e) (w 0x44e089877a8347 0x1dea130cd850ef5 0x207c3bd46538cfe 0x65e0cb877a8cb3))) (q (q (w 0x1dea238c4710ef5 0x211c3bd425184a2 0x197e37e877a8cb7 0x1dea2c5c58b0ef5) (w 0x22243bd46278c4e 0x19a634d877a8ccb 0x1dea337c87d0ef5 0x7ac3bd42a7854e)) (q (w 0x19ce453877a83d7 0x1dea0b3c1670ef5 0x225c3bd40e781ce 0x326064877a8cff) (w 0xd361a688ab19d9 0x1452345c42b09a5 0xe4427f469988da 0xdfa1c8c55b0b46)))) (q (q (q (w 0x119c162469b872a 0x12241bd84c0858b 0x97a162c467058a 0x97e21183e10bc2) (w 0x36a21bdc5890a01 0xe1458d46b9896a 0x1ff422e82b8870b 0x236215cc8d91442)) (q (w 0xae616a82b908de 0x19720a1c1431115 0x187e2f8861f0956 0x197639d80d50ce5) (w 0x1b1e2d985c304e9 0x1ab64b28a550d59 0x215a09fc131027d 0x16bc1ed8289030a))) (q (q (w 0xd0436089c2830b 0x1b1c06443418d06 0x1b2e21a863c8d83 0x333c36085c10801) (w 0x1b461f28b2a8d83 0x56442a8125097d 0xeb463c44bf8156 0xeb623084cb059e)) (q (w 0x1f4a369c09d1841 0x10dc5cf46fd89ba 0x93c0614701801e 0x2a9c46d828b006e) (w 0x35f4358817f0a66 0xdfa01bc2fb0daa 0x11c17643e387c6 0x15740b484fe808f))))))) (q (q (q (q (q (q (w 0x1ac646a84fe85db 0xc3236ac677169d 0x122c084430d859e 0x116633a84588213) (w 0x1152385c67517d1 0xe8464f4487890e 0x18bc30784c910ee 0x32386c4670c1f)) (q (w 0xafc247400d8bce 0x21a431b8b0a8e23 0x19d43a2837e8e33 0x1c6e29c85750d7e) (w 0x1cea392c08d04a1 0xc741b7472d8856 0x7462f5842903a2 0x192a18ec0a903ad))) (q (q (w 0x192e0548beb0b5e 0x746004837d03a1 0x10121bec56f1441 0x12fa01ac905006a) (w 0xb3c2658247191e 0x12fe2d48c8e880b 0xd02265c3491059 0x306c0df43418276)) (q (w 0x1a9635282768e7f 0xb3c1c1843f18f1 0x2ac1a6443f88c2 0x11ee23d888e869b) (w 0xd3c3d9807b0f69 0x58413744f789ee 0xa445d86728e8b 0x16de334885f0b6e)))) (q (q (q (w 0x1d9a24dc5f10935 0x11844b2408b8116 0x1d1e17d86aa8ce7 0x226a1e2c3c50f21) (w 0x1ec3ed474988ce 0x42c3c947558f9e 0x2dda3b5c7950f22 0xe723b7c37f0616)) (q (w 0x12e23bdc85f084e 0x7143b346898d12 0x1f5e059839c8efb 0x17a23edc7b51082) (w 0x1ed43ed800f1082 0x95411c47db8276 0x205e11f8766900b 0x20f240cc1630ecd))) (q (q (w 0x1edc0a3842b01a6 0x1d7a3edc7b50fb6 0x1314260820300ea 0x1d610c805308ce) (w 0x1d603a85d90739 0x120c69187d7001d 0x14fa03ac5e900ea 0x18943a447d784ba)) (q (w 0x2ac454486dc903f 0x1c43e0891d103e 0x109c3eb832700ba 0x173c139407180ea) (w 0x107c21086dd8b72 0x236410182bd0906 0xfc3e086250e92 0x109c07780eb00e2))))) (q (q (q (q (w 0x69409d821900ea 0x1f1a038c7db0f6a 0x7a46f881530a2a 0x18bc319861103be) (w 0x9d415e84f908ce 0x2b412b877b04de 0x1f5a03ac1490106 0x2c2075c13b1116)) (q (w 0x9bc21082bd096a 0x54e06786c70cbe 0x23641d182dd1af9 0x1f042608b4d01b6) (w 0x3bc20c86b90906 0x17401f846702a6 0x3a06dc0eb019e 0x3ac06d805300ea))) (q (q (w 0x6d43b9814902ee 0x1f6c3da8071036e 0xd62038c767009a 0x14042ad80250ef6) (w 0x276c27c84db0e26 0x9d2012c52d0e6e 0x1d9a03ac0ad04ae 0xadc2df4025804a)) (q (w 0x3c0a1825707d2 0x136c2fa89df00ba 0x8c39b89db09f2 0x1ed4038852d004a) (w 0x1e3a011c6250ece 0x8e3da80230562 0x2312012c2e502cd 0x18ac28881e10606)))) (q (q (q (w 0x26dc2d385ab07b2 0x130404e851507e6 0x904101405d8906 0x1c60988b3d0ea2) (w 0x131409687bb00ba 0x217c23387b519ca 0x1c202ec4830fb6 0x1ed424184c5025a)) (q (w 0x1c63ed885f08ce 0xfcc46283a31099 0x13044b2838703c2 0x36e04e85150906) (w 0x1e3c06981990cb5 0x36c05680b3001e 0x119c3da805d00e2 0x189c267405d8fb6))) (q (q (w 0x1e3c069809d0bf2 0x1c63ed87b50bb2 0x1eea06dc44f1099 0x10841ae836b14e6) (w 0xf5406987c10be2 0x36c00783f30b56 0x7841fb838b0f6a 0x25941f985a70c5e)) (q (w 0x13e455c40db8fb6 0xd2406d873713b6 0x1c44b2854f07ee 0x119c05680b3013a) (w 0x1d9c02e88610fb6 0x17409d8d9480bb 0x1efa011c7b50046 0xa9a011c02303d6)))))) (q (q (q (q (q (w 0x5b42c5405d8d06 0x36e5fa802280e3 0x3ae059825d0e89 0x36ec01789591485) (w 0xfcc1fb860d1566 0x1f043dc87bb001e 0x9bc04e80ad10c2 0x15042a380b1057a)) (q (w 0x119c06d80eb1132 0x307a075c7db0046 0x4c623380b1057a 0x8fc075814382ba) (w 0x3ae3ed802301b6 0xb2c4a982df183d 0x14340e281c302c6 0x8c11f80eb0a5a))) (q (q (w 0x1efc276811281d7 0x9ba075c02301d6 0x44e056823f0286 0x8fc08982e50261) (w 0x1f6c06d800f0f7e 0x8c075805900aa 0x1eca011c13b00ba 0x8c3de405d88c6)) (q (w 0x36e06a85808047 0x8e3da86890045 0x3dc01f86dd0839 0x640d740eb81a6) (w 0x44e42981be8033 0x43464a812d1995 0x1fdc20383ed0976 0x95411c8afa821b)))) (q (q (q (w 0x8c245813b016e 0x1fdc30087f50c1a 0x50e20387008263 0xad43e08d69107d) (w 0x8c12b814307da 0x4ec19e82f3004a 0x2dc00f87bf183e 0x8c09d8a710286)) (q (w 0x57468c414384de 0x201460f415384de 0x50c27c816904e6 0x321a0a1c15304de) (w 0x4ec0a18659018a 0x8e20a1c023080e 0x3ec21b84f30b22 0x94038853f183e))) (q (q (w 0x8c203813b0286 0x434011402582a6 0x4c43e586010f7e 0x69432780250fc2) (w 0x1b32012c1e30276 0x4ec01282df05ca 0x8543df40718cee 0x1c43e08025088e)) (q (w 0x12012c1e30f6e 0x218401240718a66 0x9404e895c821b 0x1d9a011c023037e) (w 0x8c086402580aa 0x1565f987668047 0x1d9a086c54b0ecd 0x119c31941318546))))) (q (q (q (q (w 0x1a438f414385b6 0x58e0e0876682a7 0x12c41d885c50ead 0x66625a880e82cf) (w 0x24120d2c677073d 0x3542b841b783ee 0x18642f889248383 0x77e1d58d7c838b)) (q (w 0x16a44ba81e39c4a 0x1d6c085875083d7 0x45c42f812f0ea6 0xc7c14985b30bda) (w 0x94c029803b007a 0x1ac1938525019a 0x12ec085884080a7 0x17445e687f4822f))) (q (q (w 0x218408bc1170fee 0x3c407c881110be 0x4b4035852500a6 0x45a029c0cd0a86) (w 0x1ecc21a842b0862 0x14c2ec80110862 0x14e09987b70a86 0x102208bc68108f5)) (q (w 0x30ca0fbc793003e 0x10ec22a42038cea 0x2b9c2438b1a842b 0x8fe2fc8c468473) (w 0x95e2f880cf0aad 0x8a12ec4b306d1 0xde427042738152 0xa9e2f884d28547)))) (q (q (q (w 0x1b52006c5d30019 0x37440df42dd862a 0x3661f480d885bf 0x1a2a181c67510e5) (w 0x17b45bd43158be2 0xd6627c837a867b 0x2621b4c373037d 0x183408c40998b66)) (q (w 0xc862fc83208233 0x142211ac6830469 0x8dc3b3414f829e 0x5760ae8766846f) (w 0x1d9a1b5c5470ecd 0x15043b343738a7a 0x8b6116876686f3 0x1d9a02dc05b0ecd))) (q (q (w 0x5843b3405980b2 0x62e0c5876682c3 0x1d9a0c6c18d0ecd 0x64c3b3418f831e) (w 0x57e0af87668327 0x1d9a0b2c1650ecd 0x6f43b341918322 0x6ee0dd8766837b)) (q (w 0x66a0e1c1c30ecd 0x6840ce419b8342 0x5c60d08170833b 0x90a0b7c1a102dd) (w 0x93401b41a18342 0xdee2a789668487 0x140427d81ef02dd 0x7be15e885482df)))))))) (q (q (q (q (q (q (q (w 0xbc21c3c31117fd 0x82c0cd42a98552 0x2de12980b685e3 0x140a1cfc03110ad) (w 0x16bc1d443a38bc2 0x32b2119c2650466 0x7fc0f543a98bce 0x7ae143828b049a)) (q (w 0x13241d0843b0f15 0x146449b841483ff 0x389470381ea850f 0x3a0f5c60d05f6) (w 0x1bda1d5c0590eea 0x13cc13b43d58bf2 0xf660c8800e84ef 0x1484295819b06f1))) (q (q (w 0x66e4f385750b8a 0xfa600480650f55 0x74a1f9c2370ef9 0xe0a204c237045a) (w 0x10a42c6438388c2 0x10a602c8d14883f 0x3a21bc0c71b11 0x16c221dc7170076)) (q (w 0xa3414982f30b9a 0x17dc0c984950176 0x113e012800e888f 0x7c3d944558e2e) (w 0x121e012878888f7 0xf845db8c0102ad 0x16c07c41578bf2 0x274446883fe892b)))) (q (q (q (w 0xef629a83bc899f 0xa342dd86570c05 0x10741b78daf1366 0x179c00480d50e76) (w 0x34840ce436f9802 0x17244fb8cde883b 0x17cc62a8dbf02ea 0x3540ab44d38622)) (q (w 0x5e40ce828e82af 0x94c05b8b7b0aa2 0x13cc42f80230be6 0xa3e1668d6482f3) (w 0x15ac2d688e71515 0x13860bf88a514e6 0x2e22280c1610cd1 0x19dc02a4503821a))) (q (q (w 0x14265c58bb680ab 0xdcc26d816511f5 0x14363c487a682cb 0x4a2288c8a10f11) (w 0x152228cc4190086 0x36ac37f452186ae 0x32442f86c08a4b 0x19ec08686088193)) (q (w 0xed61da8dae8a7b 0x14fe059816104dd 0x2eda284c3e10a11 0x241f08b8d007e) (w 0x64c1d545418bd6 0x152e279853a8a8f 0x3e42a8c02511a5 0x67c0b1455781ea))))) (q (q (q (q (w 0x1d040e1419f8efa 0x74a2b8c28d0526 0x224c12c828d0316 0x20642ef458b9016) (w 0x16460c981028b1b 0x26e1f282b70135 0x3c215bc2fb0371 0x6dc060405b80b6)) (q (w 0xd41988a5716c2 0x3c617c82471bc2 0x6de0c983790385 0x10320e1c2c7091d) (w 0x2dc21d2c40f074a 0xdcc30343e5871e 0x15c40b1440d8326 0xea608683a8891f))) (q (q (w 0x13ba1bec2fd06f9 0x19344128b4d0a26 0x13be30684d7136a 0x1f943d381990fbd) (w 0x5d440b81ba8333 0x2a3414482d700b2 0x6ee01182470176 0x17843ee829f00a9)) (q (w 0x209c600837f1812 0xaf42f883e1084e 0x2a43e245138046 0x2740a481bb0a26) (w 0x1f7c12388cb04ca 0x52601182bd034a 0x1f743e284110745 0x8c13384d304e6)))) (q (q (q (w 0x36fc12283111076 0x12ac25881ed03e6 0x96416e885103a6 0x1e5406a8dbf0b92) (w 0x17c40d287df0292 0x20543e24149857a 0x1e520ddc023134a 0x1f8c0a481bb070e)) (q (w 0x1f8c10382aa8293 0x15941c984808377 0x18642af8ca50c72 0x124c71d41ed89da) (w 0x1f741cb8db519be 0x1f120f9c2cd0fbe 0x7cc628864b08ea 0x35cc3ca883303aa))) (q (q (w 0x279c2b582f30fbe 0xaac255861f14ca 0x192c3ee41f38c32 0x1f140548e3902a2) (w 0x1d940f9837f0f06 0x1f8c3d381bb0556 0x7ce13d8ac48377 0x1df212cc5750389)) (q (w 0x63401e81d302ba 0x636563880e807b 0x9964cd83b51a95 0x5ee1bc818f02f5) (w 0x335a0c7c17f12c5 0x102427d86cf0e72 0x219413c82af0b8a 0x9ce1b585db0ab2)))))) (q (q (q (q (q (w 0x167a155c6270cb9 0x6862c286970342 0x3132157c5590e49 0x10ac18a8203146e) (w 0x157411b85a285bb 0xc721c3c83306d6 0xf240904393859a 0xdac40c84fe8243)) (q (w 0x1a9c49682048747 0xd5426a42058aea 0xd1a0b5c56702d6 0x202468d4347828e) (w 0xa2c1ae856b0176 0x12840bf8c81031e 0xf601e81bc86ab 0x205c354839517c9))) (q (q (w 0xed62ba86bf06f2 0x66c29580451a35 0x17142ba88090bde 0x167a022c4a113ce) (w 0xdfc0cdc3cf0ac6 0x346a022c04506ce 0x5ac00780e1008e 0xc0c2b187690a9a)) (q (w 0x2f6406c85c70b92 0xf3c2f984a11346 0x21d4188870b06fe 0x10dc214845481b3) (w 0x8a20b5c431028e 0x10c410e4229893a 0x157442d4303828e 0x164007415f82be)))) (q (q (q (w 0x120612d8437804a 0x14ea249c15d0a1d 0x1152255c0c7015a 0xf6222ac2530b06) (w 0x12ac29d86430166 0x38432d43d98be6 0xbac24940e18322 0x12d40ec449389da)) (q (w 0x12c600287b483b3 0x1e4a205c40b0f45 0x562269c791000a 0x1184202415985e6) (w 0x2da420b4405887e 0x198433185c7184e 0x29a445844d58be2 0x19ac55188830906))) (q (q (w 0x13146d78a4489f7 0x1ad42dc845107aa 0xccc15e863b0c7e 0x162c2b084fb05e6) (w 0x17c4335861901aa 0x143da878f0eca 0xb3c230860e89f7 0x4cc0d384fb0f7e)) (q (w 0x120c1e0838689f7 0x31442288b730992 0xe1e3c782cb0cd6 0x12ac07280e308a9) (w 0x17cc27c858d07b2 0xe1c1d687be81c7 0xb2c3c780e30a5a 0x1ed2071c4fb0266))))) (q (q (q (q (w 0x14072cbed040e 0x131416a81fe870f 0x38c1c387bf08c2 0x9bc1a48134870f) (w 0x4d61b5881906b2 0xd662a783490745 0x3921c3c133070d 0xd641fb40e580f6)) (q (w 0xeb409a809d0ce6 0xb2c07287bf08c2 0x38e07183870a5a 0x183a072c1ed06fd) (w 0x1eca09ac467012a 0x38e3db87a101c6 0x1efc109c4e90425 0x128433a842b0132))) (q (q (w 0x42c3da80e30be2 0x145c31f409981c6 0xb2e33a87650ac2 0xdfc0e982b31145) (w 0x1d9408b82cb0afa 0x262165c3bf064a 0x81c3df40998f0e 0xcca04cc099040f)) (q (w 0xdfc293812d1452 0xc5426a812105e6 0x38c25086750856 0x42c3da80990c4a) (w 0x19d4109409981c6 0x1eca071c5f10942 0x26602a87a10132 0x2a2a090c55d1071)))) (q (q (q (w 0x171c20b42138ad6 0x91c64786ac862b 0x191456e81f286b3 0xe1e3b2851683e7) (w 0x70e0e18b710619 0xb3c0df86fd0f7d 0x4cc09a430d857a 0x5741f941358f46)) (q (w 0x17c41558ca0877f 0x173435242ab8942 0x13e427f84fd0692 0xcc0c043c18a9e) (w 0x11844b58cc88303 0x25b41a486b087b3 0x4cc14143f388da 0x4d609a87cc8507))) (q (q (w 0x1260b18049033d 0xf0220bc10b0f69 0x172c12b43c1857a 0x314212bc3b106ce) (w 0x2fb43ce445583fa 0x64c40383d489d3 0x71633581c487ab 0x13ee04c85750f7e)) (q (w 0x1e3a202c4050f6d 0x15d427d840507aa 0xf56203809906f2 0x19143d78add04b1) (w 0xf561ea87a084b3 0x6da202c1bf0f69 0x31c18d84370812 0x64c40386f918da))))))) (q (q (q (q (q (q (w 0x1e3c063c57506f2 0xb3c3db86210132 0x6de3d083d5080a 0x171410283b11899) (w 0x1afc33a84a113ce 0xde40db84170637 0x31421b41b78132 0x59c1bf40c581f6)) (q (w 0x59e2ba86770c3e 0x6de0db81a50131 0x25021d8c6790769 0xed626d881909f2) (w 0x19ac0f6861f06fd 0x95413a43d58eca 0x13e40bd838903a6 0xde426d867f1032))) (q (q (w 0xed61b983b489f7 0x1efa27ec5ef1669 0x144e2ba84ff87aa 0x17141c6454d8bde) (w 0x7fa0bdc5ef02f6 0x3bc262826f057a 0xf402c8d590266 0x10240e9815d077e)) (q (w 0x12d412b844902f6 0x15d42308379019e 0x6dc3d0854d0bde 0x1efa077c7b70132) (w 0x5ee04c81b70c8e 0x44c3dc84e700e5 0xed43da8461000a 0x26407781b708c2)))) (q (q (q (w 0x1ce3db87a102f6 0x15d41bc839502cd 0x1ca077c8170cee 0x392039c1b70046) (w 0x13ea072c6750cda 0x42c0c0417b8bde 0x19d41e785990a9e 0x1efc0bd856906fe)) (q (w 0xde435f831b01ca 0x6dc04c85ef0aea 0x26403983b100e6 0x15d40e2813480e7) (w 0x26407780730f8a 0x3be063809881cb 0x12dc25782370d35 0x19ac65588f50e1e))) (q (q (w 0x5ee1bc85750bde 0x2640bd82c50f99 0x1e4407287c30f8a 0x24aa072c07301de) (w 0x112451684fd0812 0xde42ba85ef0952 0x394077c6750d7e 0x26432380e58132)) (q (w 0x1cc3e28327026a 0x1e8a09ac09901de 0x1cc07281350046 0xd74658866080e7) (w 0xb5c64082f30176 0x1382072c5f11ae6 0x106c20c85c706ba 0x67209ac0bb0be2))))) (q (q (q (q (w 0x18444d4417b841a 0x84a0cec2c70303 0x5fc145818905e6 0xc5209ac533026a) (w 0x17c4640813506ba 0x10ac15541358a66 0x15e06780568313 0x6de12384d103c9)) (q (w 0x6d20e2c9cf0875 0x1040bd41e59a7a 0x24e188809282f7 0xfd46a6845f06a1) (w 0x28c1ed84f50496 0x22343df40038006 0x276c65587be8147 0x2a8c0fb41ff80e6))) (q (q (w 0x4cc19b420d8b26 0x8de16687b70427 0xcdc15e839b0b2d 0x4cc33584ed041a) (w 0x8dc32280610f7e 0x7cc3c6406185e6 0x1e720f9c1bf0f6a 0x2b1453781d983b2)) (q (w 0x6fc03087b515ba 0x52c23f40618c8a 0xfc421c843f0706 0x11844c480ab12d6) (w 0x1edc0308073059e 0x8363328b068157 0x17c4106808d0e6d 0x2ac0d3420d80e6)))) (q (q (q (w 0x5560aa87a08157 0x1ea211bc0230f19 0x95e332824b8046 0x19dc4678cbf1159) (w 0xa5606a82948557 0x6ca163c78700c1 0x191411b81b38556 0x18423080ab058e)) (q (w 0x140a487d0858f 0x69433b87df0a66 0x189405582c70f4e 0xa030c07300c2) (w 0x52c09288570de6 0xb5c0bf80310362 0x1fc2001ce3f0ee6 0x32ac27440ab94c2))) (q (q (w 0xbcc03980030156 0xb1e203806104f6 0x2a8c3b281ed14d5 0x1efc0f6c5f10cd6) (w 0xbcc0ff82c7062b 0xe361c58b70858f 0x10fc1c18c79079a 0x34421cac2cf048e)) (q (w 0x1fec63c4125824a 0x13c4242439b88c2 0x2ca426b8a0508b6 0x84a1d8c17f14a2) (w 0xb1e16383b585aa 0x492001c5330005 0xbe417a869f0632 0x4940ee8212824b)))))) (q (q (q (q (q (w 0x5fc0d880150006 0x6fc05185330ee6 0x18403982f30c8a 0x1fa001c3b5058e) (w 0x298c24d87af0476 0x191456e8137057a 0x1fe17981bf0f6a 0x1ed418a80610006)) (q (w 0xe7a051c2f3037e 0xd62092c4f51c7e 0x4940d7862104c6 0x13d41e681e91302) (w 0x118471f8247033a 0x18cc6f8847e824b 0x776230851518f2 0x84e230833f0ce5))) (q (q (w 0x1a44357804f0c29 0x1ccc10980a1021e 0x1af436186c50e2a 0x19240d881b502b6) (w 0xfda027c1dd08c2 0x72a050cc651be2 0x16a430884eb09a2 0x11843178c790c66)) (q (w 0x11841a2867283bb 0x93c042828884c7 0x10542758a5a810b 0x25dc26483a1050e) (w 0x19240d88263021e 0x4940278ab303ba 0xc12027c4610142 0x31e4319838b00a2)))) (q (q (q (w 0x72423080a100a3 0x26dc24b41dd838e 0x1bd438e835106e2 0x200c18286e70dda) (w 0x774131c1e11b4e 0x71c0e484610142 0x5342a98a4083bb 0x13e230804f03ba)) (q (w 0x31e4319801b08fd 0x21b20a6c46107b2 0x84c08a810f00ee 0x1b0c36287150e66) (w 0x14d423081ad02b6 0x19cc23f83f680ef 0x11fc4b3411588c2 0xe7c3a6828907e2))) (q (q (w 0x1dc0d78115010a 0x118432481cb0402 0x14d40a68299024a 0x29c1094077809e) (w 0x6ba042c69d0e5e 0x6200bc01d002e 0x5dc00b83f70026 0x53414c8077010a)) (q (w 0x4e027853508c2 0x14d4230864500a1 0x1184322826300e6 0x7240398535080e) (w 0x6c63c4017838e 0x6c401401987b2 0x5c00c81e10ce6 0x1914203804f0026))))) (q (q (q (q (w 0x1184001806100e6 0x43c35740138146 0x34344b383df1742 0x19140a6864908fe) (w 0x6c002853508c2 0x5e03986930226 0xb7c1b285a907bd 0x21c1a883a5081e)) (q (w 0x1bac37486f50e06 0x7240e383050dce 0x14cc29a801b002e 0x141eb86930226) (w 0xc05180130f6a 0xe03080730c8a 0x2bcc2b58a4f0fbd 0x4e30585a50cce))) (q (q (w 0x18bc316846916e1 0xe00187b68033 0x1efa00ec6770291 0x8ec06c404f87a2) (w 0x1cc2fd879d0f5e 0x10ac26a40518cea 0x19d425086630aea 0xc030c10b0f6a)) (q (w 0xc6c4ed400385e6 0x1de3da852d00e6 0x19d42f884a11449 0x1edc0998334810b) (w 0x2b740ec40878006 0x191456e8a630c8a 0x29e04387a08147 0x11843c382ab046d)))) (q (q (q (w 0x189405386770292 0x2aa053c0870146 0x1efc65581ed1ae6 0xcc416a80730006) (w 0x32ca06cc0a70006 0xa2c2b5835d0176 0x17c40bf818f154e 0x12d45518abb021f)) (q (w 0x456039864515ba 0x24140ce84f503d1 0x8c3d5412588c2 0x56c3b887a082b7) (w 0x66423080a1024a 0x4540398645021e 0x28600180a701b2 0x38fc6b981250331))) (q (q (w 0x36600e87a6814f 0x1e5a050c4b50141 0xd34523410f953e 0x13d408789130f76) (w 0x15844f3863f08a2 0xaf430c866b09ba 0xc0398331057e 0x456191879c821f)) (q (w 0x1c3c08a810f0b29 0x1eba087c0a1096a 0x7ca08ac79d0622 0x43c0d6c64514ce) (w 0xc8c3c6410f8142 0x204c32281af94ce 0x2860508003021e 0x43e41b83c305e1))))))))) (q (q (q (q (q (q (q (q (w 0x6ee0dd866b0fc5 0x35cc3f88a6f0f55 0x63412c41c780e6 0x17c40e3857511ea) (w 0x63a0c6c64515ba 0x1efc3d587630ad6 0x63428980730046 0x1eaa0c6c4b50be2)) (q (w 0x8c3d041c7862e 0x19140c680a70393 0x21c05080730006 0x126a050c0050f6a) (w 0xb4c3df87b50cd6 0x75400280030662 0x6b405140a78142 0x76600287b5035b))) (q (q (w 0x76423082d90871 0x28a0a5c0730296 0x224c33b81490c4a 0x143da87950f4e) (w 0x52c0e082368147 0x29c00287b50146 0x1ed2051c0a103aa 0xf320a5c005031a)) (q (w 0x784315418d848e 0x2bcc0ad41c18c5e 0x5fc38787b5096a 0x7042d4860b050a) (w 0xc0a58461031a 0x1405380a103aa 0x7b2050c0a300e6 0x19dc0a483171ae6)))) (q (q (q (w 0x28c05087a70332 0x1cc32280a70f6a 0xcd2050c0050006 0xb2c3df40a380a6) (w 0xc19880a7857a 0xc19882d50142 0x15d402841498962 0x19d455180850cc6)) (q (w 0x279c16e40518942 0x128433a8619070e 0x21408a8050810b 0x8da08ac78700a3) (w 0x5243d041998312 0x1860508061062e 0x83429683ad0e6d 0x1843c781ff0f6e))) (q (q (w 0x11543df40a180e6 0x2820a4c0730e6e 0xcc2050c78f0646 0x18429a8003061a) (w 0x28c3c741c180e6 0x28600180a10382 0x1e3c0aa80630f55 0x18e03985330a5a)) (q (w 0x1ca050c0610142 0x25145b840a393b6 0x276c030415592ce 0x20dc39b41c180e6) (w 0x184001890502ea 0x7560e080a100e6 0x9443d0855b02cd 0x14d4296824b0aea))))) (q (q (q (q (w 0xdec142416780e6 0x20dc27c81751572 0x44c23083490e6e 0x7540b387b5037e) (w 0x9ec3db80870382 0x1cc03080030142 0x18408580768007 0xe3463c40038006)) (q (w 0x186167819d0706 0x1cc1938de70375 0x137c03087b680ef 0xc03b82210436) (w 0x1de18a806180e6 0xc8c3ce872109b9 0xc9c0dd807705e6 0xcbc436407780e6))) (q (q (w 0x1a7438a872f0736 0x21e2308ab50db2 0x1dc04385430f29 0x89c10d822100c2) (w 0x18626f800300e6 0x1e1c2f88257046d 0x6bc03081ad09be 0xd82030c0610c8a)) (q (w 0x1cac2d682490696 0x81a03bc1511b6a 0xc9c03981bb1bce 0x1854029878e8143) (w 0x10fc5af8b0d0e2a 0x89c2308087156a 0x9aa0d7c2210436 0xe5c0a8857f07de)))) (q (q (q (w 0x1e542da87dd059e 0xc03980a1035e 0x19140d9406180c2 0x1e1c050c23708c2) (w 0x1840d6862501b2 0x1cc4ed80050f6a 0xf542be856480c3 0x1efc06cc5f109ba)) (q (w 0x12d407241ad97da 0x2ac0ac8c628367 0x1cc00281b30fce 0x1fc467487ea8157) (w 0x2ae03980ab0cd6 0x308a0acc1ad040e 0x15943378c430906 0x1426e82bd17da))) (q (q (w 0x61403c41ad8cd6 0x135c2b984f10e6a 0x6b43e98b2914a2 0x5643ea87bf02fe) (w 0xc9c10d82210376 0x1cc03080030c8a 0x1fc0304079800a 0x1840a582f3062a)) (q (w 0x1e600280790f6a 0x4940fc83950395 0x11845588e3f033a 0x2d7c1d887ba80ff) (w 0x2ac4113821b010e 0x1914039800308c2 0x16bc1268154824b 0x29fc0c041558b52)))))) (q (q (q (q (q (w 0x60c0aa82850396 0x5662308ab102fe 0x5640c0cb5f0761 0x1fc092815b0306) (w 0x49603980030c8a 0xca400c84b50025 0x8842f882f305ea 0x18dc0aa40138f4e)) (q (w 0x2a9c14283a7049a 0x60c0bf8013031e 0x60c0c087a70442 0x4943ef87d1003a) (w 0x191400280790c4a 0x4e03980610006 0x1f5426e81ef01b1 0x21a00cc1bf0fe2))) (q (q (w 0x118455882270436 0x6c23f82a0803b 0x1ed43498113002e 0x4e0518012802f) (w 0x15d42f78de709fd 0x6e00287b50026 0x1cc0ec83270376 0x32ac563866280c3)) (q (w 0x2b740a587b505e6 0x4c2ba86450036 0x6ea00dc061000a 0x4c039801b034a) (w 0x6bc05087870037 0x18600d800300e6 0x2d7c38a81330c29 0x86c00e8ab50db2)))) (q (q (q (w 0x7242308ab1044e 0x1cc322806100fe 0x6e3db801b0006 0x18600d81490025) (w 0x6c29a801d00c5 0x18e03080730006 0x1e648281f914fd 0x53403c8167002d)) (q (w 0x18c13d8ab1003a 0x4c322806108c2 0xc00d81a90a6a 0x1e72009c7b700e6) (w 0x11441c940178dde 0x1efa00dc01305ba 0x5c00d801d8b26 0x5e00984a10be2))) (q (q (w 0x15d418d83251095 0x42c3da8013002e 0x29c03b40178026 0x1cc3c7801d0436) (w 0x4c25080170006 0x5c02784d2802f 0x1443da40178026 0x314200dc0130216)) (q (w 0x1fc446087e7070e 0x5c29985350292 0x5e00980730036 0x38c62880ab09d9) (w 0x1efc00b8013070e 0xc94398875c8037 0x1cc113801b0aea 0x1f9a00dc0130006))))) (q (q (q (q (w 0x14d40d5831b0032 0x4c00d852d0a66 0x1ed40018073002e 0xd0a00cc0130216) (w 0x39417982e51042 0x12ec001821906aa 0x2143d7876d0cea 0x42c00c87b50942)) (q (w 0x6e0398013002e 0x19d42ba86bf0089 0x14cc00d401d839a 0x1ebc3b6801d0fe2) (w 0x643da84a1010a 0x864039801704f6 0x5e009810b0006 0x1cc43a540198f0e))) (q (q (w 0xc11380190312 0x1d6200cc01300e6 0x19d4398842b026a 0xc11384a100e6) (w 0x6e03980130032 0xdfc1e7846d07d5 0x24bc105852b06ce 0x279c00e86630b8a)) (q (w 0x86400d85750d7e 0x17c400180170cea 0x6413d80130942 0x66200bc013082e) (w 0x42c00b87b5022a 0x71c26a40198026 0x12840398675026a 0x4c08580170f6a)))) (q (q (q (w 0x42c3da80190856 0x743b640198026 0x12842ba86630622 0xc10c87a10cea) (w 0x4c08580170f6a 0x8ca001c7b30032 0x3ac0ca401382a2 0x109c2f1885f0c6a)) (q (w 0x662138156802f 0x1c3200dc8150005 0x302200ec13305aa 0x13cc1f0842710be) (w 0x13e1ad87a8808b 0x1464ed82a30e6d 0x1f02030c4630f9d 0xd043d040638036))) (q (q (w 0x1efc48d85af117a 0x1ce3d980a90f0e 0x1de122823f12e9 0x1e63de810d1825) (w 0x3203fc1fb1af9 0x119c3fa400d896a 0x4344b0408580f2 0x2860838948810f)) (q (w 0x21408689610e91 0x14c41ad407980f2 0x28e2598684810b 0x1eea053cc630f35) (w 0x2ae3de80a98012 0x1f02071c2e7078d 0x19ec006886f0e12 0x1efc21684510ba6))))))) (q (q (q (q (q (q (w 0x1e423387bd0156 0x28e05187dc80f3 0x74c2c2805f0335 0x20431181a10c3a) (w 0xdfc2af83cf022e 0x342e98009083e 0x28a006c2e90cfa 0xd2400487df0e4e)) (q (w 0x1f143c083c7010e 0xdfc1e7823c80bf 0x10b420f868703a2 0x11b43df405f80be) (w 0x1edc1938451001a 0x114402f87b70262 0x166c1bf405f80f2 0x128c340846b0536))) (q (q (w 0x1252043c42b0103 0x114404340a3828a 0x39603c805f0fc2 0x17c03c84a30fc1) (w 0x13341e9875a81d7 0x1e6c34a812d025e 0x10ac22880eb0896 0x11b43e580790fc2)) (q (w 0x39602f80e50fea 0xf3c1bf86bf054d 0x3943fb8203146e 0x1e402f87e10856) (w 0x11843d7405f88a2 0x3963d180798f4e 0x3ae24c849f04bd 0x1e144e8848711a1)))) (q (q (q (w 0x1f2c43383e11a56 0x44e2288463080e 0xfec2088a8d1801 0x118c3e58d2b13a2) (w 0x9e41ba85c70c36 0x114420385db0ab2 0x1444053406980d2 0x274404e80af001e)) (q (w 0x219c1f08d2b0f0a 0x1eb422884070f96 0x1a43f4846300be 0x17c3d687f50226) (w 0x1a63f084670fc2 0x10ac243842911a1 0x44e34686de814f 0x1fd40a3846d0f96))) (q (q (w 0x1a402f87ad069e 0x119c29e87ae80d3 0x1a403287a7085a 0x54c208411580be) (w 0x34c60080e30f52 0x2cfc5e480af001e 0x1e8c3d783e1078e 0x17ac228846308ce)) (q (w 0x17c3d383e9085a 0x2be08a806900ca 0xa7c3d181270f19 0x1ea43df82db08da) (w 0x114414e8687001a 0x1a4057813100ca 0x5ec627400d80be 0x17e02187230b9e))))) (q (q (q (q (w 0x202032c68d0dc1 0x4a2034c42308f2 0x15441ce405f80be 0x17a040c0cf0626) (w 0x354328813d1906 0x10c2158d4b0bf2 0xd9c11140439916 0x27c05286b280bf)) (q (w 0x4f44e440af848e 0x10ac34080870a2e 0x4cc1668c06810f 0x127c23b80ea81c7) (w 0x128c179851881d7 0x4f419d8528822b 0x3ae075844a822f 0x49638b811d02ad))) (q (q (w 0xb344c488bf0f39 0x302404e8b7d024a 0x300c2a08c0106fe 0x17ac00483e10bae) (w 0x1d84067835f085a 0x4be20987f0824b 0x1fe209ac8e10f7d 0x1ecc5be81350f0e)) (q (w 0xd7c21685eb024a 0x10b43438116824b 0x203426a41178ec2 0x140c3388009096a) (w 0x1e3c054842d024a 0x21bc2dc836e826b 0x4d421685eb01aa 0x343de81250ce2)))) (q (q (q (w 0x64c1b98522801b 0xc7c036412589b6 0x24e120809280db 0x64c1498481091d) (w 0x2ce209ac5f706f2 0x110a0a4c8690c22 0x52e09e84310cea 0x4f400885510e2d)) (q (w 0xe44090414d8862 0x54e346821c8243 0xffa0aacc4101e9 0x49c3d9415787c6) (w 0x8a44e2837e824f 0x56621785a1093a 0x1c2c2bd892d1125 0x52658a814882b7))) (q (q (w 0x1ef20b3c6d1001d 0xab43da417b86be 0x14f43de4181801a 0x60c07187f88307) (w 0x14f43ce418382f6 0x1ef4086818318be 0x20a40bd8181193e 0x20a43de85030f66)) (q (w 0x1ed447887c08303 0x1f020c1c181001a 0x60c05541858e0a 0x49c3c740ab82f6) (w 0x1efc3de80ab0cf6 0x2409787f28157 0x18940bd81850f7a 0x317c2a287b88013)))))) (q (q (q (q (q (w 0xb3c05480850f1e 0x1ef4055800906be 0x20d2004c1811052 0x175c00486450ce2) (w 0x263d988290f7a 0x1ef4343813d02b1 0x263d980090f6e 0x1ee2042c43f037d)) (q (w 0x185c0df40a9976a 0x2a4004800d0f6a 0x2a63db87bd02f6 0x2a43db808502f5) (w 0x21600687b50012 0x2143de84130261 0x1ed400481bf02f6 0x27400840a9801a))) (q (q (w 0x1e3c31e87b9118e 0x4c421a87c10152 0x5ec16780850f7a 0x343da8009037e) (w 0xb3c37d81308023 0x1ed400481bf02f6 0x4421a8859001a 0x492004c7bd010a)) (q (w 0x46c133400d8bee 0x1fcc00d87d48023 0xc03987e4810b 0x6c3cf40a98012) (w 0x7f413940ab8f26 0x6c3ec411b8d02 0x6c3d241258ff2 0x6c3f241278f62)))) (q (q (q (w 0x7dc3ce412f8fa2 0xb6411780108263 0x5662b683768023 0xf920bdc18708e5) (w 0x56c087418185ee 0x85c29c83c9012e 0x6c3e940978cea 0x13dc3db410f8fda)) (q (w 0x10343c8415b8f42 0x6fc3d941838f8e 0x1d520c4c7b5030b 0x11ec3da418f8006) (w 0x66603187b4832b 0xff20cdc0030f9d 0x894263419d88ca 0x12fc64241a18912))) (q (q (w 0x1eec07787c0834b 0x4600881c281df 0x5442bf8ad10025 0xdb2009c0090a6a) (w 0x5461db813501a2 0x1a3465a82a9068d 0x8144f341a9902e 0x6b606681348357)) (q (w 0x22f20d7c68d0605 0xbec01a8247015e 0x1e741a7878c815f 0x6ee3bf87b48367) (w 0x35417986c90521 0xb346e541c18bf2 0x35405187590382 0x2bc3cc40a38856))))) (q (q (q (q (w 0x28e00480850146 0x1b7c16d894f0f91 0xd3c0a3868d0fe2 0x6ec04280a30f56) (w 0x28e3db87b50012 0x29e053842901ad 0x35e1e484a50355 0x133a0d5c8bb0269)) (q (w 0x4d4320830701a2 0xbcc228878f0326 0x10c416786ab11b2 0x5343ce40d18f6e) (w 0x28c00f87b701a2 0x6b43b540d18012 0x24051840701a2 0x6ee16d8c9c81a3))) (q (q (w 0x1ebc02c81630052 0x64c09a816b1176 0x1edc2188009003e 0x6bc3c6402986f2) (w 0x48a014c7b70052 0x344014876b0b22 0x28c3db84070bf6 0xb3407840298012)) (q (w 0xbec3a387eb017e 0x2fe0518009003e 0x10c43d0814702a5 0xa43db80bf01a3) (w 0x1d1c0d187be817f 0x6f2078c6450146 0x1a342488cb51bd2 0xde40788123102e)))) (q (q (q (w 0x101c2fd8029017e 0xa600480a30f6e 0x3ba05fc0c70f81 0x6aa014c7b70052) (w 0x2740ab40c782ca 0x2ae4008820906a6 0x153c1c7813d1036 0x114417982fd16ce)) (q (w 0x183416788d90d56 0x178426f84070262 0x302077c0090862 0xbec01a8a57059a) (w 0x1edc06380ef048e 0xa40b280a309be 0x57c0d487a0806b 0x1edc0148009003e))) (q (q (w 0x1c6a01ac0350146 0x1f04060c67501ae 0xd43db802906e6 0x60c0a8800c806b) (w 0x3600484df0ed6 0xbec08d86ab0f7d 0x1f3c2038029001a 0x1edc08580350006)) (q (w 0x1df2006c0090146 0x1244506812100b2 0x3409188170d1a 0x17ec0148373006a) (w 0x2405187b7080e 0x4f4314400d8f76 0x206c2ab402986ae 0x6b43c940358852)))))))) (q (q (q (q (q (q (q (w 0x3542a380f68147 0x35e09c80f4818f 0x37446980c70f1d 0x28e051842707c2) (w 0x1e3a05fc0bf0f1d 0x3405f848b088e 0x32051c0a30a0e 0x141c00f87bf058a)) (q (w 0x66405fc0a30012 0x38c00640c78012 0x28e06380a30a0e 0x1e82077c37908a5) (w 0xb143df40a38146 0x344c780c681e3 0x109c04040c78a0e 0xffc42781728103))) (q (q (w 0xf842fa80dd11a6 0x1f6208dc5dd084e 0x31c05180810682 0x306c3d040a3817e) (w 0x340518072817f 0x13943ff400d8a0e 0x28e481848b0d26 0x31e004801f01e1)) (q (w 0x3c621884590f81 0x1ed406381218f6e 0x4d600e87a0818f 0x1edc0a6814b0f3d) (w 0x1eda063c0c7026a 0x31c3df414d829a 0x1f02063c009003e 0x1563da80c700aa)))) (q (q (q (w 0x1543c780cb0f41 0x31e004801f0f7e 0xd2065c2c50f1d 0x32c3db81470862) (w 0x2400f87bf018e 0xd409a814c806b 0x234c02d874e818f 0x40c09d819107f2)) (q (w 0x5ac3db848b019a 0x1efc01a8055018e 0xd63da8009003e 0x1563db810b0f65) (w 0x2401a81890196 0x31e2718d8c80b7 0x3401a80990f81 0x28c3d940998012))) (q (q (w 0x26402d827b006a 0x1ed401a800900aa 0x1560048063006b 0x101c02a80af0f41) (w 0x2ba02ac78f006a 0xa3c3c8405b880e 0xd4040807280c7 0x1e1c092408180aa)) (q (w 0xc9c0ad87be8133 0x269436f87b28147 0xd43db81470d1a 0x28e02a80810146) (w 0x10ac02a8147014d 0xd405180810f2a 0x29c4a88790814f 0x2043ca81b30c1a))))) (q (q (q (q (w 0x15419380a30f3e 0x15600480350036 0x155c00c811d0895 0x3540068073084e) (w 0x10da00cc03500aa 0x3542fc800d02fa 0x222040c03500aa 0x17e46c580f7025a)) (q (w 0x22601a805501aa 0x2244508b8f086d 0x17e400687a7059a 0x6401a805501aa) (w 0x210c16680888147 0x15406a80a30102 0x644208019006a 0x8aa00cc035080e))) (q (q (w 0xd40068073090e 0x1432044c01900aa 0x28e00c8035064e 0x228421b82650755) (w 0x15400680890146 0x2046c5400d806a 0x6402a8035028e 0x1cc3db400d801a)) (q (w 0xd400684270856 0x1e8402d878e801b 0x1d7c06780d68033 0xb3446580e9013a) (w 0x101c00c80ab024e 0x66004800d0036 0x1e5409780af0f4d 0x1ca01ac009080e)))) (q (q (q (w 0xd400c8055884e 0xf7408e80468033 0x14245db844b0986 0xf84600893306fe) (w 0x22f201ac5f901aa 0x36bc03b8035013a 0x3541f08c01176e 0xd622584830bf2)) (q (w 0x4e4023c98f0eb9 0x6d410c892a80b7 0xa5c0ba851b0a3e 0x40420181d3023e) (w 0x35432a85f9001a 0x3c02b804680ef 0x16c079804d00ee 0x177434782cd01d2))) (q (q (w 0x24cc1bf8c0907ba 0x17ec01a86f111a6 0x112c004800d0036 0x3541f08c01176e) (w 0x1cc3d080190bf2 0x3410d8038806b 0xd601a87b68073 0x11e2ee8b330249)) (q (w 0x1363e780610639 0x15e3e7806103ad 0x120c1bf80471811 0x101c1f0844b1802) (w 0x13406a85f90012 0x6c3f28133059a 0x2420381271266 0x642fc80d5006a)))))) (q (q (q (q (q (w 0xcdc0fc83388033 0x34469802f0666 0xb3402b82cd013a 0x1f9400c809d0266) (w 0x6c2038035024e 0xbe02a80198012 0x3472980390e79 0x640178840806b)) (q (w 0x31342664019880e 0x128c294842b11ba 0xe6170800c805f 0x2bc46980630f39) (w 0x101c41180f5007e 0x4f406785290856 0xe4c3e640478032 0x1944017845111b2))) (q (q (w 0xb3402385f91b42 0x6409e80cf0856 0x42d68dbc805f 0x394c45e87990106) (w 0x2bc00780350e22 0x273c01f809d059a 0x10ac3bf882301ea 0x14a41ae813d019e)) (q (w 0x6203800d0032 0x31ec435865500dd 0x355440e82110086 0x352c09e800d01e6) (w 0x10ac06785f90ca2 0xd6251872d0b9e 0x4a456983b90a39 0x10e6a5821118f6)))) (q (q (q (w 0xf2c01380670a2d 0x11e01080430642 0x173c01a85fd0172 0x36846a5872d0ca2) (w 0x10ac01780010bf2 0x128c09e80cf0a52 0x55405540018032 0x145c04c402f8012)) (q (w 0xc841e5802700ce 0x17f405c80430042 0xd432887cf0b9e 0x17e46d08d4b0e5a) (w 0x128c00082cd005e 0x101c29480cf027a 0x6421580090036 0x1e8c075804e8003))) (q (q (w 0x400682db0f0e 0x10ac06a85f90ca2 0x23c61f40218032 0x1eac01f800f1ae6) (w 0x1dfc41180f5139e 0x34000842b0f1a 0x128c09e80cf0a52 0x173c02340278032)) (q (w 0x19442fe87af001e 0xd40108d4b0e5a 0x128c01385f91b42 0x429480cf027a) (w 0x1e3a000c0190856 0x101c3db819901c6 0x1dfc4ed40198012 0x3400480010032))))) (q (q (q (q (w 0x866f387b28033 0x2d2c2dc830b0899 0x843db84a31092 0x61c499837f00a2) (w 0x3400089db0e6e 0x6406a85f90012 0x109c01088408003 0x63d084070002)) (q (w 0x663f887870f91 0x4ec1ff8dd3000d 0x8d2003c5dd0d06 0x14642de83090ac2) (w 0x88c2598c010656 0x1c7c003847d02e6 0xf843df86830bba 0x1e000813b019e))) (q (q (w 0x1fc43f181151ae5 0x4ec067800d00e6 0x24a409b40218002 0x1cc3ee87c50462) (w 0x4ec6b98ce905e6 0x1c0108683069e 0x1f7a013c001001a 0x841a7802700e6)) (q (w 0x1f8a003c001000e 0x86213842b00e6 0x9e21380731081 0x2dc2003c407000e) (w 0x6741bf89370702 0x146436d84b3095a 0x33a46dd82f305fe 0x34180818d1ae6)))) (q (q (q (w 0x409d80cf0c1a 0x2dc445c402f8f76 0x10441c085e107f6 0x12cc2568a770fba) (w 0xbcc17f85190946 0xc040c68d7319d2 0x409d80cf001a 0x1f7a01ac02f07c2)) (q (w 0x4017803500ca 0x1f141c08158805f 0x120c2518a77169a 0xbcc17f85190db6) (w 0xc040c68d7319d2 0x409d80cf001a 0x189401780730032 0x660038407004e))) (q (q (w 0x2a420882db0e51 0x146425184b3095a 0x2a2013c0010276 0x43c013842b084e) (w 0x35cc67480bb05e6 0x1c00c87f305ae 0x24006801b080e 0x1e1c3c84007848e)) (q (w 0x1e003878e8033 0xdfc60485dd0f7d 0x17d406789331802 0x1c1f080dd11a6) (w 0xb6c14f4027884e 0x17844c7810f005f 0x24cc600837f1812 0x342038027019e))))))) (q (q (q (q (w 0x37446985f50012 0x9e213800707c2 0x17843f1802f0fb9 0x30041bf8c090bba) (w 0x9c06789331092 0x109c1f080dd11a6 0x1cc00385f5001a 0x24cc02f837e804f)) (q (w 0x1eda017c0cf0bea 0x1a342934027804e 0x9c21584a3005e 0x9e000813b000e) (w 0x1e743ca811b00e5 0x1c00083270366 0x44c00c4007804e 0x40a38007004e))) (q (q (w 0x263c3cf40198f2a 0x1c004801b004e 0x82003c0270032 0xa9412d81c51cd2) (w 0x418780d50276 0x1540e24019800e 0x35409d82a504b6 0x860038001061e)) (q (w 0x109c01087870f89 0x355c12d8849038a 0x6409d830f054a 0x400385f901aa) (w 0xfb40ca87be8003 0x660048001000f 0x62010c1af0f6d 0xa43944027826a)))) (q (q (q (w 0x1b4c16783bd0fa6 0x2400680010f4a 0x53a014c2470862 0xbe417a8855013e) (w 0x3409582cf0592 0x206c0dd8778805f 0x10c409e80f501f6 0xd40a587b0806b)) (q (w 0x64014802f0da6 0x3ea014c0270f6e 0x2e4c46980f51722 0x1e3401c874b028a) (w 0x9c3db84310052 0xa600087b4804f 0x15540fc813f03c9 0x1a8c0f48733120a))) (q (q (w 0x27c0528457029e 0x30842338143036e 0xa41ef818d00fa 0x9c010800d048e) (w 0x1eca010c78f0032 0x84013c029000a 0x743df40218012 0x24014801f005f)) (w 0x6b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,17114497145),(2,66527433515093),(3,117662039375993),(4,983093),(5,1026939476591665204),(6,434216),(8,37782621554081212985098260),(9,37782658497119402135560233),(11,9482765999846794633268),(12,14295203893),(13,17114521721),(14,8389402689),(15,139102516093015),(16,12214665269),(17,1581108),(18,9195020328),(19,116556353568821),(20,704565),(22,136904567169207),(23,16912228417),(25,963875881762865213),(26,117104498450485),(27,172883549220833401560516293576421726847017),(29,104465886683271),(30,70124560519167615516966952),(34,118211795853364),(36,70126183936238790938525736),(37,1139528367697559616),(41,100609676443681),(44,9195003944),(46,14227873885),(52,139103322169557),(53,15101190279),(54,8301967178909223223446),(56,544992185599828009),(58,134151425646644),(60,9298167925025503092800),(61,16979255381),(63,4095636594410358448172),(66,1035897191648772182),(67,16980386007),(69,1031427681042202664),(70,127008962437172),(72,2535541388028047405901083754987552),(73,1153061705292898449),(74,954868682508107837),(75,9408879935014976536617),(77,42208100642531451327933982405200871571),(80,1107986125325435030),(85,819724409534857270),(86,10000425012),(88,139646366089276),(89,10000310324),(91,117110606323764),(94,139104865656919),(95,7084121750183130882103),(96,1148545463832322273),(98,972865490576900136),(99,38387195238944507204976695),(100,9445854496201421529140),(104,15101239360),(108,1148557008570081332),(109,1108003718115483700),(110,1040450275608510599),(112,968374534258720808),(114,9298167936027263213632),(115,959349742952816692),(119,69820151992636553837338664),(120,15101239422),(126,572010484829118496),(127,81919790997589),(130,67103426606785558249357454),(131,12819292332),(132,69827377766487),(133,123703179010133),(134,16712015912),(139,16711950551),(140,572025876515356719),(144,14295220320),(145,9150598488138068787264),(152,963870384137904182),(154,12885925985),(160,123708011634809),(161,68726725287989),(164,20771236197697455568814963567517614124),(165,17114603733),(174,95118829191208),(176,90718635196456),(177,1044926384022028328),(179,73752887684684618646208644),(180,125905692565556),(182,125905155432500),(183,604184865318429929678664278057),(184,1026915284114505769),(185,139103053717710),(188,631425590848654830372735320105),(189,9335092958719668576469),(192,314469716896838773715000213548),(194,14228095063),(195,127008962699471),(196,14363033724),(197,100617059360808),(199,1139528367697019001),(200,100616522227752),(202,139102583201876),(203,1044961022799355956),(204,8456708182),(205,116556689252436),(207,70126183859667699789512744),(208,3837386691425358962720),(210,68725651185709),(211,17113202740),(220,4686036000755103023164),(222,1044931881714614312),(223,8322211925),(228,524340),(237,563017027993190445),(239,4095636603756207259692),(241,2576168107864461350941290377101356),(243,12819341489),(245,38388006918205595376345110),(248,9445872513896452309044),(250,8302021240249244057760),(251,1139528365683712054),(254,1139537714687484116),(263,35737148137504),(266,563003285842657312),(271,27203819665191654117556273),(273,118761685901510),(274,468430991934496847),(278,11879702568),(283,100059853537332),(284,21104030036372685446239567487525290016),(289,172883549220833401560516280063423821479977),(296,589330793846625478553500041268),(297,12282388532),(298,12550823988),(302,118761685901447),(304,127006345191476),(308,4021840612566875078672),(310,314474552673922236670552981580),(311,103365100077108),(312,1098981675118133300),(314,1098976176620339252),(315,7859159749997756579892),(318,16711950388),(319,1139548160047980764),(320,571992889958408224),(321,53332421566529),(326,104465886920854),(330,1108003718585311284),(343,76473339781261803480842292),(344,118210453495860),(346,972894630118162484),(347,4686036000755103006775),(348,38388006922706447634014270),(349,572010483352567863),(369,139100906020916),(373,139100905906228),(374,1044961020786090036),(406,1148557008100360244),(414,9187451426844129263751),(429,534854476883333206077973372969),(431,2039872),(436,66526561099861),(437,15638241320),(446,572025879065534511),(450,2576106208444461033808192818479136),(452,73753035317191154599231637),(460,76775349870719781284741294),(465,1062975419294580776),(468,140204444647464),(471,126457864577158),(473,562985690569449504),(477,1076479072627450006),(480,574473395282612384192801513524),(482,9298113876332685008950),(505,8560320664684242575420),(508,68725987065873),(512,73753072152125359902728340),(514,14362312789),(516,12483698728),(517,7896161332229927927872),(520,1031444175731146949),(521,4686035980413466746921),(524,999917878962077846),(526,69521425955105633276846121),(530,572025878663061569),(542,1098981675117879348),(544,9113736533434378256436),(546,572025878663061551),(551,80273543823400),(568,123709756710964),(585,1139511322648936488),(590,9445746396066469290144),(597,1108019661033857076),(604,140754200223796),(613,1099005318040232005),(620,16980582615),(630,16980549684),(631,2576175536109455283082613892792364),(633,16443416628),(636,16443547700),(637,9076838541687330865192),(640,959367334869762088),(642,990910679573217332),(647,1098981675453677620),(651,139103322218702),(656,1031442526463107124),(658,35893516918730857462395918892006711334),(667,1121499673590530100),(669,9076897063189559279668),(670,139104932790312),(671,103363018915880),(673,17114259508),(676,118211795779636),(677,9076757451601110794292),(690,139100905914420),(699,1108004270018969747),(704,1107986125392363572),(707,124807187562548),(708,124805576818740),(714,140204712501300),(731,8302025743848871223348),(735,118207835955252),(746,1139534415213010996),(753,120960709206068),(754,1121523864859607092),(756,972895727750635572),(767,69827377856565),(770,125906363392052),(777,16980386005),(787,1107994922022248500),(792,9335183005420361007156),(798,136904567431384),(809,136904768675892),(812,117110606028852),(813,968374536339898420),(820,117110270623796),(844,68725181480980),(848,1153061709118496958),(859,3350807),(861,8449622214436684669076),(869,16711983329),(871,1139538264443338916),(875,1040453574210543748),(881,14942425702990713929806),(882,140754602811564),(895,4503229787092090940668270696914985),(905,1099008066954502308),(908,309510702373046261654355296300),(923,125352446599209),(927,4685909891720541642807),(929,1148544913942167745),(932,138552692973661),(949,7896161326732369723446),(951,8560320694376492990597),(955,9002984002601855557765),(958,1044931881580167208),(961,140204712829133),(965,309514329667076999896604573728),(1022,69827377741886),(1024,67626139820100),(1029,1148518522240204950),(1036,125905154768936),(1044,14563606612),(1045,14563606624),(1048,2576175541549510750351607013744722),(1055,14563410004),(1071,14295408692),(1073,1116974629257904180),(1080,16712114228),(1084,563017030140936269),(1090,9371959417022582866041),(1091,136901949841586),(1098,4685968447310448222249),(1103,69825498669118),(1117,12282159236),(1120,8486515701484524347494),(1121,68727664812085),(1129,14295408774),(1132,69827377725500),(1133,571992890495352870),(1157,468429892288651341),(1158,130300651741276),(1177,1108005919353659542),(1179,69827377856604),(1186,563017029335531597),(1187,97311141642272),(1191,69827377668156),(1204,68723839320096),(1207,136905708339413),(1213,122602056810528),(1219,140754200477925),(1223,69827377766453),(1236,563017030140862524),(1255,118757994446981),(1257,136904567349431),(1261,126451958226985),(1263,9076843046387410083975),(1296,69827377872958),(1297,1135007166018068534),(1299,1135033556780195901),(1300,16911966269),(1327,572010485097603104),(1350,14429642884),(1370,68725651284027),(1371,468430992672219143),(1396,572025876515348512),(1397,108312969494662),(1423,9335151509363249086651),(1424,972895730703843460),(1429,73752887684684622807072900),(1430,1153060608197230779),(1431,572025878461554743),(1455,68726255427661),(1464,4021840609816753848364),(1465,53332622876737),(1468,8560320698775009042565),(1486,136904567333047),(1487,118757994430599),(1496,136901480038575),(1498,17114800357),(1505,563003285842878496),(1510,69827377668161),(1514,69827377725505),(1536,9076770979996205965462),(1549,4686035998007800373303),(1582,118760477474949),(1613,105007723020320),(1614,121504558719036),(1615,68725987065921),(1647,544996034964398118),(1678,563017029805154349),(1719,9076870068535266394247),(1727,116561924366485),(1735,38387232159450402621153321),(1743,38387232159441056772317225),(1746,3173087706696638316548),(1753,69827377856572),(1757,572024229798355023),(1764,1819524072808636460),(1777,65289853454952273038524448),(1778,68725986828350),(1795,563017030409134125),(1810,572024230267854903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13043ac822504d1 0x1984350848307f2 0x17cc33b83110126 0x6943e0860b0f42) (w 0x50c4c788c30026 0x8400c82db08ce 0x24014800d000a 0x2dc2002c7b7006a)) (q (w 0x44088820f15d2 0x17fc46c811908de 0x1e8407882db001a 0x14218835b0282) (w 0x24006801905b6 0x40ca40058042 0x1401380088023 0xfb40088008800b))) (q (q (w 0x444c787be8023 0x1f043a181348027 0x1efc00089db0026 0x3400480050022) (w 0x1400680090e6e 0x1f0420980d08027 0x443df89db012e 0x1edc0068009000a)) (q (w 0x1439b80010026 0x26a00cc00d0012 0x277c5bc800f04b6 0x20fc008852d01e6) (w 0x136c04b85e107da 0x1e3c06689db0bee 0x24002813d0032 0x400987b7001a)))) (q (q (q (w 0x7d42c7849c8023 0x5bc0358d6f0822 0x4f400880b511a6 0x17844ed84db0bee) (w 0x4c41f87b70a5a 0x1400c878f07da 0x1439b800d0012 0x1eda008c00d0012)) (q (w 0xda4306894504da 0x1ecc3e083d70216 0x1429981890f6a 0x240088003001a) (w 0x162436740018002 0x16000881906d6 0x1492004c4830dfd 0x88a006c2fb02fe))) (q (q (w 0x1e3c3dd8d9f06ba 0x1efc2f18173084e 0x6c3e089db0002 0x217c0bd80050f42) (w 0x1efc2f184750046 0x15dc00740058002 0x462fa80dd06ce 0x17e4009c0d50a95)) (q (w 0x16000885f000a 0x9dc20089470b39 0xaec00082fb057a 0x4cc590825d075e) (w 0xeec2e187ad07c2 0x1fdc546879b1802 0x13e42ac80d909b2 0x44022802310be))))) (q (q (q (q (w 0xf8429085e302e6 0x5a008c001084e 0x5e00084b90bd6 0x5c2ea80110fc1) (w 0x2a3460085f90002 0x178c2908173000a 0x43df842707c2 0x19ec0644005800e)) (q (w 0x41f688290f7a 0x19ec21980c8800f 0x13e400340118002 0x163df80050002) (w 0x1e00082e31659 0x41b5819705dd 0x1624137827504aa 0x1431284f910be))) (q (q (w 0x401180011032 0x662288bd4802f 0x1ed400080050bc6 0x306c00240218f42) (w 0xaf415a40278f42 0xf24266845111b2 0xdfc253813d000a 0x10c442f86bb08e2)) (q (w 0x8401387b70002 0x4d2010c0010046 0x48400080050046 0x78c59740218042) (w 0x9e306828115d2 0x2ac2828a231939 0xa60008625046e 0x1ed41f08005084e)))) (q (q (q (w 0x17e442f8012806b 0x843da80350002 0x86010878e8027 0x1f046e486e30f15) (w 0xecc0d082150666 0x5a4029880b057a 0x22ec05b87bb13b6 0x8c33487a10c0a)) (q (w 0x40028253011a 0x4c01087b7002e 0x5e422880b08027 0x2dc21882bd0b6e) (w 0x23400980010c4a 0x400b80050042 0x58c0f3803a800b 0x4e1b58191037a))) (q (q (w 0x82002c0050f79 0x24da002c005173a 0x2b400740178782 0xb8c015822d007a) (w 0xe8c2c385890aca 0xdac40c85590d9e 0x25ec21040218002 0x95413a83890b96)) (q (w 0x1df402484090266 0x119c27c802501a6 0xdac40c844109f6 0x67a015c001000a) (w 0xac01ac00f00b2 0x13e403a844109f6 0x41b58819000a 0x863da80210f7e)))))) (q (q (q (q (q (w 0x2617d80090ff9 0xdf468e8dbb006d 0x66455a860d112a 0x143df87b308c2) (w 0x12f4486402b8f76 0x76c2b5802704a2 0x183417d8b2f1c4a 0x9e0008507000a)) (q (w 0xd8c06186b70e0d 0x15b4285824f156e 0x22546cf88db0516 0x74a01bc2fb02fe) (w 0x9c0cc4039963e 0x662013c7bf0056 0x1c4c015c9db006e 0x1eec000855909f2))) (q (q (w 0x42ac84f90e26 0xae01587ba806f 0xabc2bc85650071 0xdc0b4802b03fa) (w 0x1427c80270ab2 0x843de878f0002 0x5c4d440218f6a 0x12ec00287a301ca)) (q (w 0x72200bc0010c1a 0x8601080278002 0x622015c0230f59 0xde20380051836) (w 0xf5c30683691061 0x1e4409881f7078a 0x101c00284df006e 0xdc0c7802e806f)))) (q (q (q (w 0x1ef40108005080e 0x12c40c8016805f 0x1ec4203840b0a5a 0x8c3d181bf0006) (w 0x1eaa00bc001000a 0x14cc1f889370996 0x1ec420584f9002e 0x1e40df83d70006)) (q (w 0x8c02584bb0f46 0x840008005080e 0x4017802b005e 0x8600287b2802f) (w 0x1f04015c73f06bd 0x194c3da8021176a 0x1e3c00080170a8a 0xbe0008270802f))) (q (q (w 0x2b201bc00104dd 0x405940398002 0xf600088708077 0x13ca01fc00109d9) (w 0x427c40438002 0x11e0008252808b 0x5a2024c00104a9 0x40b6404d8002)) (q (w 0x14600082ea809f 0x143a02ac00110c5 0x429b40578002 0x16e000853a80b3) (w 0x152202fc0010a85 0x42b240618002 0x196000859480c7 0x2a033c00103e1))))) (q (q (q (q (w 0x421e400b8002 0x1be00085be80d7 0x1792039c0010971 0x42f440778002) (w 0x1f6000858080f3 0x18c2040c0010c09 0x40d340838002 0x23e000832c8113)) (q (w 0x1962049c00104c1 0x404640978002 0x266000827c811b 0x189a04dc0010cb5) (w 0x4334409f8002 0x29600080e68147 0x217a053c0010561 0x417640a98002))) (q (q (w 0x2b600088188157 0x582011c0010045 0x402940af8002 0x2ce00085b680a7) (w 0x36a05ac00102b9 0x403a40b78002 0x22e000808a80eb 0x12aa05cc0010a7d)) (q (w 0x424940bb8002 0x32600080e08187 0xa52065c0010a01 0x21c3db40018002) (w 0x5c01081bf0f6a 0x2b41f940d18f7e 0x1024024802f057a 0x1d401a80250efa)))) (q (q (q (w 0xdac0568507008a 0x1eda012c0d10042 0x340cc402f802e 0x8c3d0842b080e) (w 0x90a006c1170f7a 0x15bc2b688db03b6 0x48c30682fb112a 0x17ec001810b110a)) (q (w 0x18f43de403582fe 0x8c01a80171056 0x94017800d000a 0x1efa006c02101a2) (w 0x6fc3da8017810e 0xb0c16981de804b 0x1260dc87fd1442 0xbec3128a270371))) (q (q (w 0x1b5c027876e81a3 0x10ac06784a31266 0x13e2fa81870a72 0x34017802501a2) (w 0x13c04240d18042 0x84085800d01a2 0x13c3d54085805e 0xbc011800d010a)) (q (w 0xbc010810b0f6a 0x845e68024809f 0x1fbc29c80c10fee 0x13c01786cb001a) (w 0x8c02786cb0f5a 0x1ef2006c78f005e 0x66c3e540258132 0x20403a800e805f))))))) (q (q (q (q (q (q (w 0x4c00680ad008a 0x4e006808b015a 0x18c02b804d0141 0x11404088bb016e) (w 0x326a027c00d0bf2 0x17e4029800105aa 0x13e02787be80eb 0x13e02780750019)) (q (w 0x2343f980710fed 0x140178013001a 0x13e02787b480e3 0x122c07e82830709) (w 0x19c036851680eb 0x1a04003800d04fe 0x1340288056800f 0x1f1409e80070106))) (q (q (w 0x114140820f00ea 0x334009804f00a6 0x602003c00d000a 0xccc46c821b0442) (w 0x1efc16a83371b66 0x1426f802f000e 0x1e00680530026 0x1c2017cbcd037d)) (q (w 0x34003802f00be 0x79c1cc4007809e 0x13405580591afe 0x22ec5d8810700b6) (w 0x140228081110e 0x2ed42f6808d008e 0x1e0038545001a 0x1eac3d685330815)))) (q (q (q (w 0x23400284070046 0x4e0038013001a 0xaf403186990f5d 0x16c026809d00ae) (w 0x29c06f807d0142 0x8400987b50bf2 0x4e003800d008a 0x1c3d2800d13a6)) (q (w 0x22ec07f805a8043 0x4c2f680450102 0x8403d80e5001a 0x1a1c00380050f46) (w 0x3400985ed130e 0x160068013005a 0x109c0678c5d1655 0xf8402180a900c2))) (q (q (w 0x1ed43d98007800a 0x25c035800e801b 0x62c0c880630086 0x11c0618107051a) (w 0x8600287b88027 0xcd4246890b043d 0xaec1608b730992 0x227c1f6805d0266)) (q (w 0x1e3c006802105f6 0x19341a58800805b 0xb04246807f043e 0x14bc19a84c905a2) (w 0x118c09982bb16e6 0xb417d889f0042 0x1ef43db878f001a 0x2d40e9402d8f42))))) (q (q (q (q (w 0xe403780370566 0x2c2017c0b9001e 0xaf403187bf0e92 0x32400080b7005e) (w 0xbe2fc83ed0c8a 0xecc05882c30121 0xf9c082403788c2 0x108402081cf01da)) (q (w 0x15c00781710832 0x16c031803b013e 0x17e405b809b0176 0xdc3df8005007e) (w 0x297c5b98483091a 0x191401780df0502 0x1edc016800d00a6 0x3601187b50f42))) (q (q (w 0x18342308a290c5d 0x1e843d984d90f7e 0x1edc0118007001a 0x3605e80078f6a) (w 0x101c02582fb018d 0x1efc00680070916 0xb660d8006801f 0x3e0078109000d)) (q (w 0x12c3e482fb01dd 0x3c0068007080e 0x3600381bf0f7e 0x3600680bf000d) (w 0x1efc20381bf0329 0x32c45d8012801f 0x6fc00787cb0f36 0x3600680070f7e)))) (q (q (q (w 0x1c00684250f41 0x1efc414853c801b 0x101c00684050bf6 0x2bc5954013800e) (w 0x2a44b780770b82 0x1401e810d0866 0xac3d1402f801a 0x3401780071836)) (q (w 0x14c262402b8026 0x1ecc230848b0f1e 0xbc003835f006f 0x3600680130056) (w 0x61400380bd0f7d 0xecc11c4013800e 0x122c3068879088a 0xac029878e8057))) (q (q (w 0x343d080071836 0x14d4205400d8026 0x4e00287a90f5a 0x343df803d0021) (w 0xcf45758de28023 0x1e3c02380530146 0x1421980a90016 0x34003848b005a)) (q (w 0xda005c7a10022 0x1c00581851836 0x1edc011800d06be 0x3d2005c087000f) (w 0x14cc6c7400d818a 0x1c25d82b88023 0xb540dc402b85f6 0xbec30987bf0056)))))) (q (q (q (q (q (w 0x1a43da402b800e 0x108c014402d8f7e 0x2ca014c79307c2 0xb401484310032) (w 0x113a00cc0070056 0x33c03c80f9139e 0xa6003842b027a 0x2e3df800b0f69)) (q (w 0x3692014c0290f69 0x6c446d80150062 0x7ac10d8177036a 0xbec00480158092) (w 0x2601085350016 0x12424185070839 0x2dc14982f30ffa 0x17e406a82810002))) (q (q (w 0x1c215804700a6 0x1c21580090f1e 0x52000c0290016 0xc9c00382fb006a) (w 0x8401485350016 0x2600c80010f86 0x5619380330665 0x337c2b682d50e31)) (q (w 0x24c14687d502ea 0x3345af801505e6 0x1dac029828115d2 0x381c00087c30012) (w 0x8400384bb0052 0x6005860d0032 0x2caa004c017000d 0x10c1f080f30eee)))) (q (q (q (w 0x1421587cb00aa 0x4f406782d5129e 0x1ed40048007022e 0x32000c0270002) (w 0x2609e84310152 0x117404984ef1181 0x2e46c82f308de 0x1c08580090f65)) (q (w 0x94003400d8002 0x2006c00d002b 0x2940b3400f801e 0x4f407d8b9f01ea) (w 0x1402184310152 0xada00bc007000b 0x46000801105aa 0x2ba404a800b12d1))) (q (q (w 0x5c008876b00a6 0x1c08584070976 0x3c3068e07064e 0x4010800d0a6a) (w 0x5c0118012800f 0x1c000800d080e 0x17ec00a40018f7a 0x12bc04740018002)) (q (w 0x194372817306fe 0x327a003c7830cd6 0x43e0400b8912 0x400380028003) (w 0x2400e87b6801b 0x6c001800d0fb2 0x1400140098002 0x7c3df801d0f6e))))) (q (q (q (w 0x1ef400080030012 0xf41d48000800b 0x1601187a1000a 0x1e00080070f7d) (w 0x1eda004c2f91bc9 0x8c3d98007026a 0x1e3d980010296 0xc3de400d87da)) (q (w 0x522001c00d0002 0x11841d980090016 0x4cc0df82d51786 0x1ca002c005000e) (w 0x1e00080030ce2 0x1ed43db80050041 0x2240004005800e 0xa000c7a1000a))) (q (w 0x1180010132 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h64 h76 h79 h92 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1143 21),Z2167,(R Z3100 u92 92)⟩,⟨Z404,Z1355,(R Z2380 u78 78),(R u120 Z3304 120)⟩,⟨(R u79 Z656 79),Z1571,Z2591,Z3645⟩,⟨Z946,Z1905,Z2849,Z4041⟩⟩,⟨⟨(R u65 Z63 65),Z1193,Z2222,(R u121 Z3144 121)⟩,⟨(R u14 Z466 14),(R u21 Z1461 21),Z2414,Z3326⟩,⟨(R u79 Z771 79),Z1597,Z2641,Z3757⟩,⟨Z989,(R u37 Z1960 37),(R u120 Z2910 120),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),(R u37 Z2290 37),Z3209⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1503 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u79 Z813 79),(R Z1655 u92 92),(R u120 Z2680 120),Z3866⟩,⟨(R Z1039 u92 92),Z2011,(R u121 Z2937 121),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1288,Z2341,Z3260⟩,⟨Z558,Z1530,Z2545,Z3557⟩,⟨Z923,Z1785,(R u120 Z2794 120),Z4017⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u121 Z2980 121),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),Z2188,(R Z3104 u92 92)⟩,⟨(R u1 Z420 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,(R u120 Z3308 120)⟩,⟨(R u14 Z674 14),(R u79 Z1582 79),Z2600,Z3661⟩,⟨(R Z962 u17 17),(R u37 Z1910 37),(R u120 Z2887 120),Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u56 56),Z2255,Z3178⟩,⟨(R u14 Z478 14),(R u85 Z1475 85),(R u79 Z2418 79),Z3359⟩,⟨(R u79 Z775 79),Z1608,Z2645,Z3773⟩,⟨Z996,(R u37 Z1971 37),(R u57 Z2925 57),Z4071⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R u101 Z2317 101),Z3231⟩,⟨(R u76 Z542 76),(R u14 Z1510 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨Z883,Z1712,Z2688,Z3872⟩,⟨(R u21 Z1046 21),(R u120 Z2045 120),(R u121 Z2941 121),Z4117⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3291⟩,⟨(R u76 Z598 76),Z1541,Z2557,Z3609⟩,⟨Z927,Z1809,(R Z2804 u117 117),Z4023⟩,⟨(R u85 Z1105 85),(R u121 Z2106 121),(R u121 Z3027 121),Z4145⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u65 Z441 65),(R Z1390 u92 92),Z2399,Z3317⟩,⟨(R u14 Z684 14),Z1586,(R (R Z2615 u59 59) u179 179),Z3670⟩,⟨Z970,(R u101 Z1932 101),(R u120 Z2894 120),Z4054⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),(R u76 Z2262 76),(R (R Z3183 u58 58) u190 190)⟩,⟨Z495,(R u85 Z1484 85),Z2425,Z3425⟩,⟨(R u14 Z792 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2651,Z3816⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4078⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1256 u17 17),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z546 76),(R u14 Z1514 14),Z2485,Z3517⟩,⟨Z898,(R (R Z1735 u33 33) u36 36),Z2770,Z3907⟩,⟨(R u85 Z1066 85),Z2052,(R u121 Z2945 121),Z4124⟩⟩,⟨⟨Z353,(R Z1336 u92 92),Z2356,(R u120 Z3295 120)⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1551 u78 78),(R (R Z2565 u58 58) u178 178),Z3613⟩,⟨(R Z932 u81 81),(R u37 Z1873 37),(R (R Z2829 u53 53) u56 56),Z4027⟩,⟨(R u85 Z1110 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2218,(R u121 Z3132 121)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2409,Z3321⟩,⟨(R u14 Z690 14),(R u79 Z1591 79),Z2627,Z3752⟩,⟨Z982,(R u101 Z1937 101),(R u120 Z2906 120),Z4058⟩⟩,⟨⟨(R u1 Z104 1),Z1222,Z2276,Z3205⟩,⟨(R Z510 u78 78),(R u85 Z1493 85),Z2429,Z3446⟩,⟨(R u79 (R u76 Z808 76) 79),Z1634,(R u120 Z2674 120),Z3824⟩,⟨Z1027,(R u101 Z1997 101),(R u121 Z2933 121),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1274 121),Z2335,Z3251⟩,⟨Z554,Z1518,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3524⟩,⟨(R Z906 u17 17),(R (R Z1760 u97 97) u100 100),(R u120 Z2790 120),Z3911⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R u121 Z2976 121),Z4131⟩⟩,⟨⟨(R Z376 u136 136),(R Z1340 u92 92),Z2367,Z3300⟩,⟨(R (R u76 Z616 76) u92 92),Z1558,Z2583,Z3639⟩,⟨Z942,(R u101 Z1889 101),(R u120 Z2839 120),Z4035⟩,⟨(R u21 Z1131 21),Z2161,(R u121 Z3041 121),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),Z2168,(R Z3101 u92 92)⟩,⟨Z406,Z1358,Z2382,(R u120 Z3305 120)⟩,⟨(R u79 Z660 79),(R Z1574 u15 15),Z2592,Z3647⟩,⟨Z954,(R u37 Z1906 37),Z2850,Z4042⟩⟩,⟨⟨(R u65 Z64 65),Z1194,Z2250,(R Z3155 u117 117)⟩,⟨Z469,(R u21 Z1462 21),(R u79 Z2415 79),Z3327⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),Z2642,Z3765⟩,⟨Z990,(R u37 Z1961 37),(R u120 Z2911 120),Z4068⟩⟩,⟨⟨(R u65 Z127 65),Z1229,(R u37 Z2296 37),Z3210⟩,⟨(R (R Z534 u12 12) u15 15),Z1504,(R (R Z2457 u44 44) u176 176),Z3495⟩,⟨(R u76 Z820 76),Z1656,Z2682,Z3867⟩,⟨(R Z1040 u92 92),Z2020,(R u121 Z2938 121),Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1305,(R u14 Z2342 14),Z3261⟩,⟨(R u76 Z592 76),Z1533,Z2547,Z3560⟩,⟨Z924,(R (R Z1787 u33 33) u36 36),(R u120 Z2795 120),Z4018⟩,⟨(R Z1102 u150 150),(R u121 Z2096 121),(R u121 Z2981 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,Z3309⟩,⟨(R u14 Z677 14),Z1583,Z2606,Z3663⟩,⟨Z967,(R u37 Z1911 37),(R u120 Z2888 120),Z4049⟩⟩,⟨⟨(R u65 Z70 65),Z1213,(R u76 Z2256 76),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,(R u85 Z1478 85),Z2420,Z3384⟩,⟨(R u79 Z776 79),Z1609,Z2646,Z3774⟩,⟨Z1002,(R u37 Z1972 37),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1511,Z2482,Z3501⟩,⟨Z894,Z1729,(R u120 Z2691 120),Z3902⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R u121 Z2942 121),Z4121⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2347 14),(R u120 Z3292 120)⟩,⟨(R u76 Z600 76),Z1544,Z2560,Z3610⟩,⟨Z928,Z1811,Z2806,Z4024⟩,⟨(R u85 Z1106 85),(R Z2112 u97 97),(R u121 Z3028 121),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),Z2201,(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),(R Z2404 u15 15),Z3318⟩,⟨(R u14 Z687 14),(R u79 Z1587 79),(R (R Z2616 u59 59) u179 179),Z3689⟩,⟨Z971,(R u101 Z1933 101),(R u120 Z2895 120),Z4055⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),(R u76 Z2265 76),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z499 76),(R u85 Z1487 85),(R u79 Z2426 79),Z3427⟩,⟨(R u14 Z793 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2656,Z3817⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1988 101),(R u121 Z2930 121),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1265 121),Z2330,Z3239⟩,⟨(R u76 Z547 76),Z1515,Z2486,Z3519⟩,⟨Z899,Z1755,Z2771,Z3908⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2057 120),(R u121 Z2973 121),Z4125⟩⟩,⟨⟨Z370,(R Z1337 u92 92),Z2358,Z3296⟩,⟨(R u76 Z613 76),Z1553,(R (R Z2566 u58 58) u178 178),Z3632⟩,⟨(R Z934 u81 81),(R u37 Z1875 37),(R (R Z2830 u53 53) u56 56),Z4032⟩,⟨(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1187,Z2219,(R u121 Z3137 121)⟩,⟨Z455,(R u21 Z1452 21),Z2411,Z3322⟩,⟨(R (R u14 Z695 14) u142 142),Z1592,Z2630,Z3754⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),(R u120 Z2907 120),Z4062⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1223 120),(R u37 Z2278 37),Z3206⟩,⟨Z512,Z1496,Z2435,Z3470⟩,⟨(R u79 (R u76 Z809 76) 79),Z1647,Z2675,Z3825⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R u121 Z2934 121),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1277 121),(R u14 Z2336 14),Z3252⟩,⟨(R u79 Z555 79),(R u14 Z1519 14),(R u121 Z2516 121),Z3525⟩,⟨(R Z908 u17 17),(R (R Z1761 u97 97) u100 100),(R u120 Z2791 120),Z3915⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u121 Z2977 121),Z4132⟩⟩,⟨⟨(R Z377 u136 136),Z1341,Z2369,(R u120 Z3301 120)⟩,⟨(R (R u76 Z617 76) u92 92),Z1560,Z2588,Z3641⟩,⟨Z943,(R u101 Z1891 101),(R u120 Z2840 120),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u21 Z1133 21),Z2164,Z3052,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),Z2169,(R Z3102 u92 92)⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3306⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1577 u15 15),Z2593,Z3649⟩,⟨Z956,(R u37 Z1907 37),(R Z2858 u117 117),Z4043⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2252,Z3158⟩,⟨(R u14 Z476 14),(R u21 Z1467 21),Z2416,Z3328⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),Z2643,Z3767⟩,⟨Z992,(R u37 Z1969 37),(R u57 Z2923 57),Z4069⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R Z2299 u173 173),Z3211⟩,⟨(R u79 (R u76 Z539 76) 79),(R u14 Z1506 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u76 Z821 76),(R Z1657 u92 92),(R u120 Z2684 120),Z3868⟩,⟨(R Z1041 u92 92),Z2026,(R u121 Z2939 121),Z4115⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,Z3262⟩,⟨(R u76 Z595 76),Z1537,Z2551,Z3561⟩,⟨Z925,(R (R Z1788 u33 33) u36 36),Z2797,Z4019⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z2982 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),Z2390,(R u120 Z3310 120)⟩,⟨(R u14 Z681 14),Z1584,Z2610,Z3665⟩,⟨Z968,(R u37 Z1912 37),(R u120 Z2889 120),Z4050⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1215 120),(R u76 Z2259 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z488 76),(R u85 Z1481 85),(R u79 Z2421 79),Z3385⟩,⟨Z777,Z1614,Z2647,Z3794⟩,⟨Z1005,(R u37 Z1973 37),(R u57 Z2927 57),Z4076⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u14 Z1512 14),Z2483,Z3505⟩,⟨Z896,Z1732,(R Z2697 u100 100),Z3903⟩,⟨(R u85 Z1060 85),(R u120 Z2047 120),(R u121 Z2943 121),Z4122⟩⟩,⟨⟨(R u79 Z346 79),Z1331,(R u14 Z2348 14),Z3293⟩,⟨(R u76 Z604 76),(R Z1547 u78 78),(R (R Z2562 u58 58) u178 178),Z3611⟩,⟨Z929,(R (R Z1813 u97 97) u100 100),Z2823,Z4025⟩,⟨(R u85 Z1107 85),Z2117,(R u121 Z3029 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),Z2214,(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R Z1392 u92 92),(R Z2406 u15 15),Z3319⟩,⟨(R u14 Z688 14),Z1588,(R (R Z2618 u59 59) u179 179),Z3694⟩,⟨Z972,(R u101 Z1934 101),(R u120 Z2901 120),Z4056⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R u76 Z2268 76),Z3200⟩,⟨(R u76 Z500 76),(R u85 Z1488 85),(R u79 Z2427 79),Z3428⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2662,Z3820⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1995 101),(R u121 Z2931 121),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1268 121),Z2332,Z3242⟩,⟨(R u76 Z548 76),(R u14 Z1516 14),Z2487,Z3521⟩,⟨Z901,Z1757,(R (R Z2776 u53 53) u56 56),Z3909⟩,⟨Z1076,Z2064,(R u121 Z2974 121),Z4126⟩⟩,⟨⟨Z373,(R Z1338 u92 92),Z2361,(R u120 Z3298 120)⟩,⟨(R (R u76 Z614 76) u92 92),Z1554,(R (R Z2567 u58 58) u178 178),Z3633⟩,⟨Z936,(R u37 Z1879 37),(R u120 Z2837 120),Z4033⟩,⟨Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1188,Z2220,(R u121 Z3138 121)⟩,⟨Z459,(R u21 Z1456 21),(R u79 Z2412 79),Z3323⟩,⟨(R u79 Z760 79),(R u79 Z1595 79),Z2636,Z3755⟩,⟨(R Z985 u81 81),(R u101 Z1940 101),(R u120 Z2908 120),Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),(R u37 Z2284 37),Z3207⟩,⟨Z528,Z1500,Z2439,Z3488⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1653 u92 92),Z2677,Z3854⟩,⟨(R Z1037 u92 92),(R u101 Z1999 101),(R u121 Z2935 121),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1280 121),(R u14 Z2339 14),Z3258⟩,⟨(R u79 Z556 79),(R u14 Z1520 14),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3545⟩,⟨Z920,Z1765,(R u120 Z2792 120),Z3916⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u121 Z2978 121),Z4133⟩⟩,⟨⟨Z401,Z1352,Z2372,Z3302⟩,⟨Z618,Z1562,Z2589,Z3642⟩,⟨Z944,(R u101 Z1895 101),(R u120 Z2841 120),Z4039⟩,⟨(R u21 Z1140 21),Z2165,Z3090,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1157 85),Z2170,(R Z3103 u92 92)⟩,⟨(R u1 Z414 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,(R u120 Z3307 120)⟩,⟨(R u14 Z672 14),Z1580,Z2594,Z3651⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),(R u120 Z2886 120),Z4047⟩⟩,⟨⟨(R u65 Z66 65),Z1199,(R u76 Z2253 76),Z3166⟩,⟨(R u14 Z477 14),(R Z1470 u157 157),(R u79 Z2417 79),Z3351⟩,⟨(R u79 Z774 79),Z1606,Z2644,Z3769⟩,⟨Z995,(R u37 Z1970 37),(R u57 Z2924 57),Z4070⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),(R u101 Z2304 101),Z3227⟩,⟨(R u76 Z541 76),Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3498⟩,⟨(R u76 Z822 76),(R Z1658 u92 92),(R u120 Z2686 120),Z3871⟩,⟨(R u21 Z1044 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2940 121),Z4116⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2345 14),Z3263⟩,⟨(R u76 Z596 76),Z1539,Z2553,Z3608⟩,⟨Z926,Z1808,Z2798,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3026 121),Z4141⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),(R Z1389 u92 92),Z2394,Z3313⟩,⟨(R u14 Z683 14),(R u79 Z1585 79),Z2613,Z3668⟩,⟨Z969,(R u37 Z1913 37),(R u120 Z2893 120),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨Z88,Z1216,Z2261,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z489 76),(R u85 Z1482 85),(R u79 Z2424 79),Z3424⟩,⟨(R u14 Z791 14),Z1620,Z2649,Z3810⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1985 101),(R u57 Z2928 57),Z4077⟩⟩,⟨⟨Z147,(R u57 Z1251 57),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1513,Z2484,Z3506⟩,⟨Z897,(R (R Z1734 u33 33) u36 36),Z2753,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),(R u120 Z2051 120),(R u121 Z2944 121),Z4123⟩⟩,⟨⟨(R Z349 u69 69),(R Z1335 u92 92),(R u14 Z2349 14),Z3294⟩,⟨(R u76 Z606 76),(R Z1550 u78 78),(R (R Z2563 u58 58) u178 178),Z3612⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u100 100),Z2824,Z4026⟩,⟨(R u85 Z1109 85),Z2135,(R u121 Z3036 121),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,Z2217,(R Z3129 u53 53)⟩,⟨(R u65 Z449 65),Z1393,(R Z2408 u15 15),Z3320⟩,⟨(R u14 Z689 14),(R u79 Z1589 79),(R (R Z2619 u59 59) u179 179),Z3696⟩,⟨Z980,(R u101 Z1936 101),(R u120 Z2904 120),Z4057⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),(R Z2270 u100 100),Z3204⟩,⟨(R u76 Z501 76),(R u85 Z1490 85),(R u79 Z2428 79),Z3430⟩,⟨(R (R Z802 u12 12) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2669 u56 56),Z3823⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1996 101),(R u121 Z2932 121),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1271 121),(R u14 Z2333 14),Z3247⟩,⟨(R u79 Z551 79),(R u14 Z1517 14),(R u57 Z2490 57),Z3522⟩,⟨Z903,Z1758,(R (R Z2777 u53 53) u56 56),Z3910⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u121 Z2975 121),Z4130⟩⟩,⟨⟨(R Z374 u136 136),Z1339,Z2366,(R u120 Z3299 120)⟩,⟨(R (R u76 Z615 76) u92 92),Z1557,Z2580,Z3635⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2838 120),Z4034⟩,⟨(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3040 121),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1190,Z2221,(R u121 Z3143 121)⟩,⟨(R u14 Z465 14),(R u21 Z1458 21),Z2413,Z3325⟩,⟨(R u79 Z766 79),(R u79 Z1596 79),Z2639,Z3756⟩,⟨(R Z988 u81 81),(R u37 Z1959 37),(R u120 Z2909 120),Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1226 120),(R u37 Z2287 37),Z3208⟩,⟨Z532,Z1501,Z2444,Z3489⟩,⟨(R u79 Z811 79),(R Z1654 u92 92),(R u120 Z2678 120),Z3865⟩,⟨Z1038,(R u101 Z2000 101),(R u121 Z2936 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1282 u81 81),Z2340,Z3259⟩,⟨(R u79 Z557 79),Z1527,Z2541,Z3546⟩,⟨Z922,Z1782,(R u120 Z2793 120),Z3917⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u121 Z2979 121),Z4134⟩⟩,⟨⟨Z403,Z1353,(R Z2377 u78 78),Z3303⟩,⟨(R (R Z644 u5 5) u15 15),Z1566,Z2590,Z3644⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2842 120),Z4040⟩,⟨(R u21 Z1142 21),Z2166,Z3099,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
