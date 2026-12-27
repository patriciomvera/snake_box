import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2722817 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1387137825643986964) (lf 1008928926708973774) (lf 105563317338136)) (node (lf 113261375774854) (lf 581699) (lf 68726792429645) (lf 16644571200)) (node (lf 972861642219094152) (lf 1794243) (lf 16980353213) (lf 972861642219094152)) (node (lf 1384489) (lf 9076798002144061571270) (lf 3342667) (lf 1384489))) (node (node (lf 11074084997) (lf 4228358203) (lf 1062977070778040516) (lf 116558702215196)) (node (lf 46732801122323) (lf 125908377215173) (lf 1958097) (lf 16912449603)) (node (lf 204817) (lf 14966972615) (lf 16980582593) (lf 204817)) (node (lf 1433763) (lf 136904298930389) (lf 3375457) (lf 1433763))) (node (node (lf 11208351879) (lf 68723570810925) (lf 9076870068535266164902) (lf 15302156388)) (node (lf 99516071190661) (lf 118211393167559) (lf 2023603) (lf 125359358771296)) (node (lf 1351843) (lf 14027399313) (lf 3514795) (lf 1351843)) (node (lf 12819243183) (lf 14967070875) (lf 3211631) (lf 12819243183))) (node (node (lf 110510650499205) (lf 8523358271) (lf 16712016101) (lf 117659824472116)) (node (lf 118207768879251) (lf 119310502125705) (lf 2056315) (lf 16913465468)) (node (lf 6641602578041397330052) (lf 12544200348022960848916) (lf 3424565) (lf 6641602578041397330052)) (node (lf 11879653521) (lf 139103053717661) (lf 3506557) (lf 11879653521)))) (node (node (node (lf 1597573) (lf 103366241173668) (lf 1585320401457348688) (lf 117657945423896)) (node (lf 936845489248256136) (lf 1630403) (lf 15906676941) (lf 13423370312)) (node (lf 119859250946194) (lf 14027432133) (lf 1720444884026638398) (lf 119859250946194)) (node (lf 128104447402149) (lf 9076798002144061472918) (lf 3424597) (lf 128104447402149))) (node (node (lf 11074183301) (lf 12685107355) (lf 1062977070777794724) (lf 138548935098396)) (node (lf 46732801187861) (lf 125907840311429) (lf 1712305) (lf 116561655005256)) (node (lf 794641) (lf 1712209) (lf 2040001) (lf 794641)) (node (lf 7315267629) (lf 136903762026649) (lf 3375461) (lf 7315267629))) (node (node (lf 13356032135) (lf 103916399665309) (lf 57731273269289) (lf 2031779)) (node (lf 117108525670533) (lf 118210990497927) (lf 1728691) (lf 16644833376)) (node (lf 1351717) (lf 6107619411) (lf 3522841) (lf 1351717)) (node (lf 16040583343) (lf 68725987057749) (lf 3359091) (lf 16040583343))) (node (node (lf 92919001391241) (lf 12953575599) (lf 136904835899561) (lf 138550545711156)) (node (lf 14429642899) (lf 7969930299079227113608) (lf 17114833147) (lf 14429642899)) (node (lf 1368103) (lf 990910679573217428) (lf 3408193) (lf 1368103)) (node (lf 3557187603) (lf 53332690034775) (lf 3408255) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 103366241058964) (lf 15504023779) (lf 16644243480)) (node (lf 10403094675) (lf 46734412161093) (lf 69826438291503) (lf 15033172035)) (node (lf 846763051944411276) (lf 15906480325) (lf 17114833145) (lf 846763051944411276)) (node (lf 1044931881915957412) (lf 119311441764505) (lf 3359063) (lf 1044931881915957412))) (node (node (lf 1105927) (lf 16845856923) (lf 13208364209916567371846) (lf 12886237248)) (node (lf 99516071190675) (lf 8412634141899923931268) (lf 1007667) (lf 139651399532616)) (node (lf 6509797393) (lf 14027448521) (lf 3187075) (lf 6509797393)) (node (lf 12684992677) (lf 136903761928345) (lf 3539301) (lf 12684992677))) (node (node (lf 40134926082057) (lf 139101174472885) (lf 128108608659657) (lf 11274838056)) (node (lf 7822122132367603810436) (lf 7896134315035445444742) (lf 16712130775) (lf 16644866148)) (node (lf 55528088969221) (lf 14295916691) (lf 3195179) (lf 55528088969221)) (node (lf 11879702697) (lf 68725718556749) (lf 3252619) (lf 11879702697))) (node (node (lf 7379454313395251101828) (lf 1144019871287689390) (lf 15638012073) (lf 109964048269376)) (node (lf 1261021641035644936) (lf 8560262142083443753096) (lf 9372081034554964132026) (lf 1261021641035644936)) (node (lf 11745435815) (lf 1761367) (lf 3408201) (lf 11745435815)) (node (lf 1532083) (lf 69825498701903) (lf 85771570872336) (lf 1532083)))) (node (node (node (lf 2483101701) (lf 135252682358934) (lf 13134568226422340206660) (lf 98966515908636)) (node (lf 12013723795) (lf 55530236715013) (lf 16040911055) (lf 15435874371)) (node (lf 990895282651824268) (lf 7449731143) (lf 2089185) (lf 990895282651824268)) (node (lf 10994736881380318609442) (lf 136903762043081) (lf 3490135) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 35738221977629) (lf 131407143297191) (lf 14227767331)) (node (lf 117110136283283) (lf 47834058006599) (lf 1666398938913718322) (lf 139652204838996)) (node (lf 6510092313) (lf 15101206733) (lf 3326211) (lf 6510092313)) (node (lf 8707709976289488437388) (lf 14967087323) (lf 3457383) (lf 8707709976289488437388))) (node (node (lf 110511187370119) (lf 139100905971869) (lf 15638257833) (lf 105565196386356)) (node (lf 47830433718279) (lf 12101532530700077023300) (lf 16577781975) (lf 16644882534)) (node (lf 99517145063557) (lf 1744981) (lf 3178801) (lf 99517145063557)) (node (lf 106114751766673) (lf 123709890928845) (lf 3375485) (lf 106114751766673))) (node (node (lf 95118293082253) (lf 12953575613) (lf 1958123) (lf 125357211287616)) (node (lf 119307280490633) (lf 1794253) (lf 1711436586065690684) (lf 119307280490633)) (node (lf 11745419399) (lf 1540282755446259734) (lf 3162443) (lf 11745419399)) (node (lf 29140480991253) (lf 8523604055) (lf 123154966773776) (lf 29140480991253))))) (node (node (node (node (lf 1106053) (lf 11363464594523139899412) (lf 1144037465621479630) (lf 10201096216)) (node (lf 1187857) (lf 680003) (lf 68726792429613) (lf 138551351017536)) (node (lf 118757524684936) (lf 1053962173398220994) (lf 2089087) (lf 118757524684936)) (node (lf 22542605918217) (lf 8191327264458147414166) (lf 3293521) (lf 22542605918217))) (node (node (lf 13221568645) (lf 4094124083) (lf 1062977070778040484) (lf 117658213859356)) (node (lf 29139004497941) (lf 117111478853765) (lf 1958065) (lf 16913031292)) (node (lf 532505) (lf 16040714439) (lf 2072801) (lf 532505)) (node (lf 1532067) (lf 123709622493337) (lf 3408225) (lf 1532067))) (node (node (lf 13355835527) (lf 68723570810909) (lf 1908841) (lf 15436374118)) (node (lf 117108257235077) (lf 127007486189767) (lf 2056371) (lf 126458870415456)) (node (lf 1368227) (lf 15101206673) (lf 3547567) (lf 1368227)) (node (lf 12819226791) (lf 1810525) (lf 3309935) (lf 12819226791))) (node (node (lf 92919001325701) (lf 8523341883) (lf 15638241481) (lf 123157382692916)) (node (lf 10268893319) (lf 128106595147913) (lf 8523849851) (lf 17047683198)) (node (lf 8412490009117514285188) (lf 1531274456545656852) (lf 3506485) (lf 8412490009117514285188)) (node (lf 12953460881) (lf 9298167940976811344076) (lf 3539325) (lf 12953460881)))) (node (node (node (lf 1204359) (lf 103366241173652) (lf 1013431976714764496) (lf 123155503644696)) (node (lf 936845489248239752) (lf 1728707) (lf 15906676909) (lf 14227767363)) (node (lf 1286173) (lf 14832771277) (lf 17114816703) (lf 1286173)) (node (lf 128104447402121) (lf 9076798001593970114710) (lf 3473749) (lf 128104447402121))) (node (node (lf 13221666949) (lf 16845873339) (lf 1892455) (lf 139648446742556)) (node (lf 46732801122309) (lf 125908377182341) (lf 1071986469257216176) (lf 123158724870216)) (node (lf 794689) (lf 53331750412361) (lf 16711950529) (lf 794689)) (node (lf 7315365933) (lf 136904298930377) (lf 3391845) (lf 7315365933))) (node (node (lf 1122313) (lf 139100906021045) (lf 57731139051561) (lf 16912769148)) (node (lf 117110136348821) (lf 127007083520135) (lf 1126035161941164210) (lf 138553498501216)) (node (lf 29140078370853) (lf 5839151123) (lf 3309863) (lf 29140078370853)) (node (lf 1450033) (lf 53332555767837) (lf 3391859) (lf 1450033))) (node (node (lf 110511187435657) (lf 17114341567) (lf 128108474212521) (lf 139650057355316)) (node (lf 14429642887) (lf 8560226109437932765320) (lf 16980598971) (lf 14429642887)) (node (lf 56628003282983) (lf 972894631594852500) (lf 3522881) (lf 56628003282983)) (node (lf 11289668610479358230546) (lf 53332690001999) (lf 3441023) (lf 11289668610479358230546)))) (node (node (node (lf 1597587) (lf 12819259559) (lf 8634112179769926238370) (lf 138548666662936)) (node (lf 12013707411) (lf 55530505183301) (lf 13503516619794991923246) (lf 15033983072)) (node (lf 990878240020267148) (lf 13758931085) (lf 2089209) (lf 990878240020267148)) (node (lf 1044928033423917192) (lf 123709622509769) (lf 3408215) (lf 1044928033423917192))) (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 13208337187768711561254) (lf 1335363)) (node (lf 117108257235091) (lf 8412670170696942895236) (lf 811091) (lf 123159530176596)) (node (lf 6510092317) (lf 15101206735) (lf 3227907) (lf 6510092317)) (node (lf 11611185293) (lf 9150593986187843240136) (lf 3359079) (lf 11611185293))) (node (node (lf 84122371432583) (lf 106115557073053) (lf 128108608659625) (lf 116559507521576)) (node (lf 1237015) (lf 8486430125394151096454) (lf 2040055) (lf 138553766936676)) (node (lf 55528894341157) (lf 14698602707) (lf 3244331) (lf 55528894341157)) (node (lf 106114751783057) (lf 68725718556701) (lf 3449251) (lf 106114751783057))) (node (node (lf 7379454317793297612932) (lf 1581121) (lf 136904835670185) (lf 116561118134336)) (node (lf 84122774184073) (lf 12175328519692063703106) (lf 2072701) (lf 84122774184073)) (node (lf 127005338443943) (lf 1540282755446358086) (lf 3424585) (lf 127005338443943)) (node (lf 1466515) (lf 8523620447) (lf 10939924496) (lf 1466515)))) (node (node (node (lf 2483200005) (lf 135251876954262) (lf 13134568226422340206628) (lf 105563585773596)) (node (lf 14161207443) (lf 55531042021381) (lf 16040911023) (lf 15436636262)) (node (lf 516119) (lf 14027448519) (lf 2089153) (lf 516119)) (node (lf 1433773) (lf 119311441666201) (lf 3539287) (lf 1433773))) (node (node (lf 11208302727) (lf 68723839311925) (lf 9076870068535266394310) (lf 14228414548)) (node (lf 86321931657349) (lf 56630687899719) (lf 2056439) (lf 123159664394326)) (node (lf 319523) (lf 123709085556881) (lf 3350935) (lf 319523)) (node (lf 7449468967) (lf 16846135515) (lf 3178861) (lf 7449468967))) (node (node (lf 110512261111943) (lf 9298023808194401697964) (lf 136904835915977) (lf 12080144436)) (node (lf 5838659603) (lf 12101532526851584983048) (lf 2023655) (lf 139653412798566)) (node (lf 125906229469349) (lf 1531274456545771588) (lf 3309875) (lf 125906229469349)) (node (lf 12953460909) (lf 123709890928797) (lf 3391869) (lf 12953460909))) (node (node (lf 112710479126669) (lf 106115624304816) (lf 1925347) (lf 126456722931776)) (node (lf 84122707067016) (lf 1695939) (lf 1711436586065559612) (lf 84122707067016)) (node (lf 15503581351) (lf 119311441748119) (lf 3195211) (lf 15503581351)) (node (lf 33538661720085) (lf 123710025195735) (lf 16644177936) (lf 33538661720085))))) (node (node (node (node (lf 1204357) (lf 1387141674136010772) (lf 1144036915530088654) (lf 109961363914776)) (node (lf 792713258540826760) (lf 811075) (lf 13429720636300764741676) (lf 139650862661696)) (node (lf 118757524668552) (lf 7315529805) (lf 1720444884832075870) (lf 118757524668552)) (node (lf 89464347790445215167578120) (lf 9076798002144061571222) (lf 3375445) (lf 89464347790445215167578120))) (node (node (lf 11074117765) (lf 4228341787) (lf 1044961022799544484) (lf 123155772080156)) (node (lf 46731190542357) (lf 125907571875973) (lf 1941713) (lf 17046683715)) (node (lf 794649) (lf 14966972559) (lf 2072769) (lf 794649)) (node (lf 1053944579064430754) (lf 136903762026697) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 11208417415) (lf 106115557187765) (lf 57731273498697) (lf 1925283)) (node (lf 117110136316053) (lf 113812943986823) (lf 1859795) (lf 15033262176)) (node (lf 1466531) (lf 1728595) (lf 3383707) (lf 1466531)) (node (lf 11745419407) (lf 68725987057755) (lf 3342703) (lf 11745419407))) (node (node (lf 110511187370117) (lf 8523341871) (lf 15638241449) (lf 126455917625396)) (node (lf 118207768879239) (lf 119310502109321) (lf 8389615675) (lf 118207768879239)) (node (lf 8412526037914533249156) (lf 119311307415701) (lf 3522869) (lf 8412526037914533249156)) (node (lf 1466419) (lf 9298167940976811278492) (lf 3359103) (lf 1466419)))) (node (node (node (lf 1335431) (lf 99517749035156) (lf 1859683) (lf 125354526933016)) (node (lf 1543675923) (lf 1859779) (lf 1957999) (lf 14228676692)) (node (lf 4093878293) (lf 15906513101) (lf 17114587327) (lf 4093878293)) (node (lf 97318121808009) (lf 119311441764553) (lf 3490133) (lf 97318121808009))) (node (node (lf 13221798021) (lf 16845889723) (lf 57731273252903) (lf 12080930868)) (node (lf 83417800140907063963435012) (lf 8412670172896167502018) (lf 1007715) (lf 16644636744)) (node (lf 4362313753) (lf 53331750395977) (lf 1843393) (lf 4362313753)) (node (lf 11879686309) (lf 123709622395033) (lf 3424613) (lf 11879686309))) (node (node (lf 40134925950983) (lf 106115557138605) (lf 15638257893) (lf 17046986878)) (node (lf 117110136283269) (lf 127008023109831) (lf 17114800375) (lf 139653010145376)) (node (lf 29139809902597) (lf 14430150867) (lf 3375401) (lf 29139809902597)) (node (lf 35737416622121) (lf 68725987057741) (lf 3424627) (lf 35737416622121))) (node (node (lf 110512261243017) (lf 17114325179) (lf 16712016073) (lf 12885450816)) (node (lf 963853893275631750) (lf 8560262138234951729288) (lf 17114816699) (lf 963853893275631750)) (node (lf 56627600613383) (lf 990909030104334484) (lf 3547567) (lf 56627600613383)) (node (lf 1482931) (lf 69825498701911) (lf 3506559) (lf 1482931)))) (node (node (node (lf 873787397950718084) (lf 104465551376534) (lf 1876069) (lf 139648178307096)) (node (lf 14161191059) (lf 55531042054213) (lf 13503584176538449985582) (lf 15301640259)) (node (lf 990895282651873428) (lf 1695823) (lf 17114800353) (lf 990895282651873428)) (node (lf 1044931881915957384) (lf 136904298930391) (lf 3424599) (lf 1044931881915957384))) (node (node (lf 4764917767) (lf 1548349) (lf 128108608413863) (lf 1597603)) (node (lf 99516339626131) (lf 8412670172895966150788) (lf 811059) (lf 14227955796)) (node (lf 4362280977) (lf 14027448465) (lf 3252619) (lf 4362280977)) (node (lf 15906218149) (lf 8265118743802991411352) (lf 3408231) (lf 15906218149))) (node (node (lf 110510650499207) (lf 103915996946589) (lf 16712016103) (lf 123156577386536)) (node (lf 47830433718291) (lf 8486466157489704943750) (lf 17114783975) (lf 139653278580836)) (node (lf 99517413531813) (lf 14430134419) (lf 3309867) (lf 99517413531813)) (node (lf 97318390276241) (lf 123709890978005) (lf 3187075) (lf 97318390276241))) (node (node (lf 86321394720901) (lf 4362592317) (lf 893035) (lf 117660629778496)) (node (lf 119307280507029) (lf 1695949) (lf 68727732019293) (lf 119307280507029)) (node (lf 11342766215) (lf 1540282755446358038) (lf 3457353) (lf 11342766215)) (node (lf 1482805) (lf 69825364451415) (lf 105562780467216) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 135252682260630) (lf 13134550210374361710628) (lf 10469531676)) (node (lf 7748434236364146507923) (lf 117111747322053) (lf 9372022478413690945710) (lf 2031683)) (node (lf 532509) (lf 14966989007) (lf 2072825) (lf 532509)) (node (lf 1417379) (lf 136903762043033) (lf 3490139) (lf 1417379))) (node (node (lf 13355786375) (lf 68723839311917) (lf 9076870068535266394278) (lf 15033172003)) (node (lf 99516339658901) (lf 47833655336967) (lf 2023651) (lf 16644751446)) (node (lf 417827) (lf 15101206729) (lf 3416479) (lf 417827)) (node (lf 7449600047) (lf 14832853147) (lf 3195245) (lf 7449600047))) (node (node (lf 84122371432581) (lf 9298023808194401632412) (lf 136904835915945) (lf 109963242962996)) (node (lf 5838659591) (lf 128106595147973) (lf 2023639) (lf 2031723)) (node (lf 125906229502117) (lf 1531274456545771540) (lf 3375413) (lf 125906229502117)) (node (lf 11879686289) (lf 123709890863261) (lf 3416479) (lf 11879686289))) (node (node (lf 112711552868493) (lf 1597507) (lf 2056427) (lf 12885778496)) (node (lf 972861642219094152) (lf 1794255) (lf 1711436585126035516) (lf 972861642219094152)) (node (lf 15503515783) (lf 119311441649815) (lf 3244363) (lf 15503515783)) (node (lf 1387141674136125476) (lf 123710025162959) (lf 85772107743256) (lf 1387141674136125476))))) (node (node (node (node (lf 1335429) (lf 103915996881045) (lf 1843297) (lf 116558433779736)) (node (lf 936845489248256140) (lf 1614019) (lf 16980484325) (lf 13422362691)) (node (lf 120407060603027) (lf 7315497029) (lf 1720444884831944766) (lf 120407060603027)) (node (lf 92919941079177) (lf 9076770979996205891734) (lf 3391829) (lf 92919941079177))) (node (node (lf 13221601413) (lf 12819341499) (lf 1062975421309026468) (lf 16644276252)) (node (lf 46732801155093) (lf 125908377247941) (lf 1908945) (lf 17047249022)) (node (lf 532497) (lf 16040714383) (lf 2040033) (lf 532497)) (node (lf 1417261) (lf 119311307448473) (lf 3514795) (lf 1417261))) (node (node (lf 13355901063) (lf 106115557187741) (lf 57731273498665) (lf 2031651)) (node (lf 99516339626117) (lf 127008023060679) (lf 1859763) (lf 15772418144)) (node (lf 1859747) (lf 5839167571) (lf 3178773) (lf 1859747)) (node (lf 16040452263) (lf 68725718605909) (lf 3482023) (lf 16040452263))) (node (node (lf 110512261111941) (lf 12953575611) (lf 136904835899593) (lf 16644472884)) (node (lf 14429659287) (lf 8560262142083443769540) (lf 8523833435) (lf 14429659287)) (node (lf 8412526040113556504708) (lf 990910679573217476) (lf 3375425) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 1826911) (lf 3383707) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 846776247694688404) (lf 6913040483) (lf 126454038577176)) (node (lf 10134659219) (lf 1613893) (lf 69826438291535) (lf 14362001475)) (node (lf 121508719730829) (lf 14832738501) (lf 9408965512754617893054) (lf 121508719730829)) (node (lf 792726454291169416) (lf 136903762043093) (lf 3539285) (lf 792726454291169416))) (node (node (lf 7231862348606289805445) (lf 12550824091) (lf 61029808136231) (lf 12885426211)) (node (lf 86321931657363) (lf 7822338331541218279556) (lf 1007699) (lf 138551887888456)) (node (lf 6509797401) (lf 12396576851988690042896) (lf 3162371) (lf 6509797401)) (node (lf 12685025453) (lf 136904298930329) (lf 3457381) (lf 12685025453))) (node (node (lf 40133852209157) (lf 106115557138589) (lf 136904835916005) (lf 105564391079976)) (node (lf 6641530511650192507012) (lf 127008023044231) (lf 16712130791) (lf 15772450916)) (node (lf 55528894308389) (lf 14698586323) (lf 3162411) (lf 55528894308389)) (node (lf 11215908654132681342992) (lf 68725987057693) (lf 3506547) (lf 11215908654132681342992))) (node (node (lf 6198790635083801870468) (lf 17114325167) (lf 16712016041) (lf 13087801408)) (node (lf 1253401) (lf 8560262142083443769480) (lf 16846119099) (lf 1253401)) (node (lf 10846892702916925472774) (lf 990910679573102740) (lf 3375433) (lf 10846892702916925472774)) (node (lf 12550840499) (lf 6510338135) (lf 3539327) (lf 12550840499)))) (node (node (node (lf 1089541) (lf 135252682358950) (lf 59930430971973) (lf 10940022812)) (node (lf 10403111059) (lf 46734143692805) (lf 17114718439) (lf 15302418532)) (node (lf 990895282651873420) (lf 7449747535) (lf 17114800321) (lf 990895282651873420)) (node (lf 1044931881915941000) (lf 123709622509721) (lf 3473751) (lf 1044931881915941000))) (node (node (lf 9597689991) (lf 68723570860085) (lf 127008828350631) (lf 13423108168)) (node (lf 117108525670547) (lf 1630279) (lf 679987) (lf 16644735060)) (node (lf 6509764625) (lf 14027432137) (lf 3293443) (lf 6509764625)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3424615) (lf 15906349229))) (node (node (lf 92919001325703) (lf 139100905971885) (lf 15638257865) (lf 16644374568)) (node (lf 5838675991) (lf 1646665) (lf 2089207) (lf 15435915366)) (node (lf 125905692598437) (lf 8043744303020015894674) (lf 3326251) (lf 125905692598437)) (node (lf 11879686313) (lf 121510733455517) (lf 3219847) (lf 11879686313))) (node (node (lf 95117487743109) (lf 1441187619047702576) (lf 909419) (lf 123158187999296)) (node (lf 119307280507017) (lf 1679555) (lf 1711436586065690716) (lf 119307280507017)) (node (lf 15503532199) (lf 1540278906820018198) (lf 3539273) (lf 15503532199)) (node (lf 33538661834773) (lf 69825364418639) (lf 13087408144) (lf 33538661834773)))) (node (node (node (lf 10000343173) (lf 1107989973884518550) (lf 128108474179749) (lf 13087506460)) (node (lf 1220629) (lf 125907840344261) (lf 1958125) (lf 2031811)) (node (lf 794653) (lf 14027448463) (lf 16980582625) (lf 794653)) (node (lf 1532077) (lf 123709622493385) (lf 3318163) (lf 1532077))) (node (node (lf 10134610055) (lf 68723839311901) (lf 9076843046387410583718) (lf 15033720928)) (node (lf 117108525703317) (lf 56630687883271) (lf 2023635) (lf 139652339056726)) (node (lf 811043) (lf 123709085524113) (lf 3449251) (lf 811043)) (node (lf 11879702695) (lf 16846151899) (lf 3309933) (lf 11879702695))) (node (node (lf 92918464454789) (lf 1564735) (lf 128108608430249) (lf 116560312827956)) (node (lf 10268893331) (lf 114912455614601) (lf 136905708339416) (lf 2031851)) (node (lf 125906229436549) (lf 1531270608053633044) (lf 3391797) (lf 125906229436549)) (node (lf 12953460905) (lf 121510330736797) (lf 3441021) (lf 12953460905))) (node (node (lf 112710479093893) (lf 565315) (lf 1941613) (lf 15772155968)) (node (lf 118757524684948) (lf 1925327) (lf 16980598973) (lf 118757524684948)) (node (lf 8486285992611741450374) (lf 135804653068487) (lf 3293515) (lf 8486285992611741450374)) (node (lf 1387141674136125460) (lf 140202833862871) (lf 98966247473176) (lf 1387141674136125460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x872372c2bb06e5 0x86210ac2150982 0x564108421d83da 0x138c28346e7818e) (w 0x1bae1a383748dd3 0x16aa376c4af0a0d 0x93c10545ab8bba 0x1bc62f385908ddf)) (q (w 0xb6c1bc86f38ade 0x176a37ac2bb0892 0x131c21e46f78bba 0x8a408446f98982) (w 0xd7237dc1130232 0x30400a46fd868e 0x179c2f246ff8162 0x141c380c5d90bcb))) (q (q (w 0x1c0e27183f909f6 0xe0e1c184bf0711 0xdaa1c4c3fd0582 0x7fa382c0cd0546) (w 0xec435447078146 0xe9c35b47098752 0x181a384c7090d5a 0x1c243088605074a)) (q (w 0xec41d786aa8c0f 0x1b241d686ac8e17 0x179c2c2470b8e16 0x175c2bd470d8b22) (w 0x1c46386835e8e1f 0x17262a285c90971 0x165a389c5d30ac1 0x161a38ac5b90b8e)))) (q (q (q (w 0x168e2d185878bba 0x169238bc46b0841 0xb1c1c347198b4e 0x1c762e985888e37) (w 0xd9a38fc4af0a09 0x5540d24721853a 0x186406286208e47 0x1c96260820a8c33)) (q (w 0x1a0a393c29d06dd 0x141c27187298a3a 0x1cb626984de8e57 0xbcc2aa859f0afd) (w 0x5d410d45558332 0x1cc623984de8e5f 0x862399c1550421 0x14ec2ab473584be))) (q (q (w 0x134426f45578332 0x1ce626b82188e6f 0x107239dc1750429 0x2fc32f473d896a) (w 0xda230cc619017a 0x7b410543e187c2 0xbb418482ee8e7f 0x1d0e0d681a48e83)) (q (w 0x523a2c5dd0abd 0x158a34fc6490d3e 0x162a3a3c58d0b4e 0x10741af85af0b8e) (w 0x1d2e26d84408e93 0x964105474d82ee 0x1d3e0b8821484b3 0x16323a8c26d0349))))) (q (q (q (q (w 0x179c2d947538b4e 0x12fc264821a8eab 0x1d6626b821a8eaf 0x50c0a284dd0435) (w 0x9660f682588eb7 0x1d7607180df0029 0x1d7e23881df0329 0x177a3aec6a70eb9)) (q (w 0x174c2ef47138e26 0x1c4e38984fa8ec3 0x1c9a3b1c3cf09f5 0x1ac081476587be) (w 0x1da629486748ecf 0x13e23b5c3c309f5 0x14a433947018e02 0x1dbe04f81008edb))) (q (q (w 0x10923b8c0bb0209 0x13bc26547738542 0xbcc38785c089df 0x174c2ca470f8926) (w 0x15ca3bbc5eb0eeb 0x9940cc45738ba6 0x1744299426384c6 0x6922a9c0010aa6)) (q (w 0x13e2125c24b04ae 0x8b4278425788fe 0x1de60f984cb0432 0x1dee294812b0c01) (w 0x1df629e85db09f5 0x832391c7230419 0xfb41b9477f83da 0x1e0e0a7841c8f03)))) (q (q (q (w 0x176229cc53b0a71 0x169c2cc453b8de2 0x1e1e0f881a48f0b 0x17ac27d82750dd1) (w 0x16542a2853f0bb2 0x138c1a383730b22 0x2a41ae42758792 0x170424945458796)) (q (w 0x1e2e27184fa8f13 0x1e360a7844b0839 0x1e3e33c82950ce1 0x15223c8c4890841) (w 0xa541ad45498a86 0x1e5638e85de8f27 0x163427d84af06b9 0x158c29f85410bbe))) (q (q (w 0x14cc00045418ac2 0x16241ae45358a6a 0x7fc2ef84b70a7e 0x1e0229fc54109f6) (w 0x15861a3835d0e1a 0x14fa277c35309dd 0x171229fc0a70476 0xc1c27b45898aae)) (q (w 0x5ec3c38218860f 0x7b4104458d8286 0x1e6611684ca8f2f 0x19e23cdc5290cb1) (w 0x150c2b2479d8a52 0x154e2a981988a87 0x7fa2b2c5290d09 0x29c25885418a82)))))) (q (q (q (q (q (w 0x1a1229fc53f0476 0x144c335479f8a26 0x1e8e294879e8f43 0xbca3d2c79506b9) (w 0x9140d247a78afa 0x95412481a4848b 0x1ea633f861b0493 0x11f4261822b0e45)) (q (w 0x1eae014820a8e47 0x82a039c02100e5 0x29c10047ad8362 0x15d62e385748f5f) (w 0x23d8c4b10a0d 0x1a0a297c5310a5e 0xfb413a45318a52 0x1ebe2a187ae84eb))) (q (q (w 0x1e023bdc1250ef5 0xaac21247b3868e 0x1ede03c80868f6b 0x1ee60ff84b109f5) (w 0x14f629e855f0bb6 0xdba2afc38f09bd 0x158c3dc45db8556 0xea426f45638bc2)) (q (w 0x1eee28e86688f73 0x137a3dec5e70add 0x10d426787bf873a 0x4ac34147c18ef6) (w 0x137a3e1c51d0a52 0x2a42a047c58762 0xa543c645418486 0x1214197813f0c72)))) (q (q (q (w 0x15442de85830332 0x17042e185d70b3e 0x4a413283170926 0x11d418281ab046e) (w 0x13ec20485070a0a 0x16842d485eb09ee 0x16542f385d30bb2 0xfcc27183790b22)) (q (w 0x124c09f8588865f 0x7dc18b81bd0972 0x1ba423a81ab046e 0x13dc27d84090a0a) (w 0x17642d085eb0b9e 0x16642f385d30b4e 0x1ecc2b085910b2a 0x4fe1e484e3068e))) (q (q (w 0x132a0d5c34d0709 0x4fa117c231045e 0x1f14168423187da 0x163218bc28905fe) (w 0x97c13180d3034e 0x17b42c886e906f2 0x16942d085a70bce 0x175c132878884c7)) (q (w 0x15ec132c5050dd2 0xf142e982f30bd6 0xde41978595079a 0x4fc34586b509c6) (w 0x9843b6432f87e6 0x160e19684088ac3 0x17442be82f3079a 0x5400b80010a66))))) (q (q (q (q (w 0x1e041a283490ef2 0x141c2f585d30b2a 0xfcc27184f30ac2 0x34c31c868b0d6a) (w 0x992279c0dd01b6 0x98c2d385510bda 0x1aa419784f30b4a 0x4fc35a86390ca6)) (q (w 0x10dc15b842b0286 0xc5c1f987c309c6 0xc5417e87b902ee 0x133c26f83b105a2) (w 0x124144877b086a 0x4fc0958768827f 0x1dec21a84cf0f7e 0x98e3ba8372827f))) (q (q (w 0x4fe09f812b0ac9 0x96a132c1c50109 0x1b408242298452 0xdda18bc3b104b7) (w 0x144c09f432f81a6 0xadc13a87a0827f 0x1dec3dc865f0f86 0x1f0433084cf086a)) (q (w 0x4fe09f879b027e 0x176427d82350e7d 0x138c3c085910bce 0x1bfc15b83470aca) (w 0xf2414480490286 0x9161268244886f 0x1dec09f84370ed1 0x97221bc7c30f82)))) (q (q (q (w 0x144c21b44f38362 0x133c21a87b90eda 0x4cc31044378ef6 0xbfc0a1817b0492) (w 0x10dc024828905a2 0x137c1d887b90f82 0x1dec2678435027e 0x158609986228a67)) (q (w 0x158413a81330c55 0x14cc0bd82490a26 0xb4417f84370e7e 0x4fc37f84df0762) (w 0xadc26781430f82 0x1dec21a80490512 0xc44211413f8f86 0xebc26f42ff884a))) (q (q (w 0x4fc29386cc886f 0x15861a6836a8a67 0x16a22a0c3d30a81 0x144c299457d8bce) (w 0xfe413085068a67 0x7160e280808b13 0x165616682c30769 0x1666008800d01d9)) (q (w 0x9c22d2c3d306b9 0x3b22dec19b033e 0x16b22e1c0050006 0x1e5a2d6c4f90ec2) (w 0x17460f685cf8f56 0x13740748355070d 0x1bac386835c8bcf 0x91c12981a48c73))))))) (q (q (q (q (q (q (w 0x194e3c7835e848f 0x13ea32fc46709bd 0x822330c3d30f4a 0x1aa60cf81ef02c6) (w 0x1ad602380490435 0x155624784910aa9 0xbc237fc4b30865 0x1bcc16d4761867a)) (q (w 0x1de6208843c8ed3 0x40a3bdc1c302fd 0x1ad43bd47898076 0x39c1c3821b0432) (w 0x1bf438683768ef7 0x8323c6c3470576 0x1e3e06081050042 0x1d6a2dcc5c70b71))) (q (q (w 0x5fa3adc77b01ce 0x8640a181bf01c6 0x1943b841bf842e 0x1dee12f86e88ee3) (w 0x3fa2d7c5c70b5d 0x137a2e3c103003e 0x13ca3d2c4cf089e 0x13ce106820b044e)) (q (w 0x85a3d5c17b042d 0x10ea3e0c4d704d6 0xe5c08147c3891a 0x10742be85908f8f) (w 0x103c15d829506ee 0x16460e087428afb 0x86a29cc5390001 0x89c138474382fa)))) (q (q (q (w 0x1f2e13087028f93 0x13ea3a8c26f0ea1 0x57c10647cd87a6 0x71e0e382168f9f) (w 0x7b410e81c30435 0x12ec27581a50fa3 0x1eae26d87aa89d7 0x1f223e9c4db0439)) (q (w 0x8323e4c21d0fa2 0x146437147ad8f5a 0x1f5e11584ca8fab 0x1f6611f83d30f95) (w 0x8722b5c56d0ad5 0x103c219456d8ea2 0x1ddc1ba47db8576 0x1dde27183f90b12))) (q (q (w 0x1f760f687c90415 0x8722b6c4d70ad9 0xbba135c26b09ae 0x132a3efc33d08ae) (w 0x1ef416d47e1812a 0x16ce3ed82950b66 0x16da3dec045042d 0xadc3e145b78ba6)) (q (w 0x1f8e208843a8f87 0x98a31cc3470c71 0x1ba2131c5eb07f2 0xb2c3ef47018e02) (w 0x1f9627185888fbf 0x1abe35782950da5 0x1f9e01281b302c5 0x1f9a0e2c0410389))))) (q (q (q (q (w 0x11f427847e78282 0x11e623c849c88fb 0xb4a16ac28905a9 0xa3420942d38512) (w 0xb4614482d08827 0xd5a156c2870559 0xa1c15a43578516 0xabe14382ae856b)) (q (w 0xaca158c2870561 0xe4c1c442b3850e 0x5fe0a1817e8713 0x5820b1c14102c5) (w 0x5040b241618282 0x59e0a0816682cb 0x157a10ec4d30439 0x5042c8449d89a2))) (q (q (w 0x157e05e86ee89e3 0x5ba242c4750909 0x4f40f5413b8276 0x5be23b8494827b) (w 0x1d720f5c4770925 0x18c43d444938c9a 0x164622287da892b 0x1632377c3990e6d)) (q (w 0x68c354458d89b6 0x155623b85548d53 0x662000c5370001 0x15440cc45378a9e) (w 0x4f62ad813c8333 0xbca2a7c57905e5 0x15fc17945518af6 0xbce2c082f28ab7)))) (q (q (q (w 0x12e21dbc59d076d 0x173425c45798b96 0x15e62ee85788973 0xeda25cc5d30971) (w 0x175429b43b78b4e 0x153e2ea854e8a6f 0x15420ccc5d70331 0x167c00045518bae)) (q (w 0x156e2cf855a8003 0x5217dc2fb0029 0xa1c00a428b8516 0x9f613e8014850f) (w 0x52144c2890029 0xbdc00a428d851a 0xc06180801485ef 0x522bdc6970029))) (q (q (w 0x1a3400a457f8d12 0x167633780148b03 0x522cfc6a30029 0x1a6c00a45a78d4e) (w 0x173634980148b97 0x522e9c5f70029 0x4c18140158c3e 0x175631a83028027)) (q (w 0xc0a004c0090605 0x19142ea400f801e 0x104e0a384128607 0xa3213ec63304f9) (w 0x19042bd428d828e 0x15fe31b857e8af7 0x16722c0c63b0b01 0x192c2cf459d8c62)))))) (q (q (q (q (q (w 0x169e32685a68b3f 0x17322e5c6430b95 0x17cc2e945cd8c7e 0x5630b80148ba7) (w 0x1d6a2c6c58d0429 0x11142be45d589ba 0x38c06f859c8afb 0x53c39e81fc8baf)) (q (w 0x17ce02c87de8bbb 0x5340f481e70aa5 0xbc22fbc20503fe 0xcf430fc4630542) (w 0x1d142d585dc8c6b 0x3c009869e8bbb 0xbc231bc6df0012 0x18ee231833d054a))) (q (q (w 0x190607180df050d 0x190e07180df0d3d 0x5dc322c4db087d 0x19be27982168c97) (w 0x13b43d6825d0415 0x1d4439c44ed8986 0x197415d86648d13 0x190414482ec8cbb)) (q (w 0x832332c0df01c6 0xa2a346c1ed02b2 0x822349c75702ea 0x1a5e35481ef0052) (w 0x1a6e10887e70231 0x5ae0b5816d0aa5 0x74e0ec81d30349 0x154e32486df0bf6)))) (q (q (q (w 0x1672351c0cd06d1 0x1a9e004800f0026 0x18603a80610115 0x13ea354c0790109) (w 0x9fc1ad44e589ca 0xd421947378506 0x9441278628806b 0x946128873e8e73)) (q (w 0x106201ac0330069 0x103c01a473d881e 0x1d7601682868eb7 0x15ea2e4c40f0b91) (w 0x15ee0048013001e 0x1d72287c4970a1d 0x19fc353475d8282 0x1ea600982888d4f))) (q (q (w 0x156e2ad85bf0909 0x10f22dfc5c503d5 0xe1a3edc49b02f6 0x1f7e26e82c901d6) (w 0xb6a3f4c51b0dc5 0x105c27b47eb8532 0x1a5c138441786b6 0x8743e887dd0f92)) (q (w 0x110624d84408d2f 0x134422a84df06fa 0xd341c783688f93 0x5140a082088fdb) (w 0x185e30b824f0fdf 0x1ea616082c90f51 0x1d063a082b505d9 0x15602a834105dd))))) (q (q (q (q (w 0xb9a209c47b0825 0xdaa177c2ef0046 0x3ac1c140b98172 0xd54145447b8592) (w 0x1fce27185048fe3 0x1fd606582490415 0xa4e14984810831 0x21a0b7c5c102dd)) (q (w 0x85a00ec089003a 0x14cc21e441982e2 0x133626685030876 0x82a299c23b09f1) (w 0x136c3a147f7817a 0x1fe61e187028e87 0x1fee10d803b0201 0x4123fec0e70709))) (q (q (w 0x118426f47ff80ba 0x200e22a84de9003 0x20160738757070d 0xb4a403c0590515) (w 0x202e1c288098642 0x20362688355070e 0x412407c4610f71 0x58a408c0ff0072)) (q (w 0x1b92409c20d0f5a 0x57421146ff8dfe 0x4fc21e48158916 0x1c343c9413f8876) (w 0x104421148178dca 0x2ec02e80fa9033 0x113c20884209037 0x71e0e481c6903b)))) (q (q (q (w 0x87240fc34d070d 0x1ef60f684d30f7a 0x5fa410c2bb06f1 0x1c542194823808a) (w 0x85c069816906f2 0xd341b348258432 0x119c1cc84de904f 0x20ae14a87489053)) (q (w 0xd9a416c40f088a 0x207a417c39f0542 0xa541b1483181d6 0x20ce20884ca86c7) (w 0xda241ac4e30af1 0xd6a41bc3670056 0x117416948398b0e 0xf2439b483b88e6))) (q (q (w 0x20f623781968e6f 0x18ea41fc0c104f9 0x1354287463b80ca 0x1fe03f86fa89ab) (w 0xe1a287c0a903fd 0x6d40b0484189b2 0x211603681009087 0xdaa38dc4d90e35)) (q (w 0x1bc43d948478542 0xe741ad868f0b0a 0x212613f82830502 0x212e142827f0f05) (w 0x16bc42584610d29 0x9fc141835b0b16 0x150c2d8484d8886 0xe141908386909f)))))))) (q (q (q (q (q (q (q (w 0x13441c7838490a3 0xda4187836a90a7 0x21562378650861f 0xe3c1c080470709) (w 0x109242bc4d1069a 0x1141c34859855e 0x125e24b84cc90b7 0xf82266c3b10e61)) (q (w 0xf861a68391017e 0xad442ec33105e1 0x314150836e90bf 0x218e1a8836890c3) (w 0x9f2432c351108d 0x117426f48678166 0x1c6e1aa871a90d3 0x1fb2433c0c310cd))) (q (q (w 0xe9c430486b817e 0x209e150882690c3 0xe12436c25f043d 0x1314210486f86a6) (w 0x21ce0f9821a90e3 0x210e21288430841 0x2cc4324875898a 0x38c02c810290cb)) (q (w 0x21e6396869c90ef 0x40a3fdc0e30ff5 0x38c2698831007a 0x1a74230887890f7) (w 0x21f61fc837290f3 0x1a9435082750cd9 0x21fe289851d0a52 0x1a44347868b0502)))) (q (q (q (w 0x1a741d7839d0752 0x7e42bc487990f2 0x15e40f2882483f3 0x1a8437484e304be) (w 0x164c3c285ed0a3a 0x144c35283ed0f02 0x134c14282830502 0x1ee443f868a850b)) (q (w 0x134c14082850886 0x134c4018698850b 0x1a9628986a49007 0x147435083c91092) (w 0x11543dc868b1006 0x1a7426982850d32 0x2ec1e5861c8d33 0xb8c3288101109a))) (q (q (w 0x124169883b04fa 0xe141c38321086a 0x13240f9865b09be 0x137410a8219043a) (w 0x100a171c39d01ce 0xb24174850d063a 0x5fc1a9805908f6 0x84c22d87310baa)) (q (w 0x13741ce84df0386 0x14741e486a08387 0x84e2378651109a 0x1a741ce84dd09be) (w 0x1dfa164c6990d1e 0x5d40c4880d107e 0xba61ce80e702ee 0x137429485130d2d))))) (q (q (q (q (w 0xb2432d82e901ce 0x137420384df0386 0x1a7434582e3073a 0x70e34c868f10f2) (w 0x7b426f82130cb5 0x137434581c30436 0x1a3c34e839d01ce 0x21ec43341c38d32)) (q (w 0x1a741ce834d06d6 0x70e0e186990d1e 0x70e0e185270d21 0x110c34a884b10a9) (w 0x70e0e1869c8427 0x832164c1770435 0xac08042e9818a 0xf440244358046))) (q (q (w 0x100a2eac4dd0076 0xb7426f461d85f2 0x162216ec4d30bce 0x134c3dc46978bca) (w 0x12c3b782048d33 0x16c42b882db0a86 0x11b410985dd0d0e 0x134c1d487b90886)) (q (w 0x9fc140814f0d3a 0x11bc3dc4213882a 0x131c10d45b189a6 0x16c434e46878c96) (w 0x84e10986510b63 0x1eb401685b102c5 0x196c0f680c505d2 0x84e20a81c30426)))) (q (q (q (w 0x1a720d5c4dd0355 0x186439f45b18a52 0xd6411d823f0cb6 0x16c43364619846a) (w 0x203a109c2130c32 0x84c34a869d09a6 0x16c627186968427 0x84c350851d0d39)) (q (w 0x1a741d481048427 0x38c32088670046 0x84e0e186330426 0xace21a88010565) (w 0x186626982130386 0x1a4439b851d0d41 0xa043c086a48c67 0xcbc30c46518506))) (q (q (w 0xa043288691075e 0x149c31942818506 0x164c2c382130d16 0xe7415942818502) (w 0x70c140868f01ce 0x100a140c4d30426 0xd4c15a82f50a1a 0x1bbc3ef847b08ce)) (q (w 0x1a4416e82e304fa 0x39c21a82130d16 0xa0429381c30762 0x70c142868e8387) (w 0x197a0e1c5270d22 0x200a109c3b109a6 0x1a7414083b10386 0x6ce0d981608387)))))) (q (q (q (q (q (w 0x108a04ec1070139 0x56c3bf41078916 0xe1416787f084fb 0x1efa140c4d90706) (w 0xb6a141c4dd08c2 0xa162c882bb0306 0x6c4159c02d02c1 0x6ec09d42b58842)) (q (w 0x83209dc4310866 0x14e216ec1ed0196 0x1d8a171c0a10156 0x13ea197c4e30486) (w 0xf6439043838482 0x14a4095862e88cf 0x11ec293863c88f7 0x14361a3857c88f7))) (q (q (w 0xaec2c8871506f1 0x186606087ce8afb 0x1062317c22d0fc1 0x7c41e463384d2) (w 0x194607383868c7b 0x107232dc0eb0e5d 0x304346468b852a 0x56400f81928d1f)) (q (w 0x1a5e1a388348d2b 0x222350c17b0ef1 0x1c7c1ba46a58686 0x1c562ea81028ddf) (w 0x211a38fc4c90419 0xaba390c34d071a 0x130417443118622 0xfb4282472f8f72)))) (q (q (q (w 0xf2437e473189c6 0x5ce0b984408dfb 0x110621e832305a1 0x1cde26784550f71) (w 0x96a23dc47b0c8d 0x1b41d9425b875a 0x1a82323c0ff01f6 0x115424b46a189b6)) (q (w 0x1d8e237872c892f 0x1c6a3b7c0e701fd 0x70c301471b81c2 0x180e1a688528387) (w 0x21921c6c38d104d 0xe6c38d4779874e 0x18d61cf86348e37 0x4fa2f9c3ad0be5))) (q (q (w 0x133c419413f899e 0x1efe26e88308f03 0x196a31dc3ad0c75 0x11640b9465b89ba) (w 0x13b627484ec82e7 0x8123c1c40f0f05 0x213c20e47478e8e 0x3042eb42018402)) (q (w 0x13ec3ca85a48fc3 0xac23f8c4b1096e 0x10c220fc02d083e 0x200e20788018576) (w 0x132a2bdc6cf0af5 0xdda274c4e909ae 0xc1c1ad43778576 0xc1e37b858707a2))))) (q (q (q (q (w 0x11ec29785470159 0x14be06087fe815b 0x4122a3c0d30af9 0xfbc35f46cf8746) (w 0x47c31343f387e6 0x47c09485f08d7f 0x155623d85548fff 0x5aa2fbc47b0bed)) (q (w 0x11ec29c416b88f6 0x14d623d85348a73 0x155a000c47b0001 0x11ec29b455788f6) (w 0x66623d81988a6f 0x1002171c47b05c5 0x11a439644018772 0x18441c886bc88f7))) (q (q (w 0xe3c1d48608900b 0x2ec34f4805900a 0xee4201480d815e 0x203e23187728807) (w 0x10f2412c4730e59 0x114e208817708a6 0x6d60da81ad0955 0x1732413c40f1055)) (q (w 0x1b1c0098009001e 0x20c629c82f29057 0xd5426e80e90709 0x6ae07381aa9067) (w 0x1740e980770109 0x20ee04680ac906b 0x85434481710f0d 0x143e11c850e8f0f)))) (q (q (q (w 0xb2241ec2911061 0x136c22942c989b6 0x20fe01e82d088a7 0x1c52424c0e70435) (w 0x23c082471581ca 0x1524078484b8206 0x1526268882881e3 0x208e10b88230431)) (q (w 0x412367c0c30d9d 0x155c2df48298186 0x108c15984208aaf 0x15e61a585788b7f) (w 0x402022c0450f11 0x85a3c4c0e10166 0xac37d484d83da 0x1bb43724853804e))) (q (q (w 0x1bfa376c6f10bca 0x130410446ff8576 0x126024885a8413 0x130637887550dfd) (w 0x1cb237fc39d0e59 0x42a548558762 0x15561e285548a97 0x2002158c2b106cd)) (q (w 0x1dd42db86e50966 0x20061f687310bd6 0x3fa42dc3ed0811 0x4ac33f4865817e) (w 0x19fe29386c70a52 0x1b1e27b87950f25 0xd7a3cac14f03f9 0x79c0fe4867852a))))))) (q (q (q (q (q (q (w 0xd241fa837290f3 0x14dc2dd487b8576 0x16ee33f86de8a6f 0x14e21a5c34b0a69) (w 0xdba06ac0d501b2 0x3242ed40238046 0xdcc18c87f281b3 0x93c39f43f787ee)) (q (w 0x53c11c82048a73 0x6000813c8bb7 0x20c209ec0bd04b1 0x13aa33fc2970572) (w 0x5f421f44eb8b76 0x9a40a181a48dbf 0x16ec10c821b04ce 0x21fe0f687589063))) (q (q (w 0x17fa273c4e705e5 0xf1c3d3488184a2 0x118c214488387a2 0x8dc43c4885890e) (w 0xa4415e867e90f3 0xfce1f986cc8cff 0x85a012c0250365 0xb6a0d9c1450286)) (q (w 0x167a026c2bd009a 0x113421042bd81c6 0x16ec0d248878822 0x16362dd858c834b) (w 0x912124c5bb0491 0x16ec12342458b76 0x13c62dd84f0848f 0x92a3a8c5bb0ea1)))) (q (q (q (w 0x16ec2b6424b8b76 0x1a262dd86888adb 0x74a004c5bb0011 0x16ec00741d38b76) (w 0x4e2dd8012801f 0x1ea23fac5bb0fe9 0x16ec41a47a98b76 0x16ee2dd8786906b)) (q (w 0x20ea3c3c2450421 0x167a41dc1c301ba 0x5643c348898026 0x1c3638683768f0f) (w 0x222e03684710ec1 0x41a446c1710489 0x4ea083c46502ae 0x1d40174035806a))) (q (q (w 0x4ee11d84fc805f 0x2226004800f1111 0x198a422c3ad1089 0x832447c60b014e) (w 0x222a0a2c1450282 0x103c20e420d875a 0x12543a884189117 0x18c426b81ed04aa)) (q (w 0x5540eb818e892b 0x224601c82170ea2 0x9bc3a882490e65 0x1d660ba87588e67) (w 0x1cea449c3ef0cc5 0x2ec2e6473b81c6 0x75c0d24895815e 0x56c3cb489783a2))))) (q (q (q (q (w 0x1c940aa883082b7 0x1d442dd48998422 0x226e05780fe8b77 0x83244ec1ed0eb1) (w 0xe40c7489f851e 0x228e13381a49143 0x192a452c1ed0591 0x229e22f82c9098e)) (q (w 0x220630088810c25 0x228a44bc8970329 0xa5c41e48a384d2 0x92c0e0818e852f) (w 0x22a60de81ea907b 0xb2417081f1112d 0x225e2388177114e 0x28405585351105))) (q (q (w 0xdca441c35f06b6 0x19ba3b4c2bb0ed2 0x1dfc316466f83da 0x110421f48a78282) (w 0x11cc1d584de8883 0x189c05286109157 0x22be3dd8666915b 0x85c0b882490e7d)) (q (w 0x7b437184d70e66 0x10fa459c5271163 0x145433348b58d6a 0x22e61d780fe916f) (w 0x229c45988b70cd5 0x85c13783f29177 0x134c105824902e2 0x22ec44981ed1162)))) (q (q (q (w 0x1d421f9c8a706e2 0x135c10b818f035e 0x132c04d85a69177 0x5dc11584130a2a) (w 0x19bc12e821d0f7a 0x82c269827d09e6 0x1dfc0ac81ed0f5a 0x9cc04f87d50a3e)) (q (w 0x22fe1f786c8917b 0x124c31580a50c29 0x144c315c09f0fba 0x22fc269877f02b2) (w 0x22f6139809f117a 0x19ac449c8b71125 0x27c1fc83f3117a 0x16ac44586d887e7))) (q (q (w 0x17a4452829b0036 0x162406980d71076 0x9f436883470eee 0x96437084e30216) (w 0x1a3c321483b813e 0x1da402580fa8d1f 0x1b6442286ad052a 0x1b441a3868f114a)) (q (w 0x1a3c323884584fa 0xdc41ac883b115a 0x1b2a41dc09f07e6 0x13344558613024a) (w 0x1b4c256841d0d5e 0x85c12f86e90a0e 0x229c12c824902e2 0x7b410584d304fa)))))) (q (q (q (q (q (w 0x22de04f877f0292 0x34c45ec3470eed 0x134c28187dd117f 0x1abc20e48c184e6) (w 0x1624256851d0da6 0x52413e88ab1182 0x16ac3c285ed0efe 0x1f7406986eb0b26)) (q (w 0x9cc04f84d30a06 0xf4c1e486248d5f 0x4cc36546d38f16 0x1abc369851d0c52) (w 0x16ac37b85ed116e 0x34c37585930f0a 0x134c10587dd046a 0x9cc04f81ed1076))) (q (q (w 0x1dda1f9c50307e6 0x19741b946af81a6 0xfcc29386668da7 0x4e418b85fe9077) (w 0xc5e13a809f0cba 0xc5c22e81770d0d 0xd1c13a82b70d5e 0x20ec33187bb09a6)) (q (w 0x1b3218bc3f30cce 0x124c45986150272 0x5c43e8821704de 0x1dfc10581590492) (w 0xfce0f688b109a6 0x15b2343c7ad0b75 0x1b8c45686af8c86 0x27c0f687ad0d1a)))) (q (q (q (w 0x132c04d828a9077 0x85c0bb88b38826 0x13b42b687510f7a 0x1dfc3d681590c56) (w 0x9f41f9883b09a6 0x18ae139809f03da 0xc5c31587a10ccd 0x19ba18bc09f114e)) (q (w 0x147c21b81890a56 0x1b220c4c77f09a6 0x14e4313852d023e 0x141a21bc09f0d02) (w 0x1bac12f87850bda 0x5c427180d3042e 0x93c12486830fba 0x7b4105850304b2))) (q (q (w 0x173408f80148c57 0x1f7241dc0e301be 0x22de0f687ad1062 0x1dfc0ac81891075) (w 0x186c44682168313 0x13ec37483d304be 0x20ee11a81ed09c6 0x220405287390c35)) (q (w 0x1bdc2f681891076 0x34c37585930f0a 0x134c105862b116e 0x229c0f683f9086e) (w 0x199a21bc503013e 0x10de21b87398f36 0x1f0432181710f0d 0x22c434088ad04d6))))) (q (q (q (q (w 0x9ae0f6809f0dc6 0x42c12784950d09 0x2942eb8600892b 0x296342861b0ada) (w 0x294319c6330489 0x82c3d68159092a 0x7b413584d30efe 0x145c32c40a5813e)) (q (w 0x10dc05286670cd6 0x29604f88a7062e 0xfe402582950ed1 0xd1c12d80fb0d5a) (w 0x229436c827d0da2 0xdc41ac868f0c8e 0x9ae06b877684b7 0x964370825b0c22))) (q (q (w 0x148c3704259868e 0x1b2212dc34704d6 0x2f4308825b0272 0xfe4422425984b2) (w 0xc5e096861084b7 0x189c09986c904b6 0x10de103883c84b7 0x209c3a4889f0d59)) (q (w 0x1e5c3688149081e 0x1f64370843702b6 0x1b6402b873b02ea 0x30405888a50d3e) (w 0x1b2432483470d1e 0x8fc33044378266 0x10dc18b423f89c6 0x29412c862704b6)))) (q (q (q (w 0x5d4448821a84b3 0x22c405a80c70d3e 0x1b8c26b864903da 0x1a3c343425b84b2) (w 0x1a7a21bc64903da 0x30405886430eb2 0x34221bc1ed086e 0x191e04785178b86)) (q (w 0x96c3138437062d 0x169a12cc2590dc6 0x38c13782bd0eee 0x1f4410b80d301be) (w 0x1dfc124815902e2 0x2f409e87f7114e 0x3b212dc4d303da 0x5c410b81c11142))) (q (q (w 0xaf626981ed0492 0x22fc091851d0c25 0xd1c12c825b062f 0x1a4c1468798886f) (w 0x22dc05a80c704e2 0x1f4410d814302ea 0x7b42818437043a 0x10de12c84d304e6)) (q (w 0xaf21f9c8a707e5 0x65215ec0b5040e 0xa3c23982eb0952 0x103c41387490d62) (w 0x654251874a8953 0x1b5425486db08ba 0x5d435a80390ea2 0x5240aa80ed0f7a))))))))) (q (q (q (q (q (q (q (q (w 0xdc415e879702b6 0x2d426981ed068e 0x15b2254c3710b32 0x9242d3879702aa) (w 0x1f4410d814302ea 0xfcc05a80c70952 0x2941a3825b086e 0x96e12c84d303da)) (q (w 0x147c2ca82e105a1 0x117426f81950e96 0x96c0c4831687e7 0x1c8c459418984b2) (w 0x222218bc17102ee 0x4cc11f882b0a3e 0x5418082f705f6 0xd1c07180c1086f))) (q (q (w 0x6240478517011e 0x964052837106b2 0x9c40d9418984b6 0x6240d081a304e3) (w 0x140c12c84d304e6 0x30405884368313 0x149c3124437868e 0x8fc2fe81390a2f)) (q (w 0x149c365423f868e 0x8fc31481330a3f 0x25427584ca8267 0x56c06881550826) (w 0x4cc12585d10f2e 0x50c0ba88b7086e 0x62445287d10436 0x7b405283590a06)))) (q (q (q (w 0x4ce12d825909a6 0x13b4146828b0995 0x7b424980df01c6 0x104c27f84ca8313) (w 0x26c1f984d303da 0x92c27885a7038e 0x85c33782270ea2 0x82c13e837106b2)) (q (w 0x5640c481ed0f5a 0x134c18b84d30efe 0x5640f6820b04fa 0x209c35841898efe) (w 0x65422e84730db6 0x89c3a884f10daa 0x6243de81750072 0x1dfc10587ad0292))) (q (q (w 0x7b41a388a704fa 0x3cc45d85a68313 0x81c04781ed0182 0x1d42079c08f01da) (w 0x17443cb85a702aa 0x134c0f6821701e6 0x1e342bf40f3811e 0x172c2cf84cd07a6)) (q (w 0x71e1ac80d1002a 0x71c11fc0c10b85 0x23c06984d30496 0x624079817702e2) (w 0x96c09980a504e6 0x71a18bc37104b2 0x169c146828b09d2 0x3cc0bb83170ba2))))) (q (q (q (q (w 0x34c26981ed06e2 0x96c0998189011e 0x3ce052827304b2 0x23c00180e301a1) (w 0x1fbc288825c862f 0x3cc0ce81a30c9a 0x2941ac8189062e 0x4cc12d825904e6)) (q (w 0x82c12584f281e7 0x97613985bc833b 0x137c0cb82e50769 0xb9623485150852) (w 0xb94209850b0995 0xd64058809504ba 0x97626981ed06e2 0x1fc42c284e10b91))) (q (q (w 0x169421384cb0af6 0xa1c2e5859f07a6 0xa3418082f705f6 0x50c1a38693002a) (w 0x97431e821b02ea 0x92c0d281af036e 0x229411a8207044e 0x1f4410d8143033a)) (q (w 0x7b4139821d09a6 0x69431785a6840f 0x56c0aa84130b76 0x67410385d10f2e) (w 0x1f4410d814302ea 0x4cc07988a5043a 0x9cc12c84d304b6 0x1ab2079c1ed014a)))) (q (q (q (w 0x161c1af82950ebe 0x1b8c1fc86eb0b26 0x1a7c0ba80390f82 0xd1c0698539016a) (w 0x56c36886e703da 0x7b444c4133849e 0x9660aa88a2840f 0x5d410d82150412)) (q (w 0x4cc10380b50d3e 0x1924340824f0dce 0xfe4315413383da 0x7b4453820b092a) (w 0x17b4395420789a6 0x97c1fc86eb0f0a 0x826069859d0f7a 0x82445187bd01d9))) (q (q (w 0x1e5c254815506e2 0x2d405e8371057a 0x185c3184209818e 0x1e5c12c859c84b7) (w 0x1f4410d824902ea 0x31c12d8209043a 0x4cc2698207016a 0x3cc0f680a50216)) (q (w 0x138c3e086e28267 0x8d412284fb02e2 0x178439f864903da 0x1b841e985a50ea6) (w 0x8fc34f420784a2 0xdc41ac808f062e 0xd1c3408627040e 0x914451874e8413)))))) (q (q (q (q (q (w 0x24434f423f849a 0x8540d281750466 0x20c445184bb0e9e 0x8fc2e7879702aa) (w 0x1a0431382070412 0x2460f683470c92 0x19dc2c388ab0ca5 0x18e437583cb0b26)) (q (w 0xd1c13e818907f2 0x62630d80d309a6 0xd640c487e10c8d 0x10620c4c09106e2) (w 0x82c3d682451146 0x18ca103c4d303da 0x11740e3420983da 0x34407a852109be))) (q (q (w 0x23c18b82090ba2 0x134c1ac8189040e 0x1fba068c0d30122 0x34431881b304f2) (w 0x19da068c09109a6 0x22ac3008189824a 0x10cc15d8671099a 0x1d542f084fb095a)) (q (w 0xf4c2d285850ea6 0xd1c11a824b0d06 0x2543cc81a48367 0x56c2ce81550826) (w 0x6740d985d10f2e 0x874452861b0cf6 0x5d40a181690fa2 0x7b404884d30436)))) (q (q (q (w 0x20c40aa879682b7 0x86c0a1815b0412 0x4cc04884d301a2 0x24605281ed01e6) (w 0x34604888bf115d 0x197413a85270cc5 0x144433440f38cce 0x18e428a86630792)) (q (w 0x19ac06986671126 0x29604880a501a2 0x75c44b883f0329 0x137c0e48323034a) (w 0x85422e86f90c96 0x134c10d81f1098e 0x1dd426686d281a3 0xfe413585eb0bfe))) (q (q (w 0x34426983470fca 0x244333862d014a 0x98c3f240a586e2 0x147405286688267) (w 0x198a052c0910cce 0x199c28a815b8256 0x29604880a50cd6 0x198a079c17701e5)) (q (w 0x133445585ff0272 0x24433384d301e6 0x24405286670f76 0x29604886670f42) (w 0x1ce2079c5290ccd 0x10f2048c091014a 0x1c343c940a58936 0x144c366419d868e))))) (q (q (q (q (w 0x2f412482108367 0xb5417a885e838f 0x81e2d187928393 0x21a2078c0f10b35) (w 0xac1884209899e 0x69210ec4250846 0x82c10881ef02aa 0xa7c21441ef8492)) (q (w 0xc6c16a42118912 0x342119c2ed05e2 0x35417940d182ee 0x8fe09586c881ab) (w 0xfb43c5853b0dd5 0x92e35a8288848b 0x1b2a126c347102d 0xd1c09942518256))) (q (q (w 0xb6212dc2bb04b3 0x20e42f4425d8de6 0x9ae296868084c7 0x149c13ac5290ced) (w 0x9f629b848484f3 0x46e2f2811b0dd1 0xdcc15c867f1105 0x17ac1e385870eea)) (q (w 0x1f2c06d80dd0bd2 0xae63bb87e507f2 0x6460a081430321 0x5dc32582e10329) (w 0x8fc2928680857b 0x6416d423f8a46 0x29605281a48033 0x1022170c7530a89)))) (q (q (q (w 0x226c2ce4207840e 0xb9643b87710bae 0x1baa188c08f0435 0x35e06b83f901e2) (w 0x35a078c27f052d 0x57c21240d780a2 0x29c06b427f854a 0x149428e868081af)) (q (w 0x8fe28e823e852f 0x692152c12d0c49 0xaec43e43b58fb6 0xf2e2268818878f) (w 0x4220a5c14b03f9 0x1ec40ff43c18782 0x159c2b485e50e8a 0xe440d543f384ee))) (q (q (w 0x10660f686188357 0x1e0a108c4630421 0xe443c44427888e 0x111e26d87da886f) (w 0x7ba056c1c30159 0xf4c3f841ef828a 0x124e0038834890b 0xa1215ec45f0579)) (q (w 0x11144014285888a 0x1844091829688bf 0x48c30844958a3a 0x12ee40680fe8953) (w 0x1aba266c7c30a11 0x19240f684190f5a 0x13a602e80fc89c3 0xad620882b50795))))))) (q (q (q (q (q (q (w 0x9841fc84cd06e5 0x4c004828c86e7 0xa41b743cb801e 0x13ae15587b5099b) (w 0x4620e9c1d3010d 0x1dca064c0750192 0x692228c41108a2 0x7c410f41c18382)) (q (w 0x79e0f381fe89db 0xc0c0078013050d 0xdd2153c2ab054e 0x16321bac3f50692) (w 0xc42fb44ff9146 0x118c43888468063 0xad2284c4870542 0x5a42a342b5889a))) (q (q (w 0x812285c2170432 0xa6420e4511909e 0x33a0a8c44b02a2 0xc0c1454521811e) (w 0x14de08e86248607 0x211a29cc11f0c35 0x22a4282453b874e 0x151e0be874a8a8b)) (q (w 0x159e23b845f0dad 0x16442a881bb02dd 0xbaa0b7c56708be 0x1b920ddc46b0542) (w 0x1bc42c483f9095e 0x30c43a42eb8bca 0xbc401e82e68aa3 0xd62a58034807b)))) (q (q (q (w 0x152e19883370011 0x2132027c04f0fd5 0x16222b4c17709b6 0x494308457b8bd2) (w 0x80425b87488aff 0x8060a7844b052a 0x1f8a1bdc37b0ead 0x11e40da45898932)) (q (w 0x11e60cd82f5066e 0xd9a2c6c47f0a65 0xb422a8c36f0aa2 0x86c24c837d0d6a) (w 0xe021bec43d087e 0xa5439e45958582 0xff41c985948b33 0x167e26e86508b2b))) (q (q (w 0x168e150846b0851 0x3ae07580e9050d 0x1aca0a5c2410295 0x4ac33945a58a4e) (w 0x169e29386b30a52 0x219a2ddc44f0849 0x10fa2e4c2010966 0x210a2e5c143028e)) (q (w 0x134c13845cf88c2 0x192428981a30342 0x50c00684408343 0x50421141a3828e) (w 0x20241c34271828e 0xd3426e80e70356 0x49c2e944418722 0x51c0a0880e8ba7))))) (q (q (q (q (w 0x1a7c29481a08bef 0x3600680070022 0x51e0a3814105fd 0xdba17fc0a70b91) (w 0xc2404545c987b6 0xd9a184c2af0626 0xe8c2e445fd874a 0x17fe061836a8b93)) (q (w 0x82a309c0e31139 0x107c1b54617818a 0xb342c4430f861e 0x1276230849c883f) (w 0x21d2266c02d0999 0xc7c04246198542 0x186442346298116 0x152e2a582f08c33))) (q (q (w 0x1d8a315c1230c29 0x7c40d2462d871e 0x13742ca462f9062 0xee419082a68b2b) (w 0x13641a68281070e 0xf5c31480088503 0x1044322432187be 0x23c04b81108c67)) (q (w 0x28c1218204812f 0x4261de81088c73 0xd4405c43bd8232 0x44c11481188173) (w 0x8a61fd886e8227 0x17fa2ddc4110b75 0xf5c1b445ff8546 0x172605f85c88c7b)))) (q (q (q (w 0xf92322c4070a3d 0x22323c2f505fa 0x1fa160c7a90582 0x82203fc2f907ba) (w 0xc0674209873a 0x137413384ec87bb 0xe141df84ca84cf 0x132a1c2c08f0126)) (q (w 0xdac1dd82810132 0x13641a6838506d2 0x136420f40998822 0xeee24488868503) (w 0x1404c43bf854e 0x107e26e87fc8133 0x13441c7834d0701 0x19603288068703))) (q (q (w 0xa0226cc2f50c39 0x15142834281889a 0xfc4195840889db 0x141e167884087e3) (w 0x13740f980e90435 0x16c16281ba8a8b 0x1b941a587a68377 0x8a1a5c3ed091e)) (q (w 0x78c04540238186 0x180c04782888c3b 0xf721c0c38110ae 0xe043f643dd8016) (w 0xe061a6838f106e 0x180e00280bb00fd 0x9e0138313055d 0xc4e07180df0b01)))))) (q (q (q (q (q (w 0x6be11381af0381 0x5dc22e86950efd 0x10ac0b7415982b2 0xd243ad834a82df) (w 0x107437283790532 0x16ac3ba85b70526 0x103c1f685e90bd6 0x70622288010576)) (q (w 0xd241a582990031 0x117c1bc82930066 0x70422285910dca 0x17a42d583ed0576) (w 0x17ac2db85730eea 0x1ecc3034019881e 0x7063ba842f0067 0x6c04682230001))) (q (q (w 0xd7425c84fb03f6 0xd1c37583c9057e 0x138c0e186070862 0x17a437b858707da) (w 0x17ac0e085b70eea 0xce21680328037 0x23411181f70001 0xd7425c84fb0536)) (q (w 0x1bac1e482bf083a 0x181c218801b068e 0x138c0e181c10066 0x1bdc2d5858707da) (w 0x17ac2db87750bd2 0x4340564001881e 0x13ec04681f70536 0xafc1ae84b906b6)))) (q (q (q (w 0x10cc1a386eb0792 0x17a437b85870c0e 0x103c2f585b70eea 0xd1c1e484168037) (w 0x138c000801b0c0e 0x17a437b858707da 0x42b380188003 0x17ac2db81c30856)) (q (w 0x136c16586de8003 0x7b4113820a8033 0x6c04d87d28037 0x23c3e9401b812a) (w 0x132c115822d0e7e 0x7b420884db0036 0x5ec40a81a48037 0xce00d80110822))) (q (q (w 0x136c01981ed0621 0x108c0db820e811b 0x1f9435d409b82ba 0x23404d80a4815b) (w 0x136c008801b0066 0x1f3a00dc1ed0822 0xce0af827f043a 0x83c0d283570fad)) (q (w 0xb4410e848b05fa 0xc0af827f0846 0x1a840a1817d0512 0x104426d843d0876) (w 0xa1a046c01b03da 0x1094015821d0032 0x7b4208815d0136 0x5f445a40198036))))) (q (q (q (q (w 0xae0f6841109b6 0xa1c04dc49f0841 0x23400d84110056 0xae0f684110066) (w 0xac0a0849f0845 0x68a015c411011a 0x1e4400740338bee 0x8b4265834f054e)) (q (w 0x10e41688047043e 0x111c40a81a503da 0x136c01580330822 0x1ed414340478932) (w 0x1d7404d408d884a 0x11c21f817d011a 0xac019801b0822 0x57c046404789b6))) (q (q (w 0x10f421d817d0512 0xac019801b0822 0xa8404d403389b6 0x10440158033008e) (w 0x108424f843a8057 0x2340af875d0512 0xce26d84110036 0x50c138849f0879)) (q (w 0xce26d84110066 0x11e26d82cf0dbd 0xa1c15484990011 0x640d284ef0136) (w 0x10fc21d85cb02f6 0xcc00d81ed09b6 0x236208802b008e 0xaa400484ef0769)))) (q (q (q (w 0x64144815f084a 0xcc00d81ed09b6 0x2341668411008e 0x51c42c40198056) (w 0xb1c00c80070282 0xac0238033011a 0x1f72003c44d0822 0x660f687ad0d12)) (q (w 0x121200dc1270bf1 0x1daa015c5410152 0xa9c21040338dee 0xd9c1eb83dc811b) (w 0x13c204dc34f06d6 0xb4c1c340a583e2 0x43632d84dd0592 0x8f413b81a909f1))) (q (q (w 0x1ba40de87f28283 0x51e3a3835e8287 0x5761ea83d90c6d 0x119a0afc19f0925) (w 0x11342c441a3873e 0x1fe002807e836f 0x155a015c2430055 0x51400c41bd88ee)) (q (w 0x51626d837c8033 0x9408981b10231 0x70614f83ba804b 0x5ce26d817303dd) (w 0x171417983f509d9 0xa2c2cf41ef89ce 0x90c38341f78512 0x83e05b886283f7)))))))) (q (q (q (q (q (q (q (w 0x131c0f881070349 0x6f611081bc820f 0x87e1a3871106ed 0x8042c784b50f5d) (w 0x806053814f05fe 0x8861a783d5105d 0x5160bb82bd0289 0x1f12111c6450dc1)) (q (w 0x1b82113c4cf08b6 0x88c128422b8a62 0x2fc08242238456 0x8b61f681428457) (w 0x8f624083d10d8d 0x3cc32c852702b5 0xbd417e83e281e7 0x21d4010877282b7))) (q (q (w 0x11b434c4021898a 0x11e4106816084a3 0x118c108829f0c76 0x84605d84e8841b) (w 0xf34204830509ed 0x3ce079866684e3 0x1a9a143c3db0815 0x3942834293877e)) (q (w 0xa6e0f682e88533 0x173a153c4e30e01 0xa8442387730052 0x1c4a154c3a508da) (w 0x1c9a15ec24307a6 0xb1417342bf87b2 0x7a60f48578858b 0xb2622b82c705dd)))) (q (q (q (w 0xb2e01d80390429 0x3a42f382290581 0xafa160c4dd0726 0xef408842bf873e) (w 0x2760f9809c859f 0x512168c3cd0aa9 0x111c2518191020e 0x1e02083c411089e)) (q (w 0x11c3ae81f306aa 0x1cc20c8c44f0822 0x64433a834704c6 0xabc0cf82f908fa) (w 0x108c2df828f005a 0x4fc246849f0842 0x104424b8685089e 0x147434183c9000e))) (q (q (w 0x11ea0c8c5290ce6 0x8bc0d24107820e 0xd9408c811500f2 0xad208ac0c90b9e) (w 0x17d408a823504ae 0x1bdc30d813707ae 0x19d439885e9025e 0x18c424684cf071e)) (q (w 0x4fc24c8293069e 0x147434184e3089e 0x1e9420884970d0a 0x111c0c886990c02) (w 0x104409f8107000e 0x456294812b089e 0xaa209bc0a70df9 0x161c09b8673069e))))) (q (q (q (q (w 0x152433a87310bd2 0x70430086830d4e 0x41c08a82130a3a 0x125c29484990d0a) (w 0x4fc246800701e6 0x456095844f0822 0x19dc09fc1230c15 0x14a422786990742)) (q (w 0x223c1ce80ac8323 0x17642a185e5040a 0x8ec27185330bc6 0x3cc33b86cd0d66) (w 0x185405386b8815b 0x176437885e506e6 0x81425884b70a66 0x18aa053c23b03fa))) (q (q (w 0x29c2ae85e50fca 0x29c0918608814f 0x35c33a40a781e6 0x180433986710d0a) (w 0xe5407980a70c9e 0x52405683ab075e 0x133c40e85bb08fe 0x113c24b8529000e)) (q (w 0x64428e851f0822 0xd6c1a386ba814f 0x177c305871d073a 0x2b611d878b0a7e) (w 0x125c36685b10bb1 0x147428f85270cee 0x9206bc4110a52 0x108c0a48147013e)))) (q (q (q (w 0xd1c06b853308fe 0x138c11d844f0d76 0x2b41e1802b0c4a 0x104424b86cd0d66) (w 0x14a40c885270cee 0x147428f80a7051e 0x44a012c00701e6 0x35e211821d0916)) (q (w 0xb40d680730611 0x4d42fc80d70566 0x11c1cc860b004e 0x2b41e180250506) (w 0x1b34359802b0c4a 0x29c14785270cee 0x1c079844f0322 0x147c20884970a52))) (q (q (w 0x454227872d0a3a 0x940838452804b 0x9e13083f2804b 0x1eaa015c26f0f55) (w 0xbbc2e6402d84d2 0x4d42fc80550682 0x1aac16383990bce 0x182a023c4550402)) (q (w 0x11e22a80470dfe 0x1acc02ac699027d 0x115401286c1008e 0x1aac113860a808f) (w 0x8f40f740738246 0x1b3417184e307ee 0x164c2f48513009a 0x8ec0a385dd0ae2)))))) (q (q (q (q (q (w 0x8fc1118347052a 0x53c36286910856 0x115402a404d8896 0x1aec360804d0d66) (w 0x9d40398025008e 0x136104813e808f 0x34c3dc88bd0b4d 0x13406886bb027e)) (q (w 0x147c31f8455099e 0x195428986cd0a3a 0x512023c275008e 0x1360bb843d0946) (w 0x1d3439f808f0495 0x15a40f684a3035e 0x1dd41bc4055914a 0x1f941fc82b70bd6))) (q (q (w 0x3a427986bb02e6 0x65401c828d011e 0x2294069804d00aa 0x18fc0bb856902b2) (w 0x137c28e851f03da 0x19dc28986cd099e 0x17e2026c4550a52 0x1d2c09a84a10112)) (q (w 0x182c0be8039007e 0x23c07a85cd0496 0x7b431f80251026 0x14a433b84cf09be) (w 0x11c079804d08aa 0xfe152860a8073 0x1aea02ac0c1018e 0x169c1ce83d30f96)))) (q (q (q (w 0x1894096860b0e6e 0x144c36684cf09be 0x115428f85290cee 0x169a039c2350a3a) (w 0x3b43bb8737068e 0x9240bd87c90d76 0x1400185d100e6 0x19dc31f80d30072)) (q (w 0x147c28986cd0a52 0xe602380f30a3a 0x173405880b5007d 0x133c00c874300aa) (w 0x151a01fc67703da 0x204c04785cd0496 0x1ca02ac1ed0c7e 0x17440d787ab0492))) (q (q (w 0xfc01c84a300aa 0x3cc0f68529009a 0x94267863f008e 0x1df42c9403988aa) (w 0xe62938038807f 0x11e1a383ed040d 0x1802026c1250071 0x156294804d044e)) (q (w 0x1cc40a181bd09f5 0x1d4c2f285e10dd2 0x1b1c3c984830b0a 0xfb402383470656) (w 0x19d2023c3c909c6 0x15433880470dfe 0x13430087370b4e 0x9421586790d06))))) (q (q (q (q (w 0x14a428e803908aa 0xe2012c0390256 0x144c01286850256 0x14c14540258a52) (w 0xd9a01cc0fd0422 0x18f2026c34d071e 0x82c0794055869e 0x226004830280e7)) (q (w 0x1a8c06684cd0e3d 0x2260078088811f 0x83a053c5290ce1 0xa8c11940ad87b6) (w 0x31e12780f2816b 0x3361d382a10aa1 0x193a065c0cb01e5 0x3ca068c5290256))) (q (q (w 0x95407940bd817a 0x3a60aa80f281af 0x33a062c0c501e5 0x2c407940cf83ea) (w 0x30606080f28163 0x582076c1ed01e5 0x7d40b2410783ea 0x4b60fa8166822b)) (q (w 0x3ca09ac24901e5 0x1f7407941458f5a 0x5562b680f2828f 0x3ca0acc7d101e5) (w 0x1cfc07941618f1e 0x59e38280f282cb 0x3ca0b9c7f501e5 0x218407941918d36)))) (q (q (q (w 0x6be17480f2835b 0x3ca0dec1f510e9 0xb7407941c18e4a 0x7be39780f283db) (w 0x3ca100c52f01e5 0x4f407942058832 0x81e43f80f2827b 0x3ca104c8b701e5)) (q (w 0x1ccc079420b8abe 0x71e0e380f28423 0x3ca10ec4e101e5 0x185c079422784fe) (w 0x8f62b480f2845f 0x44a124c1f50a41 0x184c079411383ea 0x2e605c80f28497))) (q (q (w 0x3ca003c00701e5 0x7d404d40198032 0x93e0fa83dc8137 0x82106c1f50419) (w 0x1a34079402183ea 0x95e14d80f284ab 0x3ca131c1f50c31 0x7d4066408f811e)) (q (w 0xbe05d802e819b 0x18da05dc2110479 0x7d61dc80f38616 0xf3c36484e30fa9) (w 0x7ec2a185e309fa 0x1a020fdc4b10472 0x8461a6829d0bfa 0x1a7a0d1c34d0345))))))) (q (q (q (q (q (q (w 0xe4c1a687df106e 0x68c160423d8a56 0x12a20d1c23d0022 0xafc10885fd0166) (w 0xd3400882c1053a 0xe4c41b40118346 0x149c34f41a3869a 0xe4c1a687df0346)) (q (w 0xd342ca40118022 0x46008852702ba 0x1f320d1c23f0445 0x190c07f42118486) (w 0x78c40684a1003a 0x10ec2fd817d038a 0x4a430881b70c66 0x47c09282b70c4e))) (q (q (w 0x1c28d86e30462 0x136c0d18411089a 0x11c3f4401d8db2 0xecc00e86d10346) (w 0xb5c1ac8371080e 0x4dc0638164803b 0x27c0d18611115a 0x3b410586be808f)) (q (w 0x4a402e85fa818f 0x11c07f81050c86 0x164c2c386fd013e 0xfbc1d9801d0dca) (w 0xdc416b8359080e 0x1b2200ec1a3068e 0x1b2200ec01d0a5a 0x4bc3644047824a)))) (q (q (q (w 0xcec03e81d2826f 0x204086863700e2 0xe5c114810310a2 0x67c0cd83550c92) (w 0x137434f81f31062 0x203435f407d81ce 0x39c03e86c901fe 0x20407987b6821b)) (q (w 0xc943db40f38336 0x3cc166838b063a 0x1c404e80790232 0xd5407384dd01f2) (w 0x203407d409d8d3e 0x189c129809d01e7 0x43403e86c9023e 0x20c40cd854502fe))) (q (q (w 0x39c26e869f03e6 0xb5c26e883103b6 0x276073869f03e6 0x17ea086c5250dc1) (w 0x3ec03481658252 0x27408f8627101a 0x39c16b807d0d92 0x1b24029816480fb)) (q (w 0x7d408b409d872e 0x18a4021838b0782 0x154c03c80850116 0x94c04e81290bf6) (w 0x99c1bd82151146 0x1b2400580e709ba 0x192403e8715072e 0x17ec2a986a88017))))) (q (q (q (q (w 0x5e43178129033e 0x192400580410076 0x1b2408f862709ba 0x39c03e8715072e) (w 0x1afc40d81648017 0x39c2e383970d92 0x2e00e86bd0016 0xa7c24484630841)) (q (w 0x106231854a803b 0x1aea021c5270d79 0x19d4021c0430256 0x2162d7888a80fb) (w 0x1f603e85290d79 0x187a04ec0bf0a75 0x1de42fb8065074e 0x33623180cc822f))) (q (q (w 0x5e618583310111 0x3343bc834f022e 0xc3418d8088819b 0xa84235871705da) (w 0x1941a784c5074e 0x33408b87790bee 0x1940bc81ac80cb 0x1963bc834f022e)) (q (w 0xa22066c6bf0d91 0x16617882e700b2 0xcf404e82130199 0x1942ff846300b2) (w 0x17dc1508779074e 0xf2c243808c80b3 0x129438b406587ca 0x61c10d408d8542)))) (q (q (q (w 0x23425e84a50b46 0x33c03782490126 0x1941a78847003e 0xc2c19e83410662) (w 0x16415082ed05ce 0x84423406f88c6 0x861508067003e 0xa417884a50851)) (q (w 0x1c8423182a1003e 0x7c4198288803f 0x4dc313401f8bee 0x7c1bf865f0c22) (w 0x7e03780590022 0x12ac2f1847f0275 0x41c31c818d0a86 0xc8c29681b50d02))) (q (q (w 0xb5416f80210c8e 0xf0c23182a10466 0x164308801f00de 0xa637081490c4e) (w 0xa4161815d026d 0x189c02c861100de 0x1b8a014c059092a 0x146429e81fb0af6)) (q (w 0x1a0412180a30786 0x1b8423f86470a5a 0x1144442842905aa 0x184431386bd0052) (w 0x1bc23180590542 0x14743234029803e 0xa401282d50a4e 0xf9200fc06f003e)))))) (q (q (q (q (q (w 0x131402d801d0c6a 0x26c423850904c6 0xa8400f8003049e 0x33a00fc46300b2) (w 0xdbc262835109d6 0x164150801f06ce 0x2174007401f88c6 0x6f4145801d00b6)) (q (w 0x36410784c5069e 0x118c15085f706ce 0xcc40dd401d803e 0xd4404481bd0516) (w 0xa623182a10bee 0x19e00783310589 0xb9c037c4a50841 0x211c05b8289051a))) (q (q (w 0xf5c03385f70052 0x118c00f801d07be 0x8402040298542 0x7c00e83d70052) (w 0xbea00ec4630542 0x13140448067044e 0x32c3b2884700aa 0x7405c84630bee)) (q (w 0xcf4032401f8542 0xbec14582e706ce 0x118c2fb828905ee 0x7c150801d0172) (w 0x19c19b803c8043 0x89c26281668053 0xa8401480208083 0x86231801d0082)))) (q (q (q (w 0x184409087ff0bf1 0x7c02c84bd09be 0xc0401e83410442 0x2e42fb80410042) (w 0x1bc1508463003a 0x1040108301007a 0xa842fb801d0172 0x494303401d88c6)) (q (w 0xe7c364835905ae 0x1bba00ec01d074a 0x7e2f286f107da 0x195c06885270ca9) (w 0xa61cb841e8043 0xf6148832d05b1 0x143a020c7d90345 0xd8425b84af057a))) (q (q (w 0x1af202cc5630ea6 0x18da032c6ad1042 0x2142c5406787f6 0x1be1b18295088a) (w 0x1844042c5270c15 0x23622285988113 0xe8c35e88bd0d6d 0x8ec15c4093872e)) (q (w 0x2a402c409b868e 0x2760cb802080b3 0x1b22051c1df0041 0x8042fd40b78a52) (w 0x384072869e8173 0x1ce2618072819b 0x2de29480c7016d 0x2da063c5a70d6d))))) (q (q (q (q (w 0x15c01040b78a5a 0x346237802080af 0x57c045831f0101 0x20602e819b03b2) (w 0x340fb80e50205 0x64c01040d9886e 0x182c28a861081c3 0x25c16740e58256)) (q (w 0x25e0cf80d700f2 0x24431180e70f8d 0x110c08e86210c4a 0x3a40cb81af038e) (w 0x1a4076819b03aa 0x7840e286a481af 0x41e03485cd05f6 0x41c08bc0c104a9))) (q (q (w 0x1d440aa821701be 0x68426b80ed01ae 0x394125812b04e6 0x2c426b801881af) (w 0x9cc08b85d301be 0x35e07280d70496 0xc4a05cc0b90d3d 0x38c00a86410b92)) (q (w 0x145405c410781be 0x1f208bc0df01c6 0xba090c0e501ce 0x1fc28682ad0292) (w 0x1b6410e870b0da2 0x48434f85fb0d6e 0x3dc1d783ad0c4e 0x49c08b83a301ea)))) (q (q (q (w 0x38c069812b023a 0x208a017c0e501be 0x1d440df821704ca 0x2f403a809700ba) (w 0xbc31285f90b9a 0x135c07680e301be 0x47409382730342 0xbe09580e501ae)) (q (w 0x2f431283af0c4d 0x5fc01d804501f6 0x4740178159040e 0x135c09580e501ae) (w 0x474313402f8246 0x12a203fc0250077 0x4fa04bc02f004a 0x39607380d78256))) (q (w 0x42207ac51901ad 0x100408884d504da 0x1cc0c8815b0fce 0x2ec09a8173038e) (w 0x37c09e80bd0056 0x9cc07680f50342 0x1464072802f000e 0xf)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7768700182563646550120300613918744),(3,1148504226776227892),(4,119860593524869),(5,1116998820728315977),(6,163),(7,119860593524871),(8,123709488275657),(9,119860593524883),(10,702641815212294172),(12,1107991071516950580),(13,123154966773825),(14,15369674953),(15,15237582622516415488022),(16,1376296),(17,8117540287059971874949),(18,2040039),(19,38386863053417298377703444),(20,1013431976379170969),(22,127006546477231),(23,140203168112692),(24,51178016225478991900676069276831260692),(25,1878122549037973564),(26,487301631484059930168359169164893738811396),(28,4381522934052627903213456376086673),(29,16644276289),(30,99135754568062822179741766),(31,1544803399852851260),(32,572004987136647197),(33,14362001473),(34,118758464233607),(35,16644833305),(36,9076770979996205637767),(38,1121517267924459716),(39,99135754586070623149301765),(42,986407079945412756),(43,84121834545192),(44,309512818251448978239239135261),(48,7674750854955835465861),(50,103372308125991632708026390),(51,9150598493086072553676),(55,31133566511757490439618580),(62,1753174),(63,15503425601),(64,58337054058985828161470597),(66,136899398991896),(68,10201333784),(70,13134568225872584286281),(71,990910679572586548),(72,761165517469425716),(73,614086269569477987801353429014),(75,140197933621300),(76,571997517233665424539738456211),(77,2576175536713327825012629216698421),(78,1044931881580167208),(81,12953460776),(82,105015374389413),(83,136902620020800),(86,1013428677709635731),(88,84122639949876),(90,4706088545755149238312969694134405),(91,12953264180),(92,74961370498677867687608336),(94,86321931657268),(96,84122639835188),(98,117108257234996),(99,1736788),(100,8117526762517462917253),(101,117108525670452),(102,1117010915356762244),(103,5756068780064155664437),(104,16712015912),(106,2150158273491163044391430960373764),(107,15033630785),(108,7969961830870668083332),(112,1044926384022028328),(116,95119098552372),(117,968382232652865668),(118,1466420),(120,262470492295739760873408970758),(121,9150292209824141738118),(131,68008054787536537946587164),(134,16644579452),(137,623988277804234892915739033653),(138,1026913085091250229),(141,1860056473481756695),(150,1026915284114505781),(153,4686035992509906731073),(158,139098758258740),(160,114859759342613973703311405),(161,1720444885033271343),(162,97868145918004),(163,9372053980515969171508),(165,11363757328498919055401),(168,13134536697924534214661),(176,972875386315644980),(177,1026915284316102788),(178,16644178017),(179,7969952822025367101492),(181,2150190453584585897409895756611588),(183,59485508650031222213458178638443257922),(196,123158187737113),(204,1769972931565568044),(206,31133566511758590756855830),(209,124),(210,102266259734690),(213,122060220833945),(217,136904231075936),(224,135802303709236),(225,548888),(228,315820256432433954840263435291243008016516),(243,1387141674538803220),(244,15385134050510213914643),(245,1648378493358686254),(246,117108995498036),(247,9187523500929902125108),(252,126035018141776923609833493),(256,972861641883426868),(258,125904350126132),(260,1144049555349864500),(262,628943061641223229214865694773),(263,990910679572783251),(264,14020088513048594522141),(266,12752044182),(271,31133049971391631775154196),(273,2064508),(276,9076811514592278274198),(277,972894628037730440),(278,14093884498192760496175),(279,959370086669557812),(281,574473699433001609407595872390),(290,314474552489432276285918773270),(291,869298643609600157),(292,5756068781163868618805),(294,31133566520768538924982345),(295,702645114753835061),(296,136903493492889),(299,117108995465268),(300,4686035992510108057665),(301,38388006922701499764645953),(302,12654934852911363571780),(309,16644841536),(312,114860939934234693262360653),(316,16710893632),(318,32947139744644019507281964),(320,127008962699471),(321,136904567349401),(322,7261914757906635710466344683380773),(323,8302034751048126169245),(331,2072640),(332,8523368657784918974599),(339,4686036004055584063548),(344,564567156804165031984178462852),(356,8523368657784785150085),(357,12751806599),(360,2576175538225075449395465035399212),(368,15827743311141397766173),(370,7969898768931281379392),(373,15237582618667453587521),(387,15385147574503101579341),(391,70427898945374174726889620),(395,954848893044170887),(400,547233879157993619320214716549),(407,14020097521897922011165),(442,1540300897656692758),(443,12618036865013211799574),(448,9187478468785342161058),(449,14020088513049064284205),(450,609134811717862121814629720211),(452,1013428127551529110),(454,1031445275377049801),(475,129661795582611912733114394),(479,8523427206229543993549),(483,12618144960200697331785),(496,1139528917520195737),(504,12987079838376689000521),(513,1144037465621504206),(521,15436906723),(531,13134545706772720951337),(538,972885831676248197),(544,8486470664937689784454),(590,136904567349461),(596,16644243521),(605,9150557924401381294214),(608,124825428261900238379884582),(620,139653010940109),(626,1711436584052031547),(639,1040437628338716822),(645,609123929872343606670033346633),(648,1607818055877165076),(651,136899667427356),(655,138555176222816),(666,1787965337157812228),(667,123155772080193),(668,105563586043968),(673,3547445),(674,14429765779),(679,14352044320389790793794),(685,269902968788186869195566759980),(688,972895731307806868),(690,139654687866944),(693,3547457),(698,3481929),(702,31133566520765789206003734),(703,16644243553),(705,12986944728738600427593),(710,14020592917858610585653),(712,13208332683068834390054),(718,864771401797632064),(722,136903425523796),(723,16711843924),(725,3416421),(726,1607853794636169276),(729,2109625644956453574011460675485704),(732,3481959),(734,139650863194285),(737,117657945956485),(739,118757524684933),(740,1013427027301343385),(742,1008886589873487968),(746,972895727280791687),(747,864775251229179968),(749,93091014645392451370721300),(754,3383679),(761,1040455222470844551),(769,1013422626637553797),(782,936854835097075848),(788,932341889620869256),(790,136903627808937),(795,136354073264332),(801,136349710737540),(818,574469467638996422422275620996),(836,1148515773058400406),(837,107598235323386772274618404),(843,126035202730823649019469874),(844,136904768659609),(847,136349240836228),(863,16644276321),(871,1013427024415490181),(884,1720444885033271358),(885,1540282755446382614),(886,124826276812127629019258942),(888,3383639),(890,255044061059611549399232200712),(891,3416445),(892,1071984270166614182),(893,8117549263472565567628),(895,136904768675993),(897,4686035995259021279292),(900,119307279958088),(901,119307280056392),(903,274854729019115366590001463342),(906,118761685459079),(908,3514721),(909,1040449724912705683),(916,136902083575872),(918,16712007896),(922,135251876823103),(928,574473094970082794893887996036),(936,140200551743650),(938,3383655),(944,8560302678878136598664),(947,972888030699503761),(950,136903425425472),(951,118761685459092),(952,972888030967963781),(954,3449175),(955,4686035992509906690070),(957,1720480069539831902),(962,3514711),(965,1711437685778513980),(969,12544240884268099321929),(970,11363649245956354228265),(974,136904499298368),(975,136902083592256),(977,16711139392),(979,14610298737421724516418),(984,1720444882952634419),(985,12618144956902162473030),(988,1121531562716471449),(991,972895731307823239),(997,4686035995259021303868),(1002,16644841598),(1007,972895731106521223),(1010,1720444885033214017),(1014,1121517267924459668),(1017,1720444885033402462),(1020,8154032906457613582396),(1021,9076770959651415163015),(1024,314474552969101674194794111049),(1026,119311306506264),(1029,4990042280206309504225034221305990),(1030,1116979029519540358),(1032,118757524668551),(1039,9076770979996407218326),(1042,136903694819497),(1044,972894627769155717),(1046,31133566480230643780583444),(1051,990910679573217413),(1060,1108003717779865753),(1061,118757524660360),(1064,9076770979996205965462),(1065,8117549285463402102917),(1066,136904768561305),(1069,12987079838376689066064),(1074,972894628037730454),(1075,12544240880419607224340),(1077,9187469458837173674137),(1078,1107983376009314367),(1081,135251071516819),(1084,1387177408666705956),(1085,12618144960200965808201),(1093,13134550211474074664996),(1098,8264848494286016135264),(1105,106115691282594),(1116,1121520012542263444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722817,get4 s2722817 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722817 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c28c812b0a6d 0x6e095801a800f 0x1fc26b80bd0031 0x9cc0178007012e) (w 0x2c408e8014800f 0xebc01d402b8182 0x5402e85f0805f 0x41406f811d024e)) (q (w 0xea00ac0ff1022 0xc5c022821b09a6 0xbc00a80c50056 0x2f40a3401581da) (w 0x31c12d86d88057 0x101c03e86e30e16 0xac26d83970746 0x1c13988b901fe))) (q (q (w 0x5409e8223017a 0x149c09380b88057 0xac07180df01ee 0xebc04986e28057) (w 0xac07d810501a6 0x5409e80bd0446 0xd1c3594015800e 0x4f428f83a90eee)) (q (w 0x4ac31286c90d9a 0x34c00a8007023a 0x1732015c0e70086 0xac100402f8256) (w 0x38c06f802f0036 0x134c104402b802a 0x4ac31280bd0d92 0x1c00a802b023a)))) (q (q (q (w 0x22200ac0d7000f 0x1c00a8123080e 0x563168020800f 0xae01083a51049) (w 0x82017c4dd10d9 0xbd41df404388e2 0x1ce26987fa808b 0x20203fc47504f9)) (q (w 0x2541c240818006 0x24e23b870e8113 0xc8204ac4750ab5 0x14429409780ea) (w 0x1661218058800b 0x8442f0834705c1 0x7e2058c1a309c6 0x103c0ce808d09ea))) (q (q (w 0x15d414280210122 0x222c10f85970b72 0xd1c1bb85930b56 0x23614a81a3088a) (w 0x82048c1d70041 0x11a401040b981d2 0x30623980208177 0x82063c4650041)) (q (w 0x74401040e588b2 0x1a6034802081d3 0x82036c06d0041 0x17c010406380c6) (w 0x16e02d802080bf 0x8207ac18b0041 0x5dc01040f782e2 0x4260ab8020820b))))) (q (q (q (q (w 0x82088c1750041 0x6540104117831e 0x4860c081628043 0x1c208ac1810229) (w 0x28c01040718302 0x4de1d88740826b 0x167209dc0ed045d 0x149c2e685290256)) (q (w 0xf40b7413d8d3e 0x4fe03680e0807b 0x19f20a3c4dd1091 0x14a439441558a52) (w 0x94294867a82af 0x276048809c82b3 0x3a604880e90349 0x2d600183a70169))) (q (q (w 0x15c07a88730279 0xff403340f580c6 0x3c004813c80cf 0xdc04340098026) (w 0x2cc07f400f8116 0xde03186ce8027 0x212c08180e30279 0x4e06f801281c7)) (q (w 0x40e07180570279 0x171c38a80af0279 0x56e07380af8ede 0x13241a880730279) (w 0x576405881e80e7 0x3620afc2ab0ac1 0x3a206cc0030baa 0x3a60a3802103e2)))) (q (q (q (w 0x1cb20a3c82901c5 0x1cc18741638176 0x1ce39680c504ae 0x1b2a0aec34d02b9) (w 0x16cc359416f8a3a 0x3d410d869902d2 0x18c2e680df03e6 0x134c15d804b00ae)) (q (w 0x3d601286c3088a 0x16440b480d101c1 0x219c0a485850eaa 0x34c080809f105a) (w 0x94361808d068e 0x5c60b186c101ea 0x5c435980d10d31 0x5ce06887b882e3))) (q (q (w 0x6ca0b8c1710d55 0xddc3c285ed0fca 0x19dc01286c301a6 0xd1c0d186ab0a52) (w 0x5d60b883a90d66 0x14a433b80690035 0x14da00dc17501f6 0x3e40708111112a)) (q (w 0x5c429486770036 0x294010401b8176 0x692010c2150436 0x1d440f8821501ee) (w 0x42400d40a58d12 0xd1c09986cd014a 0x5c41d486b30346 0x9436186ab0576)))))) (q (q (q (q (q (w 0x18fc0ba85290cee 0x2ac3aa80348037 0x2e4345882d0b52 0xd6222840f0292) (w 0x36c01a80d10139 0x1b0407a808d01ba 0x4cc36680a50036 0x14a433b863f0d22)) (q (w 0x9436186ab0576 0xea435983470346 0x6ca00dc17502e2 0x68c1a380d30eee) (w 0x2d411986b3086a 0x14a433b83710006 0xec4060806d004a 0x72409b40358036))) (q (q (w 0x940b181110d32 0x2361d880c100da 0x276060806d01c2 0x134c332808d0041) (w 0x3041d88035013a 0xdc431f801b00da 0xd623688548037 0x14041a287770d95)) (q (w 0x824047830f01a6 0x31403982570276 0x14a433b86990752 0x134c28986cd006a) (w 0x1acc12c81a2811b 0xaec2948677011a 0x9436180350d56 0x1b2a046c5130d9a)))) (q (q (q (w 0x118428e84230b1a 0x19dc046840d095a 0x1a5c359408f8a52 0x118428e86990d96) (w 0x144c36686f7011e 0x1acc05080f0811f 0x60c247869905b6 0x10cc218846102da)) (q (w 0x1b0c15d84490d8a 0x1aac28986cd004a 0x276046801b006a 0x21ec04e84b3078d) (w 0x23c2b885930b6a 0x1e540fe86c10292 0x1b3404680250d86 0x6c01a86ab0a26))) (q (q (w 0x19dc11d816e8037 0x6e046801b0a52 0xaec25b813302dd 0x144c36680250d86) (w 0xd429486770d56 0x9417586c2811f 0x23c00d809d8aba 0xd435585130d9a)) (q (w 0x4ca00dc5290cee 0x1b0c15d81ff096e 0x6c01a86ab004a 0x19dc11d85130d9a) (w 0x1b3404e808d0a52 0x19dc01a86ab0a26 0x4f200dc16f0a52 0x6c36440358026))))) (q (q (q (q (w 0x1de03b80808037 0x382040c23703cd 0x54c20d40218042 0x90424185ad0906) (w 0x10c0888134811b 0xdc081405b80b6 0x4f201bc3a30026 0x7cc02bc05700c6)) (q (w 0x23e00d86ba80c7 0xeb4036877101c5 0x23e047860a813b 0x1392050c09f0225) (w 0x30c09e40ab846e 0x1b2c1f08624816b 0x14e205cc23b0472 0x151402b40bb8256))) (q (q (w 0x306072810501d2 0xbe0f2802f0f61 0x222060c00d0181 0x18da044c0090826) (w 0x109a022c281008a 0x2ba070c14f0a22 0x38e07380af873a 0x1bfa013c23b004d)) (q (w 0x38c06b40e981a2 0x147428f40d78a4e 0xe3414e808881c7 0x924067815d10a2) (w 0xe3c3f68837049e 0x1344012834d009a 0x38a067c5a50113 0x38e293862507a6)))) (q (q (q (w 0x35c09583c3019e 0x38424e86c0819f 0xa3c05c80250d86 0x2e426881728173) (w 0x1acc02687ed013e 0x35c06780e30a4e 0x12a405cc12b0786 0x35e09385fa819f)) (q (w 0x72c0ee80a1004d 0x3c25d402784e6 0x35c370807b004e 0x1b8c3018339019a) (w 0x148c1f383ff00ce 0xd4c014400f872e 0x102c19983390c6e 0x1b240678397001e))) (q (q (w 0xec05c83c30256 0x9e14b800f8172 0xbc282814b05a1 0x15bc2a185e50102) (w 0x14422482db0aee 0x19ec15b801509c6 0x19c433686830c02 0x3ac3df87df0cee)) (q (w 0x13414780250a52 0x4f402487ed013e 0xf0c41b8089041e 0xf9c006834d09a2) (w 0x56013800f0eda 0xa633b83c90d05 0x3c01380150a52 0xa60148672802b))))))) (q (q (q (q (q (q (w 0xe3c013802f8a52 0xba00ac00f002a 0x541c08027001e 0x1e8a00ac00d0786) (w 0x4d200ac015001e 0x91c04580f7094e 0x28c064807500be 0x15fc3644027801a)) (q (w 0x14b400ac015005f 0x9aa024c00f0d02 0x149c024404d801e 0xa5c3704015802a) (w 0x56a028c00f0093 0xf3c35b8627100a 0xdc436480510792 0x136026801501de))) (q (q (w 0x19dc30d83cf0e51 0x1460268529001e 0x14443582970051 0x5402685290786) (w 0x3e0268527001e 0x561ef83d70011 0xe4c1c482290011 0x13600682468013)) (q (w 0x13fa028c00d1145 0x3404c405f801a 0xe6006803880cf 0x29203dc00d020d) (w 0x9ac017400d801a 0x19c09e402f8952 0x19c061815e80cf 0x3bc4028299008a)))) (q (q (q (w 0x1102022c34d06e2 0x3bc1b8880501b2 0x20600586b680cf 0x19e01786ad00ce) (w 0x2260f287350f61 0xd408084030045 0x17940448203013e 0xcbc2f185d90a86)) (q (w 0x214406c86c90dc6 0xd341b880ef100a 0x6ac1f380e709ba 0x1b8428d8243005e) (w 0x114368814f0a4a 0xbc03380c10c4e 0x1a04356802f0102 0x8e01d86810a5a))) (q (q (w 0x39c3b381310bf5 0xbc011839b0c4e 0x11629680358d92 0x162033c5230069) (w 0x10c0368761051e 0x189c017839b001e 0x8c01a80110d6e 0x1b4202cc0670dc2)) (q (w 0x1642ed8009041a 0x1e2c2f1854309ba 0x8e407380670dc2 0x3c37180450d02) (w 0x1adc31380a9005e 0x146401180350022 0xb2434f4009806a 0xcf4004871b0be6))))) (q (q (q (q (w 0xbc011839b006a 0x1ab41c880808013 0xbc0ad802f0d02 0x46364812b0012) (w 0x441cd815b0011 0xe5c0ad4011805e 0x260088009005e 0x14a4008c1250c01)) (q (w 0x8e00482790012 0x4ac01140358246 0x8e0048035010a 0xc26c84030561) (w 0xd3422081ab10a2 0x39c1ce84d1004a 0x1bc04f80fe8007 0x19e40a780030b4e))) (q (q (w 0x19ec07480e70506 0x14a41ce80250ce2 0x145a001c12b080e 0x9e4073811d015e) (w 0x1bfa001c5130006 0x24011800308da 0x1be40164003801e 0x26026849b02f6)) (q (w 0x24a007c64301f5 0xdd40a183190b06 0x7c38c806506f2 0x17642f086f10bca) (w 0x1ab434e83cf065e 0xc35e86e307da 0x190a011c51b003f 0x3ec09485fb004e)))) (q (q (q (w 0x43c3144027817e 0x4a412f85fb04f6 0x9c1e180150e06 0x1a404086bd0146) (w 0x146c37181290bf6 0xc35680230c4e 0xfc3754023805e 0xe9c11540278792)) (q (w 0xb401386b6805b 0xfbc37184e30d7e 0x1af4017802300da 0x124340851b0006) (w 0xf2412286e28047 0x1c244328626804f 0xa3c12e402d8d6e 0xdb415d844900ca))) (q (q (w 0x129c1a780090db2 0x187437d81190652 0x190c06f8075012e 0x17ec05f81e301f6) (w 0x9c09486270d6e 0xfbc356802f003e 0x2628d80030d7a 0x164c147803306d9)) (q (w 0x1af436c80650dea 0x1fe408c40338d5a 0x864129807904be 0x7cc01984db00be) (w 0x174321869f06a2 0x1adc2fd80bf00a6 0x9c27181290c4e 0x12c01786e3003e)))))) (q (q (q (q (q (w 0x146c00186bd07de 0x190c43240098012 0x1adc38486270ee2 0xc35e8027023e) (w 0x2428d82d7005e 0x2634080490046 0x2fc07d806902c9 0x1adc069811f0c4e)) (q (w 0x1a04356802f0016 0x3cc35f401f8012 0xbc00f806d00b6 0x7e00480d30d02) (w 0x13e40c281a9039d 0x130404185d90a9a 0x854165816900e2 0x252011c4490096))) (q (q (w 0x1ba415381a70002 0x534011825f00a2 0x153c29a8559002e 0x200424784910f4e) (w 0x5e27183ed0892 0x94c08c807902c9 0x37400b86d900be 0x2fc43280fb01b6)) (q (w 0xf241e786b70c4e 0x1a741e183c5079a 0x12437180ef0dba 0x34c00f86ad0d02) (w 0xc35e802f0012 0x8e22484c0802f 0x17040d382250331 0x7ac02f8349076e)))) (q (q (q (w 0x5a401186d90126 0xfc412f832d042a 0x1ba43f9814310b6 0x17642f085e50e32) (w 0x124271801709f6 0x1b7434e86e307da 0xc35e86ad01a6 0x146c3408009003e)) (q (w 0xf3c01640178d02 0x46c2ec401f8792 0x434271801f09f6 0xc35e86e307da) (w 0x240698681005e 0x1a0428d801705ae 0x1a403b800e8013 0x1adc09480bf0bf6))) (q (q (w 0x189c13d80510016 0xbc05180490486 0x1ab400482350d02 0x1e4028827a801f) (w 0x4640b2801783c6 0xf2400fc6b7017e 0x2c00f40238786 0x12412186270d5a)) (q (w 0xbc3408009046a 0x25443d86d8803f 0x12ac08a8415089a 0x9c427b847f0372) (w 0x17b437b87750e32 0xc9c37485e90bd6 0x21c12f805100ba 0x5c19a827b0c52))))) (q (q (q (q (w 0xc5409485fb03c6 0x7c00586b7002a 0x90c12086270046 0xfb4007804909c6) (w 0x1a04017869d0dc6 0x1af43568009046a 0x3e340851b0006 0xd040f180170115)) (q (w 0x8d409485fb00d6 0x1241218627001e 0x2601786810012 0x41410d80630041) (w 0x2d2007c4db01ca 0x4ac00440158166 0xbc01b80808013 0x51a00bc0090d92))) (q (q (w 0xbc00486c90746 0x7c0098056803f 0xbc00486c90746 0x7e41686d08027) (w 0xd1c00b81330d01 0xaec00986b70346 0xbc011c00f0db2 0x9e35680030d7a)) (q (w 0x45c0638149003d 0x27c40681110042 0x24408e862701f6 0x9c37184d7001a) (w 0x1a04017800f0db2 0x4c35b8347002e 0x3600186bd0d5a 0x3406987770fa9)))) (q (q (q (w 0x5c34080090d92 0x4c35b81a3068e 0x3600186bd0d5a 0x3402b80df0045) (w 0x1ab400186bd005e 0x3600486c90faa 0x4fc10a85bd0259 0x1adc00e80150222)) (q (w 0xc35e86e30082 0x14b4340809d0c4e 0xeb43b084350202 0x24364802f00da) (w 0x1b2428c800d0086 0x1043ea400f8012 0x3c32182a30d6e 0x1d84313852d0d02))) (q (q (w 0xeb40368043013a 0xbc00186bd001a 0x1a02006c0090d92 0x1b7434e800b0136) (w 0x1b8c0d186ad005e 0x1a02005c0030d7a 0x24364852d0076 0x2e00586b6801f)) (q (w 0x1b2429681270d01 0xe41b440138012 0xbf4002807b015a 0x17241d183590216) (w 0x1542024005817e 0xe8c14380bf000a 0xd0c001802f001e 0x17ec00580090d92)))))))) (q (q (q (q (q (q (w 0xf0c3e540058026 0x1b8411d86bd000a 0x14b434080030a46 0x146437180090d92) (w 0x17ea002c0090d92 0xc4406400b8026 0x18432180fd013e 0x9dc0a081cb039a)) (q (w 0x17a42b585430dee 0x8ec3f282610bde 0x138c007852d0d02 0xcfc03585230dc2) (w 0x1b7434e86e30016 0xeb400680030d7a 0x24364802f000a 0x1600486c90a32))) (q (q (w 0x149c00285290311 0x14741114009800a 0x2609180088017 0x1db429486990c01) (w 0x4ac00280d10012 0x21e40a8816a801b 0x164c2a185ab03d2 0x70c1bc857d0b36)) (q (w 0xc004807d0576 0x1802007c40f029e 0x4e00480050a52 0x23400780d301fd) (w 0x1e7430d840f017e 0x55c230811f09c6 0x4c29483a90d32 0x5641f6844902aa)))) (q (q (q (w 0x1594001807d000a 0x4ac00680050eda 0x1812006c0050a26 0x944300400f8056) (w 0x140958529014e 0x142d38009001a 0x4e293808e801b 0x140018009001a)) (q (w 0x1d542ba803c801b 0x16142c583e907d6 0xaec2228793049a 0xd1c0e181590f3a) (w 0x1fa00ac1a30792 0x2ac1c184f7045a 0x1e1437b83070bda 0x15943d984e30b26))) (q (q (w 0xf241a380050a26 0x34001807d0346 0x9341f68014802f 0x56415d8017082a) (w 0x1f40d183c9000a 0x4ac00680030012 0x2400280030026 0x5629380048027)) (q (w 0x180400a812b011d 0xc00480050a52 0x186c1d882e48013 0x6c294800d0162) (w 0x29c004800300fa 0x143d180050026 0x24095801a801b 0x149c006800300fa))))) (q (q (q (q (w 0x1c3404003800a 0x160018611016e 0x32a003c003000d 0xc07640098006) (w 0x4e0018144801b 0x59a00ac00302c1 0xc0f640178006 0x7600181ee8037)) (q (w 0x82200fc0030409 0xc0e040218006 0x6600180188047 0x312013c0030179) (w 0xc05b402d8006 0xe0018072805f 0xc6308852b0c01 0x1200cc0270031))) (q (q (w 0x1c1354005808e 0x175c00c4033800a 0x49430080bb003e 0xcc26985270cee) (w 0x660198529000e 0x15fa00fc0070d01 0x39c0104035805e 0x142688503004e)) (q (w 0x9c0958010804f 0x4600285290176 0x44013c0070ced 0x1603e80050a52) (w 0x1dea005c00b003d 0x134c396850b0002 0x1834307800f001a 0x1a6400c802507da)))) (q (q (q (w 0x3e09c800181a2 0x13c1bc887b01a9 0x15bc2d0877504e2 0x1ba437685eb0bb2) (w 0x142c400825f091e 0xac33884450576 0x19f433d800d09a6 0x400786790cda)) (q (w 0x138c012800507da 0x6005801f0032 0x1cb412683b1014d 0x4ac33c860102b2) (w 0x641f685a70792 0x14068800f824a 0x600f800b0002 0x8400985c30241))) (q (q (w 0x4601187b88017 0x12fc0d880170241 0xe943dc801d0022 0x462368019005a) (w 0x26004800b0035 0x4400680150005 0x134c00440038752 0x1804097861b001a)) (q (w 0xdc428180070006 0x6400f8001000a 0x29c236800e8003 0xa433d8683049a) (w 0x4ac33c851d0ce6 0xfb400f80250002 0xd4000c019000a 0x9c000c0010a52)))))) (q (q (w 0x14a400086c88007 0x149c34040018006 0x40038031005e 0x14b425486808007) (w 0x149c00180ef0002 0x1e7c01940018002 0xca000c001000e 0x10a52)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h64 h91 h92 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722817 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1312 u28 28) u58 58),(R Z2430 u79 79),Z3925⟩,⟨(R (R Z352 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),Z2770,(R Z4076 u60 60)⟩,⟨(R Z615 u92 92),(R u101 Z1898 101),(R u128 Z3200 128),(R Z615 u92 92)⟩,⟨Z989,Z2217,Z3670,Z989⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1449 21),(R Z2588 u122 122),Z3950⟩,⟨Z469,Z1752,(R u128 (R u120 Z2893 120) 128),Z4099⟩,⟨(R u16 (R u15 Z782 15) 16),(R u101 Z1995 101),(R u128 Z3303 128),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u85 Z1065 85),Z2261,Z3758,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1518,Z2645,Z4002⟩,⟨Z499,Z1796,(R u121 Z2938 121),Z4133⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2056 120),Z3337,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),(R u101 Z2317 101),Z3820,(R u85 Z1157 85)⟩⟩,⟨⟨Z180,(R u15 Z1563 15),(R u120 Z2684 120),Z4040⟩,⟨Z542,Z1853,Z3105,(R Z4165 u60 60)⟩,⟨Z930,(R Z2142 u58 58),Z3566,Z930⟩,⟨(R u120 Z1227 120),Z2374,Z3878,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1336 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3930⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1698 65) 101),(R u120 Z2791 120),Z4080⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64),(R (R Z670 u69 69) u79 79)⟩,⟨Z1019,Z2221,Z3710,Z1019⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1481 85),(R Z2593 u122 122),Z3959⟩,⟨Z478,Z1757,(R u128 (R u120 Z2905 120) 128),Z4103⟩,⟨(R u16 (R u15 Z786 15) 16),Z2011,(R u128 (R u120 Z3308 120) 128),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u21 Z1080 21),Z2265,Z3775,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z2657,(R Z4012 u60 60)⟩,⟨Z503,Z1800,(R u121 Z2944 121),(R Z4138 u60 60)⟩,⟨Z883,(R u57 Z2076 57),Z3439,Z883⟩,⟨(R u85 Z1170 85),Z2341,Z3833,(R u85 Z1170 85)⟩⟩,⟨⟨Z184,(R u91 Z1584 91),Z2688,Z4048⟩,⟨(R u91 Z554 91),Z1866,(R u121 Z3132 121),(R u91 Z554 91)⟩,⟨Z936,(R Z2166 u122 122),Z3615,Z936⟩,⟨(R u57 Z1245 57),Z2383,Z3882,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1340 u92 92) u122 122),(R u121 Z2516 121),(R Z3937 u60 60)⟩,⟨(R u65 Z437 65),Z1723,Z2824,Z4085⟩,⟨(R Z718 u80 80),(R u101 Z1937 101),(R u128 Z3291 128),(R Z718 u80 80)⟩,⟨(R Z1037 u92 92),Z2253,Z3716,(R Z1037 u92 92)⟩⟩,⟨⟨Z88,(R u85 Z1493 85),(R Z2615 u59 59),Z3988⟩,⟨Z488,Z1761,(R u57 Z2925 57),Z4113⟩,⟨(R u16 Z792 16),(R u120 Z2043 120),Z3318,(R u16 Z792 16)⟩,⟨(R u85 Z1107 85),Z2269,Z3783,(R u85 Z1107 85)⟩⟩,⟨⟨Z161,Z1539,Z2676,Z4020⟩,⟨Z507,Z1813,(R u121 Z3028 121),(R Z4145 u60 60)⟩,⟨Z899,(R u121 Z2100 121),Z3519,Z899⟩,⟨(R u120 Z1215 120),Z2346,Z3854,(R u120 Z1215 120)⟩⟩,⟨⟨Z190,(R Z1603 u79 79),(R u120 Z2692 120),Z4067⟩,⟨(R (R Z589 u28 28) u44 44),Z1870,Z3155,(R (R Z589 u28 28) u44 44)⟩,⟨(R u91 Z967 91),Z2170,Z3653,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2390,Z3896,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 Z1390 91) u92 92),(R Z2562 u58 58),Z3944⟩,⟨(R u65 Z446 65),Z1728,(R u120 Z2838 120),Z4089⟩,⟨(R Z723 u80 80),(R u37 Z1970 37),(R u128 (R u120 Z3298 120) 128),(R Z723 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2257,Z3722,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1512,Z2639,Z3995⟩,⟨Z495,Z1770,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4123⟩,⟨(R u16 Z796 16),(R u120 Z2051 120),Z3327,(R u16 Z796 16)⟩,⟨Z1128,(R u101 Z2304 101),Z3789,Z1128⟩⟩,⟨⟨Z176,Z1545,(R u120 Z2680 120),Z4035⟩,⟨Z521,(R Z1839 u44 44),(R u121 Z3039 121),(R Z4151 u60 60)⟩,⟨Z923,Z2117,Z3545,Z923⟩,⟨Z1222,Z2366,Z3873,Z1222⟩⟩,⟨⟨Z287,(R u128 Z1636 128),(R u101 (R u85 Z2742 85) 101),Z4071⟩,⟨Z606,(R u101 Z1891 101),(R (R Z3180 u58 58) u64 64),Z606⟩,⟨(R u91 Z979 91),(R (R Z2195 u44 44) u59 59),Z3661,(R u91 Z979 91)⟩,⟨Z1296,(R u15 Z2401 15),Z3909,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1313 u58 58),(R Z2432 u79 79),Z3926⟩,⟨Z353,(R u37 (R u1 Z1677 1) 37),Z2771,Z4077⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 (R Z1904 u69 69) 101),Z3211,(R (R Z616 u80 80) u92 92)⟩,⟨Z992,Z2218,Z3694,Z992⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1452 21),(R Z2589 u122 122),Z3951⟩,⟨Z471,Z1753,(R u128 (R u120 Z2894 120) 128),Z4100⟩,⟨(R u16 (R u15 Z783 15) 16),(R u101 Z1996 101),(R u128 (R u120 Z3304 120) 128),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u85 Z1069 85),Z2262,Z3759,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1519,Z2647,Z4004⟩,⟨Z500,Z1797,(R u121 Z2941 121),Z4134⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2057 120),Z3339,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2329,Z3824,(R u85 Z1166 85)⟩⟩,⟨⟨Z181,(R u15 Z1569 15),(R u120 Z2685 120),Z4041⟩,⟨(R u91 Z546 91),Z1854,(R u57 Z3106 57),(R Z4166 u60 60)⟩,⟨Z932,(R (R Z2143 u44 44) u58 58),Z3569,Z932⟩,⟨(R u120 Z1228 120),Z2376,Z3879,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1337 u92 92) u122 122),(R Z2483 u80 80),Z3931⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1703 65) 101),(R u120 Z2792 120),Z4081⟩,⟨Z671,(R u101 Z1933 101),(R u128 Z3241 128),Z671⟩,⟨Z1025,Z2222,Z3712,Z1025⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1482 85),Z2594,Z3960⟩,⟨Z479,Z1758,(R u120 Z2908 120),Z4105⟩,⟨(R u16 (R u15 Z787 15) 16),Z2016,(R u128 Z3309 128),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u21 Z1085 21),Z2266,Z3776,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,Z1533,Z2663,Z4014⟩,⟨Z504,Z1801,(R (R u121 Z2945 121) u122 122),Z4139⟩,⟨Z894,(R u57 Z2080 57),Z3505,Z894⟩,⟨Z1182,Z2342,Z3835,Z1182⟩⟩,⟨⟨Z185,(R u91 Z1586 91),Z2689,Z4049⟩,⟨(R u91 Z558 91),Z1867,(R u121 Z3138 121),(R u91 Z558 91)⟩,⟨Z943,(R Z2167 u122 122),Z3619,Z943⟩,⟨(R Z1256 u27 27),Z2387,Z3883,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1378 91),Z2537,Z3938⟩,⟨(R u65 Z440 65),Z1724,(R Z2829 u56 56),Z4086⟩,⟨(R Z719 u80 80),(R u101 Z1938 101),(R u128 (R u120 Z3295 120) 128),(R Z719 u80 80)⟩,⟨(R Z1039 u92 92),Z2254,Z3718,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1496,(R Z2618 u59 59),Z3991⟩,⟨Z489,Z1762,(R u57 Z2926 57),Z4115⟩,⟨(R u16 Z793 16),(R u120 Z2045 120),Z3321,(R u16 Z793 16)⟩,⟨(R u85 Z1108 85),Z2270,Z3784,(R u85 Z1108 85)⟩⟩,⟨⟨Z172,Z1540,Z2677,Z4023⟩,⟨Z512,Z1814,(R u121 (R u91 Z3029 91) 121),Z4146⟩,⟨Z901,(R u121 Z2102 121),Z3521,Z901⟩,⟨Z1216,Z2348,Z3861,Z1216⟩⟩,⟨⟨Z191,Z1606,Z2693,Z4068⟩,⟨Z593,(R u37 (R Z1888 u5 5) 37),Z3158,Z593⟩,⟨Z969,(R (R Z2191 u44 44) u59 59),Z3654,Z969⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u15 Z2392 15),Z3899,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u91 Z1391 91) u92 92),(R Z2563 u58 58),Z3946⟩,⟨(R u65 Z447 65),Z1732,(R u120 Z2839 120),Z4090⟩,⟨(R u16 (R u15 Z730 15) 16),(R u101 Z1985 101),(R u128 (R u120 Z3299 120) 128),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u85 Z1060 85),Z2258,Z3724,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1513,Z2641,Z3996⟩,⟨Z496,Z1773,(R u121 Z2935 121),Z4124⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,Z3328,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R u101 Z2310 101),Z3810,(R u21 Z1142 21)⟩⟩,⟨⟨Z177,Z1548,Z2681,Z4036⟩,⟨(R u15 Z525 15),(R Z1842 u44 44),(R u121 (R u91 Z3040 91) 121),Z4153⟩,⟨Z924,(R (R Z2138 u44 44) u58 58),Z3560,Z924⟩,⟨(R u120 Z1223 120),Z2368,Z3874,(R u120 Z1223 120)⟩⟩,⟨⟨Z288,(R (R Z1653 u80 80) u92 92),(R u101 (R u85 Z2745 85) 101),Z4072⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1894 101),(R (R Z3181 u58 58) u64 64),(R (R Z612 u80 80) u92 92)⟩,⟨(R u91 Z980 91),Z2200,Z3663,(R u91 Z980 91)⟩,⟨Z1305,Z2409,(R Z3915 u60 60),Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1314 u28 28) u58 58),(R Z2434 u79 79),Z3928⟩,⟨(R Z400 u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),Z4078⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),(R (R Z617 u80 80) u92 92)⟩,⟨Z1012,Z2219,Z3707,Z1012⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1461 21),(R Z2591 u122 122),Z3952⟩,⟨Z472,Z1754,(R u128 (R u120 Z2899 120) 128),Z4101⟩,⟨(R u16 (R u15 Z784 15) 16),(R u101 Z1999 101),(R u128 (R u120 Z3305 120) 128),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2263,Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1527,Z2650,Z4008⟩,⟨Z501,Z1798,(R u121 Z2942 121),Z4135⟩,⟨(R u85 (R u65 Z873 65) 85),Z2064,Z3341,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2332,Z3825,(R u85 Z1167 85)⟩⟩,⟨⟨Z182,(R u15 Z1573 15),(R u120 Z2686 120),Z4043⟩,⟨Z547,Z1859,(R u57 Z3112 57),Z547⟩,⟨Z933,Z2158,Z3570,Z933⟩,⟨Z1235,Z2379,Z3880,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1338 u92 92) u122 122),Z2488,Z3932⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),Z2806,Z4082⟩,⟨(R u16 Z683 16),(R u101 Z1934 101),(R u128 Z3247 128),(R u16 Z683 16)⟩,⟨Z1027,Z2251,Z3713,Z1027⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1488 85),Z2604,Z3984⟩,⟨Z480,Z1759,(R u57 Z2923 57),(R Z4111 u60 60)⟩,⟨(R u16 Z789 16),Z2022,(R u128 (R u120 Z3310 120) 128),(R u16 Z789 16)⟩,⟨(R u85 Z1103 85),Z2267,Z3778,(R u85 Z1103 85)⟩⟩,⟨⟨Z151,Z1537,(R u120 Z2674 120),Z4016⟩,⟨Z505,Z1808,(R u121 Z3026 121),Z4140⟩,⟨Z897,(R u121 Z2093 121),Z3508,Z897⟩,⟨Z1187,Z2343,Z3837,Z1187⟩⟩,⟨⟨Z187,(R u91 Z1592 91),(R u120 Z2690 120),Z4065⟩,⟨(R Z560 u79 79),Z1868,(R u121 Z3144 121),(R Z560 u79 79)⟩,⟨Z946,(R Z2168 u122 122),Z3620,Z946⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2388,Z3885,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u91 Z1388 91) u92 92),Z2541,Z3939⟩,⟨(R u65 Z441 65),Z1726,(R Z2830 u56 56),Z4087⟩,⟨(R Z720 u80 80),Z1958,(R u128 Z3296 128),(R Z720 u80 80)⟩,⟨(R Z1040 u92 92),Z2255,Z3719,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2630,Z3992⟩,⟨Z491,Z1763,(R u57 Z2927 57),Z4118⟩,⟨(R u16 Z794 16),(R u120 Z2047 120),Z3322,(R u16 Z794 16)⟩,⟨(R u85 Z1109 85),Z2271,Z3786,(R u85 Z1109 85)⟩⟩,⟨⟨Z174,Z1543,(R u120 Z2678 120),Z4025⟩,⟨Z516,Z1817,(R u121 Z3036 121),Z4147⟩,⟨Z920,(R u121 Z2106 121),Z3524,Z920⟩,⟨Z1220,Z2356,Z3866,Z1220⟩⟩,⟨⟨Z284,(R u16 Z1609 16),(R u37 (R u21 Z2710 21) 37),Z4069⟩,⟨Z595,(R u101 Z1889 101),Z3166,Z595⟩,⟨(R u91 Z970 91),(R (R Z2193 u44 44) u59 59),Z3656,(R u91 Z970 91)⟩,⟨Z1288,Z2394,Z3903,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u91 Z1392 91) u92 92),(R Z2565 u58 58),Z3947⟩,⟨Z455,Z1749,Z2858,(R Z4097 u60 60)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u101 Z1986 101),(R u128 (R u120 Z3301 120) 128),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u85 Z1061 85),Z2259,Z3739,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1515,Z2642,Z3999⟩,⟨Z497,Z1774,(R u121 Z2936 121),(R Z4130 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2054 120),Z3331,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),Z3811,(R u21 Z1144 21)⟩⟩,⟨⟨Z178,Z1550,Z2682,Z4038⟩,⟨(R u15 Z530 15),Z1847,(R u121 (R u91 Z3041 91) 121),(R Z4156 u60 60)⟩,⟨Z927,(R (R Z2140 u44 44) u58 58),Z3563,Z927⟩,⟨(R u120 Z1224 120),Z2370,Z3875,(R u120 Z1224 120)⟩⟩,⟨⟨Z289,Z1659,(R u101 (R u85 Z2746 85) 101),Z4073⟩,⟨(R Z613 u80 80),(R u101 Z1895 101),(R (R Z3184 u58 58) u64 64),(R Z613 u80 80)⟩,⟨(R u91 Z982 91),Z2205,Z3665,(R u91 Z982 91)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2413,Z3918,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1331,Z2435,Z3929⟩,⟨(R Z403 u80 80),(R u101 (R u65 Z1692 65) 101),(R u120 Z2790 120),Z4079⟩,⟨Z651,(R u37 Z1911 37),(R (R Z3234 u59 59) u64 64),Z651⟩,⟨Z1018,Z2220,Z3708,Z1018⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1475 85),(R Z2592 u122 122),(R Z3958 u60 60)⟩,⟨Z475,Z1755,(R u128 (R u120 Z2902 120) 128),Z4102⟩,⟨(R u16 (R u15 Z785 15) 16),(R u101 Z2000 101),(R u128 (R u120 Z3307 120) 128),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1076,Z2264,Z3763,Z1076⟩⟩,⟨⟨(R u65 Z129 65),Z1529,Z2651,(R Z4011 u60 60)⟩,⟨Z502,Z1799,(R u121 Z2943 121),Z4136⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2067 57),Z3412,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2335,Z3830,(R u85 Z1168 85)⟩⟩,⟨⟨Z183,(R u91 Z1580 91),Z2687,(R Z4047 u60 60)⟩,⟨(R u91 Z548 91),Z1865,(R u57 Z3117 57),(R u91 Z548 91)⟩,⟨Z934,(R Z2164 u122 122),Z3614,Z934⟩,⟨(R u57 Z1242 57),Z2382,Z3881,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1339 u122 122),(R u57 Z2490 57),Z3933⟩,⟨(R u65 Z434 65),Z1712,Z2823,Z4083⟩,⟨Z717,(R u101 Z1936 101),Z3263,Z717⟩,⟨(R Z1036 u92 92),Z2252,Z3715,(R Z1036 u92 92)⟩⟩,⟨⟨Z87,(R u85 Z1490 85),Z2613,Z3987⟩,⟨Z486,Z1760,(R u57 Z2924 57),Z4112⟩,⟨(R u16 Z790 16),(R Z2034 u56 56),Z3317,(R u16 Z790 16)⟩,⟨(R u85 Z1104 85),Z2268,Z3780,(R u85 Z1104 85)⟩⟩,⟨⟨Z156,Z1538,Z2675,Z4019⟩,⟨Z506,Z1811,(R u121 Z3027 121),Z4143⟩,⟨Z898,(R u121 Z2096 121),Z3517,Z898⟩,⟨(R Z1206 u56 56),Z2345,Z3840,(R Z1206 u56 56)⟩⟩,⟨⟨Z188,(R u91 Z1597 91),(R u120 Z2691 120),Z4066⟩,⟨Z565,Z1869,(R u121 Z3150 121),Z565⟩,⟨(R Z957 u27 27),(R Z2169 u122 122),Z3652,(R Z957 u27 27)⟩,⟨(R u121 Z1268 121),(R u15 Z2389 15),Z3886,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1389 91) u92 92),Z2553,Z3942⟩,⟨(R u65 Z443 65),Z1727,(R u120 Z2837 120),Z4088⟩,⟨(R Z721 u80 80),(R u37 Z1961 37),(R u128 Z3297 128),(R Z721 u80 80)⟩,⟨(R Z1041 u92 92),Z2256,Z3721,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z115 65),Z1507,Z2636,Z3994⟩,⟨Z492,Z1765,(R u57 Z2928 57),(R Z4121 u60 60)⟩,⟨(R u16 Z795 16),(R u120 Z2049 120),Z3325,(R u16 Z795 16)⟩,⟨(R u85 Z1111 85),Z2299,Z3787,(R u85 Z1111 85)⟩⟩,⟨⟨Z175,Z1544,(R u120 Z2679 120),(R Z4031 u60 60)⟩,⟨(R u15 Z519 15),Z1818,(R u121 (R u91 Z3038 91) 121),Z4148⟩,⟨Z922,Z2112,Z3525,Z922⟩,⟨(R u120 Z1221 120),Z2362,Z3868,(R u120 Z1221 120)⟩⟩,⟨⟨Z285,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z4070⟩,⟨Z600,(R u101 Z1890 101),(R (R Z3179 u58 58) u64 64),Z600⟩,⟨(R u91 Z971 91),(R (R Z2194 u44 44) u59 59),Z3660,(R u91 Z971 91)⟩,⟨Z1294,Z2399,Z3905,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1393 91),Z2583,Z3948⟩,⟨Z459,Z1750,(R u128 (R u120 Z2887 120) 128),(R Z4098 u60 60)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u101 Z1988 101),(R u128 Z3302 128),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u85 Z1062 85),Z2260,Z3756,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1516,Z2644,Z4000⟩,⟨Z498,Z1785,(R u121 Z2937 121),Z4132⟩,⟨(R u21 (R u1 Z849 1) 21),Z2055,Z3333,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R u101 Z2316 101),Z3816,(R u85 Z1156 85)⟩⟩,⟨⟨Z179,Z1553,Z2683,Z4039⟩,⟨(R u91 Z541 91),Z1851,(R (R Z3102 u92 92) u122 122),(R Z4157 u60 60)⟩,⟨Z929,(R (R Z2141 u44 44) u58 58),Z3564,Z929⟩,⟨(R u120 Z1226 120),Z2373,Z3876,(R u120 Z1226 120)⟩⟩,⟨⟨Z291,(R u37 (R u1 Z1666 1) 37),Z2753,Z4074⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1896 101),(R u128 Z3188 128),(R (R Z614 u80 80) u92 92)⟩,⟨Z985,Z2213,Z3668,Z985⟩,⟨(R (R Z1311 u28 28) u58 58),Z2414,Z3923,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
