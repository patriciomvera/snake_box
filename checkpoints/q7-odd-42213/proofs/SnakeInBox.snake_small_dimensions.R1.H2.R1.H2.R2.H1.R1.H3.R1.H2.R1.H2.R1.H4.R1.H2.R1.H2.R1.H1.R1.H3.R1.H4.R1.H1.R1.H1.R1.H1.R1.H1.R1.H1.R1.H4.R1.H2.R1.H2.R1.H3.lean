import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2755682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (lf 1859747) (lf 1630403) (lf 8634112179769926238370)) (node (node (lf 79790579942186610048679940) (lf 123155772080156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736881380318609442) (lf 1925339) (lf 1639370194860736556)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 117112149942421) (lf 16712130775)) (node (node (lf 51131384602653) (lf 136354877866086) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 954875284410613892) (lf 61029942616135)) (node (node (lf 918828891648401540) (lf 1335363) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 5436465223) (lf 16040911023)) (node (node (lf 7822122132367603810436) (lf 14362894422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 51682885648406) (lf 16980599003)) (node (lf 6375612439) (lf 106115557073053) (lf 139103053717709) (lf 3162407))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 127008023044231) (lf 1908841)) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 14429642887) (lf 117661971955796) (lf 14429642887) (lf 14429642887)) (lf 9002857884217955877012) (lf 123709622509721) (lf 9408965512754617893054)) (node (lf 6510092321) (lf 11732696719620923932718) (lf 8523620447) (lf 3309875))) (node (node (node (lf 11208351879) (lf 125354526933016) (lf 11208351879) (lf 11208351879)) (lf 468400752277356552) (lf 647245) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 15771959336) (lf 46731190509587) (lf 46731190509587)) (lf 26941189333009) (lf 6107619411) (lf 1859795)) (node (node (lf 119307817394325) (lf 139652339056726) (lf 119307817394325) (lf 119307817394325)) (lf 8254890043) (lf 8255168603) (lf 16980385985)) (node (lf 123705863938193) (lf 35738289045536) (lf 53332690051153) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (lf 29139809902597) (lf 5704884293) (lf 468429893160960036)) (node (node (lf 84122371432581) (lf 15771861020) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 6241787981) (lf 16980484301)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 11879653521) (lf 134705007206597) (lf 2089207)) (node (node (lf 103914654638235) (lf 16644923512) (lf 103914654638235) (lf 103914654638235)) (lf 33538661785629) (lf 12839366271999406604316) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 5839118407) (lf 495453140528414790)) (node (node (lf 113261375774854) (lf 14362001443) (lf 113261375774854) (lf 113261375774854)) (lf 11879686285) (lf 6375989319) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 122610110881991) (lf 9372081034554964132026)) (node (lf 6375858199) (lf 139100905971869) (lf 9298167940976811344076) (lf 3326247))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 1035945575395639430) (lf 8121032807)) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 6510223437) (lf 2023669)) (node (node (lf 13745439023113) (lf 14227955796) (lf 13745439023113) (lf 13745439023113)) (lf 16577454231) (lf 136904298930329) (lf 17114833089)) (node (lf 35736342732817) (lf 17114325179) (lf 69825364418639) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 745551) (lf 16712016041)) (node (node (lf 46731190542357) (lf 105565196386356) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 14698586323) (lf 16980582645)) (node (node (lf 7969714099905612644488) (lf 15772418144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4501284810151336230938) (lf 14967087323) (lf 1843393)) (node (lf 123708011454617) (lf 12953575601) (lf 53332622934096) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 6778560517) (lf 130307497435301)) (node (node (lf 756683911430455428) (lf 11274616867) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532067) (lf 7315628109) (lf 1957999)) (node (node (lf 99516071190661) (lf 12885778496) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 9003002018649834406036) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 17047576702) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 139103053766869) (lf 3326229))) (node (node (node (lf 9463472261) (lf 9663963152) (lf 9463472261) (lf 9463472261)) (lf 8412526037914533249156) (lf 5839052807) (lf 128108608413863)) (node (node (lf 2951695233922430500872) (lf 15301640227) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 15906349229) (lf 14966989007) (lf 1958097)) (node (node (lf 5838659603) (lf 1597547) (lf 5838659603) (lf 5838659603)) (lf 32988905898004) (lf 8191327264458147414166) (lf 2089087)) (node (lf 2214830097) (lf 1564735) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 5436399625) (lf 66527500738601)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 14027448465) (lf 2007219)) (node (node (lf 17593863946248) (lf 139652204838996) (lf 17593863946248) (lf 17593863946248)) (lf 135252682358934) (lf 1117015867454570648) (lf 2089185)) (node (lf 53328528744465) (lf 35738356260913) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 2751537159) (lf 10940022812) (lf 2751537159) (lf 2751537159)) (lf 385069) (lf 1695949) (lf 909419)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 8043744303020015894674) (lf 16980549861)) (node (node (lf 972865490711117960) (lf 126459138850916) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819325083) (lf 14967070931) (lf 3195139)) (node (lf 1335331) (lf 12953460897) (lf 53332488618016) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 125908377247941) (lf 9003056068993060733092)) (node (node (lf 86321394720901) (lf 12885426211) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 117108525670533) (lf 139650862661696) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 1761367) (lf 8523833403)) (node (lf 4228128795) (lf 139100906021021) (lf 139103322218709) (lf 3178789))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (lf 56627600613383) (lf 98531217821735768159698950) (lf 9076870068535266394278)) (node (node (lf 7674638256168252850316) (lf 876579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 13893165199) (lf 1071986469257216176)) (node (node (lf 10268893319) (lf 2064451) (lf 10268893319) (lf 10268893319)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 4362346521) (lf 69823350956079) (lf 69825498701911) (lf 3211569))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (lf 26940786647049) (lf 43985163288584) (lf 136904835916005)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 1728595) (lf 2023603)) (node (node (lf 88520954929289) (lf 14362173526) (lf 88520954929289) (lf 88520954929289)) (lf 1531963) (lf 6241869907) (lf 16980582625)) (node (lf 88521223381137) (lf 292768064666468384) (lf 140202699579599) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 385059) (lf 1695939) (lf 1958123)) (node (node (lf 83417800140907063963435012) (lf 12080472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702673) (lf 50583239802948) (lf 16443547829)) (node (node (lf 119859250946194) (lf 16913301604) (lf 119859250946194) (lf 119859250946194)) (lf 9224227824150620029082) (lf 1810525) (lf 3293443)) (node (lf 811043) (lf 581699) (lf 1859683) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (lf 1351717) (lf 1728707) (lf 1876069)) (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 1053962173398220994) (lf 16980484325)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 121510599237829) (lf 2040055)) (node (node (lf 51131384569877) (lf 16913317990) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 53332555767837) (lf 3293449))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 1026932878448541828) (lf 61029808365639)) (node (node (lf 918828892453707908) (lf 1597603) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 6376005711) (lf 17114718415)) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 47834259308566) (lf 16980598971)) (node (lf 6375612431) (lf 139101174472861) (lf 121510330736797) (lf 3211559))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 1035945575865442498) (lf 66527500755045)) (node (node (lf 5570207763) (lf 16644333688) (lf 5570207763) (lf 5570207763)) (lf 3154436111) (lf 1712209) (lf 811059)) (node (node (lf 963853893275631750) (lf 123159530176596) (lf 963853893275631750) (lf 963853893275631750)) (lf 1098981675319459988) (lf 136903762043033) (lf 17114833145)) (node (lf 18143888220177) (lf 12953575611) (lf 69825364451415) (lf 3178813))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 630851) (lf 16712016101)) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622097) (lf 5839151123) (lf 1859763)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 4228341811) (lf 6376087579) (lf 2040033)) (node (lf 123708011454621) (lf 35738154827808) (lf 53332690051105) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3309923) (lf 286739) (lf 286739)) (lf 55528894308389) (lf 6778626117) (lf 486445941139210276)) (node (node (lf 92918464454789) (lf 136349911810076) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 7315529805) (lf 16980484269)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 121510330671253) (lf 16577781975)) (node (node (lf 103914386186381) (lf 2064491) (lf 103914386186381) (lf 103914386186381)) (lf 11658630518499585720348) (lf 12839352759550854397980) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3309947) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 6912860231) (lf 495453140528414758)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 7449731143) (lf 9372022478413690945710)) (node (node (lf 1677910023) (lf 15435874371) (lf 1677910023) (lf 1677910023)) (lf 32988906012708) (lf 135804653084887) (lf 16980598973)) (node (lf 423372451980984334) (lf 139100905906333) (lf 8265136760400524181660) (lf 3162411))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 11745419399) (lf 5436399685) (lf 66527500754985)) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 6510223377) (lf 2056437)) (node (node (lf 144128933447761928) (lf 15772319828) (lf 144128933447761928) (lf 144128933447761928)) (lf 16577257623) (lf 1117015867454570708) (lf 2089209)) (node (lf 53328528777233) (lf 17114325167) (lf 6376054863) (lf 3309885))) (node (node (node (lf 1122313) (lf 16912678936) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 876623) (lf 1117020816129425576)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 14295916691) (lf 16712114405)) (node (node (lf 972865490711134356) (lf 136354475212896) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819341499) (lf 14832853203) (lf 1144052860462039232)) (node (lf 123708011454609) (lf 12953575585) (lf 436900847076114464) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 55531042086981) (lf 9003074085041039229124)) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (lf 1925307) (lf 14027432133) (lf 69826438291535)) (node (node (lf 117108257235077) (lf 15772155968) (lf 117108257235077) (lf 117108257235077)) (lf 11289668610479358230546) (lf 9002984002601856041108) (lf 1121531563521933528)) (node (node (lf 8117288054694580748428) (lf 16913465464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 6912794631) (lf 127008828350631)) (node (node (lf 6493974569610265067656) (lf 15302156388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 14027448463) (lf 1958065)) (node (node (lf 5838659591) (lf 1925315) (lf 5838659591) (lf 5838659591)) (lf 103915996995749) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 4362346525) (lf 4362592315) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 5436383241) (lf 7047258153)) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 123709085556881) (lf 2056439)) (node (node (lf 17593863929864) (lf 123159664394326) (lf 17593863929864) (lf 17593863929864)) (lf 135251876954262) (lf 1117015867454554264) (lf 2089153)) (node (lf 53330676293657) (lf 35738356260897) (lf 123710025162959) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 368675) (lf 1679555) (lf 876643)) (node (node (lf 46731190509573) (lf 123157382692916) (lf 46731190509573) (lf 46731190509573)) (lf 97318524493969) (lf 1744981) (lf 16980549845)) (node (node (lf 10404369013426366930962) (lf 15301697636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845889723) (lf 16846151899) (lf 3227907)) (node (lf 303139) (lf 869299194305052832) (lf 15101305049) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 117111747289221) (lf 9003074083391570215076)) (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 13758931085) (lf 13503584176538449985582)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (lf 1532083) (lf 47834326425623) (lf 8255135803)) (node (lf 6375612443) (lf 106115557138605) (lf 123709890928797) (lf 3260709))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 10846892702916925472774) (lf 127008023109831) (lf 9076843046387410583718)) (node (node (lf 7674638256168252850312) (lf 1925155) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 16040845519) (lf 1007715)) (node (node (lf 118207768879239) (lf 2064579) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574692) (lf 123709622509781) (lf 17114816751)) (node (lf 6509830169) (lf 8523358271) (lf 6510338135) (lf 3326257))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 468400752277372964) (lf 57179302821896) (lf 128108608659625)) (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715618958) (lf 5839167571) (lf 2056419)) (node (node (lf 119307817394327) (lf 15772336214) (lf 119307817394327) (lf 119307817394327)) (lf 4228358203) (lf 8255152219) (lf 16980582593)) (node (lf 106113677893785) (lf 35738289143856) (lf 1008928926708973774) (lf 3211591))) (node (node (node (lf 1677860873) (lf 13087506460) (lf 1677860873) (lf 1677860873)) (lf 483375) (lf 1794255) (lf 1925347)) (node (node (lf 83418980732527781374738436) (lf 15772057652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 50583239802900) (lf 16443416757)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 53332555817045) (lf 3326211)) (node (lf 1351843) (lf 680003) (lf 6913040483) (lf 3178845))))) (node (node (node (node (node (lf 548869) (lf 3342685) (lf 548869) (lf 548869)) (lf 29140078370853) (lf 1859779) (lf 486445941139456068)) (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 1679437) (lf 15906676941)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 121510599237781) (lf 17114783975)) (node (node (lf 3394471143134332141580) (lf 139653412798566) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 35738221977629) (lf 53332555702301) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 1026937276495052932) (lf 56631493189671)) (node (node (lf 9961593105863934074886) (lf 14227767331) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 7449747535) (lf 17114718383)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 51682885550102) (lf 17114816699)) (node (lf 6375858209) (lf 103915996946589) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766215) (lf 963883583311200390) (lf 7047274597)) (node (node (lf 3422740499) (lf 2064419) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 6510223439) (lf 679987)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 12819259559) (lf 123709622493337) (lf 2089213)) (node (lf 35736342732825) (lf 12953575599) (lf 6376087639) (lf 3195197))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 876621) (lf 15638241449)) (node (node (lf 15944596496389) (lf 16912810024) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 102157552558725185994768402) (lf 1728691)) (node (node (lf 119307817394313) (lf 126458870415456) (lf 119307817394313) (lf 119307817394313)) (lf 8254906427) (lf 8255135771) (lf 2040001)) (node (lf 106113677861009) (lf 106115691421857) (lf 53332689952801) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 6778691653) (lf 125909316706469)) (node (node (lf 92919001325701) (lf 16912711708) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 6241755205) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 9003002018649834406084) (lf 2023655)) (node (node (lf 121508719763613) (lf 2064619) (lf 121508719763613) (lf 121508719763613)) (lf 11658630518499585654812) (lf 123709890978005) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3342715) (lf 4630683653) (lf 4630683653)) (lf 8412526040113757855906) (lf 5302181895) (lf 468430992672604198)) (node (node (lf 44533509398543) (lf 15033172003) (lf 44533509398543) (lf 44533509398543)) (lf 11611185293) (lf 7449862223) (lf 1958125)) (node (node (lf 5838675991) (lf 876611) (lf 5838675991) (lf 5838675991)) (lf 32988906012692) (lf 119311441649815) (lf 16980353213)) (node (lf 1318945) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 3195179))) (node (node (node (lf 4764803079) (lf 10200834072) (lf 4764803079) (lf 4764803079)) (lf 15503581351) (lf 4765294601) (lf 7047274537)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 11879702671) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 17593863946260) (lf 136353669906516) (lf 17593863946260) (lf 17593863946260)) (lf 104465551376534) (lf 1008925627905638552) (lf 17114800353)) (node (lf 53330676293661) (lf 1144019871287689390) (lf 8523604055) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 139648178307096) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957384) (lf 876635) (lf 1925227)) (node (node (lf 46730922074117) (lf 13087703092) (lf 46730922074117) (lf 46730922074117)) (lf 11215841098488869093392) (lf 14698602707) (lf 16712114389)) (node (node (lf 972861642219094152) (lf 16913268832) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685107355) (lf 16846135515) (lf 3162371)) (node (lf 1008911880453062808) (lf 12953559217) (lf 53332622934048) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 55531042021381) (lf 9003074085041039229092)) (node (node (lf 9887797121270329483268) (lf 12080021539) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 14832771277) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 1482931) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14966972615) (lf 1908945)) (node (node (lf 10268893331) (lf 16643981379) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 6509830173) (lf 69823350956091) (lf 6510338139) (lf 3326251))) (node (node (node (lf 2582715319200744800263) (lf 105563317338136) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26940786663461) (lf 7047094281) (lf 8121032745)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226767) (lf 14027432081) (lf 2023651)) (node (node (lf 88520954929301) (lf 125358687682646) (lf 88520954929301) (lf 88520954929301)) (lf 135252682260630) (lf 1794139) (lf 17114603713)) (node (lf 53330676293649) (lf 35738356162593) (lf 140202833862871) (lf 3227973))) (node (node (node (lf 1677795333) (lf 98966515908636) (lf 1677795333) (lf 1677795333)) (lf 483373) (lf 1794253) (lf 1007723)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 51132995624981) (lf 16980549813)) (node (node (lf 102814874558611) (lf 15772450916) (lf 102814874558611) (lf 102814874558611)) (lf 12550824091) (lf 14967070875) (lf 3252619)) (node (lf 319523) (lf 1597507) (lf 15101304993) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 125907840311429) (lf 9003074085041038983332)) (node (node (lf 112710479126669) (lf 548899) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 15906480269) (lf 17114718439)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (lf 1466515) (lf 52232641372183) (lf 13946306040904549089338)) (node (lf 2214780943) (lf 106115557138589) (lf 123709890863261) (lf 3309861))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 10847144907794593103878) (lf 118211393151111) (lf 9076870068535266164902)) (node (node (lf 7674638256168252833928) (lf 1335403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 14966972559) (lf 1007699)) (node (node (lf 14429659287) (lf 17046683715) (lf 14429659287) (lf 14429659287)) (lf 1098981675319574676) (lf 136903762043093) (lf 17114783983)) (node (lf 4362346513) (lf 8523341883) (lf 69825498701903) (lf 3227955))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 468396903785332744) (lf 57179973926920) (lf 16712016103)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 6107603027) (lf 2056403)) (node (node (lf 119307280507017) (lf 136353804124246) (lf 119307280507017) (lf 119307280507017)) (lf 4094124083) (lf 6241869851) (lf 2072801)) (node (lf 123705863938201) (lf 35738289143840) (lf 1144037465621479630) (lf 3227975))) (node (node (node (lf 2751602697) (lf 116558702215196) (lf 2751602697) (lf 2751602697)) (lf 483363) (lf 1925327) (lf 2056427)) (node (node (lf 83418980840616371454885892) (lf 136351522422836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 46734747664404) (lf 17114800375)) (node (node (lf 33537319477269) (lf 15435915366) (lf 33537319477269) (lf 33537319477269)) (lf 35738222026805) (lf 53332555816989) (lf 3350935)) (node (lf 1368227) (lf 811075) (lf 106993846205060452603936802) (lf 3195229))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 55528357437477) (lf 1613893) (lf 486445941139456036)) (node (node (lf 92919001325703) (lf 10469859356) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 5436448837) (lf 15906676909)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 12953460905) (lf 119311307415701) (lf 17114783959)) (node (node (lf 3394471143134332092428) (lf 16643981419) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 35738221912093) (lf 51132995575837) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 1630279) (lf 61029808136231)) (node (node (lf 113811198713999) (lf 14228414548) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 5436465167) (lf 16040714415)) (node (node (lf 1677910035) (lf 15301640259) (lf 1677910035) (lf 1677910035)) (lf 29140480991253) (lf 119311441748167) (lf 16846119099)) (node (lf 4228079639) (lf 139100905971885) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 1105927) (lf 16912613392) (lf 1105927) (lf 1105927)) (lf 15503532199) (lf 1035941177349128326) (lf 57731273498665)) (node (node (lf 10134659219) (lf 2064547) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 12819161239) (lf 136903762026649) (lf 17114833121)) (node (lf 53328528777241) (lf 17114341567) (lf 8523604059) (lf 3244349))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 647235) (lf 136904835899561)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 26941055115281) (lf 14430150867) (lf 9224480056518695862450)) (node (node (lf 720660063086346376) (lf 15033262176) (lf 720660063086346376) (lf 720660063086346376)) (lf 8254873627) (lf 4501428942933745877018) (lf 16711950529)) (node (lf 123705863905425) (lf 12953575613) (lf 53332555735073) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 5704818693) (lf 128108474179749)) (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 7315497029) (lf 139104127590573)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 8117540287063797563540) (lf 2023639)) (node (node (lf 103914386137229) (lf 17046683755) (lf 103914386137229) (lf 103914386137229)) (lf 11658617006051033448476) (lf 123709890977949) (lf 3277077))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 6912925767) (lf 495453140528185382)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 15906218149) (lf 14027448519) (lf 16040960177)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 29140413874196) (lf 9076798002144061571270) (lf 9335178535360133824700)) (node (lf 2214830105) (lf 9298023808194401632412) (lf 1826911) (lf 3244331))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 15503515783) (lf 7047094343) (lf 8121032805)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 123709085573265) (lf 2007251)) (node (node (lf 13745371906056) (lf 16913170516) (lf 13745371906056) (lf 13745371906056)) (lf 135252682358950) (lf 1117012018962530456) (lf 17114800321)) (node (lf 35736342700049) (lf 1581121) (lf 8523604047) (lf 3244351))) (node (node (node (lf 1677795335) (lf 10469269532) (lf 1677795335) (lf 1677795335)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 893035)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 11215908654132681342992) (lf 14430134419) (lf 16712114357)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 16845873339) (lf 14832853147) (lf 3187075)) (node (lf 1008911880453062800) (lf 12953559201) (lf 53332622835744) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 8707908163813707907236)) (node (node (lf 9887797121271134789636) (lf 12080930868) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 14832738501) (lf 69826438094895)) (node (node (lf 99516339626117) (lf 16913006656) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 9003002018649834291348) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 17047715966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 123709890928845) (lf 3244321))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 56630687883271) (lf 9076870068535266394310)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 16040714439) (lf 1908913)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 134702322458773) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 2214797329) (lf 4362592303) (lf 53332690001999) (lf 3178801))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (lf 26940786663433) (lf 57179973926980) (lf 15638257893)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 15101206673) (lf 2023635)) (node (node (lf 84122774184073) (lf 126458199326806) (lf 84122774184073) (lf 84122774184073)) (lf 1107989973884518550) (lf 6376104027) (lf 2072825)) (node (lf 87046201075363972785569808) (lf 35738221944865) (lf 140202699612375) (lf 3293509))) (node (node (node (lf 2751537157) (lf 105563585773596) (lf 2751537157) (lf 2751537157)) (lf 876589) (lf 1925325) (lf 1941739)) (node (node (lf 46732801122309) (lf 126455917625396) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 51132995510293) (lf 16443547861)) (node (node (lf 119859250954395) (lf 136354743648356) (lf 119859250954395) (lf 119859250954395)) (lf 16845856923) (lf 16846119067) (lf 3260675)) (node (lf 417827) (lf 565315) (lf 8302034753247350751392) (lf 3162451)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 125908377182341) (lf 1892455)) (node (node (lf 95118293049477) (lf 1597475) (lf 95118293049477) (lf 95118293049477)) (lf 4094009381) (lf 1695823) (lf 16040911055)) (node (node (lf 6641530511650192507012) (lf 14362001475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 51682885648454) (lf 17114833147)) (node (lf 4228128791) (lf 139101174472885) (lf 139103322218653) (lf 3326245))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 11745435815) (lf 127007486173319) (lf 9076870067985174806694)) (node (node (lf 1204243) (lf 1925283) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 16040714383) (lf 1007667)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 1098977826827436180) (lf 119311441764505) (lf 17114587327)) (node (lf 6509830161) (lf 8523341871) (lf 6510338127) (lf 3277107))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 468400752277372936) (lf 57179973910536) (lf 15638257833)) (node (node (lf 29139004465171) (lf 11275165736) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622121) (lf 5704933395) (lf 2056371)) (node (node (lf 88520954912905) (lf 16913186902) (lf 88520954912905) (lf 88520954912905)) (lf 4094124059) (lf 6376087635) (lf 2072769)) (node (lf 106113677893777) (lf 292768064666468384) (lf 1843297) (lf 3342663))) (node (node (node (lf 2751668233) (lf 117658213859356) (lf 2751668233) (lf 2751668233)) (lf 876603) (lf 1794243) (lf 1941613)) (node (node (lf 86321931657363) (lf 16912908340) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 50583239688212) (lf 16712130791)) (node (node (lf 51129505521685) (lf 15772467302) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026781) (lf 51133398294557) (lf 3178761)) (node (lf 1466531) (lf 1614019) (lf 15504023779) (lf 3244381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a38ec6750e39 0x1b641aa4999885e 0x1b441a1434d869a 0x8941d283398672) (w 0xc541a84225822e 0x45c10f83388687 0x266e26d852086ab 0x267615582ad0321)) (q (w 0x2824cfc6bd0e6d 0x16ec29240a18936 0x268e077832c9343 0x116a4d2c39d0679) (w 0x18724d3c42f0c9a 0x18e230bc6170d9a 0x5e230ec6d90dc6 0x26a60c9819706da))) (q (q (w 0x143a4d5c6c50a41 0x1442287c5170d9e 0x136c27d45178dba 0x26be3838532935b) (w 0x26c608081110041 0x14c629886d70a6d 0x23d229bc12d1341 0x264a4d9c8ff0d06)) (q (w 0x18a24dac6ef0dea 0x45428849b78bf6 0x26ee41487e29373 0x184a4dec6c10c11) (w 0x1af439949bf8d06 0x26e24e1c51f1383 0x25d414a49b98df6 0x27160fd82190442)))) (q (q (q (w 0xa524e3c64312c5 0x45443e49c98432 0x1b6419e49cb90ea 0xbee17d8294939b) (w 0x235646a81151199 0x273e37786e911fd 0x25324e8c7030e25 0x18224e9c8fd022a)) (q (w 0x1bcc4a649d58d76 0x1bcc47749d78dd2 0x240408a895093b3 0x276637a89d893b7) (w 0x11bc3d988070fd1 0x1a9414a49dd8502 0x9141a949df8cf2 0x278e18c833c93c3))) (q (q (w 0x86419c49e58212 0x27a61d8835093cf 0x1ed6140877d0f69 0x27ae38986cf0a69) (w 0xd424f6c4e70a21 0x9141a649ef8e12 0x27ce18e835093e3 0x23ba4fac6c30c11)) (q (w 0x272e4e5810d021e 0x14424fbc6d106a5 0xcf24fcc5a50de6 0x27f637d89fb862a) (w 0x824ffc2a50529 0x17ba49bc8c3126e 0x1c3431e4a018b72 0xcf2502c2471407))))) (q (q (q (q (w 0x46c3798a078752 0x282e11f834c9413 0xa52506c30d065d 0x76c4854a0f8792) (w 0x7f41354a1183ba 0x136c27e4a1383f6 0x285e38b8736942b 0x286636b86e506a5)) (q (w 0xd4a50dc70906a5 0x1b1427e4a1d861a 0x1ece3d98280943f 0x1482510c4b70d55) (w 0x1c3c1a94a23933e 0x289e0fe81ff144b 0x281e18a86f5140d 0x24fc09c81350041))) (q (q (w 0x28ae33f86b89453 0x5c2516c0d702d9 0x1c9c3734a2f8216 0x28ce362832c9463) (w 0x17b251ac5bb0a3d 0x26ec40d4a378382 0xf824ddc69908de 0x28ee0e08a398776)) (q (w 0x1ebc51ec8250ee5 0xe9c14a4a3f801a 0x28f43f24a41872e 0x1ca251ec46f001a) (w 0xc74373835106e6 0x29163ab886a9487 0xcfa4e4c9c9067d 0x16e428f4a47862a)))) (q (q (q (w 0x292e20684f89493 0x1852526c4db1491 0x27405a468d8d1a 0xe641d58294949f) (w 0x294610586088733 0x1dea529c5c10bdd 0xc6406a477b8efa 0x13e436086048efb)) (q (w 0x295e18d86e694ab 0x296e2768a598e4e 0xa524f1c10513c5 0x45c5034a5d8636) (w 0x160c07a84fa94bf 0x298e101832e94c3 0x299610586530c11 0x17b2533c4cb0bdd))) (q (q (w 0x1a143094a6983a6 0x29b6392829494d7 0x6ec537c12d02a1 0x1fc5374a7180fe) (w 0x29ce16e83e294df 0x97253ac12502a1 0x82c03f8a778ca6 0x1dd43b9800c94f3)) (q (w 0x1dd636284fa8ee7 0x13fa53dc6eb0c25 0x1dd41974a7d881a 0x1fc0dd81528eeb) (w 0x2a06329845a94ff 0x116a541c5c10bd9 0x1fc3298a85881a 0x28c62768a30950f)))))) (q (q (q (q (q (w 0x1a1c34282950906 0x1fc5404a898cee 0x2a2e20688f49503 0x1ae2546c7b51045) (w 0x29741a84a8f8986 0x2a22548c1fd049a 0x7f41268a91068a 0x290a544c6770d0e)) (q (w 0x84210847508ee 0x2a2453d86150086 0x29ee02184249487 0x1b9a544c3150675) (w 0x90c14a4a9386e6 0x2a5e3b288e8952b 0xa0254cc3050179 0x89c5444a3f947e))) (q (q (w 0x2a763a589189537 0x18123d7c7af0501 0x1fc22d4a9f8d76 0x1f963f2846e9543) (w 0xa52551c3910529 0x21dc1cac3a5072a 0xdbc4e44aa59226 0x265a4e4c67d0dbe)) (q (w 0x2aa63a58aa78eae 0x1852555c06b02a5 0x287c1974aad8d06 0x2ac601f833c955f) (w 0xcba559c2ab0679 0x26c15a4ab581de 0x2ae604c8196956f 0x21da55dc68f0c29)))) (q (q (q (w 0x1cda55ec1d3038e 0x160427c4abf8d7e 0x1dbc3b6800c9583 0x1dbe07781528edb) (w 0x290a561c07f139e 0x25e2521c1fd0dfe 0x14b42938a43150e 0x91c4728ac30e26)) (q (w 0x1bfc213840103a6 0x13cc319863100ce 0x149e55487310876 0x149c521c765122d) (w 0x273c10589788a4f 0x1d5c2934a878dd6 0x160c27d4527948a 0x34c3734ac3911a))) (q (q (w 0x2b1e2c189ac958b 0x14da564c12d0299 0x257c5228acb884e 0x17b2293c527159b) (w 0x6ec5644acf8b06 0x2b4e092852495a3 0x2ad2536c67d14d9 0x149a56ac1f303ee)) (q (w 0xed454645278eae 0x1ccc39b82c70d32 0x29de1058a76951b 0x54256bc41f0c31) (w 0x16e42f64ad980fe 0x2b76075815295b7 0x149c56fc757129d 0x2b8620084448a4f))))) (q (q (q (q (w 0xd42571c09b0171 0xc0c05c4ae5861a 0x2ba629e871295cf 0x2b32575c41f0a1d) (w 0x18c437f8ae90eae 0x239a293c5270dda 0x1b9a566c8d70b72 0x1c4a576c4eb063a)) (q (w 0x149c31886ff0a8e 0x1d5c47f4aef939e 0x2bce0d685ee95e3 0xd0c373813509e1) (w 0xaac14a836b06de 0xc541268a47067a 0x11f423d8af11362 0x7f43898543088a))) (q (q (w 0x18c403384010dfe 0x2bbc4e785270c66 0x26c607a8ac6888b 0x115a563c5831119) (w 0x2232577c653081a 0x35c07a816b03b2 0x2bbc2658847155e 0x23944bc8a87081a)) (q (w 0x1c4c37486eb129e 0x109c37f8543027a 0x149c12384450c62 0x109c5268aa8888b) (w 0x22405a4a8792be 0x11162228a8695df 0x1112543c1750799 0x1c4a222cadf0eae)))) (q (q (q (w 0x1c4a57ac5470dda 0x2bd42224af78a86 0x111629386310dfe 0xcb2293c5a50a21) (w 0x35c27d4af981ea 0x2bf60da85ec95f7 0x14ca57fc1ad0bd9 0xdd43734b0189ce)) (q (w 0x1ac0b3437586ee 0x2c0e2dd8a3686ef 0x2bba582c2d10165 0xdb41d64b078132) (w 0x2c2e09285229613 0x1c4a586c2eb07c5 0x170451b4b0f8dde 0x2a8e1cd8aa29623))) (q (q (w 0x17b2589c2ab075d 0x126430a4b158b76 0x101c2874b178c32 0x11143b1896e9633) (w 0x2c7627385129637 0x1cda58dc74b1635 0x181a58fc5cd0776 0x2c8e1978b218d86)) (q (w 0x2a2574c6ed15d1 0x10ec2a64b2585a2 0x7400c8142964f 0x10bc2e685249653) (w 0x148c36086289657 0x2cbe0638120965b 0x2cc614182870799 0x2cce008800f0285))))))) (q (q (q (q (q (q (w 0xeba59ac6d1069d 0x174c2974b3786d6 0x2ac65588a889673 0x14ec58e4b3b862a) (w 0x13b42e8852e967b 0x4fc2778534967f 0x26f427e4b418e1e 0x4fc49b4b43881a)) (q (w 0x2d1e20c850c968b 0x2d261cf898d1545 0xe4e1c983a10529 0x2d2e032806706a5) (w 0x27725a6c2ad032d 0x18b25a7c6930d2a 0x17fc31c4b518d82 0xd44167825096a7))) (q (q (w 0x5ba5aac6e51432 0xd419f4b5780b6 0x289a5acc11102e2 0x4e41284b5b827a) (w 0xd3c1a881fd0592 0x1a44213863e96bb 0x257c2e6899696bf 0x14d4318835296c3)) (q (w 0x8d4092835296c7 0x5bc019816a96cb 0x2da6375871296cf 0xcfc19e836b1625) (w 0x2dae126834e9627 0xd3a5b6c42f0a49 0x2c025b7c709078e 0x101c3044b718a76)))) (q (q (q (w 0x2dd6348863696e7 0x148a5bbc54102dd 0xb2c4ff4b79885e 0x2dee08a851293ff) (w 0xcea5bec5cd1335 0xcfa5bfc6cd0dc6 0x2dea5c0c6cd0dc6 0x28a5c1c6fb09ce)) (q (w 0x1dec0064b85893a 0x2e1e38286388ef7 0x18ea5c4c5d50a61 0x2e2e2ff86570e16) (w 0x256a5c6c07d08bd 0x2e3e092813d16fa 0xf325c8c24f06a5 0xf2c5074b9386d6))) (q (q (w 0x2e5614683ae941f 0x2e5e37c8229067d 0xd4a169c2d3069d 0x2e6618a8343059e) (w 0x2e6e3698723052a 0x2daa5cec5fb0c55 0x1c341a14b6b8e1a 0xd0c5cc8b92973f)) (q (w 0x2ace559833e9743 0xd325d1c5d5135d 0x1d7448b4ba58762 0x2ea62fa8170974f) (w 0xd0a5d5c3b1069d 0x17ec3164bad941e 0xcf25d8c42f175f 0x2eb25d9c3151742))))) (q (q (q (q (w 0x1c241a14bad8e12 0x3343734bb5878e 0x2ee6031834e976f 0x2dd25ddc5990a21) (w 0x17fc31b4b75884e 0x2efe01b8512977b 0x25e25e0c6db0c35 0xab41174bc3881a)) (q (w 0xf40504bc58076 0x2c960308b248143 0x1ca25e2c1fb1789 0x19e435547298cfa) (w 0x110e20084428d57 0x1802223c401088d 0x100c2784601880a 0x10861ff842089e3))) (q (q (w 0x1092211c3ff0845 0x7f4128442587fe 0x1126200844884a3 0x8aa117c1fb045d) (w 0x7ec118422b83f6 0x8ce0fd82328463 0x2882116c1fb0459 0x1bbc5444a218cf2)) (q (w 0x2f263818342978f 0x291a53dc3ff14f5 0x1c045744a478dde 0x2e0e29f8b8295d3) (w 0x26924ffc1fb13fd 0x19bc34049a5821a 0x8ee0fa823a8d03 0xc4a11ec1f50479)))) (q (q (q (w 0xfec272431383ee 0x105e1fb841689cb 0x84a21cc3f90871 0x19c434d421383e6) (w 0x1a6633886988d37 0x8522fec6730bf9 0x7cc10b421583e6 0x28a64658a28842f)) (q (w 0x2a92346c6f10d19 0x1bc455d4aa59136 0x2c1e0ec8b069577 0x2dea56bc6f715ad) (w 0x19145d84b7b8df6 0x2f2e0968b2a9763 0x2a4259ac6c91669 0x1b2c4e44a918e1a))) (q (q (w 0x2d5636b8b549393 0x325a7c671169d 0x1dc400647798ef2 0x363bb800c8ee3) (w 0xa023bbc7ab0501 0x1ec414047ab8f5a 0x1eb63de83128503 0xc4a3d8c7bf0625)) (q (w 0x1f8423743138f82 0x1efe3f1846e8f7b 0x11ba3e0c7e708dd 0x1fac23747e18fd2) (w 0x1f8e3fc84e488df 0x17f2272c7f709c9 0x202c2fe47e7901a 0x17f640485fc8fd3)))))) (q (q (q (q (q (w 0x1c723f5c82d0e39 0x209c3d0471d9056 0x1fde41388188f43 0x1ef23bbc8270eed) (w 0x209c27247bd904e 0x17f641385fc89cb 0x1ff23e2c8290f89 0x20a440847f99052)) (q (w 0x1dc641487708ffb 0x1efa3d5c8290f55 0x20943c647bf9052 0x1e9641287a48f1b) (w 0x1f723eac8250fa9 0x20943d647dd904a 0x1e6e40f879a8f5b 0xa02006c81f0019))) (q (q (w 0x207c3e04281903e 0x1e0e40387828f83 0x1f5a3c4c8070f11 0x201c3f947d7900e) (w 0x200e40388028fe7 0x1f823bcc8070ef1 0x1f443cf47e1900e 0x1ea63e887a88f3f)) (q (w 0x1f323c8c7d10f21 0x1f443dd47cd8fa2 0x1f4649980208f77 0x8223cc4790041) (w 0xffc01044038806 0x201e44f802087ff 0x82404c9310041 0x100401043f587ea)))) (q (q (q (w 0x101620280208803 0x82239c4730041 0x234c010447f88fe 0x203649480209017) (w 0x82408c91d0041 0x24ec0104819920a 0x209649f8020903f 0x82413c9210041)) (q (w 0x2494010482990b2 0x20b647680209057 0x8241dc83b0041 0x7c241402190f6) (w 0x21664518482803f 0x120a00ac0150905 0x22fc42c401b8036 0x1f4645f87d08907))) (q (q (w 0x201a300c2010c01 0x22f4404480783e2 0xfd645083f49013 0x2cea202c2010809) (w 0x7e43f348598dde 0x1fa60fc87e88fcf 0x202a2fec1f90bf9 0x22cc406480b9126)) (q (w 0x20464538810901b 0x207a40cc89b1031 0x232c412481f918e 0x209e4558826904b) (w 0x20aa414c84f1051 0x225c416482b915e 0x20ce419883a905b 0xd32010c8710041))))) (q (q (q (q (w 0x704529483b9522 0x227e361832e90f7 0x2062451c20b1645 0x182a453c139026a) (w 0x27d419548bd8416 0xe1444648bf8416 0xc441878a3e91a7 0xcc4196820911db)) (q (w 0x247601a822e920b 0x24da490c33f1566 0x262400a801b003e 0x4e409a83fe924b) (w 0x4e409a89369253 0x24ce386863a9263 0x2c4c1a7493b848e 0xc5c34383ae927f))) (q (q (w 0x2e0419c833f0c2a 0x2a4633282210df2 0x1c9455983af0679 0xc6419f47258dbe) (w 0x283c4f74b238442 0x2f361dd83dc9677 0x13f25e7c38507c5 0x4e44f74bd181ea)) (q (w 0x2f561c28bcc97a7 0x19bc14e848f13b9 0x23da5ebc6070c12 0x10c43b94bd9885e) (w 0x2f6e290852509c6 0xcfa5eec40d12f5 0x2f8618a8bdf843e 0x193c4bd4be38dea)))) (q (q (q (w 0x2f9e327894497cb 0x100a392c6cb0e49 0xffa5f4ca19048a 0x2fae28789b909d6) (w 0x25e25f6c64f11e9 0x4d44054bef8c9e 0x91c31c480b8272 0x19942ff869d17e3)) (q (w 0x101c28a4bf38e12 0x2fde1bd83e297eb 0x2fe616582d50165 0xce45fdcbc5032d) (w 0x137c26e8a3c97fb 0x300607484fe97ff 0x1b0419c82030c11 0x300e27f84f901ae))) (q (q (w 0x28fa602ca1f0659 0xa5251fc2370472 0x285a180c30105ee 0x3940a94a178b66) (w 0x30262da85ec980f 0x302e0fa81f304b5 0x13f2606c57b08dd 0x15ec27c4c0f81ae)) (q (w 0x304e2d985ec9823 0x2d940a64c158af6 0x15ec6044c1784b6 0x3066093814c9813) (w 0x15e42f64c1b81ba 0x35c1018340983b 0x1f22610c315183f 0x1e3a611c38f0502)))))))) (q (q (q (q (q (q (q (w 0x15f46094c25801a 0x309e24d80a29827 0xcf410180d7182d 0x305e38783151512) (w 0xfd2614c0430845 0x1442615c109023a 0x30b637a85a50236 0x2062617c0d90ef1)) (q (w 0x30c600a801b003e 0x30ce03f840d08bd 0x264400a801b1049 0x30de1de8736986b) (w 0x30e6036812b02a1 0x7cc0fc86071161 0x30f60a088249877 0x30fe24d803d0845))) (q (q (w 0x1bec08d81970a2a 0x2d160a08b449883 0x310e15d82bf0e69 0x31161fd83f709f1) (w 0x311e15d82bf0e71 0x4ac51e4c4985de 0x313606b81529897 0x972627c3150681)) (q (w 0x31460368151009e 0x1ee2629cbb5132d 0x122c17786810ffa 0x203c3404c55853a) (w 0xa742458c578f7a 0x2f7427c4c598cde 0x316426e8a4a98b7 0x17c42f684a3188a)))) (q (q (q (w 0x31762068a5498b3 0x315a62cc1bb18b2 0x317e14e8c578cde 0x318617787770f6d) (w 0x1fb2631c02d0c15 0xa7434047ed8f7a 0x54c06b89fa98cb 0x31a6016815298cf)) (q (w 0x35c635c07f02a5 0xe7c37a89fb18db 0xfe41fb8a8098df 0x31ce339860698e3) (w 0x31c414e85b518ad 0x31de3a2891898eb 0x182c33984111479 0xdec62782030c0e))) (q (q (w 0x1bd40d4812b07ba 0xd8c3d687ae98f3 0x31dc2da8c788f5b 0x35c0608c751876) (w 0x1324638815302a2 0x31bc2e084a300fe 0x31be0dd85f10bda 0x207a63ac6990e69)) (q (w 0x312a63bc141027e 0x109c54084110b6a 0x54406081250a72 0x128c03f84c902a6) (w 0x139c49c88c51316 0x17042d789970e0e 0x17c42f68c6f129e 0x97262ccc590376))))) (q (q (q (q (w 0x7cc12e4c6f841a 0x31f603f8c7b83ea 0x17b2612cc2501f9 0x1443164c7f8376) (w 0xafc15c8b9c9903 0x1cc07681529907 0x321e2fd8606990b 0x289c644cb490671)) (q (w 0x12a42568628944f 0x31a60398c689917 0x54c0a880c10ef5 0x2232646c259041a) (w 0x27ea647c39f073a 0x3202648c6f5073e 0x122c6324c81809e 0x9e462a8c3a9927))) (q (q (w 0x32562fd860484f3 0x8f464bc07f04b9 0x318e1068c629933 0x244c37a8a410681) (w 0xc5451389171136 0x326e26287e4944f 0x327637a839f1511 0x323264fc98b1222)) (q (w 0x35c5134c8d9872 0x289e0a88153024a 0x315a650cc9d18a5 0x2f5c30382750922) (w 0x1234248860a84eb 0x37406c858a97af 0x1f943e087731002 0x24e43af89029947)))) (q (q (q (w 0x156406184e4994b 0x17ec34c40c389ea 0x1ccc3d684a50d8e 0x3043fb80c30e6e) (w 0x5440a987b70e32 0x96464f82ef18c2 0x311c19082030532 0x208c3d48c988187)) (q (w 0x1aec39984a50d32 0x30c6288c870c0e 0x17bc6238c5504f2 0x1c3c5cc8a268187) (w 0x9e603c8151024a 0x285c39b86bb04e9 0x97411a83570762 0x31ec09282790406))) (q (q (w 0x30c03c84c702a2 0x170462381bb0bde 0x329462c870f062a 0x9d62488c5e8187) (w 0x1efc1da881b18e9 0x321c35d867313ba 0x205a13ccbd70c0e 0x131e3378c650f6a)) (q (w 0x139633a86710e65 0x3f62bd857d01f9 0x27723fbc6bb0e65 0xa043c780fd098a) (w 0x313c1bd83dd076a 0x5440a980d70182 0x80c0f98259041a 0x122417282df0642)))))) (q (q (q (q (q (w 0x289e27281d30bde 0x131c13a83b5142d 0x321c35d8a8c98ab 0x31562728c550c0e) (w 0xed435d84c70c0d 0x315425287390e66 0x289c63e8c558912 0x316437a85c10bde)) (q (w 0x30c17282df03a6 0x328c028845c98eb 0x3264246845e9933 0x964106815102a6) (w 0x155c2de827504f2 0xb9416f81d30bc2 0x1cda13cc8c51316 0x1fda64cc3b50e32))) (q (q (w 0x131c4ee8605094a 0x253c60a84f71932 0x96451381530df6 0x9e42f7848918aa) (w 0x316463a898b118a 0x30c17282df03a6 0x131c2e08c9884f3 0xfdc1fe84630c0a)) (q (w 0xb7c1728279113a 0x1d7c48c40c38186 0x4ac61242798e8a 0x1fde06085810b0a) (w 0x155c13a8c631895 0x1d4c4cb4a278182 0x315613c89171897 0x181263acc8f0671)))) (q (q (q (w 0x1bec4a74c9f8922 0x1ffe3ff858a994f 0x262a654c0c318a9 0x35c513827518f2) (w 0x155c0a881530182 0x31e62fd8c80944f 0x96462c85bf144d 0x1452513cca903a6)) (q (w 0x1d144c74cab89ce 0x3f42378cad9316 0x30e4646800d0f1e 0x54c060820d0642) (w 0x3f60e9825902a2 0xecc1ee835f0355 0xd7e61c87730f5e 0x17bc07e846b094e))) (q (q (w 0xb7c0618c59144e 0x54c060820d05ca 0x32a40e9825902a2 0x8340a881530fee) (w 0x74c62c832104b2 0x321c11e40fd9952 0x1dc440b87a318ca 0x9740a980c10ef6)) (q (w 0x2b645eb8c5100fe 0x8f2235c1d305be 0x17ec3c7c80f0f42 0x974305860918ca) (w 0x2f5c235807318d2 0x74c62c80fd18a2 0x232207ecca905be 0x1e86462846b8e8a))))) (q (q (q (q (w 0x3f449c87451279 0x1172061c0c30f42 0x129439940fd80fe 0x31ca3d0c5bd0bde) (w 0x131422e47f78cde 0x31660608c24944f 0x16fc1af84a70bdd 0xd7e0e9877b08de)) (q (w 0xd7a253c04307fd 0x132c22f4c69824e 0x131450b89dc98e7 0x170464c83bb090a) (w 0x25ec211807f08be 0x32ac3a28043080e 0x25cc1d4811b0682 0x323637a89271162))) (q (q (w 0x54c06080e506bd 0x249c458897300fe 0x1e6426287bc86bf 0x144628821708ba) (w 0x2b641af800100da 0x3234441857d0b0a 0x25cc19082df05ca 0xd7e18a8579124e)) (q (w 0xd7c646c75f1219 0x314460f815286bf 0x25cc6344c1f80da 0x2b6464289271162) (w 0x1bd416f82e5183e 0x220c1d4857b0b02 0x323418a89790b06 0x25e41af894512f2)))) (q (q (q (w 0x2b621afc0c30376 0xac12e4c51824a 0x17043a2897a98d3 0x32a60e985ed12f2) (w 0x2032657c5c112f5 0x32c600a801f0036 0x17b44868753195d 0x30c1af8ca90376)) (q (w 0xd7e26285ee8187 0x982654c69d0e81 0x3062657c20d00e6 0x1f0c3bc838f01b2) (w 0x98260cc7770f66 0x30641038cb380fe 0xf841ad8c0b1872 0x313a60cccaf07c6))) (q (q (w 0x1fdc37a820318da 0xedc1f04c6d9316 0x32d46388c18996b 0xf8c1bd832118da) (w 0x13c62c4c198186 0x302c12f815102a6 0x329e37a8ca698db 0x207a65bc70f0685)) (q (w 0x8d412f4cb9823a 0x29d418a83571977 0x80c1304cbd8e1e 0xea408d8c4f197f) (w 0x329c48b890710ee 0x33046478c669983 0x117a660cca700fe 0x328c65584c5080e))))))) (q (q (q (q (q (q (w 0x5440a9804f01ae 0x240c657825f0af2 0x241c03f89111132 0x231c5a44cc3994e) (w 0xf146338cc5873e 0x329c661807f197a 0x30c660857d0b0a 0xefc11e4c679832)) (q (w 0x128435d87390c52 0x1f943d187a1094a 0x178460d87730ee2 0x313c101825b14a6) (w 0x2264481857b0b02 0x21dc1d486f51222 0x1b403989170b06 0x243c127835694a7))) (q (q (w 0x1aec39c86290762 0x17bc3d084a50942 0x49c3b985c10fca 0x4140a68819024a) (w 0x1b452980d7022e 0x240c2bd858100e6 0xc5438789111132 0x294e2c1887718aa)) (q (w 0x30860a98c2104c1 0x21dc37a83a914a6 0x294e2c180c3122e 0x54c06b8cbf18e9) (w 0x30640618a5300fe 0x1452529cc670b06 0x313a60cc4e70236 0xec439b4bfb97f6)))) (q (q (q (w 0x294e0dd8a5298cf 0x14c2253c1fb094d 0x6a42f64cbd8b5e 0x32fe03f83e102a2) (w 0x1e142b180950309 0x132c3b9877b08de 0x30410384c9098a 0x97c2f885ed009e)) (q (w 0x5440a98caf04c2 0x244c618409580fe 0x158e101860a830b 0x30c6243848b14a9) (w 0x2ffa65ec4271979 0x311427c866f009e 0x131452a815104be 0x54c076845f1862))) (q (q (w 0x1fc206826103e6 0x330640e869894ab 0x240a661c30b1091 0x1e9411e4cc787c2) (w 0x32fc48880949993 0x31c46108c6d06f6 0x294c1908ca700fe 0x2560618caf1816)) (q (w 0x31b633786730c09 0x3282638c7190e69 0x98409282030b82 0x17b404a807f02a2) (w 0x16b204aca530186 0x3242650c513092e 0x30c52a4cbf989a 0x223a04ac09514a6))))) (q (q (q (q (w 0x6ec04a4a538ea6 0x49411a8356812b 0x30840a8825f0da2 0xdec383807f0762) (w 0x30c0e983e107c6 0x25ea52ac095121a 0x74c1f08a550776 0x295604a80c3121a)) (q (w 0x302461c8c1b1479 0x208c34c4a3d990a 0x1bd41cf8c169997 0x26c34582b4982f) (w 0x33362bc8a82856b 0x29540dd8c1712f1 0x14e204ac0c3012a 0x252061c741068e))) (q (q (w 0x31bc3b840958caa 0x10e431f87db046a 0x2956213861f0d3a 0xdec40b8c6507c5) (w 0x80c1068c4f0ef6 0x255c2fd86050c12 0x14425084c914aa 0x1b5c370845b08be)) (q (w 0x1bec2878511080e 0x1944484891f1152 0x28f252ac0c101ae 0x194461984c50992) (w 0x1dec609846e947b 0x2a3260bc0c118b2 0xb9435d85fb0b82 0x305c1068caf0c12)))) (q (q (q (w 0x117c02884a10992 0x2954203896108b6 0x35c51e89410a1e 0x154403f815102a6) (w 0x22a419085df028a 0x19444848959123e 0x1eca51ec09512aa 0x313a52ac2df05ca)) (q (w 0xf8260bc11b0752 0x93431c4c6f8772 0x1d144af4ccf8d42 0x33344b04cd1812a) (w 0x28f604a8a3d19a2 0x1bec1ce811b13f5 0x5400d8826999b 0x257a668c95b003e))) (q (q (w 0x25451e8cd38ebe 0x1b6c3a040958376 0x33562e08994947b 0x14e25fbcbf71841) (w 0x1d1466a4c2189ce 0x264a66ac0951326 0xdfc1ee4cd78e8a 0x1fec1da858b19b3)) (q (w 0x116a66dc7bd13ba 0x222c60c8cdd880e 0x12242628cdb0afa 0x230429c84270bde) (w 0x194c4da8935130e 0x335c4ca870f12ee 0x245417282df0af2 0x30a266fc4e709e6)))))) (q (q (q (q (q (w 0x30642ee834108e2 0x15f444583a90236 0x12242628cdb0aaa 0x177c2798cdf0bde) (w 0x264c49a89871182 0x29d42bc8315136a 0x335c4ca82df05ca 0x328a614c91500fe)) (q (w 0x131460f8153190a 0x15ec44585ef0752 0x30a44a685810b06 0x264c49a89871182) (w 0x1fc4bb8653136a 0x194c4da8bf7062a 0x2fde48a807f12ee 0x13e260fcc9913b9))) (q (q (w 0x2fdc2f64c2989ba 0x2fde04a895d19aa 0x1cba66ac3bb0e71 0x1d4c4ca4cdb8e46) (w 0x3386208845a99bf 0x25403f8cbf1325 0x108a04ac1bb17ee 0x2fde2888513092e)) (q (w 0x17b265fc0110212 0x17044cb4ce38946 0x2a2442c822e99cb 0x32143b94ce78dde) (w 0x339a61ccc391836 0x29d45e48ba11662 0x94c3a587011743 0x33ae00d84a699d3)))) (q (q (q (w 0x144c24b80150845 0x33a404a4ced8a22 0x16cc3f04ce980fe 0x16cc3f24cef8b7a) (w 0x13746084cf18b7a 0x264400f8c349823 0x32ee65d834e986b 0x2b3a0d4c1a902a1)) (q (w 0x7ec19d4cf38b82 0x1d946744cf583fe 0x109c29c4ce9812a 0x18ea67cc12519ef) (w 0x210a67dc5390dc2 0xe7467a4cfd8616 0x6ec674487190e2 0x33fe17c80b899d3))) (q (q (w 0x1802680c1090801 0x42428946018cf6 0x341627784029a07 0x252683c09d032d) (w 0xe5419e4d098e96 0x94c5d04d0b8236 0x2424684807f03a6 0x2e8604a870319d2)) (q (w 0x33a65e286e50681 0x25604a87651741 0x17ba5d0c07b18e5 0x342626284570952) (w 0x32d2686c06f02a1 0x320c1f042e385c6 0x343e622891a996b 0x9a2688c4990845))))) (q (q (q (q (w 0x16fc2f74d138406 0x322c2f74d15898a 0x346614c82ec9a2f 0x18a2671cce30be1) (w 0x345c68dc4a50942 0x8fc1e5834e9a2f 0x32d61db8cb49a3b 0x347e1fc83f708ad)) (q (w 0x348632f869d0d71 0x14ba691c23f069d 0x136427d4d258bae 0x84e15082129a4f) (w 0x1cc431b8b1b0c71 0x34c27846fd8dfa 0x2c6e0e88a6689e3 0xd32694c1cd159d))) (q (q (w 0x43419e4d2b824a 0x34be37685129a5b 0x2e42698c5af0e6d 0x4344394b918e1a) (w 0x34d62178a849a67 0x174c69bc05d088d 0x5b269cc5330a6a 0x14ca69dc35300b6)) (q (w 0x2240b84d3d827a 0x4f450c85349a7f 0x350e25a84469a83 0x351e29a8d458a66) (w 0x23726a4c70109de 0x1d7c4674d4b8c92 0x5ac02c81709a9b 0x2e065c086189a9f)))) (q (q (q (w 0xcfc6a8cab3045d 0x3556347872e9aa7 0xcf26abc4e90a29 0x2d444cc4d598df6) (w 0x1a1c113861496a3 0x117c06b83769ab7 0x111431c437789fa 0x16ec2f74d5d8c6e)) (q (w 0x17fc30a4d5f8382 0x42c04481669ac3 0xb4e16b82d29ac7 0x2ec26b2c4e70a69) (w 0x2f226b3c34f046a 0x2ee618a87031772 0x942600c40d1801 0xa8462b4d6980c6))) (q (q (w 0x4a4097877a9ad7 0x35b63f2846f17b6 0x14326b7c05f0285 0x10343044d71880e) (w 0x35d629d89ec9ae7 0x35de54483c313fd 0x2e5a6bcc3a51535 0x5046b24d7b822e)) (q (w 0x155c2af84fa9afb 0x116403d88389aff 0xfdc1fc84c309ae 0x28540a4852288b3) (w 0x36061fb83fb07f2 0xfdc1fd80ef09f9 0x36162ff86e69b07 0x361e28680410a21))))))))) (q (q (q (q (q (q (q (q (w 0x28ba6c4c5ff088d 0xc642534d8b811a 0x9ba6c6c339067a 0x39c0a64d8f8cd2) (w 0x14526c9c1c71b23 0x13f448d4d959b1a 0x36662dc8d289b2f 0x14426cdc5451371)) (q (w 0x18126cec5330d92 0x19fc34189270c9e 0x32a26cfc3fd07ee 0xfe45854ca98e0a) (w 0x19443044da187f6 0x369611083389b47 0x369e1fd83f91491 0x36a61fd83f90a45))) (q (q (w 0x36ae00f801507e9 0x116a591c6f91645 0xfdc1fc8dad8caa 0x36c638585349b5f) (w 0xff41fb820b1b45 0x21e42c18d0e9b47 0x246c0f481db1246 0x36d6291891e9b67)) (q (w 0x24aa6dbc07f1b5d 0x16943974db9975e 0x1bcc5dd4dbb8de6 0x65c01881689b7b) (w 0x12d429a40318216 0x7a40b54dbf8a66 0x370e25a85dc9b83 0x371628884970a25)))) (q (q (q (w 0x1ae2650cca10a21 0xbac1f04dc78d42 0x372e377833c9b93 0x14ca6e6c1b902a1) (w 0x14c26e7c52f00ca 0x7041f04dd1887a 0x375621086189ba7 0x1bf26ebc0630a69)) (q (w 0x1c5436346fd8d3a 0x376e043826c9bb3 0x149e379810f0a4d 0x5a26eec4e70a7e) (w 0x377e1fb83fb181e 0x23aa57fc57915fd 0x1bcc37a891b1b06 0x11041248b8a9bc3))) (q (q (w 0xc6427780d49bc7 0x14426f2c1370202 0x6c6d54de789d6 0x4ec6e84dab925e) (w 0x17fc30c4de98ba6 0xfdc1fc845a9bd7 0x17442e98daa9bdb 0x37c62768dce9bdf)) (q (w 0x37ce089810307e9 0x23426fac1c71505 0x37e63328df79b6e 0x17ba3c6c78d0f8d) (w 0x7341ee4dfb8b5e 0x21c04683f49bfb 0xfdc32186049bff 0x7041ee4e0187fa))))) (q (q (q (q (w 0x45429f89ec9c07 0x38161d8835693db 0x365a703c4ed0a65 0x2bcc0b74d97822a) (w 0x14cc2d78def1246 0x130c09e870f09da 0x12bc25885309c13 0x382609e8e091b56)) (q (w 0x2f4441c8b0710f1 0x23444758daf00fa 0x246c1fa82230452 0x13bc21e84b90c32) (w 0x14c436786e109ce 0x4f41fb83fb0a66 0x2c1e3878b69126a 0x1b8430986831271))) (q (q (w 0x2c1c25a85350d9e 0x20e2583c70f027a 0x132c43c8daf83b2 0xfdc1fc8457159e) (w 0xc6c4ff4e0b835a 0x9ac1368353069a 0x195449588d1048e 0x377a706c92f0c92)) (q (w 0x1bdc2864ddf9c16 0x15a44918ddf1236 0x13b429985af1bde 0x38347048b071b56) (w 0x1c3c09e8b69126a 0x14342d08938960f 0x13f26efc4e70dee 0xfdc1fd8a2d945a)))) (q (q (q (w 0x4f45838ddf1236 0x37fc18e8352960f 0x195449588d1048e 0x38266f68def8c92) (w 0x13bc1a982471a71 0x4f43878dff063a 0x1ac09e8e089c1f 0x1c3c5b48935160e)) (q (w 0x38262dd8922960f 0x28d61fd83f91469 0x248c5838e11923e 0x38563a389389c27) (w 0x384c70a85cd1279 0x2c1c48f83f90a3e 0x35c6cb4b0787f6 0x24aa6cbc3f707f6))) (q (q (w 0x91c1354e138e1a 0x385e3818b689c2b 0x28b269dc1391a75 0xfdc1fd8ded00d6) (w 0x15a425a8daa945b 0x377c28685350a66 0x377e09e870f09ce 0x19046ef8a2d1235)) (q (w 0x147a516c13d160e 0x5bc41c81e71c12 0xfe46f6806b00fa 0x190433288d107f6) (w 0x2c2c516891f160e 0xfec1fc8a2d123e 0x49409e8db4945b 0x24e2583c3fb07f2)))))) (q (q (q (q (q (w 0x24aa516ca2d0de2 0x368448f4db58cae 0x24e437889be9b43 0x59a4dfc6570bfe) (w 0x37bc7064ddf81ae 0x38262e6851e9bdf 0x247a706c3fb07f2 0x79c6ef4e099c12)) (q (w 0x331a70cc83909fa 0xd340d68db30762 0xd5a663c4f302ce 0x1e0c3d34e1b8e1e) (w 0x95c057823b0102 0xb146638009000a 0x18a468f80d7046a 0x37b403584fd0c5a))) (q (q (w 0xff41fb83fb07f2 0x1a6a002c649028a 0x319c1a64257858a 0x384670889228f07) (w 0x246c70ec5450a7e 0x2c1c5168e1f800a 0x18b24dfc9bf1256 0x150c7084e21846a)) (q (w 0x28b44df89350a92 0x28b61238db8937f 0xc9c3634db9846a 0x144c37989389c23) (w 0x28d448f853f09ce 0x5bc57f850c9c47 0x37cc5a5805d0da2 0x14cc29a85af1c46)))) (q (q (q (w 0x4f4387853f09ce 0xd3257fca35123e 0x281c43c4e23878e 0x160c06b893911d6) (w 0xfec68784fd1b46 0x2342687c91b07ee 0x193c1fc8d0f145a 0xb746634a2d846a)) (q (w 0x182406b820304ca 0xd4c18e8dff09fa 0xfec6878a2d11a2 0x193c48d83fd07ee) (w 0x247c09e870f15fe 0x28b64df8927146a 0x28b449a87571271 0x28b43b18922945b))) (q (q (w 0x26fc327892695ff 0x5ba663caff126a 0x2bc68f4d0f960e 0x20e443c8bcf1bda) (w 0x7a40f381dd1206 0x2be5168923035a 0x2bc6f6806b1a1d 0x303c0b34d0f998e)) (q (w 0x37b40578b0700d6 0xfec2a2891b0c9e 0x24d4516892307ee 0x343c4df892715fe) (w 0x1664379850c815f 0x2bfe1238352945b 0x303e08a86fb067d 0x343e19f86f51271))))) (q (q (q (q (w 0xfdc6cb86090406 0xc544df892707fa 0x2be66380af11d6 0x2ecc36b8bbb1271) (w 0x24a40b58bad03d2 0x1bec6078ab30086 0x2bc49788a1022a 0x1040b649bf862a)) (q (w 0x383c0484cc7806e 0x331c0b6816b03ce 0x24f26cbc0af027a 0xe142808ba3179a) (w 0x77448188790246 0x23ac0b781ad03d2 0x5c057813d198e 0x16c02e8d408a03))) (q (q (w 0x11d42ee4e0f8e1e 0x389e3818af49c4b 0x2c026dcc3f91b71 0xc341964b018e1e) (w 0x20e42658d1e9c53 0x37ba715c1e51246 0x37be32086491c26 0x38225eac1b317a9)) (q (w 0xfe45ea88791bba 0x384e49c8e0987f6 0x23ac70987471279 0x26fe49c8e1d137e) (w 0x24f2709c7451271 0x382649c8e131c12 0x2ecc524870f123d 0x4545598bad127a)))) (q (q (q (w 0x248c70488eb062a 0x24bc45083f9137e 0x24e41e786f307f6 0x382608a8c90937f) (w 0x371425a85911b55 0x139c29985350a22 0x24e4379870f0a7e 0x5bc2808e2a9c27)) (q (w 0x14fc7098df31c1e 0x240c7048e0d123e 0x24f2280c939137e 0x26fc48185010e92) (w 0x37bc49a45019272 0x14043208af5137f 0x37cc38189be9be7 0x2da2280cb070a02))) (q (q (w 0x26fe66384250cc6 0x37ce3818501015e 0x37cc2a48a351245 0x26fa51acda9024a) (w 0x28d448f813d0a86 0x26fe3818501015e 0xd3418d82d70529 0x2284123821d06a6)) (q (w 0x382c0b34a35925e 0x13e468f80d70bc2 0xfec6f6806b09fa 0x37bc280891b07ee) (w 0x1cba6f9c9bf126a 0x24a46f94e0b8af2 0x3862706c0af1142 0x37bc6f6806b00fa))))))) (q (q (q (q (q (q (w 0x26fc49a83f707f6 0x24a46f7c5011236 0x383449180af1142 0xc746ff826a9c1b) (w 0x91c31c8353146a 0x22844948e0d11a2 0x28d62ff870d015e 0x38546f7cdef11a1)) (q (w 0x2bc51a80370086 0x28d46f98922946b 0x1be419f4a35960e 0x5aa6ffc3151be7) (w 0x38364df89351c3e 0x20e40c182eb07b1 0x6b40ee81e710f2 0x21e41758dae9c27))) (q (q (w 0x384c491858307c2 0x6b46d983b11206 0x35c11a8e0d069a 0x2c1c27e84f90c5a) (w 0xfdc1fd83f90c96 0x24d4280891b07fa 0x40419f4b07937e 0x38826d7c6f90442)) (q (w 0xdc021826b0c92 0x24d405783fd07f2 0x24ac58388d1137e 0x24a40024db3946a) (w 0x228451a892b1b66 0x246c4df8935015e 0x28d633280058a02 0x28d44688b071b69)))) (q (q (q (w 0x365c6d04005800a 0x1094020800f198e 0x28d60578501000a 0x193c0ad8db906a5) (w 0x28d449389bf126a 0x29ec18a833f0d92 0x140400284250082 0x2c2c0b34b07815e)) (q (w 0x10401b83fb07f2 0x2bc2808005084a 0x56c5838dee998f 0x28d42a0891f198e) (w 0x331e0ee8166960f 0x36a45e8812510f2 0x150448f8b0711d6 0x246c1fb83fb146a))) (q (q (w 0x142128041006e 0x20e251ac0af0a02 0x347c13284cb0612 0x368c468864f1b72) (w 0x249c4df893514f6 0x14040028425006e 0x26fe51a8923015e 0x26fc47583151a1d)) (q (w 0x142128a7b0082 0x18a2002c501015e 0x1fcc3d340af8c92 0x1a1c30a4425899a) (w 0x26fe09685228a03 0x215c1fd83f9123e 0x1c9c5764a35800a 0x106425382951b56))))) (q (q (q (q (w 0x228430a8613043a 0x36aa393c6f7125e 0x1a1c342829514b2 0x10ec22086a10e4e) (w 0x17fc37b8b8b0c72 0x139c387892f1142 0x344a393c2470cbe 0x1ec41c86090612)) (q (w 0x249c3278ded00d6 0xfdc32f82470e4e 0x215c6db88d107fa 0xa843404727800a) (w 0xfdc70086091143 0x1daa231c46307fa 0x249c6fc86b91b3e 0x208c34d873108c6))) (q (q (w 0x8ec3d187a90ffa 0xc2434882c50986 0x20e4314862d1a3e 0x24ac3248ded00f6) (w 0x14ec6db88d10e4e 0xff4004846707f2 0x1442b83cf0e22 0x8846ff4009946a)) (q (w 0xd02233cdf708c7 0x1442b8de10752 0x18241018939062a 0x360c47583fd0e4f) (w 0x13f4074887901ae 0x1442b83fb07ee 0x1ff632780091236 0x35c3fe8467124d)))) (q (q (q (w 0x246c6c188eb09fa 0x215c1fb83fb0012 0x36dc42b4009800a 0xfe44df4467800a) (w 0xe7443c47fd87f6 0x260048ca4937f 0x28d608081111021 0x14c429984411a09)) (q (w 0x150c5b44a598e16 0xcea53dc70f0cc6 0xbea583c221062e 0x1c341a742fb85e2) (w 0x341626d852297a3 0x11ba687c7050c6d 0x295a689c4910aae 0x1c1431e4a578e1a))) (q (q (w 0x10c1154d1f8d3a 0x367e1d488769b2f 0x18a431682c50475 0x368e2ff893a9b43) (w 0x336e14a839919b5 0x36ae07180f70ef5 0x5400d801f1051 0x4243be4db390ce)) (q (w 0xdac14a4db589d6 0x36460d78d909b6f 0x36e601f803304c9 0x3492476c8ed0659) (w 0x17ba276c70709da 0x2aca692c4cb037e 0x4b42904de18222 0x152c0b54def89b6)))))) (q (q (q (q (q (w 0x4f42a085309bef 0x368e32d8da29bf3 0xeb6141828d0759 0x266a700c5bb1335) (w 0x23c4484e0d8b72 0x1d5c4624e139062 0x5cc05681aa9c2b 0x1e544188a390776)) (q (w 0x1f843e081d90e3a 0x3024250848910de 0x147c6af85ed159e 0x2c0fb84db0d8e) (w 0x22e444e827d03f2 0xeec51140ad8b76 0x118c45847958b9a 0x386632586431122))) (q (q (w 0x201a70ec247069d 0x2e5a70fc33d018e 0x4d44038e2b8222 0x2eda716c3150272) (w 0x31f44484bb786e6 0x38c60dc814c9c5f 0xf72719c42f0c59 0x18045624e358762)) (q (w 0x38de3208c7c958b 0x363a71cc3c51a45 0x7d47194d8f8066 0x151c5bd4e3383f2) (w 0x38f62178a4c9c77 0x2f7a71fc13d0a69 0x27825efc6fb023a 0x2acc5d649e18282)))) (q (q (q (w 0x2784403813f0212 0x1c2418a88bb03e2 0x6cc0a64e418df6 0x39160d983dc9c87) (w 0x37e2723cc7d1099 0x9144034e498baa 0x7e40f98d729c97 0x387e5588e1e9c9b)) (q (w 0x35c0aa814d1099 0x23120aac1ad024a 0x7146094e4f8ebe 0x315c43788c9109a) (w 0x28245ef8e411706 0x101c24788a90856 0x1824719862d114a 0x22c445a8e4d1876))) (q (q (w 0x7cc0fa86650cbe 0xc5444e827303f2 0x393c44c88c50c82 0x13fc2c1886e9c83) (w 0x1c3c5d980d7021a 0x18b4719844d1152 0x7e47168657116a 0xf3c39888c50dea)) (q (w 0x19040f981f504ba 0x22c2727ce411122 0x19044268e4f1c9a 0xec42e0899e9c9f) (w 0x26b427d88a9196e 0x21bc40385830272 0x269406b81010222 0xc5472788991922))))) (q (q (q (q (w 0x393e42688c50dea 0x734728c37b1799 0x21bc44c833d1ca7 0x22945048e09022a) (w 0x231437a83151c9e 0x2826462846b109a 0x28247208e371121 0x38de3b088c49413)) (q (w 0x22b4720c75d1189 0x4445f14a099412 0x4e409a88069c9f 0x1cbc33f8c3a9cab) (w 0x190c4d688c50af2 0x9ac19a82211162 0x22944038245010e 0x35c08a81010222))) (q (q (w 0x1b245048e151182 0x22d438788a90da6 0x38cc4544c3b8e1a 0x1c3445a8e190e1e) (w 0x38544608c3b1c33 0x395472788c49877 0x9bc1538db69caf 0x7c410f808d0672)) (q (w 0x1bd44624db79176 0x396e18a833f1cb3 0xdc45d986cf01a9 0x8645d682950786) (w 0x7c46db88071cb6 0xd0c5cc8a091176 0xc5472b8353048a 0x4444034db79876)))) (q (q (q (w 0x9146db8e5b8202 0xc5461d8e5706a6 0xa543008a929877 0x7c419b82190442) (w 0x396419d4db79176 0x2aaa72bc31506d6 0xa9c44c826f038a 0xa5472c833b1546)) (q (w 0x4144378db71cae 0x282445d81f1019a 0x2e6406b8c3b109a 0xc541a982470686) (w 0xa9c72c8ab09b6f 0xcc1378e57052a 0x9146db8807043e 0x7c41a98b990686))) (q (q (w 0x36de50483151176 0x395e10f803304d5 0x283c44c87951191 0xcdc19a82191aee) (w 0x164454826b04da 0xd1c72b88070282 0x49450488bb03e2 0xc1c44c4337818e)) (q (w 0x21bc1378e431aef 0x201c10f81170066 0x31c19b834f00c6 0x282418a8db7024a) (w 0xcde06b8c3b109a 0x16413687951aed 0x31c1a58e57100e 0x1c244648a09024a)))))))) (q (q (q (q (q (q (q (w 0xd2e19b870f1152 0x35de45886431c65 0x22a470a88c10442 0xcdc38688b50e1e) (w 0x2a8c1e28a0a9b6f 0x22ec0f88db70676 0xd2c19b86c9062a 0x36de09687948697)) (q (w 0x22a41a58e579132 0xcdc384870f1192 0x50a19bcc3b109a 0x18c12386fb158a) (w 0x3a44f7834f114a 0x21bc1ee814d0762 0x7c41bd89c9072a 0xcdc23183151176))) (q (q (w 0x1c240dc812d0a32 0x30ec4268db71192 0x91406781428697 0x283c14a834f06f2) (w 0xce43658219175a 0x22ec0f8834b067a 0x1c2428c8337062a 0x30ec4268db71192)) (q (w 0x36dc46487091a3a 0xd2e61d884d062a 0xb2c403821f04cd 0x8fc5cc834f027e) (w 0xc5438789e11412 0x534074886e958b 0x87c4528339072a 0x4fc40381b917be)))) (q (q (q (w 0x213445d81f1024a 0xc5438789e11876 0xcdc1a588a9158a 0xcdc5f188c49877) (w 0xa5472c8ab297c7 0x201c27780d506e2 0x2b1461d834317c6 0xd2c454870f13c2)) (q (w 0xcdc18a88bb03e2 0xd3c0678e4a8697 0xa541e183790686 0x1b24365821f0432) (w 0x7c4551833d0672 0x226419b83151176 0x35dc45a4be38696 0x8fc5628bd11152))) (q (q (w 0xd2c44c8be3078a 0x230418a833708c6 0x386446043379c2a 0x1734511434b9c2a) (w 0x288e1d883cb1192 0x93445a81f51761 0x38b44588a23069e 0x2e64092813d1152)) (q (w 0x288e426834b062a 0x288a562c24d16a5 0x22c2511c3371c5e 0x192c32888b5158a) (w 0xc541a582d31446 0x22445048e151182 0x6e45e6434b866e 0x4441bd884d1447))))) (q (q (q (q (w 0x201c44c88c91c3e 0xf141e580650d9a 0xd3c31e8639018e 0x1c3412682d31732) (w 0x18f61a58a09062a 0x974304844d0c59 0x192c0fc81f303ea 0x554059883096a7)) (q (w 0x556437814d0386 0x230431e8b531169 0x2d4e19b88911c2a 0xe408b803302a9) (w 0xb44164824b100e 0xd2c063812501ae 0x2d4c4588e2d109a 0x38c444c41559732))) (q (q (w 0x21340aa834f078a 0x4945a988b11c5a 0xd2c06b83151732 0x1a446b782da82ab) (w 0x31c605862b05ba 0xd2c0fc81f50692 0x224431e88b50c96 0x5543878145066e)) (q (w 0x395a168ce151182 0x2324168834d078a 0x55438788a90e12 0x1ac213806882ab) (w 0xd3416a825d0c5a 0x4040888e55100e 0x7cc0fa8155109a 0x22d4325834b03f2)))) (q (q (q (w 0x224470a88c10c7a 0x192c63e4155866e 0x5541258e5b109a 0x23041a5863d116a) (w 0x55619b88911c2a 0x13e2168c67f0c0d 0x195444842db9c16 0xd2670a88c1066e)) (q (w 0x160c1a5c5c115f9 0x18f43b488ac8c7b 0x2ea5a9cbb51192 0x13fa5f1c4d703ce) (w 0x2f8c4568583089a 0x2d4c44c82eb1062 0x229443788b50c5a 0x454086824f00c2))) (q (q (w 0xb740fc80d71cb6 0x7d412e806b1816 0xcdc448834903e6 0xcf25a9c31506a6) (w 0x22641ee837b1cb2 0x20c261dc1ad03ca 0x2d4c0b38c3b00fa 0x1ac18a83430762)) (q (w 0xd240f981f504ba 0x22d25a9c3371122 0x1c3c38688a91c66 0x22b25a9c34916a6) (w 0x1ae43a884c31abe 0x232471988b50d3a 0x27ea61dc2dd0f2a 0x30ec44c8aa31cb2)))))) (q (q (q (q (q (w 0x396c45486070cfe 0x38b409c813d1162 0x22ec0f88b53024a 0x55450481f903e6) (w 0xcdc44883491816 0x7c64e0852082ab 0xcdc44881551c8d 0x383c0b741558692)) (q (w 0xd26372833e866f 0x5400d801f100d 0x28261138aba9383 0x10825a9c37b0e5d) (w 0x1b646074c3b8932 0xe445834d1d95ea 0x70c0a94d6f8df2 0x35de22585e88387))) (q (q (w 0x382e31c84b715c1 0x386609c808702cd 0xd4c046831d100d 0x1c341238e1902ce) (w 0x387c09289a09c3f 0x386428c84270892 0x26863248e328893 0x24ea716c65504b9)) (q (w 0x6ec58a4e2f9c16 0x38c62138b0a962b 0x38ce0aa8ad51129 0x22c2723c64f1c99) (w 0x391c22488b51b46 0x49470044499342 0x112446049a182ce 0x1ac7164449915a)))) (q (q (q (w 0x22444d081f303ea 0x213445688c10892 0x2262224ce411c66 0x2b60d681db015a) (w 0x22540f981f7065d 0x112406b89a182aa 0x22b4530886f015a 0x136c719884d1c82)) (q (w 0x23143ab8155112a 0x112606b8b18815b 0xc1c6878d01f5 0x1e3613e82730016) (w 0x60c0be8adb1191 0x231444c878d0e92 0x1c5c363417d815a 0x7e40fb84e10f1b))) (q (q (w 0x3806244858a9633 0x16e458c8d5f146e 0x1e4440287451192 0xcac0be838501f6) (w 0x7dc72088ad1342 0x23140f9800b0006 0xe0aa8895015a 0xa005c5b914d1)) (q (w 0x16e463f417d9b6e 0x5f444c8e37115a 0x6ec2f74a698006 0x1f2c4018e011c5b) (w 0x2b413e8273071a 0x55444a80e70b72 0x128435e8a4884e7 0x1fec3de827d8f42))))) (q (q (q (q (w 0x74c2f78e010912 0x39c58c832b04e6 0x7cc0fb85b91342 0x225405688b9113a) (w 0xe534800302aa 0x2262056c70d1589 0xc4568e3702fa 0xf8a001c8c508d6)) (q (w 0x197437e417d83a6 0x12d4123844684e7 0x1bf609e816a88d7 0x22a23d0c8bb1381) (w 0x10823e5c003027a 0x2b54452489d8086 0x22e60aa88950b4a 0x139c379853b1775))) (q (q (w 0x143c37b8c3e9177 0x31f24e0c511032e 0x1d144624a698caa 0x1e8421d8da2958b) (w 0x1cbc65587210832 0xc45488b90d06 0xd44034b198dee 0xd4c1368267063a)) (q (w 0x368c12384410a5a 0xc1c00188a90e16 0x22c45628b190ed6 0x1904324864f116a) (w 0x14ec06b832b06f6 0xc4548ad5114a 0x224419780e710de 0x7dc70a88c114d2)))) (q (q (q (w 0x2b160aa889503e6 0x1ae25ddc691151d 0x1c8434887a109a2 0xc2445a8dbb0c56) (w 0x199458c86830832 0x18245d088b11062 0x22e43798cab080e 0xdec0fc81f5118a)) (q (w 0x39c43780d70656 0x22b40f981f7065e 0x224456a88a50a76 0x225470a88c114d2) (w 0x2b1400188a902aa 0x13d46ec872e83eb 0x7e60fc81f70af2 0x7540b38c0b1c25))) (q (q (w 0x1f2c54181ad07ae 0xdec0fc80d7115a 0x1bc40fb81f30656 0x268472388b10d06) (w 0x55444a875f1132 0x23042a087451192 0x213429f88a51c2a 0x13d600188a903ea)) (q (w 0x224470f81ad1505 0x13d43248655116a 0x1bc4195837b03f2 0x391c06b88b10d06) (w 0x7dc3a288c91342 0x225470a88c103e6 0x14fc45287cb02aa 0x7d44268541115a))))))) (q (q (q (q (q (q (w 0x7d646280031152 0x7e60b783eb0699 0xc74299846b06a5 0x23440384ef1682) (w 0x1f2c387816d1c1e 0x11ae0fa80031152 0x21bc27389f91189 0x213471980e7114a)) (q (w 0xc45480d708d6 0x26840aa889503ea 0x21343e5816c8007 0x31ec03581f514d2) (w 0xc448832f01ae 0x22540fb8e151182 0x224432a81f302aa 0xe70a88c10006))) (q (q (w 0x1fa2002c00510ad 0xff43f3415587fa 0x7d61fe85fc83e7 0x28d20fbcd830009) (w 0x1bec4f6446b822a 0x17f637d8c1889eb 0x31e23d0c643175d 0x1bfc6ae47cb8c86)) (q (w 0x1fa66c080048fcf 0x12403c6f91af1 0x1c3c6be445988b2 0x213638789e09063) (w 0x2c1a42bc66f1a25 0x1b244e6486f8df2 0x1c9638f87249123 0x32fa44ac643190d)))) (q (q (q (w 0x1c3c6a048998df6 0x22a600b8d48914b 0x2faa171c1bd05c5 0x194c61948ad822a) (w 0x22d637d8d0a9163 0x2d8a45cc6fb1b29 0x1c3c06148c18e1a 0x23160e38ace8187)) (q (w 0x2262464c3191b5d 0x1224618489989d6 0x273610c8c9c9343 0x2ffc6d58c0d09f1) (w 0x116c26484c500e2 0x278600180f708ae 0x27b62bd858108dd 0x30ba51ac5fb14a1))) (q (q (w 0x33aa528c00301ca 0x19546a54a69803e 0x2b56108832e958b 0x972583c4db1495) (w 0x1b9a58cc23900da 0x125c44e4b638c02 0x13f46d589ec97d7 0x148a605c0031496)) (q (w 0x303621784e30252 0x108a60cc111114d 0x3714617c0430c1e 0x248404384029863) (w 0x30ce0fd86e5006a 0x17ec61fc42f0c51 0x115c26c8bf498f3 0x25d46584bf58a3e))))) (q (q (q (q (w 0x1c7c38486e698f7 0x32c636084fa98fb 0x209265fc1290a41 0x48a675c13b026e) (w 0x3402685c017001e 0x1e2c07c4d01823a 0x85a689c0030eda 0x44469f4d418532)) (q (w 0x4dc080816a9a7f 0x1bec6a88c0e9a93 0x7a40b84d4b822a 0xc545ef4d518a8a) (w 0xffc2d685149abb 0x9926bcc47308fe 0xc646bc8063060e 0x1bec19f81ff0dca))) (q (q (w 0x14526bec39d073e 0x16ec4b04d818846 0x36563a98d838b82 0x1bec09c81351af1) (w 0x35f40fd839d073e 0x36be08a8d5d02ba 0x257c4c18d9516d9 0x18c1838ddb0cbe)) (q (w 0x7ec6d784eb0806 0x14fc6ae81151afa 0x35f60ae8125073e 0x21c6cac3ef02cd) (w 0x7fc3728daf9af2 0x1bec4648221067e 0xe741cf8d5d022a 0xc646d74dd99afa)))) (q (q (q (w 0x1bec19f81ff0dca 0xe741cf8d5d022a 0x13ac6198d949b5f 0x120421185ad0a2a) (w 0xe7c08a86fb08ee 0x2db44c14d95873a 0x35e4120834c9bb7 0xe741cf86fb17d2)) (q (w 0x7ec6ae8d951546 0x59c1f28dd91b5e 0x36021f2c1151afa 0x36d40bb84750ade) (w 0x1bec1f28d8189d6 0xe741c88d5d022a 0x36021f2cdd91afa 0x30cc6bc4d818df6))) (q (q (w 0x30ce0fd81150df6 0x1cee39e873b0dcd 0xf940438d811865 0xe746be8dd91b5e) (w 0x357408a839f0722 0xf9608a86fb13f6 0x27f239ec75312dd 0x90413249fd822a)) (q (w 0xd3409a882a9867 0x2ebc4b14d7d9c32 0x25944648649085e 0x8d412082431056) (w 0x4541f383ef1afa 0x2a8c29f89531aba 0x25ac4fe88af12d2 0x5b21f2c54707ca)))))) (q (q (q (q (q (w 0xf9408a80870272 0xbec619829493fb 0x32846bc8481010e 0xe740ff86e50632) (w 0xcfc1cd839f0722 0x357408a86fb0672 0x100c6bc4aa387ca 0xcf43728bf6975f)) (q (w 0xf946ae81150df6 0x2eba619caa30442 0xe7c1ce89fd1132 0x2a8c0fd82211866) (w 0x45437d8d5d07ca 0x6d40df882e87cb 0x1b443648afe93fb 0x182445086049547))) (q (q (w 0x7c41948a18d82 0x2ebe421801b002a 0x28b2619c59f0e5d 0x157c3f14a2d8a76) (w 0x42459188988abf 0x18c03385308fc7 0x16402e85309647 0x1c5c2e187329af3)) (q (w 0x4b42e681f09afb 0x4b42e285209b03 0x36be32784569b2b 0x14526dac30f1345) (w 0x3732370c6cd0dc2 0x12242f64dcd825a 0xc5464dd98bde 0x2d3e0018b4e951b)))) (q (q (q (w 0x28fa482c0031209 0xc3b64a3f8006 0x36001800c8edb 0x2ffa3b8c0030ee1) (w 0xc3bd4bff8006 0x1dce00187728ef7 0x1eca3bcc0030ef1 0xc3da47b38006)) (q (w 0x1ebe00187ae8f6b 0x1eaa3bbc0030eed 0xc14047ab8006 0x2f6e0018bda8503) (w 0x277260fc003183d 0xc3d649dd8006 0x29560018a548f5b 0x308a630c00318c1))) (q (q (w 0xc61c4c238006 0x328e0018ca29873 0x3162612c0031849 0xc2634c598006) (w 0x35b60018d6c898f 0x36aa476c00311d9 0x15a42ed40038006 0x36ae26289dc8bb7)) (q (w 0x384e043824504d9 0x200270ac1250a41 0x38ce7008e1f8f82 0x380a71bc5690bb9) (w 0x1e9c11d4e418776 0x391e0608c810ef2 0x10c434c87731039 0x392e4cc8a490956))))) (q (q (q (q (w 0xd4a052c0a50355 0x196c31c4e4d8c3a 0x2a3a72ac5ff048e 0x132c4234a8f85ba) (w 0x1b7c11f83529caf 0x39663978cdb0da6 0x396e15782a50d71 0x39763d787a50475)) (q (w 0x5ba70bc6671c2d 0x362c4988937010e 0x397e2fd8d729b17 0x7c00a801b1055) (w 0x1dec2374e6192d2 0x131421484569cc7 0x1c3c09f85329ccb 0x82c1974e6789de))) (q (q (w 0x9b401a82669cd3 0x3bc073887c9cd7 0xacc15881969cdb 0x2a560fe8a949cdf) (w 0x39c609d8d7902d1 0x1b9436b813d06a1 0x2c0609e8b009ce7 0x39d652c84470a61)) (q (w 0x17262e484290a3d 0x10bc218800303e5 0x39e60dc8ac89cef 0x18ea73dc12b0ee5) (w 0x92638582490882 0x1f92689c0c11a25 0x1a6273ec5b70b62 0x8fc52e4e7f857e)))) (q (q (q (w 0x1d0252ec34d1676 0xe1457c4e81941e 0x3a0e2048e6295f3 0x299257fc70d15fd) (w 0x2382742c32f0d86 0x227430a4e87860e 0x19ec33b84770c26 0x3a2e32a8e869d13)) (q (w 0x2b8272ac70d1ca9 0x1c345f84e8d80ba 0x3a3e32b863897e3 0x2dea748c20b04c1) (w 0x353c19e8d8d0dca 0x2ac25bdc6fb022a 0xd4a749c6c90db2 0x4ec19b4e95827a))) (q (q (w 0x3a661058c7a9d2f 0x3a6e0b780c702e1 0x3a7609a81390fa1 0x33f2743c64b1d0d) (w 0x160c2f8407980f2 0x3a7e0db815099fb 0x10bc668813d1b66 0x101c1a6845b024a)) (q (w 0x97c10182350c36 0x120423e847704c2 0xb7403e867b0cee 0xc2c5d788e107d2) (w 0x3a1c23b848108fa 0x53a750c7651312 0x17042f44ea381de 0x3a9e11a834e9d4b)))))))))) (q (q (w 0x1b24368807d1975 0x1d944c48e871d42 0x11dc16e830b175e 0x23841f4848108fa) (w 0x383c1284cbb92ea 0x3a1e30f828f069a 0xfa474383f102dd 0x32dc47d43f1827a)) (q (w 0x14fc4a5840d14ca 0x17ec1f4813d07e2 0x9821f8ccbb11c2 0x23ec1058e8780f2) (w 0xb741f88db3012a 0x334447086470c06 0x32ec23b847d0902 0x7e3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,14563614787),(5,4685909894469454929945),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,544758906216522944908151144581),(60,8670839006681102491657),(74,8412530502476195242009),(80,108313439240333),(82,5476483349289677751891024563798022),(86,1071984270167023791),(87,544996034964373574),(97,631424986680919950936589779111),(126,468418346409599001),(170,222108194734179),(190,436884902009765913),(194,981897982156210240),(212,427876601364160520),(225,130618134431408136),(248,572017632124526614),(249,224307217989731),(250,213861857525859),(251,5704802357),(252,7969862725840342794376),(265,10773389459995748507652),(266,10773348923201055662084),(267,10773348927599370608644),(274,99517413433477),(277,810742502202318980),(278,1026919682631073957),(279,1026915284316102788),(280,1026919682362613892),(281,1026919682631049348),(285,1324083581899038726),(286,1324114368627269638),(292,8560329705974398263431),(296,1035923583082487942),(299,1648386740299874343),(313,140204444541154),(314,4021809092317285990449),(316,16979574848),(318,4685909891720273322016),(320,1806001728584532012),(346,76471494859125663271723153),(360,1067410293070250020),(361,135255970693295),(365,626473226745202394264494555204),(369,4362461201),(381,8633945523490613698722),(384,8633945523490613641361),(393,1819486138784964626),(411,7969961801733610061959),(412,103366241058964),(417,135252682383510),(420,1098994319703179412),(421,69825498677277),(422,12752044182),(426,846776247090651269),(431,53332622827552),(442,9076897086833086128283),(443,396187059518413590742512042052),(457,8633945525139679756445),(458,8633927506343123763357),(460,9335106447525364908189),(470,1135012671898681519),(498,8265100717857529208985),(504,71031513142801415835230294),(506,80273342496835),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(523,11953940565911115702276),(528,116561924366468),(529,125358017388676),(530,10884011393588319059984),(540,12027736550504854511622),(545,126458200178887),(546,1121523314164293729),(547,126457663250566),(548,990910679572062229),(556,15101206595),(561,125906229469332),(563,8120721449),(565,815235655193903188),(567,15053020595190753755202),(569,923326993851793540),(572,932334193106534532),(575,986377388634980484),(577,119860593524899),(595,108312969494662),(611,4021732513529488326700),(626,8523702366),(630,1148538315999994054),(632,981902380739747991),(634,990910129817165977),(640,9003056068993060544676),(647,990910679573102740),(651,9261364524272049627284),(659,9335025395928627650713),(664,999917878962077846),(667,53332152991769),(687,14757823148216879308818),(689,743153319124181060),(740,69824827506767),(749,1008928926910300366),(766,8117535783463230546077),(768,15436906723),(779,1062977070777794724),(782,1071984270166614182),(798,69825498619933),(832,200118431744044),(838,9335097462319832735908),(844,1648378493358686254),(845,1648386740299874350),(853,1144045712428351662),(880,1022438075987951764),(894,972895727750684820),(910,1819523526945357882),(914,9408969986663605567636),(915,448181750020432209419778424899),(916,1144052860663316666),(925,9408938487307757568178),(926,123158255353952),(950,1751936540138848260),(951,382835107532316680),(952,1769950938648330244),(953,1787965337157812228),(954,414377898519330836),(955,1751958533056086060),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(961,747680010039410782),(964,3318031),(966,572011034853392434),(967,1643869942170574854),(968,3350805),(970,69824827367446),(973,3285285),(975,3350821),(976,544992186539229222),(978,3252519),(980,3350823),(981,1769972931565568044),(982,32038858743756181790359570),(983,1783483730447679532),(984,1801471740275482642),(985,1819512527466643500),(986,1842030525603495980),(989,3350833),(990,14352044320389790793794),(991,14499618272979467206722),(992,14794766178158820032578),(994,3219773),(997,544992186538844167),(998,3350845),(1000,129202415255684),(1002,3252549),(1003,3318085),(1006,3252551),(1008,14942340130748496445506),(1009,972894629648474259),(1010,14610298737421724516418),(1011,9187550532977523703905),(1012,47834460610569),(1013,1837537925454839866),(1014,12433582936723997425730),(1017,3318097),(1019,58830852235300),(1020,3219805),(1022,5839020057),(1023,14610240190626971353116),(1025,3318109),(1027,125906229502109),(1028,80273342496875),(1029,756688860172288040),(1030,1026900988382969956),(1032,954843394345042004),(1036,864771401797632064),(1039,138548264091780),(1042,1143994578694602878),(1043,963850593599782998),(1044,684627416702812184),(1045,1008886589873487968),(1046,810728206269186100),(1048,972895731307823239),(1049,657604719426961424),(1053,1053969319149797526),(1062,118209446748295),(1067,15053034108739421585474),(1068,136901815607429),(1079,1031427681311695017),(1080,1098984424098521116),(1085,69825498579009),(1096,135802303979668),(1098,544994935452770340),(1100,1026939476591943827),(1102,116561924366501),(1103,54429382639636),(1104,13429698115552707969092),(1105,3984965149811403989012),(1106,972895730300928153),(1107,864775251229179968),(1108,9187514495383337353363),(1110,544758907138954726934582444164),(1112,454910296977645593),(1114,70730019575680607756501149),(1116,66498779337639292866560134),(1117,1139534415213011092),(1118,3984965149812410720297),(1119,3837377668281373466665),(1120,70428452361209934345814166),(1122,436900846605934617),(1124,1031423831812808851),(1129,1134992872366907445),(1130,6198795141428650868776),(1142,2150098844208105591415719610859524),(1154,2150098844208105591415721020260358),(1166,1026915284316102793),(1168,73752887527039391577047177),(1170,1117012568181407864),(1172,887298197302730884),(1176,1116976830361927800),(1177,1044962122311188646),(1179,1116972980930379896),(1181,1044962122311188649),(1183,5111776360371108715396042048372884),(1228,56631157776466),(1229,51682885672982),(1230,6383316631413488566420),(1231,69825297276990),(1232,468429892288651341),(1233,382838957232504857),(1234,9002880402216092672153),(1235,463918594938707976),(1236,66498963579883003948712076),(1237,51682885394454),(1238,50583374045204),(1239,9408839395470833500310),(1240,436896998315434013),(1241,130304208306228),(1242,16443154552),(1243,495453140528439366),(1244,8117540287063797440665),(1245,274854729019115366590001463342),(1246,468429892154327076),(1247,869298644078583836),(1248,544758907139085345617897300116),(1249,572017632124526662),(1250,6863004042621361627236),(1251,8412724170455587283040),(1252,75867068865325044331724948),(1253,689132662241525788),(1254,1139516820744937641),(1255,16712114228),(1256,136905574121688),(1257,9150274193224595308596),(1258,553999935549767716),(1259,139104663568468),(1260,139104663273524),(1261,9371635122109512581172),(1262,262470492037476332793191841836),(1263,1148549309102653602),(1264,17614380554934974967580569644680159253),(1265,1098981675319402643),(1266,1098995419684708499),(1267,846776247359185044),(1268,135251876823103),(1269,75264709114048806460637334),(1270,123314344747336099095494722),(1271,140200484683926),(1272,104464947265671),(1273,135252682129555),(1274,468429891147554852),(1275,135256373248150),(1276,9335025395928627650708),(1277,134153036538004),(1278,85771571437601),(1279,1053947328648847525),(1280,572010484829126688),(1281,1071984270166769830),(1282,1071984270166769833),(1283,139100368904340),(1284,9335097462319832539309),(1285,104465350074518),(1286,98409847750676),(1287,1148546560659128482),(1288,725165861937872960),(1289,127554691555464),(1290,47834460618772),(1291,69825498669118),(1292,14161330326),(1293,140199679279254),(1294,135251071516723),(1295,46733808001044),(1296,1144045712428294318),(1297,69823350931481),(1298,118209446723734),(1299,468427692862652424),(1300,1143998428126150782),(1301,1071984268623085677),(1302,9335065929424987373764),(1303,7969714102104837128325),(1304,74357940935341591244529842),(1305,45633759518740),(1306,3837386693623106936873),(1307,53332622934081),(1308,69823350833184),(1309,69825498456112),(1310,9408947493957323702462),(1311,2150190453584585897409895756611588),(1312,9335106447525834768546),(1313,16913473600),(1314,16711352344),(1315,136901345706132),(1316,572010484829143110),(1317,55531511914578),(1318,572010484829167686),(1319,62871706505693199774892168),(1320,14942159953224739758086),(1321,106113342095388),(1322,14905446628855839596585),(1323,9224471042172615540923),(1324,69823657410009289765077124),(1325,9076897086833690337467),(1326,77077654932437604500783254),(1327,139100368904325),(1328,436895898602479645),(1329,90713266470932),(1330,454917442998018089),(1331,53332622442513),(1332,8634058124478226407589),(1333,9003056068993060806852),(1334,1148555905367113890),(1335,47831507533849),(1336,53332152754201),(1337,97311141625888),(1338,83015275585544),(1339,454892702174330888),(1340,454892702174330905),(1341,136904567349401),(1342,55531511914516),(1343,53329065615380),(1344,454902049835130905),(1345,69825498677280),(1346,468429892288561160),(1347,76773873955536453938405523),(1348,134153036538020),(1349,1026919676791791668),(1350,314473646127153998484904353836),(1351,1071986469256175665),(1352,76170776109298042581254292),(1353,74357940935336641831592114),(1354,8634116660276118233255),(1355,136901277777972),(1356,62871263824369476659413128),(1357,1099004215777730733),(1358,136902083592256),(1359,554002134774620228),(1360,468412848717242393),(1361,134705677934742),(1362,7084401004151520624668),(1363,17047691390),(1364,2039934),(1365,75318694191124),(1366,9335151507164830122148),(1367,382843355278901268),(1368,1098981675319574661),(1369,1098977826827509908),(1370,382835108740366361),(1371,71333560125763489279221905),(1372,66497856775238581375606917),(1373,9335097462319832473764),(1374,864776896871931929),(1375,69825297104947),(1376,436895898602676292),(1377,9297861628023502684180),(1378,126455112474729),(1379,1134992874514653269),(1380,47830903496724),(1381,109407917236249),(1382,9371909852130196578344),(1383,436900846605959197),(1384,53332152623124),(1385,83019436843078),(1386,454892702778163205),(1387,8560320698775009263749),(1388,22542136057878),(1389,572010485164728352),(1390,238708374114467845),(1391,16711843924),(1392,117661570228358),(1393,62870636653085369849487502),(1394,135252682129459),(1395,7674624745369370738828),(1396,136904768676053),(1397,8449599696438547349637),(1398,9224480056518695886995),(1399,62870046267194771252543621),(1400,16711581748),(1401,88517196365904),(1402,1121531562716471449),(1403,9187586568371679453337),(1404,382841706011574301),(1405,81919790981202),(1406,53332622934045),(1407,127005539770518),(1408,999917878962200729),(1409,53332488675393),(1410,53199193175658590463164552),(1411,55531511930965),(1412,9298023808193998979227),(1413,83018967040070),(1414,292766963879641105),(1415,1121531562716496053),(1416,69825498677313),(1417,623995531359238162279860240532),(1418,53332488675353),(1419,9003056068993060806820),(1420,3837386660635610390535),(1421,53332622385169),(1422,9002984003701568995476),(1423,69827176357953),(1424,486445941139071012),(1425,999917878961823879),(1426,13825794191),(1427,69823731201487537983512728),(1428,117658684162199),(1429,69825901289494),(1430,4058752127208035762198),(1431,7822122132367738052740),(1432,139650863194285),(1433,117657945956485),(1434,16443228326),(1435,9298023809294114586780),(1436,74357239914028594649227462),(1437,9408893417772754944150),(1438,9003024536098215329940),(1439,9076811514592278274246),(1440,118761685827731),(1441,468429892288282644),(1442,1117010915222388856),(1443,73752924596188818204934349),(1444,869298644079460514),(1445,135253286338695),(1446,66497856833789775383339156),(1447,314470321470415540720478142508),(1448,3837386689776091447334),(1449,9335178535360133824573),(1450,8486452625797618516102),(1451,7969745628951496278151),(1452,73752444805181622010978437),(1453,14429741209),(1454,74357424264355398253084825),(1455,9076838540034976899143),(1456,139654889914463),(1457,75566940623003356736667826),(1458,135251875913751),(1459,972865490711134341),(1460,1121531562716602584),(1461,127006345150639),(1462,56631157776406),(1463,140200686010534),(1464,9076811516241478590614),(1465,887266307975430180),(1466,9076843046387409870919),(1467,8302003195060381991048),(1468,56630687973398),(1469,7969952809929397239961),(1470,69824827531286),(1471,124807187701924),(1472,73753035317174659844440212),(1473,968391031027835033),(1474,1067447680156934276),(1475,9408911461862038323366),(1476,9408852906269715513494),(1477,1040457422433992870),(1478,468418346275381265),(1479,1058430035206070357),(1480,127005539614855),(1481,1144019871287713966),(1482,9298023808193663434908),(1483,1031423832416747653),(1484,135252078354582),(1485,76473819410092127646138518),(1486,495453140528439334),(1487,127006345175190),(1488,468427692124086289),(1489,9408852906269715611798),(1490,11141300287),(1491,15101067328),(1492,8302030247444471775368),(1493,135251876954175),(1494,9408893419422022385814),(1495,981897982155816976),(1496,56631627538470),(1497,76775866442597092035838100),(1498,140200686035094),(1499,609140252142192199291855085715),(1500,136901949825159),(1501,1062977067220328529),(1502,9076870068535266418886),(1503,73752444949314401467441285),(1504,9261364533069014925476),(1505,138553766617157),(1506,125355601207437),(1507,136901815607460),(1508,136901949825174),(1509,69825901289497),(1510,69823350931488),(1511,292763116058705949),(1512,127006345150630),(1513,1148522370530746503),(1514,69823350874141),(1515,468429892825489444),(1516,1035926876180766772),(1517,14647138180723541983236),(1518,1144039658134085701),(1519,959366238378991749),(1520,1098977826223325317),(1521,8301827550826086908040),(1522,1144039658134380649),(1523,1026937271394050132),(1524,7785287196512965771396),(1525,121510263562405),(1526,1026919679208005684),(1527,138553766912105),(1528,1071984270166999209),(1529,140203236565161),(1530,4949452701289053749914950640992326),(1531,73752887684684622807072900),(1532,7047444454062500708488),(1533,4949472510446778586668704984178836),(1534,564567155771003225575670390932),(1535,262468981064678267941168398340),(1536,454914145603788825),(1537,56826191711672146827321412),(1538,382843355748802580),(1539,144131132672245765),(1540,53332421550112),(1541,17614319707706164455336192668613386246),(1542,56630687506451),(1543,959366238378950809),(1544,53332421550148),(1545,572010485097168925),(1546,572010485097603104),(1547,9335151496716247924893),(1548,7084364959959796064320),(1549,46731391868947),(1550,121502545199136),(1551,21103644601263457654040081686669410348),(1552,9076798001594171441302),(1553,32038784983802034472189980),(1554,207993875794555023565875363844),(1555,887303695062114436),(1556,50583642480708),(1557,959366236432547907),(1558,9335025395928627847325),(1559,128106796458149),(1560,604185167070210948325298184340),(1561,76473782561670216627486877),(1562,1144034165945630846),(1563,69827176415291),(1564,14647097636780345917465),(1565,130306356584580),(1566,9371914346387263750270),(1567,495453140528414807),(1568,564567156693471044646867304605),(1569,69827176046639),(1570,6174711875),(1571,69825296998447),(1572,91883048187080092137390096),(1573,16913014910),(1574,81915763957768),(1575,1098981675319459988),(1576,83015879622681),(1577,1135013221117378686),(1578,1032256),(1579,4021795574921199894572),(1580,207993875794555024665588318212),(1581,9371972879434899955794),(1582,486445941139406933),(1583,4021795574921199894577),(1584,32038895664264827462058000),(1585,3984965149810598518789),(1586,200118431744049),(1587,105011884277854),(1588,3837107435808439205893),(1589,22542136057876),(1590,58830852235332),(1591,571992890025566240),(1592,69826370846779),(1593,468427692124020744),(1594,869294244891885596),(1595,138552894742660),(1596,495453140528439383),(1597,1026940575633997924),(1598,9408979022453182972082),(1599,53332622934041),(1600,468430992672219143),(1601,468430992873758767),(1602,382828510462550021),(1603,486445941273698340),(1604,7121258459652959781012),(1605,468430992672809039),(1606,139103522553920),(1607,106115557138460),(1608,139101174407316),(1609,200118431785009),(1610,486445941273698372),(1611,468396903785332761),(1612,69825297129531),(1613,119687567288490562035482690),(1614,139101174407332),(1615,3837377684776262672452),(1616,5111771402567281864138860839272596),(1617,17614157431096058850378155918396276740),(1618,548928),(1619,16443154516),(1620,1148555359436914878),(1621,9003002018100078477460),(1622,1032299),(1623,3837377657284981891077),(1624,54432000286740),(1625,468400752277356569),(1626,3837386693622905561120),(1627,118210252152982),(1628,9298118379386046660742),(1629,8670839006689625956452),(1630,972895727079120967),(1631,423386199231766547),(1632,1783486482179801134),(1633,1144020420103487504),(1634,106115557138606),(1635,8301741982433502462088),(1636,1787985130246430726),(1637,1837529677708247086),(1638,117110941851805),(1639,1108013067185963183),(1640,981902380337037398),(1641,14362878038),(1642,69826371108929),(1643,17114792056),(1644,292768064599228445),(1645,5132053815798301307210009802981533),(1646,108308875231240),(1647,136352394887288),(1648,468429891281420293),(1649,53332488609824),(1650,139654888955999),(1651,9187505472788638302376),(1652,604183655728356383366185123981),(1653,9371914347487110922366),(1654,4949487368146208612756414021615764),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1657,572010484694515741),(1658,134153036538019),(1659,9076798001593969721415),(1660,9076798001593969074199),(1661,609136625549340423124380074134),(1662,436895898468089885),(1663,7674633752568625479820),(1664,7859209291242790887558),(1665,73752444949314404689027219),(1666,47834460635158),(1667,66498484090639526938181777),(1668,468427692862636064),(1669,954862087519248519),(1670,17593863946247),(1671,9408911461862038323398),(1672,130307430326404),(1673,163423802254450953630540414980),(1674,6510207008),(1675,3837386691975785865248),(1676,11215841098488600633360),(1677,468430992672694351),(1678,9187523500931043066009),(1679,1148545463832068262),(1680,9408902454111483855017),(1681,1107989973884592297),(1682,6510329873),(1683,116004651442196),(1684,436900846606229533),(1685,12752044055),(1686,9002857884217955819673),(1687,9187451443338951557268),(1688,122604070322238),(1689,6678478043542895001628),(1690,3837386693624382267400),(1691,126457663250569),(1692,609136020865042665328319053961),(1693,9076770959651415163015),(1694,9076798002144061571225),(1695,7969808679346279424133),(1696,10773348927599706152964),(1697,126458804101254),(1698,609136020532996765652402487430),(1699,74357424381469331744276614),(1700,7969961813278951940243),(1701,68916630846258663591714948),(1702,139099495727144),(1703,972865490711117959),(1704,8301994206003069091976),(1705,73752887527039391577047172),(1706,76473782561666368001245357),(1707,9003002020299101733012),(1708,959370086871089300),(1709,9003056068993060610221),(1710,117110136447109),(1711,53332153073729),(1712,9003074085041173471396),(1713,5903665252851260727429),(1714,9076770979996407218326),(1715,9076653866057747701847),(1716,1035923583082487959),(1717,4021795574921199894565),(1718,2150168177918503742550628370685956),(1719,1031430430090764457),(1720,9003002018649834405957),(1721,468429893161099300),(1722,9003024538847128756372),(1723,436900847076040773),(1724,999917878961578119),(1725,1031423832416821381),(1726,69826371084375),(1727,52232909922324),(1728,69826371051545),(1729,139652338819167),(1730,75566940623003906559590578),(1731,9003002018649834406021),(1732,1031449123063652486),(1733,614083547715527965501539106936),(1734,9002898420463094104198),(1735,9187271275161513533573),(1736,29139004497942),(1737,436878302859436054),(1738,50033618206745),(1739,887308094182588581),(1740,4685909891720541642781),(1741,8302025742199402438809),(1742,549711876332749477534313398420),(1743,9334917296341484306460),(1744,88859885128367218314510342),(1745,127008962560169),(1746,1031427680908943508),(1747,69825498636355),(1748,5839020054),(1749,2150175605558518084890695901233196),(1750,544974042382540808),(1751,544991085618315332),(1752,8523368657784919343254),(1753,981897982155882520),(1754,382838957635182617),(1755,69824827367449),(1756,792726454291046533),(1757,9335178530960543547549),(1758,9335065929974743187604),(1759,9076770979996205965462),(1760,8302007716801951219860),(1761,1144037465621479623),(1762,9002984002601856114836),(1763,8707908164912011411631),(1764,292768063391268881),(1765,1121499673456427156),(1766,47833118089224),(1767,9076798002144061571207),(1768,8191327264457945694343),(1769,53330676531248),(1770,604184865318429938479590047876),(1771,74356907868128918665224327),(1772,53332622811168),(1773,1135033556243505174),(1774,1139528917520195737),(1775,720660063086247957),(1776,9002826357370961207429),(1777,1040457422433755271),(1778,968373436022988947),(1779,9003002018649833898131),(1780,8302007728900203028615),(1781,9003056070092773687460),(1782,6979870728),(1783,51682885672985),(1784,9076798003793396162695),(1785,1031423832416878740),(1786,572010485164253209),(1787,614085967227608350223638904980),(1788,1013431976379072665),(1789,122602056712224),(1790,436884902144081949),(1791,125906229428372),(1792,12839352759550854438940),(1793,53330676531260),(1794,1107983376009314367),(1795,9076798003793396162710),(1796,1139527816666587289),(1797,609136625549358436973200851078),(1798,572010484829167638),(1799,972895727280791687),(1800,4501446951832146714645),(1801,1044931881915850887),(1802,83019436843090),(1803,136904567357609),(1804,761196308224704647),(1805,968378385436033174),(1806,1108012514678292649),(1807,12876304794493026664514),(1808,752158319288533062),(1809,140200685912214),(1810,1144037465621381325),(1811,136904768659609),(1812,98410317651988),(1813,1031423832416788613),(1814,53332622835737),(1815,609136625549358436971187585158),(1816,109411541114962),(1817,2150165702038314504837535380291612),(1818,105007723020320),(1819,1144037465621504206),(1820,1107991623152033961),(1821,9187437930889862357145),(1822,572013784035156053),(1823,9076770979996205891737),(1824,69825498456124),(1825,292749920375586836),(1826,35738289143837),(1827,17282053276049279143041953820531924996),(1828,1148541614467629209),(1829,21103746020740325405992512624756146180),(1830,9076870068535265902742),(1831,1139510222869700741),(1832,103912372183072),(1833,851250155071479837),(1834,130857387729065),(1835,138548129570897),(1836,344406301565089253857095276144866987581590),(1837,1071984268623061157),(1838,32038674249289998237229062),(1839,468430992874053668),(1840,1008926177124515936),(1841,262470492037476332790507159556),(1842,468427693399597124),(1843,122060287959187),(1844,454892702778335252),(1845,1044931881915957381),(1846,954848886466486293),(1847,8744747577974843482260),(1848,67103352950413652806238343),(1849,118211661512857),(1850,549710667369995814319500083332),(1851,247617931981227830882779701269),(1852,47833118089236),(1853,14647012045846229434372),(1854,119687567288493311217205314),(1855,1648378493358686257),(1856,631424986976139924156146090146),(1857,2150158272886700103058918511525892),(1858,3726548576803800514580),(1859,581890155665540937905726586905),(1860,1099007517265797332),(1861,1058452027183407209),(1862,117661570228361),(1863,9076870067985376362662),(1864,3837377660034230853640),(1865,135802303979653),(1866,1108003717779865753),(1867,972895727750684807),(1868,68916815426303677304217637),(1869,972865490711109768),(1870,129202885156996),(1871,13745371881480),(1873,382835107062530056),(1874,69825498677328),(1875,135252682358823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755682,get4 s2755682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec38783151d4d 0x191c130825f0416 0x1e603c88e09d43 0x7a4753c13d02dd) (w 0x1ac03c88670a82 0xb741f889691d42 0x120466888e107d2 0x1e665d847708fa)) (q (w 0xfc61a78d6906a1 0x3a4a668cc9d1319 0x2d74668822f198a 0xfa41478289062a) (w 0x35a665d86030c3e 0x32ec32382dd1d0d 0x80c6684e8791c2 0x12046b48db31d0e))) (q (q (w 0x2caa668c47708fa 0x96c11a834d024a 0x264432383e905ba 0x32ec10580790ea6) (w 0x1e666888fb11c2 0x2b62595c1131aa1 0x1c3c3734cbb8376 0x334633d867d09ce)) (q (w 0x1e26a8c6fb062a 0x19744bf4079860e 0x1d9c4b44d6980f2 0x19ec33c8d690fce) (w 0x280a6b4c07912fe 0x1ed46654e87884e 0xd5c2138ad29997 0x26346dd888895a7)))) (q (q (q (w 0x185474c88fa9d27 0x18e430e86c90676 0x97c13082350406 0x3a2c18388e100fe) (w 0x19ec33b867905ba 0x36cc6b4898907da 0x25fc23b847d0902 0x39821f6c6b700f2)) (q (w 0x3a4235bc7670fce 0x190432b8c7b00fa 0x31ee240847d08ee 0x18e44ba86c90c29) (w 0x98411a82030416 0xb74745807d04be 0x23841858baf0cee 0x25fc35b8989060e))) (q (q (w 0x11f4240867b00f2 0x184a35bc67908ee 0xa246b4c6151b2e 0x2eba6d9c67b0cee) (w 0x11dc16e830b18f6 0x1e44bf848108fa 0x17343a0899098f7 0x59a745c5250b5e)) (q (w 0x3a744f94e998216 0x31ec47049f38fa2 0x97a35bc3070d6e 0xb741858baf00fa) (w 0x8d4240847d08ee 0x2f44123864111c2 0xfa435b88fb062a 0x3a2a5d7c07912fe))))) (q (q (q (q (w 0x256c5d78637084e 0x1c341a18125027a 0xfa433d86790cfa 0x23ec1f6807912fe) (w 0x16ac39740798d6e 0x19f44c687610dea 0xfa633b848108ee 0x28e21f6c06316ad)) (q (w 0x40c0b644778366 0x1d744c64481826e 0xb7451d89908b57 0x1e448985ab12d2) (w 0x1ade3a2898c80f3 0x6e451c407980f2 0x2ebe03f8dcc96af 0x185263dc3151a95))) (q (q (w 0xa4c1478975138a 0x2fc2149c67b0cee 0x28b24e2c67b0cf2 0x139c6c34a2d89ce) (w 0x27125f8c5990de6 0x2dcc28a4d4b8cbe 0xdec1c28e9296e7 0x3812745c6770cfa)) (q (w 0xc541a74e93824a 0x25d437c82929d43 0xf402089a88527 0x3aae16389dc9d53) (w 0x1ed2756c0ef1cf1 0x27b4757c37d0706 0x3ace4cf89989d63 0x3ad61878311147d)))) (q (q (q (w 0xf8275bc77319e1 0x136c4cc4eb983a6 0x3af63ab898c9d77 0x25a275fc6f70c29) (w 0x103451a45ab8b56 0x2d462178b509d83 0x267a761c5af0bd1 0xcea5d2c125174a)) (q (w 0x5a2762c6c90db2 0x34aa69bc5351a6e 0x6f41f14d2b8762 0x375e0338dd69d8f) (w 0x25fa764c067088d 0xca41f14ecb8c92 0x3b3e07784fa9d9b 0x54a57bc70115ed))) (q (q (w 0x16e42f44ed1838e 0x3b56087816a9da7 0x13f276bc20b0655 0xec450b4ed9881a) (w 0x182410986049db7 0x3b7637b8cd08427 0x244c76fc75f1319 0x16f434987329dc3)) (q (w 0x1dec3ec84169dc7 0x13842e1851e9dcb 0x1ddc4074ee7885e 0x81c1728260901f) (w 0x1fb63f684cc9dd3 0x17ec3e5851d1b41 0x83420a86089dd7 0x8e421b87a09ddb)))))) (q (q (q (q (q (w 0x117c24685f09ddf 0xdec5114ef18992 0x17042f685790e5e 0x19f430f866b0de2) (w 0x3af43a289910cee 0x25a44338ee103a6 0x29da779c98d0eba 0x318c47d8773009e)) (q (w 0x16e46788c57012a 0x24bc33685b30b7a 0x25d4060865500fe 0x31ba2d9cebd1312) (w 0x1c5c3f08c1f14aa 0x32642f784c5151a 0x195c4ba8ee90b66 0x24bc3368ef312fe))) (q (q (w 0x54c0a887451322 0x238403f86551de2 0x3b840e98ebd1312 0x26343ae896910ce) (w 0x1440168eb68b67 0x130c07e845f0bde 0x30477885b30d72 0x1fc32a815102a6)) (q (w 0x1d744c8896903a6 0x19dc33686790e8a 0x219c7708079125e 0x23844c68ebd1312) (w 0x104401586088b67 0x54c3e580c10ee6 0x3af44c4892f02a2 0x37427e4eb78bf6)))) (q (q (q (w 0x24bc3368bff081a 0x33de3878cf69de7 0x3bd63d281251b42 0x23ec44483a91b75) (w 0x3bd40a680db01b2 0x1dcc779894b09ce 0x33c475b807500de 0x24bc33b866d0cfa)) (q (w 0x16e44ad85af0bf6 0x102c64f85f09de7 0x33444ad4ef58992 0x252c4cc830d0de6) (w 0x156c60a85590d8e 0x11446d04cd18bda 0x1f943d38eb700de 0x3bcc2f78cd10fc2))) (q (q (w 0x19b42fd8d171dea 0x33460e9898d125e 0xcac4ad830d1db9 0x80c2f78e8b0b72) (w 0x3a2430a84c311f6 0x199437886b90526 0x19ec33b867912ea 0x352c4bf429380f2)) (q (w 0x2644129829319a2 0x1d744b481d30e8a 0x193c1494cd1931a 0x26444b481d319a2) (w 0x3af44c487450eba 0x219c77085b3131a 0x16ce1da8c708527 0x1dea433c07f08bd))))) (q (q (q (q (w 0x2b824b4c129025e 0x2bfc2234cd180ca 0x3a262c085f09a97 0x1eca75bc70b12fd) (w 0x143a76ec3b9076a 0x12ac2374ef3806e 0x2bae08c8aea9def 0x2e3c74e8bdf1295)) (q (w 0xfa25c7c3150526 0x1bd41cf8e09134a 0x36aa5efc3150526 0x285c17282df1bb2) (w 0xeec51d81c11abe 0x16e464c892f0cda 0x132c4214dab8b56 0x36ac4c848438bde))) (q (q (w 0x2f7c4c64dab91c2 0x3aca5efcdab1226 0x16ac2dc8dab8776 0xc545c78aff12fe) (w 0x37da5c7cbdf1322 0xfa40ed8e09821a 0x252c4cd8125198a 0x2f7c5c7891307ca)) (q (w 0x14642ef8293051e 0x3af42d589910b72 0x2e3e20688be87d3 0x27725efc6bb0c55) (w 0x311c6ec8e9d894a 0x357c39c8a170706 0xeec7208a3b0382 0x16e4497866d1932)))) (q (q (q (w 0xfa447d85ab1322 0x26a604c89a887d3 0x36ca1f4c3e91dc1 0x1adc1f44db38de2) (w 0x3b860e085aa87d3 0x5b277cca071319 0x39042d54efb8226 0x3bf635b89131322)) (q (w 0x3bf277fc1b5159d 0x43477c4efd9dbe 0x252c7708acf1112 0x256c2d582931aa2) (w 0x3a1247dc8fb07d2 0x131a6a8c20b081a 0x18fc11a825b05be 0x13e44f08581084e))) (q (q (w 0x182c4bf86c1113e 0x82c2068ec114ca 0x24bc33d866d0cf2 0x285c5a7466d8b56) (w 0x195c4c8897f0e72 0x17a41e984c90e8a 0x1bc439785790bda 0x24bc33b867d1b66)) (q (w 0x19b233bc5ab06f6 0x19dc4ba8ec11d6e 0xe0c19083e912b6 0x3a2c4a5898d06fa) (w 0x244c47088fb1dfa 0x9941868a628cdb 0x21c03c8245109a 0x42c07f87d10526))))))) (q (q (q (q (q (q (w 0xfa44ad829301ae 0x19de48983851112 0xa4c1a6824513e5 0x111c39f80c28cf7) (w 0x35457f8353150e 0x19f43e884ef063a 0x19ec23e828f0cf2 0x199411940c38e1e)) (q (w 0x21c1228e1304ca 0xc8403c82890186 0x76442140798526 0x30e2d58293035a) (w 0xa4c03c808d02cd 0x103c27f40798186 0x256c33b80788187 0x3bf41c2888907d2))) (q (q (w 0x4f4336891311f6 0x1e61f4895b0526 0x1e2144c6f913f5 0x307428740799dbe) (w 0xa4e0ed8ed4851f 0x26421f4c40d1379 0x16ac03c85c10d6e 0x11f60ea8dc880f3)) (q (w 0x16ae57c86c514c1 0x262403c865511c1 0x2714765466d9d7a 0x3af44c480790c82) (w 0x3dc3b940798cda 0x19de029825e8cdb 0x19e61f183871db9 0x266c28f80511a25)))) (q (q (q (w 0x98233dc00509b6 0x1eca33ec025041a 0x1de4160835b053e 0xf841f1825f04c2) (w 0x1ade0a38149025e 0x25a43bd84370a45 0x97c0248d048e7f 0xf6a3e8c239086e)) (q (w 0xd76189836306ba 0x104c27c88570c09 0x148c25485610fca 0x3b426d86b71336) (w 0xd74363867501ba 0x136c39f87790ee6 0x17ec3e880dd01da 0xf8c1ad8c2286bb))) (q (q (w 0x51c774823707c2 0x24b46d487e90f42 0xd76074835d07f2 0xd8e2098c9f09f1) (w 0x19d413f87b10d8d 0x1e84255869a84ff 0x319444a8255173a 0x158664188171046)) (q (w 0x1ecc23785c31931 0x9545ce86710d26 0x205c2b08c65112a 0xb7c172873f0ef2) (w 0x1d7449c45619dde 0x3b42b085c39246 0x136c2fd836301ba 0x15862ad86c686c7))))) (q (q (q (q (w 0x1ade3e088010b11 0x39e239fc4690b11 0x34d21aec32106ba 0xd8c1ae47b180fe) (w 0x1b433b435d9cf2 0xd8e4b4877b0a46 0x9ec160838f07b1 0x524774825f047a)) (q (w 0x242fb438f828e 0x155c1c7899a8cef 0x1dc423787c70f46 0x2a0421884290ee6) (w 0x103452589a118da 0x136c3fe83631162 0x37407680e90642 0x9fe339827e871f))) (q (q (w 0x10a43bd87f50999 0x10344d08a810862 0xbac06e80ed1162 0x16bc33b47c1871e) (w 0x147c2bc845903c2 0x311449188791072 0xe3c17587c107f2 0x328a1c7c0e909b6)) (q (w 0x10c44d08c6d0aae 0x136c458840d1496 0xe3a22cc4a901da 0x1f921aece7906ba) (w 0x37642f684a10af6 0xe3e26d85ef0a3e 0x39f44f689a10be1 0x3413f838f0b6e)))) (q (q (q (w 0x136c09789690ee6 0x74c56c838f83a6 0xff439388788cef 0xc841ae867707ee) (w 0x37407680e901ae 0x36dc473435d9cf2 0x19de46c88e50e8e 0x104c27c472786ba)) (q (w 0x16c43bd89ed08de 0x266c291804d0b6e 0x1c9c0e9838f02a2 0x3741ae88d111be) (w 0xc8426d8e7901da 0xe3e1cf8d9e86bb 0x97413082b90479 0x5344b489ec8e4f))) (q (q (w 0x136c27d85e30b6e 0x1f4626d8ed88f83 0x148c3f4c05304b9 0x1c9a3fac12f00da) (w 0x1dc429187a30292 0x3b426d87f508b2 0xe3c627445981ba 0x3a406b89170dea)) (q (w 0xd743e884590406 0x80c63a8def0f62 0x1f4406b80e908b2 0xce222ccdef0f62) (w 0x35c0748203137e 0xff448184fd0c12 0xd7426d845907ee 0x23643a98acc88b3)))))) (q (q (q (q (q (w 0x233c28c8def0ed2 0x1cca1aec45906ba 0x25ba22cc72f0e2a 0x9c411e47b18eba) (w 0x1c9c6a0821704be 0x2006369863a8ffb 0x210e23787a90e4d 0x4b4444c07f029d)) (q (w 0x13e424385f091c3 0x35043fa48fb93da 0xd8e3cf83630ef6 0x1e6c00682170fe9) (w 0x1b1a10bc27704fe 0x122443342778e3a 0x36a41b1821708de 0x136c19080ed01ba))) (q (q (w 0x148c254855709ee 0xd74470812d1bde 0x1e743fe421789b6 0x1c763b887790f46) (w 0x24443cdc40908dd 0x13e41908da906c6 0x85c5d784db1b2a 0x238406e80ed06ba)) (q (w 0x136c09685230952 0x17dc4b342179bde 0x258c3aa897a86c7 0x9746a0825e8feb) (w 0x24b61ce89fa9227 0x17343fa86f914a6 0x85c2dd80e901ae 0x85e1ae8def11c2)))) (q (q (q (w 0x1fd6291844d029d 0x178c497c02902a5 0x136c27e84fb0f82 0x136c3fa84fc8bc7) (w 0x233a3fac12d0f83 0x11ba33bc2170cee 0x544026877b11f6 0x233c33b81d30b62)) (q (w 0x37407688df11a2 0x136c29184a90fea 0x19de10b812d1336 0x35c074892d10e5) (w 0xd7446d86f90fea 0x261210bc2170cee 0xd761a9870d0e12 0x19de52a867907c1))) (q (q (w 0xe1419846799932 0x1f22496c20b11f7 0x1ce2140c38d0502 0xa8c34047c98c4e) (w 0x16224adc3311297 0xd8c237446d88da 0x54c26184a3035a 0x25a403f80fd0a9e)) (q (w 0x16bc0a285190a3a 0x35fc27987c107ee 0x13ec27e848d0af2 0xd8e6f7871109b6) (w 0x23fa189c7790625 0x2ebc474454f8ec2 0x153c1b1821701de 0x85c1b180ef11e6))))) (q (q (q (q (w 0x32140d0814e86c7 0x37bc1b180ed00e6 0xd8c2dd8dee86c7 0x1ce42ad8ef686c7) (w 0x153e3bc8edd0e6e 0x1fd23e0ce79119d 0xd8c46687f581de 0x1d1c4354217842e)) (q (w 0x25d642f836390da 0xc541ae81fd1759 0xe945fe497f80f2 0x4341ce8bfc9313) (w 0x188e31186c6931b 0x1f943cc87a50ff9 0x1ea43fe49918f7a 0x26f60868a068ffb))) (q (q (w 0x1e643fe49bf90ee 0x26420f9c1f503e6 0x3140f986c70ab6 0x10a473141f38e3a) (w 0x10a40f941f5881e 0x14424684db081e 0x147c0f9cebb089a 0x265a3fec99b09b6)) (q (w 0x2ed44c8c96f0ec2 0x27147118900938b 0x85c00287fc938b 0x1f4426d84fb09fa) (w 0x27863a8898e8ffb 0x1ff63fe896709ca 0x245a2a7c77b0a9d 0x8dc4ee49bf937e)))) (q (q (q (w 0x33243d749f3886a 0x2e764de888e94a7 0x23a21b0c3610d8d 0x10340f94c1d937e) (w 0x136c28f8217000a 0x1d2443641f39336 0x76c4c64c4f90d6 0x31b61e38350931b)) (q (w 0x23e44c589bd110d 0x1ff42c181f310ca 0x85c26d84fb09fa 0x1ff64df885483e7) (w 0x18ea443c0791735 0x319c1a84b9b849e 0xa52633c6d30e2a 0xd4c1e183c503fa))) (q (q (w 0x398a63ac07906a2 0x327e079857f0b0e 0x982634c02518d1 0x243a664c0250056) (w 0x2ecc64f870d086a 0x244406b80050ffa 0x7cc06081250dea 0x266c26d851f00a2)) (q (w 0x341648b82170e62 0x1e9439383bb0f91 0x97416f82e50f5e 0x144012802b1992) (w 0x5fc0c18bcc8f93 0x139464c87c91a26 0x7cc10b80051a0a 0x266c26d851f00a2)))))))) (q (q (q (q (q (q (q (w 0x341618a8a1a8307 0x265a4bac975173a 0x8d44ba8d359a0a 0x19ec012802b04ba) (w 0x327a4bac99b024a 0x3413f8d7f8852 0x304002897501e6 0x266c26d851f00a2)) (q (w 0x19d433986c692eb 0x85c0c189749b3f 0x2e74436418383e6 0x34d40928d051b53) (w 0x1e8c3934d35824a 0x2234144898c9b67 0x21ac2bc80d7191e 0x324410b832103e6))) (q (q (w 0xc840c181f301ae 0x1d7c4c58d7e8513 0x30428f80510512 0x1426d899b0306) (w 0x60e19081f3042e 0x243a144c1b30cf1 0x1cc45d9870d085e 0xc8413f82890dea)) (q (w 0x1440068779024a 0x30406b80050a3e 0x60c27c802d1a26 0x136c28f8051000a) (w 0x85c19081f31336 0x9fc14489168cf3 0x147c028800d0ef2 0x19e4002899b09b6)))) (q (q (q (w 0x60c27c802d1a26 0x1419081f30182 0x136c28f8051042e 0xb843d746799336) (w 0x7cc06b8c9085c3 0x1c9a4c6c6790642 0x384e12a8d7f885e 0x384c48986031785)) (q (w 0x4940f4816700d6 0x136c28f805109f2 0x2f0a709c96d1336 0x1ac13082031bfe) (w 0x25b409281e902ce 0x1e8c27c83211c26 0x21ac3bc879d0ee2 0x266c26d851f00a2))) (q (q (w 0xb433c898d000a 0x136c4cd80c109f2 0xc840f980d7042e 0xe0c19841838306) (w 0xf4455f4679840a 0xbc197833104c2 0xb143d7498d8052 0x1ce4194838304b6)) (q (w 0x1de452a83bb07b6 0x1407b80e30ee6 0x12344c6854e9c27 0xa222a7c4fd0cf2) (w 0x143e48d130ef2 0x23a464c80c100a2 0x60c10b81f311f2 0xa264cd84db0a3e))))) (q (q (q (q (w 0x1f26102829b0661 0x1eba4c6c719186d 0x11ba61bc7c9188e 0x1ce439b84ab0e2e) (w 0x81422682609c47 0x30dc71183bf0f5e 0xa741304c37931a 0x13f42468c369d0b)) (q (w 0x1443bd877309f6 0x144cd84db0a3e 0xf443da8e22986f 0x12ac35b4e8b85be) (w 0x3ade39b87390e2e 0x1134217823d04bd 0x3adc1dc87af0f4a 0x3264745caf91d16))) (q (q (w 0xc44745832c9d7b 0x242c64c86790a9e 0x147c02880050eba 0x13f424684e51336) (w 0xe32745c4db09f6 0x3b2e30588bf0546 0x1e3276acc991c25 0x103420481f51cee)) (q (w 0x242a3c6c0e309b6 0x1394745875d1daa 0x147c02882170512 0x1c72144c99b09b6) (w 0x228a38ec02d081a 0x35fa451c20b12b6 0x1dc43d1895b889a 0xa263af82889d17)))) (q (q (q (w 0x60e144818311fd 0x147c0288ebd122d 0x13ec27e848d1336 0xc4419684e509b6) (w 0x141048205186e 0x153c48b4ebd89ca 0x139475e832f0622 0x266c28f8051000a)) (q (w 0x266a75ec4db09f6 0x15fc1c64ed58262 0x1e943e1872713e6 0xae43e487af0eee) (w 0xcc412e8261061e 0x1441048029065e 0x13f4246899b0a3e 0x30da3e1c4db09f6))) (q (q (w 0x3af41e787c31daa 0x245a3e4c98b000a 0x1444c5898d1c26 0x122438b87e49c27) (w 0x39dc27c845f0d8e 0x59c03584290f1a 0x136c4b6886b03d2 0x3dc071877301ae)) (q (w 0x4941058327000a 0x1f2470980511316 0x3af626d899b0a3e 0x7a40b3806b1afd) (w 0x384c75e896d10d6 0x3dc07187710f46 0x49400287c901ae 0x266c26d851f00a2)))))) (q (q (q (q (q (w 0x60e10b82890306 0x214a144c7fd11d1 0x1e9439347c99922 0x1ff612e87af13e6) (w 0x388c250819f0bdd 0x1e8c3d487bf13e7 0x30442c089990e4e 0x94016802b09f2)) (q (w 0x13940028eff0cf6 0x266c26d851f00a2 0x35fe0c1821703e6 0x384e38c835b0e6d) (w 0x97c76e82c50e71 0x1f342268c47071a 0x13944f687e113ba 0x10a470985810af6))) (q (q (w 0x81461b8311065a 0x298428f80050412 0x139426d84fb09fa 0x153c3e18c369d7b) (w 0x13ec75e832f0622 0x147c02884e5000a 0x27b22a7c99b09b6 0x1f0e272858113e6)) (q (w 0x17a40cf84871c45 0xc3e184f90bda 0x14427280050a9e 0x35fc4cd84db0a3e) (w 0x343a0c1c183042e 0x153e32b869d0bfe 0x1ebc52a83b707b5 0x156c363830f0646)))) (q (q (q (w 0x1de421781f502aa 0x136c104820b0ee6 0xc8e028848d000a 0x27ce02880051d15) (w 0x1e24234855d0149 0xbac1e883d70ffa 0x97413082b914aa 0xcc418789f30052)) (q (w 0x1433c8323065e 0x13f462a8051091a 0x266c26d851f09f6 0x1fec21487bc8647) (w 0x5521e8c48d0b12 0x556214842f0fc2 0x10a40aa87e104ed 0x266c098832284ef))) (q (q (w 0xc8c4f089668647 0xc8e0c1821703e6 0x136c2ad8e770d8d 0x1e26193820b000a) (w 0x1b1c1be855b0fd5 0x252c45f47fb8656 0x1196232846c8ffb 0x1e41e3889b141d)) (q (w 0xb8617382e088db 0x259c4c787551221 0x252e0eb80a485cf 0x27861d983b70f5d) (w 0x1c76217844d0e39 0x117a4e2c9c50511 0x16241ed848904b2 0x814194878913c2))))) (q (q (q (q (w 0x14001880501ea 0xedc11e478989ee 0xc9452a825b07b6 0x136c3c487fb061e) (w 0x39dc21780050006 0x14001880508ca 0x118439f446581ea 0x1de43b984648e7f)) (q (w 0x14407b87710f46 0x1a02232c0050182 0x22f445f8bd70706 0x205c27b84650416) (w 0x119600280510006 0x278438d8a5507b5 0xca46cf86c703ea 0x10244ad8205064e))) (q (q (w 0x1de43b984db1cee 0x30407b87710f46 0x13e45258051000a 0x252a232c4db08ca) (w 0xd94244845f00fa 0x1fac1b3858904f6 0x6aa1b2c8050ab6 0x6aa161c2c10586)) (q (w 0xb0c12d82bd0576 0xd9c1e080a486cf 0x2942ae8172814b 0xc9c393807d03ae) (w 0x39dc1b286c7061e 0x136c28f8429085e 0x1e4c3c387cf0006 0x1dc43d187730f2e)))) (q (q (q (w 0x13dc07a800501ee 0xaec0eb81aa814b 0x2c20b9c2e1057a 0x2c616181d7033a) (w 0x119402880c10149 0x2964cd84db0a3e 0x1ebc0b980b104bd 0x25c36385650e36)) (q (w 0x256c0fa8205064e 0x11342258e770812 0x1e5c3c280f509b6 0x3dc3b887a30ee6) (w 0x13e400280c100a2 0x147c23282e7014a 0x252a04bc99b09b6 0x1f42ae827b06b6))) (q (q (w 0x1c9c5eb85891d96 0x10bc2068a4b171e 0x1e5c3c384db0852 0x119404b820b0f8e) (w 0x1dcc3b888050f46 0x1407a80f70006 0xc8c0608183042e 0x266c26d851f00a2)) (q (w 0xbac2448424812f 0xac664845f0e4e 0x23e464f867b004a 0x10bc38e84f912ea) (w 0x29600284db0852 0x2c6172838707c5 0x3040c182170149 0x136c28f80510646))))))) (q (q (q (q (q (q (w 0x13e2052c0971336 0x136c214871d193e 0x1433d800d04fe 0x136c28f80510182) (w 0x8d44e241739336 0x3cc012802b04ba 0xc8c0c1821702e6 0x29404b899b024a)) (q (w 0x2963cd84f8812f 0x357a0b9c74912d9 0x32b44f6419d8896 0x136c0ce84fd0006) (w 0x6762148051000a 0x6740d5cd7709f1 0xd84196419d89b6 0x5540fa831104ee))) (q (q (w 0x1c14636415589b6 0x367c488897d061a 0x55427e41d7931e 0x15ec2c089ed0006) (w 0x6ac0aac42909b6 0x494002819d03ae 0x26644cd851f00a2 0x25c0c1821709b6)) (q (w 0x75e3a288fe833b 0x8d469a82779202 0x19ec012802b04ba 0x160c0c182171336) (w 0x60e0ce81f3012e 0x14406080050e39 0x136c4cd84f90a3e 0x60c0ce81f3042e)))) (q (q (q (w 0x1dec40b88a28307 0xcbc2c084150622 0x82c00284fb09fa 0x13dc3fe88bc833b) (w 0x1400188170b02 0x147c4cd8051033a 0x85c04b8a4b09b6 0x31920cec18309b6)) (q (w 0x17ec15c80510f1e 0x19f47768c6304ba 0x160c33d80250056 0x60c04b82170b02) (w 0x147c4cd819d03e6 0x136c0c18a4b09b6 0x60e3a8896c812f 0x7d20cec30f14a9))) (q (q (w 0xa0f9c4090862 0x7cc23785230266 0x171407184db0812 0x360c4b741f58b96) (w 0x148c02687e884ff 0x2a1c06a42bd8266 0xb9e3af890a85c3 0x4cc29143238eba)) (q (w 0xd963b0896e86c3 0xd9e0ff81fd069d 0x265c48b875512d9 0x1d243a3890a8783) (w 0x10541b28918882b 0x10965a9832c882b 0x119610283890661 0x1c142ff869d1d1d))))) (q (q (q (q (w 0x10c4038845a8acb 0x19ee09c882a8b13 0x23ca33ec7450f61 0x10c41b0471b8eba) (w 0x4d409c881e86c3 0x1c760708c9e8863 0x117a3a4c6570c25 0x17fc3a44785804a)) (q (w 0x23dc4d986f10e93 0x1e414a478791ea 0x1e2603c883a852b 0xe521ccc0790731) (w 0x1e41c9439580f2 0x1e3e03c89fe8727 0x29023c9c079141d 0x1e45d6479780f2))) (q (q (w 0x1ec603c8b3a8f37 0xc0200ac0790029 0x1e400d430180f2 0x7e03c801e8037) (w 0x22d23e7c07919d9 0x1e417d47e980f2 0x1fae03c8cda85f7 0x39623fdc07914d1)) (q (w 0x1e474047fd80f2 0x22d603c8a949077 0x1e1203cc07914b9 0x16ec04b47858912) (w 0x4d433d494b84a6 0x2de406080f88cf7 0xb4002846f0f22 0x256e00a882c8f23)))) (q (q (q (w 0x38ac5898bd30041 0x220c44783150df2 0x1cf639e890a92eb 0x13f24d9c2d31075) (w 0x1d1443649c58e3a 0x27fe09a881e93e7 0x283e4cb894b0305 0x283a520c74512dd)) (q (w 0x25c2e6894b0cfa 0x7c40f409784a6 0x25c10b88509297 0x297610f8c88941f) (w 0x29a6123865f1a3d 0x115a543c1fd16dd 0x2a1a54ac4a90946 0x1be45c04a8783fe))) (q (q (w 0x52a59dc2210cca 0x6c4ad414b80d6 0x874280495b803e 0x37cc45945018cca) (w 0x360a5a9c1ff03f6 0x1d4c4c88b818a32 0x2cec0fa88e8971f 0x13e420380d71206)) (q (w 0x243404b88cf09b6 0x136c27d8b8f160e 0x2e3e6408da09677 0x2eb63bd804d0a45) (w 0x74c06e896902a2 0x2eb46e64bd389b6 0x2eb626d80dd025a 0x252a61bc65b1bd5)))))) (q (q (q (q (q (w 0x1eca4a5c0150036 0x2182636c37d0706 0x11ba644c4631496 0x311459d85cb175a) (w 0x26b426d84f9005a 0x25ec3a88962993f 0x118c6448c9f0826 0x26b406b85bb141e)) (q (w 0x1ec2644c4db09f2 0x37fc5cb82271016 0x224c4738a4b11b6 0x26b406b809709b6) (w 0x8943c9480b862a 0x3864123880d069e 0x25d43c881dd12e2 0xd843b980bf01c2))) (q (q (w 0x258c38485cb0fca 0x118c5838b5312f6 0x35c2dd83cf1016 0x136c27c802d188a) (w 0xc541908b3b135a 0x13e42048c89028a 0x23ca112c5c509b6 0x260a2e2c85f01de)) (q (w 0x1e46213842f14d2 0x7d627d81f509f1 0x136c49c822511fe 0x202e15b8796844b) (w 0x20364db82570f41 0x25d633286830c2d 0x29a60ff81fb067d 0x26ca583c5fb0c11)))) (q (q (q (w 0x23624d9c71f0e12 0x2cee04b88e70e8e 0x2bec26d846318b5 0x136c2dd8b3b0e8a) (w 0x1d141124afb844a 0x24f40fa8900844b 0x7d626d8afb044a 0x1e5a112c0ed17a5)) (q (w 0x29a455989b39366 0x2bee37a831513f6 0x30da59dc1af0299 0x2eb25a9c6f90442) (w 0x39e25d6ce7901da 0x25b439e8afb01ae 0x1cf62dd85af10be 0x86410f867b0f35))) (q (q (w 0xe9c4d9467b915e 0x19ec4b686f51512 0x25c46c88af0e7a 0x19ee18a85bb0b5e) (w 0x348a39ec8071311 0xe9455289898f26 0x26ce44d8709062a 0x2a9610c82ff04c9)) (q (w 0x1e4a33dc7510cf5 0x2a9602c834f154a 0xf2c3c9839513cd 0x286e1228a1a93cf) (w 0x23ca5e9c74711c9 0x8942f14c378b76 0x155c5d6846e8bc7 0x1d444794bad83ea))))) (q (q (q (q (w 0x2f6233dc67b0b76 0x277262dc4271b46 0x4e44f84c898766 0x3fc085882a93e3) (w 0xbd417f8294993f 0x33b63a2896c99b7 0x33b2687c12d1b21 0xedc4ee4d358b76)) (q (w 0xf8c1ee830f0532 0xe1407a8af90662 0x1fd433d4d778366 0x2cea1b1cd3506c6) (w 0x77443b47f5825a 0x1d1c1e04d7f83d2 0x1e421e0cd350bbe 0x2f4c22b87918e8e))) (q (q (w 0x172c35b8489091a 0x142ef8557012e 0x7d469a8363028a 0xf042e58d7697a7) (w 0x5140028bd30b0e 0x19ec0fa855706c6 0x1be41108a8886c7 0x224410c8c748783)) (q (w 0x368c4c2467b8672 0x4c42918b79084e 0x24f42078bdd0ee6 0x10525e9c4db06c2) (w 0xd8c28c89971b06 0x16dc2f189ec9a6b 0x1adc24684fc8bc7 0x5ec50385cb01ae)))) (q (q (q (w 0x24f40fa855709b6 0xf026cfc363132e 0x18bc4bd823b1016 0x1dc44c287a31dd6) (w 0x4bc094802915fe 0x54c25484ad024a 0x7145d684fd029a 0x367c447858701d2)) (q (w 0x25c47384db062a 0x34d42f189971196 0x7d41b1893d10da 0x12b47568900895b) (w 0x12b61b1886d1a6a 0x2e0220ac5bb0829 0xd8438e45e386c6 0x13f2405c93d09b6))) (q (q (w 0x25c47384db17a6 0x155c2e587e51016 0x12b44cb8b9d0b0e 0x202e1b1893d03ea) (w 0x172c5c0c5871aed 0x24f42ab81dd111e 0x202c48085e312de 0xd8c4cb84ad082a)) (q (w 0xb741ec4b9d83ea 0xca44f081bd04ca 0x2f5c10780810406 0x1dcc3b6897b0efe) (w 0x261407182471b46 0x2de41b084fd08be 0x155c35b8489091a 0x8c2f18145127a))))))))) (q (q (q (q (q (q (q (q (w 0x148c2138a29011a 0x10544058901024a 0x25c4738997095a 0x2e0426d81f506c6) (w 0x202c480893d0aae 0x7d41b18997082a 0x1224246837687b3 0xf645c0893d0d6e)) (q (w 0x178c49e855709b6 0x12b420a880b1202 0x2e740fa8363132e 0x4944cd41f58b96) (w 0x37bc627885486c7 0x13f21ecca3706ef 0x136c1128969125e 0x10563a2886a844b))) (q (q (w 0x8942f784a113d9 0x147c1fc841503a6 0x136c1ec83771336 0x10340aa422583ea) (w 0xf6662988fe86ef 0x17b4256c1ad1bed 0x146427989ad01ae 0x1e2291c5df0e22)) (q (w 0x49429140798f26 0xddc60545239336 0x55626d81550852 0x6ae26d81ab0a3d) (w 0x1c2408689e70685 0x2394463888d11fe 0x821bbc1250e8a 0x178e00a801f0036)))) (q (q (q (w 0x160c4cd809706ed 0xdde0fa82250356 0x147c4cd805102a9 0x7d40d5837709b6) (w 0x5561128145000a 0x286a112c12d10a5 0x23244194377862a 0x21c047808d1082)) (q (w 0x2bfc18e882c8eff 0x21063a288e49017 0x2712497c245103d 0x15fc26d842903e6) (w 0x25946d18962938b 0x5ce0b9890a946f 0xcaa0aac15519d9 0x9925c0c383041e))) (q (q (w 0x368c4c14b9d80b2 0xc7457f4bad9786 0xf7417489e097a7 0x20ba627c1bd07c6) (w 0x313a629c1dd03ce 0x2102627c2e318da 0x136c28f80970f22 0xa520aac15503ea)) (q (w 0x160c44743c38786 0x1b8c32f893a8f23 0x10bc4c28d3595fe 0x147c04b88e7084e) (w 0x7d44cd812509b6 0xc5457f415582aa 0x35de5e9882483eb 0x6b40ed8acf10e5))))) (q (q (q (q (w 0x152c4cd812502d6 0x146427985df0b72 0x367e04b8a0f0e22 0x23926e6c5cd02a9) (w 0x367c6f5c8d90ec2 0x37ce0aa809701ae 0x25c6cf85831a65 0x37cc27d8deb141e)) (q (w 0x25c26d88cf119a 0x1f244354d3382aa 0x128423747c990aa 0x17bc60a8dd912d2) (w 0xfe42dc814701da 0x266c06b87c91b3f 0x136c0aa8a490b72 0x17ec10182d08f93))) (q (q (w 0x1bd464e89cd0ffa 0x21ac425886310c2 0x323c1e081f5109e 0x17242078d6d10aa) (w 0xfe42dc899b024a 0x15e427e848d1492 0x1f2427d85830af6 0x894699815509b6)) (q (w 0x8960aa85b91336 0x25b2168c24717a1 0x324444647c99922 0x7ce09881f28ffb) (w 0x37bc42f876110d5 0x2152112cdcd044a 0x8966e682251bde 0x38438e877b0149)))) (q (q (q (w 0x160c3fe40a581e6 0x7a43e481db0a46 0x3ce692882e81c3 0x76c0f285230b06) (w 0xf0e1e283c28e3b 0x25b43e4c9cd13e2 0x44438e88af1056 0x34cc0f480e10202)) (q (w 0x2232070cdcd044a 0x494704871d8ebe 0x177c291899b0b06 0x148e388851909e6) (w 0xc5470c89ff18e9 0x87c10c88911922 0x1da44b647fd8672 0x38429187fd073e))) (q (q (w 0x1ff669982251b9a 0x148c45787c91055 0x2eb2291c52312da 0x13f428f8427085e) (w 0x444291876109b6 0x3843fe80d70202 0x3866e682251a66 0x4940fa8999121d)) (q (w 0x373469984db1336 0x1d7c47440e181c2 0x384291c8ff044b 0x1f263868b9881c3) (w 0x23723fec40f1d05 0x1bd45d9870d085e 0x23761e7873111ca 0x13f4439857f03e5)))))) (q (q (q (q (q (w 0x237406b810d135a 0x37344cd851f024a 0x25c26d88d1141e 0x1dea46ec15501c2) (w 0x1a624e6c0dd01da 0x122422f49ff858e 0x344c3c28eb6941f 0x1c5c3fe80a509f2)) (q (w 0x1441fc8b1f0776 0x17244cd80c10a3e 0x37340a2815509b6 0x27543bf40a581c2) (w 0xac2f784cb163e 0x344c27b816d035a 0x36640d5854b1bee 0x146427980a50bbe))) (q (q (w 0x1441fc81250e22 0x5146e6899b0a3e 0x55407084db11ba 0x4c44e28eb6814b) (w 0x6ae02883f90776 0x6ac2ef84ad0bdd 0x26b427e848d0896 0x1c4428c84f3014a)) (q (w 0x266c09284db0a3e 0x2960aa80e11b9a 0x12344cd81ab0a3d 0x35c4d684db09fa) (w 0x13f42258d5f02aa 0x373428f80a501ae 0x218a052c0e109b6 0x4942178db703ea)))) (q (q (q (w 0x55426d851f1336 0x2940708dcd11ba 0xec435d8736814b 0x23d4015834d0c12) (w 0x2f6462d8d13048e 0x29446688eb138a 0x13e428f8051024a 0x266c26d84fd0182)) (q (w 0x25c0a281551b9a 0x6ac6db88528357 0x3860aa80e1014a 0x136c28f8c5b1515) (w 0x3840528097119a 0x32344bc40a59b9a 0xc842e284fc81c3 0x12b63b48ba68357))) (q (q (w 0x2067118081141d 0x142e2c3bb189e 0x1d844c1477f828a 0x10bc3c2c247121e) (w 0x388a46ec3b1069a 0x59c03588dd141e 0x1dec3c0877f1afe 0x1443b887790ee6)) (q (w 0x35c07180f501ee 0x266c09284fd0a3e 0x2940aa809709b6 0x1dfe0a280051b9a) (w 0x28440ec8c4f107d 0x1dcc3bd87c31102 0x3dc0288df70ef2 0x147c06b80e301ea))))) (q (q (q (q (w 0x13cc4cd812509fa 0x55438884db0a32 0x5140028dcd014a 0x171442a477f8efe) (w 0x1dcc3bd87610f02 0x14443587710ef2 0x147c07780e301ee 0x136c0fb899b09fa)) (q (w 0x37340528155012e 0x1dec3e145c58efe 0x147c07180f700a2 0x136c0fb899b09fa) (w 0x1f0e6e680a502aa 0x1dfc3e185c50355 0x3ada0d5c0a509b6 0x12341fb8bd50776))) (q (q (w 0x136c28f85df0b8b 0x1e1438b87828eff 0xf462ef83f707a2 0x10bc1e881311389) (w 0x1dfc028812507ee 0x55426d899b0a3e 0xf460d58dcd014a 0x136c28f85c502a9)) (q (w 0x112c6af80a51b9a 0x17166e684db0a3e 0x10bc51b857b03e5 0xf440d583f7081a) (w 0x266c26d851f084e 0x2d3c39c41ab9b9a 0xf4638b8b1e83e7 0x159a3bfc7a50fc9)))) (q (q (q (w 0x1ff471186bf034e 0x13e420485c90f1a 0x147c028800301c6 0x266c0d3c4db09f6) (w 0x3b3c0028dcd02aa 0x6ae05281ab09b6 0xeec62787810101 0xc3b987790ee2)) (q (w 0x171427e80e301ee 0x234410b80a502aa 0x266c26d851f00a2 0x2066e680970356) (w 0x204467875f11c9 0x5540d380970356 0x6ac4cd88d1014a 0x115a040cdcd012e))) (q (q (w 0xec416840a58912 0x19d461f873512fa 0x25f20aac6730ce2 0x19c411a82470c56) (w 0x103430241a78ce6 0x30fc4be8da312e6 0x237c33986710cde 0xd720d5c0970102)) (q (w 0x55461f81ab1c62 0x1b1c0d3830d0ce2 0x237c33984db0cea 0x24fa040c081012e) (w 0x291c4614097862a 0x18ea0aac1fb112e 0x3a443441a79c16 0x2bc447e41ab9116))))))) (q (q (q (q (q (q (w 0xa540678378842f 0xd543658219126e 0x9141ca89fb0672 0x279c1a1834f047e) (w 0xd7618a89950e12 0x18ea2e2c0810ec6 0x1d34480466f9696 0x2040aa85c511fa)) (q (w 0xd3c1e5827e8b8b 0x1bbc19e8395047e 0x30dc18a835d0e06 0x2040aa85190b8a) (w 0x994153879284ff 0x26522e2c709069e 0x20923c0c0810ea2 0x18043a686e701a6))) (q (q (w 0x2f245dc824706de 0x118c5898097075e 0x1bbc559833d0e06 0x1d64523821f062a) (w 0xf3c06b87810f07 0x1e162dd896a8f03 0x28a444780e910d9 0x1d2c3c6c0d71766)) (q (w 0x1c0c3778a47043e 0x35c04087810f0a 0x1d3447e4781879e 0x1e044808c370102) (w 0x9fe06b85cd04fe 0x20406b8a071325 0x24c472789928e9b 0x1e164cc89808f03)))) (q (q (q (w 0x20426d878103ea 0x2043a681ab0f87 0x3a442f474d84fe 0xd8c5d948dd9102) (w 0x1d3438186ef127f 0x1cc413f83cf01ae 0x147a3a6c081042e 0x266e26d899b1b3e)) (q (w 0x8fc1a783cb132d 0x1c0c377833d072a 0xc540408a0706ba 0x2716498879a935b) (w 0x87c3c189950356 0x2044da8ab3067e 0x1e0e18a83cf01ae 0x27564458d2912d5))) (q (q (w 0x180437380d30805 0x2ee41a78247141f 0x1e34392879b0f26 0x1bbc5238ab3043e) (w 0x26b43c189d50e06 0x35c040831508c6 0x20410b4783879e 0x9fc3a68783042f)) (q (w 0x9fe04080d702aa 0x224410c836318e9 0x1d3618a839d0672 0x24543c1cc911325) (w 0xe7449f478d81ae 0x275618a833d0e62 0xc545598c751765 0x1c0c3778363146f))))) (q (q (q (q (w 0x1cc406b85cd0f1a 0x1e3454b88fc8f1b 0x24c411f8a5c8f1b 0x24540d58bb516de) (w 0xc5406b899506ba 0xe744d9891894bb 0x229c42a49b382f6 0x246443b879b01d2)) (q (w 0x2eb671c8b48952f 0x2acc10f89b3152e 0x1c0c3778a47067a 0x297606b831514ba) (w 0x23f4474874f1201 0x55413f878d14ba 0x1ada13fc08101ae 0x16e41b1478d891a))) (q (q (w 0x1f0e2e687c294bb 0x1f0c43485cd1bdd 0x2a941a947c38102 0x41408b8937048a) (w 0x1c24461831506ba 0x2a5e04087c3132a 0x2aca3c0c0810f01 0x1e04552c079136a)) (q (w 0x1e0604088c3062a 0x4044988a1b126d 0xc5404087810222 0x2bec2b884f08f03) (w 0x18044da89930dce 0x1c2418a851909e6 0x1712278c08108c6 0x2f443c982190296)))) (q (q (q (w 0xc5409284f1048e 0xc5455280811186 0x13c20a5c0811186 0x8643cd87931c3a) (w 0xc54392814b0672 0x71438488c3079e 0x4820a5c0811116 0x13cc278c0c71666)) (q (w 0x1e5c4c945718a32 0xcea50dc0811186 0x2e6410c8a1b136a 0x21a40a5857100f2) (w 0x26543848a970f02 0x9fc04088c30f86 0x10c45cc414b862a 0x5545238395043e))) (q (q (w 0xc5408689bd1a5a 0x50a13fc6ef0e06 0x8fc1a782cb173a 0x15c63818315072a) (w 0x2a4a3c0c12516f9 0x45c1e68be9080a 0x7f41228a37020a 0x1e045e48b9906a6)) (q (w 0x1c0c1e783150e62 0x26b23e1c14b0dde 0x15c24d6c08102aa 0x280a2b8c105066a) (w 0x2614330826d0d66 0x1643c9897b1cbe 0x50c5dc82451696 0x2f1c1e082030432)))))) (q (q (q (q (q (w 0x1c0c18a85190ae2 0x15c628c8b29020a 0x20945e382190f35 0xd4c0fe8245072a) (w 0x41408b85711732 0x20413f87c3135a 0x9fe0a58703062a 0x2b823e1c715163d)) (q (w 0x1c4c5018759164e 0x91c4e48a0e935b 0xf341b349c9847e 0x39843ac894a941f) (w 0x11fc23984791b32 0x11fe08881010042 0x36643acc76312d9 0x221c373494b911a))) (q (q (w 0x48410c8601019a 0x1e5c42c8bc70782 0x91451b847f1296 0x7d45cc835303fa) (w 0xc5427987310f02 0x9fc0a586ef0e06 0x101420186e688ff 0x28a409a81390e4a)) (q (w 0x397c4c2494b862a 0x26b254bc97b1437 0x1e5c1698a970cc2 0x13cc1a780970f26) (w 0x2acc19e84630a32 0x87c4a58203062a 0x272438186ef148e 0x1bbc19e84630e06)))) (q (q (q (w 0x25e523821f062a 0x25ec13686611435 0x1641b587930f1e 0x80c04b8bb9048a) (w 0x118c523833d1566 0x1bbc18a808102aa 0x55c2e28824812f 0xcd406383150222)) (q (w 0x1e4a0aac0c70286 0x21645e388250432 0x1c0c18a834f02aa 0x4445994155818e) (w 0x31c3cb881f02af 0xf3c04b8155047e 0x14640a5827f08fe 0x100c63e881e82ab))) (q (q (w 0x55442c8825080a 0x25c06386ef062a 0xf3c0a5827f08fe 0x3c09c812082ab) (w 0x1d0c1d742d3818e 0xa1414888cb19ea 0x13cc04b82d302aa 0x9fc0a586ef079e)) (q (w 0x1e5c589415588fe 0x4b45bc4743867a 0x136c080886b1306 0x363c49783529297) (w 0x1e5c14a82a71296 0x1d0c0fa833506d6 0x1c0c5cc835303fa 0xc541e786ef1792))))) (q (q (q (q (w 0xa545db8824866b 0xf0410c860100f2 0x1d0c19a8859178e 0x2e641a981fd048a) (w 0x11fc0aa81f51792 0x52c38186ef04fe 0x1d3203cc315079e 0x52e461835d0b9a)) (q (w 0x9145b78b7d1329 0x4940a58105126e 0x2041ce8355062a 0x55618a867a8297) (w 0x3b1413fc2190785 0x24dc1228353069a 0xd540a58155020a 0x2044618915073a))) (q (q (w 0x17344ea414b862a 0x1c0c18a833d1366 0x1e042b841558dde 0x21c444d4335821a) (w 0x2f1c13f881886bb 0x2e641a98395048a 0x45c1ae83351792 0x1c0c3778155020a)) (q (w 0x1e418a817b0296 0xb4c0ab89368297 0x1e0c28c84f3018e 0x282a0aac081122a) (w 0x55e1cd8b490786 0x9141bc80c9126d 0x1b4c505834d052a 0x2a2410c8c750786)))) (q (q (q (w 0x5540ab89b51562 0x20446189150f06 0x2df404b40c9862a 0x30642784097824a) (w 0x32428c84f3012e 0x2d241e18d22812f 0x1c0c18a8dcb1566 0xc545d641558dde)) (q (w 0x21643ad881e82af 0x55406382d302ae 0x32438184f3012e 0xd9c1f38cf4812f) (w 0x1bbc38180971136 0x1e5c48b40978192 0x334549829482ab 0xf0440c82190c02))) (q (q (w 0x1d0c0aa8859178e 0x2e645e481f50dde 0x1c0c1a9824503fa 0x2f1a0aac3150192) (w 0x5540ab8c750432 0x1c0c04b835303fa 0xc5403c814b0192 0x3a341364079842e)) (q (w 0x12dc14a82ff012f 0x198430e893b05ae 0xd4c18d86e3069a 0x87455d40c98e06) (w 0x55635086388297 0x55e17a824104d9 0x185210bc087126d 0xa5213fc6830cca)))))))) (q (q (q (q (q (q (w 0x125c21043359576 0x21bc5bf833486bb 0x9ac13782c90f2e 0xcd60ef83f28593) (w 0xde60468087103d 0xce21f3cc3b0c29 0x18e223fc10d072a 0xb22278c7350d22)) (q (w 0x30ea164c2211426 0x15c630c86150082 0x198636a86d9067e 0xce418b82190529) (w 0x167400f4317867a 0xe8c474458f8b1e 0x135c41a43a390ea 0x23404384048b3b))) (q (q (w 0x232433282c904fe 0x17fc13f42c98442 0x12dc66d80968cf7 0x2bfc69a831b0c3a) (w 0x2044c94097848e 0x32612380c88db3 0x10023a1c7630db1 0x3aec4c1474d9696)) (q (w 0x265c2dc8a5d0192 0x231c3a1896d0a32 0x32636c874b0db2 0x1b6622d804b0c59) (w 0x27823a1c66716d1 0x10d4731475b8ee6 0x1d744b54437886e 0x1e0e04080c90f03)))) (q (q (q (w 0x260242cc7451329 0x16ec32f80811d76 0x132c422486f8f06 0x7046c58a0103b2) (w 0x1d7c04b8915026a 0x38f44c088c30a32 0x20426d8a611116 0x13cc28c85df0a96)) (q (w 0x1e43c1886f10b2 0x1e0e04088690192 0x852437c75f1229 0x856196832f0706) (w 0x1e3627e878d09f5 0x21bc03c8ead0f05 0x1eca064c0810192 0xe0c1be877905c6))) (q (q (w 0x7644228e410266 0x26546cc888b126a 0x1e0e6fb80f701c6 0xcc2438c1550529) (w 0xa7c1404027804e 0x7ec13f435b86b6 0x252e2658b8c925f 0x1ff24d6c0c706a5)) (q (w 0x119448247fd87ee 0x27260748b3a9367 0x2ab24eac24704d9 0x19444598a138de2) (w 0x19040fd82011126 0x19ee110867a9127 0x25da459c64d1d81 0x1b7c6334a1b8de2))))) (q (q (q (q (w 0x2986327808094bb 0x2a4e3af8757122a 0x20254bc649121d 0x1d5c48a8aa58caa) (w 0xbd435c4aad8ebe 0x125c24987eb0d42 0x9fc30982230842 0x243c43b85ff0296)) (q (w 0x2ab446786491362 0x226c27983230d06 0x1d5c48a80810c82 0x2a4c48686f111d2) (w 0x93c40c44978ebe 0x229c19e83530202 0x243a549c70d062a 0x193c324890d0cf6))) (q (q (w 0x1bd43ab89150102 0x1d7c55688cf092e 0x333a33dce79092f 0x1c3439787eb0db6) (w 0x2aee3868e4c955b 0x390257dca551475 0x191c6434b2786f6 0x2cee188832e9653)) (q (w 0x18525b4c1c51101 0x2652152cd69054a 0x16543974b799c82 0x333c14a4b7f8e42) (w 0x2e7636d8723171b 0x302a5d6c2b70731 0x194c26d8e650b12 0x1e0449a8987081a)))) (q (q (q (w 0x1ae43488458976f 0x108424985a7178f 0x185415283ab0086 0x195c2ff8d690c26) (w 0x16e434186f109e6 0x125c6cc888b0f0a 0x23f44718bb712ee 0x25ac3a289950b72)) (q (w 0x2ede3ae84db0eae 0x5425e4c6571ac1 0x74c6354bd980da 0x306618789dc9817) (w 0x5e255cc10b1571 0x1c412f4c378aea 0x309e01e8c269877 0x38aa580c53f1601))) (q (q (w 0x14ec5f84c3f862a 0x28d63238a3497e3 0x9fa240c53f0901 0x804497427f8de2) (w 0x313e3868cce925f 0x131a5ffc3fb17fd 0x13846ca44c7853a 0x20ee384883a98b7)) (q (w 0x25fa633c70b19f5 0x33d418b497f8e62 0x321e0e08a00862f 0x10da330c6c90cc1) (w 0x197c04b443787f2 0x333e1fc8e22812f 0x278a546c4e51519 0x344267ac6f50752)))))) (q (q (q (q (q (w 0x145430888b9001e 0xcf436f872f0dca 0x46c19c86f50b4a 0x1bc449748b98752) (w 0x31e63228c78925f 0x333a164c6f10591 0x132462b4ccf89ca 0x25946cc888499f7)) (q (w 0x348e11a8b509a27 0x73c696c07b02a5 0x1d5c33d88689a67 0x1b4c36f83568cf7) (w 0x25c25b8cd09ac3 0x1e14668ce551b46 0x173446184db0a32 0x26543e88977176e))) (q (q (w 0x222a3c2c7450eae 0x35fe4de87d19b32 0x125c3ab89950f0a 0x1d743ab896b0cf6) (w 0xc5c0ab89368cf7 0x55e1d4835513c6 0xcba33dc7450cf5 0x2dd439c47858412)) (q (w 0x7340e9884a93c7 0x125c1e7893e96eb 0x14646c186e90e06 0x2df44b7493f81ae) (w 0xf3c5d98125127e 0x19ec06b8497176e 0x21a249fc7030dd2 0x16e44c3867b1336)))) (q (q (q (w 0x2edc6bf84969337 0x24fc4b589951336 0x2acc4e2493f8e8a 0x266e4618315187e) (w 0x24fa4e2c08902d1 0x191403c493f8eba 0x16e469488851106 0x1464092878296fb)) (q (w 0x21a44c380d709e6 0x2654706896b01de 0x35c50381aa8f07 0x55a0d5c7570cf6) (w 0x1e5c18b41578dea 0x1d143c1896a976f 0x1e0e3ab867b092e 0x55c67a8355042d))) (q (q (w 0x35c0d587d10752 0x32432084970cf6 0x1e0c47e896b127e 0x1d743ab88590eae) (w 0x195432788da8193 0x20432a88e682af 0x12ac54641ab8192 0x136c2dc8a4908b2)) (q (w 0x85e3978715092e 0xb6e34186f105b5 0x55e06481570101 0x28243cb8b9d05b5) (w 0x1a0c3788613080e 0xd562ff8c4f0e1a 0x23620d5c7450355 0xa5c15582170caa))))) (q (q (q (w 0x13e42bc8bc90c3e 0x1bc42ff8613080e 0x20432081570d06 0x6ae06481ab09b6) (w 0x17fc0d583551ad1 0x224c0ab86830de2 0x136c06480810c82 0x1b54371835082af)) (q (w 0x2040ab8ac48357 0xaac6b441578192 0x55a10bc5ff1792 0x278c28f41578eba) (w 0x2021aac3bb0b9a 0x19ee064874517ca 0x1e0e4bd86431309 0x3223e8c9c712c9))) (q (q (w 0x19244b8493f94c2 0x1ce249fc93f12e3 0x1b8c34883570762 0x109c092863b1406) (w 0x16e43868a490a42 0x1b8c0928afe938f 0x136c2e683550a42 0x55c040870d0c82)) (q (w 0x24fc06484970cf6 0x223a49fc0c90102 0x25bc16d89b10732 0x1c345f98c4f173a) (w 0x55c0a5892f09b6 0x1a0c2ff8613080e 0x32404086410de2 0x52e49f87451202))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,14563614787),(5,4685909894469454929945),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,270245116042616837),(24,544758906216522944908151144581),(60,761165517469425716),(64,66527433515093),(74,8412530502476195242009),(75,1040449173009481878),(80,108313439240333),(82,468425493705179204),(86,1071984270167023791),(87,544996034964373574),(88,292758717542432797),(97,50583239294981),(100,139096274690133),(112,15301640256),(121,702640713217327132),(126,468418346409599001),(165,76473081495292630146932821),(170,9076843046387410395302),(171,139099495915605),(185,140202765713472),(190,436884902009765913),(193,17114824800),(194,981897982156210240),(206,122105418783584289330438185),(211,74357498236005668575559814),(212,427876601364160520),(213,15235268758),(225,130618134431408136),(235,17114234932),(248,572017632124526614),(249,2576121063724932449364843182899244),(250,127005741097110),(251,5704802357),(252,7969862725840342794376),(265,722988418740655753939327975428),(266,722987208486467894123423760388),(267,604186074354952544894001250472),(274,139100301033524),(277,810742502202318980),(278,1026919682631073957),(279,1026915284316102788),(280,1026919682362613892),(281,1026919682631049348),(285,1324083581899038726),(286,1324114368627269638),(292,8560329705974398263431),(296,1035923583082487942),(299,1648386740299874343),(313,140204444541154),(314,4021809092317285990449),(315,12080627764),(316,16979574848),(318,4685909891720273322016),(319,1139536614974103716),(320,32038895677780574146494492),(324,864726316317114392),(327,65289853454952273038524448),(329,7969952812676565639318),(330,102266259734690),(338,604186074354943536044875063464),(346,76471494859125663271723153),(350,3837314625581896466439),(353,423364206113587226),(356,1139536611954204825),(360,127006345150633),(361,954848893044170887),(368,42207248647614553676782130088520089747),(369,4362461201),(371,139103254085696),(381,869296994543542434),(384,869296994543485073),(393,19949416080169151068422148),(395,9002857884217687482516),(401,16979329088),(410,7121298999746992775313),(411,7969961801733610061959),(412,103366241058964),(417,135252682383510),(420,1098994319703179412),(421,69825498677277),(422,12752044182),(426,609136625549358389136928161857),(429,32038895686789422668619804),(430,121510263562372),(431,53332622827552),(432,5839142919),(433,83019436843093),(434,1144053406526062688),(435,16510337187),(442,9076897086833086128283),(443,1148517422124417159),(444,1135000025098764425),(455,1139514621720789020),(457,869298643609600157),(458,851279847053607069),(460,1139514621251829917),(465,9334903780586948034588),(470,1135012671898681519),(480,125906699329705),(481,106115691282594),(488,69825095983169),(492,1135013219036807220),(498,8265100717857529208985),(499,604184865318429938479120285828),(500,468429892288667684),(502,972869339471618183),(504,9076834016644946051240),(506,80273342496835),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(522,17114005528),(523,11953940565911115702276),(528,116561924366468),(529,125358017388676),(530,626473226745202411854532853780),(536,138548733993092),(539,262474421489161483201370275844),(540,12027736550504854511622),(545,126458200178887),(546,1121523314164293729),(547,126457663250566),(548,990910679572062229),(556,626471413061253009550160543838),(561,125906229469332),(562,238715522013962260),(563,8120721449),(565,815235655193903188),(566,140200551743552),(567,15053020595190753755202),(569,923326993851793540),(571,69823350833181),(572,932334193106534532),(574,436884902143926289),(575,6678505071188846551193),(576,968391028141875336),(577,119860593524899),(587,139094060081216),(595,108312969494662),(598,1843264),(611,490934144717955118),(626,8523702366),(630,1148538315999994054),(632,609136625549358410580089585726),(634,990910129817165977),(640,1099004218327802025),(647,990910679573102740),(651,9261364524272049627284),(657,12080119860),(659,9335025395928627650713),(664,999917878962077846),(667,53332152991769),(679,140203236565190),(687,14757823148216879308818),(688,441403896880578610),(689,743153319124181060),(690,140203236565158),(696,73753035317191154599231637),(708,468422194566078471),(711,1013431426018943123),(718,1013424827203485712),(725,436895897461628957),(729,69826370871355),(737,786499),(738,631406548348322821275156496520),(740,69824827506767),(749,1008928926910300366),(753,981897982155915292),(766,8117535783463230546077),(768,15436906723),(779,1062977070777794724),(782,1071984270166614182),(785,4501505510174121058354),(798,69825498619933),(816,9113736533434378395812),(822,119989023840511190087385094),(823,74357498236005666159640711),(827,1000293939048362536085582250013),(828,292763115857453076),(829,1139536058506731605),(830,16979574880),(832,200118431744044),(838,9335097462319832735908),(844,1648378493358686254),(845,1648386740299874350),(853,1144045712428351662),(859,262472305979671133941301526556),(876,3837386691973973835783),(880,1022438075987951764),(894,972895727750684820),(909,139100301295668),(910,12953288732),(914,9408969986663605567636),(915,88859885123832280323784710),(916,1144052860663316666),(925,9408938487307757568178),(926,66497598579374392717058196),(927,1567305453124837404),(929,1121531562515169449),(932,1099008066954502340),(934,9076694398458353827972),(940,16913473632),(941,262463238002884740209226858500),(950,1751936540138848260),(951,382835107532316680),(952,1769950938648330244),(953,1787965337157812228),(954,414377898519330836),(955,1751958533056086060),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,10884056434532395089986),(960,139104864895072),(961,9371981942711529709673),(962,238718270792957957),(963,9334935305786890158132),(964,127006345101462),(966,2150173129678587115110931150110740),(967,105015844151461),(968,9371648620262064889941),(969,140200551743650),(970,69824827367446),(971,1139514621721690274),(973,1148517422325842070),(975,3350821),(976,544992186539229222),(978,3252519),(980,3350823),(981,1769972931565568044),(982,32038858743756181790359570),(983,1783483730447679532),(984,1148515773058400406),(985,1819512527466643500),(986,1842030525603495980),(989,3350833),(990,14352044320389790793794),(991,14499618272979467206722),(992,7084306376873306431508),(993,137997232824385),(994,3219773),(996,127005741146262),(997,544992186538844167),(998,3350845),(999,604183655986736918782690312340),(1000,8486529217774857560160),(1002,3252549),(1003,3318085),(1006,3252551),(1008,14942340130748496445506),(1009,972894629648474259),(1010,14610298737421724516418),(1011,9187550532977523703905),(1012,7859128224801036189853),(1013,626471413061253001856599474333),(1014,262472305868950137102397882384),(1017,3318097),(1018,47830702170132),(1019,58830852235300),(1020,3219805),(1021,981897982156251301),(1022,32039855016569794759639046),(1023,14610240190626971353116),(1024,9261310487124506099878),(1025,3318109),(1027,125906229502109),(1028,80273342496875),(1029,69822107671802179669229620),(1030,906210194384796718875747663942),(1031,1643872141999194156),(1032,954843394345042004),(1036,864771401797632064),(1039,138548264091780),(1042,1143994578694602878),(1043,963850593599782998),(1044,684627416702812184),(1045,1008886589873487968),(1046,810728206269186100),(1048,972895731307823239),(1049,657604719426961424),(1053,9408965508355497230498),(1056,17114136616),(1057,144297005607451744771218019579545409093638),(1062,118209446748295),(1067,15053034108739421585474),(1068,139104864944248),(1075,468418346275381273),(1079,139104864895040),(1080,609136625549358421578226122914),(1085,69825498579009),(1091,9335183004320849477782),(1092,22541666271252),(1096,135802303979668),(1097,1139503075641204841),(1098,544994935452770340),(1100,1026939476591943827),(1102,116561924366501),(1103,54429382639636),(1104,13429698115552707969092),(1105,110016086962603933848379412),(1106,972895730300928153),(1107,864775251229179968),(1108,9187514495383337353363),(1110,544758907138954726934582444164),(1112,454910296977645593),(1113,463926292661051433),(1114,1040433780048076967),(1116,139102516584605),(1117,1139534415213011092),(1118,3984965149812410720297),(1119,3837377668281373466665),(1120,70428452361209934345814166),(1122,436900846605934617),(1124,1031423831812808851),(1129,1134992872366907445),(1130,6198795141428650868776),(1134,8264843990133075779605),(1136,47831507476500),(1142,2150098844208105591415719610859524),(1149,292763115253374996),(1154,2150098844208105591415721020260358),(1161,722988418703555085364703068164),(1166,1026915284316102793),(1168,73752887527039391577047177),(1170,1117012568181407864),(1172,887298197302730884),(1174,3726535066004918345748),(1175,139103590228131),(1176,1116976830361927800),(1177,1044962122311188646),(1179,1116972980930379896),(1181,1044962122311188649),(1183,139103522447445),(1189,468427692124217361),(1197,981897982156111924),(1204,15089828501747556081668),(1208,1035953266741813348),(1210,1139536612960837796),(1215,1148517422325743718),(1220,77078097600253827470401698),(1222,8523595835),(1224,139650929770592),(1228,56631157776466),(1229,631424382439402579008385351800),(1230,6383316631413488566420),(1231,69825297276990),(1232,468429892288651341),(1233,382838957232504857),(1234,9002880402216092672153),(1235,463918594938707976),(1236,544759509646401568347849367685),(1237,51682885394454),(1238,1107983376009306259),(1239,9408839395470833500310),(1241,2150098844208105591414070947512326),(1242,16443154552),(1243,495453140528439366),(1244,8117540287063797440665),(1245,274854729019115366590001463342),(1246,139100368904345),(1247,864790644525629468),(1248,544758907139085345617897300116),(1249,572017632124526662),(1250,65287897906426778783719557),(1251,70126220681077909587943506),(1252,46731190542358),(1253,689132662241525788),(1254,15089819494548301324294),(1255,16712114228),(1256,136905574121688),(1257,9150274193224595308596),(1258,1044962118955507848),(1259,139104663568468),(1260,139104663273524),(1261,9371635122109512581172),(1262,262470492037476332793191841836),(1263,1148549309102653602),(1264,1783483730917580844),(1266,1098995419684708499),(1267,77076068471913219095765140),(1268,135251876823103),(1269,75264709114048806460637334),(1270,123314344747336099095494722),(1271,140200484683926),(1272,104464947290247),(1273,139098422493208),(1274,468429891147554852),(1275,135256373248150),(1276,9335025395928627650708),(1277,134153036538004),(1278,85771571437601),(1279,1648378493358686271),(1280,572010484829126688),(1281,1071984270166769830),(1282,1071984270166769833),(1283,139100368904340),(1284,9335097462319832539309),(1285,104465350074518),(1286,98409847750676),(1287,9372053980518385303715),(1288,725165861937872960),(1289,1139538264443338916),(1290,47834460618772),(1291,69825498669118),(1292,14161330326),(1293,1139547061609234532),(1294,135251071516723),(1295,46733808001044),(1296,1144045712428294318),(1297,69823350931481),(1298,118209446723734),(1299,468427692862652424),(1300,1143998428126150782),(1301,1071984268623085677),(1302,1139534415213011140),(1303,7969714102104837128325),(1304,74357940935341591244529842),(1305,45633759518740),(1306,463926291520200745),(1307,9372054009105351884948),(1308,69823350833184),(1309,69825498456112),(1310,9408947493957323702462),(1311,2150190453584585897409895756611588),(1312,139103254331488),(1313,16913473600),(1314,16711352344),(1315,136901345706132),(1316,572010484829143110),(1317,55531511914578),(1318,572010484829167686),(1319,62871706505693199774892168),(1320,14942159953224739758086),(1321,32040297616812779986280454),(1322,14905446628855839596585),(1323,9224471042172615540923),(1324,69823657410009289765077124),(1325,9076897086833690337467),(1326,137998776655966),(1327,139100368904325),(1329,90713266470932),(1330,454917442998018089),(1331,53332622442513),(1332,134152566628500),(1333,9003056068993060806852),(1334,1148555905367113890),(1335,47831507533849),(1336,53332152754201),(1337,97311141625888),(1338,83015275585544),(1339,454892702174330888),(1340,454892702174330905),(1341,136904567349401),(1342,55531511914516),(1343,53329065615380),(1344,454902049835130905),(1345,69825498677280),(1346,468429892288561160),(1347,17114341539),(1348,134153036538020),(1349,1026919676791791668),(1350,38387896237737305700835372),(1351,1071986469256175665),(1352,76170776109298042581254292),(1353,604184561721744819536096428096),(1354,57180980633668),(1355,1035933475532513344),(1356,62871263824369476659413128),(1357,1099004215777730733),(1358,136902083592256),(1359,554002134774620228),(1360,468412848717242393),(1361,134705677934742),(1362,66526292647977),(1363,17047691390),(1364,2039934),(1365,75318694191124),(1366,42041784859019080251790136992670695581),(1367,382843355278901268),(1368,1098981675319574661),(1369,1098977826827509908),(1370,382835108740366361),(1371,71333560125763489279221905),(1372,66497856775238581711151237),(1373,1071984270166507670),(1374,864776896871931929),(1375,69825297104947),(1376,436895898602676292),(1377,9297861628023502684180),(1378,126455112474729),(1379,1134992874514653269),(1380,47830903496724),(1381,109407917236249),(1382,9371909852130196578344),(1383,436900846605959197),(1384,53332152623124),(1385,74356280566222827522080855),(1386,454892702778163205),(1387,8560320698775009263749),(1388,22542136057878),(1389,572010485164728352),(1390,238708374114467845),(1391,16711843924),(1392,117661570228358),(1393,62870636653085369849487502),(1394,135252682129459),(1395,7674624745369370738828),(1396,136904768676053),(1397,8449599696438547423365),(1398,9224480056518695886995),(1399,62870046267194771252543621),(1400,16711581748),(1401,88517196365904),(1402,1121531562716471449),(1403,1121530463204860057),(1404,382841706011574301),(1405,122106193731507160049205289),(1406,53332622934045),(1407,127005539770518),(1408,122060220833945),(1409,53332488675393),(1410,53199193175658590463164552),(1411,468430992873914404),(1412,9298023808193998979227),(1413,83018967040070),(1414,292766963879641105),(1415,1121531562716496053),(1416,69825498677313),(1417,623995531359238162279860240532),(1418,53332488675353),(1419,9003056068993060806820),(1420,3837386660635610390535),(1421,53332622385169),(1422,9002984003701568995476),(1423,69827176357953),(1424,486445941139071012),(1425,999917878961823879),(1426,13825794191),(1427,103912372445249),(1428,486445391383175204),(1429,8301994206003068993669),(1430,4058752127208035762198),(1431,7822122132367738052740),(1432,139650863194285),(1433,117657945956485),(1434,16443228326),(1435,9298023809294114586780),(1436,74357239914028594649227462),(1437,29139474219027),(1438,9003024536098215329940),(1439,9076811514592278274246),(1440,118761685827731),(1441,468429892288282644),(1442,1117010915222388856),(1443,73752924596188818204934349),(1444,869298644079460514),(1445,135253286338695),(1446,66497856833789775383339156),(1447,314470321470415540720478142508),(1448,468430992404308006),(1449,1040457421158785193),(1450,8486452625797618516102),(1451,69823350833177),(1452,73752444805181622010978437),(1453,14429741209),(1454,74357424264355398253084825),(1455,9076838540034976899143),(1456,139654889914463),(1457,75566940623003356736667826),(1458,135251875913751),(1459,972865490711134341),(1460,8264843959344669401113),(1461,127006345150639),(1462,56631157776406),(1463,140200686010534),(1464,9076811516241478590614),(1465,4949452701291341344343972727504932),(1466,702645111263600673),(1467,8302003195060381991048),(1468,9372062948129247862844),(1469,7969952809929397239961),(1470,38219929686676849998174508130612289588),(1471,9335151509363181977757),(1472,454899300049502253),(1473,968391031027835033),(1474,1067447680156934276),(1475,9408911461862038323366),(1476,9408852906269715513494),(1477,1040457422433992870),(1478,74357498236005666696560802),(1479,88859885128367218314510359),(1480,127005539614855),(1481,1144019871287713966),(1482,9298023808193663434908),(1483,1031423832416747653),(1484,135252078354582),(1485,9076843046387410583687),(1486,76473819464163364680597666),(1487,127006345175190),(1488,468427692124086289),(1489,9408852906269715611798),(1490,747667363440779287),(1491,15101067328),(1492,8302030247444471775368),(1493,135251876954175),(1494,1139514620446482479),(1495,47833118220313),(1496,56631627538470),(1497,76775866442597092035838100),(1498,140200686035094),(1499,76473560916980466969755796),(1500,136901949825159),(1501,1062977067220328529),(1502,9076870068535266418886),(1503,73752444949314401467441285),(1504,9261364533069014925476),(1505,138553766617157),(1506,125355601207437),(1507,42041784859019079845907724175800262750),(1508,1099008066954502308),(1509,69825901289497),(1510,69823350931488),(1511,292763116058705949),(1512,127006345150630),(1513,127004935635091),(1514,69823350874141),(1515,468429892825489444),(1516,184665178586136583),(1517,14647138180723541983236),(1518,1144039658134085701),(1519,554003234286264358),(1520,1098977826223325317),(1521,8301827550826086908040),(1522,1144039658134380649),(1523,1026937271394050132),(1524,7785287196512965771396),(1525,121510263562405),(1526,1026919679208005684),(1527,138553766912105),(1528,1139534415213011077),(1530,4949452701289053749914950640992326),(1531,73752887684684622807072900),(1532,7047444454062500708488),(1533,4949472510446778586668704984178836),(1534,564567155771003225575670390932),(1535,32039670540121858879045636),(1536,454914145603788825),(1537,56826191711672146827321412),(1538,382843355748802580),(1539,144131132672245765),(1540,53332421550112),(1541,436884900734509076),(1542,56630687506451),(1543,959366238378950809),(1544,53332421550148),(1545,572010485097168925),(1546,572010485097603104),(1547,9335151496716247924893),(1548,2150158270771006118239079124811820),(1549,46731391868947),(1550,864775245390053404),(1551,21103644601263457654040081686669410348),(1552,9076798001594171441302),(1553,32038784983802034472189980),(1554,207993875794555023565875363844),(1555,108313439338637),(1556,50583642480708),(1557,959366236432547907),(1558,9335025395928627847325),(1559,128106796458149),(1560,604185167070210948325298184340),(1561,76473782561670216627486877),(1562,1144034165945630846),(1563,122608030015634),(1564,14647097636780345917465),(1565,468400752277372935),(1566,9371914346387263750270),(1567,125906229338245),(1568,564567156693471044646867304605),(1569,69827176046639),(1570,6174711875),(1571,69825296998447),(1572,91883048187080092137390096),(1573,16913014910),(1574,81915763957768),(1575,127558852821167),(1576,83015879622681),(1577,1013398437112283152),(1578,1032256),(1579,4021795574921199894572),(1580,207993875794555024665588318212),(1581,6107619353),(1582,486445941139406933),(1583,4021795574921199894577),(1584,32038895664264827462058000),(1585,3984965149810598518789),(1586,200118431744049),(1587,70126220933327874010955926),(1588,468396903785209861),(1589,22542136057876),(1590,14905446628856040955950),(1591,571992890025566240),(1592,69826370846779),(1593,468427692124020744),(1594,1107991623152009366),(1595,138552894742660),(1596,60480052568151),(1597,8412674663849263308932),(1598,9408979022453182972082),(1599,53332622934041),(1600,468430992672219143),(1601,468430992873758767),(1602,382828510462550021),(1603,572010484829126721),(1604,2150158270771006118245676999884844),(1605,468430992672809039),(1606,139103522553920),(1607,106115557138460),(1608,139101174407316),(1609,200118431785009),(1610,486445941273698372),(1611,468396903785332761),(1612,69825297129531),(1613,119687567288490562035482690),(1614,139101174407332),(1615,8264848494286016135264),(1616,5111771402567281864138860839272596),(1617,17614157431096058850378155918396276740),(1618,548928),(1619,16443154516),(1620,1148555359436914878),(1621,9003002018100078477460),(1622,1032299),(1623,3837377657284981891077),(1624,54432000286740),(1625,468400752277356569),(1626,3837386693622905561120),(1627,118210252152982),(1628,9298118379386046660742),(1629,53329065615382),(1630,972895727079120967),(1631,423386199231766547),(1632,1783486482179801134),(1633,1144020420103487504),(1634,106115557138606),(1635,8301741982433502462088),(1636,468400752277233669),(1637,33551602663459632861003820),(1638,117110941851805),(1639,15053115172981817532478),(1640,1040457422366646434),(1641,14362878038),(1642,69826371108929),(1643,17114792056),(1644,292768064599228445),(1645,102266461036706),(1646,108308875231240),(1647,136352394887288),(1648,468429891281420293),(1649,53332488609824),(1650,139654888955999),(1651,9187505472788638302376),(1652,604183655728356383366185123981),(1653,9371914347487110922366),(1654,17114595424),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1657,572010484694515741),(1658,139100368904339),(1659,999917328870326343),(1660,9076798001593969074199),(1661,32946807658217446583058476),(1662,436895898468089885),(1663,7674633752568625479820),(1664,7859209291242790887558),(1665,73752444949314404689027219),(1666,140199880605846),(1667,66498484090639526938181777),(1668,468427692862636064),(1669,954862087519248519),(1670,17593863946247),(1671,47832312815641),(1672,130307430326404),(1673,569520123673129509918369030209),(1674,6510207008),(1675,3837386691975785865248),(1676,11215841098488600633360),(1677,468430992672694351),(1678,9187523500931043066009),(1679,1148545463832068262),(1680,9408902454111483855017),(1681,752158319288500311),(1682,6510329873),(1683,116004651442196),(1684,436900846606229533),(1685,11140587543),(1686,17593863929873),(1687,9187451443338951557268),(1688,122604070322238),(1689,35735805788177),(1690,127006881947798),(1691,40878426359450087458638480498427609236),(1692,609136020865042665328319053961),(1693,9076770959651415163015),(1694,9076798002144061571225),(1695,7969808679346279424133),(1696,10773348927599706152964),(1697,126458804101254),(1698,609136020532996765652402487430),(1699,74357424381469331744276614),(1700,7969961813278951940243),(1701,7600954872562059493510),(1702,139099495727144),(1703,972865490711117959),(1704,454910295165706260),(1705,73752887527039391577047172),(1706,76473782561666368001245357),(1707,9003002020299101733012),(1708,959370086871089300),(1709,9003056068993060610221),(1710,117110136447109),(1711,53332153073729),(1712,138001461330070),(1713,5903665252851260727429),(1714,9076770979996407218326),(1715,9076653866057747701847),(1717,4021795574921199894565),(1718,2150168177918503742550628370685956),(1719,1031430430090764457),(1720,9003002018649834405957),(1721,468429893161099300),(1722,9003024538847128756372),(1723,76775312702481815798055038),(1724,999917878961578119),(1725,1031423832416821381),(1726,69826371084375),(1728,69826371051545),(1729,139652338819167),(1730,75566940623003906559590578),(1731,9003002018649834406021),(1732,1031449123063652486),(1734,9002898420463094104198),(1736,29139004497942),(1737,436878302859436054),(1739,887308094182588581),(1740,4685909891720541642781),(1741,8302025742199402438809),(1742,549711876332749477534313398420),(1744,88859885128367218314510342),(1745,127008962560169),(1746,1031427680908943508),(1747,69825498636355),(1748,9372085499664435216408),(1749,572013783833829441),(1750,544974042382540808),(1751,544991085618315332),(1752,8523368657784919343254),(1753,118478567704390695104086022),(1754,382838957635182617),(1755,69824827367449),(1756,792726454291046533),(1757,9335178530960543547549),(1758,9335065929974743187604),(1759,9076770979996205965462),(1760,8302007716801951219860),(1761,1144037465621479623),(1762,9002984002601856114836),(1763,8707908164912011411631),(1764,292768063391268881),(1767,9076798002144061571207),(1768,8191327264457945694343),(1769,53330676531248),(1770,604184865318429938479590047876),(1771,9076770979996205637767),(1772,53332622811168),(1773,1135033556243505174),(1774,1139528917520195737),(1775,720660063086247957),(1776,9002826357370961207429),(1777,1040457422433755271),(1778,968373436022988947),(1779,9003002018649833898131),(1780,8302007728900203028615),(1782,6979870728),(1784,9076798003793396162695),(1786,572010485164253209),(1787,614085967227608350223638904980),(1788,1013431976379072665),(1789,122602056712224),(1790,436884902144081949),(1791,125906229428372),(1792,12839352759550854438940),(1793,53330676531260),(1794,1107983376009314367),(1795,9076798003793396162710),(1798,572010484829167638),(1799,972895727280791687),(1800,4501446951832146714645),(1801,69825297096763),(1802,83019436843090),(1803,136904567357609),(1805,968378385436033174),(1807,12876304794493026664514),(1808,752158319288533062),(1810,1144037465621381325),(1811,136904768659609),(1812,98410317651988),(1814,53332622835737),(1815,609136625549358436971187585158),(1817,2150165702038314504837535380291612),(1818,105007723020320),(1819,1144037465621504206),(1821,9187437930889862357145),(1823,9076770979996205891737),(1824,69825498456124),(1825,292749920375586836),(1826,35738289143837),(1827,17282053276049279143041953820531924996),(1828,1148541614467629209),(1829,21103746020740325405992512624756146180),(1831,1139510222869700741),(1832,103912372183072),(1833,851250155071479837),(1834,130857387729065),(1835,138548129570897),(1837,1071984268623061157),(1838,32038674249289998237229062),(1840,1008926177124515936),(1841,262470492037476332790507159556),(1842,468427693399597124),(1843,122060287959187),(1844,454892702778335252),(1845,1044931881915957381),(1846,954848886466486293),(1847,8744747577974843482260),(1848,67103352950413652806238343),(1849,118211661512857),(1850,549710667369995814319500083332),(1852,47833118089236),(1853,14647012045846229434372),(1854,119687567288493311217205314),(1855,1648378493358686257),(1858,4021858607171692167176),(1859,1071984270166507591),(1860,436895898468458528),(1864,3837377660034230853640),(1865,1107983376008601623),(1866,1108003717779865753),(1867,972895727750684807),(1868,5903665252851260653701),(1869,972865490711109768),(1870,2251609936497483573855380341899308),(1871,13745371881480),(1872,135252682383526),(1873,382835107062530056),(1874,69825498677328),(1875,972895727750684808),(1876,66498963746517840032841861),(1877,2251609936497372893390938420232236),(1879,15089914069593136472110),(1880,17614238568164229386743457245607403566),(1881,572013783833829438),(1882,2150190453584401461496005454520324),(1884,436884902143983641),(1887,8707908163813708046500),(1889,122602056810576),(1891,35738154827793),(1892,126457663250599),(1894,2398315446753254703125),(1896,436865108451426312),(1897,572010485164728400),(1899,454896551270432809),(1900,55531042127892),(1901,105011884073051),(1902,14905541226988472623148),(1905,572024229798355023),(1906,247613398103503846055725809668),(1907,69825901322327),(1908,3837377666631099293704),(1912,468427692728123400),(1913,8117540287059636330629),(1914,3837377684776531107872),(1917,7969952790685863182469),(1919,53332622876701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190426d870d06a9 0x17fc24b814b0102 0x52e3ae80c9127e 0x20416dc6491309) (w 0x1d140a580c906ab 0x29242278d5e927f 0x32424b808109b6 0x1ce4310851e9363)) (q (w 0x26c44b283bb0b9a 0x32424b808109b6 0x52e3ae893f0296 0x28a2310c64911ed) (w 0x1bd45db493f9c9e 0x218432188629363 0x190426d89c693c7 0x55c12380c90102))) (q (q (w 0x28a432789629453 0x28a6064867b0102 0x28540a9844d1491 0x220a50ac4db03a6) (w 0x278c4de8d130c86 0x1f4424b8d99142a 0x2df24f1c0c90102 0x125c4f180d7140e)) (q (w 0x19ec0a5832102ae 0x3240408a290fa2 0x4840638b988193 0x118c1d487970082) (w 0x9fc4ba86d50782 0x3241648221125e 0x3260a5815709e6 0x2e1a090c64f12e1)))) (q (q (q (w 0x7f410088cb0d3a 0x3263ae80c88297 0x23d20abc3851c81 0x21a213fc8cd0ca6) (w 0x4a40a644978eae 0x8f6025823c8253 0x27e233dc12517b5 0x143a4b8c10709d6)) (q (w 0x9641984975807e 0x278e2dc8a5c84b3 0x35b450ac4e11491 0x28a603a84c508a2) (w 0xd4a52ec37d14a9 0x2b92530c1ff03fa 0x2b961ee832d0762 0xcc45e4820b10c1))) (q (q (w 0x1a2c397837b0556 0xb7c2528c1e90c3 0xec41f08a170e72 0x37642bc88610f12) (w 0x16e44f185ed0bde 0x1bcc432800510da 0x215433c80c910b6 0x21540e088510e8a)) (q (w 0x267c2558eaa894b 0x148429281f109c2 0x27cc2dc8c991bb2 0x4940e08865000a) (w 0x214c42a8679094a 0x1296568875f10a2 0x65a430c2090e4d 0x1f024f1c0990232))))) (q (q (q (q (w 0x238446c47c191c2 0x1f063e08761094a 0x1294470c75d10bd 0xb2c14a44a58f82) (w 0x2b462628d6c8f83 0x2df6123870d1c5d 0x16942c885a10bc5 0x390c74983dc8bc7)) (q (w 0x131c3034b87838a 0xe147148b86976f 0x17fc1118ad6970f 0x280c30e8ad297e7) (w 0x267c39983b10d22 0x1c342dc89c70d7a 0x242c1238279138f 0x24ea569c4a51cf2))) (q (q (w 0x1492689c4050802 0x36042e686911d0e 0x39e409687471232 0x2b4e56984a5048e) (w 0x35a61bf83870f65 0xe261c083890f65 0x84456a841113e9 0x129432f8ad28423)) (q (w 0x197c4e349f58ebe 0xc3c1964ad3848e 0x217c56989f295ab 0x12964fa84a50eba) (w 0xec431f86e317a1 0x7c44cf84270d22 0x27ce38685210a4a 0xf8a4fac1071059)))) (q (q (q (w 0x35fe1c183310532 0x1b4c36d871509e1 0x109c34889c289e3 0x9824e1cda31caa) (w 0x7c1ff4d8185d6 0x107c20c84830036 0x363e20388be9b17 0x271a6cacdb7120d)) (q (w 0x74c1ee4d99848e 0xfe41fd851e9b3f 0x2f6c2558cc09b47 0xc8a660c52503e2) (w 0xee47254dcb9b6e 0x35b42708d7d142e 0x17bc6ec8dcd898a 0x368c2728877157a))) (q (q (w 0xec46674deb8b72 0x25a41a88dd9199f 0x29242908125028e 0x37ac4fc86e509b2) (w 0x35c28c85511b46 0x177c06d80eb01ce 0x37320a3c70d0b72 0x51c6ca4dcd8b72)) (q (w 0x51e25280c91b96 0x51a6cac7711b65 0x121c22d41478ebe 0x2f660978bd89b67) (w 0x23a2097c12f1a19 0x267a0a3c1471b6e 0x33040f88521058e 0x51e3af814683e3)))))) (q (q (q (q (q (w 0x17ba686cecd04c1 0x16e42728ef11b9a 0x51e3ab81469b97 0xf8c1ee83b514a9) (w 0x37ae0a3867c9b9b 0x376402684a11945 0x316c58a81510bde 0x360c09681bb0a6e)) (q (w 0x1d1428c898f127a 0x37ac25280eb028e 0x37ae2d0895a962b 0x2c546f7c7451201) (w 0x16446f54147828e 0xf401b80b4962b 0x1e2c07d4deb8846 0x2f6a07dc0050eda))) (q (q (w 0xcaa6f9c7730266 0x382e07d8e098056 0xd5a70cc14711c1 0x8d426487a9199e) (w 0x94634845f0e4e 0x49406080fb0056 0x101c52483610a42 0x27e428786e509b2)) (q (w 0x216c06b884b0b4a 0x326a015c5b90192 0xd866ec85ef1826 0x3c406f81b51be6) (w 0x146432a85510056 0x177c43280050c3e 0x2144434870d0b72 0x51c42984a515a6)))) (q (q (q (w 0x1d5c0a3886d1c32 0x147a0a3c7450057 0x4d45e944a596be 0x2f4e092879496bf) (w 0x10fc31f84bf00d1 0x267c2528738887f 0x2afc38a8424894b 0x2f5443944258e6e)) (q (w 0x258c10586069937 0x382a667c67f0d06 0x333c397842506f6 0x4c409987150d76) (w 0x2f543ca8b1f157e 0x1bcc0a283bb0b9a 0x25c46c80c90caa 0x14640a388af17a6))) (q (q (w 0x1e565ea8880884b 0xcc2212c4250b4a 0x112610588bf0892 0x7c2457c3c30f11) (w 0x10941914ccf8046 0x1c6c3ae896f12d6 0x1d744a144258eae 0x2f22212c0c9084a)) (q (w 0x1d7c4834e0b8de2 0x1644274850c9c33 0x195c10b4e1d8de6 0x1b0428f42178d06) (w 0x13643608b729c47 0x38a610c833a96e7 0x31d2715c0e702a5 0x2b22717c525024a))))) (q (q (q (q (w 0xcf2564c1af01ae 0x2d945d84e31822a 0x38aa5b2c42f0a4a 0x6bc0a94e39838a) (w 0x120e24184029c7b 0xb452a82bd0ef1 0xcc4362830f0622 0x82c3fb8ed7117e)) (q (w 0x3c46f94e438ca2 0x8d45d24e4b81be 0x2e965a88b6d1332 0x390c5e74e4d8b72) (w 0x2a32721c1cd070a 0x16142f84e4f8b92 0xb7c1f04e558992 0x304c3f086769cb3))) (q (q (w 0x38c233bc5ef04fa 0x36dc5e6885f06f6 0x1f46c04e31862a 0x38c60d98e309b03) (w 0x22021dac3b519b1 0x6ec4364cd99c62 0x397e0398ee89c63 0x396273bc3d11c65)) (q (w 0x6cc4404e598772 0x2bf62bc8afc9cf3 0x21da740c1b5111d 0xbe414a4e83836a) (w 0x2afc0cf89aa9d0f 0xe3c1d149ab9dae 0xe8e08a8514871f 0x2e02745c74511cd)))) (q (q (q (w 0x131c76e820f1642 0xe145e783dd0576 0xc54728833c9643 0x2c825c0c8cd11aa) (w 0x9f43f08b810c9e 0x304c64c8dd90bde 0x1bcc0648e8b0b72 0x73446d88df11a2)) (q (w 0x1d1456648db9a9a 0x28a46038d6c9643 0x304c6ec85ef04fa 0x1d144738acd1703) (w 0x73446f88d10a32 0x236c745c8511ca3 0x9f473b48db9a9a 0x3764746c5ed0bde))) (q (q (w 0x239c46f88d10192 0x70428c8745159a 0x228a46dc8db1a9a 0x20543f286511c96) (w 0x37642f7827d0fc2 0x37ca451cc130b72 0x8c566cbdb0262 0x236c45188e918f6)) (q (w 0x32942f7827d0fca 0x243460985b91bb2 0x6d43af891118aa 0x310467481969147) (w 0x7641c788e91883 0x132c2258837117e 0x43c2d2890d0de6 0x83c393438f90ee))))))) (q (q (q (q (q (q (w 0x1f143d587a90716 0x114434c881b1046 0x292402886511332 0xe3c2dc8e130a42) (w 0x285c6be8a49058e 0x17bc13e8e3309c2 0x32940648dd90bda 0x194462a85b91222)) (q (w 0x1d7c451890d11b6 0xe2e70f858a841f 0xe2a1c7c19f142d 0x114442147c597ae) (w 0xe3c3e285e90992 0x292429089990b92 0x30741058b73057a 0x21dc2d2810f041e))) (q (q (w 0x329437980c91146 0x194462a85b91222 0x83e3af890d11b6 0xe3e2dc81c71701) (w 0x17bc13e8c5b0715 0x16e40648dd90bda 0x24441078855071e 0x6ec3af8ca518aa)) (q (w 0x83e3af820f10aa 0x17260c0817f0661 0x328a421c07312d1 0x25a40a6815100da) (w 0x301e0398c069147 0x26da674c07315b9 0x9f42f749b7886a 0x387e2dc8c549be7)))) (q (q (q (w 0x95e63c82571761 0x1c34011867b1765 0x390c48083cf18f6 0x95c4c28145000a) (w 0x37643df87e51036 0x140e685ed0afa 0x276c262898f028a 0x17bc0a280051c86)) (q (w 0x326433b4257839a 0x7346ec84e50cef 0x3243a282568cf7 0x514002867b0de6) (w 0x2c0a12bc8db041e 0x31e610780c90716 0x390e12b8145000a 0x9841be82c3098d))) (q (q (w 0x82c45e88bf14ee 0x2c0c6d4855d1202 0x51422584510382 0x147c3a286511abe) (w 0x1ea411e42c389c2 0x81c774882304b6 0xc4a11eca8d0d32 0x1b1c12d80c5041a)) (q (w 0x26ac11e85fb0c4e 0x147c02883d507a6 0xb0a062c3b90a42 0x236c1078e4307a2) (w 0x13944c7420d84ae 0x95e0e08dd8847b 0x81c35d85fb1519 0x12445eb848d0c0a))))) (q (q (q (q (w 0x83c12b820c8587 0x357a106c745047a 0x836107820d098a 0x1464189c7451b05) (w 0x228c237420d841a 0x21b42be8c07098a 0x37642f685ef047a 0xf460e68da30cf6)) (q (w 0xf4e237896915b1 0x14643a28d8307a1 0xf46107820d11b6 0x1d1411e8da318f2) (w 0x1d1458f886c8abb 0x83c2f6855b041a 0x19ee2ae8c5b0aba 0x1c5c50b80c51af9))) (q (q (w 0x19ec0e9886d1932 0x1944107855d09c2 0x368c3a2820d11b6 0x128429b886c818b) (w 0x1d1410685ef04fa 0xea45fd427d818a 0x15762d286f30236 0xac4318693136d)) (q (w 0x74c436884b0aba 0x83c062827d035a 0xf4410688db0ca2 0x121c45e402b8e8a) (w 0x15742f488530916 0x74c436884b0586 0xac2308dd9035a 0x83446d8651041e)))) (q (q (q (w 0x318a015c74507a2 0x1cc657815318be 0x2402062c65107a6 0x1bcc101820b182e) (w 0x122c243860a84fb 0x31413e87c50be2 0x24f44c7888f03a6 0x16e42db85b110da)) (q (w 0x83c06487450056 0xf4410688db0ca2 0x7342dc86768057 0x25cc10788db018b) (w 0xac3a2897b124e 0x83c0648e8c841b 0x25ec2dc892712e6 0x704015820d0e8a))) (q (q (w 0x16e46f9420d841e 0x16e412b820c84fb 0xac107874512f6 0x1dcc70489b28057) (w 0x13c36284e30712 0x2d444cc8b6d046e 0x83e34886b8841b 0x17fc10b82a5178d)) (q (w 0x243a12bc6830cae 0x1bcc4748257041a 0x1d7c4888ca50056 0x3152106cc550b72) (w 0x313c3cb42a59c9a 0x17fc5e482291526 0x834152890f0cae 0x1bcc60987e50fc2)))))) (q (q (q (q (q (w 0x329401586831a9a 0x37cc3af89111136 0x17bc26185ed0af2 0x1faa106cc550b72) (w 0x2f2435c8e5b05f2 0x266441b890f0cae 0x13846be86910996 0x32410688771c66)) (q (w 0x329401586830de6 0x37cc3af89111136 0x17bc26185ed0af2 0x38ca106cc550b72) (w 0x83442a838f18b6 0x16e46f985ed0bde 0x1d7c6528c551222 0x27fc399420d8192))) (q (q (w 0xe3e35e899f0587 0x19541068e1f1bb1 0x20841c7420d9a9a 0xa945fa84290fc2) (w 0x161419688e9022a 0x17a42bc818102fe 0x31544888145000a 0xe3a0bfc4e10d8a)) (q (w 0x13143f08821054a 0x14270817f0992 0x5fe62a8911028a 0x1ac474811502cd) (w 0x6b42f4845f0b92 0x97411a89c6854b 0x80c20382a508a2 0x195c2ff8bc90c26)))) (q (q (q (w 0x2664290890f024a 0x5fe62a817f0a3e 0x1dc217851b1981 0x1ccc163845f17ea) (w 0x1454203899f0d7a 0x67c5b642a589b2 0x13243f08821071e 0x14542038e65054a)) (q (w 0x1426c84e1133e 0x95c3588636854b 0x195c62a89bf0e1a 0x2664213890f0bfe) (w 0x169408782a50a3e 0x3154341817f10ee 0x514106802b0de6 0x387c3af89111a9a))) (q (q (w 0x13646b8845a82ff 0x2ab212bc999085e 0x17fc0a38a090752 0x1a0c12b890f0cae) (w 0x226c3798c550b72 0x215403f8abd0b4a 0x5fc2a8875f119e 0xac2ef87110a32)) (q (w 0x1954467417f841a 0x1a6a0bfc17f0ebe 0x2d443608629046e 0x1ce2106c999085e) (w 0x36ac1dd84771cfe 0x80c5e4425791ce 0x83403b89850e4e 0x2b340008257018a))))) (q (q (q (q (w 0x1f843f287a71042 0x13143a2823d0d06 0x16ec5818d5f0afa 0x83672a8145000a) (w 0x10bc3608b8f0a49 0x67419542579332 0xac379820c833b 0x15f42f6420d82fe)) (q (w 0x26c55642a58b62 0x43c0ec8657032e 0x232c4248985042e 0x1bcc58f8da9111e) (w 0x156c4cc8683028a 0x132c2628e3309c2 0x514002802b0192 0x15e411e8dd9041a))) (q (q (w 0x1d142f7817f0bda 0x301c568420d8b76 0x8f474580c510da 0x37642f782a50e8a) (w 0x3160bf820d1b46 0x301c237896902a1 0x21b44c78e5500fe 0xa943a28e8b127a)) (q (w 0x83406285b70b72 0x93c50140c582fe 0x13141c5438f8cae 0x368c6ec85ef0192) (w 0xe3c41443d1847a 0x25c457588630d22 0x21b442589991afa 0x1b746dd438f89c2)))) (q (q (q (w 0xe3a1e9c3a9185a 0x1c4428c855118b6 0x147c21385790bbe 0x1d142f683d109c2) (w 0xe3e062820d0056 0xf461c785191641 0x35c28e8cdd0a1d 0x154403f8c6b02a2)) (q (w 0x21b42ef87110a32 0x1d1444785a50b72 0x3141c783d10b72 0x3160bf81c1041a) (w 0xcf449487c90f2d 0x326c46688d5062a 0x17fc309841f0192 0x224c32086f3158a))) (q (q (w 0x239c0158683018a 0x31432a817f0e8a 0x85c3e18dba841b 0x239c34186f3137a) (w 0x834562874502fe 0x31432a802b018a 0x15f42c28ca2841b 0x21447288872842f)) (q (w 0x31432a820d02fe 0x15441e9814682ff 0x5fc3888519158a 0x31401585df0d06) (w 0x3c4108402b841a 0x5fe1df8738818b 0x8f40628acd0fc9 0x1fe470040c592f6)))))))) (q (q (q (q (q (q (q (w 0x266412b84e10f46 0x376415280c4841b 0x2752062c5ef098a 0x31410689850cbe) (w 0x1d144248309011e 0x1401582530192 0x17bc26585ed028a 0x282a062c2790382)) (q (w 0x24fc4d8837b1c6a 0x232c48089db13f6 0x1bcc06481c10e8a 0x3160158279018a) (w 0x9e65698ba5121d 0x13843d28ee30fc9 0x13944cc82570d7a 0x28e46238d68871f))) (q (q (w 0x304c3f084e5179a 0x37cc2728145000a 0x17b46ec8e771bb2 0x5140028df30bde) (w 0x31413c81c109ca 0x3163af802b0192 0xf46287892902d9 0xf4e62a89c3121d)) (q (w 0xf7419882bb1a31 0x11de1c28bcf01e2 0x2b3228dccd111ed 0x95c1e9851b08ee) (w 0x11bc3f287a90f76 0x15f43af8745047a 0x17b46ec84c50996 0x1412985190bde)))) (q (q (q (w 0x6d449782c9028a 0x31521e9c0c50056 0x25c4c2427984f2 0xe0c53986b8812f) (w 0x25c6be8a8d0d22 0x156c290812504f2 0x1d1411e838b09c2 0x1314106875f0a36)) (q (w 0x17bc2f68dd90986 0x1412980c90a32 0xb243418665028a 0x1d7c13c4097925e) (w 0xac04b81c10056 0x25e2dd83d3018a 0x31607580db0ef5 0x8362f784510a49))) (q (q (w 0x3643b98e551cfa 0x37641c74279804a 0xf4e3af88548593 0xe3c4364477812e) (w 0x51c4318dd90e8a 0x1401582530642 0x38545f4451b812e 0x18045768c7d09b2)) (q (w 0x1c7c427802b0de6 0x1e5a28ec0970e12 0x1c2418a83a71312 0x91c3c98bd08abb) (w 0xf04544851d0432 0x357442786f30aba 0x147604b83150056 0x94c1c785850bd9))))) (q (q (q (q (w 0xac45c884b000a 0x146c429851d10da 0x2b4c431438f812e 0x1474436802b071e) (w 0x16ec04b851b10a6 0x38ca1c7c4770382 0x343c62d8537086a 0x8f42f785ed1bb2)) (q (w 0xe3c3a280c91b46 0xac12982c8886b 0x1d1421a890111d6 0x10d63af890e8593) (w 0x11de1648097028e 0x13413c84e31849 0x5342908525004a 0x372a13ccda302a2))) (q (q (w 0x28a40a98add01b6 0x26146ec85ef1b46 0xb244be88f70e8a 0x25c0a3838f08ee) (w 0x4b45b640978b76 0x11de2dd838f0593 0x7d44428b811309 0x1d1411e8279024a)) (q (w 0x11dc1c783210192 0xc4c01580971172 0x2c2c0fa42798a32 0x9e41fc83fb1256) (w 0x6ec015809708ee 0x51c4314097871e 0xc4e327890c84f3 0x25a1c7c64f1105)))) (q (q (q (w 0x1d7c54b41218242 0x366448c43fb812e 0x1d1404b86410ebe 0x33421fdc02b07f6) (w 0x39c5c34477925e 0x19245ea88f68a37 0x2854719451d85b6 0x17b42f78dd9089e)) (q (w 0x704227c5b904fa 0x25c064864912fa 0x14740a2800507f6 0x25c1fd874505b6) (w 0x13946d3844e8a3b 0x1924431444f8b72 0xb6c5ea844f03a6 0x324310851d0e8a))) (q (q (w 0x23ea1fdc3fb012e 0x113e436890101ce 0x1e5c66d823f04cd 0xfec11083c1072e) (w 0x19040158121125e 0x36645f24121812e 0x4843a280970c82 0x146409084770056)) (q (w 0x9c0a9402b8056 0x25e2178aa0804f 0x2c7c2e686bd1331 0xac191867d0243) (w 0x11de6db885e87f7 0x1d7401583fb12c9 0x13964b487d887f7 0x21b228eca511ad1)))))) (q (q (q (q (q (w 0xe14722455d93b6 0x16c608e88288b0b 0x32fa2e4c07519c1 0xac17344e389c6) (w 0x19de0158a4085cf 0xac33b87310849 0x26f466c43fb87f6 0xb9c01586f307f6)) (q (w 0xac33b84770cee 0xf6a015c75d05ce 0x1c3475042e78772 0x1d5c43743fb848e) (w 0x292233bc02b08ef 0x222c2d2810f16e6 0x10bc3a2899502ae 0x260447e820b0c8e))) (q (q (w 0x1bcc4b5897711c6 0x19ee33b8e270056 0x19ee33d87570cd5 0x233233eca7110d1) (w 0x1a6642988f314e2 0xbb617687770f6d 0x8d40928a1913f1 0x2ec406b81511116)) (q (w 0x154403f8c6b1c56 0x14643ab897711c6 0x19dc015849703a6 0x1d5c4c046778cf6) (w 0x19de01586770d63 0xac33b875712d5 0x19de3ae867b0d32 0x1cb428a86d716c9)))) (q (q (q (w 0x31ec607833d0086 0xac4bb86f3022a 0x26542dc867d062a 0x1d5c3a2896b11c6) (w 0xac358802b0cee 0x20c21f46778eba 0x13a42018925049e 0x108c28a86e109d6)) (q (w 0x278c0cb8931013a 0x357c265884503b2 0x1c344618e4106f6 0x754533467b821e) (w 0x15e4379867a8cfb 0x51c2dc81c10bda 0xf8a33dc02b0642 0xe1460987e1033a))) (q (q (w 0x1314264867b1116 0x261c49a81c11abe 0x19dc01589770416 0x21a20cec02b11c6) (w 0x19de0d681d914de 0x310433b867d1089 0x1bcc2d2811b0752 0x19de2dc802b11c6)) (q (w 0x3b7472c8d6907b9 0x13142648c130fc2 0x73405881cd1402 0x261c49a86771116) (w 0x19de015899511c6 0x19ee2658bf91089 0x26540ce867711f9 0xac4b5874508ee))))) (q (q (q (q (w 0x9920cec75d0eae 0x87c23f82f3160a 0x23c0ec80130132 0x25cc10587f68cef) (w 0x1c3c2a189ea8cfb 0x1ac6764834c8d33 0x18a238fc11d172d 0x14ec29747278c96)) (q (w 0x754586477789ce 0x1e9e34f8bbc83ab 0x1cd43b483bb1221 0x14ba33ac6710cea) (w 0x19d4656452f8d9e 0x1cc42e0823c8ceb 0x19c405747b792ce 0x19d43db40af8ce6))) (q (q (w 0x28cc27d4673995a 0x346c2518e228ceb 0x14b45a58ae08947 0x18e431d83530d3e) (w 0x1f0e36485328f6f 0x1f1607a83851809 0x1fde483802b1211 0x1fe60a88cf908b9)) (q (w 0x20a60dc81b7106d 0x214647780c911e1 0x21be01580c91021 0x14ec5f8811f1b79) (w 0x103464a487389ce 0x226e5ef87349127 0x38fa451c07f1c79 0x1b2429748cf8e1e)))) (q (q (q (w 0x50409f83fe8a5f 0x544012814c91ab 0xc6c17d83cc91b7 0xbee1a683530596) (w 0x143c289856b0b59 0x165c286456b8df6 0x14ca488cd8b11c7 0x1b4c36e87151a62)) (q (w 0x1b443728dc48dbb 0x12c026862c8e2b 0x35d23e5c7cb02a2 0x352493c6fb0236) (w 0x24be277831d027e 0x242249fcd210ed5 0xb5c55d49678102 0x1e26141824d0f12))) (q (q (w 0x131a222c44513ed 0x348c1a644c78766 0x324015894292d3 0xc5e5a4831692e7) (w 0x2a2c466827f10cd 0x80431d427f91de 0xac428498983fa 0xa7412d485191e2)) (q (w 0x283a103c2071652 0x1d2c148828b0e06 0x1a0c705428b9186 0x21bc5ad88268523) (w 0x231c00c8013003a 0x7f400c81a69187 0x155c28f41a78402 0x123405249ab89c2))))))) (q (q (q (q (q (q (w 0x123643788c6814b 0x231a437c5af1601 0x7ec75f49b18e8a 0x230c42749b78402) (w 0x350c29a49bf8516 0x139c387813d1602 0x10ac22b49c38a7e 0x371421149d59a36)) (q (w 0x20ce0de883293d7 0x1dca336c0e30cd9 0x137c27d49f78866 0x38ba500c0e313ff) (w 0x10bc0ff82850e06 0x213c4df8b5b1156 0x22ac54388cb0b9a 0x7fe42789bf16b6))) (q (q (w 0x22ac0ff848d126d 0x64009801d16b6 0x7ec58b41ff909e 0x3bc6a842018402) (w 0x12362cd850e850b 0x1de2427c59b124d 0x34ba076c0dd01da 0x1fc75149278a7a)) (q (w 0x285637d850c941f 0x39bc30d82ab1699 0x12362a2848c9453 0x355a1d1c6fb0745) (w 0x18c5b74a338df6 0x209a031c315176a 0xdda520c1010222 0x4e441343778272)))) (q (q (q (w 0x4546ac4a49826a 0x29be0868cc694a3 0x29de0448083104d 0x209e043808d104d) (w 0x1f2c3b8c0db0ee1 0x30bc6974a878bf6 0x1bbe37783391b8a 0x265a549c2eb1d8d)) (q (w 0xfa427c4aa18192 0x1b94377871287d3 0x38ea377ca511122 0x22462a386ed13d6) (w 0x1e9a4f5c42f0a6d 0x198c57447a78876 0x2b166188512955b 0x38e444785a5132d))) (q (q (w 0x2b7632c88a895a3 0x2ca4bac04312e9 0x3b42575c0bd0966 0x2c364478b0b81ce) (w 0x25d2585c07f1615 0x2c5e08980351752 0x249a58fcaa91329 0x249e2738043007e)) (q (w 0x19542ff824911cd 0x30d2590c64105b6 0x174c2e88d8b11c6 0x2092471c6f709ce) (w 0x195459088e70446 0xa541b98e1a9643 0x313c18e8aed048e 0x223a5a6c70b027e))))) (q (q (q (q (w 0x46c4738b519146 0x2d9606b89510442 0x47c5a084b51ccd 0x16842c885a5186a) (w 0x30d2282c9970a0a 0x106421e86e70ae6 0x14346e788310c1a 0x10f638786f709ce)) (q (w 0x213406b8a7f11cd 0x209421e853b12de 0xcbc186803f0a0a 0x21b410180d71202) (w 0x239c10e8c74887b 0x1d844b781c718d6 0x41c44783851232 0xc344cb843d018e))) (q (q (w 0x2404387832f0662 0x80c4a8886d16ca 0x7e448c443d81ae 0x20c46eb805d11f6) (w 0x223c273853f0e1e 0x33ac4ed810f104a 0x35c01f843d0206 0x2c0221ec20312a2)) (q (w 0x14164a8853f11c6 0x5a40d6886f0bd9 0x10c67585110af2 0x1bdc273853f0a26) (w 0x14144b78951087a 0x12ec2b487fa8ae7 0x130c21386b90a62 0x98422f845b05ba)))) (q (q (q (w 0x3714288820311ce 0x33ac3088407158a 0x139c29f85130086 0x1ac4a8843d0dee) (w 0x31cc424486f8ae6 0x144c203886f011e 0x10f437b84e70a7e 0x1ac282896f12a2)) (q (w 0x12d46c545058ae6 0x15ce52c85350ad2 0x33ac28282db0e16 0x14fc28985110086) (w 0x1bdc2738b1f1196 0x15ca282c43d12a2 0x362a2b9c70b09ce 0x344373856d0f4e))) (q (q (w 0xb6c590870b0ae6 0x10c37b84e71196 0x232c46a40d18c1a 0x139c28980430adb) (w 0x21be4a886f7087a 0x1ae403f830911cd 0x14c421384b708b6 0x17c42f684c30b5e)) (q (w 0x16946c5888f038e 0x2e8442485790b22 0x330c3b549db880e 0x12ec298476b8d72) (w 0x32f42f44531896e 0x35e405b4a5988ae 0xbe416c8e750146 0x1aac2c985690506)))))) (q (q (q (q (q (w 0x130c3b585310ff6 0x2e8442489db14b2 0x141443687110bbe 0x15e430884071b8a) (w 0x15cc58f8ac501a2 0x144c288804310de 0x254437b843d09ce 0x1c3c5b840d19196)) (q (w 0x3444b788e30a63 0x398a068c95110de 0x13142648555017e 0x1fec412806f00ea) (w 0x10ec220845b08ae 0x263c3858539084e 0x15ce0218407127a 0x139c2038cf708b5))) (q (q (w 0x15543bf46ab92a2 0x18bc3fd82b70476 0x1ae434884b71442 0x130c26284c90612) (w 0x1c3c29c842708ae 0x2614203893d131e 0x1aac03f806f11ce 0x101c5d088490c22)) (q (w 0x14ec4b784190ae6 0x139c282886d01a2 0xcac480423b92a2 0x1cac373830d0666) (w 0x3a1a2b9c20306f6 0x12ec25886b91cb6 0x1cbc39187211b16 0x1bdc27388cb0ae6)))) (q (q (q (w 0x254428186110c1a 0x239a258c0d10a56 0x12ee16e83091966 0x212411d84b1132d) (w 0x25bc282886d1742 0x3444a884070a76 0x239c10e8b4c8477 0x8ec16d8b210caa)) (q (w 0x2c7c37b88cb0c1a 0xabc5a6423b92a2 0x19542ff874911ce 0x1bdc46582db1642) (w 0x140e34189968963 0x14ae037804f02a1 0x1a6c41187a91b42 0x109c3168629058a))) (q (q (w 0x17b42d78c8b0a72 0x15e427382530376 0x1ae416b8a208ae7 0x17c42d784c30a72) (w 0x8d416e8e1b0bda 0x139c101825d1966 0x239c03f86e30af2 0x17e43a489850ae6)) (q (w 0x12c428186130daa 0x25bc37b823b1956 0x2c7c21e80d10a76 0x6ec282886d12a2) (w 0x21b4068853b12de 0x38c211dc9510a0a 0x34429d896f0a0a 0x30477244b192a2))))) (q (q (q (q (w 0x2c6422d8151005a 0x239c213807f18d6 0x13242d786650a72 0x80c49e85f10bda) (w 0x1414436860309ce 0x1904068853b12de 0x8ec3078cab0af2 0x12c421e89510dee)) (q (w 0x1fc3fc443d8e1e 0x195c21e89848963 0x6ec628423b8476 0x34429d896f0476) (w 0x346282886d12a2 0x88c21ec13f1879 0x34611d80d111ce 0x8ee2d185930029))) (q (q (w 0x140e0928cbb11cd 0x144c282c6f3132d 0x14fc6758043007e 0x140e273850310da) (w 0x15ce385843b1671 0x25d42cb858d0029 0x371406b88888c1b 0x1bec29d812509ce)) (q (w 0x16342118a148d57 0x8c443686ab186a 0x14ec2b9860d19d6 0x239c273850312de) (w 0x12dc3358e5a8a07 0x1bec297822d095e 0xfc30685130ba6 0x1c4429d843d0086)))) (q (q (q (w 0x21b2116c50309ce 0x144c447853f1b26 0x24044cb86f30b4a 0x8b44b7812509ce) (w 0x21b2257c03f0086 0x14645c18503812a 0x14fc65d886c8a5f 0x10c29784af12ea)) (q (w 0x8b44b788e7024a 0x33ac2818230895f 0x1464116896f095e 0x2c1c4c2422d91ce) (w 0x21b429f8bf6895f 0xc8437d80950aba 0x239c27385190462 0x370a281c95101a2))) (q (q (w 0x1b2429a85330ad2 0x139c29f89750a26 0x2c322b9c03f0086 0x141465589970b4a) (w 0x24042b9886d00fe 0x140c021803f0a5e 0x34411688e70bbe 0x1f0a281c951163e)) (q (w 0xfc30685130ba6 0x3742297c53b09ce 0x42461a88250ba6 0x285428985970b1a) (w 0x139c29782310df6 0x46c5a8452f8a76 0xc8447380d70aba 0x25bc29780430462))))))))) (q (q (q (q (q (q (q (q (w 0x34458f822d0a06 0x8c437d8bf712a2 0x25bc29d852f0086 0x139c58f822d0a06) (w 0x3672116c0d112a2 0x8c627385d10b1a 0x78c1e682471c35 0x111c06a8177032e)) (q (w 0x110425741e3904a 0xaac1568be503c6 0x8cc25a8283050e 0x1bec28485350a66) (w 0x25ec10186c90da2 0x8c42738043080e 0x78e02184e717ee 0x8c64c28783160d))) (q (q (w 0x11c423a85dd0a65 0x2fdc21186c90a07 0x235402184e703c6 0x35da0f1c0431196) (w 0x177429c85098882 0x11d42b6870f095e 0x14ec5f2842308e2 0x25ec273820303c6)) (q (w 0x2bfa0f1c043080e 0x14d422088250196 0x141c02184e70e16 0x25ec101823103c6) (w 0x2c7c068822d080e 0x8c44bd40cb92a2 0x10c46a80ca83c7 0x1bec68140cb9196)))) (q (q (q (w 0x20940928dd08463 0x17b444c814d0b5e 0x23ec0e689010aba 0x223c61a875f1232) (w 0xfc2bc85a50b42 0x144c286896f01ae 0x265c3798a2d1c3a 0x34406584e70406)) (q (w 0x142469a44af92a2 0x142637985148a0f 0x35c44789970b4a 0x14be48c832f0a36) (w 0x18fc14a86a91869 0xc6c65585a30b26 0x2f4459a888f0dc6 0x86c48083c31b22))) (q (q (w 0x14b421e821f007e 0x14fc43688cb024a 0x141a01fc2470e1e 0x232c01f88af0436) (w 0x368422585f0807f 0x2a1c65587a30af2 0xc54480832f01ae 0x104449e830d0da2)) (q (w 0x1a02283c5fb0f96 0xa5c05f8779102a 0x141c4268c75104a 0x1c3c129893d0f96) (w 0x104420588950bf6 0x2f944bd82030376 0xc6c50582948abb 0x157410d8c750786))))) (q (q (q (q (w 0x38822aec70f1196 0x141c0a8834f089a 0x10f410d83c30376 0x78c2fd855d024a) (w 0x80c465803f130a 0x25bc29f886d04a6 0x1c3c5f2897b0a76 0x36843d48856807f)) (q (w 0x114c22685f10bde 0x16d42f745079a2e 0x1dcc31687e50896 0x54c0a880c11c8e) (w 0x1f2c20584110a0e 0x17ec65a88951a2e 0x24f44c7898503c6 0x1fe20f1c1d312f6))) (q (q (w 0x112e226844b1bf6 0x12ec5688509127d 0x132c0fa88491202 0x117406b81250986) (w 0x74c388815302a2 0x1ffa25dc96f1232 0x113c29783110ee6 0x24f409281f51202)) (q (w 0x78c123870f09ce 0x1044205820304a6 0x17bc2f8855700de 0x21b448c81d308a6) (w 0xfc5f2897b0a7e 0x2c7c068822d0196 0x2544257853b12de 0x35c2828514889f)))) (q (q (q (w 0x17c42bc844f029a 0x78c33f84bb08a6 0x74c225820304a6 0x25bc387803f1232) (w 0x12bc29f886d0a76 0x34411680cb17ca 0x112e4a884e7163e 0x113e10f843d03e9)) (q (w 0x1b0c303844b0c11 0x91c22789010a5e 0x1c3c01f891903c6 0x21b412984e70406) (w 0x12bc29d896f0a7e 0x8b40658be512f6 0xfe4a88b1f01a2 0x32e151829d07c5))) (q (q (w 0x642068c5ff1265 0x5e2067c0c7019e 0x78e0cb81798ade 0x16ec0dd820d02a1) (w 0x13ac118420d825a 0x8c61728cb2845b 0x65a14ec6551965 0x265a0c9c1931612)) (q (w 0xfc4b0844b8056 0x105a01fc951163e 0x1744703444f890e 0x12ee2a18b0e895f) (w 0x1442282c30704cd 0x43c24645078b26 0x13ac0848510891b 0xa6419845098df6)))))) (q (q (q (q (q (w 0x1ba450d452f8536 0x15b60de8dc88abb 0x16b22b9c9e107c1 0x256a2d6c47108f6) (w 0x2a2306c4d3099e 0x4dc41642d985b2 0x10cc22d466b8276 0x1aae22088308d53)) (q (w 0xdd437385770e51 0x35618f80d486eb 0xc7e37b891112b5 0x1d222bbc70b0f4d) (w 0x202a342cd8b0d0a 0x4fc2ff824917e6 0x19041248bf3105a 0x18842ff8655119a))) (q (q (w 0x19ac29a424997da 0x1c2c416811f0882 0x19ae62389dc8c43 0x23a2374c78711fd) (w 0x1cbc3af837b179a 0x14444e581b511fe 0x37c4223472989e6 0x1c3c6df444789da)) (q (w 0xb6625f82d889db 0x12fe03a806f0ee5 0x1514478808111dd 0x1bdc211472b8a82) (w 0x1e8e3878d3c8ed7 0x1ff23d3c1bb10a5 0x1dac28847a98856 0x1a5c40747c38a1e)))) (q (q (q (w 0x18241508c570d02 0x1ab439747fb8c0a 0x202e2e08cd48fff 0x3892407c5c11c59) (w 0x2684752482388e2 0x2a7c39b48578b02 0x7ce64c81f290df 0x15da444c4091581)) (q (w 0xee43da45778cae 0x1ccc3af871911d2 0x205c22b84ab0e72 0x315c34085bd098a) (w 0xa8442b88f911d6 0x193c6088d730c0a 0x1cda40bcaf111fa 0x115c2f082c38586))) (q (q (w 0x206c07c80070872 0x1f943df878b0fba 0x12ac22b40078f7a 0x3e62de84c50e66) (w 0x4012843908b5 0x3e43f280070fba 0x22245258ed90b06 0x205c35d86c10bf6)) (q (w 0x23e44758a8b1822 0x23d432788510a32 0x304a003caf111fa 0x18241508c57036a) (w 0x23dc2fd8c9513aa 0x101c2118621090a 0x361c6ee81031396 0x14fc58a85110a1a))))) (q (q (q (q (w 0x1c47789d909ce 0x214447a864f11d6 0x1c6c57888fd028a 0x179c0a842a19bde) (w 0x13421c44ab80a2 0x17a22f3c45708be 0x1ea2310c5bd098a 0x13fc31684df09ba)) (q (w 0x36c23c5ccb109f6 0x1dcc1b047a98882 0x263450b866a8f7b 0xeec1f08d9f0536) (w 0x131429185c10376 0x6ec6ec88eb11f2 0xd4a335c80f0b82 0x205e387831d027e))) (q (q (w 0x3bca42bc113177d 0x36f447f48898226 0x79418580bc9197 0x36fc15088fe91c7) (w 0x139c09e853f0e0e 0x2bf44e548fb8c06 0x1bdc6c585130a1a 0x36fc27988fb11ea)) (q (w 0x16bc5d188f30e0e 0x139c29f89af0bae 0x2d1c1504513827a 0x1c6a47dc6f30b42) (w 0x256c34187210e52 0x1bcc58a88fb0542 0x36fc47f853f09ce 0x14fc09e84e70e1e)))) (q (q (q (w 0x27d2150c5131202 0xa7c30545138232 0x144437988fe8c17 0x37d443a472989ce) (w 0x23cc2bc88ff0b4a 0x1ca639482a110a6 0x1ca247dc5c118fd 0x140a394c4e71196)) (q (w 0x140e39884e70e1e 0x21ba0f5c1eb1531 0x23a45ab83bb18ca 0x20d2437c81511ea) (w 0x1de4437807b03d6 0x1fc0378075119a 0x16bc0d7815300d6 0x47c00b80bf1cea))) (q (q (w 0x101c02084930936 0x11c406b889711d6 0x106429817b090a 0xa840208a2d11fd) (w 0x1ca457888fd0492 0x139c2388503063e 0x1b74619404188ea 0xeec0dc8bcd06f6)) (q (w 0x28b424c876111d2 0x140c15088530de6 0x10647f804110ea 0x6dc41a860d149d) (w 0x16402f814d035a 0x35c15088530a26 0x23fa02fc12508ea 0x31c150805f10e6))))))) (q (q (q (q (q (q (w 0x1e9a02fc7290082 0x17c479814d0542 0xa844298041024a 0x214a020c72901ae) (w 0x256a02fc2a10cd6 0x14c205fc5d10ba6 0x6bc08fc14d024a 0x1ca415080d710a6)) (q (w 0x10402f88f3017e 0x17dc0d6811e83d7 0x47e2cd82a110a6 0x130c22f807b0b39) (w 0x1b242868407023e 0x21d42cd85131b9e 0x17c47980bf03d6 0x92439480d70082))) (q (q (w 0x214c2738af111fa 0x17c47940418542 0xf82020c0410a76 0xe4c1f9405f8536) (w 0x1bdc20f8caa817f 0x7ae0f085f6823f 0x1f92124c9df1075 0x126c210431f897e)) (q (w 0x3ac3b8403d807a 0x124e25084a288eb 0x7cc1c382e907bd 0x4e409a881085d3) (w 0xdac15387c0870f 0x49c095875a87bf 0xf8c0a882e50933 0x39ea24dc1b907ba)))) (q (q (q (w 0xac48d44a3824e 0xb5c1ab45039272 0x2b6386824d015a 0xb5e18a836b0679) (w 0x33416b80d3173d 0x31c5cf40cd8df2 0x1b9c1b7837313f6 0xc542ff870d019a)) (q (w 0x356c14a40c78df2 0x7437c85ff049a 0xc544d640cd818e 0xd02069c70d019a) (w 0x1be411386150562 0x33406988710563 0x17fc386801d018e 0x15c45cb40c7862a))) (q (q (w 0x184a066c6f90452 0x1a0c5ce87ff06ba 0x18e403280ad0f2e 0xc54386824f1266) (w 0x2b62ff8a090df2 0x184a069c1fb0521 0x334056868307fe 0x1be418a85ff01a6)) (q (w 0x36dc48b40ad818e 0x34e06988c685af 0x17fc11385710561 0x19ba158c6f9062a) (w 0xc542ff870d049e 0x33405680c7103e 0x356a056c3150bfe 0x29ac00d40cd8df2))))) (q (q (q (q (w 0xdcc37384e91b16 0x18d4570806506ae 0x33414a86f9062a 0x2b40d385ff189e) (w 0xffa1aec69f0e1a 0x184a1b7c61915ae 0xdbc25385138d5a 0x17fc1ae863b049e)) (q (w 0x2b40d380c70df2 0x8a41b7435d8e1a 0x18e431b824f0802 0x69c06386f90bfe) (w 0x2b61ae870d015a 0x100430986ad0c6d 0x31c1b78229094e 0x69e37c870d0bfe))) (q (q (w 0x18e21aec07f1b59 0x69c0fe89b70d5a 0x2e6a0d3c70d0bfe 0x521b7c70d0882) (w 0x144c1ff841d0d3e 0x93415882951462 0x1c3431d86371312 0x69c06386f9062a)) (q (w 0xffe2ff80ad06de 0x107400a8a311719 0xac420082290c32 0x31c37c83150e1a) (w 0x10ec2ff836f034e 0x3752063c0ad07fe 0x31c00981fb0402 0x17fc056836f034e)))) (q (q (q (w 0xd02056c6570df2 0x31e37c8227074e 0x2a6a0d3c5a10e5d 0x80637c83c31692) (w 0x2e42158c1391721 0x1ec45d943ff8282 0x217220ec3151566 0x20fa289c85b0192)) (q (w 0x362c3094531837a 0x183639588fc8b3b 0x25722cec6f70b39 0x1e3a31dc94d0192) (w 0x4242d8466b8636 0x70e07381c28b63 0x19be6038bd90ee5 0x1a0c3a48beb0521))) (q (q (w 0x18e412183948e53 0x15c43308da51522 0x197c2ff86f90442 0x198637b8d848ae3) (w 0x1db407684df1db1 0x1bc03a87990f3a 0x4fc6a58b408e57 0x230c145475b909a)) (q (w 0x12ee38084ba8517 0x27923b8c13d1491 0x4542d847998df6 0x1e9e0ec8ab88b63) (w 0x1a623e0c39b1c51 0x1bcc0d34699827a 0x8061e28200834f 0x2a12306c7630c19)))))) (q (q (q (q (q (w 0x193404b48118c9e 0x19362a28b16812f 0x2e7241ac6711995 0x1be44cd46d38da6) (w 0x81e323820690df 0xfa2438c1151121 0x29a420e43e9881a 0x21ce6d18bda883b)) (q (w 0x2b3243ac0db1675 0x122471948919b46 0xbee53082fa9187 0x1eda465cdbf1a6d) (w 0x1fc24d47b78e1a 0x1f2e32187ca8937 0x2f405a82cd0151 0x24463248982859b))) (q (q (w 0x24ce43580ef11fd 0x1412050c0a10325 0x3341108d6f116a 0xf0c16845058bfe) (w 0x22d6325898285a3 0x221249fc9b10f25 0x8841f348858c92 0xf9e2ff86f916a6)) (q (w 0x256e00c851919a1 0x23324c4c65511c9 0x26224cdc655015a 0x2fbc04080c912b6) (w 0x2fba4adc0810192 0x9ba4d6c0810192 0x15c430a80370d5e 0x1be45a9822107ce)))) (q (q (q (w 0x26221f3c5050bfe 0x26b42ff851916fa 0x3244ad80810c82 0x20406489108a0b) (w 0xa0c5ca45058a0a 0x100420188ce8ae3 0x233e06489448d5f 0xd3a4a2c4c91d11)) (q (w 0x1414484495b8786 0x1ec24d6c915120e 0x150c56e49af827a 0x17546e749b18976) (w 0x41c6f349b78e0e 0x272e0e48dc8820f 0x251a4ecc4d719fd 0x17da4edc0c90056))) (q (q (w 0x34ca2fbc4cf0ba6 0x140414a49df81de 0x18ba280c6e30636 0x116a160c2c1058e) (w 0x257a163c45d089e 0x1504227c94f0a0a 0x177c3ac49e58a8a 0x28263298e9093eb)) (q (w 0x113a505cbc308bd 0x5641bc87e31a92 0x4f44af444f93ca 0x91c3db4a1b8a0a) (w 0x288628289928f6f 0x40440f4a3193ea 0x293e1bb8a498222 0x2b0a52ccb331aa5))))) (q (q (q (q (w 0x2882530c0d7021a 0x26644c14a699486 0x16e451084db0cba 0x1072535ca3112da) (w 0x160c446810d06c6 0xf3c3818a3112da 0x15345818a2114d2 0x13cc28c8a6b0e26)) (q (w 0x2bc44e78a690e06 0x25b45108aa90b72 0x1d2c4cb43639462 0x25b47068a210a9b) (w 0x10a45264a6b9462 0x13e2526ca3112da 0x1ff427e800313da 0xeec0998131142e))) (q (q (w 0xd8c26d89391316 0x2934518896d14d2 0x4c6510854d14d6 0x10c2099ce570bdd) (w 0x87c438436397c2 0x2a4457a8d1d0dae 0x253c4fa83e50cd2 0x329c1b144db8262)) (q (w 0x15c414a454d8262 0x1df43cc8ab306da 0x207a438c4eb0632 0xc545f08b1313e2) (w 0x153465388c710e2 0x37024f8c131129e 0x27c41f28a2193ca 0x253c26d89930a9a)))) (q (q (q (w 0x395c57943e58262 0x25b42dd81e509b7 0xc54490454d9442 0x16e462549f1815a) (w 0x211c72b81cb0bde 0x16e44b489828397 0x231c1ec89f10402 0xc6449089890642)) (q (w 0x20c044881f194e 0x4c42a681670396 0x22341f28a2112da 0x101c2bc83a287b3) (w 0x1bba2a6c45f0bd2 0x264c2a3816b07de 0x4c4653894f07b2 0xfbe3b2899287b3))) (q (q (w 0x13644dc85790bd5 0x25b42dd8e570a42 0x6b40f4815b03ca 0xf640928131129e) (w 0x15342618dc68a43 0x29c05c454785ee 0x15362c68d8b099e 0x16ec2a389a71305)) (q (w 0x309c308854d12da 0x8b417b8ac5080e 0x207c04888ad09d6 0xc54490833f16b2) (w 0x26244728ca7118e 0xe6c6628d4f07ca 0x1ac098894f16f6 0x2d62116c52102e2)))))))) (q (q (q (q (q (q (w 0xd8217bc8570dca 0x16ec0da899710e6 0x2cc2598b2516de 0x24e44c58301017a) (w 0x72c0118125118e 0xcf419f83910076 0x22340988ca7062a 0x25b41ec815d0a42)) (q (w 0xf64218822d13ca 0xbdc218415d87de 0x207a0e5c16b02e2 0x207a116c0890106) (w 0x129a17bc13b026e 0x143c2848c0f1a76 0x1b9436b8545022a 0x303a180c96d1b36))) (q (q (w 0x107418a84310c9a 0x25b408a86fb0e12 0x72a1c8c96d0eaa 0x15140e5c6fb022a) (w 0xeec2b644b392da 0x7a40f38917108e 0x23941c889970966 0x113c0b8439192da)) (q (w 0xc041c885f502d6 0x25b44fa85451326 0x6344384301822a 0xe4637d85090f32) (w 0x328404885691af1 0x13d45c184e7006e 0x7940ed83d912be 0x72c18085df0df6)))) (q (q (q (w 0x5b21ecc11502da 0x113e08a87e306f2 0x1ec41168ce50265 0x5b41ec8ab30722) (w 0x454463844f062a 0x72c0d683010df6 0x125453980b68267 0x15c42b589170152)) (q (w 0x6342d6815d03de 0x129c1bd8bc512ea 0x30fc558895f181e 0x4f418a81350272) (w 0x1bec08a83630862 0x5640d683010bbe 0x2942099c1cb0266 0xc0448b8315164e))) (q (q (w 0x16ec6ed418d932e 0x1ec43c9812516d6 0x231c4d287e9031a 0x4cc29f895f0602) (w 0x1bec08a83151566 0x8c43987ae8397 0x10c41db82e50b76 0x1ec41ee83e3024a)) (q (w 0x6344728359039a 0x5741f283af122e 0x2acc1bd81cb111a 0x14fc4af831514a2) (w 0x45437d83010266 0x260a099c8c71316 0x26240238b910f16 0x35c0808a4f103e))))) (q (q (q (q (w 0x26bc4c5841d1bc2 0x4f41a98235118e 0x253c098895f0e0e 0x1d320aec3150266) (w 0x63618a81110202 0x16fc62e8cfb0be1 0x25e45f785ed0b6a 0xa5c49c815d0df2)) (q (w 0x245c0e088c7135e 0x4cc4a7813112be 0x11f4423415d862a 0x201c5fe88e503b2) (w 0x2234086839513ce 0x231c4d785790b06 0x4f41a883b11732 0x4c44af8707062a))) (q (q (w 0x245c0ae8133129e 0x2fbc1f3891082bb 0x72e09988c70c82 0x395c08681d90329) (w 0x17b42f7888d0af2 0xdac099894f1a52 0x2e64598829506e2 0x4f418a870f06a2)) (q (w 0x253c098895f118e 0x170448b81c10266 0x34a2180c15d132e 0xf3c62a436399ca) (w 0x1b3c1a4436b8602 0x14cc2ba81768693 0xcfc1b681890d92 0x5b41bc83190efa)))) (q (q (q (w 0x4cc4a7813112be 0x253c50d83490672 0x35241bc41898266 0x4c44af818902e2) (w 0x282a0c4c133129e 0x23c1bc8e571192 0x4cc4a781cb00d6 0xc0477f8c8e8723)) (q (w 0x253c1b5873119ca 0xf6619c836b8266 0x6242a0836b12d9 0x253c098895f0672) (w 0x33f444641898266 0x6b40f281db1cae 0xdae099894f0602 0xbdc1b5839102cd))) (q (q (w 0x4cc4a7813112be 0x205a1b5c189043e 0x25b42a0816d04c6 0x87c17b881f06d6) (w 0x253c098895f0312 0x76c56341898266 0x8844bc830107d2 0x59c0e583d90406)) (q (w 0x21c0b6854112da 0x4c44af81890276 0x12ea0c4c133129e 0x6244c981cb8cd2) (w 0x4cc4a7813112be 0x4c40e5895e8313 0xc020e5c133129e 0x264c2f88e5703ca)))))) (q (q (q (q (w 0x253c2c181ad0396 0x624086888d0266 0x257c69389b68397 0x40440f80d70262) (w 0x253c0c481610222 0xdae0e5896d0266 0x103c4cf85cf17fd 0xeec27f84fb0812)) (q (w 0x35c4c5836b132e 0x207c099894f008e 0x245c0c481110202 0xdae0e5896d03d2) (w 0x13644cf85af0f45 0x199413543918776 0x260c17485af1646 0x3b644bc82211bc6))) (q (q (w 0x35c49c83bb0722 0x6b41bc813112be 0x5840888101103e 0x79c42381e9122e) (w 0x15fc2c381cb12da 0x624086888d06d6 0x265a174c133129e 0x72c4b682e90ea2)) (q (w 0x25b43a9815c8397 0x150c4c9854102bb 0x44417b81cb02de 0x257c0c4810106f2) (w 0xba6099894f0262 0xdae26e84df0ff9 0x265c53084ff0c42 0x15044b6858305d2)))) (q (q (q (w 0x207c02381cb02de 0x40444682f706f2 0x62406b810d0222 0x253c098895f1316) (w 0xdac27d41898266 0x33942f441cb89fe 0x35c0b3822d1cae 0x265c4c586210396)) (q (w 0x257c09d8047002e 0xba6099894f0262 0xba44b68541066d 0x253c098895f0276) (w 0x160c4b642e98266 0x5bc0868541111a 0x253c098895f02ce 0xc5451243378266))) (q (q (w 0xba419b805b06d7 0x253c098895f0276 0xd440f42e98266 0x1aec38c87fa866f) (w 0x14e42d787370e72 0x204422f84270992 0x25b44bc8bc31822 0x150403586cf0df2)) (q (w 0x5ac0b38a370762 0x292409e870f0686 0x24e44c5899705d2 0x4cc4a7813112be) (w 0x574174c1891312 0xaec2e90ea2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,626466575291520329982048370712),(4,14563614787),(5,4685909894469454929945),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,2213847997219260760069),(21,139102516093015),(24,544758906216522944908151144581),(30,14228693133),(31,139649050722388),(32,968391029953650740),(47,292768064733552672),(49,140200686035079),(60,761165517469425716),(64,66527433515093),(74,8412530502476195242009),(75,463918594938707993),(80,41875144485144063923347094947568451728),(82,57180846399558),(86,15504023733),(87,66527634972742),(88,292758717542432797),(95,58337681351883070110957725),(97,50583239294981),(98,15089733919008555704326),(99,9335083925129450070164),(100,16979255381),(101,59927746158624),(102,1044961022799421613),(103,6936696433976968110220),(104,1044962122512515238),(105,15504023715),(106,7748474768760792842387),(112,15301640256),(118,14942245541958624911366),(121,702640713217327132),(124,4686022491057880162372),(125,25388475337673277540712452),(126,468418346409599001),(131,9003002018649833971859),(143,8449599695888791535749),(144,69825901289537),(148,391830761445163027),(151,47830903496711),(152,16912146517),(153,138552760770713),(163,1139537711398584407),(165,127558852305022),(170,9076843046387410395302),(171,572010483352510493),(174,1135006622638350457),(185,140202765713472),(188,121508518387858),(190,436884902009765913),(191,69826371108911),(193,17114824800),(194,981897982156210240),(196,138550613188761),(198,9076694400107621326997),(201,5111711971772587458231506138464396),(206,1139536064345866327),(211,9335178530960543686844),(212,427876601364160520),(213,15235268758),(225,238706724847099912),(229,3911124121526621863942),(234,436884902009708561),(235,17114234932),(241,465521675725580317569332691084),(245,68010268698602297355378833),(248,38387158331941711203450884),(249,2576121063724932449364843384258604),(250,127005741097110),(251,5704802357),(252,7969862725840342794376),(255,10939588632),(256,1031430430359199906),(259,463926289976598566),(262,6510272537),(263,1062977069368344687),(264,468429890140667909),(265,722988418740655753939327975428),(266,722987208486467894123423760388),(267,17614238568162113323670618696392425476),(274,139100301033524),(277,810742502202318980),(278,1134991228535971977),(279,1026915284316102788),(280,3837215526049129201689),(281,1026919682631049348),(285,995412629462950021),(286,17046528094),(292,9408965499556988289186),(296,1035923583082487942),(299,10847153946333620658216),(300,2213848006566183337993),(313,140204444541154),(314,4021809092317285990449),(315,12080627764),(316,9334863232799689334808),(318,572010484829118496),(319,68916593948261413080694809),(320,32038895677780574146494492),(322,454910295165706265),(324,864726316317114392),(325,12886237337),(327,65289853454952273038524448),(328,139103724937380),(329,7969952812676565639318),(330,102266259734690),(334,544961945942655001),(336,968391029953863732),(338,436899197472735261),(344,127005539639431),(346,76471494859125663271723153),(350,3837314625581896466439),(352,468430990793498671),(353,13503588686185123004494),(355,97926828761958441661038596),(356,56631157776409),(358,62871743399174749788635270),(360,8523265054649974333602),(361,954848893044170887),(363,1135012667737169945),(364,16040190086),(365,1144040757646008425),(368,42207248647614553676782130088520089747),(369,4362461201),(371,571992890830880815),(374,32038674262801896899411984),(379,1135025313866244228),(381,9372053972270907179158),(384,9298023803794140110945),(393,1026926276277772352),(395,73751596254952032952402068),(399,262470492037476332790977019913),(401,16979329088),(410,7121298999746992775313),(411,1134997825605673094),(412,103366241058964),(417,135252682383510),(420,116010624778388),(421,69825498677277),(422,12752044182),(426,9371981886636100870229),(429,32038895686789422668619804),(430,544974042382540825),(431,53332622827552),(432,980486898419940586668159139869),(433,9372080949882568319005),(434,1144053406526062688),(435,16510337187),(437,118209648050326),(439,1044962122311327879),(442,628949711360505988119847649435),(443,1148517422124441735),(451,954847243776589908),(452,14905446626656480772125),(453,262471399174598936929398964252),(455,1026906485068472348),(457,869298643609600157),(458,851279847053607069),(460,1139514621251829917),(465,8117526774614708363417),(470,1135012671898681519),(474,571992890763640861),(480,125906699329705),(481,106115691282594),(488,544758907138869153593524551812),(489,139098421985304),(495,105016045478050),(500,468429892758446116),(502,972869339471618183),(503,16913014904),(504,9076834016644946051240),(506,80273342496835),(509,127006345175209),(511,127008022872199),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(522,17114005528),(523,11953940565911115702276),(526,9076897068139441995924),(528,116561924366468),(529,125358017388676),(530,9372085527155850346583),(538,139103656788032),(539,262474421489161483201370275844),(540,12027736550504854511622),(542,1144032512986611838),(543,609136323133350497794323972231),(545,126458200178887),(546,75264709172603846879527009),(547,631423777459952433327488295118),(548,544758907138607916221928480809),(549,1144031411797172311),(556,626471413061253009550160543838),(561,125906229469332),(562,238715522013962260),(563,8120721449),(565,815235655193903188),(566,140200551743552),(567,15053020595190753755202),(569,923326993851793540),(570,14499438108649850052614),(571,16979525696),(572,932334193106534532),(575,6678505071188846551193),(576,968391028141875336),(577,65894242622850078675615876),(582,1013427027301343385),(585,468430991934496847),(587,139098422444056),(588,262463238002884740209696759812),(589,32038969482772366670110724),(593,1787965337627713540),(594,609136323133165828765366542398),(595,108312969494662),(597,29319882584883071620808711),(598,1843264),(599,9076811514592278274198),(600,4990022472863264538348699643019289),(605,1121523864993964185),(607,1787965337627672585),(611,4021732517378718572590),(621,1134995626447872094),(625,51682885181459),(626,11990775497364351410180),(630,972895731106570390),(632,9261310487120478986302),(634,990910129817165977),(640,9003042530702898045090),(641,66526292639811),(642,8120885333),(643,73752555643291296035217556),(647,990910679573102740),(649,1139528367697231896),(651,9261364524272049627284),(653,9076545717540927807513),(654,2150098845719558013830939430526982),(657,12080119860),(659,9335025395928627650713),(661,21442624430087),(663,29140346839060),(664,1008885487811174433),(667,53332152991769),(679,140203236565190),(686,139104663568484),(687,14757823148216879308818),(688,441403896880578610),(689,743153319124181060),(690,140203236565158),(694,35738288988177),(697,14610298723675815641120),(699,127008962699471),(706,35738289086493),(708,468422194566078471),(711,1013431426018943123),(718,71335183677961896652873934),(725,436895897461628957),(728,959366236432547864),(729,69826370871355),(737,786499),(738,631406548348322821275156496520),(740,468429891281559557),(749,1008928926910300366),(753,1139532216055480348),(755,98531291680774055686422596),(763,68010194893611054184792209),(766,8117535783463230546077),(768,15436906723),(773,3984965149812410785837),(774,8302012213254752632884),(779,1062977070777794724),(782,1071984270166614182),(785,4501505510174121058354),(797,1139547059529613432),(798,69825498619933),(816,75566940564456010818404530),(821,105015374389413),(822,14647097636781151133702),(823,982950687764323439362969903122),(825,107),(826,414377898989232148),(827,6678482549341814923397),(828,292763115857453076),(829,5030510527697029477226265910714449),(830,1026879545892315177),(832,200118431744044),(834,73752998423698609201070285),(838,9335097462319832735908),(844,1121523864994103449),(845,1648386740299874350),(852,468430990658830343),(853,1040450275608535175),(855,65289927088808932613865604),(856,1035941177349095574),(859,262472305979671133941301526556),(873,9335183032362355490978),(876,3837386691973973835783),(878,9261238420729274294334),(880,1022438075987951764),(884,882804489857040436),(894,972895727750684820),(906,972894631259168916),(909,139100301295668),(910,12953288732),(911,1031441424804364421),(914,9408969986663605567636),(915,4464607518428148318249),(916,9335151506615074267348),(917,10810246937489835237385),(925,9408938487307757568178),(926,66497598579374392717058196),(927,1567305453124837404),(929,1121531562515169449),(932,1099008066954502340),(934,9076694398458353827972),(940,16913473632),(941,7969961827024055378067),(949,1103499020385951876),(950,1751936540138848260),(951,382835107532316680),(952,84122774044758),(953,1787965337157812228),(954,414377898519330836),(955,9076811516241478590662),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,10884056434532395089986),(960,139104864895072),(961,9371981942711529709673),(962,238718270792957957),(963,9334935305786890158132),(964,127558852403350),(966,2150173129678587115110931150110740),(967,105015844151461),(968,9371648620262064889941),(969,140200551743650),(970,8264843976389180268597),(971,1139514621721690274),(972,117110606307475),(973,1148517422325842070),(975,3350821),(976,544992186539229222),(977,999917878962176153),(978,3252519),(979,8117414155484079988869),(980,8523368657784918950023),(981,1769972931565568044),(982,32038858743756181790359570),(983,1783483730447679532),(984,1148515773058400406),(985,1819512527466643500),(986,1842030525603495980),(987,8560329705974532554921),(989,3350833),(990,21103644608692306372651941468485763076),(991,14499618272979467206722),(992,9002880402216092803241),(993,66498890031626630177390724),(994,382843356084346909),(996,127005741146262),(997,36573806527539157284364295),(998,3350845),(999,604183655986736918782690312340),(1000,8486529217774857560160),(1002,3252549),(1003,3318085),(1006,3252551),(1008,14942340130748496445506),(1010,14610298737421724516418),(1011,9187550532977523703905),(1012,7859128224801036189853),(1013,626471413061253001856599474333),(1014,262472305868950137102397882384),(1017,3318097),(1018,47830702170132),(1019,9335016377178527531072),(1020,4990022472863264538348699038982152),(1022,32039855016569794759639046),(1023,9335178535360335151292),(1024,9261310487124506099878),(1025,3318109),(1028,80273342496875),(1029,69826371133505),(1030,906210194384796718875747663942),(1031,69825498578969),(1032,544991085953859592),(1035,14429765779),(1036,864771401797632064),(1039,138548264091780),(1041,139653010940109),(1042,1143994578694602878),(1043,7895967656007152246870),(1044,105562780213273),(1045,1008886589873487968),(1046,810728206269186100),(1048,972895731307823239),(1049,5387097861545668386849),(1050,4095636594410358423596),(1053,9408965508355497230498),(1056,17114136616),(1057,123615875086324775648419849),(1062,118209446748295),(1063,1013428127954018461),(1064,1139528365549494324),(1068,139104864944248),(1072,727940178934488086356751859717),(1075,468418346275381273),(1079,77078171616917000564146296),(1082,29139474259987),(1085,69825498579009),(1090,1035913684323213340),(1091,9335183004320849477782),(1092,8117540287059971874949),(1096,218259367059460),(1097,486445941273698389),(1098,544994935452770340),(1100,1026939476591943827),(1101,4685968447862754230310),(1102,116561924366501),(1103,54429382639636),(1104,13429698115552707969092),(1105,22541934731284),(1106,972895730300928153),(1107,864775251229179968),(1108,9187514495383337353363),(1111,1040437628338716822),(1112,454910296977645593),(1113,463926292661051433),(1114,1135033558055591977),(1116,139102516584605),(1117,1139534415213011092),(1118,3984965149812410720297),(1119,3837377668281373466665),(1120,70428452361209934345814166),(1121,262471399174598938578800623644),(1122,436900846605934617),(1124,1031423831812808851),(1125,4990042280206309504203040901742740),(1127,1139536064278200407),(1129,1134992872366907445),(1130,968382232652865668),(1133,17593863946245),(1134,8264843990133075779605),(1136,139098422247448),(1137,7674714813513627435144),(1142,2150098844208105591415719610859524),(1149,69825498677273),(1154,2150098844208105591415721020260358),(1160,138553901129833),(1161,722988418703555085364703068164),(1166,1026915284316102793),(1170,1117012568181407864),(1171,1121514519010779269),(1172,887298197302730884),(1174,3726535066004918345748),(1175,118207835963539),(1176,1116976830361927800),(1177,1135006072345108501),(1179,1116972980930379896),(1181,1044962122311188649),(1183,17114325164),(1186,53332018831392),(1189,468427692124217361),(1197,9076667376861260857506),(1203,7896071221203576725568),(1208,1139529467276009619),(1209,1139533859148005463),(1210,990910679572848773),(1215,1148517422325743718),(1220,138549740380265),(1222,8523595835),(1224,139650929770592),(1228,56631157776466),(1229,8523427178735578456116),(1230,6383316631413488566420),(1231,69825297276990),(1232,468429892288651341),(1233,382838957232504857),(1236,544759509646401568347849367685),(1237,51133398310982),(1238,1117010369560707136),(1240,75264081848169861055955091),(1241,2150098844208105591414070947512326),(1242,16443154552),(1245,274854729019115366590001463342),(1246,139100368904345),(1247,12886237208),(1248,544758907139085345617897300116),(1249,1035946126090641542),(1250,65287897906426778783719557),(1251,8560329672983143260247),(1252,46731190542358),(1253,292768063391244305),(1254,15089819494548301324294),(1255,16712114228),(1256,136905574121688),(1257,9150274193224595308596),(1258,468430992672677956),(1259,139104663568468),(1260,8301823051074750234764),(1261,1139537157682937943),(1262,262470492037476332793191841836),(1263,382841706011369489),(1264,1783483730917580844),(1265,66498779238544706290983045),(1267,77076068471913219095765140),(1268,135251876823103),(1269,56631359103001),(1270,123314344747336099095494722),(1271,140200484683926),(1273,8523143429417253658646),(1274,16913473761),(1275,14647178704324095262724),(1276,9335025395928627650708),(1277,134153036538004),(1278,85771571437601),(1279,50583239294995),(1280,50583239565331),(1281,1071984270166769830),(1282,1071984270166769833),(1283,139100368904340),(1284,454892702644117512),(1286,98409847750676),(1287,382835108136296470),(1288,725165861937872960),(1289,1139538264443338916),(1290,8117540287063797563573),(1291,69825498669118),(1292,14161330326),(1293,1134991228871319637),(1294,135251071516723),(1295,46733808001044),(1297,69823350931481),(1299,468427692862652424),(1300,4949474988141426546028659145416852),(1301,1071984268623085677),(1302,1139534415213011140),(1303,7969714102104837128325),(1305,8117553797861740028052),(1306,463926291520200745),(1307,9372054009105351884948),(1308,69823350833184),(1309,69825498456112),(1310,9408947493957323702462),(1311,2150190453584585897409895756611588),(1312,7896021699202881994838),(1313,16913473600),(1314,16711352344),(1315,136901345706132),(1316,1135006622168555654),(1317,55531511914578),(1320,959370086871089305),(1321,32040297616812779986280454),(1322,14905446628855839596585),(1323,9224471042172615540923),(1324,4949472508633131589318929869365396),(1325,9076897086833690337467),(1326,122105418783588687511167017),(1327,139100368904325),(1329,90713266470932),(1330,454917442998018089),(1331,53332622442513),(1334,1148555905367113890),(1335,8301850071023783952520),(1336,53332152754201),(1338,83015275585544),(1339,7895895594564756512854),(1340,454892702174330905),(1341,136904567349401),(1342,55531511914516),(1343,53329065615380),(1344,454902049835130905),(1345,69825498677280),(1348,134153036538020),(1349,1026919676791791668),(1350,38387896237737305700835372),(1351,1071986469256175665),(1353,35738154770449),(1354,57180980633668),(1355,1035933475532513344),(1358,136902083592256),(1360,139646433157205),(1361,134705677934742),(1362,66526292647977),(1363,17047691390),(1364,2039934),(1365,75318694191124),(1366,136904567349461),(1367,382843355278901268),(1368,1098981675319574661),(1369,1098977826827509908),(1370,382835108740366361),(1371,71333560125763489279221905),(1373,1071984270166507670),(1374,864776896871931929),(1375,69825297104947),(1380,81919454978073),(1381,109407917236249),(1383,436900846605959197),(1385,1040424431178752087),(1386,32989308690452),(1387,8560320698775009263749),(1388,22542136057878),(1389,572010485164728352),(1391,16711843924),(1392,117661570228358),(1393,62870636653085369849487502),(1394,74354472222288771794862100),(1395,7674624745369370738828),(1396,136904768676053),(1397,7637744768020833730696),(1398,9224480056518695886995),(1399,62870046267194771252543621),(1400,16711581748),(1403,1121530463204860057),(1404,382841706011574301),(1405,122106193731507160049205289),(1407,127005539770518),(1408,122060220833945),(1409,53332488675393),(1410,53199193175658590463164552),(1411,468430992873914404),(1413,436878303664775193),(1416,69825498677313),(1420,3837386660635610390535),(1421,53332622385169),(1422,9002984003701568995476),(1426,13825794191),(1428,486445391383175204),(1429,8301994206003068993669),(1430,4058752127208035762198),(1431,7822122132367738052740),(1432,139650863194285),(1433,117657945956485),(1435,9298023809294114586780),(1438,9003024536098215329940),(1439,9076811514592278274246),(1440,118761685827731),(1441,468429892288282644),(1442,1117010915222388856),(1444,869298644079460514),(1445,135253286338695),(1447,314470321470415540720478142508),(1450,8486452625797618516102),(1451,69823350833177),(1453,14429741209),(1454,74357424264355398253084825),(1455,127004935659667),(1456,139654889914463),(1457,75566940623003356736667826),(1459,972865490711134341),(1460,8264843959344669401113),(1461,127006345150639),(1462,56631157776406),(1463,140200686010534),(1464,9076811516241478590614),(1466,702645111263600673),(1467,8302003195060381991048),(1468,9372062948129247862844),(1471,9335151509363181977757),(1473,968391031027835033),(1474,1067447680156934276),(1476,9408852906269715513494),(1477,1040457422433992870),(1481,1144019871287713966),(1483,1031423832416747653),(1484,135252078354582),(1487,127006345175190),(1488,468427692124086289),(1489,9408852906269715611798),(1491,15101067328),(1493,135251876954175),(1494,1139514620446482479),(1495,47833118220313),(1497,76775866442597092035838100),(1498,140200686035094),(1499,257522057164208510473557360676),(1500,136901949825159),(1501,1062977067220328529),(1504,9261364533069014925476),(1505,138553766617157),(1506,125355601207437),(1508,1099008066954502308),(1509,69825901289497),(1510,69823350931488),(1511,292763116058705949),(1512,127006345150630),(1513,83021651435585),(1514,69823350874141),(1516,391835709717291015),(1518,1144039658134085701),(1519,554003234286264358),(1521,8301827550826086908040),(1522,1144039658134380649),(1523,1026937271394050132),(1526,1026919679208005684),(1527,138553766912105),(1534,564567155771003225575670390932),(1535,32039670540121858879045636),(1536,454914145603788825),(1537,56826191711672146827321412),(1538,382843355748802580),(1539,184665178854596613),(1540,53332421550112),(1541,436884900734509076),(1542,56630687506451),(1543,959366238378950809),(1544,53332421550148),(1545,572010485097168925),(1546,572010485097603104),(1548,2150158270771006118239079124811820),(1549,46731391868947),(1550,864775245390053404),(1551,21103644601263457654040081686669410348),(1552,9076798001594171441302),(1553,32038784983802034472189980),(1554,207993875794555023565875363844),(1555,108313439338637),(1556,50583642480708),(1557,959366236432547907),(1558,9335025395928627847325),(1563,122608030015634),(1564,14647097636780345917465),(1565,468400752277372935),(1567,125906229338245),(1569,69827176046639),(1570,6174711875),(1571,69825296998447),(1572,91883048187080092137390096),(1573,16913014910),(1574,81915763957768),(1575,127558852821167),(1577,1013398437112283152),(1578,1032256),(1579,4021795574921199894572),(1580,207993875794555024665588318212),(1581,6107619353),(1582,486445941139406933),(1584,32038895664264827462058000),(1585,3984965149810598518789),(1587,70126220933327874010955926),(1588,468396903785209861),(1589,22542136057876),(1590,14905446628856040955950),(1591,571992890025566240),(1592,69826370846779),(1594,1107991623152009366),(1595,138552894742660),(1600,468430992672219143),(1601,468430992873758767),(1602,382828510462550021),(1603,572010484829126721),(1604,2150158270771006118245676999884844),(1606,139103522553920),(1608,139101174407316),(1609,200118431785009),(1611,468396903785332761),(1612,69825297129531),(1614,139101174407332),(1615,8264848494286016135264),(1619,16443154516),(1620,1148555359436914878),(1621,9003002018100078477460),(1624,54432000286740),(1625,468400752277356569),(1626,3837386693622905561120),(1627,118210252152982),(1628,9298118379386046660742),(1636,468400752277233669),(1638,117110941851805),(1639,40201469434599987162398742),(1641,14362878038),(1643,17114792056),(1647,136352394887288),(1649,53332488609824),(1650,139654888955999),(1651,9187505472788638302376),(1652,238713322386694149),(1653,9371914347487110922366),(1654,17114595424),(1655,122408425186410819356295234),(1656,119688342092277903713206338),(1657,572010484694515741),(1658,139100368904339),(1664,7859209291242790887558),(1666,140199880605846),(1667,66498484090639526938181777),(1668,468427692862636064),(1669,954862087519248519),(1670,257511175171498902040569094152),(1672,130307430326404),(1673,70126220694607953212260484),(1674,6510207008),(1677,468430992672694351),(1679,1148545463832068262),(1682,6510329873),(1684,436900846606229533),(1685,11140587543),(1686,17593863929873),(1689,35735805788177),(1690,127006881947798),(1692,609136020865042665328319053961),(1695,7969808679346279424133),(1696,10773348927599706152964),(1698,609136020532996765652402487430),(1699,74357424381469331744276614),(1700,7969961813278951940243),(1702,139099495727144),(1703,972865490711117959),(1704,454910295165706260),(1705,73752887527039391577047172),(1706,76473782561666368001245357),(1710,117110136447109),(1711,53332153073729),(1712,138001461330070),(1713,5903665252851260727429),(1714,9076770979996407218326),(1715,9076653866057747701847),(1716,14905446628856040898589),(1717,4021795574921199894565),(1718,2150168177918503742550628370685956),(1721,468429893161099300),(1724,999917878961578119),(1725,1031423832416821381),(1726,69826371084375),(1727,292763115857379348),(1728,468410098126192657),(1729,139652338819167),(1732,1031449123063652486),(1733,1031444175731146949),(1734,9002898420463094104198),(1735,7268485594932174037033),(1737,436878302859436054),(1738,2109623158496576760461501847879684),(1739,887308094182588581),(1740,8560329674632410701911),(1741,8302025742199402438809),(1743,436884902144081945),(1748,9372085499664435216408),(1749,572013783833829441),(1751,544991085618315332),(1753,468418896635412488),(1754,382838957635182617),(1755,69824827367449),(1756,792726454291046533),(1757,9335178530960543547549),(1759,9076770979996205965462),(1764,292768063391268881),(1766,122106193731489567527477280),(1769,53330676531248),(1771,9076770979996205637767),(1772,53332622811168),(1774,1139528917520195737),(1775,720660063086247957),(1777,1040457422433755271),(1778,968373436022988947),(1780,8302007728900203028615),(1781,68916446482411162749247630),(1782,6979870728),(1783,139100301541428),(1787,614085967227608350223638904980),(1788,1013431976379072665),(1790,436884902144081949),(1791,125906229428372),(1793,53330676531260),(1794,1107983376009314367),(1799,972895727280791687),(1800,4501446951832146714645),(1801,69825297096763),(1803,136904567357609),(1804,139102448681024),(1805,968378385436033174),(1808,752158319288533062),(1811,136904768659609),(1818,105007723020320),(1819,1144037465621504206),(1820,292763114783580168),(1824,69825498456124),(1828,1148541614467629209),(1830,572014334193705047),(1831,314473645979544013250186715180),(1833,851250155071479837),(1834,53331481591837),(1835,138548129570897),(1836,571992889958408224),(1837,1071984268623061157),(1838,32038674249289998237229062),(1839,31435797845041965414162437),(1840,1008926177124515936),(1843,122060287959187),(1844,454892702778335252),(1845,1044931881915957381),(1846,954848886466486293),(1847,8744747577974843482260),(1848,67103352950413652806238343),(1849,118211661512857),(1852,1008892084880941089),(1856,1144000075715584033),(1857,864776896872185889),(1858,4021858607171692167176),(1859,837766849014022289),(1866,1108003717779865753),(1867,972895727750684807),(1868,5903665252851260653701),(1869,972865490711109768),(1870,2251609936497483573855380341899308),(1871,13745371881480),(1875,972895727750684808),(1876,66498963746517840032841861),(1879,15089914069593136472110),(1880,17614238568164229386743457245607403566),(1881,572013783833829438),(1882,2150190453584401461496005454520324),(1884,436884902143983641),(1889,122602056810576),(1892,126457663250599),(1897,572010485164728400),(1899,454896551270432809),(1900,55531042127892),(1901,105011884073051),(1902,14905541226988472623148),(1905,572024229798355023),(1907,69825901322327),(1908,3837377666631099293704),(1914,3837377684776531107872),(1917,7969952790685863182469),(1919,53332622876701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e472b85831d85 0x4345248083111a 0x27d44b6816b02de 0x257c0ae89930a86) (w 0x4f4099894f0262 0x4cc4a7813112be 0x13bc19b834882bb 0x25b2174c5331af2)) (q (w 0xba42d789f509b6 0x150c0ae815902be 0x253c098895f0e02 0x26c46a942e98266) (w 0xba411680890632 0x4c44af815902be 0x5740c48133129e 0x25e20acc993136a))) (q (q (w 0x25b42c1866314fa 0x35c086888d13ea 0x257c25d854302da 0x4f4099894f0262) (w 0x4c44af899302b2 0x253a0acc133129e 0x57e0ac81331436 0x7644b683631119)) (q (w 0x28e4175884703ce 0x562174c1ad132e 0x63420e41598602 0x57c5d18b890d9e) (w 0x25b42a082e90e0e 0x257c463891702b2 0x2394099894f0262 0x1d4c0acc18902ba)))) (q (q (q (w 0x57c67285ec82bf 0x76c4b6888d0b06 0x5740d6815903d2 0x17f2099c133129e) (w 0x1d4c48441598b4a 0x3b642488bfe82bb 0x10720afc40d09fe 0x1d744a9418994b2)) (q (w 0xba63ae895e831b 0x54a180c76912a5 0x117219bc14d1086 0x20743df84bf1b66) (w 0x15ca1a4c69b1036 0x30e44f043639872 0xe46096852486f3 0x143a1ecc429144d))) (q (q (w 0xc0c74343e58836 0x399c25a875a8607 0xf9e426882d1682 0x106e72c8c390f5d) (w 0x10a6238847b0b51 0x10c63f088210585 0x3f2227c6f71791 0x51c47f40fd8caa)) (q (w 0x26c573447d828a 0x12ce2d989dc8923 0xb742618a2b0c09 0xf9a25dcb571b5e) (w 0xc1c55d8e6b0a5a 0x2fb454584bb11d2 0x281430e85f9084e 0x104477870d0c72))))) (q (q (q (q (w 0x197c1238af111fa 0x110469a43e78c06 0x205c735882d0282 0x12ee32f8247060e) (w 0x1a4447f880b0e35 0xf9e25d88e907ce 0xdcc37386f111fd 0x13bc09f831d06ae)) (q (w 0x88c10e882d052a 0x1b442804373912e 0x136614888fe8977 0x17fc6f1815506e6) (w 0x91c32f83e711ea 0x240423e88f10e1a 0x116c20386e886e7 0x3444cd842700fe))) (q (q (w 0x2bc446688fd0c3e 0x2d021f3c8f50cae 0xa44253875d0aa6 0xdbc30f8af10f0e) (w 0x23fc47a85ff0cae 0x51402083e70c6a 0xdcc480847d11e2 0x97410184d887cf)) (q (w 0x1fc32b8639046a 0x23d42ff83e71336 0xdcc46688fd0e1a 0x12ac52543e795e2) (w 0x20543ee88a10872 0x128460887e10fca 0x155c54644ab9342 0x3b744e544d98e2e)))) (q (q (q (w 0x13643f087ed0d6e 0x31746148c5689b3 0x1d844748ee909b2 0x12844d084ab11e6) (w 0x2a2c13f807f1502 0xf9c301865111fe 0x1044778373119a 0x23ac47c847d11e2)) (q (w 0x2bc447e89010c3e 0x10ec2e98df884ff 0xf9e3ae88fe86e7 0x26ec259447d91e6) (w 0x101c6cb8d09052e 0x251460a87870522 0x187c47588f91cb2 0x70430188ef04a6))) (q (q (w 0x94c13f80071336 0x23f423e890111de 0x355223ec8ff15e2 0x11f429144ab8de2) (w 0x12ce42888fe88fb 0x2bc447e847d0542 0x140223ec27f10a6 0x225c32f80070f12)) (q (w 0x2a8c15088ef1202 0x23f4428813d15fe 0x233413f885315e2 0x5b2003c8ff08fa) (w 0x1104416808d1b72 0x1c3409e88a505f6 0x11f4466824716be 0x214c00388f30c1a)))))) (q (q (q (q (q (w 0x2bc447e84b304fe 0x23f409e84b2800f 0x9fe13f885315e2 0x2bfc3c4850117d9) (w 0x1c320827f1546 0x23f444b847d119a 0x1b04109400795e2 0x54c76c80750e56)) (q (w 0x1e0eb80068427 0x54c0a8812b1399 0x306c23787e5097e 0x390414d81f283af) (w 0x23ac6f783bb1476 0x70447f89451812 0xf9c479800711ee 0x1c2e08276800f))) (q (q (w 0x75a003c3e711e6 0x75e60489451a2a 0x1cba0f9c10b1389 0x104259427f8da2) (w 0x1c57888fd11de 0xafc317400784ee 0x10616083e10572 0x4b427188db086d)) (q (w 0x9de2dd81bb0a6e 0x75a003c0070449 0x1c47f41d78376 0xa40178260800f) (w 0x8961598b848053 0x7aa109c1c50425 0x2ffc27e41eb8b36 0xace6c18efe8543)))) (q (q (q (w 0xd0a160ceff10fd 0x3a7217dcc3f0ee2 0x26346ec85ef0536 0x2f344058c47142e) (w 0xf9e1dd81c107c2 0x1a21bcb49000d 0x1e6465c439f873e 0x231c37d8b49062e)) (q (w 0x4945b08b6c862f 0x2dbc3e083c3069a 0x231c37d8519062a 0xb4223ec02b1306) (w 0x1bec46383150f82 0x91418b42d18056 0xac168847d047e 0x2d2456489fa85a3))) (q (q (w 0x333444688c70df6 0x2b6218bc13310d6 0x22341a68125035e 0x11f6099886b199a) (w 0x35c19f8203192d 0x8d4099886b0df6 0x26241e2831508fa 0x32e218bc31711ca)) (q (w 0xc5c3fa447d8212 0x3334446813310d6 0x2cf44b6431787de 0x1c7c19f80950086) (w 0x1bec0a08c7708fa 0x257c18a813310d6 0x375c29d896c87df 0x28dc100847d012a))))) (q (q (q (q (w 0xfbc65b8bb506a6 0xc5c4af84e70e1e 0x239446386fb062a 0x33218bc13310d6) (w 0x253a066c5ff0cae 0x1b5c20e43ef8b06 0xac46744b38d9e 0x136e004893489b3)) (q (w 0x61637b86850309 0x1ea226fc59707c9 0x1c9400345018276 0x148618a8c0e8a13) (w 0x148e4af8131129d 0x2c72292c4071469 0x2542296c6fb1b1a 0x21f229bc9610a0a))) (q (q (w 0xd322a3c87f0a0a 0x5aa2a6c05b00b2 0x14144a345538ee2 0x78c0c8456992ae) (w 0x1a2b5c3a103c7 0x1bdc6554571999a 0x148c16883168ae7 0x4cc43542d192be)) (q (w 0x15d66ec838a862f 0x254a2c3c9db12ad 0x13644aa458d92e6 0x16b61be8db489b3) (w 0x17ae03f81d30edd 0x17d672c8c6d1b99 0x302c07580db0ef2 0x253c29e895f025e)))) (q (q (q (w 0x74c4c589390bd6 0x17f606b8c0a825f 0x167427485930a22 0x38e42f5888d129e) (w 0x265c34f807f025e 0x1f9c35686eb04e6 0x2b400386590bfe 0x150c291427391ca)) (q (w 0x1eda2cec9d11c4e 0x21ac1398e170976 0x313c37580d30b3a 0x21aa069c5ff0cb2) (w 0x1d5c06942738b3a 0x12ee3ab891681a7 0x34e069859d8eca 0x34c306c7570eb1))) (q (q (w 0x2cc459b8ce681a7 0xf2c5b546119772 0x18d61e28b6a8c43 0x4c2326c095000d) (w 0x82c1f441318192 0x14ae2958d948cb3 0x10ee34f843b1405 0x62618a811b0311)) (q (w 0xdbc3598e6b0801 0x183432e87e71276 0x111434c4663902e 0x197437f8af7027a) (w 0x2ba44a744458c1a 0x197404a8007050a 0x111443580d312f2 0x256306875712be))))))) (q (q (q (q (q (q (w 0x344c5ab82dd1cd5 0x198c40b86e3109a 0x21ac04a88e5048e 0x1974463895f088a) (w 0x2b4c04ac59d0eae 0x49466744458c1a 0x184423e841d1aa6 0x34c30f83150312)) (q (w 0x1bfc2dc874b0eca 0x11143068e271272 0x25428c85230dda 0x1a069c7570cba) (w 0x1bfc38980d3025e 0x9cc22288e50b3a 0x197428c85230dda 0x2563068757012a))) (q (q (w 0x2aa2069cbaf12c1 0x20c2014095812a 0x1432097c16903e6 0x62637684e70a7a) (w 0x8ee00a823b07c9 0x1a139c52d000d 0x13a428343e59806 0x1984199872e888b)) (q (w 0xcce390859109d2 0x141e2f785570715 0x28a241c0150905 0x28e05d80b50552) (w 0xaa648380c91211 0x1982241c01b0905 0x1ce2296c4e90e42 0x166c08346118d2e)))) (q (q (q (w 0xe761ce80068cbb 0xcea330cd8b0a19 0x1a331c2270736 0x3ac0a746859562) (w 0x1784218469780ea 0x17041f34431898a 0x1a6e427800687cf 0x1d2208dc11b000d)) (q (w 0x1ab637b86831b16 0x1a2dbc5b706bd 0x175c223410d821a 0xc64003444788f6) (w 0x35fc60c832c8633 0x1ace1ee83e30576 0x252235bc6cb1781 0x21f2364c98b0056))) (q (q (w 0x39c6bf46e9836a 0xe9400346eb838a 0x86610c8006874b 0x1a19dc33b000d) (w 0xd0c003433f867e 0xcf619e80068687 0x1a1cdc39b000d 0xd040034115822a)) (q (w 0xce619c80068683 0x48a08bc117000d 0x41400341238642 0x4060808006820b) (w 0x1a084c109000d 0x47400341118222 0x1bb637a8006823b 0x1a377c6fb000d))))) (q (q (q (q (w 0x87c00346f58df2 0xc5618a8006843f 0x1a1cbc397000d 0x89c00342218442) (w 0x8a61148006844f 0x8ca115c3210455 0xea400342338642 0xe9e1d380068753)) (q (w 0x1a37cca07000d 0x297c00346fb9512 0xe561ca80068dff 0x1a389ca47000d) (w 0x2e0c003471b976a 0x1c9655980068e43 0x1a395c797000d 0x1e6c00347559766))) (q (q (w 0x1dbe5cc80068eb7 0x1a3c3cb97000d 0x329c0034789985a 0x1e5e64880068f17) (w 0x1a3cdcc9d000d 0x226400347a993f6 0x1f063f480068f6f 0x1a3eecbfd000d)) (q (w 0x379400347e39b36 0x1fa661580068fcf 0x1a3facd7b000d 0x303c003446b88d6) (w 0xeb619083ac8ff7 0x1a3bec77d000d 0x37fc003446388c6 0x13d627a8006900f)))) (q (q (q (w 0x1a40ac8c9000d 0x34fc003482d9a92 0x213668080069087 0x1a427c3211a15) (w 0x30fc00348519aba 0x215e6d4800690a7 0x1a438c887000d 0x25fc0034873937a)) (q (w 0x225e6828006910f 0x1a44cca37000d 0x7d400348a1973e 0x1f263e4800683eb) (w 0x1a1e0c3c1000d 0x279c003473d8e7a 0x11fe23f8006914b 0x1a456c8b9000d))) (q (q (w 0x21bc00348b999ea 0x2326528800690df 0x1a212c3210849 0xc8413c43fb87f6) (w 0x19de33b800684f3 0x1a0a3c321028d 0xc840c948cd94de 0x233e50a80068327)) (q (w 0x1a1d1c3a3000d 0x1e64003437786ee 0x18e03180068f33 0x1a46dca33000d) (w 0x80400340ad815a 0x23a619089328403 0x28220ec41d000d 0x31c00340a18642)))))) (q (q (q (q (q (w 0xc862d88006818f 0x1a2d8c71f000d 0x4cc003436b86d6 0x5660ac80068267) (w 0x1a17dc2fb000d 0xc5c00345218a42 0x1c7e5208006862f 0x1a168c2d1000d)) (q (w 0x11f400344b38966 0x336066800688fb 0x1a199c333000d 0x1b1455a40078cc6) (w 0x2544a344fd89fa 0x1ec0e14663929a 0x1e1607587848387 0x198e33180c912ad))) (q (q (w 0x19821fdc8a507f5 0x198629d84e70dee 0x4a2475c7071841 0x24d4337412981b2) (w 0x44419c41298252 0x23c6056864c91df 0x2432479c4d703d5 0x25448a864f030a)) (q (w 0x210e0f38842830b 0x1ea22a3c5471115 0x170446248f58dea 0xfa632983e8918b) (w 0x3a122b5c2870ad5 0x3fc23948f7840a 0x1bdc3d444738216 0xe7c4af48f9822a)))) (q (q (q (w 0x242247cc90911f2 0x23f62ef83018602 0x2c1a47fc75712bd 0x1d5c4ae49018406) (w 0x214c3b8492192be 0x24ee101833e9267 0xb7417580b31079 0x25fe08a846292d3)) (q (w 0xeec17d870912c1 0x154a17dce030762 0x45417d89530a8a 0x8a4290455391f2) (w 0xdec3d445538aa6 0x154e08a86f50aa6 0x254c0f38a931079 0x235c2a988f905f6))) (q (q (w 0x4543d4837b12fe 0xacc0c642fb8dea 0x1dc437d82270eb6 0x434088887f12be) (w 0x250437a88ab11ea 0x254a2a9c37b05f6 0x43443f47a987ce 0x23d60d681b302ce)) (q (w 0x25841d8831513dd 0x154c47a8bcd07ba 0x201a40ac815104e 0x88440a81390e3e) (w 0x97418c893a900f 0x20560b3806b14ee 0x8d4466806b04bd 0xec40e4834d10fe))))) (q (q (q (q (w 0x7541ed83e312a6 0xb544ec41d585d6 0xe540c58235069a 0xcf440a8a770efa) (w 0x7640b38df70966 0xf3c37a88ab021a 0x192c0ea883d062a 0x235c49980ad12ae)) (q (w 0x1c4417d8553100e 0x1d741d7418b9242 0xcf4392877d06da 0x29dc38f8b551bee) (w 0xf3c37a88ab0106 0x192c0ea883d062a 0x235c49980ad12ae 0x1c4417d8553100e))) (q (q (w 0x38d21b6c18b1242 0x186030834d11ea 0x28e23884cf0145 0xec410181ab0c35) (w 0xf411283db04b6 0x135c05d80b505ba 0x28c2218069046a 0x1a649089570c96)) (q (w 0xf8c0c3809312d1 0x1a44a981cd0b06 0x59c06b871f00c2 0x250442986f506da) (w 0x255c32581d5107a 0x201c46b8933015a 0x21fc49082fb0aa6 0x27bc15940618316)))) (q (q (q (w 0x79c1ee89530762 0x62c43f8061035a 0x255c32581d5107a 0x235c4998315015a) (w 0xbec4a08553100e 0x334c48440619242 0x120a030c06100d3 0x28f2049c4eb09d2)) (q (w 0x2f6406240a38daa 0x316c13b40b5866e 0x61e3ae88e48177 0xd02026c04d0ef5) (w 0x17044c6418b844e 0x7562d18d068357 0x239c46888df07cd 0x35340c388d91082))) (q (q (w 0xdf456a418791ca 0xdec4d183a8844b 0x9de39984590d7e 0x13f2159c4510081) (w 0x184c30a84070406 0x4ec0b342fb81de 0x17c1ee43378106 0xdb607a867480bf)) (q (w 0xebe2e385cf08dd 0x110e62182b917bd 0x72a114c2290681 0xa8c30544838cda) (w 0x1aec21885e68547 0x1efc44986050fb6 0x204a218c58118ae 0x181421686810cda)))))))) (q (q (q (q (q (q (q (w 0x3e426286bb08ae 0x204207cc5810862 0x84a218c45f0942 0x195461d40e981d2) (w 0x12c02988108427 0x143c49484b28097 0x148408a87e312ea 0x676047819c89d3)) (q (w 0x1464435802b0a25 0x144e3af886a89fb 0x217a1e0c3c1030d 0x224a2a9c1c10ea2) (w 0x9402645e78c8a 0xe32012c45f08ae 0xfbc446404d8f8e 0x2544064896087df))) (q (q (w 0x117e3af89088193 0x61a0aec15d12c1 0x1d7c099460584de 0xc1e18381868c17) (w 0x61a30dc40d1201 0x1b9419e42218442 0x7fc45b46458d9e 0x1a0609e876e83ff)) (q (w 0x1c7e09b813b126d 0x5b402e86450a69 0x1b7c19e46458276 0x1d0c0c3477d8d96) (w 0x1efe37788988e87 0x27f444081b1107d 0x1f8e32580808363 0x61a1aac3551329)))) (q (q (q (w 0xc541584087810e 0x19a63348186900f 0x150c04a81371151 0x4ec6eb81f8826f) (w 0x12040a281ff0d5e 0x2d6c357413b8e1e 0x7e4280813a83f3 0x9ac0c3413b8902)) (q (w 0x9ae2c6896c83f3 0x23b2240c13d0eb5 0x1241ee86eb0576 0xe140a9814d07c6) (w 0x8fc1ca404981ce 0xd9e18a8367069e 0xe9404d80cf03c5 0x4f45bb40cf850e))) (q (q (w 0x21f4440807910fe 0x1fec23f86410366 0xa0c17e821904de 0x1e604781ad062a) (w 0x19dc10f87130a8d 0xc245928be283c7 0x9be047882b08f2 0x9bc088885103c5)) (q (w 0x1d6c1a781350366 0xc5403c87930902 0x7041e789bf0e12 0x151a03cc55306ee) (w 0x171409e834706ce 0x23447781670e26 0xc54088821f10a2 0x151a0f1c709035a))))) (q (q (q (q (w 0x107445289cf0dde 0x6c2137c7090686 0x5ac452826f0a82 0x20cc09a83430202) (w 0x1c240d683cf03c6 0x26fc03c81b306ee 0xe1a03cc553079e 0x4e40108929091a)) (q (w 0x2c141f841b1826a 0x2243c98b5d069e 0x20ac0868099019e 0x4d43a88881107e) (w 0x26fc38483150272 0x1e40d981bd079e 0x33e0d681c10aa6 0x220472485490a8d))) (q (q (w 0xfb40b3810d022a 0x225c128805b00ce 0x1e40d980cf0ede 0x1c240d681c10aa6) (w 0x6e442f40678372 0x33e09e80798382 0x5e20f1c75100f1 0x176c0c88ca90792)) (q (w 0x1df43ee8429178a 0xfec1ca87c108fe 0x4d4439810d0c42 0xf3c18a81e30516) (w 0x33c03380ad035a 0x70473c41798ea2 0x5e60bc875104df 0xa0e5ba8b6910bd)))) (q (q (q (w 0x125457181c10a61 0x10a42b78b250b52 0x11fc39e878f133a 0x9bc439810d0f82) (w 0x1f240fa81ad062a 0x228444b83cf0516 0x5e40f18887050e 0x5aa137c0670c3e)) (q (w 0x7d4086873d0be6 0x151a0fac61f110e 0xd9e2a0828b8366 0x1c2420e816b0dde) (w 0x78c13781f5012a 0xf3c0d6806702f2 0x4040d9802086ef 0x7d41bb83958222))) (q (q (w 0x5e40f182b104de 0x19e0d6831500ce 0x5e62a2854906cd 0x6f40108089105d) (w 0x353c0b881350366 0xa2a010c1ad02d6 0xfb41a9836b0e06 0x8408a839505a6)) (q (w 0x860d6831502f2 0x11fc59882631239 0x1dbc1a183530dea 0x5144df83150eaa) (w 0x14140d84179821a 0x21cc09941e38ee2 0x21cc3ac40218042 0x6cc0e0888112d6)))))) (q (q (q (q (q (w 0x163409941f58042 0x840fa813d0382 0x2594090895283eb 0x59c0bc870d0e1e) (w 0x704440896f021a 0xf3c01081f50366 0xc5a010c067035a 0x840dc80790eba)) (q (w 0x31ac072849a8043 0x39608b822880cf 0x61a0bcc6b70e5d 0x1d7c40c41b39b32) (w 0x8a6231818683eb 0x179a131c70f1c09 0x178c28a415f82be 0x9be37980d701ce))) (q (q (w 0xfd440483e703e9 0x207c3a28825103e 0x7d43ae882a83eb 0x4c428141f5903e) (w 0xac609886c88517 0x3072169c5870cc5 0x7640f943678c16 0xdde0ec8d6283e7)) (q (w 0x8ea1cac60b0965 0x1c1c223423b8232 0x1e37a800687e3 0x256a1fac6f10e51) (w 0xeac15a43fb862a 0xeae15f8442856b 0x3aa2214c60b09d1 0x190c40640118022)))) (q (q (q (w 0x4be0ec812e8887 0xcca170c31d05c1 0x193c21843338dda 0x111e2fd87ca8863) (w 0x61a17ec2fd030d 0x86c0c342ff85fe 0x86610c81868437 0x61a178c2f1030d)) (q (w 0x199c0c34305860a 0x11e6332818688c7 0x61a23fc65b030d 0xc240c344818cbe) (w 0xbd617a81868613 0x61a179c2f3030d 0x2340c3408f811e 0x22e0458186811b))) (q (q (w 0x61a042c085030d 0x8fc0c3421f843e 0x9061208186847f 0x61a121c243030d) (w 0x8740c34247848e 0x88e1118186843b 0x61a122c245030d 0x9940c3426784ce)) (q (w 0x9b6136818684cb 0x9420c3c269030d 0x94c117425184a6 0x8ae129822a845f) (w 0x4a2048c2530121 0x19c41a4412983a6 0x9a6100834284a7 0xd2637a82210c31))))) (q (q (q (q (w 0x186430982af0455 0x1256183826c855f 0x99a259c2451031 0x7ec0fe81ff0902) (w 0xf0c05f41fb828a 0xc1c0fd40bf83b6 0x23220fdc145137e 0x11e41a441fd862a)) (q (w 0x52c200863683ff 0x120441284050d3a 0xb7450483068297 0x52e382814a8693) (w 0x2092200cc4305d9 0x12040c3414b8296 0x13a61848405848e 0x3465f780d11221))) (q (q (w 0x140614a831b06a5 0x22d2281c3e7122d 0x61a298c245049e 0x55428082ff043a) (w 0x17fc032805d0a03 0x244406886550e1a 0x196463853117de 0x231c38685ff0a01)) (q (w 0x20a451c89168a03 0x61c27482dd060e 0x4f463b886b0446 0x14062b289970a02) (w 0x21ac0458e9f108d 0x1ac092813d18ee 0x22bc10e82668a63 0x205c0fa4547860e)))) (q (q (q (w 0x2dc22a9c0350a93 0x23a44a787390b5e 0x6e41f3815312da 0xeec4c5893910d6) (w 0x152604685488adf 0x14c42a389170ade 0x12dc570850100d6 0x17fc4cb86390d22)) (q (w 0x195438680ad0aca 0x231c5f7891101a2 0x12de3878e9481a3 0x1e320afc42b02bd) (w 0x1bbc1a045018b9e 0xe1401380488683 0x194068402781ce 0x9a032c2470093))) (q (q (w 0x24e44c580d1838a 0x151e4ff87788a63 0x11e435c40ed81da 0xbfc17a82948adf) (w 0x8fc165834c8b53 0x131443d89948597 0xe0c4c98c570e8a 0x22fc60888bd0b02)) (q (w 0x25ac0a2800507d2 0xfa6329820b081a 0x2e2164c2c912b9 0x8aa02bc0bd00ae) (w 0x40c0b540b98076 0x176e0468b2a8b8b 0x3a6c0b7813903e9 0x171609a85c48be7))))))) (q (q (q (q (q (q (w 0xa4c0b8803703c5 0x15140f4848d021e 0x78e04d83c282e3 0x93c14a817503e9) (w 0xac42d424f849a 0xac169429390d6 0x1292309c519028e 0xd341a983b10dc6)) (q (w 0x1c3412389f3024a 0x17cc04381f4894b 0x403b88608be7 0x7d2000c7a51122) (w 0x2d9c74b861981fe 0x375c6a346218dfa 0x4f4387834d1ce6 0x9140a0834c8c6f))) (q (q (w 0x35946df86b08ca7 0x5ba32dc70f09ce 0x383c30c465f811e 0x186609e816f02d6) (w 0xc4475a804f1b29 0x82c7348211029e 0x352027ca7900fe 0x4f432d40d582ea)) (q (w 0x84610f852082eb 0x359232dc08d1df5 0x88c56b46639a8a 0x3c707813a8ccb) (w 0x1dac287413b89ce 0x9b418d85a88ccf 0x107c3904671896e 0x12d625a8ec88cef)))) (q (q (q (w 0x2543d184b70d32 0x44410f83388d33 0x1d3441881f48d5f 0x47449387128d63) (w 0x198e27386628d6f 0x942364c2470a91 0x4fc40b8351059e 0x1d5c4b64251863a)) (q (w 0xd4c335826c859f 0x8fc14a466b869a 0x1ec43c9831b069a 0x4e409a81f48dd7) (w 0x1bf624387ec8273 0xb3e167826b12d5 0x146413547058a32 0x91c240826c84d7))) (q (q (w 0x19ae33581f88e43 0x1ca61a783df04cd 0xe6c21b823f07f5 0x2c1c4ea8d6a8737) (w 0x18121fdc5fb0bce 0x90402d82950432 0x90610c826680b7 0x12d65a084b51ccd)) (q (w 0x2340b2854903ea 0x90c0aa4165810e 0x1d8448341558902 0x11e411086168487) (w 0x7c00d81f48bcf 0x16c1334015802a 0x17142ed85f2803f 0x35b202dc54503d2))))) (q (q (q (q (w 0x266436284e10f0a 0x17162a6826483d3 0x113e10e8687089d 0x1bc4347821d0c29) (w 0x21c04681f48bb7 0x2bac59280b28be7 0xbf4302826d055a 0xc742f940b3811e)) (q (w 0xab610c86fa84db 0xbf609a81010839 0x99239ec21f067d 0x2502042c245010a) (w 0xdaa3a6c91f03ae 0xab23aac2450282 0x852156c6ed074e 0x259c48342158d86))) (q (q (w 0x24e40eb8316874f 0x38c27b80248eb7 0x30441fd8978804b 0x114302840708f2) (w 0x7d4085809f0436 0x27bc329831d0be6 0x1bac17f8145000a 0x2ca022c1fb027a)) (q (w 0x211c4bc81d908f2 0x34544ee82e31906 0xf741f0837d1812 0x260c44680450762) (w 0x25142d58145000a 0x7ec09e86eb052e 0x11633987450a46 0x70402287450265)))) (q (q (q (w 0x27e3a28910808b 0x75c4354045808a 0x1d14022898b03ee 0x114339875a808b) (w 0x15642b040458e8a 0x86e3a2894e83f7 0x1d1448b4045808a 0x2232022cced008a)) (q (w 0xd421fdc86b0a62 0x1d4402245619c6a 0x1042e58252808b 0x6e41c88c5b165a) (w 0x30342178649025a 0x7d42f98e988083 0x1d4c0224253827a 0x2c0c24480ba808b))) (q (q (w 0x1d1429140bb9abe 0x4c00c81f48723 0x7341524013803a 0xd1c1ef82648033) (w 0xa960dd886a803b 0x19aa19ac3050669 0xdbc123813d0d92 0x12da1a3c47f0bfe)) (q (w 0x120434e82470c3a 0x75a20ac415008a 0x19cc67687451272 0x1cc462a4415882a) (w 0x17cc2d487208913 0x2aec5e881350792 0x1a7424082470c3a 0x1d4420a83908b97)))))) (q (q (q (q (q (w 0x16a412043918436 0x91c5e883c90f26 0xf72120c481062a 0x84a1e4c3e114ba) (w 0x1e41b144158472 0x16a60ec8d0686c7 0xf22336c66d11d9 0x1dcc3bc8d7f13c2)) (q (w 0x54c093812b00e6 0x62a039c1bb029a 0x2ada0c5c6f5074a 0x89e1d482270d1e) (w 0x1dca061ccc90185 0x278406d8d0d00da 0x74c6748eb900e6 0x1f82036c17d0706))) (q (q (w 0x1ce60489451a2a 0x1ecc0028ced0382 0xe9633983b3076e 0xc5a347c6550721) (w 0x7041f146eb8e8a 0x1bac1c1876b99da 0x7dc03643a5874a 0x19cc347839119da)) (q (w 0x248c2c18c4480db 0xf8c0a283631846 0x39463b43638372 0x2234383831506ae) (w 0x39637a87450a46 0x8d4072864d19d9 0xd8c058829f04b6 0x4c433983e306f6)))) (q (q (q (w 0x1a3c03681b90722 0xec41d983b7074a 0x33b40e683e280db 0x1b424440e5870a) (w 0xa7e09e834280db 0x33b2036c75100d9 0x1d44244806d1ba6 0xecc03987b280db)) (q (w 0xb9416f867307aa 0x1cc1e4436383ee 0xe440fb8673074b 0x1b467683630382) (w 0x7041d2406d8722 0x1d143ad436383ee 0x1224676806d0ce6 0xe463a2897880db))) (q (q (w 0x1b0c1878413176d 0xe961058ed7117e 0x1b610d875100d9 0x454396864504e5) (w 0x23aa10dc53f09ea 0x9ce213845114ea 0x23b20bac53f02e9 0x49c03a877918da)) (q (w 0x35fc0a681530256 0xace0a982b30793 0x21aa1eac5910029 0x1812209c88d1b26) (w 0x141c2f845918446 0x35843328c768a0f 0x1a9411f82490146 0x4c23c8745051a))))) (q (q (q (q (w 0x46608c811e8493 0x14e42f88c770af2 0x139c383842704e6 0x47e0368b0110d6) (w 0x1a4439d85f90c51 0x29b414a87410636 0x139c383893f0492 0x926009806d0dee)) (q (w 0x101c3148bbb08ad 0x87430a86170bf2 0x47c12482ff0d0e 0x1b43a286f708f2) (w 0x9cc40d8442823f 0x3bd41e4850708ea 0xe442fd8447196a 0x1cc41fd8531023e))) (q (q (w 0x345449c867309e6 0x1b4580874510d6 0x1cc44c182a518aa 0x25b40368b010e8a) (w 0xca40a9411f8e8a 0x19fc202860700d6 0x141c26186b91cb6 0x380c2988d151dea)) (q (w 0x21ac1528979122e 0xbfc240896d1272 0x17e4051883b0762 0x91c2b286390db6) (w 0x47c34e84810ea6 0x2c043a284f30e0e 0x28e009867300da 0x28c3208065013e)))) (q (q (q (w 0x87c63b409f8e8a 0x1bbc23e841d067e 0x14e2051c755062a 0x1bbc273841d109a) (w 0x47439e411f8026 0x1d5408f813f03ea 0x27c3a986ef062a 0x27e3a8870700da)) (q (w 0x47e03f8d0d18d5 0x126c251837d0f5d 0x33a408f82df05ca 0x19cc48b81d315b2) (w 0x27c32a886b08ce 0x1d143a9806d1602 0x2c6208fc74512da 0x1db43cf84151a82))) (q (q (w 0xb420b87d30fb2 0x54413980c106ba 0x260c63584b10992 0x1fc47880210c06) (w 0xc5c49c89170c9a 0x1c1c28c86550e8a 0x27c03684e709e6 0x1d446768753023e)) (q (w 0x47e08785a8813f 0xd32089c11303e9 0x87609e8175048e 0x12dc469810f0e29) (w 0x14d41d88ec91c06 0x14fc09e821d0b96 0x5403684e70e0e 0x17544b685d90bae))))))))) (q (q (q (q (q (q (q (q (w 0x8760098745013e 0x181a124cd8b0ae5 0xc9c409876b1926 0x111c3638773064a) (w 0x156412489790bf6 0x35c07580db0ab6 0x34542f682b31186 0x13cc48889830bde)) (q (w 0x24e42eb85d900da 0x17544b685af0382 0x41c0a54273813e 0x14a422086cd0476) (w 0x91c34e8d1f0c72 0x14c42d182730902 0x1b410e886b07f6 0x17642eb80150e0e))) (q (q (w 0x27c3a287310ce6 0x28a083c73118aa 0x1b408387450ea6 0x363c4bc41078e0e) (w 0x47c124850f06f6 0x47e29f8015021e 0x161405882df1911 0x47c446857d01ca)) (q (w 0x7042f68d150af2 0x262c69288470912 0x12142ea85af10d6 0x17642eb80150e8a) (w 0x1954002806d013e 0x3963a28317020e 0x4ac105861f1b29 0x1fc244897904e6)))) (q (q (q (w 0x39c6748ad908ce 0x31ac06b824901b6 0x262c2d785ed0af2 0x1d14083865501ca) (w 0x1b404f85d90bae 0x15e4124864c823f 0x31ac2f6811f01ae 0x1b428c80e50376)) (q (w 0x27c2eb85d90b5e 0x27c2ea8ced020e 0x3960e08e82813f 0x223a08fc2471a3d) (w 0x52e48c89510b56 0x57a10ec79112a1 0x42c412415f8866 0x114c150423b81fe))) (q (q (w 0x227a124c5ef098a 0x2614042862b0406 0x33ac0b387210476 0xae404781d90f4e) (w 0xf8442482dd057e 0x31b41bd83b705c6 0x27c4c787e10d66 0x27b40128c5504e7)) (q (w 0x263c2f885790b02 0x205c2f942a1813e 0x120412386710567 0x155c2df82a085c7) (w 0x8ec0b342a18be2 0x16d43f28483008e 0x2f404c8ceb131e 0x212404781d90612))))) (q (q (q (q (w 0x130c26584c50bc2 0x8ee4a2809f0542 0x33ac62a8ddf04e5 0x76418480bd0132) (w 0x15e42bd8849011e 0x17b426184cb098a 0x21b44a2823b0bde 0x8ee002809f12a2)) (q (w 0x59a139c10b03e9 0x170411d42a1827a 0x3b7462383e085ff 0x1b62192c7e1183e) (w 0x1afc36182c30866 0xc27b82990656 0xc941c18d7f07c6 0x1f84410846f0bda))) (q (q (w 0x251460a85ef098a 0xc9e23c8232864b 0x7d425980850ce2 0x76404782a101fe) (w 0x26c1c8c0130612 0x76418480bd0132 0xcd2220c837011e 0xbdc0b3818f0786)) (q (w 0x23c47180990136 0x4c0ed875f108e 0x17bc2618441031f 0x11062898854866b) (w 0x17bc2658325066a 0x1404f82ff047a 0x25241f342ff8476 0x241c3af894e866b)))) (q (q (q (w 0x8ec17f83350887 0x263c0eb423b800a 0x92217fc1f7013e 0xbfc124c5c1047a) (w 0x25140a9807500de 0x254217fc09f01de 0x246c4a4809f07ce 0x8ec17f844308af)) (q (w 0x265c3af814a8477 0x8ec2e0814b813e 0xc9438e887685ff 0x52c17f823d159e) (w 0x52e11d809f000a 0x263c10e8ce30395 0x1d403789450492 0x27c0a58e6d02a6))) (q (q (w 0x55c43e414b8476 0x253c70c809f12a2 0x94a0a5c23b0296 0x1c3c3298351063a) (w 0x8f60e0814a8477 0xe42124c0ff04e5 0x8ec41b8b3106ee 0x6b404f81bf027a)) (q (w 0xf0c35a80b284a7 0x4f411d818f108e 0x6b4129875f037e 0x11040a5823d0026) (w 0x384c6da40b3847a 0x52c0dd80b2831f 0x8ee04f8e808167 0x8f60a580b30b82)))))) (q (q (q (q (q (w 0x160c129c75f10ed 0xc744f4427387de 0x13ec091899f05ff 0xa8405e80d70072) (w 0x144c387813d011e 0x6b44fe80e5060a 0x8f413985e90986 0x52c059823b0382)) (q (w 0x2cc374814b0376 0x1c2c1a3408f8296 0xb6c4368be50167 0x914124414b813e) (w 0x8ee387866b0542 0x1411ec67307cd 0x2a5a0a5c08f0296 0x9263878313068e))) (q (q (w 0x1b24139c75f1221 0x9240ed823b010e 0x21e0478641027a 0x110211dc55304cd) (w 0x1faa043c14b010e 0x7dc0eb414b8bb6 0x21a192c67305b7 0x212a043c67305b6)) (q (w 0x16ac1c788850166 0x1a0c2ff82fa8167 0x9c1c788850de2 0x51455e83fb03ee) (w 0x19cc32083cf0166 0x2ce1248854804f 0x9cc12382b30e41 0x9c0598513060e)))) (q (q (q (w 0x9e192808f010e 0x1252043c91b0669 0x115c48383070476 0x251c2ff824706de) (w 0x19040138be70c92 0x98c55f4027811e 0x31b41f1408f861a 0x1cc1db83b314aa)) (q (w 0x315433983630382 0x5e2039c02708ce 0x1b6c01e8a290172 0x2ce378872f032e) (w 0xf41cc8473032d 0x195c3a48c4f06de 0x4c34486f10bfe 0x119c1f38072807b))) (q (q (w 0x1d2205cc0270ce6 0x1a0c378803d113a 0x211a01ec3f50522 0x277211dc8370ebe) (w 0x80c1028179175a 0x8aa124c0130de2 0xe343d38179052e 0x5ec124833106f6)) (q (w 0x8141c641798de2 0x101c5578c050493 0x27b43e6802502f2 0x16042bd857902f6) (w 0x10ac35d872682f3 0x5e2131cee30d26 0x5fc4ee41798d06 0x283463a417f969e))))) (q (q (q (q (w 0x38411d8179122e 0x972012c9ed004a 0x9820bcc0710472 0xc2978aaf08a6) (w 0xa5c102802502f2 0x17040d58d2502fe 0x27b42c0857b1166 0x4f4387867308ce)) (q (w 0x9c03982630172 0x120c1028178804b 0x159a139c7e502fe 0x137438b8a170332) (w 0x17a42f684c904e6 0x98c01285c10356 0x1cc339802708ce 0xcb4124832e804b))) (q (q (w 0x97c1028c488333 0x116c029894b04ba 0x66427b800300e2 0x170416186bf0e32) (w 0x1f843e687bb1042 0x15ec0bd867313da 0xf421a40038b02 0x7d407f819680a7)) (q (w 0xdbc1d083770136 0x260c2ff8657115e 0x4c09e8053122e 0x3e415188be8493) (w 0x3e62bd840d1aa2 0x38412481bf0475 0x13142f781ad01f2 0x119c2bc80030b7a)))) (q (q (q (w 0x1cc28c8673004e 0x1ca001c0250172 0xb6435c40f98b82 0x22bc1b786870922) (w 0x260c18585ff0cae 0x8ec0708053122e 0x17b426184cb035a 0xc32c80f90bd2)) (q (w 0x9c09e80b9004a 0x75c22040038026 0xf9a012c673047a 0xc012405388ce) (w 0xe013846700e6 0xfbc2c1823d04a5 0x9c233809f043a 0x16ac62a40258006))) (q (q (w 0x19cc0294073911e 0x27c001807300a7 0xd2c43b40b9804e 0xd2c44640e18ebe) (w 0x1cc01280b901c2 0xcba001c09f0006 0x52a012c32d06b6 0x4c24086830bfe)) (q (w 0x2774677835e80e7 0x8941ee838318da 0x3bc49a89870776 0x386138817e8173) (w 0x38207cc01305c5 0x1a4c39c40e18b82 0x1b7c13f414b8b7a 0x52c7588e4082ff))))))) (q (q (q (q (q (q (w 0x21a407c83bb1302 0x261c2c0857b0172 0x1d144ca81c1126a 0x26040a580e08173) (w 0x16042bd886901f2 0xee413d8935130e 0x6fe3a289950172 0x6fc5ab82bf1015)) (q (w 0x1d5c05c8745132a 0x3abc76e86108173 0x20144018e410706 0x261c1c5858b0b7a) (w 0x299c42241bf926a 0x26541dd8a168477 0x1a5417642498e8a 0x1ce41c1837d0156))) (q (q (w 0x17047208a3b0476 0x21a41dd81d3130e 0x25343a289951bba 0x94e15f88348157) (w 0x28ec39c838306fa 0x2ac2e083bb1c82 0x5ec12481bf08c2 0x2ae05c8745132a)) (q (w 0x2e621c84750fb5 0x15ba055c7570155 0x55c4ca41bf8d06 0x9c644582498e8a) (w 0x264c055c7570156 0x52c07089dc84e7 0x39041dd838306fa 0x253c070c5810af6)))) (q (q (q (w 0x24e43348aa915d2 0x9cc04a89831316 0x200c57d40ab8156 0x94c51d42738b16) (w 0x9ee1dd84610e72 0x11a451d82531015 0xe0c1be827b04e6 0x335c4ca85c11c82)) (q (w 0x94e05584f3130e 0xeec0a58a170ae9 0x335c4ca85c103a6 0x94c2798935130e) (w 0x94c0738c0a84a7 0x1a0c17d42538156 0x2532139c5ff0cae 0x94e05582530bd6))) (q (q (w 0x25344c98ddd04e1 0xfa2138c25310d2 0xbac51d427b8bbe 0xdec2d4884504ff) (w 0x26540218e410842 0xa443a286830e92 0x264c13d89770aba 0x2ac2bc80d709e6)) (q (w 0x160c445825310d2 0x101c557425384e2 0xa4434187490406 0x2ac6a889770aba) (w 0x260412982711326 0x261c070885884a7 0x94c1388993126a 0x94e2a1862081c3))))) (q (q (q (q (w 0x9c604a87571305 0x11944ee427b81c2 0x5a44d482f68547 0x252c42381d9045a) (w 0x35c04a813707e2 0x4f412941378a86 0x253c292818884a7 0x2ab44bc41898eae)) (q (w 0x15e40c48757129e 0x62613d80e10156 0x1d5c4748c0b10d5 0xb6650f8e688567) (w 0x211a16dca7b0565 0x94e12981d904fe 0x15e45e1813705b1 0x25e412989970c8e))) (q (q (w 0x4de159875705b6 0x13cc09b875707dd 0x2ac070827b0312 0x3861058d808157) (w 0x94209bc223030d 0x61e3808095002e 0x2bdc36786d10d31 0x2ac30641898a86)) (q (w 0x133c26980148447 0x9ee3ae899284a7 0x88c05582b392d6 0x88e09e86208157) (w 0x11da16cc1e70cbd 0x74469642db8156 0x2ac16d8a4285c7 0xbe01784168157)))) (q (q (q (w 0x2f411f86b50929 0x278c04c808b0726 0x22e009830703be 0x26605582db1325) (w 0x1982055c7531229 0x15a05ec5d10ba6 0x4c182865303c6 0xb6e23b899283c7)) (q (w 0x52175c3cf08ed 0x2a0a176c5a30b26 0xbde4b581bb0132 0xbdc17dccd71329) (w 0x318412f42f790d2 0xa560098294860b 0xe4a192c013086d 0x4c395432f8026))) (q (q (w 0xd1e0098402866b 0x1faa1a5c0130f81 0x4c438435b8026 0xe3600983c286c7) (w 0xf421c7c0130da5 0x4c46a43918026 0x80600982008727 0xc0a1ccc01307bd)) (q (w 0x4c09743038026 0x9a60098268825f 0x10a20d8c0130361 0x4c2e543a18026) (w 0x5c600981708787 0x2fa1e8c0130d61 0x4c00e40bf8026 0x7e009801e803b)))))) (q (q (q (q (q (w 0xe6a127c013049d 0x4c394439b8026 0x4e009824087bf 0x9064c9875d05ed) (w 0x25aa17bc1030be5 0x264c44582db0492 0x17ca124c9930eba 0x3fe0b7816b01fe)) (q (w 0xfa646584ef025d 0xb6c4ca80991621 0x37a21f8c96b19ae 0x77411143f58a82) (w 0xfc412482410a82 0x8dc1d5825e8447 0x2f42cb80148483 0x265a124cb010ba6))) (q (q (w 0xa144bd43f19622 0x36fc3e7428592a2 0x1d5c1f8859c8807 0x264111874b0c1a) (w 0x88e36585168133 0x17fc123847f0c71 0x93430e863487e3 0x2602126c32f0d42)) (q (w 0xd82164c8690592 0x2602197c153097e 0x25ac04c895d13d6 0x51c4c9442190d2) (w 0x108604c895d0842 0x10842e687471329 0x108604c895d1326 0x25744c981470591)))) (q (q (q (w 0xfca0a3c4210132 0xb26185809b071a 0x91c1a9826d0cd5 0x44a136c70d0902) (w 0x55c16d41038206 0x48416d4113932a 0x55e04c895d132a 0x16e40ab84a51301)) (q (w 0x55e04c895d132a 0xd1a210cb7905b5 0x1b842758093087e 0xa440ce84230a2a) (w 0x24c404d822b049e 0x7543d38195032e 0x1c3413f884503b2 0x275c1bd8157132a))) (q (q (w 0x43c2d2895d0262 0xb6c21089930c76 0x51c089888b0132 0x44c09089808227) (w 0x2644ae899505b6 0x4de23c81368227 0x17ca089ccd70225 0x12e45774147826a)) (q (w 0x15c0544157859a 0xeb4153809b15c6 0xaca054c1970326 0x4bc28841138226) (w 0x4437b81b10cba 0x11c423d84bd1bd6 0x7ac27981dd02f6 0x46087848d0a8a))))) (q (q (q (q (w 0x243a097c5750bd9 0x7d20c9c0950ece 0x135400a419d808e 0x2540c989648363) (w 0x9fe2ce81128327 0x2482138c2710225 0x9fc13880990242 0x26455481128133)) (q (w 0x2c6c2d787f88133 0x54c093831e8227 0x39c0e38d931826 0x2640018950838f) (w 0x128402880b884e3 0x32ac203835d10ce 0x250c44086f30b4a 0x54406b80ef01ce))) (q (q (w 0x1fc233865518d6 0x2e604c858d12e6 0x21fa13fc5871305 0xe4a153c88d0056) (w 0x165c06b850f09be 0x174c0928015029a 0x14ec59f87771aca 0x4942138d648567)) (q (w 0x35c203814f06ba 0x1fc29d88bb145a 0x7dc48d42db8e16 0x66e0cd8368863f) (w 0xd3a121c243129d 0x22ec4a84347847e 0x18ba1b4c0d701de 0x2f211cc4330472)))) (q (q (q (w 0x14da05ecb710b36 0xb1a1d6c5190896 0x2aba0a4c14909ca 0xf22207c40f0412) (w 0x1c5c28044218756 0x132c08944298d7a 0x139c385811383a2 0x10ae03d890b1212)) (q (w 0x2644b2802712ad 0x250c0138940886b 0x9c41e44378132 0x255a21fc099107e) (w 0x2582221c985020e 0x1b44a8896f0006 0xf9c487444b8132 0x24ac4c184538ebe))) (q (q (w 0x1b8c1ff445792ca 0x1254133855306de 0xffe1238481060e 0x494202808f14c5) (w 0x91c0a9814d00d6 0x1ccc344820e88c3 0x230c2aa8717002a 0x130c184846101ce)) (q (w 0x34542e088fb106e 0x242c21581bb101e 0x1204123843b09e6 0x2aac202420f87fe) (w 0x17e430382030652 0xfc431c867f12c6 0xb7427887ff1b76 0xeec2f1888106f6)))))))) (q (q (q (q (q (q (q (w 0xf9c0dc8a2316ae 0x10ec387820f01a2 0x1bcc22b8481048e 0x25d44b881f4841f) (w 0x20e427488790bc6 0x2e84355806b0a36 0x136c6f689231206 0x264388820f07ee)) (q (w 0x1204123843b0e1e 0x140a107c45707fe 0xffc107896d1272 0x10a4200420f88ae) (w 0x2d5c6bf83f788c2 0x16b421f830900f2 0x3bc4858d3317aa 0x10d421b802707fe))) (q (q (w 0x1e604c820f063e 0x254c48f83e700d1 0x1d744c1406980f2 0x211c2d788f280f3) (w 0x83e29d8d3308c2 0x101c423807b08b5 0x35c4e0850f03c2 0xb741598427041e)) (q (w 0x2d5c0dc859b06f6 0x12b43ae83fb1446 0x1e4387853b09ce 0x6e41c183f683c3) (w 0x211c1848a2316ae 0x14c407789df0b5a 0xc7c3ae894f122e 0x1e42ef83ff03c2)))) (q (q (q (w 0x1a603482e900d2 0x54c424806b09d1 0x208c63341e185c6 0x116c21e8423084e) (w 0x2124274806b006e 0x78413784071742 0xfc48c829103a6 0x139c21d899712de)) (q (w 0x120404c809f07fe 0x258201bc4f3048e 0x83e4af81e18e8a 0x264221844b006e) (w 0x261404f8956806f 0x1d443ae899684df 0xde3398069006e 0x1d74495845312c9))) (q (q (w 0x1d22034c0991222 0xa4418e836f094e 0xc4c29685ff0d06 0x1bcc3858641030a) (w 0x54c22a880e830b 0x313c03942b383a6 0x1ce4b188810bfe 0x35c288800907cd)) (q (w 0x146c2f180730566 0x12421d86f3030a 0x1c2c273824707fe 0x1a404c864f0c82) (w 0x24c52b4049806e 0x313c1c7869f052a 0x1d2420c870d07e2 0x1bcc2ff8683089e))))) (q (q (q (q (w 0x1904024895f12aa 0xdc03480990c9e 0x1ce37882728093 0x2552049c96d12c6) (w 0x24c013895f00e6 0x2643278049086e 0x192024c03700d2 0x26403480490eba)) (q (w 0xa42024c0370c82 0x1963a28be5007e 0x1a64cb810712bd 0x1b4064802712dd) (w 0x264034806509e6 0x265c04f895e80cb 0x194049c75d00d3 0x122032c09904de))) (q (q (w 0xde01b80650ce6 0x26428c81b304fd 0x25b43b482d68093 0x9fc24086130092) (w 0x12604c80370a32 0x12044cb8acb023d 0x60c04c851904fe 0xdc3098049132e)) (q (w 0x119c22940378132 0x12601b897d0132 0x124032c07912c9 0x8d42138b8a8093) (w 0x80c203825d06ba 0x1bc434182910e92 0x14aa03cc07f0caa 0x1fc233865519d2)))) (q (q (q (w 0x264105887514f2 0x1e464681bb020f 0x119c1f3811f8132 0x26432a80790cfa) (w 0x33c50e8ed68307 0x8d43af890b07ae 0x2e44b18a791412 0x1fc38580790306)) (q (w 0x2e60248099006e 0xaac25584271001 0x8ac2d2835d046a 0x10c4a0840704ba) (w 0x1cc32b87490406 0x17fc37886830522 0x1ce04c807f0caa 0x255408381d308bd))) (q (q (w 0x1634585887f00e6 0x12401b80990172 0x1ce0dc81068093 0x253a024c75d0091) (w 0x23ea05cc0990006 0x155425084c90716 0x101c6c5835d10ce 0x1bdc1768119055e)) (q (w 0x119c2bb85ff0cae 0x2c2c44689831316 0x257c4b680b909e6 0x26401b86550092) (w 0x25e41528106819f 0x12401b896d019e 0x6e453a80bc819f 0x257c03f84ad07f6)))))) (q (q (q (q (q (w 0x63c55f8198817b 0x128c0cf81a10f8e 0x54c2078467035e 0x253c507807f01de) (w 0x3bc0a981b90132 0x1c2c03f80bd129e 0x1cc25640bd92be 0x260c06780bd12f2)) (q (w 0x47a024c0370092 0x25bc4bd810703a6 0x1a4137809f00f2 0x78404c80370092) (w 0x1ce04c804900d2 0x27c03c82db0509 0x1d444b040bd8132 0x9bc0348073017a))) (q (q (w 0x12601b80990092 0x4b45b0869703e1 0x26428c873108ce 0x26402480370c26) (w 0x1cc5d78c5480e7 0xb0a01bc0370092 0x2422024c81d19e2 0x44a039c919013e)) (q (w 0x27c4b7407b80f6 0x296c6c540bd92a6 0x27405440cf852a 0x9c3a6409d802a) (w 0x39c19740a98132 0x6ec209888d024e 0x7d2083c9390b82 0x31dc0f18a1705fe)))) (q (q (q (w 0x5ec04581df1186 0x257c72b870f020e 0x6ec68a875f1272 0x203c26188fb0af2) (w 0x22e33980a909e6 0x376468a8673038d 0x23a083c1bb0b82 0x49422886c31c42)) (q (w 0x19240a68153004a 0x384458340258132 0x101c0df890d0bf6 0x1a4401280d71956) (w 0x285c2ac8733077e 0xc2408388c30e2e 0x245c48188370de6 0x2a4279808b1212))) (q (q (w 0x345458d85790986 0x6ec2e088fb101e 0x26401b86730c92 0x94191896c804b) (w 0x3ae2012cc55095a 0x3262045c3ab0772 0x139c2998e5d0b5e 0x247c48d870f0c5a)) (q (w 0xfe41fe84db03ee 0x494037808b047a 0x74c0a681531afe 0x26433986490e22) (w 0x6e42108b568117 0x9433980990c92 0xdc04585c3006e 0x111c163408b804a))))) (q (q (q (q (w 0x1f5c3bc84bf0866 0x139c4fc408f8f5e 0x136c48f893910f2 0x1c442ef8437047a) (w 0x39c07780d70132 0x1de421982c68153 0x23c3d940e78fae 0xeac637408f8c92)) (q (w 0xdf404c8649011e 0x3bc33981b91446 0x288a083c0db01d6 0x9404581070706) (w 0x22c05485c3006e 0x854315408b804a 0x1de415c82bf0f3a 0x12640938cb507c2))) (q (q (w 0x54c03780750792 0x1be04c8649029a 0x1ba03acced12dd 0x6e46bf406f8372) (w 0x1be012803700de 0x2a64ac809f131d 0x1be04c808b00de 0x41e48f809f1279)) (q (w 0x367c15d83b3011d 0x44e0e9809902fa 0x2c1c4bd868306b5 0x32ac18482b5080e) (w 0xfc03d85a51092 0x27c38784e7111e 0x1ee37980990c92 0xca404782b703c2)))) (q (q (q (w 0x3bc06b811306fa 0x36c2ef844b03a6 0x41c068806901d6 0x44e04c86490152) (w 0x169408c843d1c35 0x1ec447897b047e 0xc340f08099013e 0xec414c832b112a)) (q (w 0xe0c065805f02fa 0x177c0e9844b0226 0x2a408380d10c92 0x26403480ef01ae) (w 0x26404f836880f7 0x32c3a389608197 0x264034807b00ea 0x94045810700de))) (q (q (w 0x245a012c099006e 0x9ac121802b0ed2 0x26432480810132 0x10604c89eb0082) (w 0xdc012828b1796 0x14bc65940258132 0x684709406f840a 0x31ac45180758502)) (q (w 0x1bc2198905029e 0x119c339807f0482 0x31ac0dc80990c92 0xcb43618c8080f7) (w 0x3b4017408b920a 0x1f5c14e84150052 0xe041c4818118c2 0x1bc0458c6b0386))))))) (q (q (q (q (w 0x1924233807f029e 0x2641ae80fd090e 0x22c0278c6b00ea 0x53c03786730482) (w 0x1ec324846700fe 0x1cfc500402f8132 0xa43b982c7099a 0x1f5c3f98803082a)) (q (w 0x89463683d70f5e 0x121c01780d11a66 0x31ac03d80fd06ba 0x9040458a7f009e) (w 0x1fc0a7806f0ce6 0xa604c864908ce 0x1cc04f8a7f1321 0x6e404c802902ba))) (q (q (w 0xa6012803718d6 0x1fc12081ab011d 0x26432484670ce6 0x13e51f8304805f) (w 0x1894399855f0d8d 0x1ee4177825f0c4e 0x3bc2198475001a 0x19cc0278719061e)) (q (w 0x1fc07580db0482 0x1be04c864908ce 0x1db43dd82ef0829 0x3b5c16387d30fb2) (w 0x1bc07e85e51c26 0xbc0e8804f061e 0x90406d80eb01de 0x1924233867300fe)))) (q (q (q (w 0x157c311402f8132 0x341de898d18e2 0x3638c830f0866 0x4ac4c680c5075d) (w 0x3407e835d090e 0x3ac0778151011e 0x19cc03f824101b6 0x3604c864908ce)) (q (w 0x28fc3d98a7901cd 0x1fc04c84670c92 0x13e06d80eb01de 0x173c07e86fd06b9) (w 0x6dc4c6806f0b8e 0x19cc027802f001a 0x192403f824108ce 0x6940d4400d8132))) (q (w 0xb1c31387350e66 0x31419587d90d7e 0x2c6412e8b290536 0x3410288f71966) (w 0x1fc23380eb01de 0x6c0990c92 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119989724978938122053525545),(1,64987584768766307017072693),(2,548888),(3,1031430429486719028),(4,14563614787),(5,4685909894469454929945),(6,314467902991469906719630630933),(8,557139516457749766241967612049),(9,140203235115048),(10,14631420108),(12,436899197473005597),(13,119860593524871),(14,7047507506656709771304),(15,70124560519167615516966952),(16,4362502177),(18,83566440808473),(19,7933054781343073214504),(20,684594425917284372),(21,139102516093015),(24,544758906216522944908151144581),(27,83569729249305),(30,626467483794062340171626684569),(31,139649050722388),(32,4649043425169611595801),(34,1148544363044741160),(36,8032148676692188641883245681147970),(37,544991085953605639),(38,14610109570293113913372),(39,2150190451166549799748748968140821),(41,572023679639625769),(43,7674638256168252833927),(45,1013427027099983912),(47,35738289020960),(48,1031441972680376372),(49,140200685658164),(50,15435874400),(51,262463238002871227762017017881),(52,138546921807958),(54,17114497145),(57,864760405808562240),(60,76473081517829869401350169),(64,66527433515093),(66,792723704102576168),(67,954832946501156929),(70,84121834528808),(71,1349339381350191509534534337634143579515535364),(72,648593671881523241),(73,123703514832982),(74,2040039),(75,463918594938707993),(76,983093),(78,343041184048270395276757310140207823200309),(79,17114521721),(80,41875144485144063628145144922815725621),(81,76171403402196933864226856),(82,57180846399558),(84,69277353599062),(85,140204376522816),(86,15504023604),(87,66527634972742),(88,292758717542432797),(89,344404972195081936976708995443426884755497),(90,123615875086331373792002073),(92,9298127403624711331893),(93,3911173667720197054489),(94,1008875593884500054),(95,7121235941655359758489),(97,3837337145229770563589),(99,9335083923479846879284),(100,1144053407936053374),(102,127008962355252),(103,40878710345374304333947234363760820396),(105,9371909829038304469017),(106,7748474770410060284051),(112,3837377666631636164625),(114,105563586043937),(116,17282012679044236019173386180272300057),(121,702640713217327132),(124,127008022667304),(125,25388475337673277540712452),(126,544979540074897433),(127,7969714102104837242920),(128,84122639949876),(129,117108257235078),(130,86321663205428),(131,69277353427011),(132,117107988783156),(134,86321931657268),(136,84122639835188),(138,117108257234996),(139,86321663090740),(141,117108525670452),(142,117107988668468),(144,69825901289537),(145,7822122130718134927413),(148,8052730667180552355561488081199129),(151,2150175606767775981934046473355292),(152,712789),(153,16912687156),(155,8449401510561984847912),(156,10268893316),(157,7969961830873352577159),(163,84122774085672),(164,17281992401591228375501383194072227844),(165,572013784035090494),(170,1108012517094187048),(171,4219233946057861170901081140543621),(172,9335020892328060756020),(174,117656200593472),(175,32040334703977153670840324),(178,8486470636347233214504),(184,68009936535579341360144412),(185,140202765713472),(186,1035946126090944665),(188,468430988847120391),(191,1139540462862303411),(195,136903627268137),(196,136904768675993),(197,8449410521610939695156),(198,139102582997078),(201,136896043548736),(205,36875742658876360848982049),(206,9798975495),(211,9335178530960543686844),(213,8523620411),(216,119860794867857),(229,3911124121526621863942),(234,64382863906313925882445969),(235,477434892520013849),(240,139102583242838),(244,17614360265098335838291605338993270809),(245,68010268680586249578455185),(249,7969700589106730508421),(250,9798992004),(252,1044926384022028328),(253,53882311630898),(254,117110606078004),(255,1031448572635545640),(256,125907034955828),(259,463926289976598566),(262,6510272537),(263,14362329174),(264,959350842195345448),(265,544961945942671367),(267,17614238568162113323670618696392425476),(268,95118829191208),(269,9335160505017161687092),(270,9371900838335818244189),(271,90718635196456),(272,125905154768936),(273,1130524467246309524),(274,35738087759892),(275,76473007492139706985095220),(276,125904013918248),(277,774709854475821097),(278,1134991228535971977),(279,1026915284114505769),(280,3837215526049129201689),(281,1026915284114505781),(284,495453140527947783),(285,9150233644883486949408),(286,69825498464321),(287,11745419304),(288,4685941425711475925000),(289,123709285892160),(290,11208286248),(291,15503515688),(292,8449622215536330580121),(294,1044962120096522397),(295,8523170473009478852740),(296,9076834030386760695849),(297,123709689569425),(299,10847153946333620658216),(300,2213848006566183337993),(305,4686017986908496977961),(306,792724804889280552),(307,1044931881714614312),(308,1108011415367761972),(309,123153423269975),(310,127003861893160),(312,76774722600313044916248629),(314,4021809092317285990449),(315,42041784859015450743794292544598876185),(316,9334737104521325355032),(317,16644841592),(318,572010484829118496),(319,126458199482470),(321,1008892088639037473),(324,864726316317114392),(327,65289853454952273038524448),(328,139103724937380),(329,684613669652955160),(330,12483674284),(334,544961945942655001),(335,1108003718585065524),(336,968361891083747464),(337,144294678971646624732258756920171603140628),(339,963887428715618332),(340,1139528367697559616),(342,139099831173160),(344,8121049175),(350,3837314625581896466439),(352,7895909078422180773973),(356,7121289977153300078733),(357,97318524338216),(358,62871743399174749788635270),(359,15034138720),(360,1135024766794539060),(361,1139537163924963430),(363,1135012667737169945),(364,8302007694811517296680),(368,5152252032179510928849073786224787),(371,571992890830880815),(372,15101247574),(373,16980123768),(376,106114751782952),(377,97318524297256),(378,11879702568),(379,959350843269783592),(381,16644030584),(382,9076897068137562923060),(384,117654187327552),(385,12483698833),(387,12953460776),(388,11879456808),(394,1466420),(395,16911859736),(396,12013690932),(400,959348643239198744),(401,16979329088),(402,106115557081140),(403,8596957448203126874152),(409,5132058767558347808823805551616052),(410,139100905914420),(411,7932820611758059298951),(412,103365100077108),(413,1098981675118133300),(414,1098981675118002228),(415,1098976176620339252),(416,7859159749997756579892),(417,135252682129460),(419,1107989973884592168),(420,869292041639993352),(421,959364588843016244),(422,12752044182),(426,9372063008604333727829),(429,76473561164703735578198173),(430,544974042382540825),(431,53332622827552),(432,980486898419940586668159139869),(433,1139548705977974836),(434,1144053406526062688),(435,84116934918172),(437,118208641286196),(438,414377898989232157),(441,1040455223410811033),(442,628949711360505988119847649435),(443,707149264204210309),(444,2150145887743429963707073643675673),(451,954847243776589908),(453,262471399174598936929398964252),(454,12953575596),(456,66498890031595290337804420),(457,118210721669252),(458,950343644082241588),(459,139100906020916),(460,12819341489),(461,1107991623889223720),(462,106115556941876),(463,139101174472756),(464,8302025743848870977588),(465,8117526774614708133940),(466,257522056684521104214292021289),(467,7896161332229927927872),(468,139100905775156),(469,572014334193311791),(470,139646433435735),(471,15053115179580162408514),(474,571992890763640861),(480,125906698272808),(481,140203235942440),(488,74356907868130566590316676),(489,139098421985304),(490,1139532216055480524),(492,468427693399597064),(495,74357498046828092725690408),(498,56823350899569048402034740),(499,572015433302425665),(500,40878426359450085613743392897239253137),(502,972869339471618183),(503,1135023664799686749),(506,1013428127551135879),(511,127008022994984),(513,40878710342896006440639743751449919636),(523,11953940565911115702276),(525,21103644578973282912289126157457293337),(526,9076897068137361604660),(529,125358017388676),(530,9372085527150213128245),(536,4464566976134622248968),(540,12027736550504854511622),(544,10201071640),(546,9002997515050206601364),(548,544758907138607916221928480809),(549,8265096177419094245429),(556,626471413061253009550160543838),(559,139102582915136),(561,136904835899432),(563,8120721449),(565,689132665597231156),(566,140200551743552),(567,15053020595190753755202),(572,15638241320),(574,1135024214086041652),(576,15638257704),(582,1013427027301343385),(585,468430991934496847),(586,1044941227563221032),(587,139098422444056),(589,32038969482772366670110724),(594,1040401339219894312),(598,1843264),(599,9076811514592278274198),(602,1035946675980787859),(603,118209446723737),(605,16711680064),(611,4021732517378718572590),(620,1139536064412590180),(625,51682885181459),(630,972895731106570390),(634,990910129816936500),(638,83571004596248),(642,8120885333),(644,9408969986661927780404),(647,990910679573102740),(649,12953255960),(654,2150098845719558013830939430526982),(656,117108995465268),(657,16913187028),(659,9335025395928627650713),(675,122407133819733020048932868),(676,7932847633355085234216),(678,12751806599),(679,140203236565190),(688,9076599807466505994272),(689,743153319124181060),(692,1035945576267456614),(693,58337054090517623159799948),(694,35738288988177),(696,117110941655092),(697,8449599695888791928980),(699,127008962699471),(708,468422194566078471),(710,1139533865389334624),(711,1013431426018943123),(712,8560320671282050932776),(724,66498484090637877402304657),(728,1031441424602669108),(729,69826370871355),(731,53332153065504),(738,7010555472814518886440),(740,468429891281559557),(755,1062975419294580776),(761,84122438541352),(762,122106193731489567057715232),(763,68010194893611054184792209),(766,671089675154563097),(768,15436906723),(773,12953264180),(780,7969961801733878521988),(781,743151120033816661),(795,1035946675980976281),(797,1139547059529613432),(798,69825498619933),(806,8412152194057900466201),(809,118210251776040),(813,7969952790685863157800),(817,74357424381469331945603206),(819,74054823991683100345270404),(820,16712015912),(821,9076843010648181899304),(822,65965089436714193438302656806399295492),(823,982950687764323439362969903122),(825,107),(826,414377898989232148),(827,8449577176787116400692),(828,292763115857453076),(829,5030510527697029477226265910714449),(830,1026879545892315177),(832,1108003717578432564),(834,1098981675117879348),(838,9335097462319832735908),(845,1013428127953821748),(852,468430990658830343),(853,1040450275608535175),(854,9335092958719668560078),(855,846760851511083048),(857,17614096554156082120668584334258864148),(859,1121514519010517044),(868,8523364120095532040232),(878,9261238420729274294334),(880,1022438075987951764),(886,16980549684),(887,16443416628),(890,16443547700),(892,139098758217780),(893,134153036398644),(895,139098758094900),(898,15033172055),(905,136900204724276),(909,140200685781044),(911,9150553418602596302968),(912,127005405282344),(914,1098976177224319028),(929,1121531562515169320),(934,7896161284949317173273),(938,118206560108584),(940,16913473632),(951,135251675496500),(952,84122774044758),(953,1787965337157812228),(954,414377898519330836),(956,1823994134176776196),(957,1842008532686258180),(959,10884056434532395089986),(960,139104864895072),(961,9371981942711529709673),(963,1031422181135917108),(964,9335025395928627650612),(965,16442359860),(970,8264843976389180268597),(971,139101174136884),(972,117110606028852),(973,139101174267956),(976,544992186539229222),(980,67707741676898214035865665),(981,1769972931565568044),(982,32038858743756181790359570),(983,1783483730447679532),(986,1842030525603495980),(987,1026939476591665204),(990,21103644608692306372651941468485763076),(991,9372053992060841263156),(993,66498890031626630177390724),(994,382843356084346909),(996,127005338288180),(1000,8486529217774857560160),(1002,3252549),(1008,14942340130748496445506),(1009,544992185599828009),(1010,14610298737421724516418),(1011,968358592548855860),(1012,959348643239321652),(1014,262472305868950137102397882384),(1018,1031422181739896884),(1019,9335016377178527531072),(1022,32039855016569794759639046),(1027,127003861770292),(1032,544991085953859592),(1035,14429765779),(1041,139653010940109),(1045,1008886589873487968),(1046,7969961801733610037300),(1050,4095636594410358423596),(1057,8302007694811181654068),(1063,954848892909838389),(1065,125904350126132),(1067,9372085469422899396632),(1068,139104864944248),(1075,468418346275381273),(1079,77078171616901607065583668),(1081,139098758258740),(1085,69825498579009),(1092,8117540287059971874949),(1098,544994935452770340),(1099,140198873841716),(1100,9372054009103271493684),(1101,4685968447862754230310),(1105,22541934731284),(1107,864775251229179968),(1110,139102516387892),(1112,454910296977645593),(1116,139098758209588),(1117,1139534415213011092),(1119,3837377668281373466665),(1120,70428452361209934345814166),(1122,572010484694491161),(1127,8117540287063797563444),(1129,1134992872366907445),(1133,8117553797861739757620),(1134,8264843990133075779605),(1136,139098422247448),(1149,69825498677273),(1150,123709420126272),(1151,16711860310),(1154,2150098844208105591415721020260358),(1160,138553901129833),(1161,722988418703555085364703068164),(1170,1117012568181407864),(1174,3726535066004918345748),(1175,118207835963539),(1179,1116972980930379896),(1183,17114325164),(1189,468427692124217361),(1228,56631157776466),(1232,468429892288651341),(1237,51133398310982),(1238,1117010369560707136),(1241,2150098844208105591414070947512326),(1249,1035946126090641542),(1251,8560329672983143260247),(1252,46731190542358),(1255,16712114228),(1257,9150274193224595308596),(1262,262470492037476332793191841836),(1265,66498779238544706290983045),(1269,56631359103001),(1275,14647178704324095262724),(1280,50583239565331),(1288,725165861937872960),(1289,1139538264443338916),(1291,69825498669118),(1292,14161330326),(1297,69823350931481),(1302,1139534415213011140),(1303,7969714102104837128325),(1306,463926291520200745),(1308,69823350833184),(1309,69825498456112),(1311,2150190453584585897409895756611588),(1314,16711352344),(1321,32040297616812779986280454),(1330,454917442998018089),(1331,53332622442513),(1336,53332152754201),(1345,69825498677280),(1351,1071986469256175665),(1353,35738154770449),(1354,57180980633668),(1358,136902083592256),(1360,139646433157205),(1362,66526292647977),(1363,17047691390),(1364,2039934),(1375,69825297104947),(1383,436900846605959197),(1388,22542136057878),(1389,572010485164728352),(1391,16711843924),(1394,74354472222288771794862100),(1396,136904768676053),(1398,9224480056518695886995),(1399,62870046267194771252543621),(1404,382841706011574301),(1408,122060220833945),(1409,53332488675393),(1416,69825498677313),(1431,7822122132367738052740),(1432,139650863194285),(1433,117657945956485),(1440,118761685827731),(1441,468429892288282644),(1442,1117010915222388856),(1445,135253286338695),(1451,69823350833177),(1457,75566940623003356736667826),(1461,127006345150639),(1466,702645111263600673),(1471,9335151509363181977757),(1481,1144019871287713966),(1491,15101067328),(1493,135251876954175),(1495,47833118220313),(1505,138553766617157),(1508,1099008066954502308),(1510,69823350931488),(1511,292763116058705949),(1512,127006345150630),(1513,83021651435585),(1514,69823350874141),(1516,391835709717291015),(1518,1144039658134085701),(1519,554003234286264358),(1535,32039670540121858879045636),(1536,454914145603788825),(1538,382843355748802580),(1539,184665178854596613),(1545,572010485097168925),(1546,572010485097603104),(1553,32038784983802034472189980),(1554,207993875794555023565875363844),(1555,108313439338637),(1563,122608030015634),(1564,14647097636780345917465),(1571,69825296998447),(1573,16913014910),(1574,81915763957768),(1575,127558852821167),(1577,1013398437112283152),(1578,1032256),(1579,4021795574921199894572),(1580,207993875794555024665588318212),(1585,3984965149810598518789),(1588,468396903785209861),(1589,22542136057876),(1594,1107991623152009366),(1595,138552894742660),(1602,382828510462550021),(1603,572010484829126721),(1612,69825297129531),(1615,8264848494286016135264),(1624,54432000286740),(1625,468400752277356569),(1626,3837386693622905561120),(1641,14362878038),(1643,17114792056),(1647,136352394887288),(1655,122408425186410819356295234),(1657,572010484694515741),(1672,130307430326404),(1674,6510207008),(1677,468430992672694351),(1682,6510329873),(1684,436900846606229533),(1685,11140587543),(1692,609136020865042665328319053961),(1704,454910295165706260),(1711,53332153073729),(1714,9076770979996407218326),(1715,9076653866057747701847),(1716,14905446628856040898589),(1721,468429893161099300),(1726,69826371084375),(1728,468410098126192657),(1729,139652338819167),(1732,1031449123063652486),(1733,1031444175731146949),(1743,436884902144081945),(1749,572013783833829441),(1755,69824827367449),(1757,9335178530960543547549),(1759,9076770979996205965462),(1764,292768063391268881),(1772,53332622811168),(1788,1013431976379072665),(1790,436884902144081949),(1799,972895727280791687),(1801,69825297096763),(1819,1144037465621504206),(1830,572014334193705047),(1831,314473645979544013250186715180),(1833,851250155071479837),(1834,53331481591837),(1835,138548129570897),(1836,571992889958408224),(1839,31435797845041965414162437),(1840,1008926177124515936),(1843,122060287959187),(1847,8744747577974843482260),(1848,67103352950413652806238343),(1875,972895727750684808),(1881,572013783833829438),(1897,572010485164728400),(1899,454896551270432809),(1901,105011884073051),(1902,14905541226988472623148),(1907,69825901322327),(1908,3837377666631099293704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755682 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2017c37d1445 0x34017804f040a 0x26432482410ce6 0xbe62a800d80fe) (w 0x13c51f82df04bd 0x1fc04c84670c92 0x126a027c0db01d6 0x119c017804f06fa)) (q (w 0x26400680a901d6 0x32cc1728c54805f 0xa4006802f040a 0x9404c80370c92) (w 0x9ac0e784ac801b 0x16e423787ed016a 0x25c24381e91dce 0x192407e849308ce))) (q (q (w 0x10404c842f015e 0x94006809908ce 0xd7c3f0400d806e 0x9672a8c1319de) (w 0x217443183ff10a9 0x7340124029801a 0xbe00283e6804b 0x3404f886d10ca)) (q (w 0x343ae885f0132 0xa401bc00d10d6 0x21aa014c00d10ba 0xa6006802904f2) (w 0x2172020c00d0881 0xde020800d006e 0x1c3c09f831d18e9 0x13e4fb862c8083)))) (q (q (q (w 0xde01b80810525 0x3404c80290c92 0x1be2bb86ac8053 0xda03ac5a107a9) (w 0x26400680290caa 0xa61218942801b 0x1a4180809f06c9 0x1ee0dc841a806f)) (q (w 0x2562045c91f07cd 0x1b406440a98562 0x14140158242815f 0x226a05ac58d0602) (w 0x192c34a8237077e 0xde01b8072818b 0x1a5411b8bdf0e65 0x223c04f887e8193))) (q (q (w 0x34603689508197 0xb3a06dc13f03e9 0x3e400640e785d2 0x28ba032c06501ce) (w 0x3407f8771011a 0x994085823281d7 0xf342f982cb02ce 0xd4c598831b063a)) (q (w 0x9b2076c00d069a 0x3be032800d17a6 0x264015805b122d 0x125207cc00d0e0a) (w 0x1204123826d028e 0x1c4407780f9135a 0x264032800d0a32 0x4d42f981f881df))))) (q (q (q (q (w 0x91c1e1826d007e 0x3bc07cc481001a 0x3be04c80650a0a 0x340b582f702dd) (w 0x19428c827e81fb 0xba077c09901de 0x44e00680ff828a 0x1b240b641198ce6)) (q (w 0x13cc07c411f827a 0x1aac081811e81f3 0x46407c411f8a7e 0x3ca093c61f01de) (w 0x340ed81e50b76 0x4b62dc84a481e7 0x3e630f80ef01f2 0x1dc208fc11f1211))) (q (q (w 0x12041368495011a 0x3409380f9023e 0xf9c154408d848e 0x2a844b040f98ce6) (w 0x264046806d12a2 0x3e40468522823f 0x340a28005023e 0x3e6046861f01de)) (q (w 0x187c077812d023d 0x340ed80ea823f 0x25046c1854b0582 0x177c38880f9023e) (w 0x234036861f01de 0x3bc04680270132 0x1dfa046c0990c3e 0x95c6ec89ab0b6e)))) (q (q (q (w 0x142dd8b030382 0x10bc339800d028a 0x3bc3a882ce81df 0x244413f8917132e) (w 0x3be04c802b011a 0x3bc04c802b1895 0x9fc09080ef841e 0xac48b8099011a)) (q (w 0x393416740f98132 0x9fc48880f900b6 0x264046800d0056 0x2564089405b81de) (w 0x39c02d80ef01f3 0x16c4af845f00b6 0x1c441aa895080b7 0x264046805b008a))) (q (q (w 0x47e3248e4c81df 0x23413f812101dd 0x26402d85230552 0x4c408f8028824f) (w 0x3bc09383cf04fe 0xa604c808d00b6 0x11401480f912c1 0x39c04c808d00b6)) (q (w 0x1d7c15440298052 0xa602d80290a46 0x7bc179860f0109 0x143408783cd0846) (w 0x19ac368831b1046 0x9145a58e370722 0x359432d8dbf02ca 0x3f44e181751602)))))) (q (q (q (q (q (w 0x177c013853f09ce 0x1c3c04c809f011a 0x116014800d027a 0x9943358b31064d) (w 0xb7402dc2450ca6 0x5b451c810b193e 0x6b40b28a1103ba 0x23404f851901d6)) (q (w 0x3409e870f0132 0x3b2042c0450052 0x327c122866b08f2 0x1c3c04c809f0542) (w 0x3b6014800d027a 0x26404f800f00b5 0xa4006813d0e1e 0xd4411f83cc80b7))) (q (q (w 0xc74277881701aa 0x186c4b140d58e1e 0x1642077c13704ca 0xca40af40f988f2) (w 0x258c2fd8d730f42 0x8c077823501f2 0xb7402d80d51056 0x6b40b08a3907ba)) (q (w 0x194339813d01da 0xeec29f89430a32 0x11400685411216 0x264014809f010a) (w 0x17cc0b180d48047 0x3409e8099013e 0x8e04280230052 0x234a02dc7951215)))) (q (q (q (w 0x20bc0de83dd0eba 0x4f416c83bb17aa 0x16c5d3800d0052 0x16c2a080450046) (w 0x114014800d0046 0x6b406b8ae48047 0x4f43878ea702da 0x3aa042c029001a)) (q (w 0x11405e854103ba 0xa428c800d0132 0x254429f808481ab 0xc3418e8af90be6) (w 0x264014809f001a 0x150416c4085870a 0x37f40e480bd1092 0x2141a883b107ba))) (q (q (w 0x1cc06a80cb070a 0x26404f85190046 0xa4006813d0e1e 0x11432480648047) (w 0x8c01485190132 0x18dc1f58ea68047 0x8c014800d011a 0x17cc25a8548808b)) (q (w 0x3404680451c1e 0x1d7c01140458052 0x14fc2a0802712da 0x2640148045001a) (w 0x43c33384448047 0x35c6ec82a2804f 0x9c3e180e510ee 0x177471b81ab0aaa))))) (q (q (q (q (w 0x340a280051046 0x32413185af0046 0x27c331890f001e 0x36fc04c80230ce6) (w 0x16bc387813d09ce 0x9e08c800d1602 0x38dc28886f3122d 0x46401386ab0206)) (q (w 0x27c2738b011b7e 0x264006813d0e1e 0xc1f38906804f 0x340a28005004e) (w 0x6a013c0990ce6 0x1862014c1cb093e 0x15b441f81f303b2 0x3409e83bb00b6))) (q (q (w 0x9e013890b0046 0x11601182df05cd 0x11741488d1b12c9 0x149c034405b885a) (w 0x26428c800d09ce 0x26404f896f04e2 0x1444379806880cb 0x139c5808dbf1c6e)) (q (w 0x3409e870f0a32 0xdb2042c099013e 0xe140428951043a 0x25bc28c80650196) (w 0x26ca042c099013e 0x40c02383dd076e 0x340118145000a 0x2361c280d70ce6)))) (q (q (q (w 0x2344a8821d0ce9 0x35c03280cb070a 0x25bc28c81c1010a 0x9c0398099013e) (w 0x112a013c0990a32 0x241c28c867301fe 0x34013853f0006 0x95402740038132)) (q (w 0x1dd45008cb10412 0x1a0c4b280b30af2 0x1ebc1bd896d007a 0x1472c8bcd1472) (w 0x20fc0ec8673028a 0x146422583bb0ada 0x258c33c8225001a 0x13e01189431aa2))) (q (q (w 0x20fc0ec86830165 0x242c00683bb0ada 0x250c6a8896312da 0xb1410940658046) (w 0x127c5ff873513ba 0x5420486bd09ba 0x165427f84fb0186 0x25b403285790b4e)) (q (w 0x514002837b07ae 0x8941dd8943001a 0x264011890b0cf2 0x2afc20483ae80cb) (w 0x1141968c050f6a 0x89433c804f00ca 0x8c3398145000a 0xc48583bb1286))))))) (q (q (q (q (q (q (w 0x34013853f0896 0xf44b1404f8a32 0x5e412e89650096 0x1de4194896d00e2) (w 0x51400285f5179a 0x15b441f81d90ce6 0x8c28c844b0776 0x3dc071800d0132)) (q (w 0x29427c404b9286 0xebc35e84390ffa 0x1ce439a85cf0b8e 0x294c3bd82c50fbe) (w 0x96c1308a3f00e2 0xe0c1be83d70652 0x19cc0068145000a 0x3dc07183bb0046))) (q (q (w 0x21603886a880cb 0xc3c38c819b1931 0x1024266408d8776 0x8e4042845d0d26) (w 0x19b43f780710866 0x259404687af0f56 0xe944b68963007a 0x19402283db05ca)) (q (w 0x76402780f70096 0x141dd856d107e 0x8c2258673028a 0xc4a185191216) (w 0xf600680270a7e 0x258c4ee807100b5 0x10244d982030afe 0xc3c33c892d12da)))) (q (q (q (w 0x11419886750d86 0xe1457c80f50f8a 0x8c0068145000a 0x1c8c12583cc8097) (w 0x5fc397835306a2 0x25b43788683009f 0x16e0118d5112c6 0x15e42d385950051)) (q (w 0x327c4b6805b008e 0x12c44080d7001a 0x11448240299216 0x19e40068145000a) (w 0xdec01440458046 0x35c64f8047008a 0x250c0258881007a 0x14fc22580031216))) (q (q (w 0x1c3c09e8673004e 0x26404f8519001a 0x17dc2d480148007 0x9e00681dd0a82) (w 0xa3424e86cf06b5 0x30dc00d8535050e 0x5c1fa8e7100ba 0x65c0ca80270122)) (q (w 0x15200bc59f0062 0x68c0d08df9084e 0xf6c39b82550b5e 0x163a014c3bb179a) (w 0xfa4116802706e6 0x8c1dd856d108e 0x4f40b4870f095e 0xdec00681dd0a82))))) (q (q (q (q (w 0x12bc011837b002e 0x150409e81690e1e 0x3200bc00d03ba 0x19cc02283310052) (w 0x9e011832d0d7e 0x8b41b9858f0139 0x2a4c423825307d2 0x4f40b4870f095e)) (q (w 0x5c00681dd0a82 0xc3ae80230006 0xa628c8092802f 0x5e00b80030132) (w 0xc0ee85410c31 0x5e00680170216 0xc600b8bd51119 0x8ac31986310d19))) (q (q (w 0x5414383571106 0x34e40bb83711022 0x13bc49784270ba6 0x7d45a08e67063a) (w 0x21f403580890106 0x8c04c88bb02d2 0x150409e870f095e 0x34440d3403d801a)) (q (w 0x213c00d8a2d0492 0x1c3c257800f07ea 0x3e0068541027a 0x13bc2e98d890dcd) (w 0x1c3c5a08e67063a 0x55c25e8df88037 0x48c01c8aef059a 0x354444186f10036)))) (q (q (q (w 0x1b74007810310fa 0x4f438784af04a6 0x20bc01e80d70a82 0x341dd856d18a6) (w 0x1a32007c02317aa 0x5459888830456 0xd4446086331aa2 0x13bc40b887d0ba6)) (q (w 0x2d047338251063a 0xcc04181f50206 0x12bc04c809f0046 0x342a0813d0e1e) (w 0x964013401b81ae 0x6c007837b07b6 0x314c417803d01ae 0x8c5ea83bb0ada))) (q (q (w 0xc00680170062 0xc04c85190126 0x245c3ae8002801f 0x2640118655001e) (w 0x1f0c444816c8007 0x36fc4118e370206 0x14fc2738b010276 0x2e2007c13d0e1e)) (q (w 0x342ef800f0ebe 0x3e0018099013e 0x3c4b6875f0005 0x8c32a80030ed2) (w 0xaf407d40038132 0xcc436283110822 0x5141058ed7117e 0x39a007c023001a)))))) (q (q (q (q (q (w 0x46422f40178006 0x78400182cf12be 0x5a00dc00312be 0x265a00bc01b0bbe) (w 0xb3c4c5801b8226 0x26400b802b0006 0x109c2a7827e804f 0xe2c27089ab1332)) (q (w 0x357c2dd84c9098a 0x340a280051606 0x26400b80810006 0x5c015898b004e) (w 0x9e00182cf0132 0xb3a018c0e10045 0x18fa00dc0030036 0x1b84351827f049e))) (q (q (w 0x26c00a8999084e 0x155427089ab0846 0x4bc4f18197032a 0x16ec0e08d150af2) (w 0x7540a280051606 0x6c38481d9021e 0x211c040800f06f6 0xb3c01389790062)) (q (w 0x262c00182a7001a 0x5604c80170056 0x10bc37b8bc904fd 0x80c105845b12f2) (w 0x2847378d8100fa 0xf3c0118003108e 0x26400b802b021e 0x1234203859b03ba)))) (q (q (q (w 0x11146c5401b801a 0x1b0472740278dee 0x299451a83830d76 0xeb401389790892) (w 0x440f587510b5e 0x1514203801b09ae 0x8c00a848d0b36 0xa9c08780170056)) (q (w 0x4600680990006 0xd142b584eb06e9 0xb241f980bf0322 0x313c69288470616) (w 0x195c2ff89c7049a 0x16e408f827f0e1a 0x245c0798c550ea6 0x5c008802b0006))) (q (q (w 0x1bdc006810f0132 0xfca00ac003059e 0xdec769838b1db6 0x315420583d90692) (w 0x3cc4a5807d001e 0x245c42389791cae 0x2040068145000a 0x8c04c80170cfa)) (q (w 0x26400b80110056 0x9e01589168037 0xc60088099002e 0xe3400082970099) (w 0x47c1bd8e1307e6 0x3154185800f0b72 0xac011808112f2 0x440ec8099002e))))) (q (q (q (q (w 0xb3c018800d0036 0x262007c0150006 0x3e0078003054e 0x3c0068171122d) (w 0x26400b802b0022 0x3c3b48876802b 0x1622007c0150022 0xc3c3bd8ed7082e)) (q (w 0x27743ea80f101be 0xb7c23787e50d66 0x2f3c72a80b10b6e 0x641c281cd1316) (w 0x8c0408145000a 0xc167800f0056 0x4604c8017001a 0xc16785bb002d))) (q (q (w 0x6d40008360802b 0x8c0068145000a 0x5462a811f002e 0x4400b82cf001e) (w 0x604c80030152 0x3c3a88bd50759 0x12b404c80170002 0x1da448c40018002)) (q (w 0x141f382ce801f 0x2544001800d028a 0x204000894900da 0x15a2006c099002e) (w 0x254400184250242 0x204000894f00da 0x342ef8099002e 0x253c3af83a6801b)))) (q (q (q (w 0x204000800d0006 0x8c32a80170132 0x4f43df40018132 0x45404f870f0007) (w 0x1c0410d400d8002 0x1c7c27640118002 0x19dc03a800d0022 0x4cc29f84e709ea)) (q (w 0xac030400d8002 0x46000800d0266 0x5600083a91b75 0x21cc0fe8e531115) (w 0x265200bc0010eae 0x5c08a875710de 0x16641d040178002 0x400b82cf0a8a))) (q (q (w 0x5c3ab8914802f 0x182c099800d0022 0x33c0ff400d8002 0x17fc066857702aa) (w 0x4600086f50e16 0x262c00bc93907cd 0x2ec13f401980d2 0x34435898b015a)) (q (w 0x6600080190a32 0x4648886550021 0x301c63580d9011d 0x260c05183ab06fe) (w 0xeec5ab8bcd00be 0x71400880ad0e1e 0x257c034869b111a 0x262c49c886b09e6)))))))) (q (q (q (q (q (q (q (w 0x644b683cf001a 0x91469540118002 0x35c23e83dd029a 0x841e0822906f6) (w 0x66000800d10d6 0x10bc0a8802d0291 0x6403f809718d6 0x2b4010827f1222)) (q (w 0x13cc30180110a32 0x449c800d10d6 0x9a42d88c768023 0x245c4af870f062a) (w 0xb4200cc0010022 0x6400889170a32 0xc8411440118002 0xac006885d0eaa))) (q (q (w 0xd0200cc0010022 0x6e000872f0a16 0xcd400083930edd 0x1b6c371841f0036) (w 0x11e450985e70daa 0x411086f50d06 0x16c408481f48037 0x418a87550452)) (q (w 0x6e00d80108047 0xea43c486e50681 0x532016c0010236 0x8411f83dd1a56) (w 0x1fdc1bd833501ae 0x6c3cd83c10452 0x4427982210032 0xccc14840198002)))) (q (q (q (w 0x4341870b00de 0x219401783d28037 0x34008809f10da 0xc6008800d11c2) (w 0x2c46b48edd1b3d 0x74c72c8467004a 0xce0298018804b 0x309422c862718d1)) (q (w 0xe6000817b0752 0xe443b8c070f79 0x4ac2b9840706ba 0x2b642bc80d70182) (w 0x6ec2e088fb18d6 0x195423384f30dea 0x1e4341890f0002 0xc43af86730066))) (q (q (w 0x32a019c0110032 0xd041bd83a900ce 0xc540108c6b01ae 0x1d7c019803f00e6) (w 0x4401584f30ce6 0x640188467013e 0x2a3c14e40338002 0x1a9c101860f10ce)) (q (w 0xd6c1a084071b16 0x16941d4815916fe 0x31c34186550dea 0xed404740398002) (w 0xe44408c070162 0x31ac0a880d70182 0x119c03f84f30042 0x1e44b2809f12de))))) (q (q (q (q (w 0xc8c00083150eba 0x1e44b78965018a 0xc401986730eba 0xc6008809f0032) (w 0x52019c0010ae1 0x35c01cc5a50446 0x74c0128c6b10fe 0x1d7c3fb40258056)) (q (w 0xac42e8019004a 0x4427986830152 0x3438880310aa2 0xac01881e10bbe) (w 0xac018818d0022 0x61c1e840118022 0x1c043a183150d6e 0x400889930a7a))) (q (q (w 0x4400684968033 0xc0c35c40258032 0x170443d823b0986 0x1c8c492835b0d4e) (w 0x62c1a084190c1e 0xea40ac801516fe 0x74c37a85a50236 0x26543418025122a)) (q (w 0x4418a80190e8a 0x52c10b40158002 0x17041dd812b0bda 0x301c0a98ad903a6) (w 0x26544c080151116 0x261c00c87450036 0x74c011807f126a 0x1e040088025122a)))) (q (q (q (w 0x643ab80190022 0x6400882ea802b 0x7c49b4015802a 0xcd41cb810905ea) (w 0xf0411484790b62 0x264c0008221062a 0x46c01c40198022 0x4a41b0401b8002)) (q (w 0x74c49a89870b72 0x6c4458859003f 0x21a42ef85510d06 0x264c00a895d001a) (w 0x1e0400c8011122a 0x264c17580111326 0x91423e40118022 0xc541e0822907be))) (q (q (w 0x423182210e06 0x5447f8a710022 0x44006886b0eb2 0x343ab8010801b) (w 0x4030885c801b 0xc64084833e8023 0x45400140158002 0x1532001c0010e1e)) (q (w 0x91413381f90732 0x6740e5401988f2 0x406b81110202 0x9609888fe8047) (w 0xcfa018c0010675 0x41a140398002 0x116000833c807b 0x46a025c0010671)))))) (q (q (q (q (q (w 0x4080404d8002 0x156000810880a7 0x47202dc0010221 0x44e7405d8002) (w 0x19600086ec80c3 0x1bd2033c0010ddd 0x418a406f8002 0x1d6000839e80e3)) (q (w 0x1be203cc00113a5 0x437d407d8002 0x21600086fe8107 0xc92044c0010e25) (w 0x438d408d8002 0x2460008724811f 0x1e1a049c0010669 0x41f240978002))) (q (q (w 0x26e00085088133 0x1e5a04ec0010f15 0x43cd40a18002 0x29600087b68147) (w 0x308a054c0010f59 0x462c40b18002 0x2e6000864c8167 0x1a1205dc0010695)) (q (w 0x43f340bf8002 0x30e00087e88183 0x20b2062c0010fe9 0x442940c78002) (w 0x33600088568193 0x21ca067c00106c5 0x448940d58002 0x37e000889681b3)))) (q (q (q (w 0xd9a070c0010511 0x444c40e38002 0x3ae00087c881cf 0x233a076c0011171) (w 0x41d140ef8002 0x3ce000879881e3 0x236a031c00100c5 0x410040f58002)) (q (w 0x3e6000841c81ef 0xdaa056c0010159 0x429040fb8002 0x3fe000831681fb) (w 0xe52080c00105a1 0x423e41038002 0x42e00088ac8213 0x11aa082c0010209))) (q (q (w 0x4003410f8002 0x436000810c800f 0x45a088c0010739 0x442141138002) (w 0x45e0008220822b 0x9a208cc0010c15 0x4403411b8002 0x48e000821e823b)) (q (w 0x862010c0010041 0x407441278002 0x4a6000868081d3 0x8a2096c0010781) (w 0x40fe41338002 0x4de00086ae826b 0xab209dc00105f9 0x43aa41478002))))) (q (q (q (q (w 0x52e000839a8293 0x8420aac0010d6d 0x411341578002 0x4e000801282b3) (w 0x1cda000c001053d 0x7d20afc7170aae 0x1d644c941138226 0x148c012863a82c3)) (q (w 0x346068894c82c7 0x25820b2c0bd12d5 0x21b20b3c95d00da 0x24520b4c86900da) (w 0x64087407380e6 0x4b408b800d10b6 0x11e41ef40198266 0x6409880110e1e))) (q (q (w 0x1c407f8093047e 0xf7a00cc12d022e 0x5ae23c8093047e 0x1c40a681250ac1) (w 0x4cc06b812d06f6 0x6438781338042 0x284c36a813282db 0x640b6852308f2)) (q (w 0x99a00cc117001a 0x11e4183808d047e 0x4b408b800d120e 0x5ac48b41338032) (w 0x4b408b80710296 0x28c484412d8032 0x4c4096870f0a46 0x4cc00c8117001a)))) (q (q (q (w 0x19cc1f389428033 0x343a289511236 0x45e006894f0eba 0x9742bc80770a8d) (w 0x8d46b48047009e 0x22040fa80d70406 0x1a0c022808301f6 0x32406a87710276)) (q (w 0xf9c5e6885f06f6 0x1c3c1e7807100de 0x1cc472c85190ce6 0x1400c8021022e) (w 0x11e07f80190c96 0x1402383e712c9 0x25b2023c0ad0ce6 0x34a40584017802e))) (q (q (w 0xd72027c5c10356 0x29c26084270812 0x642428e6109a2 0x259434987e480ef) (w 0x2dfc0ac829500ee 0x220434885af0b8e 0xd641bf85b31932 0x20fc61c807b0d06)) (q (w 0xb9400b804f1246 0x2d5c2b6837b05ba 0x19cc03783bb179a 0x8408b80ad1cb2) (w 0x222a00bc0470032 0x45c01080d519e6 0x6ac03d404792d6 0x6449a8b5705ca))))))) (q (q (q (q (q (q (w 0x11c434896b0ce6 0x5e00b81171326 0x3e42f884c50045 0x33406487710b06) (w 0x841e7806f02d2 0x14640b286730e1e 0x75c08b800d00da 0x45c3398069020e)) (q (w 0xbec28c801702ca 0x1ff41ae4017802e 0x36434985c70c4e 0x1ec3ce85b31932) (w 0xeec095805f0ef2 0x321432586730c06 0x31ac06e807f02a2 0x260c08b80190042))) (q (q (w 0x1d74056893901fe 0x8e00b827b002e 0xbec0118029002d 0x13440d840178046) (w 0x1d5c07f4023816e 0x112023c0170053 0x1d64511837b0bfa 0x1c403787571552)) (q (w 0x5e00c8047002e 0x4c44a483e701a1 0xb3c0088005001a 0x4c456f4047802e) (w 0x5c008800d008e 0xb4c09080d0808f 0x2b400685230262 0x11c3b180170022)))) (q (q (q (w 0x247c3ae87a8808f 0x3429186731b6e 0x250203bc047002e 0x2bc0b140a79b6e) (w 0x2ebc0b340b78a46 0x11c00b800d00ee 0x9408b40478032 0x21a200bc047002e)) (q (w 0x6405688630fc6 0x241c08c885a804b 0x2b3a023c017001a 0x170408680e301ca) (w 0x324453890b01f2 0x11c00b806f0232 0x2e9a03bc0170882 0x2152064c0170232))) (q (q (w 0x5c03b80c90ed2 0xe9a008c0110e1e 0x46448789150c96 0x2b40068519004a) (w 0x9602380170032 0x34039811902d1 0x940088025002e 0x21f406b88a28023)) (q (w 0x5040fa80c5012e 0x1c020870f007a 0x34483894101ee 0x4400b801900e2) (w 0x24243af8522804b 0xf600b800d0e1e 0x21dc3f2869304ed 0x2b3c6ec85791872))))) (q (q (q (q (w 0x23ec0dd8c150d06 0x240c48589170b82 0x11e00c801700de 0x53c0fa80d7012d) (w 0x46c03f81250282 0x6403880070082 0x2b4023890e80df 0x1d344a94047802e)) (q (w 0x3401e804700de 0x9601280110ce6 0x1c3c00b806f174d 0x44012801711fa) (w 0x345388942804b 0x6600c8aa50032 0x3400c81631299 0x6601285190022))) (q (q (w 0x146400c87691359 0x6600b800d004a 0x31466f89c90195 0x46c092814103ea) (w 0x1cc38780070082 0x4400b807102ce 0x4c4006801901a2 0x1e006801901a2)) (q (w 0x1c3b280170976 0x3cc05f81f4800f 0x30c288400d80ce 0x2e454181490af2) (w 0x139c11e80050012 0x16003802100ce 0x19cc002891b07cd 0x15402e81f4800b)))) (q (q (q (w 0x17409180388013 0x15407c401180ce 0x5240088b4503ea 0x19c00188690172) (w 0x1c43878005129a 0x19cc04580070e62 0x15409f80f8800b 0x1c40a4801103ea)) (q (w 0x315a00bc70f00ce 0x12a4433848b0b8e 0x17242088c631c26 0x4ac28e80b30162) (w 0x396463586731446 0x1fc774802102a2 0x217c00b80198c9e 0x25ac4a989230006))) (q (q (w 0x1cc400289631286 0x2e442a4005800e 0x24240018017004b 0x1cc400289071216) (w 0x49c14a4003800e 0x14c060804b06e2 0x8ba002c13703ea 0x24c02d80831662)) (q (w 0x1c3c000812901f2 0x13a01ec00700ca 0x28ec5118c470536 0xc339802f0b82) (w 0x1404980fe805f 0x217c09480010292 0xb840fa40478e1e 0x7641bb8103066e)))))) (q (q (q (q (q (w 0x4a4000813d021a 0xf407f404f8e1e 0x217c09e8047007b 0x326462380b0808f) (w 0x2140fa40538536 0x5244b6805581da 0x1e8422680e880b7 0x8d412387d112ca)) (q (w 0x5340a9812501f6 0x8402d888111ba 0x1c0a2892312c6 0xeec02f807a80b7) (w 0x84491805f9932 0x22c2037c731008e 0x173c2e387e51342 0x19cc03780739872))) (q (q (w 0x16c32a892312c6 0x1cc401780470042 0x382017c0070006 0x18f443b404782f6) (w 0x15448b4047808e 0x231443b405b8292 0x242c02380b900b6 0xbe0038003005e)) (q (w 0x40a48b930009 0x1638788690252 0x1409e87310079 0x264a002c73110d2) (w 0x222a01ec14900aa 0x1405c803d118a 0x1c001802f12d6 0x247c4ac87a88007)))) (q (q (q (w 0x12a001c0031212 0x52c00640058246 0x36038870f0292 0x160fa805d0009) (w 0x2cba006c00d0005 0x51c05f8c7500aa 0x1c438781490142 0x253c017c0750232)) (q (w 0x36001800d013a 0x49c091804103e9 0x3cc002403d8292 0x106021822e800b) (w 0x11e08c80b90a25 0x156003800d0006 0x54406b812501cd 0x22040d7807f1146))) (q (q (w 0x217c03380330e1e 0x1cc400680551286 0x3fa006c0030232 0x44a019c03d0146) (w 0xf40258055820a 0x23ea02dc1110292 0xcc279805b07de 0xcc032802e8067)) (q (w 0xbe001800d09e6 0xbc01e80a312d9 0x1c023402f8006 0x80c06b8b428067) (w 0x19444b680a30142 0x34017803312c6 0xa006c0070006 0x364c9800d19a6))))) (q (q (q (q (w 0xe006875f0005 0x224073812301b5 0x1c04030814900aa 0xc47f87310006) (w 0xbe1f78b10801b 0x241c42a8c0110ed 0x6241f7802f121a 0x34001866915d2)) (q (w 0x1d6400188ff000e 0x3600187570006 0x3600687650005 0x1c4017c15507a1) (w 0x294019c53d0e02 0x11e00380030a7a 0x1cc4086813d01cd 0x16e001870100c2))) (q (q (w 0x3400180b91489 0xa202ec00700b6 0x33cc4254061828a 0x1c05c8b7510b6) (w 0x3402e8061004a 0x1d9400380470006 0x61c01740258006 0xbe380853d00e2)) (q (w 0x1fc4b68c4d00f9 0x3402d885f0042 0xa023c0251216 0x2374635405b80c2) (w 0xa0c0c380331286 0x242c023805b10be 0x1d940018025001a 0xe00188ff0006)))) (q (q (q (w 0xd4c01c8123070d 0x474123870d021e 0xac038811f04fe 0x194098851909fa) (w 0x36ac4c0400d81fe 0x4d409c809301d6 0x2454434894d02ae 0x16e407f8131001a)) (q (w 0xac16b400d8006 0x940538906804b 0x15a012c1310a32 0x7d4613823b0612) (w 0x28642a880a501de 0x18ec008810b028a 0x1c0a380710a32 0x91404980048067))) (q (q (w 0x15e40194047847e 0x7b46438adb0986 0x24540e981450b72 0x146431d80470216) (w 0xc48a8bd30006 0xc00680251326 0x359c1d88eb2801b 0x25e44c180710e06)) (q (w 0x1d5c00380950b72 0x102006c00d0006 0x6c016850f0d16 0x359a00dc0070b4a) (w 0x3d436b802305aa 0x1cb417c807101e2 0x24c4bb8a67108a 0x8e003802b026a))))))))) (q (q (q (q (q (q (w 0x2dac0ad867b190d 0xa3c011898101d6 0x8bc021803b006a 0x4d407e80910126) (w 0x21a403c80710042 0x16e407f802b122a 0xc098809d001a 0x81c0544023800e)) (q (w 0x35f40fd851f0c4e 0x17ec2dc84e1142e 0x4bc33787e4804b 0xb60e98dd90262) (w 0x12441a8e5f0ee5 0xb438b8d7d004a 0x326413e800b1bb2 0x194472c8bd909c6))) (q (q (w 0x264c4bc898b1272 0x2e00381d30b72 0x222c02685510035 0x1464005802b003e) (w 0x2452005c003028a 0x8c005801b804e 0x241a005c00d0006 0xc098800b010e)) (q (w 0x7e048822e8017 0xc53880290015 0x4044c9400b801a 0x2c28c875f001b) (w 0x2e00587650006 0x1c4bb84d912f1 0xc00587048047 0x25e4005c75d0007)))) (q (q (q (w 0x1d8c0014025800e 0xa61f681f4804f 0x17a005c00b01fd 0x12a016c1b900e6) (w 0x15454a82750ac6 0x264446805302be 0x5c4a78bc301d2 0xeec1e789390292)) (q (w 0x94511837b16ae 0x91c5b14033800e 0x13bc09f8817019e 0x5240a380bf03ea) (w 0x1c03280710e1e 0x288c1bd8033006b 0xee11f80928067 0xce00586730065))) (q (q (w 0x19cc233802d0031 0x193c01980250016 0x12b40014019804a 0xba400140198032) (w 0xb7439040198032 0x840a883e100d6 0xd3c1d88353024a 0x96038870d048e)) (q (w 0xc2ef875d02c1 0xb66db80198032 0x90c05a800d0035 0xb428285190bbe) (w 0x3600580190006 0x5843b08db71229 0x2c00680030bbe 0x7c01c40038032))))) (q (q (q (q (w 0x9c001400b800e 0x160a580048007 0xc42e809f10d9 0x25843b880de801b) (w 0x1c400b80470022 0xec25b40198006 0x6406880b7006a 0xc07f8071001a)) (q (w 0x146401580ae801b 0x3600180ff001a 0x660fa809b15d9 0xd3a00dc3cf0019) (w 0x51c0238709127e 0xc038806912c2 0x3e41228108803f 0x1c24033807106a6))) (q (q (w 0x131a013c003132e 0x18241ee83e3091e 0x114101837b112a 0x4940a680d70072) (w 0x32d400f802b004e 0x8401185fb0c86 0xf3c00b80670036 0xf2c1a3401780e2)) (q (w 0x6200dc70900e2 0x6638480670012 0x24c1ee823f1755 0x84038803506f6) (w 0x2044b089970e1e 0x5c068806d0f06 0x5e00380030c3e 0x24fc093801d0105)))) (q (q (q (w 0x9141a9834f00b2 0x19c00880bb0032 0x6600d870900e2 0x59c4c980930069) (w 0x5c4ca80190036 0xc1e7861f0c02 0x640688131000e 0x187c3008017132a)) (q (w 0x5e0038003079e 0x18044c2801900d9 0x3401280070006 0x72006c3cf002e) (w 0x5401881f500b2 0x260200dc07100ce 0x5c00689950026 0xc553800d8006))) (q (q (w 0x1712006c00d0e96 0x23412282f1078a 0x44041801503ea 0x2464068803f00ce) (w 0x4e0018071001a 0xf400ac0a3132d 0x2654327808102ba 0x4c006891912f6)) (q (w 0x6a009c0070006 0x2f441a9846d024e 0x44384800d048e 0x18c002401180e2) (w 0x1c2400886010032 0xc003801301a2 0x13cc03680aa800b 0x160068013000a)))))) (q (q (q (q (q (w 0x36001800d153a 0x1600687650009 0x21b44a8803f01f9 0x2ebc05c400d8006) (w 0xc07e886d0023 0x2462009c007000a 0xfc4b78013002a 0x1d1407f40138006)) (q (w 0x2ebc05e40158026 0x2e200bc003000a 0x1c00a8017041a 0x440024017800a) (w 0x1d2c4b54011800e 0x4c00a80170022 0x5e1e38d668023 0xc04f820d02b9))) (q (q (w 0xbc002401982e6 0x50a00dc753122a 0x15440478063014a 0x76003801b122a) (w 0x7e04a89eb121d 0x18c59980090015 0x514033801f011e 0x64a004c00500e2)) (q (w 0x244b1890b002e 0x6400d815d003a 0x1c43848015028a 0xc00380130022) (w 0x2456f80d08013 0x1d4400640098006 0x46448c400b8012 0x100a006c00310da)))) (q (q (q (w 0x1c3c273853b095e 0x494069800700ce 0x1fc0a980d702a2 0x254400180050042) (w 0x1d44001800b0012 0x3c004400b8012 0x243a880030016 0xc05c81648013)) (q (w 0x22005c005000e 0x24c04c400f89e6 0x4a4027821d01fe 0x2f744a588490e1e) (w 0x59c005816510da 0x26544bd86510102 0x14001800f0012 0x31c014400b800e))) (q (q (w 0x372442481e7022a 0x4f400080fb0762 0x24642a080210e1e 0x25ec328808102ce) (w 0x14001800b132a 0x60038009001e 0xde43f8856d0999 0x10c406e80510ee6)) (q (w 0x26844088ee902a2 0x22c403f840d18d6 0x40b48021190a 0x2654328800b0bbe) (w 0x263c49e897b1232 0xc0078009000a 0x1b466b4001800e 0x2a9a000c001001e))))) (q (q (w 0x2005c0010006 0xf3c000c00b0e96 0x4608c80008017 0x3c4bd806d12ed) (w 0x5a2009c003000e 0x4008800d0e9e 0x3600780030016 0x194404080b9006d)) (q (w 0x340048013132a 0x2c0038003000a 0x43b280010ea6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h62 h64 h91 h92 h100 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2537⟩,⟨⟨Z162,Z3952,Z162,Z162⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z488,Z4049,Z488,Z488⟩,Z1222,Z2152,(R u121 Z3028 121)⟩,⟨⟨Z687,Z4151,Z687,Z687⟩,Z1506,Z2340,Z3352⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R Z1760 u100 100),Z2600⟩,⟨⟨(R Z296 u69 69),Z3991,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u15 Z731 15),Z1540,Z2372,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,Z1811,Z2647⟩,⟨⟨(R u1 Z408 1),Z4011,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z558 91),Z4114,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1339,Z2256,Z3263⟩,⟨(R u15 Z787 15),(R Z1575 u27 27),(R u15 Z2392 15),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1873 37),Z2682⟩,⟨⟨Z466,Z4029,Z466,Z466⟩,Z1188,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z604,Z4132,Z604,Z604⟩,(R u21 Z1456 21),(R u37 Z2290 37),(R u128 Z3306 128)⟩,⟨Z818,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,Z897,(R u36 Z1723 36),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z178,Z3956,Z178,Z178⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u120 Z2793 120)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,(R u120 Z1227 120),Z2160,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z700,Z4157,Z700,Z700⟩,Z1517,(R Z2353 u62 62),Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z929,(R u36 Z1770 36),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3997,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1105 85),(R u37 Z1969 37),Z2851⟩,⟨⟨Z516,Z4088,Z516,Z516⟩,Z1305,Z2201,Z3155⟩,⟨(R u15 Z743 15),Z1545,Z2376,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,Z972,(R Z1815 u100 100),(R u36 Z2655 36)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u36 Z2022 36),(R u121 Z2930 121)⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,(R u91 Z1386 91),Z2268,(R u128 Z3294 128)⟩,⟨Z791,(R u91 Z1592 91),Z2399,Z3602⟩⟩,⟨⟨⟨Z139,Z3937,Z139,Z139⟩,Z1038,(R u37 Z1879 37),(R u120 Z2691 120)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,Z1196,(R u121 Z2096 121),(R u121 Z2973 121)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z822,(R u128 Z1641 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u36 Z1728 36),Z2586⟩,⟨⟨(R Z190 u100 100),Z3981,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1069 85),(R u37 Z1913 37),Z2806⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R u57 Z1245 57),Z2166,Z3052⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,Z1527,Z2361,Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3898,(R u65 Z62 65),(R u65 Z62 65)⟩,Z933,(R u36 Z1774 36),Z2630⟩,⟨⟨(R Z376 u136 136),Z4001,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u15 Z525 15),Z4093,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2218,Z3211⟩,⟨(R u15 Z779 15),Z1553,Z2383,Z3522⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,(R u36 Z1825 36),Z2662⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1167 85),(R u120 Z2047 120),(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4123,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R u91 Z1390 91) u92 92),(R Z2274 u100 100),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z795,Z1608,Z2409,Z3613⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3942,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z476,Z4040,Z476,Z476⟩,Z1213,Z2112,(R u121 Z2977 121)⟩,⟨⟨(R Z617 u92 92),Z4141,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3319⟩,⟨Z830,(R u128 Z1652 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,Z920,Z1755,Z2591⟩,⟨⟨Z284,Z3987,Z284,Z284⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R Z2829 u56 56)⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,(R u121 Z1271 121),Z2170,(R u57 Z3118 57)⟩,⟨(R u15 Z727 15),Z1536,Z2367,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3904,(R u65 Z66 65),(R u65 Z66 65)⟩,Z946,Z1791,Z2642⟩,⟨⟨Z403,Z4005,Z403,Z403⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u120 Z2908 120)⟩,⟨⟨(R u91 Z546 91),(R Z4099 u62 62),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1335 u92 92),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z783 15),Z1562,Z2388,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3927,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1001,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2675⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u85 Z1171 85),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,Z1447,(R u37 Z2281 37),(R u128 Z3302 128)⟩,⟨Z814,(R (R Z1627 u28 28) u160 160),Z2425,Z3641⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,(R u21 Z1049 21),(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,(R u120 Z1218 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4146 u62 62),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1496,Z2329,Z3325⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2488,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,(R u101 (R u65 Z1703 65) 101),Z2541⟩,⟨⟨Z172,Z3953,Z172,Z172⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2790 120)⟩,⟨⟨Z489,Z4065,Z489,Z489⟩,(R u120 Z1224 120),Z2154,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z690,(R Z4152 u62 62),Z690,Z690⟩,Z1511,Z2342,Z3357⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z925,(R Z1761 u100 100),Z2606⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u120 Z2840 120)⟩,⟨⟨Z510,Z4085,Z510,Z510⟩,Z1293,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u15 Z733 15),Z1542,Z2373,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R Z1812 u100 100),Z2649⟩,⟨⟨(R u1 Z415 1),Z4012,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1141 21),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R Z560 u79 79),Z4115,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1340 u92 92),Z2259,(R u128 Z3291 128)⟩,⟨Z788,(R u91 Z1580 91),Z2394,Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,(R u37 Z1874 37),(R u120 Z2684 120)⟩,⟨⟨Z469,Z4031,Z469,Z469⟩,Z1190,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z606,Z4133,Z606,Z606⟩,(R u21 Z1458 21),(R u37 Z2291 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z819,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R u1 Z15 1),(R u1 Z15 1)⟩,Z898,(R u36 Z1724 36),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z179,Z3958,Z179,Z179⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u120 Z2794 120)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u120 Z1228 120),Z2161,(R u121 Z3039 121)⟩,⟨⟨Z705,(R Z4158 u62 62),Z705,Z705⟩,(R Z1523 u62 62),(R Z2354 u62 62),Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3871,(R u1 Z43 1),(R u1 Z43 1)⟩,Z930,(R u36 Z1771 36),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z2858⟩,⟨⟨(R u15 Z517 15),Z4089,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2202,(R u128 Z3188 128)⟩,⟨(R (R u15 Z748 15) u143 143),Z1546,Z2377,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z979 91),(R u36 Z1819 36),Z2656⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),(R u36 Z2029 36),(R u121 Z2931 121)⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4119,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,(R u91 Z1387 91),(R Z2270 u100 100),(R u128 (R u120 Z3295 120) 128)⟩,⟨Z792,(R u91 Z1597 91),(R u15 Z2400 15),Z3603⟩⟩,⟨⟨⟨Z141,(R Z3938 u62 62),Z141,Z141⟩,(R Z1039 u92 92),(R u37 Z1880 37),(R Z2697 u100 100)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,Z1199,(R u121 Z2100 121),(R u121 Z2974 121)⟩,⟨⟨(R Z614 u92 92),Z4138,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u128 Z3313 128)⟩,⟨Z823,(R u128 Z1642 128),(R (R Z2457 u44 44) u176 176),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1729,Z2588⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,(R u85 Z1073 85),(R u101 Z1932 101),Z2823⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R Z1256 u27 27),Z2167,(R Z3102 u92 92)⟩,⟨⟨Z719,(R Z4165 u62 62),Z719,Z719⟩,Z1529,Z2362,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z934,(R u36 Z1775 36),Z2636⟩,⟨⟨Z400,Z4002,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u15 Z530 15),Z4094,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1319,Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z780 15),(R u15 Z1556 15),Z2385,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u36 Z1831 36),(R u36 Z2663 36)⟩,⟨⟨(R u65 Z447 65),Z4021,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1168 85),Z2052,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4124,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R u91 Z1391 91) u92 92),(R Z2275 u100 100),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z796,Z1609,Z2413,Z3632⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,(R u21 Z1045 21),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z477,Z4041,Z477,Z477⟩,Z1214,Z2117,(R u121 Z2978 121)⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1488 85),(R u101 Z2316 101),Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1653 u92 92),(R u128 Z2473 128),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1756,Z2592⟩,⟨⟨Z287,Z3988,Z287,Z287⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R Z2830 u56 56)⟩,⟨⟨Z504,Z4081,Z504,Z504⟩,(R u121 (R u91 Z1274 91) 121),Z2185,(R u57 Z3124 57)⟩,⟨(R u15 Z728 15),Z1537,Z2368,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z957 u27 27),Z1808,Z2644⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z547,(R Z4100 u62 62),Z547,Z547⟩,(R Z1336 u92 92),Z2250,(R u128 Z3239 128)⟩,⟨(R u15 Z784 15),(R u15 Z1563 15),(R u15 Z2389 15),Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2677⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,Z1180,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z598,Z4128,Z598,Z598⟩,(R u21 Z1449 21),(R u37 Z2284 37),(R u128 Z3303 128)⟩,⟨Z815,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3644⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3948,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1500,Z2330,Z3327⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z173,Z3954,Z173,Z173⟩,(R u85 Z1061 85),Z1905,(R u120 Z2791 120)⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,Z1225,Z2156,(R u121 Z3036 121)⟩,⟨⟨(R Z695 u142 142),Z4153,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1512,Z2344,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R Z1762 u100 100),Z2610⟩,⟨⟨(R Z323 u5 5),Z3995,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u120 Z2841 120)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z734 15),Z1543,Z2374,Z3501⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,(R u91 Z970 91),(R Z1813 u100 100),(R u36 Z2650 36)⟩,⟨⟨(R u1 Z420 1),(R Z4013 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1142 21),(R u36 Z2016 36),(R u57 Z2928 57)⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,(R u91 Z1378 91),Z2262,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z789,(R u91 Z1584 91),(R u15 Z2395 15),Z3599⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u37 Z1876 37),(R u120 Z2686 120)⟩,⟨⟨Z470,(R Z4032 u62 62),Z470,Z470⟩,Z1193,Z2086,(R u121 Z2944 121)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,(R u21 Z1462 21),(R u37 Z2296 37),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z820,Z1635,Z2444,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3774,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R u36 Z1726 36),Z2577⟩,⟨⟨Z181,(R Z3959 u62 62),Z181,Z181⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2796⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1235,Z2164,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z713,(R Z4159 u62 62),Z713,Z713⟩,(R Z1524 u62 62),Z2356,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3872,(R u1 Z44 1),(R u1 Z44 1)⟩,Z931,(R u36 Z1772 36),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z363,Z3999,Z363,Z363⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u15 Z519 15),Z4091,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2205,(R u128 Z3200 128)⟩,⟨Z777,Z1548,Z2379,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3920,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z980 91),(R u36 Z1822 36),(R u36 Z2657 36)⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1158 85),(R Z2035 u56 56),(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4121,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R u91 Z1388 91) u92 92),(R Z2271 u100 100),(R u128 Z3296 128)⟩,⟨Z793,(R Z1603 u79 79),(R u15 Z2401 15),Z3604⟩⟩,⟨⟨⟨Z149,Z3939,Z149,Z149⟩,(R Z1040 u92 92),(R u37 Z1885 37),Z2700⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,(R Z1205 u56 56),(R u121 Z2102 121),(R u121 Z2975 121)⟩,⟨⟨(R Z615 u92 92),(R Z4139 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1481 85),(R u101 Z2310 101),Z3317⟩,⟨(R Z826 u79 79),(R u128 Z1647 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1732,Z2589⟩,⟨⟨(R Z270 u5 5),Z3983,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),Z2824⟩,⟨⟨Z501,Z4076,Z501,Z501⟩,(R u121 (R u91 Z1265 91) 121),Z2168,Z3105⟩,⟨⟨Z720,Z4166,Z720,Z720⟩,Z1532,Z2365,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,Z1782,Z2639⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,Z1128,(R u101 Z1995 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u91 Z541 91),Z4097,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1331,Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z781 15),Z1557,(R u15 Z2386 15),Z3525⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3925,(R Z113 u131 131),(R Z113 u131 131)⟩,Z990,(R u36 Z1837 36),(R u36 Z2667 36)⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,(R u85 Z1169 85),(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨Z592,Z4125,Z592,Z592⟩,(R (R u91 Z1392 91) u92 92),Z2276,(R u128 Z3300 128)⟩,⟨Z797,Z1614,Z2414,Z3635⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3944,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,(R u120 Z1215 120),Z2124,(R u121 Z2979 121)⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R u128 Z2477 128),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1757,Z2593⟩,⟨⟨Z288,Z3989,Z288,Z288⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,(R u121 (R u91 Z1277 91) 121),Z2188,(R Z3129 u62 62)⟩,⟨(R u15 Z729 15),Z1538,Z2370,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z962 u27 27),Z1809,Z2645⟩,⟨⟨Z405,Z4007,Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z548 91),Z4101,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1337 u92 92),Z2252,(R u128 Z3242 128)⟩,⟨(R u15 Z785 15),(R u15 Z1569 15),Z2390,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1013 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2678 120)⟩,⟨⟨Z463,Z4027,Z463,Z463⟩,Z1182,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z600,Z4130,Z600,Z600⟩,(R u21 Z1452 21),(R u37 Z2285 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z816,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3645⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3950,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1053 21),(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1220,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨Z683,Z4148,Z683,Z683⟩,Z1501,Z2333,Z3328⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),Z2511,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,Z896,Z1712,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z175,Z3955,Z175,Z175⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,(R u120 Z1226 120),Z2158,(R u121 Z3037 121)⟩,⟨⟨(R Z697 u142 142),Z4156,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1514,Z2347,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z927,Z1765,Z2613⟩,⟨⟨Z336,Z3996,Z336,Z336⟩,(R u85 Z1104 85),(R u37 Z1962 37),(R u120 Z2842 120)⟩,⟨⟨(R u15 Z513 15),Z4087,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1296,Z2198,(R u121 Z3150 121)⟩,⟨(R u15 Z736 15),Z1544,Z2375,Z3505⟩⟩,⟨⟨⟨Z88,(R Z3916 u62 62),Z88,Z88⟩,(R u91 Z971 91),(R Z1814 u100 100),Z2651⟩,⟨⟨(R u65 Z434 65),(R Z4014 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z566,Z4117,Z566,Z566⟩,(R u91 Z1384 91),Z2265,(R u128 Z3293 128)⟩,⟨Z790,(R u91 Z1586 91),(R u15 Z2398 15),Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u37 Z1878 37),Z2688⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,Z1194,(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨⟨(R Z612 u92 92),Z4135,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1467 21),(R Z2299 u173 173),(R u128 Z3309 128)⟩,⟨Z821,(R u128 Z1636 128),Z2450,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u36 Z1727 36),Z2583⟩,⟨⟨Z184,Z3960,Z184,Z184⟩,(R u85 Z1068 85),(R u37 Z1911 37),Z2797⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,(R u57 Z1242 57),Z2165,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z714,Z4160,Z714,Z714⟩,(R Z1525 u62 62),Z2359,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u36 Z1773 36),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u120 Z2889 120)⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,Z3209⟩,⟨(R u15 Z778 15),Z1550,Z2382,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z982 91),(R u36 Z1824 36),(R u36 Z2661 36)⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2046,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4122 u62 62),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R (R u91 Z1389 91) u92 92),(R Z2273 u100 100),(R u128 Z3297 128)⟩,⟨Z794,Z1606,(R u15 Z2402 15),Z3609⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3941,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z475,Z4039,Z475,Z475⟩,(R Z1206 u56 56),(R u121 Z2106 121),(R u121 Z2976 121)⟩,⟨⟨(R Z616 u92 92),Z4140,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3318⟩,⟨(R Z827 u79 79),(R u128 Z1648 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1737,Z2590⟩,⟨⟨(R Z272 u5 5),Z3984,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u101 Z1936 101),Z2826⟩,⟨⟨Z502,(R Z4077 u62 62),Z502,Z502⟩,(R u121 Z1268 121),Z2169,(R u57 Z3117 57)⟩,⟨⟨Z723,(R Z4167 u62 62),Z723,Z723⟩,Z1533,Z2366,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1785,Z2641⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,Z1129,(R u101 Z1996 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z542,Z4098,Z542,Z542⟩,Z1334,Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z782 15),(R u15 Z1561 15),Z2387,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u85 Z1170 85),(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨⟨Z593,Z4126,Z593,Z593⟩,(R u91 Z1393 91),(R u37 Z2278 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z803,Z1620,Z2420,Z3639⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3946,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1048 21),(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,Z1216,Z2135,(R u121 Z2980 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4145,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3323⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2483,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,Z1758,Z2594⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,(R u21 Z1081 21),Z1958,(R u120 Z2838 120)⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u15 Z730 15),Z1539,Z2371,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z967 91),Z1810,Z2646⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z554 91),Z4102,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1338 u92 92),Z2253,(R u128 Z3247 128)⟩,⟨(R u15 Z786 15),(R u15 Z1573 15),(R u15 Z2391 15),Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1014 u28 28) u148 148),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2680 120)⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,Z1187,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨Z602,(R Z4131 u62 62),Z602,Z602⟩,(R u21 Z1455 21),(R u37 Z2287 37),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z817,(R (R Z1630 u64 64) u160 160),Z2435,Z3651⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3951,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1057 21),(R u101 Z1898 101),Z2753⟩,⟨⟨Z486,(R Z4048 u62 62),Z486,Z486⟩,(R u120 Z1221 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z684,Z4149,Z684,Z684⟩,Z1503,Z2336,Z3351⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3745⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
