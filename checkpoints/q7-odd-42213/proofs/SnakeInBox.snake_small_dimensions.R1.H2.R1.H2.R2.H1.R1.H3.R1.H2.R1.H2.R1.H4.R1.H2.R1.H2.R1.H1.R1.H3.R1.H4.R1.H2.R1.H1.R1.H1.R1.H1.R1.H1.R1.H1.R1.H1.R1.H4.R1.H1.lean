import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 16175079633) (lf 8188182590)) (node (lf 113810124972175) (lf 8855234388183685070992) (lf 12839492374438441861196) (lf 3260715)) (node (lf 118209782161559) (lf 68723839311917) (lf 16175145189) (lf 3211631)) (node (lf 10773348927599370608644) (lf 125908377247941) (lf 1007667) (lf 125355600674856))) (node (node (lf 10000343173) (lf 1433647) (lf 50583239802948) (lf 1157561459784024256)) (node (lf 1812111379) (lf 32988906012708) (lf 6510215200) (lf 3162431)) (node (lf 17593863929864) (lf 4362592315) (lf 13429788193594314358860) (lf 125353990062096)) (node (lf 56627600613383) (lf 1630345) (lf 2056371) (lf 125356540198966))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 1761493) (lf 3326221)) (node (lf 46732801155093) (lf 34638307581975) (lf 59380406452260) (lf 3293511)) (node (lf 88521357582479) (lf 106115691307167) (lf 7584211023) (lf 138548666662936)) (node (lf 127005875298439) (lf 7315497029) (lf 16577781975) (lf 126458065109076))) (node (node (lf 9731907719) (lf 91882494649641645491191824) (lf 1117015867253227672) (lf 3326235)) (node (lf 30238650343447) (lf 4228341811) (lf 9076870068535266394278) (lf 3195229)) (node (lf 123705863954585) (lf 141300197744817) (lf 62129789829200) (lf 100066161770526)) (node (lf 1044931881915957412) (lf 16040845519) (lf 68727732019261) (lf 131956697071716)))) (node (node (node (lf 1204357) (lf 4094009357) (lf 1728595) (lf 141304224751841)) (node (lf 1187857) (lf 3959857203) (lf 139103053717709) (lf 3211569)) (node (lf 118209782210711) (lf 11658900736126696767532) (lf 15638241449) (lf 3342703)) (node (lf 125906229469349) (lf 56630687948871) (lf 67076786634802) (lf 100067638165556))) (node (node (lf 13221798021) (lf 4228243495) (lf 14832804051) (lf 3227907)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 6913040483) (lf 3309887)) (node (lf 1270046982769172498) (lf 4362592303) (lf 139104396091621) (lf 86871619387416)) (node (lf 10846928735012546469894) (lf 647245) (lf 9224480056518695862450) (lf 138550679928886))) (node (node (lf 13355901063) (lf 62125695688745) (lf 15101255833) (lf 3227925)) (node (lf 10182981059645083369476) (lf 34088551759894) (lf 9003056068993060733092) (lf 3244363)) (node (lf 1318945) (lf 1581121) (lf 13503521126143398363182) (lf 1490998)) (node (lf 1384489) (lf 15906611405) (lf 1153058410315284712) (lf 123159664394326))) (node (node (lf 11342520453) (lf 106114751783057) (lf 549489738181656602) (lf 3227941)) (node (lf 47832447000599) (lf 12819341499) (lf 9076870067985174806694) (lf 3342685)) (node (lf 123708011454617) (lf 9445602264933595480224) (lf 62129655382064) (lf 123155906297886)) (node (lf 1044931881915941000) (lf 62128917192783) (lf 68727664902204) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 6107619411) (lf 141304224555201)) (node (lf 2951695233922430500872) (lf 11289668611578937106450) (lf 123710025097375) (lf 3162419)) (node (lf 1253401) (lf 139100906021045) (lf 16712016041) (lf 83572547584016)) (node (lf 810742502202318980) (lf 1468229558850871302) (lf 2007251) (lf 125356405981236))) (node (node (lf 4764803079) (lf 11879702695) (lf 9003002017000365523092) (lf 3318163)) (node (lf 14161207443) (lf 1098981675319574692) (lf 1876069) (lf 3195205)) (node (lf 119857371898002) (lf 4228309039) (lf 132507057627309) (lf 105563317338136)) (node (lf 100617059377319) (lf 1695949) (lf 16980549861) (lf 125357211287616))) (node (node (lf 13745036271623) (lf 62125695672361) (lf 1843413) (lf 3227927)) (node (lf 117110136316053) (lf 1107989974220161174) (lf 61029808365639) (lf 3178833)) (node (lf 53330676293663) (lf 35738221944865) (lf 131407143362735) (lf 1835104)) (node (lf 26940786647049) (lf 7449731143) (lf 8389615675) (lf 136353804124246))) (node (node (lf 1207006482650996740) (lf 132503030833321) (lf 53332555817045) (lf 3211559)) (node (lf 47832446984199) (lf 16845889723) (lf 128108608659625) (lf 3309923)) (node (lf 55528357437477) (lf 55531042086981) (lf 9445818464107210014928) (lf 136350046027806)) (node (lf 163831125229612) (lf 53331750395921) (lf 9445872513900345131228) (lf 163831125229612)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 14295916691) (lf 141303419248833)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 1843297) (lf 3244349)) (node (lf 18143619751945) (lf 139100905971885) (lf 62129722662957) (lf 98965710602256)) (node (lf 30239724216359) (lf 15503777927) (lf 2023635) (lf 105565330604086))) (node (node (lf 4765048839) (lf 11745419407) (lf 47834259308566) (lf 3293449)) (node (lf 46730922074131) (lf 1098981675319459988) (lf 59930162274341) (lf 3342661)) (node (lf 34636831121431) (lf 106115691405495) (lf 1135037413527748780) (lf 125354526933016)) (node (lf 127004935774343) (lf 5436448837) (lf 16443547829) (lf 138551351017536))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 2040033) (lf 3162395)) (node (lf 17044108140563) (lf 1531963) (lf 60480052543526) (lf 3342673)) (node (lf 53330676293649) (lf 35738289045536) (lf 1974385) (lf 2031736)) (node (lf 26391030824968) (lf 16040730831) (lf 16980599003) (lf 131956428636256))) (node (node (lf 112161729912964) (lf 106114751733905) (lf 68725987057749) (lf 3326247)) (node (lf 100615582834835) (lf 68723839311931) (lf 16712016103) (lf 3244397)) (node (lf 55528894341157) (lf 15369609413) (lf 9445818464106941382832) (lf 105564391079976)) (node (lf 12483674284) (lf 16174948559) (lf 9335178535360133824700) (lf 12483674284))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 15101206673) (lf 999486)) (node (lf 113811198713999) (lf 8855301943827497320592) (lf 12839492372788973043788) (lf 3309867)) (node (lf 100615985488019) (lf 68723570810925) (lf 132506789388457) (lf 3244399)) (node (lf 99517413531813) (lf 125908377182341) (lf 811091) (lf 126455112319016))) (node (node (lf 11074084997) (lf 3288719399) (lf 50583239802900) (lf 3162371)) (node (lf 5570207763) (lf 32988906012692) (lf 53332488618016) (lf 3211583)) (node (lf 10805780631) (lf 35738356211759) (lf 13429734148748914294828) (lf 126453501706256)) (node (lf 30239724199943) (lf 1613961) (lf 1859795) (lf 126456051843126))) (node (node (lf 10134610055) (lf 1450033) (lf 14430150809) (lf 3162383)) (node (lf 46732801122309) (lf 34088551858214) (lf 9003074085041039229124) (lf 3342663)) (node (lf 7010483411371519295630) (lf 105015911309471) (lf 7584210991) (lf 1294366)) (node (lf 819750800968704134) (lf 7315628109) (lf 16577781943) (lf 131955623329876))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 6241869907) (lf 3211553)) (node (lf 47830836387863) (lf 4228341787) (lf 8781695141208057757862) (lf 3244381)) (node (lf 106113677910161) (lf 869299194305052832) (lf 62129789829168) (lf 105563719991326)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 68727731888189) (lf 136354743648356)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 5839167571) (lf 141304224751809)) (node (lf 44533509398543) (lf 3557187603) (lf 1008927827197329612) (lf 3244337)) (node (lf 118209782145159) (lf 11658900734477227950124) (lf 16712081641) (lf 3252619)) (node (lf 125905424130181) (lf 56630687883271) (lf 2023669) (lf 105565196386356))) (node (node (lf 1006706695) (lf 7449468967) (lf 14295916693) (lf 3252619)) (node (lf 10134659219) (lf 99517816152213) (lf 194620404039779) (lf 3326271)) (node (lf 1270064576834289691) (lf 4362592287) (lf 132507057823949) (lf 92369177608216)) (node (lf 10847144912193109426215) (lf 745549) (lf 16980582645) (lf 116561118134336))) (node (node (lf 13356032135) (lf 62126769446959) (lf 2040023) (lf 3277077)) (node (lf 99516071190675) (lf 100617327796375) (lf 9003074083391570215076) (lf 3260747)) (node (lf 35736342749209) (lf 35738356260913) (lf 132507192058063) (lf 1572928)) (node (lf 26940786663461) (lf 1695823) (lf 2056315) (lf 125358687682646))) (node (node (lf 10268844169) (lf 132504104607919) (lf 16846135515) (lf 3309861)) (node (lf 47830836371475) (lf 12685107355) (lf 132506789404901) (lf 3318163)) (node (lf 1008894837821472912) (lf 1153027620231053472) (lf 141303419347177) (lf 125354929586206)) (node (lf 385069) (lf 53331750412305) (lf 68727664771132) (lf 136355548954736)))) (node (node (node (lf 2483101701) (lf 11879686285) (lf 5839151123) (lf 141303956250849)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 122609976598687) (lf 3227955)) (node (lf 18143619768341) (lf 106115557138605) (lf 1941613) (lf 1179664)) (node (lf 1026915284316102788) (lf 15503843527) (lf 2007219) (lf 126455917625396))) (node (node (lf 1543626759) (lf 12819243183) (lf 1761367) (lf 3326211)) (node (lf 7748434236364146507923) (lf 1098981675319574676) (lf 59930162520133) (lf 3227973)) (node (lf 119859250946194) (lf 4228309023) (lf 139104127590605) (lf 116558433779736)) (node (lf 96218610196615) (lf 1794253) (lf 16980549845) (lf 126456722931776))) (node (node (lf 22541666164743) (lf 35737416605713) (lf 16711950549) (lf 3277079)) (node (lf 117110136283269) (lf 1107986125593821334) (lf 56631493189671) (lf 3211601)) (node (lf 35736342700049) (lf 35738289143856) (lf 131957436235982) (lf 1867876)) (node (lf 26391030841380) (lf 5302181903) (lf 1007707) (lf 138552827412566))) (node (node (lf 1207006484530044932) (lf 106114751766673) (lf 68725987057755) (lf 3227943)) (node (lf 84022336846697872777953286) (lf 9224227824150620029082) (lf 136905372803303) (lf 3342691)) (node (lf 29139809902597) (lf 55531042021381) (lf 9445818464107210014896) (lf 138549069316126)) (node (lf 1433773) (lf 62128917192721) (lf 9445872513900345131196) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 15906218149) (lf 1744981) (lf 1157563659344281824)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 53332555735073) (lf 3277117)) (node (lf 17593863946260) (lf 864795044787683500) (lf 68727060930637) (lf 100065222246416)) (node (lf 56628003282983) (lf 127007486173319) (lf 2023603) (lf 116560447045686))) (node (node (lf 2582715319200744800263) (lf 16040452263) (lf 5839044630) (lf 3326217)) (node (lf 46732801122323) (lf 1499191) (lf 59380406698052) (lf 3162439)) (node (lf 144132232251097102) (lf 106115691405471) (lf 1957999) (lf 126454038577176)) (node (lf 100617059360903) (lf 6241787981) (lf 16443416757) (lf 117661971955796))) (node (node (lf 9739988966106397196292) (lf 62125695639569) (lf 1843353) (lf 3244315)) (node (lf 30238247673875) (lf 4228358203) (lf 56631426072614) (lf 3162451)) (node (lf 10625612834976808763408) (lf 35738154827808) (lf 62129856946257) (lf 2064508)) (node (lf 92919941079177) (lf 14027448463) (lf 16980598971) (lf 136354475212896))) (node (node (lf 9961593105864873607183) (lf 132504104607913) (lf 68725987057741) (lf 3162411)) (node (lf 87421443301511) (lf 68723570860085) (lf 136904835915945) (lf 3309933)) (node (lf 55528894275589) (lf 15369674949) (lf 9445818463007429755056) (lf 116559507521576)) (node (lf 1417261) (lf 14027448465) (lf 9445872510601273245884) (lf 1417261))))) (node (node (node (node (lf 141838207991812) (lf 3020201997) (lf 16174948497) (lf 901182)) (node (lf 113811198828687) (lf 1466419) (lf 139103053766869) (lf 3326251)) (node (lf 118209782145171) (lf 11658630518499585720364) (lf 16712016101) (lf 3285391)) (node (lf 95119098552453) (lf 1026937276964839556) (lf 811059) (lf 131952670539816))) (node (node (lf 10000375941) (lf 4228259887) (lf 46734747664404) (lf 3187075)) (node (lf 3422740499) (lf 29140413874196) (lf 15101304993) (lf 3244351)) (node (lf 88520954912905) (lf 35738356211743) (lf 13429788193594314162220) (lf 138548129792016)) (node (lf 56628540203047) (lf 1712265) (lf 1859763) (lf 131953610063926))) (node (node (lf 11208351879) (lf 35737416622121) (lf 1843415) (lf 3211535)) (node (lf 10182836929063844724740) (lf 34088551858198) (lf 9003074085041039229092) (lf 3162443)) (node (lf 8191075032088930599054) (lf 105015642808479) (lf 7449927759) (lf 1376296)) (node (lf 1035923583082487942) (lf 6241755149) (lf 16577650871) (lf 136353669906516))) (node (node (lf 11342520455) (lf 97318524493969) (lf 8255152219) (lf 3244321)) (node (lf 30238247673863) (lf 8254906427) (lf 9076843046387410583718) (lf 3277149)) (node (lf 123708011454623) (lf 1153027620231151792) (lf 508967238280806448) (lf 116558836432926)) (node (lf 1044928033423917192) (lf 8781650092566125265038) (lf 68726792364093) (lf 138553766936676)))) (node (node (node (lf 9798992004) (lf 3984766962290204639244) (lf 6107603027) (lf 141304224686305)) (node (lf 26940249612297) (lf 3959873587) (lf 1135030266232520908) (lf 3260721)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 136905372803241) (lf 3187075)) (node (lf 125906229502117) (lf 1468229559387799623) (lf 2056437) (lf 116560312827956))) (node (node (lf 1543577607) (lf 4228243471) (lf 14832803989) (lf 3260675)) (node (lf 10403094675) (lf 103915996881045) (lf 15504023779) (lf 3350935)) (node (lf 1270064576834265106) (lf 4228341815) (lf 132507057823917) (lf 98966247473176)) (node (lf 10847144907794660253702) (lf 745551) (lf 16712114405) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 35737416605737) (lf 1761433) (lf 3162391)) (node (lf 117110136283283) (lf 855784546461073558) (lf 9003074085041038983332) (lf 3293515)) (node (lf 53328528793625) (lf 35738356260897) (lf 132507192058031) (lf 1736788)) (node (lf 22542605918217) (lf 5436465223) (lf 1024123) (lf 126458199326806))) (node (node (lf 11342585993) (lf 132503030849681) (lf 14832853147) (lf 3326245)) (node (lf 47832446984211) (lf 16845873339) (lf 136904835916005) (lf 3162467)) (node (lf 1351717) (lf 1153027620096835744) (lf 141303419347153) (lf 126454441230366)) (node (lf 483373) (lf 62127843434513) (lf 563017030879117372) (lf 138554572243056)))) (node (node (node (lf 4630585349) (lf 15906250925) (lf 12470404365078758055954) (lf 141303956250817)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 1008928926708973726) (lf 3309875)) (node (lf 13745439023113) (lf 139101174472885) (lf 68727060930661) (lf 86871082516496)) (node (lf 1026919682631049348) (lf 13893165191) (lf 2056439) (lf 131953475846196))) (node (node (lf 2617434119) (lf 16040468655) (lf 5839142982) (lf 3350935)) (node (lf 1220629) (lf 1098977826827436180) (lf 59930162520101) (lf 3260741)) (node (lf 1302559) (lf 4228243487) (lf 139104127590573) (lf 117657945423896)) (node (lf 100616656707719) (lf 1794255) (lf 16980549813) (lf 131954281152576))) (node (node (lf 13745036271621) (lf 62126769446957) (lf 2040021) (lf 3293463)) (node (lf 954846693886673028) (lf 1107989974220062870) (lf 61029808136231) (lf 3260753)) (node (lf 53328528744465) (lf 35738289143840) (lf 131957436039342) (lf 1884262)) (node (lf 22542538801160) (lf 7449731087) (lf 1007675) (lf 125359358771296))) (node (node (lf 95117487743109) (lf 132504104607917) (lf 68725718605909) (lf 3260711)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 16175145191) (lf 3178861)) (node (lf 55528894308389) (lf 1459212463857246212) (lf 8892402629997261095088) (lf 98967321215016)) (node (lf 1532077) (lf 12396644407632502292496) (lf 9445872513900345000124) (lf 1532077)))) (node (node (node (lf 4630814725) (lf 12684992653) (lf 51132995624981) (lf 1157563659344150720)) (node (lf 1204243) (lf 1482805) (lf 6510313552) (lf 3309885)) (node (lf 13745371906056) (lf 1135012671898730668) (lf 68727060930605) (lf 116557896908816)) (node (lf 30239321546759) (lf 127008023044231) (lf 2056419) (lf 117659958689846))) (node (node (lf 9597689991) (lf 12819226767) (lf 9076798001593970114710) (lf 3244301)) (node (lf 29138736029701) (lf 34638307680279) (lf 59380406698020) (lf 3211591)) (node (lf 279240771163602958) (lf 106115691372719) (lf 7584211047) (lf 131951596797976)) (node (lf 127005875364007) (lf 7315529805) (lf 16712130791) (lf 123159530176596))) (node (node (lf 9740061023700435124228) (lf 62126769446929) (lf 16711950489) (lf 3277083)) (node (lf 47830433718291) (lf 4094124083) (lf 60480052314150) (lf 3227987)) (node (lf 88521357598865) (lf 106115691421857) (lf 62129856946225) (lf 92369580261406)) (node (lf 97318121808009) (lf 16040714439) (lf 2072701) (lf 138553498501216))) (node (node (lf 87420906365063) (lf 132503030800529) (lf 68725718556749) (lf 3195179)) (node (lf 100615985504407) (lf 35738221977645) (lf 15638257833) (lf 3342701)) (node (lf 10773132750418941878276) (lf 14295801989) (lf 1007715) (lf 117659019165736)) (node (lf 3288703013) (lf 132505178595473) (lf 8255299647) (lf 3288703013))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 132506252353681) (lf 141304224751857)) (node (lf 927828394321764486) (lf 3691421747) (lf 139103322218701) (lf 3178801)) (node (lf 100615985488007) (lf 11658900736126696767540) (lf 136904835899561) (lf 3309935)) (node (lf 99517145063557) (lf 1630279) (lf 679987) (lf 138549740404776))) (node (node (lf 11074183301) (lf 7449485359) (lf 50583239688212) (lf 3195139)) (node (lf 5570224147) (lf 270245118056103956) (lf 1859683) (lf 3277119)) (node (lf 720660063086346376) (lf 4362592311) (lf 13429788191944442740780) (lf 1245208)) (node (lf 56628540137479) (lf 1044949476048404616) (lf 1728691) (lf 136351656640566))) (node (node (lf 11208417415) (lf 26941189333009) (lf 16711950551) (lf 3178773)) (node (lf 10182981044251920580612) (lf 30239925518358) (lf 8707908163813707907236) (lf 3195211)) (node (lf 8191210140627843072142) (lf 864796144299262110) (lf 7449927727) (lf 1474612)) (node (lf 1035927981531652230) (lf 15906513101) (lf 2039929) (lf 138552693194836))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 6241869851) (lf 3178789)) (node (lf 47830433718279) (lf 3959840795) (lf 9076870068535266164902) (lf 3293533)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 62129789599792) (lf 117658348077086)) (node (lf 1044931881915957384) (lf 1712209) (lf 68727664902236) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 5704933395) (lf 141304224686273)) (node (lf 2951623176328392572936) (lf 3691405331) (lf 123710025162911) (lf 3309873)) (node (lf 7896026202252887867526) (lf 139101174472891) (lf 16175145129) (lf 3219847)) (node (lf 125906229436549) (lf 1468220762757849094) (lf 2007267) (lf 123157382692916))) (node (node (lf 2617319431) (lf 7449600047) (lf 121510330671253) (lf 3293443)) (node (lf 14161191059) (lf 846776247694688404) (lf 15436906723) (lf 3178821)) (node (lf 102815008776339) (lf 4228341791) (lf 139104396091565) (lf 100065759117336)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 16712114357) (lf 123158187999296))) (node (node (lf 1122313) (lf 26941055115281) (lf 16711868569) (lf 3211543)) (node (lf 99516071190661) (lf 1107989974220161190) (lf 1892455) (lf 3342667)) (node (lf 53328528793617) (lf 35738356162593) (lf 132507191861423) (lf 1753174)) (node (lf 26940786663433) (lf 7449747535) (lf 8389615707) (lf 131955757547606))) (node (node (lf 11342651529) (lf 106114751766697) (lf 1810525) (lf 3162407)) (node (lf 47832447049751) (lf 12819325083) (lf 15638257893) (lf 3228003)) (node (lf 29140078370853) (lf 1613893) (lf 141303419347121) (lf 131951999451166)) (node (lf 483375) (lf 62128917192781) (lf 68726725247036) (lf 483375)))) (node (node (node (lf 4630618117) (lf 12684992677) (lf 14698586323) (lf 141303956119745)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 1008928926440472734) (lf 3178813)) (node (lf 18143619768329) (lf 139101174472877) (lf 62129722662989) (lf 92368640737296)) (node (lf 1368103) (lf 15503909063) (lf 2023651) (lf 138550545711156))) (node (node (lf 4764917767) (lf 12819226791) (lf 5839142934) (lf 3178761)) (node (lf 29138736029715) (lf 9002857884217955877012) (lf 55531981545509) (lf 3293509)) (node (lf 34636831121435) (lf 96111964126363120197550110) (lf 1080994217999302828) (lf 123155503644696)) (node (lf 127005875314855) (lf 14631420108) (lf 16443547861) (lf 136352327729216))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 1745049) (lf 3326231)) (node (lf 1237015) (lf 9076653868811560468630) (lf 60480052543558) (lf 3293521)) (node (lf 53330676293657) (lf 292768064666468384) (lf 131407076245678) (lf 1966192)) (node (lf 26391030841352) (lf 14966989007) (lf 8255135803) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 132503030833297) (lf 53332555767885) (lf 3309863)) (node (lf 87421443301523) (lf 35738222026805) (lf 132506789404841) (lf 3195245)) (node (lf 55528088969221) (lf 1459221259950268420) (lf 9445818464107209818288) (lf 100066832859176)) (node (lf 1532079) (lf 12396716465226540220432) (lf 9445872513899808129212) (lf 1532079)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 51132995510293) (lf 1157563658807279808)) (node (lf 1543675923) (lf 29140480991253) (lf 6510313504) (lf 3326269)) (node (lf 17593863946248) (lf 1564735) (lf 68726792429613) (lf 117657408552976)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 2056403) (lf 123157516910646))) (node (node (lf 10134560903) (lf 16040583343) (lf 15101255893) (lf 3260685)) (node (lf 46730922074117) (lf 30239992635415) (lf 55531914428452) (lf 3227975)) (node (lf 88521357615255) (lf 106115691372703) (lf 62129856897071) (lf 136349643374616)) (node (lf 127005338427527) (lf 6241755205) (lf 16712130743) (lf 125358553464916))) (node (node (lf 9740061028098481635332) (lf 91880723694654925561987088) (lf 2039961) (lf 3293467)) (node (lf 17044108140551) (lf 8254890043) (lf 9076870068535266394310) (lf 3178845)) (node (lf 106113677910169) (lf 106115691323553) (lf 62129856716849) (lf 98966650126366)) (node (lf 792726454291169416) (lf 13893165199) (lf 68727732019293) (lf 126459138850916))) (node (node (lf 96217938927759) (lf 132504104607889) (lf 12839366271999406669900) (lf 3244331)) (node (lf 100615582834823) (lf 68723839311925) (lf 136905372803301) (lf 3162479)) (node (lf 10773348923201055662084) (lf 15369543813) (lf 1007699) (lf 123156577386536)) (node (lf 4094042157) (lf 16174948557) (lf 999534) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb523f7c3890869 0xae2166c2cd0b36 0xb42157c2af0b26 0x173430142d58526) (w 0x10da3f9c3330fe3 0x15fc30147f58816 0x1fe627e83a68fef 0x17de2fd858d0bed)) (q (w 0xa1c2fdc0c10545 0x1ff6060811a8ff7 0x131e263858f0999 0x7c419881990585) (w 0x18ac333867f02fe 0x1431186290c4a 0x166c2d284e0899b 0x2006074811a8fff))) (q (q (w 0xb12401c53d0c01 0x10da402c6030b02 0xa1c16248078b0e 0x108a405c0ef1013) (w 0x33c006480d8816 0x17342f5480f8196 0x3dc07d800c9023 0x102c077843681ef)) (q (w 0x204e071843a81f7 0x1efa33ac7050ce9 0x20563e187c70a52 0x1f743dc81650ee5) (w 0xcec1a081f8902f 0x117c22b87c49033 0x1cfc22a87329037 0x116c3ed481d9036)))) (q (q (q (w 0x116439b481f88be 0x1b1a40fc81f0e7e 0x57c3b448218e1e 0x1c3c33e482382d2) (w 0x209e22b87aa904b 0x17fa414c39709c9 0x44152482b8b9a 0x20be2bf85fe905b)) (q (w 0x116c3d74831886a 0x20d62e686009067 0x173441bc3270c05 0x20ee2ed82f29073) (w 0x1d3241ec18303f1 0xaca41fc74701a2 0x9bc0fc48418b36 0x211614382a49087))) (q (q (w 0xdb2423c32706b1 0x116c3a8484984f6 0x11bc28985f89097 0x213e29485f6909b) (w 0x2052318c6310ca9 0x19562fa85f70b66 0xebc34186eb0d99 0x334006481583e2)) (q (w 0xf4c1ea883090a3 0xf5613d836487a7 0x16d4418c3150be9 0x7c431a868490a7) (w 0x21560da82cc8d0b 0x6d40264857867e 0x21662c284be809b 0x194242dc5db03f1))))) (q (q (q (q (w 0x14f430246518e16 0x217e14982b290bb 0x7e232bc6350cad 0xa6c0064861841e) (w 0x6dc2e184e690c7 0x219e0d882cc90cb 0x1d02434c53d0ac1 0x9ec0f4486b88f2)) (q (w 0x21be28985f690db 0xb4a438c5d30c05 0x180a439c5990b4e 0x161c21248758b02) (w 0x1a0e34181f090ef 0x21e627e81b903cd 0x181243dc3dd0aad 0x1604152487d8a76))) (q (q (w 0x14bc138857a90ff 0x220e3fb84369103 0x15ca442c5c505a5 0x221e28781e90436) (w 0x222607f80f90019 0x222e287827b03cd 0xd52428c0d310a1 0xa1c151488d864e)) (q (w 0x22462e685e8911f 0xa1c449c3270585 0x225e1bd84c8912b 0x1c0244cc417076d) (w 0x20862a483af1042 0x224e4498581106d 0x54444dc32b06b1 0x227e3858628913b)))) (q (q (q (w 0x2286188831903f1 0xebc002889f0d91 0x228e1948548913f 0xa82452c01d03a9) (w 0x1c2c36448a7850e 0x22ae29984c29153 0x12fa456c2870585 0x18d431948af82ea)) (q (w 0x18d614b80b28c67 0xd0c458c21703f1 0xa4c16a82b50566 0x22d62a486009167) (w 0x22de18f85cb0c05 0x7e245cc17503a5 0x102c21a48bb8532 0x108c0508128917b))) (q (q (w 0x23062e685e6917f 0x10ea461c1750981 0xfcc25048c581d2 0x23262d78746918f) (w 0x1722465c5ad0b91 0x15fc21148cd8b5e 0x234617f85ea919f 0x7c2469c5cd08f2)) (q (w 0x18a4315867f8cfe 0xe5c3a748d5800a 0x18ac314800491af 0x18ae2c384228c53) (w 0x236611b823106c9 0xda246dc62b0549 0x14e246ec2370462 0xf1e2b98579078e)))))) (q (q (q (q (q (w 0x64229cc059023d 0x1a1438448df8052 0x238e06b811a91c3 0xb42472c3c10bcd) (w 0x23a60de88e79176 0x16a2475c2930561 0x7e4474829905e2 0x30442248ed837a)) (q (w 0x23c60c688ea91df 0x304479c5810545 0x179a468c8d105fe 0x1d2a47ac4230afe) (w 0x1b241d748f78c2a 0x23e618681f88d93 0x23ee210857f0bd5 0xaca47ec0c10549))) (q (q (w 0x85c15948ff804e 0x240e07087fc9203 0x1722482c6070b91 0x1d5a483c5ab0c16) (w 0x55c3a549098c0e 0x243606087469217 0x1312487c285056d 0x188c00249118a6a)) (q (w 0x189607286238c4a 0x244e23c80c11019 0x10d248ac0d70875 0xe5c3a7840b070e) (w 0x2466072811e922f 0xbca48dc60b0e95 0xc84470491d8532 0x17fc301822f0a92)))) (q (q (q (w 0x245e48b874c923f 0x1722490c287058d 0x12141db49238b7a 0xa400649258912) (w 0x249e28a85e68053 0x17aa494c0bd0241 0x1962495c2a30b02 0xe1c48a46598e1a)) (q (w 0x24b6239849e922b 0x17b628985cd0bd9 0x130a48bc455122d 0x54424f48df91be) (w 0x24c623c85ea925f 0x19f6387867d03e1 0x156c470c8e10a91 0x11e43a64933879e))) (q (q (w 0x147418185e8926b 0x23e618988f8926f 0x187a49cc2170639 0x7dc18e493b8ab2) (w 0x150c2ff41f783e6 0x24fe1958602927b 0xa944a0c5850979 0x251605580d49287)) (q (w 0x17cc2d0820f0561 0x1fc04c4947842a 0x252e29e85fe9293 0x20960f888250ce1) (w 0x7d41a3494d835e 0x1c086494f83e6 0x23fc47549518012 0x41400648ff8526))))) (q (q (q (q (w 0x25562be85e692a7 0x1ac24abc4a909b1 0x64c15846b18e1e 0xb4a0fac1f5052a) (w 0x324acc0490096 0xacc47580ab004e 0xf742aa495b8526 0x15142a3881487bb)) (q (w 0xb4411b81c492bb 0x158a439c5a710e6 0x14f439e495f8a7a 0x258e28a85e892c3) (w 0x14ec4b2c38709d1 0x25a618f87f092cf 0x25ae0cb80d705a5 0xad415982e91271))) (q (q (w 0xdb413988189273 0x1fc120496d86ce 0xcf413a81f892df 0x25c61b3836d0672) (w 0x7e24b9c1bd059d 0xdbc25f49758672 0x25e629485f292ef 0x25ee3e1853d0f81)) (q (w 0xa54430c23310c1 0xae61b682b30572 0x25f62c785a50561 0x25fe2c785a50569) (w 0x23e2319c6330009 0x704169498184d6 0xdac19e88f89307 0x1f404c498586da)))) (q (q (q (w 0xd1e1748346930f 0x26262dc818f0569 0xb4a4c5c23b059d 0x263614982d5046e) (w 0x263e2ca85db03f2 0xb524c8c5c312e5 0x26341a349938b86 0x240415a434785aa)) (q (w 0x65c18f82cc9203 0xb324cbc605132b 0x12a426d49998462 0x144c2e585f89337) (w 0x267e2e6893e933b 0xacc4c688b3068d 0xdec0c943478526 0x10402280929167))) (q (q (w 0x59440c836a808b 0x2c00380d49343 0x269602382ce9347 0x269e18b830f03f1) (w 0x266619e899906d5 0x1aca4d4c33f0599 0x22a61bb83af1152 0x26164c2898112e1)) (q (w 0x26ae2f8859d0995 0xae618a82b906cd 0x23aa4d6c85b0be9 0x16fc16a49af8b5e) (w 0x23362df88cc9363 0x21e242bc10710ad 0x16dc44b487980ca 0x24462d88910912f))))))) (q (q (q (q (q (q (w 0x251a4d5c5b11355 0x9c444349478632 0x19562ee8654910f 0x25b2474c5c311d1) (w 0x1664439496d82c6 0x23b62e188ec90e7 0x12317c62f0009 0x18b400246278c4e)) (q (w 0x18b633d81f0800b 0xa420f8c68103e1 0x1a54148467b8d26 0xa4634882908d03) (w 0xeba348c6c5075d 0x1b2c1d746938d8e 0x1b1636683ae8d2b 0x10521d7c6cf075d))) (q (q (w 0x1b6c20a46c78dba 0x1b2e37784aa882b 0x12aa366c6f30955 0x1bb425546cf8de2) (w 0x1a8638686a08957 0x1932321c70d0c85 0x1c34337464d8e1a 0x1aee38686ba8cdf)) (q (w 0x18b236dc70d0dfd 0x1c34148462d8e1a 0x1a4638686908523 0x12aa20ac70d0829) (w 0x1c3c37044ab8e1a 0x1b8638786f68dbb 0x1a4a313c70f0c4d 0x1c2c32446938e1e)))) (q (q (q (w 0x19a638586688c93 0x1aca339c70b0ce5 0x1c2c35f46b38e16 0x19ee385867a8d7f) (w 0x1b2a363c70b0d8d 0x1c1435a46cb8e16 0x18fe382863e8d6b 0x1b52346c7050d19)) (q (w 0x1c1400246d58e0a 0x7c638281f0800b 0x18e234ac7050d29 0x1bac32f46398dd6) (w 0x1ade37586b68cbf 0x1b5a360c6eb0d81 0x1bac37346d78dd6 0x18be375862e8dcf))) (q (q (w 0x1aaa362c6eb0d89 0x1ab433646ab8d5a 0x198635686608cdb 0x18ea33cc6ad0cf1) (w 0x1ab434f463b8d5a 0x190635686408d3f 0x251a356c5af11fd 0x23a416646eb8b6a)) (q (w 0x1bbe0ba89428ddb 0x1bc60ba88590541 0x1bce145828911a9 0x1bde15482a302e6) (w 0xad448080230325 0x1c164a082a08dff 0xc9619280ef0589 0x6dc385c5c309c9))))) (q (q (q (q (w 0x14f44cb89568e1b 0x202e199880a8e1f 0x205242cc32b06a9 0x12f425f82010782) (w 0x1e5429e879291d3 0x25060c382b491ff 0x324a1c5b50526 0x5d41504947836a)) (q (w 0x9a41398974932f 0xdaa4bac36d06ce 0x164c2fa49b3867a 0x26de1b78430936b) (w 0xb4a4dcc581132d 0x1162e2810b008a 0xb124ddc53b0c01 0x9c15849bd850a))) (q (q (w 0x7d60fa8295137f 0xd9c375823303f2 0xdd24e0c2b906da 0x1a440bb89c38d5e) (w 0xd6a4e2c4bd0976 0x255425e49c784b2 0x103c206889e92ab 0x272e18a874a9393)) (q (w 0x14da4e6c3ef0945 0x17d415883c90436 0xf262ca859b0be6 0x216a4e7c8770545) (w 0x216e2fb85f5042a 0x27460cd81a111a9 0x270618a85b51381 0xacc013821b0325)))) (q (q (q (w 0x17dc2fa85a10562 0x5b40cb81d293a7 0x275614988eb059e 0x7d614a81f50565) (w 0x275e139826903f1 0xd8a4ecc0db0c51 0x67c26c49db863e 0x13a24eec4a90a7a)) (q (w 0x5c434149df872e 0xcc4160832d03a6 0xfa41f783ae93c3 0x21c44f2c4a113c7) (w 0x36c319862f13c2 0x48408d805700a6 0x279e2e9846893c3 0x16224f4c49b13c6))) (q (q (w 0x15a42b384b50bfa 0x18bc05080a313d2 0xb1419686850d06 0x6740cc82b7050a) (w 0x75c0b6817102ee 0x2d408c811303b2 0x75c160811c8143 0x27ae31989e293d3)) (q (w 0x118c233828f0151 0x45c24e83af0c5e 0x1a14341805700a6 0x17fa4f6c32d13d2) (w 0x27c64f189ef8ba6 0x145c2b049f38abe 0x1a144f9849c93eb 0x157c30249f7865a)))))) (q (q (q (q (q (w 0x4740e782c893f3 0x18042ea868493f7 0x27f6438855f13c6 0x15a24ffc19f12ad) (w 0x227a426c4a3109a 0x3844024a0181b6 0x172c2fa4a038666 0x1274301846f140b)) (q (w 0x12f425389de940f 0x23524efc1970396 0x15744ef4a09851a 0x1a5c18549df8a76) (w 0x27242114a0b8c5a 0x283624d83e907de 0x146428b854113d9 0x14c50685690ace))) (q (q (w 0xcc405089e900ae 0x174c45f84688143 0x1a1432e89e3081a 0x464506465d83e2) (w 0x1d4a45fc05700a6 0x23524f6c5b50142 0x5c40bb819d0172 0x27a60ec81d713d2)) (q (w 0x2752506c9d70e35 0x27b450689d58b8a 0x5240aa81f506c6 0x283618f85b50392) (w 0x1b24094847113cd 0x14c4e486290cb6 0x27844f480bf0172 0xfa419683330662)))) (q (q (q (w 0x1d4c32dc4a107de 0x1432949e1941a 0x2e401a89e781ea 0x48408f81d7017e) (w 0x16d44ea8748941b 0x27863a689e1063e 0x160421181130589 0x283e24d86030fee)) (q (w 0x2d408989bd056d 0x5dc28b889e937b 0x1b1437d85269423 0x11dc1e084269427) (w 0x47406d8a111426 0x5b4103819d137a 0x16d42ee81d903ae 0x26f408b8804937b))) (q (q (w 0x283c2b485670a82 0x394319480590e2 0x48408f80bf0172 0x36c05c811a937b) (w 0x15c0298632941f 0x27944deca0f137a 0xa3c1624a1190e2 0x20145084a1581b6)) (q (w 0x2fc0b88376900b 0x10842a186b30cba 0x1b240ec85d50846 0x22fc30187f70c0a) (w 0x53424d83e907de 0xcfc4ea465d90e2 0x180a4eac76b0f42 0xebc3428a118baa))))) (q (q (q (q (w 0x150c4ea85170a32 0x19742b485670a82 0x27560a685b510e2 0x285e084833f05a1) (w 0x18ca50cc5c50526 0x2fc05c8a1b81be 0x2836090811f141a 0x1a1418381710419)) (q (w 0x18142ea85430ab6 0x272421283770c06 0xfbc36486b300e2 0x1a7c43883f307d2) (w 0xc1e31980b90c82 0x1282320c4b30b11 0x283402b8053060e 0x177414e887113ca))) (q (q (w 0x278440289d50692 0x28432d49d58e9a 0xb340a488e28143 0x74c107819706c6) (w 0x5b40138193016a 0x1e7414988eb0566 0x1f2c0e4831f0142 0xd8c19f87668143)) (q (w 0x213232dc149029a 0x35c18382d30b2a 0x65c32d811b13ca 0x74c107805700a6) (w 0x9c0c980b503b2 0xa4c47582b302da 0x28443888050f3a 0x17740e4829d13aa)))) (q (q (q (w 0x2861a4874d0b6a 0xd9a183c4710841 0x11c424f465b8292 0x238e0d781d2909b) (w 0x162429e84b7896e 0x144c2e58563127a 0x11bc1bb85f70bea 0x46c2118425014a)) (q (w 0x14c4e486290172 0x19e450686b300ae 0xfbc1f489e50d92 0x25ac08d49d5909a) (w 0x11bc437496b83a6 0x2836251856913c3 0x287605c80d90235 0x1092402c9ed1009))) (q (q (w 0x145c25c85411392 0x46445f85690ace 0x74c0eb801300a6 0xc7c32e8a06917f) (w 0x42445f819705ae 0x20143cc85c50526 0x5343d687b10ec6 0x278a32ec5b502ae)) (q (w 0x2832402c9bd109a 0x1974506880513aa 0x16d42ac84990c42 0x762050c0a10e9a) (w 0x21344f2465d809e 0x22fe23b89cc900b 0x1d3a4dec9d706c5 0x1432549c98882)))))))) (q (q (q (q (q (q (q (w 0x27b61ba84c093ab 0x12ec25e817706e9 0x5b405a896a940f 0x120a4b5c8eb0566) (w 0x25aa506c6910dbe 0x2824b5c5c50526 0x1d2a050c74f0882 0xc5448582f506b6)) (q (w 0x27dc4fc40a18142 0x26742ff4a1f8936 0xebc2a0899d8ac2 0x1a14237847708e2) (w 0x288650f832d13ee 0x277c511c5810585 0x2052512c6050c06 0x12742a085d508ee))) (q (q (w 0x289e43886050c06 0x9242da8a1f1442 0x6741634a2184a2 0x2fc0ce8a089453) (w 0x28544fd82c9058a 0x186030898693f7 0x1aac4c3c5d5066d 0x242c50c87489413)) (q (w 0x2884515c14d0e86 0x28863a680a10e9e 0x288651083151215 0x2012516c33f06c5) (w 0x157c2ff85d50d0a 0x201612882490942 0x47a517c32f0c05 0x282518c05301be)))) (q (q (q (w 0x2016510874d100a 0x9241288a1f0939 0x276607289d89443 0x16140bb8a33858e) (w 0x158425d84c113be 0x28d62e08517077e 0xaf414780c90239 0x19240ea81771466)) (q (w 0x15c0e889ec8c93 0x17042ae89df0c92 0x27bc24149df8d66 0x18b436f8a3513be) (w 0x2884512832d0cfe 0x277450f87550b82 0x1d3c3a18a2d0e92 0x5240a6890b0ea6))) (q (q (w 0x92412185dd053a 0x201420d80a104a2 0x17fc172868493bf 0x12842af89f313fa) (w 0x2844f6c2510492 0x38416249df93be 0xc5422087ac81c3 0x28412c880513be)) (q (w 0x201623c88c08143 0x27e41288249144d 0x90c0a4836c93bf 0x27ce24c85590c36) (w 0xd9418f89fd0941 0x94412489f30486 0x27ce24c85590c36 0x258a4f6ca2b13d9))))) (q (q (q (q (w 0x1f1c3df89f98b9a 0x1d6c23c89f693fb 0xbd44fe89ed13be 0x277e128824913e6) (w 0x1eac402c5151009 0x9644ef87b90f62 0x27b634b830493bf 0x27de16f89f38c5a)) (q (w 0x173c16f868513c5 0x27f62f785e70946 0x255628a847912a9 0x72c33f86490585) (w 0x15f42e884bd03a2 0x2844ef4a1f8b02 0xb7c34889ec93bf 0x179c1f483ef0b9e))) (q (q (w 0x14540b885690bde 0x1d4c4f6c47912aa 0x2843ad8349053a 0x173c4e24a2193be) (w 0xb6c3f849c58afa 0x74c0b88305144b 0x17041cb84e9032e 0x281c25384a90f82)) (q (w 0x278c348869f0d5e 0x27144b185e708e6 0x158c1f483ef0a76 0x1f1c3df85150ad2) (w 0x28414e83491442 0x27b43d84a2193be 0x8bc4fe4a2782ae 0x27b40b8856306b2)))) (q (q (q (w 0x1d4c23c89550a2a 0x27b614e875b144e 0x27f4513c47313c9 0xbe4180822f0d0a) (w 0x55c1ad83590ac6 0x1f1c3df87ab0a2a 0x2844ef8a2113da 0x17bc4fb85e693bf)) (q (w 0x186c18f836893db 0x90c2ac84990fe2 0x287c4b182f50292 0x94428a8a2b0836) (w 0x242c3ad829d0492 0x1a14512896293ef 0x92420d89e3138a 0x12841f4851504a2))) (q (q (w 0x14544fe847308f6 0x27dc12482510eb6 0x27de4ef80a10ea6 0x764260805706e9) (w 0x287e512868493fb 0x7bc11783590609 0x1abc4fe8171143e 0x126c4f286910d3e)) (q (w 0x27144b185e708e6 0x15a42b183e907de 0x17442f549638a2a 0x1d6c4b18752938b) (w 0x2844ef841b13ee 0x2302050c74f053a 0x42c4a949638a2a 0x1a24196867c92a7)))))) (q (q (q (q (q (w 0x277e100826113f6 0x279611282270c01 0x27de11282270c09 0x15dc18f85cb1375) (w 0x26ee20283690be6 0x14c08f803503a9 0xfdc34986d293f7 0x14943708688943f)) (q (w 0x8041de8a2184c2 0x1a4437a8524944b 0x28de10083bd146b 0x26ea51cc05703a9) (w 0x5243ab87130c1e 0x26ee18a85b502aa 0x183c297881906d1 0xc544dd87570e86))) (q (q (w 0x26ee485814d0292 0x80451a4a3b8eb6 0x88c51189e4947b 0x15242ff4a23844a) (w 0x29062be84a9147f 0x9840f681fd11d2 0x290e34986890e02 0x984522c62d0d0d)) (q (w 0x292600d84c0948f 0x28ee12180a11475 0x1ae2525c2010a49 0x293600d83750c66) (w 0xb1a4b7c34512dd 0x482527c11f039e 0x5b44874a518036 0xb8433d867e921f)))) (q (q (q (w 0x28ee51d849e94a7 0x295611282230591 0x152452bc4a90b11 0x147c0ff85ee94b3) (w 0x27564ea80c894b7 0x1fc44fb82db148d 0x127c0ab81551022 0x28ee0508a3b14b6)) (q (w 0x48252dc03709b5 0x12f252ec057017e 0x23e41574a5f8952 0x294602b8a5094c3) (w 0x48408f809f0c65 0x1d6a531c1d102ee 0xc5442f4a65862a 0xd452d4a678b6a))) (q (q (w 0x161451284bc94b7 0x47c5278a5503a2 0x29ae1dc837494d3 0x1304536c3bd1495) (w 0x18cc37c86b914d6 0x12a425d4a6f8c52 0x29260bb8a4894e3 0x1bf43118a631471)) (q (w 0x228415b4a398dea 0xa4c53087b90b6a 0x16d418a88ea94c3 0x48405a8a6094e7) (w 0xeb41d583f694c3 0x1e6430787a494eb 0xf0c51a4a778f52 0x28d647484bd03da))))) (q (q (q (q (w 0x29e61df83c30981 0x18a437280b90905 0x105253dc6c90d2a 0x107620e84630146) (w 0x2962510c2011441 0x180c2ff8a53079e 0x175404f86db083a 0x291c08f81210d0e)) (q (w 0xa740fe81d104c2 0x1ac45354a5993ee 0x1524521870108e2 0x15f452885ff079e) (w 0x296452f84bd0982 0x12841dd89f7144a 0x17144c68a609487 0x296602c811f01ae))) (q (q (w 0x21c4301857d1469 0x7540cb82d7063e 0x47c06b8a5902da 0x1284521805907d6) (w 0x171414989f71456 0x28d60508a3b14ee 0x298607280db0c4d 0x5dc130811f0d12)) (q (w 0x293a53ec1fd03a2 0x13042c28a511402 0x27ec53c8a3d097a 0x107c4ef84ba9403) (w 0xb2416386490b0a 0x1a2c0e581d1023a 0x1a2453081fd04c2 0x19260fe817704c2)))) (q (q (q (w 0x152438086b106e9 0x1b9435a83748d17 0x107c34583ad0906 0xb1c0e7811d1492) (w 0x45c16081d4839f 0x15f430185ff039e 0x297c25e84c10b0a 0x5543248a791442)) (q (w 0xf3c2a441cf9446 0x294431485ff0e06 0x13044fd80db0afa 0x29f45348a5f097a) (w 0x12ea324ca23144a 0x2904345ca07083e 0x28e435c870914da 0x1ac61dd81cb14c6))) (q (q (w 0x75450082c110e1 0x39406d86b18d62 0x1641f5811f0242 0x288c0e784a10c92) (w 0x28ec050829d146a 0xa740e78a2a93bf 0x20620e7ca3b0142 0x19245214a018a5e)) (q (w 0x16842fa46498942 0x16d418a8a07856e 0x29643d487991443 0x289602c8121016a) (w 0x2924260841f14dd 0x18b419780f4946b 0x28dc37a88710c9a 0x5b44fd8a3514da))))))) (q (q (q (q (q (q (w 0xfac127846f144a 0x16408f8121013e 0x193407286b08c9b 0xfac08f8121013e) (w 0x27dc250864900b2 0x73c4ef8a3b0142 0x19261e18a3c839f 0x1a4c19087011169)) (q (w 0x12f452f857d102a 0x1a1437e464d94f2 0x11c406446b19496 0x1a2c2be85fe93bf) (w 0x1ae44ef8815079e 0x1ac40f886850c96 0xabc17a83550642 0x47c09080b5013e))) (q (q (w 0xa740b681d102ee 0x12841dd824d048a 0xc8443841f182ae 0x247a345c6b10c92) (w 0x1a2c25e8a5f0afa 0x15f435884bc8d17 0xf3c30285ff0642 0x12840f883bb0d16)) (q (w 0x9140ab8a3b0142 0x28420e7c1cf049a 0xf0c25d41f18642 0x277e2da8a068d17) (w 0x296a503c39709bd 0x29c08e4a258952 0x12d42c48415083a 0x291c17082db0bd2)))) (q (q (q (w 0x55413087f10d0e 0x17344f2847308f2 0xfac51f441d83fa 0x1a340398261011e) (w 0x191c32586db0c7e 0x27540648033144a 0x107408f8121013e 0x11e40fe81d102ee)) (q (w 0x1ce2e689e508f6 0x18c407a832f0fe1 0x6bc33886770cfa 0x292425f82010952) (w 0x48404f89d514a2 0x17344f281d5023e 0xf3c2ff441d93f6 0x7fc2f4463f8942))) (q (q (w 0xcb43f8464b8a3e 0x27940aa8a2b148e 0xb0445a468d8b9a 0x75408f841d033e) (w 0x1a1c380826100b2 0x1a3431f86910d26 0x11ec23c829d00e6 0x173432589e508e6)) (q (w 0x324348864680e7 0x5dc08f8121013e 0xc841aa40c983a2 0x193440a85e5083b) (w 0x1cc0ab863f0192 0x11cc23d8479053a 0x1ce2e6864b13ca 0x73a064c4b50b11))))) (q (q (q (q (w 0x1d4c0508a3b00e6 0x73e029891880e7 0xb6c25ac63f1029 0xd64194835b06b2) (w 0x11cc2f1835b0602 0x282a2f1c35b08f6 0x192e1ac835b05b6 0x27f40d786790d71)) (q (w 0x74c53c89fb14be 0xd6c32581710416 0x5dc02b81d88c97 0x1a3619483588c9b) (w 0x178e14e85e30c96 0x178a325c1cd058d 0x1a4a2f1c359064e 0x27ec0d786710c7e))) (q (q (w 0x74c52f84bd0afa 0xb6c50581710416 0xa74238847708f2 0x178c1ad83590652) (w 0x107c08d46db80e6 0x82c0e984c10582 0x1434d830b02e2 0x11e436d8a0f039e)) (q (w 0xd6416d864d0bc6 0x178e039829d06b6 0x1d3236dc5c505a9 0x281431f48b58882) (w 0x25aa48cc60f0d92 0x29943a4875b0b6a 0x11e42f180730e96 0x24643ab496b916a)))) (q (q (q (w 0x73c3148a650eb6 0x1d6a48cca5d141e 0x25ac3a589190b6a 0x22d423c847708e2) (w 0x178e23780a10bc6 0x180a48cc3d10c09 0x29941b4896b863e 0x183c13f85f50b96)) (q (w 0x29943ad87570e26 0x1d6c2da814902aa 0x178c45a84791216 0xb5a2f1c0a108de) (w 0x5b426049fb8212 0x28162f1849e93fb 0x180a507c2770aed 0x1a641828a3585b6))) (q (q (w 0x179c2f586290416 0x464211857f081e 0x19340ab829d00a6 0xb1416d89e8860b) (w 0x109c47d85870226 0x6644f684b90842 0x23ee0ec817103ae 0x283a4f4c5d50c01)) (q (w 0x242c50249ed8a76 0x1c4c13f89ba941f 0x23ea4ddc75b0eae 0xa74515874d060a) (w 0x55422089bb02ae 0x2842f18a05141e 0x287444f407380e6 0x28652e884d1462)))))) (q (q (q (q (q (w 0xc1636286fb0a45 0x2352039c0730ea5 0x11e424f45e38602 0xda4500857a91f7) (w 0x107617c841c9377 0x2816122824d0d05 0x283e2a681bd09c1 0x2052039c0730e9d)) (q (w 0xd0c0fc4a2b83e2 0x28e63838548946f 0x28ee13f816306d1 0x9fc20281631375) (w 0x14ec2ff49bb8c1e 0x12361da848c947b 0x64a51fc5db0be5 0x29062d788eb0d5a))) (q (q (w 0x28c450e8a5d0c51 0xc1e20683069463 0x1582521c46f093d 0xfc42514a478a32) (w 0x9d413581f887e3 0x292e23c88109493 0x32527c46f1181 0x168c2724a518d5a)) (q (w 0x173c2f3443d887a 0x2986195860494b3 0x26fc1594a638a7a 0x29a610d85f8937f) (w 0x1ca401c5cd1005 0xd144b940738896 0x1ce039874e92e7 0xe3a217c42f056d)))) (q (q (q (w 0x1adc37d4a6d8072 0x29f62918a6f86ee 0xc8c53fc1a50585 0x69e0d382c68647) (w 0x1a0c33f862f13b2 0xf3c1e684d69503 0x25a542c4a11507 0xb3a543c099003e)) (q (w 0x2fc2134a898362 0xbfc2f44a8b86e6 0x18b437a8522951b 0x1432980f2951f) (w 0x26400f8078800b 0x35c166401f812e 0x2a4e29e882a9523 0xae254ac5150ac5))) (q (q (w 0x17c215cc6110b6a 0x29244d94a978a52 0x2a664b8830f134e 0xb324c1c5c31305) (w 0x183c54c4a9b8096 0x2a761f984a29533 0x22ca54fc0cb0019 0x25fc264437d86fa)) (q (w 0x188c35783769167 0xad448081929543 0x2a961e883909547 0x2052553c5350bf1) (w 0x180c1e885430baa 0xaca554c4350c0a 0x13cc2e44aab8b76 0x245c26f4aad8b7a))))) (q (q (q (q (w 0x2abe0a884a0922f 0x1722558c4ad0989 0x8fc4c54ab389fe 0x40c083800c9317) (w 0x16fc4d289b0956b 0x181c5594ab78526 0x11e02381c49567 0x16f427684ad122d)) (q (w 0x2aee2a085fe9573 0x2af606e80e70c65 0x1fd24dec1631379 0x8c40e24abf81c6) (w 0x3a421c4ac1859a 0x2b1625685a89587 0xa2563c3270589 0x2b2615782b3052e))) (q (q (w 0x10c2565c1570235 0xe4c26f4ac99592 0x2b360c482ae89bf 0x4c2567c5c1140d) (w 0x86c0c8413182be 0x2b4e334817e95a3 0x127a56ac4ad112d 0xa1c0704ad782ae)) (q (w 0x2b662d782b281c3 0x1552070c33301c1 0x67c44943e187c2 0x2b6e0aa88c69127) (w 0x11bc56ec149093d 0x2b860a6849e95bf 0xd5254bc5b1152d 0x9ec2bd4ae38296)))) (q (q (q (w 0x28fe2948a3e95cb 0x20c2573c4ad0991 0x16c44bc48318c22 0x2ba6193835292f3) (w 0x2bae2e0839709cd 0x3a4563c287158d 0x2bbe0b684c695db 0x2aca0dcc1b903c9)) (q (w 0x2b442614ab38b5a 0x16462c885a30992 0xd6a568c1b703c9 0x171416b4af182b2) (w 0x24162d5890495e7 0xad257ac1b705a5 0xb4a57bc0d10b76 0x11bc2fc4af98b4a))) (q (q (w 0xa4c2dc82b495f7 0x79257fc18915fb 0xb1a580c4fd00d2 0xa541584b03900e) (w 0x98c4214b058312 0x2c1e2e182ce9087 0x2c2619683311029 0x135c26d822b0351)) (q (w 0x2c36256870c9617 0x18ca587c1170941 0x18d2588c0bb0186 0x7e231ac419019a) (w 0xd141a188a1154e 0x4ce17781329627 0xbbe07488070589 0x17c410f82e903f1))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc1514b158bea 0x2c5e18185ea8de7 0x49a58cc0e3086d 0x74002406b80d6) (w 0xa8c15482870516 0x13c45864b1b883e 0xa8410385ee961b 0xe421c45ef8606)) (q (w 0xe4258ec0f1058e 0xc9c4414b1f879a 0x2c8e19588829643 0x2042592c33d1511) (w 0xacc17a843108de 0x2502593c5bb01a2 0x2c8a594c5bb01a6 0x25dc2184b2381c6))) (q (q (w 0x2cae28984bc92ef 0x10da596c6bf0e05 0x1b5c383482f905e 0x17fc31f854907ee) (w 0x55c250849f0776 0x2cc602c8120965f 0x121e24385370be5 0x281a599c63b00b5)) (q (w 0x8d41ee4a07895a 0x2cde29185e8966b 0x2c1259cc4791019 0x10ea186c5b9061a) (w 0xdec2184b058226 0xa641674b3b8b6e 0x21be17a886e967b 0x1a6a59fc06f024d)))) (q (q (q (w 0x1a6e18483770d6a 0x2522059c12f0165 0x174c2c4412f84ca 0x1ad61dd848284cb) (w 0x18fc1e6857f0869 0x2d0e1f384a09683 0x169421d8967105d 0x170c16682cf01ae)) (q (w 0x24ae23c892a92cf 0x25ca48bc5bd122d 0x16c451f49738b86 0x20c62da8830947f) (w 0x274a1e4c58b0791 0x16ec56449d38b6a 0x12361d8848c9593 0xed624a83b5092d))) (q (q (w 0x1256271859709cd 0x29ca24bc1751089 0x2c06a44e38306 0x11c423b83ae89cf) (w 0x22be25488ae968b 0xb6c04f8a5b11a9 0x74c15282a1044a 0x67c14388ad058e)) (q (w 0x74c0ff82a0968f 0x20b40cf8287168e 0x12a40cf81d5050e 0x5ec152482d82ea) (w 0x68402981d4968f 0x2d2e2df85c89693 0x2d3629782770af5 0x2d2a5a7c0e90fe9))))) (q (q (q (q (w 0x150c3414b518a1a 0xa2c14485ff0c5e 0x146425c82a50b02 0xb6c16e82c296a7) (w 0x1f5c4ff877e96ab 0x3a408e49ff8f3e 0x14bc18c85f696af 0x47c04f8a4c96b3)) (q (w 0x37421b4b5b8242 0x2d7e1c4889e96bb 0x2d863fa843501ba 0x2a841d784750841) (w 0xa3c1634b638c66 0x2394210428f81da 0x6c2f14b6588fa 0x178e21184210bd6))) (q (q (w 0x31631186470189 0x2c0a5b3c1fd0301 0x1fc43ad4b6981d2 0x10da5b6c31f16d7) (w 0xccc4414b6f8b06 0x53c389488381de 0x81c292414f8e86 0x3125b8c4bf0976)) (q (w 0x2dce07480ed01e2 0x159a5bac4630939 0x2aea5bbc2230456 0x3043774b798afe) (w 0x159c1008a1296f7 0x146440a4b7d8ac2 0x2dfe25f84bd0782 0xe425c0c0e3105d)))) (q (q (q (w 0x17ea5c1c6330d86 0x168c21845fb8512 0xeec24f45a38b1e 0xcac57143bb8942) (w 0x15042a287e695c7 0x2e1e3038b50970b 0x2e2631786770359 0x2e2e35a86950dc9)) (q (w 0x2b563e58ad50f99 0xd52503c4ef140d 0x20525c6c32b02a2 0x12841dd8a1f04a6) (w 0x2e3e2df890484a7 0x2e463e581750ef9 0xb4c5c9c1b103f1 0x2e562ca85a10bb6))) (q (q (w 0x2e5e10d820f0ae9 0x1745ccc6230c6d 0x5fc317866a9737 0x19fc33981a8973b) (w 0x2e1e2d58b86973f 0x6945d0c3311159 0x2e96294857a9747 0x17cc2fb85d90915)) (q (w 0x2e9e0ba82a48917 0x2ea60f3802303c1 0x11fa5d5c0c10e99 0x2e725d6c6910dbe) (w 0x2e7615082a30032 0x52c5d7c0e30235 0x2ece0bc82a09763 0x1522062c09f0189)))))) (q (q (q (q (q (w 0x33c4c44bb5844e 0x2bd62e18af4976f 0x2ee614380e90589 0xe425ddc17511b5) (w 0x22b25dec6c90d7e 0x30408e4bbf833e 0x147628e88149783 0x29325e1c19f16d1)) (q (w 0x11c1684bc5816e 0x104c4ea4047859e 0x2f2602c81d6978f 0x2b0a48ac91505ad) (w 0x1312561c2c70b0e 0x1b2c2c448df91be 0x2f3607684369797 0x226a5e7c46f0945))) (q (q (w 0x21d4161489b8296 0x19c4101867c97a3 0x2f562378ad697a7 0x2f5e101820b0979) (w 0x1a125ecc22f1029 0xb3a5edc2f705fa 0x11e44684bdd8b26 0x2e665cc805a91a3)) (q (w 0xac25efc15706b1 0x2a422cdc58b0b36 0x5d452f4a91863e 0x2f8e0cf889497c3) (w 0x25725f2c62f0ced 0x5b41544be788e6 0x146428b881497d3 0x2f160608bc497d7)))) (q (q (q (w 0x2fb605e80b71501 0xa825f7c9d90cfd 0x15142ff4bf18512 0x2fd626a81d497e7) (w 0x2fde0b8824d03b1 0x2fe606e80b90239 0x2fee0bb8373097d 0x6860d0838b1335)) (q (w 0x27a24cdc9d90235 0x2de421a4bfd8642 0x8a40eb4bff879a 0x19fc0ce86289803) (w 0x289e513849e9807 0x30162e882fb0bd1 0x1202603c3bd0a4d 0x2b0a372c6950dca))) (q (q (w 0x2b0e0748031005e 0x6b2604c31f06a9 0xc843414825904a 0xcfc1b54c0b8652) (w 0x2d962058b64981b 0x49a607c3d1075d 0x15f426c46ff8dfe 0x304e29e894b1823)) (q (w 0xc2260ac3cf1029 0xfc260bc62d0d2e 0x8bc26c43f188f6 0x72c1504c198452) (w 0x18a20e5c353115a 0xf442b34c1b8186 0x1af458f8391183b 0x10d406e80e70c4e))))) (q (q (q (q (w 0x47260fc40b0fea 0x75a610c05301ce 0xe440188c238072 0x1af455e8439184b) (w 0x307a613c693075e 0x30a612c84cf0c9a 0x10d4615c0370189 0x762616c40b0fea)) (q (w 0x30a4616801102ee 0x12da614c29d04b2 0x174c4f785890a86 0x189c3498679014a) (w 0xdc61286bd0d86 0x12dc5ff8c1c896f 0xefc3fa84b7886a 0x102c21283730846))) (q (q (w 0x740ec4bff84b2 0x309458f8c1c985f 0x10d401b86330d86 0x2ffa60ec40b0fea) (w 0x1d143a984cf1852 0x30a63178c0a97ff 0x30725ffcbff0ead 0x18ca60ec7f501da)) (q (w 0x80c3414c3181e2 0x764317822905b6 0x39c1ac835b03ae 0x10e2619c113022a) (w 0x30d655e86330716 0xddc35b8c0b0c09 0xb8416e8352986f 0x178452f4c398d02)))) (q (q (q (w 0x30e4185817d0b12 0xb6c5eb866b0d3a 0x28941ac835b0c5e 0x11a20bec4a90226) (w 0x1a2c21042e785ce 0x7c434145e186e2 0x684122824d0c5e 0x30ee23285888d17)) (q (w 0x18bc3748c390902 0x3743fa4c39986a 0xefc14e8c39187b 0x102c21283730846) (w 0x2d8261cc1a10952 0x5c44ae4c3f8816 0x30fa620c95703a6 0xefc61c81a108ea))) (q (q (w 0x102c21283730846 0x30e61e8882a8343 0x54c02e4c43886a 0xdcc61e868a988b) (w 0x1d52345c40b084a 0x1f41cf41a18342 0xf7e1d3809907be 0x6860d0868b0ea9)) (q (w 0x118261ec6e90901 0x1202200c3a70802 0x1b0c3748c25075a 0x309455e87f4984b) (w 0x108c21283bf117a 0x310c6134c258816 0x108c1df8c2508ea 0x133c205842506e6))))))) (q (q (q (q (q (q (w 0x12041d68390984b 0x39c55e86c30dd2 0xe1c200804f023a 0x22f4613c1110866) (w 0xefc1b7841b0b8e 0x102c21283730846 0x17a2623c4f5099e 0x6bc2e881d50972)) (q (w 0x189c31786710d06 0x47409080e706a2 0x914126837317f2 0x12cc170858897f3) (w 0x174417c85e906aa 0x37408b862f0d06 0x14c20083870872 0x13d46238bf9009e))) (q (q (w 0x444219841b0b8e 0x102c212837306de 0x2ffc122824d099e 0x68625881a1184a) (w 0x2f5c2be84a9165d 0xd6c16d830b03d6 0x10d2185c15717be 0x1a2c2508401963e)) (q (w 0x16421184790616 0x1a7455e86c30242 0x46c07380dd0c5e 0x102c212837302ae) (w 0x307c3f78b448617 0x46c55e830b04b2 0x10941b9842302ae 0x35c3fa430b8816)))) (q (q (q (w 0xa7418581a08967 0x7c450241a18e8a 0xc2e073862f1866 0x68405c80bf0fea) (w 0xf3423886c88343 0x128421a83bb093e 0x39c314868b8816 0x147c2f44b2f82ae)) (q (w 0x2d3c0d0874497f3 0x1a0417088748343 0xa7421184650b12 0x102c25487f501ba) (w 0x12fc487858897ff 0x243e05a841f08ca 0xb9e2c082e70d01 0x16d44e5890f04ca))) (q (q (w 0x1622487c40b053a 0x1d6c23a85cf05ce 0x18bc61f8bff121e 0x102c2548bfb0bc2) (w 0x39c06e81a1053a 0x27dc60042e78fea 0x12842ea8337022e 0x177424085ff0c0a)) (q (w 0x2fee1708680921f 0x2ffe2e1833f05a9 0xefc07181a1121d 0x1a8c55e86e90846) (w 0xf441e683ad0c4e 0x39c21283731706 0x10d417387f501ba 0x2ffc3b94c018816))))) (q (q (q (q (w 0x2ffe3f487a90f72 0x2e0c1e88c011056 0x10d40d0842506e6 0x39c06e80d70816) (w 0x300617387f501c6 0x7540ec8223035d 0x243e1e8890e983f 0x2d40d089cb055d)) (q (w 0x189c3388c1f02da 0x300408a80dd017e 0x30963fa80e705ce 0x30945ff8c391705) (w 0x38c1738c01017e 0x10d406b80dd01ce 0x6860d0840b0fea 0x299c539802701a9))) (q (q (w 0x300655e8b4485cf 0x2af431980530239 0x30ce01c81d4984b 0x68261fca670e91) (w 0x274a0d0c745169e 0x1b92623c3150c22 0x1812624c5dd13de 0x312e5a285ff1412)) (q (w 0x7540cd84d51892 0xe245508015003a 0xefc21a80e701ba 0x3a42058423084a) (w 0x2a82624c7f501c6 0xefc626c0e701ba 0x13bc0cb84e4989f 0x313c00a801d03aa)))) (q (q (q (w 0xe1c3d985c3095a 0x1e643d8840b086a 0x10946248c5181d2 0x31263fa840b0846) (w 0x314e2fc85cb0bfd 0x2e96280860d1749 0x1354624882b0f71 0x2a8400a801d03aa)) (q (w 0x1fd407380dd18a2 0x108c21283bf086a 0xd3c3024c498816 0x7540ec84d518a3) (w 0x2a8400a801d14ba 0x19cc126867e98ab 0x75460f81d90446 0x7c46278015003a))) (q (q (w 0x315262bc0e701d2 0x17442f44c55877e 0x19f41d684810ba3 0x1b8436085230722) (w 0x19dc12c824d0dba 0x55c1a882230ce2 0x29740ea8c1f03b2 0x31546278015003a)) (q (w 0x108c21283bf1892 0x374074840b086a 0x2302624c7f501ce 0x2d8c23e84210782) (w 0x75c0f581ae96c7 0x315660f8b670302 0x1d2c185c0dd0615 0x1fd40d08c49017e)))))) (q (q (q (q (q (w 0xdb430887689893 0x1d2462cc315145a 0x135412183491896 0x7540ec81490336) (w 0x2a8400a801d14ba 0x39c06e80e90712 0xefc21a87f501c6 0x312e2058423084a)) (q (w 0xe4458f83ad121d 0x19cc36e86c10d4a 0x7460f86710cee 0x3a46258c4f002a) (w 0x10d43fa80e301ce 0x108c21283bf0692 0x20ac3ad46dd8816 0x1ea44d48772921f))) (q (q (w 0xebc33c8c1e9897 0x11d448784d507a2 0x740ea81971896 0xefc36e8c4f002a) (w 0x3a406b8423084a 0x10d43fa80e301ce 0x2d8c3ad46dd8816 0x19ac62a8389187e)) (q (w 0x454313862f0ce2 0x312436e80b5017e 0x10d407480dd01ce 0x68414e840b0fea) (w 0x19ae61f875a8343 0x1b760ea8b6703ad 0x2a820d0c1a10e89 0x54090490f802a)))) (q (q (q (w 0xa245eb830896c7 0x2d9e3c581750552 0x27bc61fc4d51171 0x2d9c0f88a050d02) (w 0x11945c184a90b12 0x18bc34e8481075a 0x17962f282a896cf 0x11d4624cc39075d)) (q (w 0x39c0748b6718b7 0x1ba42118425077e 0x3742058435184a 0x302c3014b678fea) (w 0x1fd45b38c4e984b 0x2d9e2058423084a 0xa2462ec1ff182d 0x1e2c62fc8fd0552))) (q (q (w 0x318e26a860498c3 0x318421a834f18ae 0x102c21284230fea 0x16044b54c578446) (w 0x1e2c3cc88fd059a 0x31961a787f098c3 0x7640cb8c5718c2 0x5400e8a5d03aa)) (q (w 0x102c2128b6706e6 0x2d9e3fa80e901ae 0x30405f830b0f15 0xc2e0d087f516ce) (w 0xaa410582890611 0x1d1c5bd817511fa 0x374317869d0692 0x1fd462787f501ce))))) (q (q (q (q (w 0x2d9e2058423084a 0x2d9c23a83bf1891 0x1fd455e8423084a 0xcda5b3c40b086a) (w 0x1fc416d8b7b845e 0x2d9a624c8111056 0x317c3a34b67921a 0x135460f4c4f8692)) (q (w 0x316c33c882b18af 0x316e0ea840b086a 0x317e41583d11029 0x313a630c3891029) (w 0x7540ec822318b6 0x108c21283bf003a 0xc2c5b380bf00ae 0x102c3fa80e901ce))) (q (q (w 0x18bc340430b8342 0x2df433c8c568d03 0x26725b3c1d5075e 0x2c3c60f4c4f87a2) (w 0x2d143388b61079a 0xdcc0ba8abd0c4e 0x1fd407380dd01d2 0x11dc2388425086a)) (q (w 0x2c3e20580c10846 0xa240ff8223182d 0x23f415481d503b2 0x4840ab8c4d003a) (w 0x11dc23c8b0f121e 0x1d1c0608423084a 0x102c3fa80dd01ce 0xaa20d0c1a10616)))) (q (q (q (w 0x303a185c2fd02f2 0x302c301860508ca 0x2af4607c62f161f 0xefc06083730616) (w 0x1d12626c0e701ba 0x8bc62f41a18342 0x311262bc82b0fe2 0x10e408e811b0062)) (q (w 0x1522622c63b157a 0x1b043838a05096e 0x2942c484a90722 0x20dc49f8329000a) (w 0xdc0f8860313de 0x11943a583ad086a 0xefc3fa81a10816 0xc045fc44b786e6))) (q (q (w 0x316e0b881d297f3 0x19dc5878a05035e 0x264c3eb4b0f83e2 0xc7c193845b0f3e) (w 0x1b941e883890c0a 0x10d41df80d71066 0xe42419c7f50816 0x18cc35f80a514ae)) (q (w 0x17341e883af0d92 0x1e3a52bc0371056 0x295c4198c5f88b6 0xefc0d084b70e4e) (w 0xdcc3fa84350846 0x1ca225bc40b084a 0x70454f483381f6 0x1cdc6238740953f)))))))) (q (q (q (q (q (q (q (w 0x27fa623c4b10e5a 0x27fe267870f0a7a 0x170c16989bf153d 0x2aa254fc29310be) (w 0x94434183ad065a 0x30743178b8313ee 0x1f5c54f879f01da 0x274c30787d913fe)) (q (w 0x116c3ee85b5062a 0x102c21a803701ae 0x317c1b984b10fea 0x295a4ffc1a1188e) (w 0x1fd425b89ff08ea 0x108c1df846f086a 0x12de205842506e6 0x27bc1c884d10b11))) (q (q (w 0x12044ffc3ad08ca 0x1acc35d86e30903 0x2a841bb80a50d5e 0x102c21a8037077e) (w 0x100c5d246e38fea 0x95c12c87110e7a 0x5400e81d90486 0x1ce439b87410dc6)) (q (w 0x74c26a81ae8807 0x17a41d782070cf2 0x7ac126830107a2 0x315c41588390b9a) (w 0xefc0f8840308ea 0x1fd42058435006e 0x100e2058423084a 0x237439781651065)))) (q (q (q (w 0x14ec18f84e905aa 0x252c2ff86030e76 0x213c29a873d03f2 0x16742e585db0bee) (w 0xc5441886110b2a 0x20ce2058435070e 0x5400e8bf51779 0x11d441583d11152)) (q (w 0x35c419874111bb 0x10d401b83bf08de 0x1ce439687f50816 0x109439b84030e62) (w 0x1eca201c40b0846 0xb4c18f85c318c6 0x20ce0cb8293059a 0x1ecc277887d0929))) (q (q (w 0x20cc3cc82c1033e 0xe1c06b878b0f62 0x20ce0cb840b086a 0x19ec0d789ff18c1) (w 0x19ee33e86710cfe 0xc9c4498aa50c09 0x93450286c10cf6 0x754111883303e2)) (q (w 0xc00a801d03b2 0x10d401b83bf0dc6 0xefc46e87f50816 0x1fd42058435006e) (w 0x162436086ce8cf7 0x1b8e1d684650722 0x2a82419c18103a5 0x21f6487819f114a))))) (q (q (q (q (w 0x102c211867b0849 0x134c36e467b896e 0x119435c85890cda 0x2a844548377014a) (w 0x1ea2269c037077e 0xdb418a88f91332 0x184430c87ec9127 0x213a449c1691126)) (q (w 0x1f743ec83150c1e 0xfd2449c8930faa 0xfd60ec8b6704b6 0xfd4449c89318bd) (w 0x13544f786910da2 0x740ec81d50486 0xefc23780d709a6 0x10d41c487f5006e))) (q (q (w 0x13444f743f58816 0x22a405284650b12 0xe241fa8015121e 0x102c21a8037077e) (w 0x19b462a43f58fea 0xddc35786b90cde 0x944293856089a7 0xe4458f83d11126)) (q (w 0x19c433b86e10d82 0x740ec8c1f0486 0xefc23780d709a6 0x2a7c3eb46d1806e) (w 0x20c42da83150f3e 0x172c62f834917fe 0x3ac35784ab0b12 0x544878377014a)))) (q (q (q (w 0x11bc06b83f50da2 0x102c21a8037077e 0x24645de43f58fea 0x75416082bf0dc6) (w 0x21f44878aa1003a 0xfd41df803701da 0xafe3fa840b086a 0xfd618a861106d9)) (q (w 0x1afc00e8bf50721 0x20ac1e886c91152 0x1fd42058435006e 0x1b4615f8475077e) (w 0x1b4400a8c391151 0x100c33d82bf08ea 0x108c21283bf0342 0xafe25b840b086a))) (q (q (w 0x1c9a201c633181d 0x314425044b78342 0x91440a83cd07a2 0x66c40a467b83e2) (w 0xca44a646d18712 0x1b445de83d10c0a 0x7c45fb867b03ae 0x5c40ea46e18e96)) (q (w 0xcc419682c10d06 0x18bc5a283d10c0a 0xdc37080ed0c66 0x11c43fa840b086a) (w 0x19ee126867a8dc3 0x18ec5eb8af100b5 0xe246208b450da2 0x2c3a371c4710952)))))) (q (q (q (q (q (w 0xca402d863b0c72 0xf44250860502b2 0x19ec3718bbd079a 0x10d401b874b03e2) (w 0x1b8423887f50816 0xb0462d867e80b7 0x18140468331065a 0x2d141e683d10942)) (q (w 0x3b45cc86330c52 0x10d401b86e100b6 0xdcc1df87f50816 0xc079405b8342) (w 0x2365a288a90cae 0xf440ea82c10c09 0x243c5508bbd003a 0x18ee01b80ed10fa))) (q (q (w 0x23623883bf0119 0xddc2698b330d71 0x195e00a8c2e89a7 0xf34250815909a6) (w 0x19ec44e808d0fde 0xefc238863b006e 0x1d2c3fa840b086a 0x2ef202dc1a100b6)) (q (w 0x5c4474467b87a2 0x13542a3895d1882 0x66c19b46e18952 0x175437089570c0a) (w 0x12a405280eb0b12 0x2d145de86ab0c66 0x1b8623880370816 0x1b8e3a489930ea9)))) (q (q (q (w 0x1fbc1e88605063e 0x102c21a80d70dc2 0x90c62d46e18692 0xcc416083630cfe) (w 0x18140a4831f065a 0x2d141e683d10942 0x1b8407686330c52 0x102c21a803714ca)) (q (w 0xdcc3fa874708f2 0xa02370c05b077e 0xcdc30782150442 0xb94629836706c6) (w 0x2242da8149063e 0x2ffc25086050bfe 0xf341e886a109a6 0x22a407586af0fde))) (q (q (w 0xdc06b8aa106ee 0x22621a863b0692 0x2ef210ac2cd0e91 0xc7c30283d109aa) (w 0x740ea8197042a 0x35c5328089002a 0x1d1c21a80370c76 0x1fd40d0805b0dc2)) (q (w 0x11c41df846f0816 0x108c21282bf08f2 0x265442e405b8816 0x70427240899826) (w 0x17d445b8366842b 0x172c4b582d08503 0xcf40fc42bf8b2a 0x18ee16884d38672))))) (q (q (q (q (w 0x17dc4ef851313f9 0x1b861e68c4e8d43 0x21f6008801903b1 0x224e1e683d10ac1) (w 0x30aa123c2470cfd 0x1fd421084350036 0xbf415448a58816 0xd2c43a48b782de)) (q (w 0x7415282a903b2 0x22dc1df8403002a 0x7fc15448dd884a 0x175451748e982de) (w 0x23a44fb867e9233 0x25ae2e983ae929b 0x277e302860307a2 0x7642c28bd7121d))) (q (q (w 0x19fc0b782a50552 0x24644a689df066a 0x18a42118425077e 0x102c21a80370c66) (w 0x10d401b80050fea 0x22a24a6c7f50816 0x27f61c4853d13de 0x1bb4517c345146d)) (q (w 0x174c1e886e4946f 0x2a8252bc6030c0a 0xdc076884502ea 0x10941df87f5086a) (w 0x21140b9840b0846 0x2a962a18604953f 0x2842578c32d13d1 0x5bc2664b0f865a)))) (q (q (q (w 0x116c25b44cd850e 0xa94145894c896f 0x102c212817506e6 0x13360ba84cc9667) (w 0xc2225bc4b70ea1 0x1a5c60f84d51056 0x23a433f862d0ce6 0x7540ec82890446)) (q (w 0x5cc00a82a50552 0x10943fa8435006e 0xcc433f48e98816 0x1cba5b3c7f10606) (w 0x1b125d2c72d14ce 0x21d42ff8bfb07a2 0x1fbc60f4bf58b02 0x193c32986930cea))) (q (q (w 0x1b443398c1e8c9f 0x1282329c1d50cfe 0x287c30286758272 0x19d2368c7ef09aa) (w 0x1a4c33ac9df079a 0x1b4460f86710cf2 0x24643298251049e 0x27dc23b864f01e6)) (q (w 0x21f40ea8421060e 0x30b4008801b0032 0x27c2058435006e 0x1c1c5da464f8fea) (w 0x175434286c504a2 0x181430189df07a2 0x27dc160819f08ee 0x21f40ea8421060e))))))) (q (q (q (q (q (q (w 0x30b4008801b0032 0x1fd40d0805b0c9e 0x16e25b840b086a 0x28d2327c7ef1151) (w 0x11c45de46538baa 0x30dc34d46d188ee 0x193c32986d107a2 0x5bc4a6828b0546)) (q (w 0x1fd421a803702e6 0x2ccc23b8471084a 0x193e205842308f2 0xa2c46e88e91299) (w 0xdc211864f054a 0x193e3fa840b086a 0x19d623b86751689 0x127409c83b913bd))) (q (q (w 0x1433a8421093e 0x193c06180bb1622 0x1fd42058435006e 0xc240ff81d28c9f) (w 0x2e0a160c3270582 0x2efc302869b87a2 0x13341508b670582 0x30c3148699161e)) (q (w 0x193c14380ed153e 0x10d401b81a100b6 0x16e25b87f50816 0x15920d0c3cd0941) (w 0xb0612481d70456 0x12de12882490cfd 0x1b222b2c3c30a4d 0x91a327c47d08ea)))) (q (q (q (w 0x14042634247849e 0x2e640ea424f8a52 0x18a433f82470446 0x1a6617d8bf0848f) (w 0x91e4e8824703a5 0x108c21283bf1541 0xbd45f489aa8da3 0x1d0a46ec529109e)) (q (w 0xc4619416182c2 0xd401681d491d3 0x1c9a474c8e90872 0x66c26e494d9096) (w 0x1ebc539878e8337 0x130a4e8c7dd0f3e 0x13ac2614a358b3a 0x80c4714a9f895a))) (q (q (w 0x2cce04f800491c7 0x208c39b81650e51 0x2e660b4875096cf 0x16a30cc6191309) (w 0x8a441a405b8392 0x177c32049858456 0x19062a6896e8bbf 0xeba4b7c52f0c41)) (q (w 0x108405c8371186a 0x2a2e2058a8b0846 0x2ed63a581630e25 0x2c4458ec2871639) (w 0x1d440b28742977f 0x2fc6187884297d3 0x121a5fdc15f0e85 0x210c42d830d0bb6))))) (q (q (q (q (w 0xfd442482630dd6 0x210a1fac5b5062a 0x121e1b683670672 0xc3c4d388431365) (w 0x162c42046eb890e 0x26ce2058bbe9083 0x10e25dfc4b902fd 0x2af408f86330062)) (q (w 0x10e620581570172 0x22ca607c5810541 0xbf434148b38a12 0x40c0064c1d85ee) (w 0x1cdc060878e9857 0x303e60785ea985b 0x1c9a0a9c1530e25 0x30439c490d921a))) (q (q (w 0xe4c3fc47918f22 0x5843a8439387f6 0xfee05f843882c3 0x9f613e850f03cd) (w 0x215221cc051023d 0x9c40fc47f981fe 0x143c0f1827184ce 0x1ee442b800c90ab)) (q (w 0x1d82617c7870ee6 0x7f40484c3382ca 0x6244754205840a 0x2fc46064c358b72) (w 0x2af45b1842497e3 0x2cca1fdc40b07f6 0x203424f80c302a2 0x1fd42058435006e)))) (q (q (q (w 0x102c4528422981b 0x30de28783a6914b 0x2d424f8149167d 0x31063fa80d7101a) (w 0x14640bc82550419 0x16242eb867f05fa 0xfdc19184a900e2 0x2e0c1d782870c7a)) (q (w 0x30343148aa10db2 0x6c58883b9079a 0x10844528159013e 0xdc24f880d093a) (w 0x1c63fa840b086a 0x22ca2ebc2170bed 0x38c3a1463d8312 0x173e2e784688db3))) (q (q (w 0x2eca452c01d0da1 0x11e462048b385fa 0x127c1fd8b449543 0xa4c57a43fb82ae) (w 0x2bd42d2870c9767 0x1d12623c4fd181b 0x8a40d64c4f80b6 0x1cc45d2874098a3)) (q (w 0x2af41e683ae974b 0x2fc250884d0776 0x12642304c558226 0x118620d85c70866) (w 0x2c1a62bcb4f0e4d 0x30cc3cf4c5b836e 0x205c5338c339002 0xfd262fc14916ce)))))) (q (q (q (q (q (w 0x1cdc3a083f58c22 0x1e7c53387dc98c3 0x18ec0818c2e98c7 0xae43b987a90526) (w 0xabc4208183030e 0x162c4a08c2e8573 0xa4c62582cf0206 0x1dcc3d4833d0362)) (q (w 0xae615c831511f2 0x317c6308b4f18c6 0xbcc5c9494180b6 0x20c2179c8191352) (w 0x2e541798769094a 0x138c17380ab015a 0x30cc18a841b0526 0xbce0a48b67102e))) (q (q (w 0x3442180ad1075 0xa4c62c8315030e 0x1f744e88857067e 0x1ea2056c7690f3e) (w 0x2fc424344a587ea 0x1a943278c48890f 0x27c39380bf0c52 0x17fc1e887f5006e)) (q (w 0x1a9620584350b9a 0xb540d888f91081 0x1a94071872f059a 0x35c3f8831f016a) (w 0xae2352cc570fea 0x2e9455f8c6317d2 0x2d9a15cc0b500b6 0x205e5a78c6101f6)))) (q (q (q (w 0x313c23086a50572 0x162426886ce8573 0x194c2e882e10bbe 0x2ef2170c5cd0bfe) (w 0x2fd42e8c58909a2 0x8bc01b833701d6 0x17fc1e886c50d52 0x17422efc40b086a)) (q (w 0x1b1417085df057a 0x10d42ff803707a2 0x1fd423e8475084a 0x102c2e687f1101a) (w 0x17460cb8c12857b 0x1fd406b8bff1352 0x18641fa87ed0ee6 0x250417980ad094a))) (q (q (w 0xae415e8c4f08c2 0xbce55f8ba4815b 0x1cec2f984a91655 0x2ac39c8bb3172a) (w 0x138c1738c3502da 0x16d418a861114e6 0x106c39b87410e5e 0x313c05682f3157e)) (q (w 0x205c15c82bd08c2 0x118462782b9057a 0x22845178866815b 0x79a173c3190573) (w 0x2b43a5427184e2 0x18440b28486815b 0x59455f875e82cb 0x1e2448682bd0f2e))))) (w 0x1e3c3c5872d169e 0x2b66278461015a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16321605477540953080250372),(15,62871669684270893737582734),(20,108312969494662),(34,532369531816794499237045960839),(35,74357424264358147099312296),(38,59848580340445931772117127),(45,66526292647977),(48,7674638256169192398983),(53,720660063086346385),(56,3579082729299831693336),(57,8412530502476195242009),(68,100615381196903),(70,136129065544298844013192042085455392595974),(80,240186060173064955812898922521),(86,5608355181797076107316),(89,63475505413779753958277267),(98,1918569482702643314692),(100,4501496501875354517541),(112,30240126787609),(123,87421443301508),(125,47834460512287),(151,62870599741582824055120008),(152,8043649699386536173714),(153,119859586490514),(167,86871083065377),(169,79169199546393),(176,88520954478622),(190,9409543089573630755317315991699625297100285296644),(205,495452588557590569),(208,53331616129056),(211,463901001544548359),(220,8560329674634894049415),(229,19647332235249081842548777),(231,247720521641435143),(248,532539),(250,9003038032051945513128),(251,138551351550127),(258,2951681734118866010120),(266,74357498236005667501957255),(291,2089231803520375968696202218749956),(295,1139543212245418148),(297,2271870063180317377425942600073248),(306,53882177339442),(312,8892375580907477975176),(318,1085460430070096008),(320,77380587606836832525320352),(327,47832447107091),(328,14351828127814722674706),(343,103366241058964),(348,626454788375702787407054364822),(350,4612077878328508710932),(351,138000991666326),(352,4169450593401734242312),(358,104465886920854),(362,1107989974220185750),(368,1000293334105913951196916736059),(371,76471531784143406464491670),(375,47832917008409),(386,33853944789827131569438764),(387,53332421550148),(389,454899300049461268),(390,1031430430090764457),(401,463906499438460975),(402,391848905400533023),(419,74357940782199410422628500),(446,959375034069352613),(457,8523328114940160647304),(471,224306412503116),(474,123160269340830),(477,6510190624),(483,633901471333153050184327233708),(484,77380587620358628872519861),(489,5839118351),(490,9445818439365111021737),(494,131957435981998),(495,38552277361872608387087029389998825608),(496,131957436178606),(504,563003284902903825),(509,29319661241972436590862359),(512,12027736551054878842886),(513,230279819517383825718555754500),(522,14351972260597132320786),(526,68723839295520),(535,604181540181999570305777287332),(540,144128933447737351),(542,609136625549340423124380074134),(576,57828030189212778309782607866917961734),(581,633901773675279406685503455420),(582,138553499295951),(586,1071984270166769830),(587,454893802491289620),(597,213861857525859),(601,10134151253),(602,302086689357514680561196957728),(603,1783487578738401321),(611,1062977070777794724),(614,143617669242663352779558404100),(617,106115691372716),(623,9076870068535266394319),(625,9334921796642577686697),(627,954846693886582916),(654,309519165997544756920166334510),(668,184665178586136593),(690,13429788191944442880044),(712,70126147096801536703266948),(717,135802303979684),(721,1022438075987951764),(743,563000537063768090),(744,11208106087),(747,9445872506202152607909),(752,454917444139106381),(753,20771662115917615945649282286008549382),(754,4612176961917619044372),(758,130300517253180),(759,563000534513369133),(763,1153060608667254972),(765,382838957635182617),(785,213856219611140),(786,14351814601070975533060),(787,216055242866692),(788,218254266122244),(789,50583239548948),(790,213858904293420),(791,222652312633348),(792,3318039),(793,224851335888900),(794,959366236768223379),(796,3318025),(797,9076667379610442629270),(798,9003042540049216643220),(799,67076719501344),(800,596756921153937098066739060881),(801,3186959),(804,37480832969669508069965873),(805,2029367050631890780169),(806,454889953395154949),(807,1783494178157273166),(808,3252503),(809,499771),(810,633901773896568258178059108436),(811,37936372719621),(812,3186971),(813,1153027620231151649),(814,75319768064036),(815,3318043),(816,3350811),(820,3252517),(821,869294243817947190),(822,3350821),(823,3186983),(825,3252519),(826,123314012687923974827663383),(828,3350823),(829,4095636601008636354566),(830,216057927548972),(831,217707194990636),(832,17531416866987303042596868),(833,222105241501740),(834,224854020571180),(837,1783478784591831072),(838,35737349513248),(840,213861052039244),(841,216060075294796),(842,220458121805900),(844,68723436593188),(845,4095636590559383044100),(847,3350845),(848,633901772789619494721535385668),(853,3350847),(854,1121499673590669445),(856,307042983687456031321362907180),(857,3252549),(858,12839492372788973043793),(859,3318085),(861,3187015),(863,3252551),(864,3318087),(866,222657145061452),(867,14647120165776485146642),(868,217709342736460),(869,218259904036963),(870,224307217989731),(872,30226281806164425760096260),(874,3285329),(875,3318097),(876,86867257270295),(877,968378385771700374),(878,88255274414892394825711620),(880,76473561092628545259823175),(881,855783445069873206),(882,4575224926977527496780),(883,3318109),(885,9445872482560169549984),(886,1040435979809554582),(887,486444288650321940),(888,454900949786730537),(889,18135842856281024290144260),(891,18135842856281025699545094),(895,4949472498659382851993402667614356),(898,486444289120182308),(901,8560329705973257527462),(902,8560329705973257527465),(903,824241202765029477),(968,8412526029114077519893),(1015,56630687973455),(1016,1024062),(1017,8389058591),(1018,5839167510),(1019,679998),(1020,855784545856987271),(1021,382838957366747161),(1022,382835107532316694),(1023,1071984270166614182),(1024,391843406298685460),(1025,68727060881470),(1026,563012082607071317),(1027,5838888982),(1028,34088551882774),(1029,47832447229983),(1030,50583374045204),(1031,99516071190662),(1032,8389361724),(1033,47833453682713),(1034,3320765255823988736044),(1036,106115691282591),(1037,10268639316),(1038,8053751832),(1039,8053850136),(1040,33854018585810625662386222),(1041,869283249036984350),(1042,30829748429675369062522886),(1043,105563384610880),(1044,9076843046387410722982),(1045,1024110),(1046,463926290647785513),(1047,7382687766),(1049,722987208006830026910370938884),(1050,8389509182),(1051,8187813943),(1052,8389140535),(1054,837769048171552933),(1055,84122639433780),(1056,135802303979668),(1057,106115355779241),(1058,30240126828564),(1059,35737819283488),(1060,9445818439364976648352),(1061,1253472),(1062,53332421550112),(1063,9445872508951536042172),(1064,117110136283270),(1065,9445872513898734166197),(1066,8892168405978568753288),(1067,869295344739147911),(1068,35738154696735),(1069,77380587606836832189685934),(1070,7584145470),(1071,1098981675453816980),(1072,105015844151461),(1073,100617327526020),(1074,8781695141206178586793),(1075,855784546259771542),(1076,62129655570512),(1077,9297843613625530097688),(1078,8892375584755768656008),(1079,1153060607592603709),(1080,745534),(1081,8486452634044358377606),(1082,507955),(1083,46733808001044),(1084,127005405552775),(1085,131407076188334),(1086,26391030702085),(1087,67623522172948),(1088,77380587593332631719485609),(1089,5838921759),(1090,968374537145335958),(1091,9445818464102981640328),(1092,100615582834820),(1093,1085473624411127944),(1094,35738154885152),(1095,32989040254996),(1096,8389492796),(1097,62129655373895),(1098,35737819324454),(1099,1044961022799683748),(1100,117112150016204),(1101,35737349382169),(1102,53330676416543),(1103,3320765255821304053764),(1104,139100905971886),(1105,110620845065366719391342655),(1106,247613700556319662654749818886),(1107,32989040255012),(1108,3689754181594427990020),(1109,76473561146694288360972484),(1110,34088551882790),(1111,463926291520200745),(1112,103916332499109),(1113,454899300049502253),(1114,1761364),(1115,292763115857453076),(1116,454892702644117542),(1117,100617327853740),(1118,5839167558),(1119,508960089911697440),(1120,8389492828),(1121,486444289657053225),(1122,47833453879321),(1123,62128916791313),(1124,16712114228),(1125,1153058410315186405),(1126,1153058409375260853),(1127,67626139820052),(1128,4612122914324849532953),(1129,563003285440045109),(1130,2140029502323630850052),(1131,15503777878),(1132,1153027620096827559),(1133,414377898519330836),(1134,633901773564567414845756317716),(1135,604186074354943536044875022504),(1136,33854018585804027250196524),(1137,5963280981679716535897700746731526),(1138,563017029805252677),(1139,9076653868811292082326),(1140,391858250309730311),(1141,1098981675453816996),(1142,604184562976222496840935071894),(1143,382836208453320729),(1144,9003042535651304448173),(1145,67623992074260),(1146,563009333223923732),(1147,141303956250688),(1148,106115557138606),(1149,68725986992160),(1150,382835108740366361),(1151,1080990366486618164),(1152,1098977826827509908),(1153,3136194219649335025689),(1154,1139547611433148648),(1155,1139547611433074881),(1156,141304224751728),(1157,105559626096665),(1158,98966247743509),(1159,3689691126247949672454),(1160,9335097462319832473764),(1161,4612122915425703338009),(1162,74356280566225577107046487),(1163,1121527164670107874),(1164,483359),(1165,141304224751680),(1166,9224227824150620070042),(1167,4501510013223724130348),(1168,30240126844950),(1169,1153058410180968679),(1170,139103053717710),(1171,563017031214735452),(1172,238708374114467845),(1173,4612122914324513988628),(1174,68725987041312),(1175,53332488495135),(1176,563017030140862524),(1177,33551713343925724385755180),(1178,116556621946973),(1179,563017031214342189),(1180,76171329511625752231428244),(1181,1157563657733275761),(1182,8188207151),(1183,8187813919),(1185,9334876759545986842757),(1186,954846694020915332),(1187,824251651749724292),(1188,62870636662092569238446216),(1189,8188207207),(1190,786456),(1191,105565935476894),(1192,963857191877664901),(1193,118209782145156),(1194,4612194980717128228900),(1195,60480052568102),(1196,1107994922022486151),(1197,9002857885317668724870),(1198,4095641104608263618604),(1199,62129655570480),(1200,1080947480902557720),(1201,68727060865116),(1202,9076870067985174544455),(1203,1040435979809505367),(1204,1564797),(1205,224308627095628),(1206,1153027620096696465),(1207,77682819079764236257722541),(1208,9445818439364976763040),(1209,1040432131183337631),(1210,9445602263833748177041),(1211,604181237950603191448037507108),(1212,9445872513900143747260),(1213,1080990368634101844),(1214,124807187701924),(1215,124806717800596),(1216,1085473625753428145),(1217,1040432131183132807),(1218,8388993063),(1219,96114140846670166331080734),(1220,1031423832416747653),(1221,1108016912255041711),(1222,1107986125795221654),(1223,9335183005420965167254),(1224,1040435979809603759),(1225,1040435979809628310),(1226,100615380787239),(1227,454896551270432809),(1228,9445602261084432236694),(1229,14646962510098753290244),(1230,76473561092628545260077136),(1231,8389140511),(1232,9445746381770133438623),(1233,116558434312327),(1234,9076653868811560345735),(1235,139101174472878),(1237,77380587570812985120686244),(1238,77380587606836832189661356),(1239,1121499673590669476),(1240,1121500773102297238),(1241,15089828512194930057237),(1242,9445872513898734125235),(1243,9003002017000365129797),(1244,553998283530739753),(1245,76473450466210052343849105),(1246,7121298999747663880337),(1247,1098981675319574661),(1248,77380587534764394274947232),(1249,1747442840008957956),(1250,68725651243067),(1251,508942496047636512),(1252,1744982),(1253,139100905971776),(1254,508960090381459488),(1255,382843355748802580),(1257,77380587534779238151790760),(1258,3099287203109908037636),(1259,106115355779217),(1260,1787959290313760772),(1261,869298093987987519),(1262,508963389520142377),(1263,224305472921662),(1264,1153060605445120093),(1265,1837530776884428881),(1266,8187682863),(1267,25993897505195122300600324),(1268,7382483003),(1269,34155733477832071730741252),(1270,77380144848943668064821359),(1271,901211),(1272,1837530777756901457),(1273,2361457992901419450412),(1274,508967237811044429),(1275,401455),(1276,68727060865084),(1277,74356870862035935812698271),(1278,279805582408091688524149465092),(1279,98530885802862638547746822),(1280,9335137999112310874271),(1281,3691241497),(1282,1819489987478298665),(1283,1108016365720871127),(1284,123617203242902980055646238),(1285,4575067281746565644332),(1286,4575211414528975290444),(1287,74357830281905344559374511),(1288,507963),(1289,37480722248671019093557292),(1290,34088551653395),(1291,9076766464300138512543),(1292,968380035039142047),(1293,15089576277628300705796),(1294,382823562593116179),(1295,4132476041012858945552),(1296,77380587498735597255950484),(1297,3691388975),(1298,56631627014151),(1299,1837537375027994656),(1300,247725470047715335),(1301,3320765255824458498092),(1302,7121289989798958989471),(1303,105015642783903),(1304,14647097623035846582297),(1305,14646962519995230396420),(1306,9261364533069216522436),(1307,1040432130780553366),(1308,14905473675745324285998),(1309,77380144655278989489987729),(1310,1958010),(1311,9445872508951535780027),(1312,75264044833085625088704680),(1313,14831853600),(1314,167679415926828),(1315,508967237811044397),(1316,132504104681649),(1317,68725986992188),(1318,3099395315889445421062),(1319,14832083052),(1320,9187325326054764200070),(1321,19042574141505591390339090),(1322,30239858483222),(1323,4575224926976587915326),(1324,68726725247067),(1325,56631425687559),(1326,382828510462550021),(1327,59380540940324),(1328,7382507551),(1329,62129319714847),(1330,106115557138556),(1331,1139516820879220884),(1332,76473782561661418051313829),(1333,1459212464192790532),(1334,1468220762757849127),(1335,1643868844672458756),(1336,59380540940356),(1337,1139516820879220900),(1338,1513271053555212304),(1339,9482446177196128600118),(1340,55531578957860),(1341,2515249074903823188992562502352900),(1342,33853944789819434383802372),(1343,463904850171019311),(1344,2089231806845254059076751080964100),(1345,56631426162767),(1346,463924644199129120),(1347,7674638256168252850309),(1348,9076653868811560542377),(1349,255046176864339887379362463769),(1350,563017030878896181),(1351,33853944789819433645621292),(1352,100616454529047),(1353,8389533799),(1354,563012083211083824),(1355,9445872513900143747292),(1356,1139543209829392544),(1357,896320791733518471),(1358,508960090381090833),(1359,9003096605238333579460),(1360,6235688616382803140693),(1361,73752887527039391577047172),(1362,7583809583),(1363,76473782561666368001245357),(1364,34155475209904794563493932),(1365,959370086871089300),(1366,1153058410181042407),(1367,53331683188767),(1368,9003074085041173471396),(1369,1139547611433148645),(1370,100615985488004),(1371,1121500773102297223),(1372,136905171460325),(1373,8188207183),(1374,1842020078028251140),(1376,69520245214845237038596230),(1377,391843405828792327),(1378,75566940623003906559590578),(1379,35737819324438),(1380,66498779337639292866560134),(1381,436884899660742676),(1382,1031427680908943508),(1383,1071984270166999255),(1384,8560329682331811217544),(1385,14647165178680061501444),(1386,70125593703468927250366550),(1387,53332488495129),(1388,1121499673456427156),(1389,62128916733969),(1390,10805321820),(1391,14832377953),(1392,53332488216601),(1393,35738154688537),(1394,77380144848956864553558185),(1395,9003056070092773687460),(1396,35738154885168),(1397,1071984270166909094),(1398,391848905400557593),(1399,1062977070777794597),(1400,7382458423),(1401,7932955736241568268438),(1402,1040432131183288470),(1403,959366238378950809),(1404,1108010315185176726),(1405,9335178535360133562461),(1406,1031424932129833108),(1407,1031424932129874068),(1408,1040424433796546693),(1409,47832447107094),(1410,391851652703002645),(1411,1040435979809603750),(1412,3320765255824324354092),(1413,88859848212345678522023942),(1414,1040457421293019305),(1415,483383),(1416,1842018980395655174),(1417,5132068673496439903571176433557663),(1418,77380587633871626241040558),(1419,563017029805056045),(1420,47834258989081),(1421,1886474563802468100422300166447110),(1422,391858251249393671),(1423,1468229559052197894),(1424,47833118334998),(1425,47833118138393),(1426,9076667379610442653865),(1427,64383048409795006278344829),(1428,959366238378991749),(1429,130298906689572),(1430,3006791),(1431,240186664894179631766821814276),(1432,184665178586120209),(1433,16321605477540953281576964),(1434,131957435982001),(1435,901258132033129809412350246956),(1436,563003285574426644),(1437,1031445275242807444),(1438,1107989974488637606),(1439,761196308224721044),(1440,436896998047211552),(1441,14026547232),(1442,1837521980522930254),(1443,454892702778163205),(1444,463893304023654407),(1445,1153058410180968631),(1446,77380587593332631719485585),(1447,47834460512281),(1448,9445854496203099005097),(1449,279807395833633521174231171076),(1450,33539064520742),(1451,391843405828882440),(1452,9445872508950931742893),(1453,25390246427772384673071110),(1454,47834258939923),(1455,255042852133805447216663412740),(1456,2089311044680466314563716462460932),(1457,310765968152494085),(1458,563017029469773901),(1460,47832447107097),(1461,2064446),(1462,2064575),(1463,6644490262),(1464,110016824881920225047052356),(1465,3209981195393813356548),(1466,53332421533776),(1467,62127776063527),(1468,7583981647),(1469,96113698124812397570342942),(1470,307043285955912527111399260236),(1471,279804977871408416812245041188),(1472,60478978252825),(1473,3763487110841554223108),(1474,131956831281231),(1475,1139547611097129129),(1476,30829305680793252013326340),(1477,37480131907821365780660300),(1478,53330676514847),(1479,1139547611097530551),(1480,8412679160296561352741),(1483,8892402627796626940069),(1484,106113677860960),(1485,1475820599486753849348),(1486,247606143699950350403966746630),(1487,17531416839961858464342022),(1488,30240126918694),(1489,56628540252207),(1491,454892702778335252),(1492,1044931881915957381),(1493,116551789518869),(1494,3542193746401240399948),(1495,391830761847857172),(1496,391848903789715476),(1497,1040432131384615062),(1498,88521356869648),(1499,1031423832416788613),(1500,391847256133115929),(1501,3726656680787848798228),(1502,3763541157889266212870),(1503,88255606532848564664836100),(1504,382835107062530056),(1505,463918594066292761),(1506,2804215876716876439558),(1507,26297236003449925537939460),(1508,216195324652494865),(1509,14647264289761727758386),(1510,47834259185683),(1511,121502545084448),(1512,4161200166),(1513,1328595429071634469),(1514,121502544961561),(1515,55531914371117),(1516,33551012259561783922475052),(1517,1842007985816510510),(1518,1108020211259728038),(1519,436884902143983641),(1520,486445391383273513),(1521,463906499438485545),(1522,162179173105668),(1523,309518561313305554164793163820),(1524,106113677393950),(1525,34156176249234388490338350),(1526,2089231806845364757556692634509333),(1527,17531453733450004876681220),(1529,8188125263),(1530,27203635166213624130068498),(1531,454899299512557576),(1532,563017030409134125),(1533,106113677860894),(1534,7382507579),(1536,240188478356786131135161884676),(1537,143617668984422448746939432964),(1538,68726724976693),(1539,13429788191944442781740),(1540,105007723020320),(1541,222105711403052),(1542,8560329690579087990934),(1543,563000534983155748),(1544,67627347927078),(1545,7584145446),(1546,33551012273072582468943916),(1547,4575080794195117850668),(1548,56631426015279),(1549,14647097629632178044934),(1550,1819489987679658030),(1551,88859811120683203371794438),(1552,391835709247488007),(1553,319781964573900807),(1554,222109536624684),(1555,1520415935343133169355480569012331820331414418265812926468),(1556,2398360480549229871108),(1557,824246153117745284),(1558,8264952076524132671509),(1560,15089828495700107870212),(1562,1031427681043259561),(1563,8892267501115302813832),(1564,8389255239),(1565,441403896880578610),(1566,15053101663283588055116),(1567,33551491978487742350098473),(1568,6235688600989304807509),(1569,68725315878991),(1570,1012661249297576467108089462788),(1571,1040440377856041110),(1574,16783389926304961629831412511548842007),(1575,92367097618517),(1576,10847144917140509089798),(1577,9335151509363249086574),(1578,29319661241968585615794197),(1581,1040435979809603753),(1582,4575080794195117875246),(1586,68723839213601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc34284884303d1 0x3ec33541658312 0xbce5cc8aa117f6 0x1d243ab81b51115) (w 0x1c4c00680ef118e 0x59c0a487f517f6 0x138c26987f881df 0xc3407d879e861b)) (q (w 0x3bc411800d0fba 0x32c0678125057a 0x313c0b482f3016a 0x1b8436440ef815a) (w 0x5943a983730c52 0xc343ab874901da 0x1094006860f00c6 0x33c01b85b50502))) (q (q (w 0x10d43ad80b50196 0x11c406b8a65167e 0x2a843fa846f08ee 0x3bc425840b1882) (w 0x1d1c3a58c4f015a 0x19dc3608390815b 0x135411580ef835a 0xc9c3028bd107a2)) (q (w 0x102c21a803700b6 0xdcc62240fb8fea 0x49602d840b083e 0x217c4808ab50571) (w 0x18ca0b2c5b51286 0x1d020b4c0b9017e 0x1d520b2c29302ca 0x59439442b99766)))) (q (q (q (w 0xaf60fe835a82cb 0x12b439e88690e75 0x62428484c9049e 0xdc41dc83c10e72) (w 0xdbc00d8633075e 0xdcc3a942f38b6a 0x21544b08956861b 0x228411081b10352)) (q (w 0x61c01089bf0622 0xe44319809d01aa 0x22a42da872f0526 0x1af43628677075e) (w 0xb9c61a409d8d26 0xdcc06a87390156 0x1802007c41b001e 0x228461a42e78a86))) (q (q (w 0x178a188c7df0fd2 0x3cc19486510c9e 0x7c44cf85cd0fe2 0x1fd42058435006e) (w 0xbd4566875287eb 0x12fc045846186ae 0x4b41fb857d027a 0x1b4c531893f0656)) (q (w 0x1a4c5de80f30cc2 0x1a2c1e68651168a 0x107c0a480190942 0x11dc2388b3f018a) (w 0x7c404f884b00e2 0x102c21a803701ae 0x313c08880ad0fea 0x94c5eb835680e3))))) (q (q (q (q (w 0x12a4302854712ba 0x17f40d489568117 0x217404540c58652 0x2942548589018a) (w 0x11c41df80f3011a 0x151c1298460811b 0x298c19586050116 0x19443398bbd011a)) (q (w 0x524250868b079a 0xefc4258471167e 0x16c038880d084a 0x10d401b80d703e2) (w 0x44405687f50816 0x15b461b4071989e 0x228458a87570bf2 0xafc18f823d10ba))) (q (q (w 0x16d43fc804d0eaa 0x340378c470526 0x212c55087490eb6 0x2034212846f06de) (w 0x1c405a80cb019e 0xe1c3fa80d7189e 0x2af2026c40b086a 0xfd423a83af017e)) (q (w 0x27c21085cd16ca 0x1c63fa840b084a 0x22e3978bb30e75 0x10d441583d100e1) (w 0x192425d40718816 0x5f438784a913fe 0x1a043a986c30712 0x2ecc05f81690eaa)))) (q (q (q (w 0x7c402d8aff02ca 0x108421a803701ae 0x102c212809f016a 0x12a42f0408d8fea) (w 0xcac39d873914ae 0x2bfc5d9808d1646 0x10d406b8c4f0e92 0x109405a8421009a)) (q (w 0x2b403887f50816 0x1c462a872680e3 0x102c21a87f5084a 0x107c2f14071809a) (w 0x2945fa408d813e 0x11d45de84d10b12 0xca41e8808d101a 0x17343f8882b16ca))) (q (q (w 0x102c21a803703e2 0x2a2a046c0ad0fea 0x1d4c1c484a904ca 0x1d242058aff0572) (w 0x2d401b80d71666 0x174c1c482f2818b 0x2c8c49f87410116 0x6c20f80c481e7)) (q (w 0x10d406b803701e6 0x1a043fa809f0816 0x7c4627809f0036 0x1fd42058435006e) (w 0x1c4046804d015a 0xc7c43388a0818b 0x16d44ef885f01e7 0x10d43ef87e9024a)))))) (q (q (q (q (q (w 0x2ecc57f83bf0816 0x27fa096c7f501ae 0x31143408b610d86 0x2bfc0b2812d061a) (w 0xdc0f88c4f00b6 0x1343fa840b086a 0x31440683bf011a 0x2b9a096c071015a)) (q (w 0x291c3d2413d8312 0x2e0c6138b1f07a2 0x4941b986c30806 0x1e8c27e813d0f42) (w 0x10d401b85c70836 0xefc1b787f50816 0x4f63d485b5101a 0x1b0c1d7868113fd))) (q (q (w 0x18f43d0812506e6 0x1ea42da813d0712 0x7c4627812d0e5e 0x1fd42058435006e) (w 0xefc046836f009a 0x1c405680c5101a 0x16e45898866824b 0x1f7c3f4876d0622)) (q (w 0x3c394412d9766 0x1484106400f8e82 0x16241488a530dea 0x174c4f7894b09a2) (w 0x1b94194834d069e 0xe24007812114ae 0xdcc00e8017025a 0x11bc0f8840b002a)))) (q (q (q (w 0x3e14982bf077e 0x1a0436186e90901 0x10d401b81f10c66 0x3c3a440178816) (w 0x102c21a8c4f024a 0xefc00b804d01ae 0x1fd404680c5101a 0x1b92007c071015a)) (q (w 0x5e1c4894b0ba6 0xdcc3068a970e71 0x277c42e86330e7a 0x1cdc3a0808b0b96) (w 0x3c591893f0656 0x10d401b80d7189e 0x23402687f50816 0x31440683bf08de))) (q (q (w 0x272007c071015a 0x27625485890ba6 0x1ce439e8189049d 0x5941c4809d13fa) (w 0x29439787410116 0x3c00180dd01d6 0x35c627805b0836 0x1fd42058435006e)) (q (w 0xefc046836f009a 0x3e03880c5101a 0x482045cb2f0009 0x22c00a872702ae) (w 0x3c3938b2301ba 0xdc0268071018a 0x2b43fa840b086a 0x3e3a380ad01f6))))) (q (q (q (q (w 0x10d41fd81570341 0x2434212404d8816 0x3c038c29d0816 0x23614e890c8117) (w 0x2bd41d0829904e1 0x27628781b7188e 0x2efa056c9e506a5 0x17a41548207003a)) (q (w 0x18a432740c585fe 0x109421080bb0186 0xcdc071894c81d7 0x19a435182e1018a) (w 0x193c23c86930d8a 0x17345b2841f08ea 0x20ac1e880eb045e 0x3162058435006e))) (q (q (w 0x194c05d80c311a9 0x3144088423162e 0x10d44158037045e 0x102c2e687f10fea) (w 0x1d52062c00f00b6 0x126442540eb836e 0x4b627b8c0c824b 0x1431986750ea1)) (q (w 0x10d405d80c3006e 0x3c20587f5084a 0x22e045845b0222 0x28d209eca990ead) (w 0x2a5c28185290b62 0x741a682a882cb 0x37448786d10242 0xefc20f840b189a)))) (q (q (q (w 0x295c393817d806e 0x10d40078499077e 0x1c9a0d0c7f50816 0x1d6c09e8be901c6) (w 0x2e0a0d4c4990e96 0x1ec41b98b531126 0x1cc406e87b3161a 0x10d401b8387001e)) (q (w 0x1a12106c7f50816 0x7e42a185d503f6 0xcf4302860313be 0x834166831f0672) (w 0x107c0d4801701d6 0x1fd406b8499077e 0x282200bc40b086a 0x304c4a583af0452))) (q (q (w 0x834071885d0712 0x22c1df841f0e62 0x3ae20584350fea 0x22c06281a1002d) (w 0x6540f0401788b6 0x12843eb41a19752 0x2a6409681490353 0x8364ae8604825b)) (q (w 0x2e3458d423d9816 0x1b94362823d05fa 0x11c43a8423d877e 0xdc1c4823c84a7) (w 0xd340db81a8847b 0x160418f82a3059a 0xf341e885ff0c0a 0x7c4129823d177a))))))) (q (q (q (q (q (q (w 0x35c08883bf083e 0x311c3aa41a9806e 0x52454c875a84a7 0x143c1d383e70942) (w 0x9c6372875700de 0x1f745cc8a990fb1 0xe243a5827108e2 0xe1c1df836f04a6)) (q (w 0xe1c129427181ae 0x10d40d482710112 0x3c20587f501ae 0x6a600b808b018a) (w 0xefc39b817d14ad 0x18141a68b1a82fb 0xf341e88aaf0942 0x11c4026823d177a))) (q (q (w 0xdc1df81f102fa 0x1363fa840b086a 0x9ec0bec60f06c9 0x2244d387d9047b) (w 0x311c19f87d710ce 0x1f743d780e30ed2 0x4b2129c0d70e6e 0x1ecc3f487e7079a)) (q (w 0xcda096c387177a 0x161414488751832 0x38c5b0801d11fa 0xe245a286ab0e4e) (w 0xdc06b8c47025a 0x10d41c3825308e2 0x31402687f50816 0x22c1df81a9002e)))) (q (q (q (w 0x269c30d412d801e 0x90c433836b06c6 0x18142b38149063e 0x2ef41e683d10942) (w 0x4b42ac80eb0112 0x171c026825308e2 0xe1c06b83bf018a 0x1fd42058435006e)) (q (w 0x22c00b81a9001e 0x31043a840178e92 0x22e1fc8556809b 0x13600b845b0099) (w 0x3c00b808d1019 0x5fa00bcc4f009a 0xcc44ef404d8406 0x80c31986290cfe))) (q (q (w 0xa94062c653003a 0x1c420f83bf1636 0x2d3c45e87f501da 0x102c58e828708b6) (w 0x1c600b800f1016 0xa9415183bf0189 0x2cfa062c287084a 0x7fc04840eb82c2)) (q (w 0x81415040918412 0x128433f815b0122 0xf341e98331065a 0xa1c23b8b4513be) (w 0x30b2048c665117a 0x18dc02f809101d6 0x30c4d986290c46 0x35c07680c5016a))))) (q (q (q (q (w 0x2d3c45e80fb0fea 0x2c7414e805b00e2 0x5c007880b0816 0x2d4075890c80b7) (w 0xebc254826480bf 0xf341dc8b1f06ee 0x1fd406b805f093a 0x26cc35c86c3117a)) (q (w 0x16c21084230186 0x102c58e8287053a 0x313c00b800f1016 0x5e5248368801f) (w 0x1d6202dc3dd09c1 0x39c317405f801e 0x24611f83dc80e3 0xa4c480863b068d))) (q (q (w 0x3ae10589f2818b 0x2c9447c40fb845e 0x5860ab88fa825b 0x1d5a0d4c61316a1) (w 0x5843a881a91006 0x5863ad87270eaa 0x12bc057898f0b51 0x26bc61a80d50306)) (q (w 0x203c0b088a10d5a 0xb4c18f81b5018a 0x12cc5d989b1131a 0x16bc2df82930836) (w 0x3fc06a416180be 0x24e20d4c0ab000e 0x2a22102c2b31142 0x2b6448088f909a6)))) (q (q (q (w 0x8262d785bf0526 0x2944096c2930259 0x1d2c10480ab0352 0x6a602f85bf0836) (w 0x4b431d8183135d 0x17c2df81a90e96 0xf72096c29302c2 0x1ffc386823f013a)) (q (w 0xb4c2d282cd09f6 0x4b43a3409d8b7e 0x58627d8922825b 0x13820d4c06d04f9) (w 0xdc437242098a9a 0x9962a7857684a7 0x17a0dcc4fd0371 0x9f6393827188be))) (q (q (w 0x20f20dcc0650371 0xa4615982af052a 0x4b4170cb4f0e91 0x11e4211412d84fa) (w 0x14fc0d284d885e7 0xc4628d851c861b 0x18021abc1550e25 0xca405643d38456)) (q (w 0xfd629d8494815b 0x273a04ec1b70139 0x252c39d43fb803a 0x107e22c805e8807) (w 0x1d42210c15907ed 0x1d6c20f812d11a6 0x1d4430b874a883f 0x1d2a22dc41f00be)))))) (q (q (q (q (q (w 0x742124461883e 0x121e17a89da8903 0x100a252c6150ead 0x12cc138809d0b9a) (w 0x100e02f8461094a 0x11e41f9815b093d 0x3c43138663093a 0x2ce405d80c30fea)) (q (w 0x1d5c138872f0fe6 0x107c09684790806 0x17c230861508b6 0x55454e415b8eb6) (w 0x56c489875a84e3 0x2cf20adc12d08b6 0x12721b0c84306c2 0xd1416b44018802))) (q (q (w 0x107e1ff857a8807 0xe9a22dc45d0e4d 0x2d2a22ec04f070e 0x1d42252c5070b5a) (w 0x20aa22dc05f08b6 0x147648b84af8a76 0x1cec0b085218b1e 0x221a29fc51108be)) (q (w 0x12bc2bc83c7074a 0x118428884b104f6 0x1cf21e3c05f02b6 0x14fc22f83c71526) (w 0x79a1e3c05f02b6 0x14fe0db870d0742 0x17c2a7c4590ea1 0x102c1e380c105e6)))) (q (q (q (w 0x117c39c43c7825a 0x16b622f87268adb 0xc7c1998be906cd 0x3a43fd82c505ea) (w 0x1d4c2528749050e 0xf1c02f846102b6 0x1f520adc12d04fa 0x11643cf433388b2)) (q (w 0x118618f865a878f 0x4b413e891302b5 0xe2c5af415b8eb6 0xfd61c383f48bbf) (w 0x1b422f0c5d31295 0x199a240c2a50902 0x5fc238812b0cb2 0x3b405482fd05ee))) (q (q (w 0xa8c15284230006 0x2a620582870902 0xa8c15282fd02fd 0x109412984228257) (w 0x178e1b9842484a7 0x109421183731801 0x2af461e46138816 0x102c212842306e6)) (q (w 0x1fd412983a90182 0x4b40ad85dd0182 0xc2c61242538816 0x102c21283730c5e) (w 0x174c07380dd0182 0x94e09687f504a6 0x12821b9c0c10c25 0x55c1b9861387d2))))) (q (q (q (q (w 0x39c06e890e86e7 0x186e1f78aa88c33 0x46a31ec0551251 0xdce060815706e6) (w 0x169414c820903f1 0x8262e18a2f05ae 0x19264e788a50551 0x14cc1bc8a350be1)) (q (w 0x80c60b464f8b62 0xd9232cc2db0ca3 0x196e13d852f09a6 0x56c330c6090ea1) (w 0x242402f466380be 0xc9c42e466582b6 0x10945b186d08ceb 0x39c332840b06e6))) (q (q (w 0x3040ab811b01ba 0x198e096866304fa 0x56a1efc06d07bd 0x198e02f86631236) (w 0x9f2332cb870e91 0x1f6213ec12d0182 0x2bb43a48b8708b2 0x56c02f812d08b6)) (q (w 0x1a2e22f872e88b7 0x19960ad866500bd 0x1e94352c5111695 0x56c02f85ab0cca) (w 0x117c39d46658cc6 0x16ac369c1610d9f 0x2d1421146e1969e 0x3c420585e30c66)))) (q (q (q (w 0x1fbc05487f501da 0xc9413e81c90816 0x116c3fa80f1050e 0x19943708665025a) (w 0x2a6331815b00be 0x17c25282530665 0x3c40f83c70cc6 0x1a9434540ed80be)) (q (w 0x198c0ad805f0b56 0xdcc30c812084a7 0x46c24f8477084a 0x102c076825302ae) (w 0x3b6054827d025a 0x3b45a786750da5 0x56c02f85ab0152 0x28f448b40a98cc6))) (q (q (w 0x56e5e981ac81db 0x1332129c45f0e55 0x117c486427d82e6 0x17dc28988c2864b) (w 0x10dc06b80888667 0xf1e18a87468113 0x241a22dc1550a71 0x55459844a589f2)) (q (w 0xb8617085ac899b 0x1d5c20580890ea9 0x16ac17085c90a16 0xb4a252c4a50c16) (w 0x19cc25b45398156 0xaa22e4cc1f03b2 0xc3c4eb45e385ea 0xcfc0b1897506d6)))))))) (q (q (q (q (q (q (q (w 0x198e53387468c33 0xb82332c9450c75 0x11a252c4a50b7e 0x1d2a345c2cf11b2) (w 0x21bc37744a5894a 0x6f410446a58552 0x1b4e10c80968413 0x1b862f98a0106c9)) (q (w 0x17a372c54b0af1 0x3c421b44a5894a 0xdfc0c784c88dd3 0xedc1fc857a86ff) (w 0x130c2ec8a4906f2 0x1e3e14c8b068e1f 0x1c3a3cbc84303cd 0x16c44bc8a3f0b3a))) (q (q (w 0x3f44cc470f8a52 0x14a43d047ed82be 0x108c4f086ee8ff3 0x16e02d84e49017) (w 0x1c3a40bc19d1779 0x138c269470f8a02 0x1b4614586d0903f 0x1fea00bc819002d)) (q (w 0x682026c8ef009a 0x28fc52441a18362 0x208e1bc88aa8ff7 0x1d62372c3f90dc9) (w 0x15340fc48318b5a 0x14bc2ce85db122e 0x20ec52185f49077 0x17da41dc4a502ae)))) (q (q (q (w 0x12940ab883b1486 0x20c43ac84590ea2 0x20ee29781f89063 0x16742ed8a0f0bee) (w 0x13d4418483d8bea 0x5d406082a89063 0x117c39382f50e8e 0x215613689489087)) (q (w 0x20c43a988430eb1 0x20c430387589063 0x137e2a584de9063 0x152e41885ab0eb1) (w 0x1d22418c50b171d 0x20c4252875517c6 0x202a2a5c7470a96 0x152c3ac480b8816))) (q (q (w 0x237c10b84c48a97 0x16c42ca859712f2 0x2acc27f86070a52 0xfd22a5c7590a96) (w 0x152c3a243f5832e 0x17fc190895c8a97 0x283c0fc48318c06 0x1bc2421c59d0bb6)) (q (w 0x13ac558486985ea 0x5d42f1880a90df 0x16742e580ec8bc7 0xc942f1875281db) (w 0x18bc60e45e38e8a 0x1d4c1b985ac9017 0x152c3a884a50eae 0x20521b9c5e30c12))))) (q (q (q (q (w 0x178e0fc83cb0442 0x172c07688310fcd 0x16ac17a82fd0bea 0x11dc237884d0c92) (w 0x374073840b15ae 0x20c625281570236 0x180c5c286c51815 0x17d42e580ed0bfe)) (q (w 0x9641ad82f505fa 0x20c4426846f08ee 0x12942d5815715ae 0x14d42f183b681db) (w 0x17d42fb85d90bb6 0x17c42ce88de8bc7 0x12c407685ac9063 0xbdc2f140ed8a0a))) (q (q (w 0x193c32482f505fa 0x11bc23b80e701ba 0x55c56b811b109a 0x94c25284b10816) (w 0x3b62d5850501da 0x9641ac8a5d1851 0x141607387f484a7 0x152c1b980ed0a9d)) (q (w 0xdce13e82a081db 0x94a076c32501d9 0x46c1ad80dd05fa 0x16b412c81570a0a) (w 0x1d443a284a50eae 0x152c07683250c12 0x94e029811e81db 0xc6a076c0ed0e8d)))) (q (q (q (w 0x6f4201432585d2 0x14d42eb89108807 0x92e1258c1c8a0b 0x100a2a5c16f0541) (w 0xa4c59444038b86 0x178e2e08a068baf 0xe4a304c293176d 0x16e41bf439380da)) (q (w 0x19262e18a0e86ff 0x1ac226fc4f509bd 0x104458c464f8402 0x10f62e0843c8d63) (w 0x196a29fc4fd0a7d 0x168415f465b8c1e 0x221e2858904857f 0x2ae42378a691481))) (q (q (w 0x181415f853b093e 0x264c18f88a111d6 0x55c08d80d7131a 0x16b425285bf0b56) (w 0x198427c88cc9127 0x139a330c0ed1126 0xd241a3841b0222 0x71400385ab094a)) (q (w 0x16fc4c6829305a6 0x12940ab811b01ae 0x102c044875689cf 0x139c2df86cf110e) (w 0xb8407686610a9e 0x17dc2ed883a85c3 0x2a425244e78bea 0x2e0a02fc05f05c2)))))) (q (q (q (q (q (w 0x158a170c5410a7a 0x2cb42a446618416 0x20ee0b982a48d9f 0x312443c1570e4d) (w 0x17c05a85bf0966 0x1fd2259c0ed0b56 0xa7405f874916e6 0x17c07684b30e4e)) (q (w 0x1bfa02fc75908be 0x17a076c29301fa 0xa4202fc4a50152 0xd3447940a99142) (w 0x2f441fa8604894b 0x3c02f44b3886a 0x165c2d282d080bf 0x21bc10b88de8dff))) (q (q (w 0xc7c3024217895a 0x169429d82d70feb 0xe1c06b84e5092a 0x224e2e18435086e) (w 0x26b2054c5b50151 0x17d2452c5b51142 0x1d32455c59d0b1e 0x17c3ac88d388aa)) (q (w 0x1a960ba86a491df 0xa92479c05f0e99 0x302c5ef49058516 0x37408d4909940a) (w 0xaa40bd86f2921f 0x118c21a49118616 0x245e36086c5163e 0x118c48dc0e7086d)))) (q (q (q (w 0xfa4491c6c5122e 0x250e60583549283 0xb824a2cc0b06b1 0xbc0d749498826) (w 0x1c4c30c8742929b 0x269c2a685788c33 0x25d64dd827f12c3 0x26661b4826910b5)) (q (w 0x28144a2499f85ea 0xaa24d4c62f03e2 0x20f20e8c35b03a2 0x26a24d6c5c309ea) (w 0x46c45b805701ba 0x28da4d7cc210242 0x1c6406b8405169a 0x1e5427a84cd0236))) (q (q (w 0x26bc591875f135e 0x164c5ea85f49367 0xc7c06b82d10b42 0xd6c17a8bdf0236) (w 0x164e2e189b304b2 0x164e2c989af0f11 0xafc2fa821f0be1 0x35c51b8ad708de)) (q (w 0x16cc5d8811b0eba 0x17c2c9877b0eee 0x1dde27a89748b27 0x28dc25684ef0a09) (w 0x38c35287630f62 0x14163c5811b01ae 0xb4415f83171369 0x25d62e1833f0dda))))) (q (q (q (q (w 0x16cc13f89611079 0x1dbc3b2871509ea 0xf9c2e1805f12ea 0x133408d80d70942) (w 0x10d420889ea907b 0x258625083e91706 0x48408d805701ba 0x1414267883d1842)) (q (w 0x2ebc2c9849f08de 0xc5c10489a68a0b 0xaa2104c4f5135a 0x1c5c0098163133e) (w 0x8243c283f312c2 0x128401680d708de 0x243c090811b093e 0x1de43ae85b3067e))) (q (q (w 0x17c282877b0eea 0x1d245d78593099e 0x1c4c3bb87568413 0x269c0de86408a0b) (w 0x1c4c3ab827f06d2 0x18644854369867e 0x8243a48155029a 0x1eac45b89a88413)) (q (w 0x48402b8c210f1a 0x164e02f811b01ba 0x190624c85c712dd 0xa8c3c5862f1285) (w 0x19042fc82f50e2f 0x170c16882850b42 0x1c5a320c1fb0b66 0x14bc2fc82f510ea)))) (q (q (q (w 0x190418f82bf0c42 0x12645218a3703f6 0x48402b8c210412 0x35c2c985b301ba) (w 0xafe47785c70236 0x74460e82451289 0x1d8c3af88b70c5e 0x46c02b80dd057e)) (q (w 0x1d145d78c210242 0xafe5a084a083a3 0x15c06e89610ead 0x133c61081210236) (w 0x2dec2ff45938c1e 0xa94329858110ea 0x245c00986a90552 0x128401683e912c2))) (q (q (w 0x48408d849f0776 0x164c3ba8785121e 0x133c0e883490c1e 0x7463a48baf0412) (w 0x164e15486530b91 0x1274200841113c5 0x12dc32986f68803 0x126c2b285690582)) (q (w 0x18a435e86f50802 0xb0631386230c66 0x100621d82e1105d 0xb0225bc4370826) (w 0x164c0b7817302ea 0x45e2ee80dd022e 0x10ec41780571291 0x1d1c08b811d086e))))))) (q (q (q (q (q (q (w 0x242c3078c210eae 0x1d140e88209099e 0x1fdc1e88bd8822f 0x10dc21d882f0822) (w 0x314a0e8c1f10776 0x1c9a104c5130ab6 0x11443104117822e 0xd5412583588583)) (q (w 0x11443a8424b9816 0x45c2c9c8f30acb 0x17260408146822f 0x190625684ef112d) (w 0x15ea38bc23303f1 0x58232dc27b0cb6 0x2b5c3a841618c16 0x954605477788de))) (q (q (w 0x12543ff891484ab 0x1fdc2ff831f0a76 0x1de62e188930afe 0x1ffe08b878d836e) (w 0x34517818515a1 0x244241ec1070206 0xd6a449c329069a 0x45a12ac35504aa)) (q (w 0x12fa08bc7ff09fa 0x7ac60e47ff802a 0x245a125c24b04aa 0x1d22477c24b07d2) (w 0xa241514117822e 0x13a42d28b06922b 0x1fdc1c3853b063e 0x170c21b843b105e)))) (q (q (q (w 0x14ec4b284349287 0x56a4a2c6050fee 0x223c198832d1586 0x211416282c716ae) (w 0x1d1c0adc0e9050e 0x252608b81c9099e 0x20ba4b2c4131711 0x3a44628b0307ea)) (q (w 0x2114325815a87eb 0x1e52325c0e9050e 0x2b0c1fa84f5096e 0x133c5ab864b01d2) (w 0x2d5c325877500ae 0x45e08b84cf1292 0x2c0c21b833112c9 0xaa225bc0e905de))) (q (q (w 0x1d3215ec2fd057a 0x45c393464b88a6 0x12ce3fb84b2822f 0xb1c3bac0390875) (w 0x5d4382494981e2 0xe061c083b68e0b 0x12841dd89410495 0x242c3ab824b95ae)) (q (w 0x1d224a0c4cf0e96 0x25044b2c4f70f1a 0x55c125496f8b26 0x281403881d08497) (w 0x26b417a835b049a 0x1d2c485877703e2 0x16cc24c87490e8a 0x7460ab835480e3))))) (q (q (q (q (w 0x2f44b780711281 0x1d342c98117016e 0x23cc160807180be 0xb0430687508583) (w 0xc45c142c180e2 0x45421d882f07a2 0x18822c9c0b7017a 0x2422306c49912ca)) (q (w 0x39c51b862f03f6 0x7c408f874301ae 0x1d143a5890b1646 0x2dc05e84cf0b26) (w 0x1c4160860d0e92 0xcfc36c4071822e 0xb060db89671286 0x5d43a9460d8e92))) (q (q (w 0x102401c8b3b03aa 0x1b6621b843b0802 0x2f4073811312c1 0x53430c4777816e) (w 0x164c3bb811f08b6 0x1d2426787450eae 0x45c03885650c1a 0x1de40de89a68c1b)) (q (w 0x18662d984f5135a 0x1d0c0a4815506d1 0x18642378ae1093e 0x159430685590e92) (w 0xda602f874d00e2 0x1c41b486110ea1 0x75c2af849c8c1b 0x20bc36c803908de)))) (q (q (q (w 0x1ddc2c984010876 0x1d243ab82c10e8a 0x2dc05e80b5099e 0x17c306874d0c1e) (w 0x1c60388369022e 0x1d1a160c0d71329 0x39c129407180e2 0xf442088a1e84a7)) (q (w 0x10ec22d8437105e 0x20bc4a4869a86d3 0x2f414380e9118a 0x45c03884cf016e) (w 0x2c0c3ba84b680e3 0x1c43a3411781d2 0x1c602f874d08aa 0xd6c1aa83211409))) (q (q (w 0x12de038872688b7 0x31a306c411086d 0x1002063c6230c8e 0x104c5e644019666) (w 0x186620984368c23 0x22b2323c0c71666 0x28a234dc3310332 0x2d44db46d981e2)) (q (w 0x16cc35286f10eeb 0x176c29780168eef 0x21ba00bc5f50bee 0xa1c4cb486f8b62) (w 0x25060b686409213 0xa2c43e802f0801 0xa8415481d903a6 0xb1a200c259171a)))))) (q (q (q (q (q (w 0x222a4b0c287033e 0x13ac10b496580de 0x169c16742178a52 0x1dd446145a78b32) (w 0x10242c189768eeb 0x259e0c182b09187 0x259a217c42f0995 0xf5437088190b42)) (q (w 0x15da265c31504f6 0x1c82370c52f0422 0x161c21a496787e6 0x5942ec838092df) (w 0x2d446e4165952e 0x99246ec5b30862 0x99618789a71492 0xa4c53989bf0325))) (q (q (w 0x26dc3504975862a 0x214c2cf83150b66 0x139e4d384e68d43 0x13a2429c6730e05) (w 0x6fe2a881bf0736 0x3a45dc8461023d 0x13a6208889e8737 0x229244fc5570aed)) (q (w 0x23a4317497796b2 0xa24145801b140a 0x265c37882a90b0e 0x317443e499582ea) (w 0x1a6c3298611018e 0x2702063c2870db2 0x1a8606886a115be 0x267e0f9826d003d)))) (q (q (q (w 0x27024d4cae10e4d 0xd624d6c49f0292 0x5740764245848a 0x11bc19940ed81a2) (w 0x17c1dd849f149a 0x574526886882bb 0x230c21b88e9013e 0x127c23786a5016a)) (q (w 0x5d42d9805f0776 0x164c1cd87b2813f 0xbd4063811100e2 0xa1c4168497132e) (w 0x1c614e805f0bba 0x31e0a48a990e91 0x27a0aec9a90e85 0x1c6038874b018e))) (q (q (w 0x1ca2063c0e906d1 0xdaa199c75f0d42 0x57c273826b0682 0x31c19987270b66) (w 0xeec250849f08de 0x1d1a063c8830ab2 0x2f0c3c9415f8d42 0x1d52199c72d096e)) (q (w 0x1c9c5e181550a0a 0x5c237849d07ce 0x1d0c0af8333062a 0x15642d980c70292) (w 0x1d14038874b1106 0x2d644ba8748802f 0x16cc24f846f0e8e 0x5244e08746818f))))) (q (q (q (q (w 0x5c3a28071018e 0x5e3a887530e96 0x8ac1e886cf0721 0x21d4161843509aa) (w 0xc9c07887f70c0a 0x5443a140719642 0x3c63a2809f018f 0x2444327829f14bd)) (q (w 0xd444ca415f86b6 0xb0e43e8646853f 0xb0c5d3889310e9 0xa7c45c81d9005e) (w 0x1d140ba809f02ae 0x1c402f80f1026a 0x15c5fb409f8ab2 0x1624078ca530d02))) (q (q (w 0x1c9c3aa80dd0952 0x25dc22b82930806 0x35c3a187470e92 0x10dc49f8329006e) (w 0x10442e98871086a 0xeec2378b411716 0x17c2ee84a1093e 0x1c404f874503e2)) (q (w 0x115c393429f8ab2 0x1d2407687268587 0x56438987430e8e 0x27c14f815702a2) (w 0x5c2ac85b300e2 0x1b9200bc7510ea6 0xca4122407189ea 0x18441968372813f)))) (q (q (q (w 0x2372122c2870db2 0xa7e54b859f06f6 0xc5418b85011061 0xcce42785290b66) (w 0xa7c19989cb0f15 0x284413e429f909e 0x184412282a10db2 0x9944924245850e)) (q (w 0x14ec3fd857684cb 0x9944bc85cb0bfe 0x87400f42658a52 0xbac0a14333812e) (w 0x7e44f685fe8287 0xd464bc8a3f0b96 0x12741f382650e95 0x99600b829f08de))) (q (q (w 0xd6c1f382430aed 0x3dc0a3429f8942 0xf5c1fe87150e22 0x1b8418d414787b6) (w 0x5240ab8159028e 0x17fc18f853b053e 0xe0c1c08603171a 0x14a41a4829d11ba)) (q (w 0x17642ed85cb0b3e 0x51e42782f5152e 0x16cc4d582ad0861 0xdce5a1857686d3) (w 0x25da0a3c1470e8d 0x1d0c39380f7131a 0x14ec14f81570e92 0xe0c49f85ff106e))))))))) (q (q (q (q (q (q (q (q (w 0x172c17a814706d2 0x2a5c42785950b3e 0x3f40a140f78a52 0x9dc3a4831b064a) (w 0xa7417a8333048a 0x1c4c040899f06a2 0x1d1449287430e4e 0x127c1f3814902b2)) (q (w 0x14a44978ad7093a 0x3dc244846f0692 0xff413683328287 0x1d0c38988a1010a) (w 0x5440ac8747124a 0x1224237849f0292 0x6344cf81f8810b 0x1c4c21783fd0102))) (q (q (w 0x5643a389250e86 0x168424f814902a2 0x2144bc8a3f0b3a 0x3dc23784890286) (w 0x5c29485b304ca 0x1c143a940178ea2 0x25340e9408185ea 0x1d140408746810b)) (q (w 0x115c25b40818a26 0x1e144a5878301ef 0xbd43bb87528287 0x51c07b88fe828f) (w 0x167c2e585ff0286 0x272c2d980810be2 0x20c00f4081802e 0x4e4002401f93ae)))) (q (q (q (w 0x201c089801b11d2 0xaa42c388750516 0x9143788175132e 0xc3c00f89a6800b) (w 0xfcc38c801f862e 0x259a041c3e70f2a 0x20c00287e1003e 0x5241f3874b076e)) (q (w 0x272c17a849f093a 0x11bc24284890e8a 0x266200fc0170102 0x1dd4352408182ce) (w 0x20425b40838b66 0x252c46387df0e42 0x3de2fa85cb0fc2 0x231c25b80810e31))) (q (q (w 0x3dc041879511fe 0x17fc2cf85f70a26 0x17d42e58603063e 0x52414040818b66) (w 0x1c42040c5b30102 0x1c6a041c73d118e 0x20c08d84cd01d2 0x10c410d837c8107)) (q (w 0x20207bc5b31442 0x5c00f874513a6 0xee455487948103 0x1fdc25e84bb02ea) (w 0x4e430d87e08273 0x17cc289853703f6 0x21c43fb85cb0afa 0x14f43ab41398c06))))) (q (q (q (q (w 0x4e20a1c4b70eaa 0x4e624f849d08c2 0x4e20a3c3570e4d 0x2042378489135a) (w 0x5c00f87450b66 0x27bc362401f8e96 0x1d5c1ad82550abe 0x20625083bb1682)) (q (w 0x1c4a09cc1570585 0x1d24393874301da 0x143a340ed8b66 0x96457480ed0ea6) (w 0x5440ac87450eae 0x7c17a808102ae 0x19dc47140ed802e 0xdc47789171416))) (q (q (w 0x86e2088435086e 0xd2c3ab894b1716 0x17d42e58603106e 0x12841dd846f1682) (w 0x1774040809f093e 0x7c43a285b300be 0x5c00f80ed0272 0x2064e58746803f)) (q (w 0x2a1c29981911355 0x1fe03f81630666 0x17745c586b10585 0x2d041dd849f00be) (w 0x261c4a540ed8942 0x252c3aa425590ba 0x1fb4132c5d3096e 0x17743a187491716)))) (q (q (q (w 0xbd4122831500be 0x12845a083bb093e 0x3b60768757134e 0x2e020b3c16706d5) (w 0x59c25b872d11fe 0x9a44418789067a 0x9b403f875e84db 0x11bc1f3871904d2)) (q (w 0xdec24f84a1118e 0x1d140768795134e 0x59a03fc315062e 0x1c9c076c4d304d2) (w 0x4d40a6814f0e92 0x1d820b3c9a7062e 0x1d22076c14f01da 0x269c18b80ed0fda))) (q (q (w 0x5cc59940ed82ce 0x296c15182a10226 0x17fc41785810afa 0x3b40a184b70eaa) (w 0x91418a82f502ce 0x1fc3a2808105ea 0x22203fc017003e 0x1d2a044c94b0afe)) (q (w 0x5c3ab407f80fe 0x2d45d7876c81db 0x1cec4cc8b3b02c6 0x16cc2fa859f0e46) (w 0x25cc041416788ae 0xd944eb885b02d6 0x12dc07b80b50502 0x180c18f845702ce)))))) (q (q (q (q (q (w 0x16842e585db1296 0x11bc2fb85f50b3e 0x1d14076849f118e 0x1fc00f80170b66) (w 0x59e0e08b068107 0xc7c0aa89990e45 0x172c4a586030e76 0x952122c1490bea)) (q (w 0x8a40cf89e30d56 0x50c609885d13de 0x11bc24e89a90eaa 0x9a62d984b7048a) (w 0x34c00681bf076d 0x176445280f7019a 0x14d429985950b3e 0x17dc2fa88ab048a))) (q (q (w 0x115c3a282690b66 0x7c03f80170eae 0x67c60940178106 0x51c4b6815c81ef) (w 0x1fc22b801708de 0x242c39840178106 0x5e00b874a80ff 0x302c5a086d707ed)) (q (w 0x95c1aa84a10776 0x1d12041c35b049a 0x3b417a8017138e 0x257c6038566828f) (w 0x25043aa41bf8a7a 0x5bc34286fd037e 0x7c425885dd0802 0xd4c00f832915d2)))) (q (q (q (w 0x51c0ab874504b2 0x1d1c00b82f501da 0xb342e88754803f 0x228414980fd0806) (w 0xc7c00f87430e92 0x1d1412c8ae906a6 0x3b417a814702a2 0x51c0ab8727002e)) (q (w 0x257c10d401f802e 0x11bc1f482091716 0x127c1dd84a1064e 0x17744e3809f06b2) (w 0x4e40f8825900be 0x7c07687450b66 0x28b200bc751002e 0x29d200fc97504e6))) (q (q (w 0x1b5c31780ed8c7a 0x21c41948157183a 0x51e208843701ba 0x1d2a0dfca791419) (w 0x126400b82098c1e 0x91602b8abc8437 0x252212bc6111861 0x18443198257100e)) (q (w 0x1fdc1968b7e84af 0x5dc5de84350b06 0xebc4ee82570002 0x7e18a801e8003) (w 0x95e2a185410001 0xfa424e846f1339 0x95c30283310002 0x95e02b89288003))))) (q (q (q (q (w 0x127c24e8155143d 0x86c3ab4269941a 0x12a460c825484db 0x50c3aa8605105a) (w 0x1d220a1c4b70e8e 0x40ae8713003e 0x1a9c0a481431396 0x1a54570849f04e2)) (q (w 0x1c9c02f85dd141a 0x86c22b85b304da 0x18b436f40018e8a 0x120c12482510baa) (w 0x150424e85670bfe 0x17c2ee800107d2 0x992000c26d0e8a 0xc7c06b80e90dc6))) (q (q (w 0x174c43884371296 0x115c13687270822 0xdc06e82e0803f 0x12ec2c18435086e) (w 0x15840df83bf02ee 0xea41f78517093a 0x9b4393801f0002 0x1d1422b805f0bba)) (q (w 0x126400b85c70c42 0x2532000c7530436 0x2fdc38481d30cf2 0x20dc48f854902e2) (w 0x2940bb8680803f 0x12a426a858903a6 0xd3c1a68005003e 0x20dc21b8435006e)))) (q (q (q (w 0x30fc48b40058652 0xca40418c1d0696 0xb0a00fc4a1093e 0x9a439340838222) (w 0x1564041805f0bba 0x180c0f88004814b 0x128424e84650bfe 0x248c51c41438822)) (q (w 0x7c07885890952 0x7c443889ef013e 0x119416180e901ba 0x10d421b8037093e) (w 0x156405281430822 0x27ba00fc7450002 0x7c42e98871000a 0x40528411003e))) (q (q (w 0x221c15f85590e8a 0xeea002c0830002 0x20c0008005110e 0x171c00083490c42) (w 0x63a98499002e 0x304c42e822904a9 0x17fc1178548800b 0x20e2bf87f7003f)) (q (w 0x13bc0b6865d074d 0x75a052c37b0c82 0x3a455e81af00ae 0x1b0c22b80a50e76) (w 0x157c48b83910cee 0xe1c01b87571296 0x27bc21a8437045e 0x2e2c20885d310e2))))))) (q (q (q (q (q (q (w 0x127c25083e7057e 0x1d1410d805f0bba 0x1d5a052c3bb0002 0x3c624c80170c1e) (w 0x1d220a1c14d0e4d 0x304c42e882f0582 0x59a0aec53d01ee 0x20643a488510556)) (q (w 0x12dc0c683f50cd6 0x5743aa864109de 0x50c2ee87270e86 0x115c00080f10e8a) (w 0x29422b807f014a 0x177415f8a0c80ff 0x1cb2052c3bb00be 0xbd415681210552))) (q (q (w 0x168c02785f9016a 0x130c1d3816d0b3a 0xe1c1bd8501049e 0x14a40528411086a) (w 0xf9c24f846f0b66 0x5c2e386210942 0x115c1a480010932 0x603f813900fe)) (q (w 0xa4c2ca89a5131d 0x1fe19a8604802f 0x592052c60f15c9 0x15cc1f383d9179e) (w 0x140c307827b014a 0x4bc4d340f18a52 0x2f405b8632825f 0x50e30784ca8273)))) (q (q (q (w 0x135404188530359 0x40e4882f07a2 0x3a421d8039086e 0x596360867682bb) (w 0x5745bc894b01dd 0x10dc11480390afe 0x7241778b030876 0x3be16180e90002)) (q (w 0x143c27388810341 0x16cc078860f04f6 0x14241bd83a681e3 0x104c05e8b9a82bb) (w 0xe2c21b811b023e 0x2f453d41678876 0x127c21b811b0822 0xe245c541718776))) (q (q (w 0x3b20d0c6b11026 0x1a8c35386270daa 0x3742c48289066e 0x10d411784d101ce) (w 0x119443889ef086e 0x68415f8b8b0822 0x17c250849f0776 0x3b607782c30bba)) (q (w 0x14f435189ef0d25 0x68407683e9000a 0x1774250849f0776 0x1616180ef00be) (w 0x127c1f3846f01e1 0x3bc3c480010942 0x3b4044879481db 0x3bc00287890f16))))) (q (q (q (q (w 0x407887b2800b 0x12841f380ef0f46 0x115c25b849f08de 0x1ac45c540ed800a) (w 0x58c097836281e3 0x1b4078876d067e 0x1f9c463872304f2 0xeec1f382bf01da)) (q (w 0x1e8c3d984a1093e 0x402f85dd000a 0x115c25b82c301de 0xfac0188170800b) (w 0x12840b3811f0876 0x10445428b8a81db 0xc45e340f18b06 0x46c21b843b0022))) (q (q (w 0x1fe42ba412f823e 0xd6c2c4824302be 0x10d4194853b09a2 0x119443889ef028e) (w 0x7c42878b8b0822 0xf9c1dd87a5057e 0x128424f80ed01ce 0x51e2ee81c900be)) (q (w 0x57e494817b0ffd 0x1ae437e8a6b16e1 0x57e254815f0c66 0x130c0ed859715f1) (w 0x14a41bd815d098e 0xf9c2d9850f0ea6 0x39c0af814701ae 0x3bc07680dd070e)))) (q (q (q (w 0x12841dd80010392 0x1d5c2ee805f0586 0x2e2c232894a81bb 0x3c43f7843501ba) (w 0x12841dd805f0bba 0x3760028747093e 0x2e2c43888a313dd 0xafc12589230e0e)) (q (w 0x127c1dd80dd0f26 0x17c2ee80050942 0x1622b84b70586 0xc5427388d90351) (w 0x50c424816b1486 0x1e643d28a77062a 0x424c85b30bba 0x37600280ef08ae))) (q (q (w 0x3b618a881f0479 0x3c600080050e96 0x12a400b8b2b0bf1 0x3340b687e1001a) (w 0x138c40f8a73186a 0x3c43da831514ce 0x175c2d9849f08de 0x5e00280dd0002)) (q (w 0x5a06ec0ef0e91 0x74200bc0dd0112 0x79a077c2f501e6 0x18842b5856f128e) (w 0x4842fa85f9009e 0x2d40668183131e 0x175c077885f11d6 0xd2424c85c70b66)))))) (q (q (q (q (q (w 0x4bc23780d701ba 0x402f8017093e 0x5e002829d0586 0x17c09780d70571) (w 0x37400b82c3053a 0x4f2002c001000a 0x140ab874b0292 0x37404480dd0586)) (q (w 0x5e22b84b70eaa 0x242c3a1885710a1 0x37400b89cb10be 0xb0c0028157029a) (w 0x1e3a000c0010b66 0x1d42002c7970672 0x10ea000c4510002 0x2d7200bc0e70716))) (q (q (w 0x14f441740dd8826 0x3c619c891c81df 0x114c079c0010eb1 0x4f60ac8712825f) (w 0x2a320a1c1991805 0x50c51941478a26 0x57e14380b7017a 0x1d320b3c1a512ad)) (q (w 0x1d3a0b8c05f0002 0x43d6419980be 0x36450d41a18f56 0x12c16b41a5875e) (w 0x6be2c58bdc8097 0x1d3a097c12f0e99 0x4be097874d087e 0x6fe1ae8867134d)))) (q (q (q (w 0xb9a097c199025d 0x111409741d1866a 0x86e2a08604825f 0x4608f80110235) (w 0x8f6126830106b5 0x136a125c3030a95 0x289408f802f0062 0x99652a835884ab)) (q (w 0x47c146802f11a9 0x99416282c90022 0x3c3d64265942a 0x1a1437e852684d3) (w 0x9ce1f789f484db 0xa7417a883f0565 0xa0614c8a4884ef 0x2b42146c0ab0219))) (q (q (w 0x51c263429989f6 0xaa4151816d0b02 0x43de414785fe 0x1434436429f80be) (w 0xa4647c82908557 0x21ba156c4ff1195 0xf0c5d642b98a52 0x2ee05d8c1a8583)) (q (w 0xc22164c40f0845 0xbbe5a282e18d3e 0x135a18dca4504bd 0x2962192c4d914da) (w 0x11e447a433388e6 0x18bc208891a869b 0x2f406080b708fe 0x2fc317434f8dce))))) (q (q (q (q (w 0x1afc19240b98172 0x1ff21a9c6c906a3 0x2144218435d829a 0x2aaa1b4c5bb08de) (w 0x2dc313438181a2 0xa9e31582a68707 0x128a054c0a90c3d 0x1854156438988f6)) (q (w 0x22ec31d42ad8b7e 0x24e0a480928717 0xe6e105820106b5 0x50a1d4c4ad0e15) (w 0x92c05b80bd05f6 0xa1c1638845114e 0x5dc20984e88287 0xaa20bbc4bf0b12))) (q (q (w 0x107a1dcc1ff03fa 0x8fc0fc43d78a62 0x1af42f08692847f 0x22fc542835287b7) (w 0xd461a8867e86a7 0x15ec2bc821f047d 0x7f452f423f85d2 0xd921f5c51912be)) (q (w 0x96c5e442818502 0xcb419889f284b7 0xff62df8a1687ef 0x100613589a70ff5) (w 0x15d2209c52b153d 0xc9c1fb441f8486 0x10be2968a9e87ef 0x1c3a0d3ca5b034d)))) (q (q (q (w 0x1002218c60f134e 0x53425044018c1e 0x13bc11d84e488c3 0x15542e08397095a) (w 0x21341a944658aa6 0x7e00f860286a7 0xb6c2f380fb1055 0x3ee2e687f11022)) (q (w 0x3ea23fc1571119 0x414169448382ae 0x572242c5c50536 0x2cda244c065072a) (w 0x12662e681ed0ca6 0x127a251c2030981 0xc0419b44838906 0x20ac1178653102a))) (q (q (w 0x1b1435485cd0c06 0x132e0ff83588983 0x55c193826508fe 0xe0e05e838284cb) (w 0x134617482110e2d 0x24a405e80131089 0x13a600a837489c7 0x36606c80df0c51)) (q (w 0x13fe2e183990429 0x634262821f11d5 0x141627785b9095a 0x264a286c2e910bd) (w 0x16e4057850d0162 0x217c0558992815f 0x2bc2d482ed05e2 0x16e414984ad0b86)))))))) (q (q (q (q (q (q (w 0x6f428281f8815f 0xa4c29c40b1815e 0xada176c5c30162 0x16e40c684c5043e) (w 0xadc4c581f8856f 0x2bc05884e105da 0x2be14984ad0b86 0x1c2a058cb230ee5)) (q (w 0x12b42e181c112b2 0xdfc057800d0526 0xe7410a40af895a 0x121400641c18b86) (w 0xade007874e842b 0x16e426988f911e1 0xbc641a875a85db 0x260a0a5c14b0e85))) (q (q (w 0x42c4c1439d81fe 0x13c62788744890b 0x1cd2282c53b0fe9 0x1d32286c73300be) (w 0x17c3be45198332 0xadc3a645338ef6 0x2be27780ae8a6b 0x14de20684750b9d)) (q (w 0x10be2db837b085d 0x179c2f582db01d5 0xe440b28c5081d7 0x14e62db8ac482cb) (w 0x15261628c51058d 0x152e3f8822f1055 0x219a0b0c5ab02c1 0x16c44114553867a)))) (q (q (q (w 0x15ae2e289fa8abf 0x1c3a176c33d05d9 0x16c410b456f8c1e 0x139e30784e6842f) (w 0x59211fc4d1047d 0x165442141658072 0x15f605b89048aef 0x316a2c9c60f0cb5)) (q (w 0xde4209459f89a6 0x25ac384801e8827 0x224410388a68b53 0x134c16745cb8606) (w 0x9a613487aa8b9f 0x8bc49945d18f6e 0x1fc4415849d12ba 0xb7416d82c48bb7))) (q (q (w 0x12b4277882885bb 0x43e045e18b82 0xf3c41545f180be 0x1d34000875a879f) (w 0x1e1c000877a8be7 0x8a411784dc8beb 0x43c41e8c5a89bb 0x1c92004c00912a2)) (q (w 0x1354417410f82aa 0x1ba45888ba68c23 0x18ca30dc2870816 0xa4c442462182e6) (w 0x18f6271880a8c57 0x7fc50582df0c05 0x288c13280e50c7a 0x11fc1938a15108e))))) (q (q (q (q (w 0x99619387f102ae 0x1216fcadd1531 0x9140904005836e 0x278c1c442458236) (w 0x147c5eb88908713 0x18f634889c288ff 0x2d6c12286b909d1 0x11a274c253149a)) (q (w 0x61458046419316 0xe6e1cd8890830b 0x2dba075c5cd01d5 0x16c4553464781c6) (w 0x196e00885de8c9f 0x11ec24e83bd0bcd 0x38c06e865a8cbb 0x57232dc14d1026))) (q (q (w 0x1820aec40500da 0x71a030c27f080a 0x80418d466b8082 0xdaa18dc5610ace) (w 0x19de30a83671302 0x16d420081f51491 0x274a200c27b062a 0x7fc60a4679909e)) (q (w 0x21c448c83bb0942 0xd6442c8a6113ee 0x1d1a340c32b02a2 0xefc472469191f2) (w 0x1a8606d8a808d2b 0x12fc25e83c109d1 0x1a9600787be897f 0x55c1ad46a78002)))) (q (q (q (w 0x1fdc5bc8b088d7b 0x1b561498af68d9f 0xdb236cc935093d 0x19da36fc3150802) (w 0x19de30a86df16da 0x1d5a36fc4d51189 0x22c233bc7470cee 0xe9444582ab046e)) (q (w 0xdac1b682e9047e 0x8de285861504f6 0x1eec3ce81551205 0x1d6a155c71f0ece) (w 0xaae15587f111e6 0xba618f84d31032 0xba410f85050ae5 0xdac1b6823f080a))) (q (q (w 0x112c30a84550a16 0xce419d82aa843f 0x304495423f863e 0xbd4187875b0e9a) (w 0x292413f823f06ce 0x112c30a8455043e 0x6660cc875a843f 0x87e33b821f0ead)) (q (w 0x102c37480bb1671 0x179c5b285228177 0x173412580bb0df2 0x14343ad8479050e) (w 0x1cac20d844b0e6a 0x19dc39c82ad0e5e 0x1d5c22f821f046e 0x2ee10f85c7103a)))))) (q (q (q (q (q (w 0x91a11fc5c71039 0x180c14780c3065a 0x91e0ba819f092e 0x91c45e8b1f0939) (w 0x186c12586e90d86 0x173423c840b050e 0x243417a82a6848f 0x11e4123872f12e2)) (q (w 0x112c39a850d0eb6 0x2ec0ba823f0836 0x117c10f82370e56 0x1d5c30a8677053a) (w 0x23ec3a840bb8a9e 0x11643a68149043f 0x22c2b9423788aa 0x112c28c408b8af6))) (q (q (w 0x2ec11b875b08aa 0x8de225874e8177 0x9f4422811503a9 0x258419680db01ca) (w 0x29fa072c19f115a 0x138c4ec41158662 0x402f87c2847f 0x9f617d89c4848f)) (q (w 0x19420a1c1750285 0xb1c16282dd0452 0xa9e1e08a7c851f 0x109c00e84b914f9) (w 0x2e82155c84511ea 0x196c5c141a38346 0x12841dd83cd0062 0x4421d80dd058b)))) (q (q (q (w 0x204a16ec92d023e 0x4408f892d058a 0x2e9c24042c5829a 0x1b2431f85810afe) (w 0x21341dd8a1d1462 0xba60a6811b01be 0xf5a140c2810d15 0x3c3a6433b84ea)) (q (w 0x1144222853486cf 0xd7e1af8ac086d7 0x2e441b6c0c111b5 0xdbc57743a58f76) (w 0x10401f82cc879b 0x2924298889e8903 0xec419c84d3067a 0x1a542068304892f))) (q (q (w 0x4dc29b4305884e 0x194c24f865d0bb6 0x230410585cd0fe2 0xc5433c413788f2) (w 0xaa2282c60f01da 0x142e1818891040e 0x1c4a07dc34901f5 0x217c4de80b5099a)) (q (w 0x19320fac33f03ea 0x18f4347815504c2 0x2fcc0bb86c509d2 0x1d5452984a9002e) (w 0x23e42f489910a3e 0x3742a581f505ea 0x1d4c3a685bb0fe2 0xaec1a4874f0e8a))))) (q (q (q (q (w 0x11e423d85cd0526 0x286419f848308e6 0x40c2a941778e8e 0x2ca4428800d0522) (w 0xa4c42b874d0b76 0x1bec24c833683eb 0x152c5f986c50d52 0x12c405787550fe2)) (q (w 0x173415d834902ee 0x7d409a847308f6 0x4d63a3848308f2 0x5de071814d05b9) (w 0x166420c810d0189 0x6c4445410d8b76 0x4341b483a306fa 0x240415982b511f2))) (q (q (w 0x11042dd829310a2 0x2cec4458192821b 0x6ec16685a7007e 0xacc15a84d311f2) (w 0x1c2dd82931202 0x53448782c483eb 0x4340fa80b501c6 0x1d0c3a684410e9e)) (q (w 0x120c2378479026a 0x1d6c08887470eae 0x1fc42438810821b 0x3ec22b8934826b) (w 0x3ee086875b0e4e 0x1d42086c46f1675 0x125a07dc36b01f6 0x7d61ff83d709ea)))) (q (q (q (w 0x14bc0fa842d0915 0x26fc2b783650326 0x29cc53384010a0a 0x183c2da80ed062a) (w 0x1d5c3a3829301f6 0x127c3e440ed86d6 0x11bc54c81490882 0x134c29785f70002)) (q (w 0x29240fa848b0c1e 0x183c269852f0672 0xa7461688da81f7 0x1ef43e48175089a) (w 0x64e14f877f0faa 0x1d920fac46f05bd 0x14341d2805f15c2 0xdac0fa819284c3))) (w 0x11bc3ab833d0862 0xdac07d85b301da 0x183c269852f0bee 0xfb8eae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,8560329687830308921480),(4,38552297644273144098878072297721217157),(7,8120885333),(8,17593863946245),(11,56630687506439),(15,1648384541343924302),(20,108312969494662),(34,532369531816794499237045960839),(35,74357424264358147099312296),(37,74356280566225577106915463),(38,722987209224346665920328048644),(45,74357793388417197140197542),(47,16979255381),(48,8892199926227688104071),(53,720660063086346385),(56,1153054011261837488),(57,8412530502476195242009),(63,7382360095),(64,139100905013300),(65,1648379043114541134),(66,727939572700668332718904606729),(68,100612898086999),(69,77380144848956866029813934),(70,83568588398613),(72,131957435982015),(73,6493907013966452817953),(78,1121523313090568342),(79,35737282355232),(80,240186060173064955812898922521),(82,76473450484245892672528553),(84,636373724006868474716447121556),(86,67074571862063),(87,127008962437301),(88,9297870650066298478617),(89,63475505413779753958277267),(92,1824004580007124998),(93,16711688304),(98,9076897063191639670932),(99,86867928686625),(100,4501496501875354517541),(108,1787946096174227460),(110,5838675987),(112,30240126787609),(114,463901001746030617),(117,4612100384781706362926),(118,869295341517537332),(119,62129319895062),(120,9224241334949502181530),(121,139104865656919),(123,62129319632937),(125,626455997596701838460220022896),(134,1031441426750275677),(135,9297807599672186118169),(138,56628540227631),(139,3763527634443584086020),(146,1843353),(149,722987208486467894123423760388),(150,92914571714612),(151,2072801),(152,8043649699386536173714),(153,119859586490514),(154,869291495844192348),(155,563003285440012319),(156,1842001386330562566),(158,79171347292193),(161,37782658352987170354176022),(163,70126147029208501911461908),(165,86865780940825),(167,86871083065377),(169,79169199546393),(173,30830818381368988665061396),(174,8892362084953949020305),(175,982941922646356913473246666773),(176,1139547610426122409),(178,3763487110844574400551),(179,495452590638030895),(180,1842018978516606982),(184,16979533911),(187,563003285573984281),(190,9335137974922853712048),(194,1040426633021145221),(204,14362312789),(205,495452588557590569),(208,9335016377178527531072),(209,30240126918663),(210,27203708975695270909239300),(211,463924641380319239),(212,132502493905041),(215,134702926586022),(220,127004935749767),(223,76471679385118693416771734),(224,8560329705974398378119),(229,19647332235249081842548777),(231,247720521641435143),(232,67077792981023),(248,532539),(251,138551351550127),(258,73751559406503730701779092),(260,141304224686144),(262,3800434644936234057772),(266,968374536339767428),(267,76473450461726243993059496),(269,7583948862),(271,123153691615264),(283,2039894),(286,562985690569449504),(287,14646962521644095184919),(290,15089828488004130512916),(291,1139542655241158743),(293,562979093835259945),(295,1139543212245418148),(297,391835709717291015),(298,3800484196624749502471),(299,238713322386694149),(301,508929300431577105),(304,42041460285990013142839552334671609909),(306,53330676473881),(308,963886881375723584),(310,37480722248663321169739820),(312,508960090381033489),(313,508967237811183693),(315,9002826357369618464829),(318,68725651234869),(320,5192905997880423038980255173238952),(326,7895918115861831000198),(327,37479061866044756433608726),(332,9187518980837935972488),(335,1139533859148005463),(339,4132561619850535206916),(341,2535578526833688868107797263646740),(342,1121528813735911607),(343,103366241058964),(347,14362288213),(348,1139543212379906212),(350,292763115857379348),(351,53332153065504),(352,4021822604766240997454),(353,1744920),(356,50583239294995),(358,104465886920854),(362,1107989974220185750),(368,15089995133836673368108),(371,67077793103919),(372,29319587310860610429984788),(374,1031430430359216309),(375,2515258979331090100191407926362156),(376,16912334910),(377,563003285440184340),(386,170161456459304728462840461282468753145876),(387,53332421550148),(389,454899300049461268),(390,508963389318815791),(392,37783101318059662709833774),(397,279807697290302658488111005712),(401,463906499438460975),(402,12027772588649064611918),(409,68726725288027),(413,9445818460806594437293),(419,74357940782199410422628500),(422,563009333559468052),(423,1002760449472315026431040233493),(424,272377942098587928078928166956),(425,279807698139006029709242441760),(427,79171347030041),(430,3579051185407118221334),(431,569510755494376892792799674502),(432,77682560577619534850367654),(435,14228070487),(437,1843321),(438,414377898519330841),(441,77380144857966260683284512),(447,1044961022799421573),(448,959370086871089305),(449,1769943792292634630),(452,123315045795670693455175712),(453,9076667379610174193814),(457,1040445326530781329),(461,562985691576115232),(462,1040432131183157383),(468,8560329707622524969126),(471,224306412503116),(474,123160269340830),(476,29140346839060),(477,6510190624),(483,139101174472756),(484,77380587620358628872519861),(486,1062977070776754213),(487,8389271631),(489,67074370428967),(490,9445818439365111021737),(491,9445818460806594298029),(493,1472739207469973580),(494,131957435981998),(495,38552277361872608387087034337868374161),(496,131957436178606),(501,62129320009773),(504,563003284902903825),(506,1044962112981884953),(507,283760315320401964),(509,3136216737647807332357),(510,9187446928742395822239),(513,8523220018653901873302),(521,1099010815733571789),(522,14351972260597132320786),(526,68723839295520),(527,8892402629997261094961),(528,831929559901757939104627564577),(535,1085494519158972589),(540,144128933447737351),(542,70126220933327874010955926),(557,1819489987612450848),(558,1044949475913162761),(560,53331682910233),(562,1080995317578129614),(575,68726255534125),(576,104465886683271),(577,563003285909700633),(578,1040449723704950919),(580,8449568166842706763911),(581,633901773675279406685503455420),(582,138553499295951),(586,1071984270166769830),(593,486444289657118765),(594,4538191810746502094868),(597,213861857525859),(599,1958013),(601,1044962112981942327),(602,302086689357514680561196957728),(603,1139537711398584407),(607,2048766032513754461642498441945106),(608,37782252628212985899696158),(611,1062977070777794724),(613,292768064733552672),(614,436871705521192977),(616,12819341489),(617,106115691372716),(622,56629546967087),(623,1108018014988288207),(625,247727118711201797),(627,9335151512112028197038),(632,128108608659496),(639,1044962122311065735),(645,68723033874452),(652,16980295892),(654,1121523866068074621),(656,1121531012960804989),(665,1139528367697362984),(666,14363033721),(668,75566940564456010818404530),(671,1040455771018887337),(676,88859811125191751070040070),(677,1024047),(679,2039904),(687,1139538264443338957),(690,1744992),(693,7932955736241568268447),(694,136904499298328),(695,1139543212245393596),(699,76473819441645366543835308),(702,29139474259987),(712,70126147096801536703266948),(713,626470506219260305545947963561),(717,135802303979684),(719,8523265057399156080809),(721,1022438075987951764),(724,1837530227464061004),(726,2039832),(740,67103020796430335752716433),(741,68723168157741),(743,9076667379610442629286),(744,1117010369560707136),(747,959367338091946117),(751,31133160660864922755940356),(752,127008962699430),(753,130857387729111),(754,4612176961917619044372),(758,130300517253180),(759,563000534513369133),(760,1139537157682937943),(761,68177841807444),(762,6198664521646495924264),(763,1153060608667254972),(765,382838957635182617),(772,1031424932129742981),(774,6107619350),(776,463918595140018198),(777,62128917176352),(780,5838651411),(784,15089675365617135403014),(785,213856219611140),(786,14351814601070975533060),(787,216055242866692),(788,218254266122244),(789,968374537346662550),(790,213858904293420),(791,222652312633348),(792,3318039),(793,224851335888900),(794,959366236768223379),(796,3318025),(797,9076667379610442629270),(798,3320792278522472734724),(799,67076719501344),(800,74357756485899307592335528),(801,3186959),(803,54431664300057),(804,8892375605650314944687),(805,16711950420),(807,9335178527112722612397),(808,4575080794195117850661),(809,499771),(810,633901773896568258178059108436),(811,37936372719621),(812,4575080795294830805029),(814,68727664812109),(815,3318043),(816,508967235126427693),(817,1139516820878950452),(818,4989997707412391031999718294200452),(820,3252517),(821,1035927981531652233),(822,3350821),(823,3186983),(825,3252519),(826,62129319714871),(829,4095636601008636354566),(830,216057927548972),(831,217707194990636),(832,6510092319),(833,222105241501740),(834,224854020571180),(838,35737349513248),(840,106115557081140),(841,216060075294796),(842,68727664648261),(844,68723436593188),(845,30240126918697),(847,3350845),(848,2089231806845254059076751081005060),(850,1026937271394009175),(851,1139536058171293783),(853,3350847),(854,1121499673590669445),(856,50033617788953),(857,3252549),(858,12839492372788973043793),(859,3318085),(861,3187015),(862,436884902009765913),(863,3252551),(864,3318087),(866,222657145061452),(867,14647120165776485146642),(868,217709342736460),(869,218259904036963),(870,224307217989731),(871,4169369530259655286828),(872,247613700556247612757293187076),(873,62870636653088118829883534),(874,959367338091905177),(875,3318097),(876,116556621946912),(877,968378385771700374),(878,88255274414892394825711620),(879,4095641102957586735129),(883,3318109),(885,9445872482560169549984),(886,1040435979809554582),(887,486444288650321940),(888,454900949786730537),(889,18135842856281024290144260),(891,18135842856281025699545094),(895,124807321936022),(901,8560329705973257527462),(902,8560329705973257527465),(956,1044962119425245271),(966,1044962119425269847),(968,8412526029114077519893),(971,8560158547195238596744),(1016,1024062),(1017,8389058591),(1019,679998),(1024,391843406298685460),(1025,68727060881470),(1026,563012082607071317),(1027,5838888982),(1028,34088551882774),(1029,19647295310230786880356356),(1030,50583374045204),(1031,99516071190662),(1032,8389361724),(1034,3320765255823988736044),(1035,252566971723193293342576549927),(1036,106115691282591),(1037,10268639316),(1040,33854018585810625662386222),(1042,30829748429675369062522886),(1043,105563384610880),(1045,1024110),(1047,7382687766),(1049,722987208006830026910370938884),(1052,8389140535),(1053,238718270792957957),(1055,84122639433780),(1056,135802303979668),(1058,30240126828564),(1059,35737819283488),(1061,1253472),(1063,9445872508951536042172),(1064,117110136283270),(1066,72845455265533977341075592),(1068,35738154696735),(1070,7584145470),(1072,105015844151461),(1073,100617327526020),(1074,8781695141206178586793),(1077,9297843613625530097688),(1080,745534),(1081,8486452634044358377606),(1083,46733808001044),(1084,127005405552775),(1085,131407076188334),(1086,26391030702085),(1087,67623522172948),(1089,5838921759),(1091,83569393803297),(1092,100615582834820),(1093,1085473624411127944),(1095,32989040254996),(1096,8389492796),(1098,35737819324454),(1099,1044961022799683748),(1100,117112150016204),(1101,35737349382169),(1102,53330676416543),(1104,139100905971886),(1107,32989040255012),(1108,3689754181594427990020),(1110,34088551882790),(1111,463926291520200745),(1113,454899300049502253),(1114,1761364),(1115,292763115857453076),(1116,454892702644117542),(1119,508960089911697440),(1120,8389492828),(1122,47833453879321),(1124,16712114228),(1126,1153058409375260853),(1127,67626139820052),(1128,4612122914324849532953),(1129,2039892),(1131,15503777878),(1135,604186074354943536044875022504),(1136,33854018585804027250196524),(1139,9076653868811292082326),(1141,1098981675453816996),(1142,604184562976222496840935071894),(1147,141303956250688),(1148,106115557138606),(1149,68725986992160),(1150,382835108740366361),(1152,1098977826827509908),(1155,1139547611433074881),(1156,454896551404675113),(1157,105559626096665),(1161,4612122915425703338009),(1162,32989308690452),(1164,483359),(1168,30240126844950),(1171,563017031214735452),(1174,68725987041312),(1176,563017030140862524),(1178,116556621946973),(1179,563017031214342189),(1180,76171329511625752231428244),(1181,1157563657733275761),(1182,8188207151),(1185,1040432130377310230),(1186,9076838540034976702526),(1189,8188207207),(1191,105565935476894),(1192,963857191877664901),(1193,118209782145156),(1194,4612194980717128228900),(1197,9002857885317668724870),(1198,4095641104608263618604),(1199,62129655570480),(1201,68727060865116),(1202,1085473624411127961),(1204,1564797),(1207,5839044659),(1213,1080990368634101844),(1214,124807187701924),(1215,124806717800596),(1217,1040432131183132807),(1218,8388993063),(1220,1031423832416747653),(1221,1108016912255041711),(1222,1107986125795221654),(1224,1040435979809603759),(1225,1040435979809628310),(1227,454896551270432809),(1229,14646962510098753290244),(1232,9445746381770133438623),(1233,116558434312327),(1235,139101174472878),(1240,1121500773102297238),(1244,553998283530739753),(1247,1098981675319574661),(1251,508942496047636512),(1252,1744982),(1254,508960090381459488),(1258,3099287203109908037636),(1260,1787959290313760772),(1265,1837530776884428881),(1266,8187682863),(1267,25993897505195122300600324),(1268,7382483003),(1271,901211),(1272,1837530777756901457),(1275,401455),(1276,68727060865084),(1281,3691241497),(1282,1819489987478298665),(1285,4575067281746565644332),(1286,4575211414528975290444),(1288,507963),(1289,37480722248671019093557292),(1292,968380035039142047),(1295,4132476041012858945552),(1297,3691388975),(1299,1837537375027994656),(1301,3320765255824458498092),(1303,105015642783903),(1309,77380144655278989489987729),(1310,1958010),(1316,132504104681649),(1317,68725986992188),(1318,3099395315889445421062),(1319,14832083052),(1326,382828510462550021),(1327,59380540940324),(1335,1643868844672458756),(1336,59380540940356),(1337,1139516820879220900),(1344,2089231806845254059076751080964100),(1345,56631426162767),(1346,463924644199129120),(1350,563017030878896181),(1351,33853944789819433645621292),(1352,100616454529047),(1353,8389533799),(1354,563012083211083824),(1356,1139543209829392544),(1357,896320791733518471),(1359,9003096605238333579460),(1361,73752887527039391577047172),(1362,7583809583),(1366,1153058410181042407),(1370,100615985488004),(1371,1121500773102297223),(1373,8188207183),(1377,391843405828792327),(1379,35737819324438),(1380,66498779337639292866560134),(1381,436884899660742676),(1383,1071984270166999255),(1385,14647165178680061501444),(1386,70125593703468927250366550),(1387,53332488495129),(1389,62128916733969),(1392,53332488216601),(1393,35738154688537),(1396,35738154885168),(1397,1071984270166909094),(1400,7382458423),(1401,7932955736241568268438),(1405,9335178535360133562461),(1406,1031424932129833108),(1407,1031424932129874068),(1409,47832447107094),(1410,391851652703002645),(1411,1040435979809603750),(1412,3320765255824324354092),(1413,88859848212345678522023942),(1415,483383),(1420,47834258989081),(1427,64383048409795006278344829),(1434,131957435982001),(1436,563003285574426644),(1437,1031445275242807444),(1441,14026547232),(1443,454892702778163205),(1444,463893304023654407),(1445,1153058410180968631),(1447,47834460512281),(1450,33539064520742),(1451,391843405828882440),(1460,47832447107097),(1461,2064446),(1466,53332421533776),(1467,62127776063527),(1468,7583981647),(1470,307043285955912527111399260236),(1472,60478978252825),(1476,30829305680793252013326340),(1480,8412679160296561352741),(1483,8892402627796626940069),(1486,247606143699950350403966746630),(1487,17531416839961858464342022),(1489,56628540252207),(1491,454892702778335252),(1492,1044931881915957381),(1493,116551789518869),(1494,3542193746401240399948),(1498,88521356869648),(1501,3726656680787848798228),(1504,382835107062530056),(1505,463918594066292761),(1506,2804215876716876439558),(1509,14647264289761727758386),(1512,4161200166),(1517,1842007985816510510),(1519,436884902143983641),(1520,486445391383273513),(1522,162179173105668),(1523,309518561313305554164793163820),(1524,106113677393950),(1525,34156176249234388490338350),(1526,2089231806845364757556692634509333),(1527,17531453733450004876681220),(1529,8188125263),(1532,563017030409134125),(1534,7382507579),(1538,68726724976693),(1540,105007723020320),(1541,222105711403052),(1543,563000534983155748),(1544,67627347927078),(1547,4575080794195117850668),(1548,56631426015279),(1550,1819489987679658030),(1552,391835709247488007),(1553,319781964573900807),(1557,824246153117745284),(1558,8264952076524132671509),(1562,1031427681043259561),(1564,8389255239),(1565,441403896880578610),(1569,68725315878991),(1581,1040435979809603753),(1586,68723839213601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1014002806f02d5 0x143c37585930116 0x134c524852f01f6 0xce43ab860f06d6) (w 0xcf44d3833d067e 0x5e41df820c800b 0x1be4388a5f14e2 0x19543c882e90e71)) (q (w 0xa7403787810ed6 0x1be23785f70a26 0x22e3958be10e71 0x1d743bd80d906b9) (w 0x5e400e81750cfe 0x12a452f8a711832 0x19543c882e881f7 0x22c07d87810ed6))) (q (q (w 0x14bc0fc82d900de 0x17dc2c685b30a26 0x183c14e846f09ce 0x1714140406f8eae) (w 0x183c00283d501f7 0xeec50641798eae 0x7d62f887cc8327 0x43b38ae10e69)) (q (w 0x1be0fa806f04c2 0x1bc106c29f0f91 0xf54076836b02f2 0x1d5c2b7860f000a) (w 0x13341e08bc480df 0x1c7c4578b4914be 0x1df43e58b910e6a 0x5542be84be82f3)))) (q (q (q (w 0x1ccc38e84a902ea 0x402f86a70bea 0x17740fa820d02f2 0xdac0378a3b01f6) (w 0x183c00283d501da 0xd7a037c7570ade 0x11b4098800b01f2 0x162c2ca80f109ce)) (q (w 0x2a641b282811492 0x183c00283d500de 0x48c376406f8eae 0x183c54c836504ea) (w 0x3c409f816a81f7 0x9fc13a8a490dda 0x3ec3078a9906ca 0x137c19d83b681e3))) (q (q (w 0x3c42ce85d90aee 0xdac03784f50b86 0x1be3ab860f000a 0x5040218405010d) (w 0x1694120857905ae 0x19242a681bd00e2 0x1cea021c4f50b86 0x9ac1b240718116)) (q (w 0x1d5c307800500de 0xf045a48a4c80df 0xa2c06084bd0eaa 0x265c37882a90b0a) (w 0xbd43a9874502ea 0x12dc46b8494810f 0x21c27a854d037a 0x21e4d3829d0222))))) (q (q (q (q (w 0x9ac30780431531 0x1f2c5c88a5e8087 0x297c0ba85328117 0x7d404580010d4e) (w 0x269c0218071089a 0x1c61b9820c8087 0x17fa045c6a70f95 0x35c417877d1372)) (q (w 0x14ec11d82cd0116 0x2a64226814900e2 0x21c02185130e4e 0xbd4002860f06d6) (w 0x1d5c03789a704d6 0x5c43a7404381da 0x165c2d2864080e3 0x14a410b88df0ae6))) (q (q (w 0xa7402185010b62 0xc5c002860f01da 0x1d5c03789a704d6 0x194615816a800b) (w 0x1e5c4b281a91752 0x143c37581bf0362 0x269c187826b000a 0x1d5c307836b00de)) (q (w 0x10e23d8be6800b 0x1be33e86a3066d 0x307422d40878fe2 0x13b428e40f1813e) (w 0x2e7207dc75b095a 0x8da088c2a3016e 0x1d2405780fb096e 0x53c36c40fb88be)))) (q (q (q (w 0x138459a853e8247 0x6dc27d85bd0e1a 0x253c0dc8c2a8263 0x316c0db8185041e) (w 0xe141c9413f8b4a 0x4fc517828312a2 0x15541d881b706c2 0x4fe2d2898b18b6)) (q (w 0x2a62cf80a90329 0x5843ad81230ea1 0x40c05580a9129e 0x79c43c806d001a) (w 0x262c09f8ba903c2 0x117c2de8455036e 0x112c04e8b4b08b2 0x13ec09885a518b6))) (q (q (w 0x83c11980a88247 0x3414c81e70156 0x21941cc83a10012 0x4c42d28c5b0246) (w 0x117c22c844b013a 0x260db84fb1696 0x6bc386809109c1 0x13ec2de80090b1e)) (q (w 0x263a480fb036e 0x1a12048c93d1029 0xcf44c8409d8602 0x48e1228a268153) (w 0x23e2039c0730e8d 0x2a614986ad0152 0x17c3f289130ad9 0x4c622a87cb0f7e)))))) (q (q (q (q (q (w 0x4fe0ba89550e99 0x4fc3ad845f096d 0x112c0988455053a 0x112c3a780fb0eae) (w 0x187a098c0090e8a 0x115427c88cd0a32 0x1d6c59c874c827f 0x2d427c88cd0c16)) (q (w 0x1d3c09f80a91546 0x1d1c14985af08aa 0x2407d844b0262 0x262a784590e92) (w 0x23440608b390f59 0x2427985208153 0x2455685ab0eb6 0x4c600488f701f7))) (q (q (w 0x1d3423c8887093d 0x153c22a845f0eb6 0x4c400480fb0c0e 0x3ee12c8a948013) (w 0x1e2098c2870395 0x1e604c80950426 0x2563d5805f0f59 0xfd204cc8390eb5)) (q (w 0x8dc00485ad09f2 0x29740b4899a8013 0x20e43a5413f839e 0x586060834c8283) (w 0x1d520b4c3030cfd 0xc4c158416b8012 0x26fc3a34179831a 0x11e409b8810830b)))) (q (q (q (w 0x65625c8426826f 0x6a63f88b090981 0x1d1a0d7c39b1815 0xa5c3a341b99362) (w 0x6fe3568746837b 0x72e2a189e50acd 0xbec14489f90221 0x10d20e7c5cd126e)) (q (w 0x84e30287f709aa 0x1d1a103c20712bd 0xac43a341838306 0x8de15a8746842f) (w 0x1d1a11dc2d50e8d 0x3443a342418626 0x986157874681a3 0x1d1a065c0cb0e8d))) (q (q (w 0x33c3a340cd819a 0x34e0698746819f 0x1d1a135c5b50e8d 0x16e43a342758b76) (w 0x61e0c3874684ff 0x1d1a140c2930e8d 0x6243a34283852a 0x6360c687468313)) (q (w 0x6420c7c18f0e8d 0xc643a34191853a 0xa4e47587468523 0x1d1a14ac8cd0e8d) (w 0x24e43a342979202 0xabe45087468533 0x1d1a158c3470e8d 0x26343a342b392b6))))) (q (q (q (q (w 0xb164c48746856b 0x1d1a16ac97d0e8d 0xf243a342d992fe 0xb7e36d874685bb) (w 0x1d1a174ca730e8d 0x21443a3430f9432 0xc5655b87468627 0x1d1a18bcac90e8d)) (q (w 0x2c9c3a34319901e 0xcee31a87468673 0x1d1a1a3c29d0b21 0x2bf43a3435d95fe) (w 0xd862eb874686bf 0x1d1a1b2c59b0e8d 0x3143a343698c12 0xdce14e8c2c818b))) (q (q (w 0x1d1a1bec9930e8d 0x30d43a34205840a 0xe4e4208746870b 0x1d1a1bfc37f0e8d) (w 0x9dc3a343818702 0xa7614e84b684ef 0x1d1a176c2ed0e8d 0x18ac3a340af815e)) (q (w 0xe6e36a87468733 0x23f20bcc1790e8d 0x4c1d0c4250b0e 0x243e04015802a) (w 0x2e8c54043a38f8a 0x14f419243a58f9a 0x276408e43258952 0x30c1fd82a88783)))) (q (q (q (w 0xb1c34d8bee8187 0x2f441d42c7850e 0x22b419682c68793 0x1d92163c17302de) (w 0x1f321eac00100be 0x13221fdc3a300be 0xbe404e42d985b2 0x18a41dd86c8813b)) (q (w 0xa7a17cc0bd0226 0x10fc3e9429f825e 0x1d421ffc7c70fba 0xffe1ff8401825e) (w 0xa7e1ff829f0eb5 0x188a1ffc05f0eb5 0xdcc0298425081e 0x1adc1bb844d0e6e))) (q (q (w 0xef429386f50df6 0x74c2b1856702e6 0xb7c00288b903ae 0x1da43cf877f0212) (w 0xdce1ff812f0f92 0xe2c1378be906c5 0x1e7c4d385c50212 0x1d3a137c7c90ed2)) (q (w 0xdcc137838b888a 0x9be14f875b07fe 0x9bc04a84450f5d 0x8bc14f841b0eb6) (w 0xcd419882250452 0xc7c11081eb0652 0xa7e23285e284df 0x11e421386950555))))))) (q (q (q (q (q (q (w 0x14d43ac42ab8b9a 0x14ac28084c286e7 0x1a7c37e437986f2 0x148a1dec5250612) (w 0x14c0ec44318786 0x14240c484c688b7 0x8ac11788ac88cb 0x30140ba84308457)) (q (w 0x1d3a0f6c1ed0d32 0x11143a844318002 0xec4209839e88db 0x341fc84888763) (w 0xdec20c83b7068e 0xd5c16143478a02 0xb0e1f384a1080a 0x43660780b50219))) (q (q (w 0x51e1bd82ff028e 0x1d02086c10d0551 0xb0c3a8410f821e 0xbfc08642c388a2) (w 0x10401f82d6821b 0x124025403f874e 0x14b40c684c68093 0x30e426a88208097)) (q (w 0x11cc5b488c5105e 0x1fc4460833108f6 0x156422b872701d2 0xb5e2b289c90a26) (w 0x231441784d50fd1 0x1d0407483f516d2 0x115c29489c905ae 0x184408b42d78a02)))) (q (q (q (w 0x45e0748b69118a 0x43a08357817a 0xe921f3c1c90e9e 0x45e14380bd022e) (w 0x10445f9865d0351 0x28c08b87350e76 0x172c34c87f30b12 0x211415083e70b9a)) (q (w 0x115c0e48465050e 0x129c54f85650882 0x131c0b685b70986 0x28e280837b05ae) (w 0x67c0ea845d09b5 0x19ea08bc77d0f9a 0x2314306882f033a 0x1fa42e68b030cba))) (q (q (w 0x43a280e91786 0x5b405181170e4e 0x130c54f84c7094e 0x115c1bd85b705ae) (w 0x159416184410a02 0x45e20b83468147 0xbfc0b685ed098d 0x11bc280837b021a)) (q (w 0x1cd400087410852 0x4d2086c4570882 0x1cc413d849f0292 0x1cd40008741021a) (w 0x11bc2b2844108ae 0x144c2578574821b 0x43a09ac27b1182 0x1e3424f814907be))))) (q (q (q (q (w 0x4d43e987a90ee6 0x140422b827b15c2 0x28c2b282c30882 0x43e086846f06f6) (w 0x140408785290149 0x110421840a58586 0x99c43d83a6821f 0x18742bd857103ba)) (q (w 0x14042db8a9f098e 0x43c1bd82c308a2 0x1ee209ac455014a 0x11bc460819d95ae) (w 0x2942b2810f021a 0x1d6a052c1350a26 0x93c2638513149e 0x1232086c50106f6))) (q (q (w 0xb2c476413588a2 0x12b43bc85c30a72 0xedc1cf846b0e9e 0xe9c1d88429026a) (w 0xb0c280837b0046 0x4340c880070882 0x155a052c5b7014a 0x10bc5cb8135891a)) (q (w 0x114428080a503e6 0x1104218810d0586 0x1ea2052c0a30e92 0x1e7439780010906) (w 0x28c2b2844108ae 0x4d2086c0a508de 0x144c2bd8571046a 0x1d0209ac46f1182)))) (q (q (q (w 0x18742378135033a 0x74c29d841e826b 0x28bc166819709b2 0x129c3408767156a) (w 0x130c0b6818f0efa 0x93c00081a103ea 0x3b41ae81350a52 0x16dc20d810d015e)) (q (w 0x1154220855908ae 0x10b42b282c308a2 0xdec28080a50096 0x28e0518748814b) (w 0xa9201fc049007d 0x1d3c1c3804992de 0x53c0908726821b 0x13c0ed82cd145e))) (q (q (w 0x2ac08683a702ba 0x110405a82c308ae 0x14b40c8856502da 0x225c013837b0986) (w 0x342db85010146 0x4362808897004e 0x1f4c0a3888b0f59 0x1941d383870092)) (q (w 0x14b40c8810d036a 0x130c0b680270a52 0x14041bd85b7112e 0x10ac05a80a30586) (w 0x35c37f40278882 0x27243018807063e 0x2d405182a50b02 0x20aa024c16d004e)))))) (q (q (q (q (q (w 0x1d54460850b0086 0x131c289875b180a 0x9c2568049049e 0x1594280837b016a) (w 0x10c0cd8684804f 0x11cc23d8303075e 0x1df460288c11122 0xe1c21a87d30f9a)) (q (w 0xf2c26f8023074e 0x45c0c585130a52 0xde42cc84091132 0x168c59d88970986) (w 0x14041bd85b7004e 0x2942b282c30882 0xf9429d82f0804f 0x28bc1d383b5007a))) (q (q (w 0x3401f8395063e 0x166420c88990a52 0x2cec261837906fe 0xb0c22885b70b46) (w 0xdec280804b014a 0x110405180270502 0x13c54d83a6807b 0xb0c51781070242)) (q (w 0x2d41bd85010096 0x156407685651216 0x2c4013803d0146 0x1d043e983130f72) (w 0x1564076844108ae 0x12601e80a3004e 0x152c5f983011455 0x11cc23d87550e96)))) (q (q (q (w 0x144c2e688c11122 0xc4a025c5970986 0x16dc4b4804b007e 0xa041bd85010586) (w 0x3b42b2803d015e 0x1240518559004e 0x2ad41464027821e 0x11540138758807b)) (q (w 0xfe4a982de804f 0x289c12282530271 0x12e0d783548093 0x1aac21b80e9066d) (w 0x19641085a90822 0x11cc100841d0969 0x55c056835b08f6 0x173417f8811151a))) (q (q (w 0xe601c8b9e8147 0x2a92052c2f71229 0x7f445340b18652 0x3042f2836c821b) (w 0xdbc0b683a0822f 0x4d606084c3098a 0x14f40e58b771821 0x53e2658354828f)) (q (w 0x5764f282231821 0xd645680351011 0x128a0c8c53d06a5 0x1124393419b8416) (w 0x2eac0468732833b 0x67e2298518811b 0x22b20d0c0351711 0x3c20d7c33107a6))))) (q (q (q (q (w 0x1cca0e5c2570c5e 0xd1457941d5801e 0x1d120ddc10b0376 0x36c31241db870a) (w 0x2f04017854883bb 0x199c33781dd1242 0x24d43ad404d809a 0x1e6c007879c83fb)) (q (w 0x136143804c8403 0x6e2111cb490395 0x17201ec315007a 0x1a3211ac0f50006) (w 0xebc025809d13ca 0x5641f8892d0d8a 0x7a43a2404b8b9a 0xfe176803e82b3))) (q (q (w 0x8da0c4c1890e89 0x1d820f4c0cb037a 0x25a416f4245826e 0xa36226874e84cf) (w 0xa32161c1010569 0xa363ac845706ce 0xdca0b5ca9302d5 0x117c14642cb8866)) (q (w 0xb5e0fe849e851b 0x1d4216fca4b0ea1 0x24d440642f19672 0x18c3a2434587fe) (w 0xd1e140839c80c7 0x1d121a9ca930ea9 0xb6c4f441e583ca 0xc84126868485b7)))) (q (q (q (w 0x27c5ed835506b6 0x21604281d886bb 0xa040c281f7008d 0x52e0a58726808f) (w 0x1d421b3c8870ea1 0x1dc21bcc12502a2 0xde607e837908be 0x544106832b16d5)) (q (w 0x54609283790202 0x10241cd80290671 0x1d6c00784370eca 0xde40a8876707aa) (w 0x40407e80ff01f2 0x1d42014c28101ae 0x33c0938067027a 0x19e01481250292))) (q (q (w 0x33e46485bf0189 0xa4c43082190089 0x8ec1578a2f0686 0x9ac28c85c50376) (w 0x99c15b40458502 0xd143a740fd907e 0x1d6c07e8759089e 0x31c09e800d008a)) (q (w 0x2d406880cb107e 0x11603380290292 0xa4022806b0279 0xa4a014c84b0292) (w 0x1dc13a809710c2 0x124424783b70a6a 0x41c0058133028a 0x2e03e8343145e)))))))) (q (q (q (q (q (q (q (w 0xb4c1b2820f0da5 0x2c1d980790082 0x28bc08380070502 0x21743ab400780fa) (w 0x87404b400b880e 0x1f400580070422 0xd9c0a481530eaa 0xa044c18a2f063e)) (q (w 0x1c9c014814b020e 0x114c4d140078052 0xd9c0038759019e 0x1e014814b020e) (w 0x1d64005c4510a69 0x1c11d81b90b8a 0xa41b3814b020e 0x7dc1898316800f))) (q (q (w 0x21cc2e281c50a6a 0x2a022c23b059a 0x204423780450212 0x2e2ee83490392) (w 0x40c29a83610019 0x2cc18e40458212 0xd8414b8393001a 0x16642e285350626)) (q (w 0xa04022823b0b16 0x7dc1898392808b 0xb342e281c50a6a 0xbd400540678476) (w 0x14d40068275030a 0xa0403381090206 0xd242ee80450e8a 0x5b463281d28017)))) (q (q (q (w 0x14d413a8313046e 0xdf45838109032e 0x177402287450016 0xd9c0a583490502) (w 0x8ea005c0070052 0x1d6c03885c50212 0x2e014814b0016 0x1c413a83130531)) (q (w 0xa0400584450a6a 0x1c01483670692 0x11601487268017 0x8404d84070ead) (w 0x814268880300ea 0x11c0fb831f145e 0x1d541a48281030a 0xb4c15a81c4808f))) (q (q (w 0x11c3ad40678502 0x30ac2df88c90012 0x11e2df800900ce 0x67c023812d0c95) (w 0x1140a984470e9e 0xd9c003800b0eb2 0x1e01481490296 0x2e31f892d1455)) (q (w 0x1d32014c50f0e89 0x7d41fd40458626 0x19e1ff85f2808f 0xffa030c16300c1) (w 0x9fc0bc406b91f6 0x1de14085ce80eb 0xb6203ec80507fd 0xbfc13b409784fe))))) (q (q (q (q (w 0x2ce2a381668137 0xef2063c22702b9 0x173405640cf8416 0x5605f8014815b) (w 0x1d1205fc4a904a9 0x98c3a240fd8306 0x41e13c874481ff 0x1d12092c27b0e89)) (q (w 0x14443a241278a0e 0x4ce2818744825b 0x1d1209ec5090e89 0x13f43a2414589ee) (w 0x1b603687448297 0x1d120a8c1870e89 0x6cc3a241538362 0x59e0db874482bb))) (q (q (w 0x1d120bcc18b0e89 0x6d43a2406980d2 0x61e0f087448307 0x1d120c5c1df0e89) (w 0x78c3a2419f83ce 0x6ce0e481c28363 0x8ea0dac1c90389 0x62426441b785da)) (q (w 0x4940cf41b984fe 0x6ee0b384e4833f 0xe020e1c1830019 0x170c0dd41c58502) (w 0xcfc0b382cc8377 0x77e285806e8393 0x1920f0c2530395 0x231432e8b0f07a2)))) (q (q (q (w 0x20e43f8854b1056 0xa920f1c8830b9a 0x79e05e811d0026 0x1b42011c0230429) (w 0xb2431741f78b0e 0x8cc166420d8172 0x4023420f82a6 0x63ad8433053a)) (q (w 0xb4c18f85a51289 0x59c4a180d7059a 0x640bf40478b86 0xc401b811c8423) (w 0xde0a8839a8063 0xd7a062c2750189 0x6c422411d8312 0xbec48a401b803a))) (q (q (w 0x1a6431083ae803b 0xea210ac3110a36 0x271a10cc16709e2 0x26e00382810136) (w 0x904348815300ed 0x7e407e815880ef 0x5760c3815d0082 0xac210ec0fd0525)) (q (w 0xe62065c0f90196 0x87207cc1830216 0x30ea10ec26b0522 0x8fc08d422788c6) (w 0x2fc1c78b0a8467 0x1b40ac40bf8952 0xf34213423f820e 0x7344224241854a)))))) (q (q (q (q (q (w 0x12b4277855e84a7 0x149c537830684ab 0x158c1f4820b1426 0x184c05042638ace) (w 0x6d2050c14d117e 0xe2436441f383e6 0x14c05b86290c66 0x184c12b811f0236)) (q (w 0x11ec4e64267925a 0x24b40d2826684ef 0x53413b82570c26 0x8a407d8832834b) (w 0x19b404e887d045e 0x1af451381230602 0x27612c8bdf02ae 0x1cba07dc3770849))) (q (q (w 0x6541a64123851a 0x11f4547419588f2 0x179a133c5eb0bd2 0x1ce213cc5eb0416) (w 0xf0433f427b851a 0x4f40bc81588523 0x17bc40a406980d2 0x27644904179975a)) (q (w 0x2dc06f82f8856b 0xb260a68121023e 0xb664228651111d 0x8ae198822b0c09) (w 0x42439442f985b2 0xbe658782f88603 0xc462ff84a50c09 0x205218bc2db182d)))) (q (q (q (w 0x202a03fc95d00fe 0x1a6c1938131006a 0x92c4cb8a8e8263 0xa8c32c82a4863b) (w 0xc0608083008663 0x4d219cca2f11cd 0xd0e25684eb0a52 0x1d621a2c86b0e65)) (q (w 0xc341a8434d88be 0x5a617d816886a3 0xf24153435f93b2 0x108c21385e70b0e) (w 0xa9e06088cf0182 0xb4a1b0c4411755 0x5620f9c63b03e6 0x1d62169c1870cd6))) (q (q (w 0x11ec04843658896 0x218a048c5cd08e6 0xcf407f899100d2 0x52c25684ff00b6) (w 0x1ba02dc5c302ce 0xcf635887f10a96 0x12b40b384f109c1 0xdde0aa843886cf)) (q (w 0x173440882c10bd1 0x5ac1ff88d28583 0xd943a787590eae 0xde622f873c82d7) (w 0x127a1bec5d30d89 0x11cc13e41938326 0x79c30685de84fb 0x37414380e9118a))))) (q (q (q (q (w 0xe061b2874e83cf 0xe1641786df1605 0x6c60d88855038d 0x1bda0e3c57d0445) (w 0x11543ac4223815a 0x1eac05483fe870f 0x2ec1c0838706ca 0x2a63ac816b0ab2)) (q (w 0x5ae0ab806b0e99 0x2a61c383810152 0x1c9c054854f0eb1 0x108424e40a9869a) (w 0xd5c0ad434d893e 0x7bc0d68b5482b7 0x1a5c31383090ce2 0x80c14781dd01b6))) (q (q (w 0x19fc41282b4835b 0x11cc55d86c483bb 0xbec4b1868308f6 0xd4412428f8b9a) (w 0xbee0ff8660856b 0x12ac2c48b750829 0xd9a1abc17f0cce 0x1d4c3a483658b86)) (q (w 0x4240e443678eaa 0x7d60fa87e88393 0x4c21c0c12f0eb5 0x1d0a06dcac701b6) (w 0x4c63aa87490392 0xaa20e4c01d0521 0x1f1a103c3b9040e 0xe426c4291825e)))) (q (q (q (w 0x10fc148403989ae 0x161414480388523 0x1f4a01cc3170546 0xbec1034387825e) (w 0xa441c342078a7a 0xcf407381ce8523 0x73e2e689370c1a 0x7b41e1834f0df5)) (q (w 0x169424241ed980a 0x67c0c380230382 0x8e0b38145024a 0xd0a0cfc6810ea1) (w 0xeb404141c18b62 0x8bc41040838d8e 0x20ac3f88473079e 0x173457084610cba))) (q (q (w 0xc0c28f889085f7 0x7e381801e8607 0x21a19ec699010d 0xb621a1c50b003a) (w 0xa1c5f64389961e 0x31c1948bde8727 0x9be1378604818f 0xc8e14383230d41)) (q (w 0x2112194c6530545 0x2ba21cac88f0406 0x18ea086c2fd021a 0x4162e281050536) (w 0x17344f289851171 0x229c108888e8537 0x1e742f187a08423 0x305c10843998f46))))))) (q (q (q (q (q (q (w 0x158c29d83670737 0x1a241368adb04be 0xe7633f86690cfa 0x18141cfc53b06cd) (w 0x118460b821100de 0x19fc334839d07de 0x464089803a8423 0xe34113849f073b)) (q (w 0x12ac4f1807b0356 0xfcc321866f0d76 0x5fc1ab86670cda 0xa8c0888019016e) (w 0x246414485fb0542 0xc5a00cc5d51576 0x8445878019073e 0x19fc334839a8033))) (q (q (w 0x1f5409787e48223 0x4bc02d8754825f 0x6408885590e92 0x1e7c1cb821880b7) (w 0xa443aa87c90faa 0xd9c29d82db0bf6 0x6600c805b161e 0xf743a482190ea5)) (q (w 0x1564115875506ce 0x6b200cc0190442 0x223c5a38331006a 0x22b201ac287108a) (w 0x278c2b4405b8342 0x3242b4411197d6 0x160c234412f96ea 0x4bc2ad849b0976)))) (q (q (q (w 0x97c08883ab06ea 0x1ae42a085fd15b6 0x4be33e86890d0a 0x4bc1bb89f10635) (w 0x4a4490802f023e 0x305c32f89d9114e 0x1a14341867f03ba 0x2f405b805b065a)) (q (w 0xa1c07080350182 0x97c1df8270806b 0x20545f581110976 0x16e33e86890d0a) (w 0xcdc0a680df0235 0x5ec379805b10e2 0x1a8c15182a90b0a 0x2b3a02dc67d182e))) (q (q (w 0xca2070c79d0296 0x6401a805b0512 0xcc04741298a82 0x9c40288377078a) (w 0x278c088825f02aa 0x19f43448685102a 0x119c015813a8067 0x53457080df023e)) (q (w 0x1a8c0198871066e 0xae341867d0c5e 0x6ac1c6807b0075 0x1afc31486450067) (w 0xee36486930ce6 0x190c33786bb0065 0x1a2434383830067 0xfbc28b856904be))))) (q (q (q (q (w 0x64c08c81130076 0xac48c80c115b6 0x150409480bd016e 0x138201dc019006a) (w 0x3840b385c30296 0x1aba03dc227094e 0x12ec1ba8a4d0066 0x464089855b0b06)) (q (w 0x1ec24f849d08d2 0xeac4388adb05c6 0x175448c87550076 0x2f405b802b0512) (w 0x14ec2a081290182 0x16a019c019006a 0xa8c2c082891576 0xac2ea85fe8077))) (q (q (w 0xc5c01d80b7017a 0x2b6c172831a8057 0xac1f4821b1576 0xae00c80350066) (w 0xa92019c02d0241 0xcc08d40358192 0xee0a58aea8067 0xac23683870f91)) (q (w 0x1a7418482a28057 0xb9c43886c50b02 0x278a02dc1ef0436 0x16042e982a305c2) (w 0x16c11285670bfe 0x1ee2a1827303de 0x1afc1c6839d0325 0x3041d786c90272)))) (q (q (q (w 0x8942b383e913de 0x1ec5528229045a 0x150c137854304e6 0x1d2c05480190056) (w 0x48401982348033 0x27c42b0402b8236 0x1ee5fe868504da 0x1d3a047c1670e91)) (q (w 0x14ec3aa808f0076 0xc9c15a88948077 0x1f2c22287d4816f 0xdf2064c39906ca) (w 0x4ac28b803507da 0xa2c05385630ace 0xac07a825d00aa 0x48408d86310c72))) (q (q (w 0x4c43f40358066 0xd419580d90c02 0x4e334811b0242 0x4a01ac9c90e99) (w 0x19fc05b803b0622 0xd2009c0a50d06 0x6405880130182 0x6b40bd87528027)) (q (w 0x5b415c83890346 0x2341438845111e 0x1eec3d580230f36 0x4c3aa87571392) (w 0x30417c40198eb6 0x1d24002874a806b 0x2c601a803b8152 0x1f4c3dc80230f51)))))) (q (q (q (q (q (w 0x1d5400c80350162 0xf8200cc0130eae 0x125421e85a50806 0xe5c0b3870b0212) (w 0x1f3c3d2876f0296 0x2d0c1d340238fce 0x279c053842506de 0x46c019804f002a)) (q (w 0x11043a680c10242 0x1d543a78397028a 0x55c13286810046 0x54236874e802b) (w 0x1b3a009c0190026 0xc1c212842708ee 0x56060804d0036 0x1e6a00cc2190f35))) (q (q (w 0x1efa00dc7ab000a 0x400940198032 0x110404640018152 0x8e0008013872a) (w 0x15aa01ac1310e95 0x173c3a5404d945e 0x1d240b381bb0b4a 0xe5c0a585c103f6)) (q (w 0x160451e40b18eaa 0xc2c15181570192 0xbf42198755057a 0x22cc142804c816f) (w 0x643cd808f0eca 0xbf457180b70182 0xe5c0fd84410162 0x601180010eaa)))) (q (q (q (w 0x660fa829d0e9d 0x63ad80a90002 0x8e14383c901b5 0x1a6c1518b0f182d) (w 0x4220808d050e 0x4e00980010046 0xbba011c4930b91 0xaa42c082891576)) (q (w 0x5d45d38bbb009b 0x58c011829f0ea6 0x2843a18109067e 0x13342ac874d0e26) (w 0x1d2c0548005011a 0x8e22084010e92 0xeec24f80fb0d69 0x1b342c485d30942))) (q (q (w 0x72c14580a7174e 0x95c08d8121005a 0x3c437386b706ba 0x8c220808d02ae) (w 0x11b400987550002 0x116c02b8be48047 0x7ac12881d9010a 0x143d8402d82de)) (q (w 0x82c37780058f42 0x6c06081c10552 0x15f4220802d0eae 0x22da016c16f0152) (w 0x43aa802d06c2 0x643ad80230026 0x1341b640018152 0x1d6a009c0c1054a))))) (q (q (q (q (w 0x94c5ab40018002 0x78200cc0e91242 0x2842011c15701ba 0x45404682d90662) (w 0xb62208001050e 0xe629e82070071 0xf6c26e8031071d 0x51c1f783e900b6)) (q (w 0x404682070072 0x90417a8afa8063 0x4d42ce80c10546 0xbd406140398b62) (w 0x11bc23888a90bf2 0x2fcc2128423077e 0x167401c85810b0e 0x142d88529026a))) (q (q (w 0x13606087570152 0xb422080310075 0xb605481710e9e 0x1d34018c10f0151) (w 0x51c1f782628077 0x15e29e83170492 0x15c15185811295 0x81c009817502e6)) (q (w 0x4016803b0182 0x13428080048027 0x33a002c7570152 0x1bbc15483710512) (w 0x140ba88af174e 0x2a4009801b0182 0x4016803101ca 0xd5417b8322800b)))) (q (q (q (w 0x138c1938ac7021a 0x2a1405f401382ae 0x154145812b0952 0x19a4339802b01ea) (w 0x19fc31c86310d82 0x46c09080330d06 0x2340ab80a5057a 0x11043408433018e)) (q (w 0x4e00080050026 0x4c28c84310151 0xfa4192807a8027 0x271c2b382fd07de) (w 0x3c436082590a7a 0xcc0fb80388037 0x1d5c3a985010a52 0x5d4220874d011a))) (q (q (w 0x27c12b801b038e 0x4c002800102ae 0x30443b402b8866 0x14a43dd836f0072) (w 0x22c013824f0a02 0x71c3e7816d02ea 0x55c04f80230036 0x14000802b0152)) (q (w 0x11b403840018026 0x63ad80010152 0x2dd4415855b1181 0xc2c486c708e6) (w 0xa3c334817f0d96 0x2114143850b02d2 0x162e681af111e 0x7244ec802f1241))))))))) (q (q (q (q (q (q (q (q (w 0x223c0b4801d03ba 0x2d1c0418bca8027 0x1438080130006 0x142c00e81690cfa) (w 0x17340d7888f050e 0xc14780148007 0x17340d7888f0a16 0x428580030556)) (q (w 0x1bc2a1882a8007 0x16285801d0fe2 0xe00180350e9d 0xe00189c90119) (w 0x24dc13b892d1029 0x53448c861303a2 0x42e6800305f6 0x4e00e81de8007))) (q (q (w 0x1b244fc8ad30d31 0x2aec0e781a900de 0x2f42e6865d126e 0x562a587f10026) (w 0x6e61c8b05057d 0x6c410827d00c9 0x1fc432e8013002a 0x5dc0ad854b1056)) (q (w 0x28c00085cd0006 0x1740e440038002 0x4542548b47034e 0x6c200ac5cb050e) (w 0x4940368061080a 0x9c3d587650e3a 0xaac01480150ea6 0x5b40a481550eae)))) (q (q (q (w 0x211431b82331526 0x133c1c9862d0cfe 0xa1c08a87f30576 0x4e200acb0f0b96) (w 0xebc50f850b00a2 0x11ec549807f0592 0x2b842308919125a 0x54002402b829a)) (q (w 0x45c0ca8304802b 0x1d3449a82f302c2 0x2fcc046850b002a 0xc4e480010b9a) (w 0xc2e68bf30056 0x5600080a30002 0xebc0b484731021 0x4c05e81390c52))) (q (q (w 0x3743f8865d03ce 0x2fcc2a580a302ee 0x5400bc5cd002e 0x1d42001c0010006) (w 0xe054800306d6 0x183421a80e70721 0x1d3200ac3ad0822 0xae054800f08a2)) (q (w 0xb60e481cd058d 0xf240a1835f1211 0x9c34d8753050e 0x1a6c0168844805f) (w 0xb614383c90b96 0x11cc50f80590591 0x11841e78ae108f6 0x45c3774031834a))))) (q (q (q (q (w 0xcf2019c0c102ea 0xd60ba829b0606 0x30423c850b054d 0xe605180350e9a) (w 0x28c01c808d0009 0x400189c90ea2 0x57c01640058716 0x1a6c2e58b0f0cfe)) (q (w 0x25742f187d6805b 0x11d423e882b0a76 0x10345bc88a88073 0x109c153851b02e6) (w 0xe4460836d0846 0xcc285801d0faa 0x27243e487bd0182 0xc01680050062))) (q (q (w 0x88a002c0010716 0x76610850b05fe 0x161c3068c430581 0xce078831d0226) (w 0xca01ccb791885 0x2b40f683c3069e 0x173417f8811151a 0xae01580048067)) (q (w 0x6400e854b0685 0x9c01a87d48033 0x3043ec80330f7a 0x208435f8014803b) (w 0x5c00d865d003e 0x562e6854b1056 0x1f643de802f0039 0x5600c80c1002a)))) (q (q (q (w 0x238434a88af0fa9 0x92c61c8179004e 0x102c19783350f7a 0x2e043ab88070876) (w 0x2c643f880310d62 0x562e6801501c6 0x10ec10a855d1845 0x44c08c8c050c1a)) (q (w 0x1fc4009808701ba 0x152c4158023005a 0x173449b87510092 0x1d42009c0150072) (w 0xac00a8013034a 0x1c9c0018001000a 0x2f42001c4570003 0x14d405440058426))) (q (q (w 0x113400040038006 0x1a043a140018006 0x4e08080c48007 0x46a00ac10f0eb5) (w 0x1d6200bc3551522 0x63c01f4015802a 0x5200cc00105d2 0x6fc01e401588aa)) (q (w 0x41e3866305da 0x7622187268037 0x1f3a00fc28d0e4d 0x52011c0270882) (w 0x4f456a402b9526 0x624258802b0882 0x78a011c0010046 0x2da2015c0e9070a)))))) (q (q (q (q (q (w 0x3bc3f888c502ca 0x2752016c0e90072 0x47c0088ac30c32 0x407481571596) (w 0x2002008c41b0e96 0x25c38980b502aa 0x6241bd813d047e 0x7c01180110002)) (q (w 0x1d5a008c4510ea2 0x42414023804e 0x2da432e8816804f 0xfd2017c5cd118a) (w 0x445e1875509de 0x4a008c01f1392 0x4e00085c501a2 0x443a440318e4e))) (q (q (w 0x79426884808023 0x8a019c183030e 0x400a80af06a6 0x563a680118022) (w 0x282a011c00f0f35 0x40ff8479161e 0x211c1aa8a23093e 0x5401ac157064e)) (q (w 0x7f201cc01f0e92 0x824427403b8022 0xe4237803b0102 0xfdc301403b8002) (w 0x1734498803d84f2 0x401d80150eb6 0x12601c874a8077 0xec02483c70add)))) (q (q (q (w 0x204201dc7490002 0x1d6c49a85cd007a 0x57201ec0010022 0x1260008189027a) (w 0x3fc02480690019 0x6f4141864f03f2 0x2043a582170b42 0x40c4827f08de)) (q (w 0xdbc09e81b88093 0x98416a80b5084e 0x624024874b078e 0x4fc36440498002) (w 0x14ec1e58b7c809b 0x14625885e3053e 0xf2c24d804d13c5 0x3dc3aa829f00a2))) (q (q (w 0x11c423b87570e9e 0x6ca026c05f0bba 0x15441bf80790082 0x95427783e307b2) (w 0x12b42f1829f0bc2 0x17c3a780f70eaa 0x1d0c3898bb50002 0x1343ab82711406)) (q (w 0xec00a803d0092 0xe63a4801f0072 0x8ea01dc001046d 0x4066403d8002) (w 0x12600080d28083 0x9d2026c00104d5 0x413f40518002 0x15e000828080ab))))) (q (q (q (q (w 0x63202cc0010301 0x41e3405b8002 0x17e000829280bb 0x1a42030c001037d) (w 0x414a40658002 0x1b6000829680d3 0xaba037c0010531 0x415940718002)) (q (w 0x1ee00082c480f3 0x198a03fc00105b9 0x417440818002 0x2160008a0a8107) (w 0xc52039c00100e5 0x40c240878002 0x236000833a8117 0x1b72047c00106d1))) (q (q (w 0x410240978002 0x29600083f68147 0xac2053c00105d9 0x418940a98002) (w 0x2be00080ae815b 0xc62058c00101d5 0x407640b78002 0x1160008044817b)) (q (w 0xc3a03ac00100e9 0x406840bf8002 0x30e00081888183 0xd1a062c001036d) (w 0x40a840c78002 0x1e00080068193 0xb0a066c00101f9 0x40f440cf8002)))) (q (q (q (w 0x34e00081da81a3 0xfa06cc0010239 0x40e2403f8002 0x26e000809a81b7) (w 0x872065c0010195 0x407c40dd8002 0x1de000807681bf 0x27201bc001006d)) (q (w 0xe43a840018002 0x27600883728073 0x25a070c4450071 0x11641b9409780a6) (w 0xe601c80e10022 0xca070ca930f81 0x1ccc05b80e38266 0x34c06180110f86))) (q (q (w 0xb4205bc03901b2 0x15c08d80d71812 0x36405a80d305ea 0x32072c039000e) (w 0x30c02a808f01a2 0x39e39380d18072 0x342074c03901be 0x30c39f87eb01c6)) (q (w 0x39a071c03901a6 0xadc07181270066 0x34c06180b701d2 0xcc02240b78072) (w 0x30c00887c30266 0x11601c80d301b2 0x13c0ac81330ead 0x30c1ad82430242))))))) (q (q (q (q (q (q (w 0x36405a80d305ea 0x13e05b8039000e 0x4940328153030d 0x2de03b874a80cb) (w 0x38e01c80d30b8a 0x242c03540e7809e 0x1eb43d7873101d7 0x4cc01980d100ca)) (q (w 0x13c01c80d30186 0xce3ab80e7008a 0x4cc22c80650ba1 0xe406980c30022) (w 0xce01980e7009e 0x3c03b85bf0fd5 0x39c01987cf0f6a 0xe4069804f008a))) (q (q (w 0x171407280e88067 0x83c0c540458072 0x23c068888900c6 0x13e01c81530186) (w 0x54c02780170e65 0x2d406982f500e2 0x4401c800701b2 0xe405780e0802f)) (q (w 0x4401980170f8e 0x5c0228198802f 0x116022809c802f 0x17741a4893b0065) (w 0x1140938069002e 0x5e02284590072 0x2da019c09d01c6 0x34c00b80330b7e)))) (q (q (q (w 0xce43a140178072 0x33c038805f00b6 0x1c9c01c85c500aa 0x1d6c01c819f0602) (w 0x93448c80848067 0x1c04f88591136 0x212022c0170072 0x27c1aa814f03e2)) (q (w 0x13e00b8039000e 0x18bc23b840f01f5 0x16e35b80b9041a 0x19fc02d8669012d) (w 0x5c258824d140a 0x16c605405f802a 0x75c0e980530406 0x15ac0cb805f06b6))) (q (q (w 0x15c258831f0642 0x1c00a8a5d013e 0x1d0c02780170072 0x11143a88033008a) (w 0x1c10f80148067 0x11f407d40458072 0x2e4317820d081e 0x1160ce8044809f)) (q (w 0x1fc2027c4b1009d 0x1a0c027845b0696 0x19fc33480590d66 0x1734258826714ba) (w 0x11404f841d047a 0x5c01c8007002a 0x96422d804e80a7 0x19a4359805900a6))))) (q (q (q (q (w 0x27c52e867f0d06 0x12c4022823d083a 0x5c01c8015000e 0x11604e80338066) (w 0x153a019c0330e9d 0xcc00a804500d6 0x1d6a019c039000e 0xcc3a54045826e)) (q (w 0x14e01c80bd009f 0x1663b380a10f91 0x5c3b180a10f5d 0x2843b9405b8066) (w 0xbd416f405f8fba 0x6401f808b00be 0x154029805900b6 0x16601c801700ae))) (q (q (w 0x42c03c805d05ad 0x29c2e2814d007a 0x1edc3e887710fb6 0xe4008805500b2) (w 0xf600a801f0066 0x2bc02aca930f65 0x1c4a019c0330072 0x8c411c811b0126)) (q (w 0x65c0da80b504b6 0x42c03d80250042 0x31401f82cf01ae 0x14c1c08033014e) (w 0x15c00885350b8a 0x1d6400b8039015e 0x44165801f007a 0xe405f874e8043)))) (q (q (q (w 0x52010c04f0042 0x863ac8021001e 0x1d6a012c14d05ad 0xe4027874f0032) (w 0x962ee80248033 0x6400f80110ea2 0x111c3a740198e86 0x1d3a00cc0210032)) (q (w 0x84027801907fa 0x1f6200cc03900ae 0xab43b78379004a 0xe4146801b0eb6) (w 0x64219804f0042 0x1d6c05783530022 0x64219828d0036 0x116402780390042))) (q (q (w 0xbc400a40118042 0x10cc146801b0eb6 0x3403d80b50032 0x16fc06280110206) (w 0x15c02780a7010e 0x268200ac0390042 0x1d400880150c2e 0x16fc16781b50462)) (q (w 0x21c00b80af00ae 0xe4010804f014e 0x1d3c00e874c8023 0x541328748802b) (w 0x2a200ac7510e96 0xc403980df015a 0x4408485c500a2 0xea001c0030e9a)))))) (q (q (q (q (q (w 0x5e02880490192 0x254c00680410151 0x5200bc0df002e 0x5a001c74f0006) (w 0x5e2e2805100ae 0x1cc2001c0030ea1 0x1eb4009801700e6 0x5400187ab0f5e)) (q (w 0x443a940038022 0x5622687268027 0x543a880350e91 0x7fc04240158006) (w 0x1d2a00cc919002f 0x27dc00b4015802a 0xd641aa81f10fe2 0x1a0418082d1063e))) (q (q (w 0x5e00385c500ae 0x227457189f70031 0x6600388fb0e86 0xb4451780dd05ad) (w 0x5c03980190212 0xc2e280570836 0x1d440088015000e 0x5f2001c74f0e96)) (q (w 0x206200ac05d024a 0x280c3a14017819a 0x206406682d28033 0x22c332401b8682) (w 0x15c2e2808101ba 0x3200ec05d051a 0x37c06680c9020a 0x96039801e8043)))) (q (q (q (w 0x49400a80290035 0xd44541831a8037 0x8fc00b83628053 0x2943f84017820e) (w 0x173423c893104f2 0x2bc40aa80288063 0x14f40c8830d07d6 0xc6018875a8053)) (q (w 0x4c3aa84a90051 0xaec1a4801b0eae 0x14bc1eb848a8037 0x49430780151032) (w 0x5a00ac05d009a 0xd2456d8713176a 0x6c0a580150eae 0xc00c803100ba))) (q (q (w 0x5645a841b003e 0x8439480830089 0x5e1468123017e 0x6605e82450f51) (w 0x2b843b589630ee5 0x106c0fe80190022 0x743a44017802e 0x5e20d8017009a)) (q (w 0x5400b80bf0e91 0xe3a88003116a 0xc3a880110049 0x1d3c22587590e9e) (w 0x1ec435380988007 0xa00ac0110fc6 0xc9c002401781e6 0x5c0018433012a))))) (q (q (q (q (w 0x10c05840058eb6 0x20ac059832d08fe 0x1441c84a90fe2 0x12ca002c003002a) (w 0x2543e08327028a 0x1400b80030866 0x1600183ff0eb6 0x1d6c00282470fd5)) (q (w 0x1cfa002c1410006 0xc1ff80671036 0x10c36b834c8033 0x151423f865d1816) (w 0x12a43f8882b0642 0x6e00887530b9a 0x170c01b80cb0019 0x1443ef87a1018e))) (q (q (w 0x1bc583400d8022 0x1d243aa805702ce 0x762ee80510182 0x1c023806b0f81) (w 0x6c393801d0046 0x1cc400788268037 0x25a4166401b8036 0x2340e1401d82a6)) (q (w 0x7e405182eb059a 0x36c0368889003a 0x15c02880c1006e 0x7403587c4803b) (w 0x1edc3d380070e7e 0x1400180190036 0xc0338758800b 0x12c2398a1e8033)))) (q (q (q (w 0x197431f8ad70942 0x143a585cd02ae 0x6e22a80058032 0x76001816b0b59) (w 0x16b400e80eb0f55 0x16002801b0006 0x2a00bc0170eb5 0x173432e854b047a)) (q (w 0x2c00387488017 0x64002874b1072 0x12005c455000b 0x5ac00140058b5a) (w 0x1d2c00580050037 0xc015801e800b 0x2f43a4400b802e 0x2e002800b0eb2))) (q (q (w 0xc1ff80670f89 0x75439f401d8016 0x2f41004021851a 0x8401587590866) (w 0x14001800b003a 0x62002c0050176 0x2243d0400b8282 0x360088739001a)) (q (w 0x197440a8bf90e95 0x8bc4fc83330ca6 0x173455d87f11056 0xc006801d8a2a) (w 0x360058019000a 0x2054260864708fd 0x27e419986530cba 0x2aec3f8882b045e)))))))) (q (q (q (q (w 0x4c010c5150b9a 0xc005800d0027 0x18f2005c019000a 0x11ec128819b0cae) (w 0x230455d80a508e6 0x14542e687f11122 0x64001841b002a 0x1e82006c0050016)) (q (w 0x443d887390136 0x76028841b003a 0x8400880010f61 0xc005800d003a) (w 0x1eaa000c019000a 0x1f400a400b9072 0x1a943f1400b8016 0x11c4bd400d8022))) (q (q (w 0x10cc00782011056 0x1c47d400f8ab2 0x563db87c50f4e 0x249a007c00b001e) (w 0x1c11e83210122 0x9a410087f1001e 0x2c00680151576 0x10cc00c85cd0002)) (q (w 0x1154000c0050006 0xe8c33a87aa800f 0x1400085c70332 0x2e00380030866) (w 0xe8c00580890f35 0x1400085c70332 0x2e00380030866 0x2c2d6801b00a9)))) (q (q (q (w 0x140008009000e 0x1e22a80168003 0x14003802d003d 0x1504017400b8006) (w 0x2f0c013882b08e6 0x14003801f0016 0xc00f80130006 0x7ca003c007000a)) (q (w 0x1844d180d50156 0x2f0c3cd80570102 0x182c03f8907025a 0x19c3e283a30012) (w 0xffc3ad873300ba 0xa3400285590006 0x600880070002 0xa3413d834512c5))) (q (q (w 0x1efa005c0110bba 0x1d32007c011169e 0x32007c00f00fa 0x4005800f0042) (w 0x2e0018005000e 0x360088a930fbd 0x24006807d01c1 0x1400380010016)) (w 0xdac000c7510006 0x84590eb2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R u100 Z2054 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z335,Z1231,(R Z2353 u14 14),Z3522⟩,⟨Z548,Z1515,(R u100 Z2685 100),Z3820⟩,⟨(R Z908 u17 17),Z1755,(R u57 Z2925 57),Z4026⟩⟩,⟨⟨(R u65 Z63 65),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3315 u127 127)⟩,⟨(R u1 Z411 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3606⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u63 Z1557 63),(R Z2774 u53 53),Z3910⟩,⟨Z946,(R u108 (R u100 Z1853 100) 108),(R u121 Z2941 121),Z4057⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R u108 (R u100 Z2251 100) 108),Z3380⟩,⟨Z475,Z1358,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3649⟩,⟨Z755,Z1587,(R u63 Z2814 63),Z3938⟩,⟨Z982,(R u37 Z1911 37),(R u121 Z3039 121),Z4117⟩⟩,⟨⟨(R u100 Z174 100),Z1206,(R u108 Z2272 108),Z3449⟩,⟨Z518,(R u21 Z1458 21),Z2642,Z3743⟩,⟨Z810,Z1641,(R (R (R Z2880 u52 52) u64 64) u184 184),Z3965⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),Z3167,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1084 21),Z2064,Z3302⟩,⟨Z353,(R u57 Z1242 57),Z2372,Z3546⟩,⟨Z557,(R Z1524 u14 14),(R u100 Z2689 100),Z3825⟩,⟨Z924,Z1782,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4034⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),(R u108 Z2144 108),Z3321⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3611⟩,⟨(R (R Z639 u5 5) u14 14),(R u63 Z1562 63),Z2790,Z3919⟩,⟨(R Z957 u17 17),(R u37 Z1873 37),(R u121 Z2945 121),Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1189,(R u108 Z2256 108),Z3415⟩,⟨(R Z484 u14 14),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2591,Z3665⟩,⟨Z777,Z1606,(R Z2829 u53 53),(R (R Z3945 u14 14) u78 78)⟩,⟨Z989,(R u101 Z1939 101),(R Z3100 u92 92),Z4124⟩⟩,⟨⟨(R u100 Z183 100),Z1216,(R (R Z2299 u47 47) u173 173),Z3491⟩,⟨Z522,(R u85 Z1475 85),Z2646,Z3749⟩,⟨Z822,Z1656,(R (R (R Z2885 u52 52) u64 64) u184 184),Z3972⟩,⟨(R Z1041 u92 92),Z2019,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R u57 Z2076 57),Z3306⟩,⟨(R Z376 u136 136),(R Z1256 u17 17),Z2417,Z3553⟩,⟨Z565,Z1533,(R u100 Z2693 100),Z3895⟩,⟨(R Z930 u81 81),(R (R Z1788 u33 33) u36 36),(R u121 Z2933 121),Z4042⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2168,Z3326⟩,⟨(R u65 Z447 65),(R Z1336 u92 92),Z2541,Z3633⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1571 63),Z2795,Z3925⟩,⟨Z967,(R u101 Z1889 101),(R u121 Z2977 121),Z4071⟩⟩,⟨⟨Z146,Z1195,(R u108 (R u100 Z2260 100) 108),Z3425⟩,⟨Z501,(R Z1390 u92 92),Z2606,Z3689⟩,⟨Z787,Z1620,Z2851,(R (R Z3952 u14 14) u78 78)⟩,⟨Z1001,(R u37 Z1970 37),(R u57 Z3112 57),Z4130⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1221,Z2330,Z3500⟩,⟨Z532,(R u85 Z1488 85),Z2677,Z3773⟩,⟨Z896,Z1729,Z2906,Z3978⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2026,Z3205,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R u121 Z2100 121),Z3310⟩,⟨Z404,(R u121 Z1274 121),Z2435,Z3601⟩,⟨Z576,Z1544,Z2766,Z3901⟩,⟨Z941,(R u100 Z1801 100),(R u121 Z2937 121),Z4050⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3357⟩,⟨Z463,(R Z1340 u92 92),Z2560,Z3641⟩,⟨Z730,Z1580,(R Z2804 u117 117),Z3932⟩,⟨Z972,(R u37 Z1906 37),(R u121 Z2981 121),Z4077⟩⟩,⟨⟨Z158,Z1200,(R u108 (R u100 Z2266 100) 108),Z3441⟩,⟨Z513,Z1447,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3696⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2859,(R (R Z3958 u14 14) u78 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u121 Z3137 121),Z4137⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1225,Z2341,Z3506⟩,⟨Z541,Z1504,(R u100 Z2681 100),Z3813⟩,⟨Z901,(R u100 Z1750 100),Z2910,Z4019⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2043 100),Z3209,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R u100 Z2055 100),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z336,Z1232,(R Z2354 u14 14),Z3524⟩,⟨Z550,Z1518,Z2686,Z3821⟩,⟨Z920,Z1758,(R u57 Z2926 57),Z4027⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u1 Z415 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u108 Z598 108),Z1558,(R Z2776 u53 53),Z3911⟩,⟨Z953,(R u108 (R u100 Z1859 100) 108),(R u121 Z2942 121),Z4058⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u108 Z2253 108),Z3382⟩,⟨Z479,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2588,Z3651⟩,⟨Z771,Z1591,(R u63 Z2815 63),(R (R Z3940 u14 14) u78 78)⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),(R u121 Z3040 121),Z4120⟩⟩,⟨⟨Z175,Z1213,(R u37 Z2281 37),Z3470⟩,⟨Z519,(R u21 Z1461 21),Z2643,Z3745⟩,⟨Z811,(R Z1653 u92 92),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3966⟩,⟨Z1038,(R u101 Z2000 101),Z3168,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u57 Z2067 57),Z3303⟩,⟨Z363,(R u57 Z1245 57),(R Z2377 u78 78),Z3547⟩,⟨Z558,(R Z1525 u14 14),(R u100 Z2690 100),Z3854⟩,⟨Z925,Z1785,(R u121 Z2930 121),Z4035⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1142 21),(R u108 Z2147 108),Z3322⟩,⟨(R u65 Z434 65),Z1322,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3612⟩,⟨(R (R Z642 u5 5) u14 14),(R u63 Z1563 63),Z2791,Z3922⟩,⟨(R Z958 u17 17),(R u37 Z1875 37),(R u121 Z2973 121),Z4068⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R u108 (R u100 Z2257 100) 108),Z3417⟩,⟨Z488,Z1381,Z2592,Z3666⟩,⟨Z783,Z1608,Z2838,(R (R Z3946 u14 14) u78 78)⟩,⟨Z990,Z1958,Z3105,Z4125⟩⟩,⟨⟨(R u100 Z185 100),Z1217,(R u101 Z2310 101),Z3495⟩,⟨Z525,(R u85 Z1481 85),Z2674,Z3756⟩,⟨(R Z825 u78 78),(R Z1657 u92 92),Z2896,Z3973⟩,⟨(R u21 Z1044 21),Z2020,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1105 85),(R u57 Z2080 57),Z3307⟩,⟨Z400,(R u121 Z1265 121),Z2426,Z3557⟩,⟨Z566,Z1537,Z2753,(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z932 u81 81),(R u100 Z1797 100),(R u121 Z2934 121),Z4043⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1157 85),Z2170,Z3327⟩,⟨Z455,(R Z1337 u92 92),Z2547,Z3635⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 Z1572 63),Z2796,Z3929⟩,⟨Z968,(R u101 Z1891 101),(R u121 Z2978 121),Z4072⟩⟩,⟨⟨Z149,Z1196,(R u108 Z2261 108),Z3427⟩,⟨Z505,(R Z1391 u92 92),Z2610,Z3690⟩,⟨Z794,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2853 u117 117) u127 127),(R (R Z3953 u14 14) u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63),Z4131⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1222,Z2332,Z3501⟩,⟨Z533,Z1496,Z2678,Z3774⟩,⟨Z897,Z1732,Z2907,Z3979⟩,⟨(R u85 Z1060 85),Z2031,Z3206,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1109 85),Z2117,(R Z3311 u127 127)⟩,⟨Z405,(R u121 Z1277 121),Z2450,Z3602⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1547 u78 78),Z2767,Z3902⟩,⟨Z943,Z1810,(R u121 Z2938 121),Z4054⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1168 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3359⟩,⟨Z469,Z1341,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3642⟩,⟨(R (R Z746 u47 47) u143 143),Z1582,Z2806,Z3933⟩,⟨Z979,(R u37 Z1907 37),(R u121 Z2982 121),Z4114⟩⟩,⟨⟨(R Z163 u36 36),Z1201,(R u108 (R u100 Z2267 100) 108),Z3445⟩,⟨Z515,(R u21 Z1449 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3697⟩,⟨(R Z798 u14 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2862,(R (R Z3959 u14 14) u78 78)⟩,⟨Z1018,(R u101 Z1988 101),(R u121 Z3138 121),Z4138⟩⟩,⟨⟨(R Z324 u5 5),Z1226,Z2343,Z3517⟩,⟨Z543,Z1507,Z2682,Z3816⟩,⟨Z903,(R u100 Z1752 100),Z2911,Z4023⟩,⟨Z1076,(R u100 Z2044 100),Z3210,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1082 21),(R u100 Z2056 100),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z346,Z1235,Z2361,Z3525⟩,⟨Z554,(R Z1521 u14 14),(R u100 Z2687 100),Z3823⟩,⟨Z921,(R Z1763 u97 97),(R u57 Z2927 57),Z4030⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u1 Z420 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2474 108),Z3609⟩,⟨Z602,Z1559,(R Z2777 u53 53),Z3916⟩,⟨Z954,(R u108 (R u100 Z1862 100) 108),(R u121 Z2943 121),Z4061⟩⟩,⟨⟨(R u65 Z126 65),Z1187,(R u108 (R u100 Z2254 100) 108),Z3384⟩,⟨(R Z480 u14 14),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2589,Z3661⟩,⟨Z772,Z1596,(R u63 Z2823 63),(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z985 u81 81),(R u37 Z1914 37),(R u121 Z3041 121),Z4121⟩⟩,⟨⟨(R u100 Z177 100),Z1214,(R u37 Z2284 37),Z3471⟩,⟨Z520,(R u21 Z1462 21),Z2644,Z3746⟩,⟨Z813,(R Z1654 u92 92),(R (R Z2882 u52 52) u184 184),Z3970⟩,⟨(R Z1039 u92 92),Z2009,Z3178,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1102 u150 150),(R u57 Z2070 57),Z3304⟩,⟨Z370,(R u57 Z1248 57),(R Z2379 u78 78),Z3548⟩,⟨Z560,Z1527,Z2691,Z3866⟩,⟨Z927,(R (R Z1786 u33 33) u36 36),(R u121 Z2931 121),Z4039⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1143 21),(R u108 Z2156 108),Z3323⟩,⟨(R u65 Z437 65),Z1331,(R u121 Z2516 121),Z3613⟩,⟨(R (R Z643 u5 5) u14 14),(R u63 Z1566 63),Z2792,Z3923⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),(R u121 Z2974 121),Z4069⟩⟩,⟨⟨Z139,Z1193,(R u108 (R u100 Z2258 100) 108),Z3422⟩,⟨Z495,(R Z1388 u92 92),Z2593,Z3668⟩,⟨Z784,Z1609,Z2839,(R (R Z3950 u14 14) u78 78)⟩,⟨Z992,(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63),Z4126⟩⟩,⟨⟨(R u100 Z186 100),Z1218,(R u101 Z2311 101),Z3496⟩,⟨Z528,(R u85 Z1482 85),Z2675,Z3765⟩,⟨Z883,(R Z1658 u92 92),Z2899,Z3974⟩,⟨(R u21 Z1046 21),Z2021,(R (R Z3182 u64 64) u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R Z2086 u33 33),Z3308⟩,⟨Z401,(R u121 Z1268 121),(R Z2431 u127 127),Z3560⟩,⟨Z567,Z1539,Z2764,Z3897⟩,⟨(R Z934 u81 81),(R u100 Z1798 100),(R u121 Z2935 121),Z4046⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3328⟩,⟨Z459,(R Z1338 u92 92),Z2548,Z3637⟩,⟨Z724,(R u63 Z1573 63),Z2797,Z3930⟩,⟨Z970,(R u101 Z1895 101),(R u121 Z2979 121),Z4075⟩⟩,⟨⟨Z152,Z1197,(R u108 (R u100 Z2263 100) 108),Z3428⟩,⟨(R Z507 u78 78),(R Z1392 u92 92),Z2613,Z3692⟩,⟨Z795,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2856 u117 117) u127 127),(R (R Z3954 u14 14) u78 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R u63 (R u57 Z3118 57) 63),Z4133⟩⟩,⟨⟨Z285,Z1223,Z2335,Z3503⟩,⟨Z538,Z1500,(R u100 Z2679 100),Z3810⟩,⟨Z898,(R (R Z1734 u33 33) u36 36),Z2908,Z4017⟩,⟨(R u85 Z1062 85),(R Z2033 u36 36),Z3207,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1110 85),Z2124,(R Z3313 u127 127)⟩,⟨Z406,Z1288,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3603⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1550 u78 78),Z2768,Z3907⟩,⟨Z944,Z1811,(R u121 Z2939 121),Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),Z2222,Z3375⟩,⟨Z473,Z1353,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3644⟩,⟨(R (R Z748 u47 47) u143 143),Z1584,(R u63 Z2811 63),Z3936⟩,⟨Z980,(R u37 Z1908 37),(R u121 Z3027 121),Z4115⟩⟩,⟨⟨(R Z164 u36 36),Z1202,(R u108 Z2268 108),Z3446⟩,⟨Z516,(R u21 Z1452 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3701⟩,⟨Z808,Z1635,Z2863,Z3963⟩,⟨Z1027,(R u101 Z1996 101),Z3158,Z4139⟩⟩,⟨⟨Z331,Z1227,Z2346,Z3519⟩,⟨Z544,Z1511,(R u100 Z2683 100),Z3817⟩,⟨(R Z904 u17 17),(R u100 Z1753 100),(R u57 Z2923 57),Z4024⟩,⟨(R u21 Z1077 21),Z2047,(R u63 Z3226 63),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),Z2057,Z3301⟩,⟨(R Z348 u69 69),(R u57 Z1239 57),Z2369,Z3545⟩,⟨Z555,(R Z1523 u14 14),Z2688,Z3824⟩,⟨Z923,Z1765,(R u57 Z2928 57),Z4032⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u1 Z421 1),(R (R Z1313 u58 58) u154 154),Z2488,Z3610⟩,⟨(R Z612 u92 92),(R u63 Z1560 63),(R Z2778 u53 53),(R (R Z3918 u14 14) u78 78)⟩,⟨Z956,(R u100 Z1867 100),(R u121 Z2944 121),Z4062⟩⟩,⟨⟨(R u65 Z128 65),Z1188,(R u108 Z2255 108),Z3412⟩,⟨(R Z481 u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2590,Z3663⟩,⟨Z775,(R Z1603 u127 127),(R u63 Z2824 63),(R (R Z3944 u14 14) u78 78)⟩,⟨(R Z988 u81 81),(R u101 Z1934 101),Z3052,Z4122⟩⟩,⟨⟨Z178,Z1215,(R u37 Z2285 37),Z3488⟩,⟨Z521,(R u21 Z1464 21),Z2645,Z3747⟩,⟨Z820,(R Z1655 u92 92),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3971⟩,⟨(R Z1040 u92 92),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4150⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),(R u57 Z2074 57),Z3305⟩,⟨(R Z375 u136 136),(R u57 Z1251 57),Z2415,Z3550⟩,⟨Z562,Z1530,(R u100 Z2692 100),Z3868⟩,⟨Z929,(R (R Z1787 u33 33) u36 36),(R u121 Z2932 121),Z4041⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2161,Z3325⟩,⟨(R u65 Z441 65),(R Z1335 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩,⟨Z656,(R u63 Z1569 63),Z2794,Z3924⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2976 121),Z4070⟩⟩,⟨⟨Z141,Z1194,(R u108 Z2259 108),Z3424⟩,⟨Z499,(R Z1389 u92 92),Z2594,Z3670⟩,⟨Z786,Z1614,Z2842,(R (R Z3951 u14 14) u78 78)⟩,⟨Z995,(R u37 Z1961 37),(R u57 Z3111 57),Z4129⟩⟩,⟨⟨(R u100 Z187 100),Z1219,Z2329,Z3498⟩,⟨Z531,(R u85 Z1487 85),(R u100 Z2676 100),Z3769⟩,⟨Z894,Z1712,Z2900,Z3977⟩,⟨(R u21 Z1050 21),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1107 85),(R u121 Z2096 121),Z3309⟩,⟨Z403,(R u121 Z1271 121),(R Z2433 u127 127),Z3598⟩,⟨Z570,Z1541,Z2765,Z3900⟩,⟨Z936,(R u100 Z1799 100),(R u121 Z2936 121),Z4048⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3351⟩,⟨Z462,Z1339,Z2551,Z3639⟩,⟨Z727,Z1574,(R Z2802 u117 117),Z3931⟩,⟨Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2980 121),Z4076⟩⟩,⟨⟨Z155,Z1199,(R u108 (R u100 Z2264 100) 108),Z3430⟩,⟨Z512,Z1393,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3694⟩,⟨Z796,(R (R Z1630 u64 64) u160 160),(R (R Z2858 u117 117) u127 127),(R (R Z3957 u14 14) u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u57 Z3124 57),Z4134⟩⟩,⟨⟨Z289,Z1224,Z2340,Z3505⟩,⟨Z539,Z1501,Z2680,Z3811⟩,⟨Z899,(R (R Z1735 u33 33) u36 36),Z2909,Z4018⟩,⟨(R u85 Z1066 85),(R Z2034 u36 36),Z3208,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),Z2135,(R Z3314 u127 127)⟩,⟨(R u1 Z408 1),Z1296,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3604⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,Z2771,Z3908⟩,⟨Z945,(R Z1817 u97 97),(R u121 Z2940 121),Z4056⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u108 Z2250 108),Z3376⟩,⟨Z474,Z1355,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3645⟩,⟨Z751,Z1585,Z2813,Z3937⟩,⟨Z981,(R u37 Z1910 37),(R u121 Z3029 121),Z4116⟩⟩,⟨⟨(R Z165 u36 36),Z1203,(R u108 (R u100 Z2269 100) 108),Z3447⟩,⟨Z517,(R u21 Z1456 21),Z2641,Z3742⟩,⟨Z809,Z1640,Z2869,Z3964⟩,⟨(R Z1036 u92 92),(R u101 Z1997 101),Z3166,Z4141⟩⟩,⟨⟨Z334,Z1228,(R Z2351 u14 14),Z3521⟩,⟨Z546,Z1513,Z2684,Z3818⟩,⟨(R Z906 u17 17),(R u100 Z1754 100),(R u57 Z2924 57),Z4025⟩,⟨(R u21 Z1078 21),(R u100 Z2049 100),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191),(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
