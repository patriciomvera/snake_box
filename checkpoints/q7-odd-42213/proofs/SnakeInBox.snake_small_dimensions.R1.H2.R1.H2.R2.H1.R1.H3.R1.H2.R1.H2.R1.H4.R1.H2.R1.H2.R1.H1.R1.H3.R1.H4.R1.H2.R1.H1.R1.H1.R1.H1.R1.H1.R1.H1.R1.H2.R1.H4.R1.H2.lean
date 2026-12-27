import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2691592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458870415456) (lf 57349) (lf 57349)) (lf 62125695672361) (lf 14967038151) (lf 68726792364093)) (node (lf 44533509398537) (lf 4094124083) (lf 53332689936415) (lf 3277083)) (node (lf 1253527) (lf 12027736550504854519879) (lf 131407143297191) (lf 3342685)) (node (lf 126455515504774) (lf 16040714439) (lf 62129856946257) (lf 1966192))) (node (node (lf 4630814725) (lf 132503030833321) (lf 16711852233) (lf 8188182622)) (node (lf 3422740499) (lf 11658900734477227950124) (lf 1008928926708973774) (lf 3260711)) (node (lf 18144022437905) (lf 360328107062231048) (lf 132506789388489) (lf 3162479)) (node (lf 483375) (lf 53331750363153) (lf 1007715) (lf 116559507521576))) (node (node (lf 11208302727) (lf 12148170899) (lf 14967087323) (lf 1157561459784024256)) (node (lf 10182981044251920580612) (lf 4362469408) (lf 1859683) (lf 3244349)) (node (lf 123708011454609) (lf 14631420108) (lf 68726792429613) (lf 109960827043856)) (node (lf 11879686285) (lf 132505178546321) (lf 1859795) (lf 138550545711156))) (node (node (lf 79791760533807327459983364) (lf 311318) (lf 12839492372788973043788) (lf 3211535)) (node (lf 47830836371463) (lf 11953940565910847266820) (lf 9003074085041039229124) (lf 3244363)) (node (lf 810742502202318980) (lf 15906611405) (lf 1957999) (lf 123155503644696)) (node (lf 11879702695) (lf 51132995510293) (lf 17249018101) (lf 136352864600136)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 62125695639569) (lf 14430150857) (lf 563017030879117372)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 6376087583) (lf 3211553)) (node (lf 120409073901723) (lf 127007486189767) (lf 9076843046387410583718) (lf 3293535)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 62129789829200) (lf 98966650126366))) (node (node (lf 11074183301) (lf 132504104607913) (lf 15101141145) (lf 901214)) (node (lf 12013756563) (lf 139101174472885) (lf 53332689952801) (lf 3195179)) (node (lf 35736342700049) (lf 114912455614661) (lf 132506789159081) (lf 3285391)) (node (lf 1532079) (lf 101553901283135817486237712) (lf 811059) (lf 126455112319016))) (node (node (lf 22541666164743) (lf 32988906012708) (lf 9224371956933029675162) (lf 3227907)) (node (lf 117110136283269) (lf 9445602264933595480224) (lf 1876069) (lf 3178821)) (node (lf 29139809902597) (lf 7315529805) (lf 13429788191944442740780) (lf 125353990062096)) (node (lf 15906218149) (lf 5839167571) (lf 16980582645) (lf 123158187999296))) (node (node (lf 92918464454789) (lf 12148088985) (lf 139103322218709) (lf 3227925)) (node (lf 118208171532435) (lf 125907571875973) (lf 9003074083391570215076) (lf 3211601)) (node (lf 25841275035655) (lf 6376005711) (lf 7449927759) (lf 136349643374616)) (node (lf 16040452263) (lf 50583239688212) (lf 1024123) (lf 125358553464916)))) (node (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 91882494649641645491191824) (lf 16711950551) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 6375989279) (lf 3326241)) (node (lf 105014032031895) (lf 127008023044231) (lf 136904835916005) (lf 3195235)) (node (lf 26391030841352) (lf 62128917192783) (lf 132507192107217) (lf 123155906297886))) (node (node (lf 1543577607) (lf 1466419) (lf 1117010369560772760) (lf 141304224686305)) (node (lf 29138736029715) (lf 106115691405471) (lf 53332622835744) (lf 3326251)) (node (lf 10625756950164884619280) (lf 8560226109437932765320) (lf 1941613) (lf 3187075)) (node (lf 4094042157) (lf 132505178595529) (lf 2056437) (lf 109963242962996))) (node (node (lf 40133315338245) (lf 12148170917) (lf 68725718605909) (lf 3293443)) (node (lf 2080579607) (lf 55531042054213) (lf 59930162274341) (lf 3342661)) (node (lf 55528894275589) (lf 7315628109) (lf 139104396091597) (lf 1245208)) (node (lf 8707709976289488437388) (lf 5839151123) (lf 16980549845) (lf 136352327729216))) (node (node (lf 112161729912964) (lf 16711688361) (lf 1826911) (lf 3211543)) (node (lf 18143619768341) (lf 1630279) (lf 61029808365607) (lf 3227987)) (node (lf 56627600613383) (lf 5302181903) (lf 132507192058063) (lf 1474612)) (node (lf 1450033) (lf 52232641470487) (lf 1007675) (lf 138552693194836)))) (node (node (node (lf 1409392645) (lf 106114751783057) (lf 16711868569) (lf 9445872513899808129212)) (node (lf 1543675923) (lf 68723839311917) (lf 123710025162911) (lf 3309861)) (node (lf 8191210140627843104910) (lf 40136939708425) (lf 132506789404873) (lf 3178861)) (node (lf 15637749925) (lf 44535388905489) (lf 8892402629997261095088) (lf 138549069316126))) (node (node (lf 2617434119) (lf 483379) (lf 6241869907) (lf 141303956250817)) (node (lf 46730922074117) (lf 1581121) (lf 15101305041) (lf 3260721)) (node (lf 106113677910161) (lf 181425459019852) (lf 68727060930637) (lf 86871082516496)) (node (lf 7315234853) (lf 132505178579145) (lf 2023651) (lf 125356405981236))) (node (node (lf 22541666230281) (lf 3422871575) (lf 68725718556749) (lf 3178761)) (node (lf 5838675991) (lf 46734412128261) (lf 59380406452260) (lf 3293511)) (node (lf 125905692598437) (lf 15906513101) (lf 139104127393965) (lf 105563317338136)) (node (lf 7449485359) (lf 14698602707) (lf 16443416757) (lf 123158724870216))) (node (node (lf 113810124972175) (lf 136352328220824) (lf 53332690001999) (lf 3326231)) (node (lf 17593863946260) (lf 47833655336967) (lf 56631426072614) (lf 3178845)) (node (lf 10847144907794660253702) (lf 4058707078566841466894) (lf 131957436235982) (lf 1753174)) (node (lf 35737416622097) (lf 51682885648406) (lf 138555311210682) (lf 131955757547606))))) (node (node (node (node (node (lf 155653) (lf 131956428636256) (lf 155653) (lf 155653)) (lf 62126769446957) (lf 14430036119) (lf 68727664902236)) (node (lf 44533509529617) (lf 8254890043) (lf 6510338079) (lf 3293467)) (node (lf 1319065) (lf 12027664488512367419398) (lf 9076870068535266394310) (lf 3211615)) (node (lf 1384489) (lf 13893165199) (lf 62129856946225) (lf 2031736))) (node (node (lf 9463472261) (lf 106114751766673) (lf 14295834777) (lf 999534)) (node (lf 5570224147) (lf 11658900736126696718380) (lf 1843297) (lf 3309863)) (node (lf 35736342749209) (lf 40136872591368) (lf 132506789388457) (lf 3211631)) (node (lf 163831125229612) (lf 62127843385361) (lf 1007699) (lf 117659019165736))) (node (node (lf 13355786375) (lf 102266662445202) (lf 14967070875) (lf 3162371)) (node (lf 10182981059645083369476) (lf 35738154827808) (lf 6913040483) (lf 3309885)) (node (lf 1351717) (lf 1679437) (lf 13429788193594314358828) (lf 116557896908816)) (node (lf 15906250925) (lf 132506252353681) (lf 1859763) (lf 109964048269376))) (node (node (lf 79791760605864921497911300) (lf 12953493673) (lf 12839492374438441812044) (lf 3244303)) (node (lf 5838725143) (lf 11953940565911115702276) (lf 9003074085041039229092) (lf 3260747)) (node (lf 1026915284316102788) (lf 15906480269) (lf 7584211047) (lf 125354526933016)) (node (lf 11879702671) (lf 50583239802948) (lf 2105593) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 16711868629) (lf 68726725247036)) (node (lf 2951695242168969052172) (lf 16845856923) (lf 6376054863) (lf 3244321)) (node (lf 119859250946194) (lf 127008023060679) (lf 9076870068535266164902) (lf 3318163)) (node (lf 26940786647049) (lf 1712209) (lf 62129789829168) (lf 105563719991326))) (node (node (lf 13221666949) (lf 132503030800529) (lf 16711950489) (lf 141304224751857)) (node (lf 14161240211) (lf 139101174472877) (lf 53332555735073) (lf 3244331)) (node (lf 53328528744465) (lf 13490512069) (lf 9150634525732254580904) (lf 3309935)) (node (lf 12483674284) (lf 101553901350691461298487312) (lf 679987) (lf 131952670539816))) (node (node (lf 40133852209159) (lf 32988906012692) (lf 1810525) (lf 3252619)) (node (lf 1237015) (lf 1613893) (lf 59930162520133) (lf 3227973)) (node (lf 55528894308389) (lf 6241755205) (lf 139104396091621) (lf 126453501706256)) (node (lf 12684992653) (lf 6107603027) (lf 16712114405) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 16711590057) (lf 139103322218701) (lf 3277077)) (node (lf 118208171532423) (lf 125908377247941) (lf 9003074085041038983332) (lf 3244369)) (node (lf 56628003282983) (lf 7449747535) (lf 7449927727) (lf 138548666662936)) (node (lf 16040583343) (lf 121510330671253) (lf 8389615707) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 106114751783081) (lf 15101255833) (lf 9445872513900345131228)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 105014032031887) (lf 963883583378350214) (lf 128108608659657) (lf 3228003)) (node (lf 26391030824968) (lf 53331750412305) (lf 132507057660081) (lf 125354929586206))) (node (node (lf 2617319431) (lf 434227) (lf 1117015867118911640) (lf 141304224686273)) (node (lf 46730922074131) (lf 106115691307167) (lf 53332488618016) (lf 3178801)) (node (lf 10625756967207516225560) (lf 647245) (lf 68727060930661) (lf 3219847)) (node (lf 7315267629) (lf 132506252353743) (lf 2007267) (lf 116560312827956))) (node (node (lf 22541666164741) (lf 12685058213) (lf 53332555767885) (lf 3318163)) (node (lf 47830836387863) (lf 46734143692805) (lf 59380406698052) (lf 3211591)) (node (lf 10773132750418941878276) (lf 6241755149) (lf 139104396091565) (lf 86871619387416)) (node (lf 1433647) (lf 12470404365078758055954) (lf 16980549813) (lf 138551351017536))) (node (node (lf 9961593105864873598982) (lf 16711688345) (lf 53332690034775) (lf 3227927)) (node (lf 13745439023113) (lf 47834058006599) (lf 61029808136231) (lf 3277139)) (node (lf 3154436103) (lf 7449862223) (lf 132507192058031) (lf 1572928)) (node (lf 35737416622121) (lf 47834326425623) (lf 16980599003) (lf 123159664394326)))) (node (node (node (lf 2483134469) (lf 132504104607919) (lf 15101239497) (lf 9335178535360133824700)) (node (lf 3422724115) (lf 68723570810925) (lf 123710025097375) (lf 3326245)) (node (lf 8191210140627843072142) (lf 44535120453641) (lf 132506789404841) (lf 3195245)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 9445818464107209818288) (lf 98967321215016))) (node (node (lf 4764917767) (lf 417811) (lf 8255152219) (lf 141303419248833)) (node (lf 46732801155093) (lf 35738221944865) (lf 15101304993) (lf 3309873)) (node (lf 123705863954577) (lf 1695949) (lf 68727060930605) (lf 92368640737296)) (node (lf 4094009357) (lf 132506252353741) (lf 2056419) (lf 126455917625396))) (node (node (lf 40133852274697) (lf 409638) (lf 12839366271999406669900) (lf 3178765)) (node (lf 2080563219) (lf 55531042021381) (lf 130307766132901) (lf 3342663)) (node (lf 125906229469349) (lf 14832738501) (lf 1080994217999302828) (lf 109961363914776)) (node (lf 3154436111) (lf 14430134419) (lf 16712130791) (lf 125357748158536))) (node (node (lf 113811198713999) (lf 136351522816152) (lf 6510338135) (lf 3162395)) (node (lf 13745371906056) (lf 56629748359175) (lf 60480052314150) (lf 3244381)) (node (lf 127005338443943) (lf 14027448519) (lf 131957436039342) (lf 1835104)) (node (lf 62126769446959) (lf 47834259308566) (lf 2072701) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 136354475212896) (lf 155655) (lf 155655)) (lf 35737416572945) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 1771031555610981269512) (lf 549472143847866394) (lf 6376087639) (lf 3326235)) (node (lf 1270064574955216914) (lf 12027736546106405347334) (lf 9076870068535266394278) (lf 3244383)) (node (lf 26940786663461) (lf 16040845519) (lf 62129856716849) (lf 2064508))) (node (node (lf 13221568645) (lf 132504104607917) (lf 16711852185) (lf 999518)) (node (lf 10134659219) (lf 139101174472891) (lf 53332690051153) (lf 3326247)) (node (lf 53328528793625) (lf 43985364631560) (lf 128108474212521) (lf 3244399)) (node (lf 1433773) (lf 62128917192721) (lf 1007667) (lf 123156577386536))) (node (node (lf 13356032135) (lf 1482805) (lf 14698569883) (lf 3187075)) (node (lf 117110136283283) (lf 12953575613) (lf 194620404039779) (lf 3326269)) (node (lf 29140078370853) (lf 5436448837) (lf 13429734148748914294828) (lf 117657408552976)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 1728691) (lf 116561118134336))) (node (node (lf 79791760605869319544422404) (lf 12953493657) (lf 139103322218715) (lf 3260687)) (node (lf 5838659591) (lf 125907840344261) (lf 8707908163813707907236) (lf 3293515)) (node (lf 1368103) (lf 1695823) (lf 7584211023) (lf 126454038577176)) (node (lf 12819226791) (lf 50583239802900) (lf 2040041) (lf 117661971955796)))) (node (node (node (node (lf 1204359) (lf 136354743648356) (lf 1204359) (lf 1204359)) (lf 91882494649641645491191848) (lf 14430150809) (lf 139105067180253)) (node (lf 6493974569610265067656) (lf 1548349) (lf 52232641437727) (lf 3277089)) (node (lf 1302559) (lf 127008023109831) (lf 9076870067985174806694) (lf 3342687)) (node (lf 26391030841380) (lf 53331750412361) (lf 62129789599792) (lf 109961766567966))) (node (node (lf 13221798021) (lf 132504104607889) (lf 16711753881) (lf 141304224751841)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 53332622934096) (lf 3260715)) (node (lf 53330676293657) (lf 14027399367) (lf 9150666052579047833768) (lf 3342703)) (node (lf 1417261) (lf 101553901350691461298454544) (lf 67076786634802) (lf 136350717116456))) (node (node (lf 40134925950983) (lf 29140413874196) (lf 53332555817045) (lf 3260675)) (node (lf 1677910035) (lf 46734412161093) (lf 59930162520101) (lf 3260741)) (node (lf 55528088969221) (lf 7315497029) (lf 132507057823949) (lf 131951059927056)) (node (lf 15906349229) (lf 5704933395) (lf 16712114357) (lf 126456722931776))) (node (node (lf 7379454317793297612932) (lf 16711590041) (lf 139103053717709) (lf 3293461)) (node (lf 711652314142883974) (lf 125908377182341) (lf 1892455) (lf 3293521)) (node (lf 2751782919) (lf 6375989319) (lf 7449731119) (lf 1294366)) (node (lf 16040452239) (lf 9003002017000365523092) (lf 8389615675) (lf 131955623329876)))) (node (node (node (node (lf 2483101701) (lf 136355548954736) (lf 2483101701) (lf 2483101701)) (lf 97318524493969) (lf 16711868617) (lf 9445872513900345131196)) (node (lf 7674638256168252850312) (lf 35738221977645) (lf 123710025195735) (lf 3195173)) (node (lf 7010483411371519295630) (lf 1035941177416278150) (lf 128108608659625) (lf 3309923)) (node (lf 11342766245) (lf 53331750395977) (lf 9445818464107210014928) (lf 126454441230366))) (node (node (lf 4764803079) (lf 3959857203) (lf 1794139) (lf 141304224555201)) (node (lf 46732801122323) (lf 105565935583406) (lf 15101321437) (lf 3211569)) (node (lf 10625756967207516225552) (lf 745549) (lf 62129722662989) (lf 83572547584016)) (node (lf 4094009381) (lf 123709085573265) (lf 2007219) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 12148056213) (lf 68725987057749) (lf 3326211)) (node (lf 1677910023) (lf 55530236715013) (lf 59380406698020) (lf 3227975)) (node (lf 10773348923201055662084) (lf 3984911095072614285324) (lf 139104127590605) (lf 92369177608216)) (node (lf 3288719399) (lf 14430150867) (lf 16443547861) (lf 116561655005256))) (node (node (lf 87420906365063) (lf 16711491737) (lf 6510338139) (lf 3277079)) (node (lf 18143619768329) (lf 56630151028807) (lf 60480052543558) (lf 3293523)) (node (lf 6912598055) (lf 6375989263) (lf 132507191861423) (lf 1638472)) (node (lf 26941189333009) (lf 52232641372183) (lf 16980598971) (lf 125358687682646)))) (node (node (node (lf 2483200005) (lf 132503030849681) (lf 16711950549) (lf 9445872510601273245884)) (node (lf 5570207763) (lf 11658630518499585720364) (lf 122610245099679) (lf 3211559)) (node (lf 8191210140077751713934) (lf 44535120437257) (lf 136904835915977) (lf 3309933)) (node (lf 385069) (lf 53331750395921) (lf 9445818464106941382832) (lf 105564391079976))) (node (node (lf 4765048839) (lf 3959840787) (lf 6241869851) (lf 1157563659344281792)) (node (lf 46732801122309) (lf 4362567728) (lf 15101206689) (lf 3326257)) (node (lf 123708011454623) (lf 1794253) (lf 62129722466349) (lf 98965710602256)) (node (lf 7315365933) (lf 132505178579089) (lf 2056403) (lf 131953475846196))) (node (node (lf 40134926016521) (lf 409622) (lf 12839492374438441861204) (lf 3244301)) (node (lf 5838659603) (lf 11953868503918762827780) (lf 128108474179749) (lf 3162443)) (node (lf 125906229502117) (lf 15906480325) (lf 1135039063399170220) (lf 116558433779736)) (node (lf 7449468967) (lf 981902380739747986) (lf 16577781975) (lf 126457259802696))) (node (node (lf 113811198828687) (lf 136352328122520) (lf 53332690001951) (lf 3195163)) (node (lf 17593863946248) (lf 56630687948871) (lf 128108608413863) (lf 3277149)) (node (lf 127005338427527) (lf 16040730831) (lf 131407076245678) (lf 1867876)) (node (lf 35737416605737) (lf 51682885550102) (lf 68727732019293) (lf 138552827412566))))) (node (node (node (node (node (lf 141838207991812) (lf 138553498501216) (lf 141838207991812) (lf 141838207991812)) (lf 62126769446953) (lf 15101255893) (lf 68727664771132)) (node (lf 2951623176328392572936) (lf 12819325083) (lf 52232909938719) (lf 3178785)) (node (lf 120407194820755) (lf 12027736550504854511622) (lf 8781695141208057757862) (lf 3277151)) (node (lf 22542605918217) (lf 16040714383) (lf 62129722499121) (lf 92369580261406))) (node (node (lf 13221601413) (lf 132503030833297) (lf 16711950537) (lf 8188182622)) (node (lf 10403111059) (lf 139100906021045) (lf 53332690051105) (lf 3162411)) (node (lf 53330676293663) (lf 43985364615176) (lf 136905372803273) (lf 3260783)) (node (lf 1532077) (lf 101553310987325458780586000) (lf 811091) (lf 125355600674856))) (node (node (lf 1122313) (lf 33538661720085) (lf 16846119067) (lf 3195139)) (node (lf 117110136316053) (lf 12953575601) (lf 15504023779) (lf 3350935)) (node (lf 55528357437477) (lf 6241787981) (lf 13429788193594314162220) (lf 123154966773776)) (node (lf 11611185293) (lf 1728595) (lf 9224480056518695862450) (lf 117660629778496))) (node (node (lf 110510650499207) (lf 16711688373) (lf 139103053766869) (lf 3178773)) (node (lf 84023517438318590189256710) (lf 125908377215173) (lf 9003056068993060733092) (lf 3342667)) (node (lf 3154452519) (lf 5436465223) (lf 7584210991) (lf 131951596797976)) (node (lf 11745419407) (lf 46734747664404) (lf 2056315) (lf 123159530176596)))) (node (node (node (node (lf 9798992004) (lf 138553766936676) (lf 9798992004) (lf 9798992004)) (lf 91882494582086001678942224) (lf 15101255881) (lf 141304224522429)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 6376054815) (lf 3293473)) (node (lf 52229017165847) (lf 127007486173319) (lf 132506789404901) (lf 3162467)) (node (lf 22542538801160) (lf 62127843434569) (lf 62129655382064) (lf 116558836432926))) (node (node (lf 1006706695) (lf 8855234388183685070992) (lf 1008923978503880856) (lf 141304224751809)) (node (lf 1220629) (lf 864795044787683500) (lf 53332622934048) (lf 3309867)) (node (lf 53330676293649) (lf 14027399365) (lf 9150666052578913616040) (lf 3252619)) (node (lf 3288703013) (lf 123709085573321) (lf 2023669) (lf 105565196386356))) (node (node (lf 13745036271621) (lf 32988905898004) (lf 68725987057755) (lf 3285391)) (node (lf 47830433718291) (lf 55530505183301) (lf 55531981545509) (lf 3293509)) (node (lf 55528894341157) (lf 5167947789) (lf 132507057823917) (lf 138548129792016)) (node (lf 15906218125) (lf 6107619411) (lf 16980549861) (lf 131954281152576))) (node (node (lf 1207006484530044932) (lf 12953395353) (lf 1008927827197329612) (lf 3326229)) (node (lf 1253401) (lf 954875284611965060) (lf 61029808365639) (lf 3162451)) (node (lf 6912548903) (lf 7449731143) (lf 13503521126143398363182) (lf 1376296)) (node (lf 8781505959783715618958) (lf 1761367) (lf 1007707) (lf 136353669906516)))) (node (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 14430052505) (lf 9445872513900345000124)) (node (lf 7674638256168252833928) (lf 68723839311925) (lf 123710025162959) (lf 3227941)) (node (lf 8191075032088930599054) (lf 1646665) (lf 136905372803303) (lf 3342691)) (node (lf 11879653543) (lf 62127843418185) (lf 9445818464107210014896) (lf 136350046027806))) (node (node (lf 1543626759) (lf 3557187603) (lf 6376104027) (lf 141303956250849)) (node (lf 29138736029701) (lf 105015844126878) (lf 15101321377) (lf 3244337)) (node (lf 106113677910169) (lf 745551) (lf 62129722662957) (lf 1179664)) (node (lf 3020201997) (lf 132505178595473) (lf 2056439) (lf 123157382692916))) (node (node (lf 40134925950981) (lf 9002857884217955877012) (lf 68725987057741) (lf 3350935)) (node (lf 47830433718279) (lf 55531042086981) (lf 55531914428452) (lf 3260743)) (node (lf 10773348927599370608644) (lf 14027432133) (lf 139104127590573) (lf 98966247473176)) (node (lf 3288719375) (lf 14698586323) (lf 16443547829) (lf 117661166649416))) (node (node (lf 96217938927759) (lf 105565197238424) (lf 53332690034719) (lf 3293463)) (node (lf 18143619751945) (lf 56630687899719) (lf 60480052543526) (lf 3342675)) (node (lf 6912532487) (lf 7449731087) (lf 131407143362735) (lf 1736788)) (node (lf 62125695688745) (lf 51682885648454) (lf 16846119099) (lf 126458199326806)))) (node (node (node (lf 4630683653) (lf 106114751766697) (lf 15101239449) (lf 8255299679)) (node (lf 1812127763) (lf 11658900736126696767532) (lf 122609976598687) (lf 3227943)) (node (lf 1318945) (lf 43985364631620) (lf 136905372803301) (lf 3342701)) (node (lf 483373) (lf 62128917192777) (lf 9445818463007429755056) (lf 109962437656616))) (node (node (lf 2582715319200744800263) (lf 12550840499) (lf 6376087635) (lf 1157563658807279808)) (node (lf 10182836929063844724740) (lf 4362567712) (lf 9445746397716005126304) (lf 3178813)) (node (lf 123708011454617) (lf 1794255) (lf 68726792429645) (lf 105562780467216)) (node (lf 11879686309) (lf 123709085524113) (lf 2056371) (lf 136351522422836))) (node (node (lf 40134926082057) (lf 3355754518) (lf 12839492374438441861196) (lf 3260685)) (node (lf 2080563207) (lf 11953940561512800755716) (lf 130307497435301) (lf 3195211)) (node (lf 125906229436549) (lf 13758931085) (lf 1135037413527748780) (lf 117657945423896)) (node (lf 495422350444249102) (lf 1744981) (lf 2039929) (lf 131954818023496))) (node (node (lf 44532435656713) (lf 1531963) (lf 6510338127) (lf 3244315)) (node (lf 17593863929864) (lf 56630687883271) (lf 127008828350631) (lf 3293533)) (node (lf 95668787273862) (lf 14966972615) (lf 1974385) (lf 1884262)) (node (lf 26941055115281) (lf 14430134471) (lf 68727731888189) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda40cc2f707ed 0x189240dc2fd08f2 0xf241fc481d8bd2 0x180c2d183e2903f) (w 0x208e2d186249043 0x16c630e85b10c31 0x8cc30cc0bb0495 0x209617b83fc8c3b)) (q (w 0x2072413c0bb01f1 0x16cc27548298906 0x59c12d44e589ca 0x1a4c35581550346) (w 0x190c32486450c96 0x36407c44eb800e 0x20b62b186229057 0x1894417c5a504b9))) (q (q (w 0x20ce2d583f89063 0x38c41ac23304b9 0x20e61e483e4906f 0xfe241dc5e90c0d) (w 0x20f61e480e3091e 0x1fa2350c7290d41 0x20fe3f687f10a96 0x201c3e9813d0f31)) (q (w 0x9a4132879c9083 0xac415981aa9087 0x1d6c210875c8563 0x10b421587d8908b) (w 0x201421487e0908f 0x109c3b04847908e 0x211e42387690eb6 0x21263d884230f65)))) (q (q (q (w 0x1e42425c7330dbd 0x1aa209bc13f026e 0x169c26b484d8e66 0x21461858508909f) (w 0x1882429c5e90c41 0x215e1fb88558b46 0x210c3aa82630eb1 0x216e1e483e690b3)) (q (w 0x199242ec5e90c45 0x1ccc33e464f8c9e 0x19f613a876e8ccb 0x1efa10fc21f0355) (w 0x1dba42fc7b1085a 0x218e3b9886184de 0x4c432c2330499 0x76c12d4867802a))) (q (q (w 0x21a62d2862283b7 0x19da435c54b0b61 0x16fc30a46538ca6 0x9bc3cd45b58b6a) (w 0x1eca33bc8430f5e 0x1b923d9c5d30ba2 0x68c19c86af0e16 0x1f842e687b09087)) (q (w 0x21be062800e90db 0xdde1b8837710ad 0x215e3af847b0961 0x174c438c2a90c2d) (w 0x68c32b86b090e7 0x21d62d484d68d63 0x19ca43bc5f50355 0x158c31446738e5e))))) (q (q (q (q (w 0x19e632b867890f3 0x189243dc5310b61 0x1694312487d8bde 0x11262f9844890ff) (w 0x68a440c5ab07cd 0x158431446af8d5e 0x221641183f89107 0x221e18683090fad)) (q (w 0x99c0bf81a90485 0x324437488984e2 0x222e119824a90df 0x1282446c5e90c09) (w 0x46c08a837f0886 0x128617384e68887 0x171a447c3d70681 0x11ec1fb45f78bee))) (q (q (w 0x224e0d485f89123 0x225619c884b0e45 0x21fc12d48978ade 0xb0244dc47b1133) (w 0x17439a489d824e 0x22863978648913f 0x138427381c90ab9 0x229615681aa9147)) (q (w 0xfb2014c02902c1 0xa9c45248a78896 0x1c45086e0854f 0x840c748a18672) (w 0x22a61198248914b 0x1382455c72f0dc1 0x155427148ad8aaa 0x22c62d4825a915f)))) (q (q (q (w 0xad2459c23304b5 0xad608d8117050e 0x134a32ac6570ca9 0x22d61f186578b4e) (w 0x63245bc56f0c45 0xf241fb48b98296 0x22f62f486029177 0x136245fc5a707cd)) (q (w 0xb443e148c18296 0xe7c25948c38f96 0x231e10382c0918b 0x23260f0819702fd) (w 0x5fc13588b30f69 0x81c0c848cb82ca 0xe7c19248cd80be 0x1fe4468c05f119f))) (q (q (w 0x7840bd859d0f46 0xc4c3eb837b1196 0x11417887e50842 0xc92465c4fd0a02) (w 0x3641fe48d380be 0xbc446bc47b11ab 0x236e1cf84b091b3 0x1dda465c8d91195)) (q (w 0x1d4446588dd8816 0x14cc2cb87bc9197 0xb441f148df8a62 0x65c46f88bc91c3) (w 0x115428084fd04d6 0x237e2988602832f 0x172c0ca88e389c6 0x13fc27e87b90bd2)))))) (q (q (q (q (q (w 0x22ca0cbc19708aa 0x9ac0cb88e582ca 0x239e14b8606832f 0x192c355c6ab0345) (w 0x1a474c0070c92 0x238a324c64b0c92 0x172c270464b8b96 0x23b62d583e491d7)) (q (w 0x23ac3fa48ef88aa 0x1fd2478c5310a66 0x9340a1814b0c96 0x13fc27e830b11de) (w 0x23be22a85e91072 0x932479c2d107d1 0x78416448ed91da 0x17c3ba48f583ca))) (q (q (w 0x2ec22a88ec91ef 0x3fa47cc8cb0ea2 0x23d408f88fb80be 0x192c3ed87cb02fe) (w 0x23bc47c81430296 0x114303828d052e 0x65c22a84ff09fa 0x17a446587510176)) (q (w 0x23be46581970ede 0x3c2fc84470159 0x94412a815f0b8e 0x20a43c440ad8352) (w 0x171c2fc8447023a 0x9dc0b0800b1112 0x6a40f381e5015a 0x172c2fd817f034a)))) (q (q (q (w 0x16741ac855e815b 0x2334405411d8b2e 0xc8a12ac7a70f96 0x78408e444785a2) (w 0x99c0bf8255034a 0x180a12ac1650f72 0x4743d5855f8a66 0x17a40bf81a503c2)) (q (w 0x17c19147898bf6 0x95416887891113 0x138a12ac4550bf6 0x17a43018531015a) (w 0x10042018455015b 0x128c2ed842f07fe 0x95418b83df09fe 0x1d44465819711de))) (q (q (w 0xbc402284fd0a02 0x11417882550b96 0x232c0cb850109fa 0x224212ac8ef0ea2) (w 0x21b418587b50792 0x1e2617885df0b9a 0xcac44d88f10ff1 0x1ed61ef84a3085e)) (q (w 0xc2c3ed85330fbd 0x47427f81650f6a 0x9540bf81a503c2 0x17ec02288cb032e) (w 0x231a08ec4fd0a02 0x1f0c3ef87b5825a 0x17a408e860290db 0x138208ec8cb08aa))))) (q (q (q (q (w 0x128c217832b11be 0xcae2f4845507be 0x100420183ff0159 0x9543c4811d0656) (w 0x232c22a819711de 0x13fc27e80450bb6 0x4761ab82ee815b 0x5820cbc3d90bed)) (q (w 0xb443dc4255805a 0x1ac4396432b8f62 0x1e262d5825a8bef 0x1c39187330c8d) (w 0x35423f88cb8ade 0x2e413086250c46 0x74c3c483e50166 0x1140b284ed02fe))) (q (q (w 0x15fc3a884550bd2 0x128c2fd82b90c7e 0x139c195463f815a 0x96c2d583e30596) (w 0x239c31f826b032a 0x13fc27e81650bc2 0x2b422a830b0bd2 0x18fe1a686028bc3)) (q (w 0xfa23c4c8f70edd 0x5ec0d548ef815e 0x14cc31c87bc91e3 0x219247cc7b90f5e) (w 0x23e430148fd8176 0x11541f448f988aa 0x23e62f488f90176 0xb4431c855f0fbd)))) (q (q (q (w 0x17a422a88f91186 0xc2c3be8751015a 0x50c476455f8bc2 0x192e2f480bb0c96) (w 0x9c43de88d10f35 0x192c3d887af0c72 0x13fc27e82f10abe 0x115418580ad0ea2)) (q (w 0xd74177455f8bc2 0x17e40d4817e8c97 0xf6c120833d0b8e 0x138c016800f05de) (w 0xf6e2e5804511d6 0x17e62f4845511bd 0x17e4271815b07b5 0x13fc27e85db0abe))) (q (q (w 0x172c2fd830b07be 0x2ec2d2824a87b7 0x180a2afc8e7052e 0x180a2fcc3e50b46) (w 0x168426948e78b4a 0x23e631c877291db 0x1df2370c6e10671 0xb4418f48ff8a66)) (q (w 0x1e043ba839f1203 0x178447c82f10efa 0x2b61ed80ad0616 0xf8c1edc5a30c0d) (w 0x23e601682ee8bc3 0x12c245cc2071171 0x2ec07f4903825a 0x2336466876e920b))))))) (q (q (q (q (q (q (w 0x12ca483c0bb0499 0x3444134909825a 0x9ac47287709217 0x243e0968772921b) (w 0x90a488c0bb0ee1 0x23343b940a98152 0x2336486875102ca 0x244e02f805b0e75)) (q (w 0x46c09c891581fe 0x23444858786922f 0x1db2485c0bb122e 0x242c08f81250236) (w 0x5fc0f381e50ee2 0x2334200840304ce 0x24343a8804505e2 0x242e2ab84e2919b))) (q (q (w 0x2336466830b0ee9 0x96a48bc0d104c1 0xd042f985c70462 0x178c3c085970aa2) (w 0xc3428081650bb6 0x1140bf81e10b92 0x13f427f890d119a 0x114c1f144fd87fe)) (q (w 0x1914321800689ff 0x1e12321c0d50a03 0x20e2056c0ad09fa 0x224227ec4550176) (w 0x2b43bc83c905e2 0x191606a80fc815b 0x3fa466c47b095d 0x1140bf490d816e)))) (q (q (q (w 0x236646c87509233 0x1de2056c0ad0eed 0x2b646c80ad0816 0xd0246cc23304bd) (w 0xfea48dc46d08ce 0x17c07e491d8b56 0x19ee398867a923f 0x1822490c47b0f45)) (q (w 0x248e29886098bd2 0x1dc2492c2070f01 0x2b6056892784da 0x2b2494c25509c1) (w 0x1aa40d140ad91ca 0x17dc2b746a98e66 0x24b622a87769257 0xa2e14582890b8d))) (q (q (w 0x24be29d829b0c09 0x212e19c884b0e05 0x138a145c28b0215 0xd74271493191f2) (w 0x24d624786249267 0x93449bc5a909a9 0x24ee02f81909273 0x24f61868309085d)) (q (w 0x24fe17b848f07f9 0x18824a0c0770129 0x213434e49438ac6 0x131c284484d8346) (w 0xada4a2c5db0a22 0x12dc20242b783d6 0x251e2d08602896f 0x1643a0494989a6))))) (q (q (q (q (w 0x130c27b494b80be 0x253e1c0857a929b 0x25462b4856b1085 0x13ea4a9c5a709f1) (w 0x158c27a495582de 0x25662b1858a92af 0xf9a4adc5a109e9 0x257618b83c90656)) (q (w 0x14324afc5330c09 0xe8c193496185e2 0x7ba4b2c05d12c7 0x254c1fd41ef80ee) (w 0x259e2a5861492a7 0x1a4b4c50d0a59 0x177428446558caa 0xc9a4b5c4c70a1e))) (q (q (w 0xbdc1fd496d80ba 0x25c603a809492df 0x1d3610382050e99 0xbdc4b9c4c309f1) (w 0x25de2f3861a92eb 0x7242d849798a62 0x25f61d1873492f7 0x25fe15582a50355)) (q (w 0x1b2a4c0c4c70a05 0x22ae16f83391156 0x185a4c1c5bb09d1 0xb44407498590ee) (w 0xa2405449878fc6 0xa262e788ae8153 0x242a250c5d50941 0x34c49f48af8b9e)))) (q (q (q (w 0xdde245837681a7 0x1a328c651000d 0x193400346478c8e 0x193635381a2800f) (w 0xce20d1c6ad0345 0x1b7c19c46a78dba 0x1b7637183388d5b 0xce236fc6e50671)) (q (w 0x1bd41e943398dce 0x1b9637883d28dc7 0xf4a373c6f307a5 0x1bbc1e946f18dee) (w 0x1bbe38984c487a7 0x1312379c7170989 0x1c5426246f58e22 0x131638784c48def))) (q (q (w 0x1932387c7310e41 0x1cc4353464d8e62 0xf4e39883d28d4f 0x1a52262c7310989) (w 0x1ccc38d46958e66 0x191e39986468e23 0x1bd2356c7330d59 0x1cbc33446f58e66)) (q (w 0x1a5e39786968cd3 0x1b2a34fc72f0d3d 0x1cbc36a46cb8e5e 0x1b9639786e48dab) (w 0x1c9a377c72f0ddd 0x1ca436647138e52 0x197e394865e8d9b 0x1b5a35cc7290d71)))))) (q (q (q (q (q (w 0x1ca400346d78e52 0x68e39481a2800f 0x19b236ec7290db9 0x1c2c341466d8e16) (w 0x1a3e385868e8d07 0x1b62367c70b0d9d 0x1c2c37646d98e16 0x1bfe38586fe8ddb)) (q (w 0x1942384c70b0e11 0x1c2c36f46518e16 0x1b8e38586e28dbf 0x1a1234dc6c70d35) (w 0x1b1c35246858d8e 0x19be363866e8d4b 0x1a42362c6c70d89 0x1b1c35e46918d8e))) (q (q (w 0x1b1e0a589388d7b 0x1c2e0a588750491 0x97238ac9370491 0x73430b471781c6) (w 0xd34421471b8ab6 0x1c8626a84d70366 0x1c9e3de85630f75 0x184a394c20b0581)) (q (w 0xe8c2c7471b8e36 0x1cc60a582488e5f 0x188a399c2cb07d9 0x179c286890b8ac2) (w 0x8c412e49378b76 0x24fe36482dc9273 0x135426986a7029a 0x251e4a384d49313)))) (q (q (q (w 0x262e1e683cb1141 0x1dca4c6c39f064d 0xb444c6498f8552 0x26463bb87750f12) (w 0x10124c9c39b0965 0x2204125499588e2 0x185c0e18876932f 0x8640d548778b62)) (q (w 0x33432449998446 0x16a411c87209337 0x158c0b784f6933b 0xc2c297499f8986) (w 0x11d443e49a18a1a 0xe441cd83389347 0x27e04f8104934b 0x18a24d3c5350b11))) (q (q (w 0x9824d4c4a90b0a 0x1ac24d5c0fb0312 0x16144d286230be2 0x11dc25749ad9346) (w 0x26be06688a088ef 0x185a4d8c0d11061 0x268428249b38bce 0x5940c284d50982)) (q (w 0x8e447449a18306 0x63c12d814d136b 0x15842c189a0936f 0x26e62ee89a18afe) (w 0x26ee3f4816f0fd6 0x16a44db818b09a9 0x98412d80d5019a 0x7dc3f485831376))))) (q (q (q (q (w 0x1afc15049b78402 0x4e43a442a18c9a 0x1c33a49bb8f26 0x26fe078825c937b) (w 0x24e412b49c187ca 0x15224e1c0af01e2 0xf8a4e2c6df0e3a 0x35432a49c79316)) (q (w 0x3fc07e80b90166 0x33405980f89393 0x14c02486549397 0x273e4e589c9139b) (w 0x12c4229847f0671 0x268c4e789a50966 0x14d42b2833893a3 0x9724e9c58f0b1a))) (q (q (w 0x1ac432a8239019a 0x5340a3816d02ce 0x9724eac1930322 0x276606689d78476) (w 0x27364ec89cd13a9 0x12ba4eac44d07c5 0x21ea4edc44d08ea 0x113423b49dd8896)) (q (w 0x18541b0855a88ef 0x88c10c85f510ee 0xd862d5825c8447 0x64a4efc98b07cd) (w 0x114c4c949e1808e 0x278e074800e9327 0x27344d189a513a5 0x1c33549d38efa)))) (q (q (q (w 0x13540a682dc93cb 0x1be423049e789a6 0x27ae21b89e98d4e 0x3a4f6c4710c49) (w 0x120c31449ef8192 0x255e261895693e3 0xc9c0c984d10b1d 0x18824f9c05f073e)) (q (w 0x169412d497992f2 0x18a431289a113eb 0x9740c2899c9343 0x11fc20280cb04c2) (w 0x114c421499d88e2 0x189425685650be2 0x1dfa4fbc9a30c52 0x7dc4ce89f98616))) (q (q (w 0x1dfa4fdc9a3133e 0x26a44fb89fb0bba 0x27f64cf820103ee 0x9844ffc16d0ca9) (w 0xb6c07883391403 0x11fc1f183e505ae 0x27644d189f7094e 0x7dc4fe89a9078e)) (q (w 0xb4419349fd8402 0x27f44c84a0380be 0x5b412f49918306 0x2e40b689b493fb) (w 0x27644d5826104ba 0x26464c8877c9357 0x1622033c06712e1 0xb6c4c549718a62)))))))) (q (q (q (q (q (q (q (w 0x3541f283e905ae 0x274c4c88778936b 0x27443bb49918eee 0x23443ba49919322) (w 0x268c4ce89fb05e2 0x17740fb89a9095a 0x266a4fdc99f0efe 0x281612f899b81aa)) (q (w 0x17744fd84a71341 0x1de41ea899f0efe 0x26864c889d30efa 0x12cc16580af114d) (w 0x17c1cf832701fe 0x26744fc8774914f 0x12cc21b81f7133e 0x10243ed49f98962))) (q (q (w 0x27e61ea88a713f2 0x16242b184090fb9 0x16dc2ee861b0a62 0x229c259844b13f2) (w 0x7dc4d685d307aa 0x158c2c449f98402 0x274c4fc877893f7 0x9724d0c9a11322)) (q (w 0x10243e149f981a2 0x1f1c48783d5114e 0x174c4c889a10552 0x26d24c8c9d3040e) (w 0x26ac253847f01e2 0x26a410081f713ee 0x180c2c186229343 0x268440784550bd2)))) (q (q (q (w 0x1fc44db885c9343 0x26dc2c449a19342 0x1fc43f48533135a 0x8040fb89a113a2) (w 0x257e2f4895e9343 0x19344d4c6bf0539 0x26924dac2831357 0x12cc2f582830d62)) (q (w 0x251a4dbc60b0c06 0x19224a3c53308aa 0x96a4e8c0b90166 0x26444d049d3830a) (w 0xa0c35389a89343 0x180c1c8839b0bd6 0x14cc0a3858f0c16 0x1df44a3c455128e))) (q (q (w 0x26443c282b9048a 0x17ac4c449a99342 0x129440e49898b42 0xe441cd89890c06) (w 0x262629989f30b1e 0x26444d487f10fd2 0x251c3e549a99342 0xb044a349f3825a)) (q (w 0x9143c289f30efa 0x27ce09682c0928f 0x26844d489470f8a 0x26d430149479322) (w 0x129c40e49a18c16 0x80429989a11353 0x1e14122820703ee 0x96c4dc877e936b))))) (q (q (q (q (w 0x1abc4f382390986 0xdcc35386df0d92 0x115c1ef84b10b12 0x80429989b7089e) (w 0x7dc4d649b783ee 0x26d445389b70402 0x1df43c283d50bb2 0x181a453c9471322)) (q (w 0x26243be49ad8bda 0x251c1ef88a70f0a 0x22f2453c7791322 0x76431149478a66) (w 0x26460ec86289313 0x18542cd85e71215 0xaa44dac3c11217 0x1e0448787370c66))) (q (q (w 0x174c29881f10256 0x63c01c8500936f 0x2e405984d101fa 0xea41f283e300b2) (w 0x1c7435386ed0796 0xd241b485470e32 0x1e124dcc4b3095e 0xc5c0d989b9136e)) (q (w 0x16942d189c0936f 0x188c2b0859a9383 0xb2415889c10aa6 0x1db431982a90782) (w 0x4ac3c0890f0e6e 0x63a4e0c11f024a 0x27de02480fd0072 0x276c4e7c9cf0671)))) (q (q (q (w 0x1ab43744a0786d2 0x12ba505c3a91413 0x7c44e084b3140e 0x229c4db88b505ae) (w 0x1c4435a49b78f0a 0xd24388c2110a8e 0x12a44c889c18366 0x1dd41688a03116a)) (q (w 0x151a503c12b025a 0xd24506c6a70e32 0xf2c4704a0f8366 0xda40d98a0f1372) (w 0x1dd24dcc4b3095e 0x281c4dc88b505a2 0x63a4dbc8a7136e 0x18cc4da49b980a6))) (q (q (w 0x174c09587810e6e 0xac416449b58552 0x18cc508c553140f 0xaa44da87810eda) (w 0x26d64878125023e 0xbc41924a138f0a 0x18944c484a9133a 0x154c30a85b70bce)) (q (w 0x18cc16482b11346 0x1e243c0876d07aa 0x60c15487770eea 0x174c092811f03e2) (w 0x6cc506499d921e 0x285e0a1818e942b 0x28660ea89f51311 0x63c261803d060d)))))) (q (q (q (q (q (w 0x8440cf81af0e42 0x1ab435a86d31432 0xb3c50dc36d08ea 0x28762548327064a) (w 0x130c50fc56f0c41 0x6bc3908a218b42 0x1ad43918211033e 0x1934359419f8d5a)) (q (w 0x1362512c2111447 0x268c0cf4a27803e 0x28742568395071a 0x26743f1805f1432) (w 0x229c096812b1426 0x274a0cfc9b703e2 0x267626984d90b52 0x270450589d3868a))) (q (q (w 0x11d4509c2b91432 0x151a50ec31706d2 0x8e412d4a298366 0xb7432a86d09457) (w 0x5344504a2d803e 0x3545068a2d09b2 0x3fc07e84750132 0x164517c1ff073a)) (q (w 0x12cc2578369143a 0x3bc13e4a1d862e 0x62412f4a318306 0x7c07f4a3381fa) (w 0x229c50e8a30946b 0x222250ec19f136e 0xce450d865505aa 0x3fc07e809901aa)))) (q (q (q (w 0x11d41b48a0b00be 0x286c1ca8a129437 0x284e23a82b906d2 0x284c02c83a1145d) (w 0x284e25784b306d2 0x274e5058a0f13a5 0x3544ce82d51141 0x3fc07e8a0f0132)) (q (w 0x229c4e9805f072a 0x1f0a4cec47506d2 0x284c4ce82050742 0x12bc4db88a7143a) (w 0x13e20cfc19f0966 0x1af419c499d8b52 0x26240d8853f0422 0x20ec23a847f0c06))) (q (q (w 0x75413046bd8bd2 0x4b409586bc936f 0x282e148884293a7 0x11d42598369139d) (w 0x283e2f486030a7e 0x6c42f489891415 0x15bc26185ac9417 0x1cac42186230472)) (q (w 0x26436e86e70dbe 0x1af402c80ff01fa 0x6c429f8a0f1416 0x20ec23a86031312) (w 0x12cc1b488a70bd2 0x282e0d8860a8d7b 0x283e29f82d71169 0x2522509c2911359))))) (q (q (q (q (w 0x30a4a4c53f068a 0x274c35e49e593ca 0x67c40e819f114e 0x1af601d84f8833f) (w 0x274e0ec81d51299 0x286e02980b901fd 0x262a50ec4c309a9 0x28be1f283e905ae)) (q (w 0xdb451bc37309e9 0x28d60298a349473 0x3fc07e80990ca9 0x1e1251dc18b029a) (w 0xe435e4a3d8552 0x1ade32486b68d7b 0x62c2d489c109a9 0x28fe07e8a33136e))) (q (q (w 0x134a520c3491451 0x5345134a438986 0x140451d89b8944f 0x95a4dcc7190e3e) (w 0x29163e985d3054e 0x291e1a5835109b1 0x192437e80b308c1 0x1c42524c6e10dba)) (q (w 0x33432347118366 0x3f435a8a4b81aa 0x6bc0c5814d0422 0x28d44d78a32949b) (w 0x285426a84d90b52 0x1ba4d7c9f7148e 0x196c039808706a6 0x33432385010cc2)))) (q (q (q (w 0x53452680fd01aa 0x11fc4d781af0316 0x129c25284370906 0x292c0c282608cb7) (w 0x6bc0a682110d6a 0xb7418383248d6b 0x13542d0862485bb 0x4ac35a8a470e22)) (q (w 0xdac2b746b59432 0x28d432486210e4a 0x13644fb80cd0b42 0x293451f8a1d09aa) (w 0x134a388ca191382 0x290451089e707c2 0x28ec4dc86d10e5a 0x26ba4dcc347030a))) (q (q (w 0x35406689b91346 0xe841c980fd01fe 0x1ad4258871100b2 0x67c4538a190cb6) (w 0x1ad650885b08cb7 0x1c4612b85bf0c2d 0x28c24d7c5d30552 0x1c8c45b49b98572)) (q (w 0x135450e85a10d5a 0x26e432d49c1948e 0x26e6358871e8cb7 0xb724f3c5f10c49) (w 0x1b8436886db089a 0x134a16ec6490caa 0x174c38849f786a2 0x28462ec87f08e23))))))) (q (q (q (q (q (q (w 0x1af2510c30b0a05 0xf541f64a318986 0x12941c98a1e9467 0x1ae40378211010e) (w 0x199c335870f0cbe 0x279406180371462 0x26a407e80ff0132 0x11540d7818b029a)) (q (w 0x197e2f4898908ae 0x11fc258836b0c41 0x15040d886048cd7 0x63c0b788b68e1f) (w 0x1acc391821100b2 0x26a433586a70d5a 0x113c22b82450cbe 0x197e2f4870f1312))) (q (q (w 0x30c387c6a70ccd 0x53407e80ff0132 0x180415f40c38316 0x4b433580c31382) (w 0x115c22a82450cbe 0x30e2f48989089e 0x13362fe84cd0b59 0x279232fc8ed0c09)) (q (w 0x30c32d49a98132 0x30e3be88a7033e 0x63a0cfc0490c89 0x28c1f2465b803a) (w 0x6cc50540a38166 0x53402981929383 0x287e06182c09417 0x3f407f80391351)))) (q (q (q (w 0x174c50849a98322 0x1dd420487769423 0x26a451fc05f146b 0x19aa4d4c2451416) (w 0x26ce31986e11366 0x1e024d4c0c31351 0x192451e87851366 0x26ce50d89cb033e)) (q (w 0x1dcc4d985d30f09 0x26a422a8453089a 0x26ce22588a7143e 0x276416e836f0c51) (w 0xc9c1a584a702de 0x64451a8325007a 0x282c06184ab147e 0x1ad216ec0c31366))) (q (q (w 0x1d043c68633045a 0x189235ac7e30fbe 0x287e30b89cb8bce 0x28f43c287810c66) (w 0x115448787850ba6 0x112c4d984a705ba 0x50c26c42dd914e 0x2cc32486ea9367)) (q (w 0x12402c8a2f0752 0xd141a488b4946b 0xea40398084947f 0x1bac068816700de) (w 0xe4324865d0cc6 0x64c0c880a3028e 0xda451a8a1b01fa 0x286c25984af147e))))) (q (q (q (q (w 0x26a416e80c3114e 0xf8c01c898a80df 0x28fc1c680fd0322 0xb4407f80b9064e) (w 0x30c4d4806f00be 0x12a4312406f85ba 0x17a430184d1064e 0x166a051c05f0326)) (q (w 0xf4450465d844e 0xf2c1e68a3f071a 0x6441f18a030646 0x1892375c2d100be) (w 0xf942d189a988fe 0x282c02480f7145e 0xfa42d589be946b 0x268426883e31497))) (q (q (w 0x64c0a3819102ce 0x17c431149a1946a 0x19762b0865c946b 0x1dd2526c90f00dd) (w 0x8b44da4a4f8812 0x1e143c087750e6e 0xa3441d8a3c936b 0x9144d08776947b)) (q (w 0x4ac52789b5025a 0x15c418683889343 0x26d624f8079076e 0xa8c528c1050509) (w 0x19fc35582590bce 0x192407d86150d7e 0x268c4e185530a02 0x18cc16482b113b2)))) (q (q (q (w 0x47c122822d0f0a 0x4ac39b8125025a 0x1db40b681670f02 0x28c0a181471422) (w 0x17c37581930322 0x29345058a3d1342 0x229c16e806f024a 0xd24410406f8186)) (q (w 0x1c742a240a3868a 0xb760de80c38dbe 0x1df2375c3490185 0xa4415f406f80de) (w 0x7cc0fe86ae914f 0x1be03787789343 0x282e02f84a5064d 0x7f4421853f0c05))) (q (q (w 0x11fc23a82c103e6 0x210a508ca130bd2 0xf2c1f14a3d93ce 0x189e2f88626949b) (w 0x63a529c4c309ad 0x17cc1a04a5582de 0x8b409c82c894af 0x296e2fa861494b3)) (q (w 0x1b7a52ec369095d 0x189452fc47f08ea 0x64415f82911342 0x2842530c5e9059e) (w 0x2984505c6251416 0x22da530c5e91423 0x207452f847f0e56 0x59c50585e9059e)))))) (q (q (q (q (q (w 0x284245bc5e914c2 0x22de2f488b702de 0x27340cf8a3b031d 0x282e0f982c0939b) (w 0x284623f84750dc1 0x240c1c689a30dc1 0xb54167899b1422 0x273419c490384c2)) (q (w 0x28ee1ca8326939b 0x11fc23a89cd1206 0x266c07e49039132 0x1b841c684b0939b) (w 0xb3c4e68a111346 0xc1c44449cd85aa 0x28ec23f8a110daa 0x240c0b689cd02de))) (q (q (w 0x6ac13f82a0939b 0x167c2ce85530ae6 0xafc16081b103e2 0x145c4e684b10716) (w 0x282c481816f0fd6 0x1fa445b87f10c56 0x1bc122840b0faa 0x102c3e248b78afe)) (q (w 0x22de47b806f116e 0x12ca481c3cb13a9 0x273a4e6c453072a 0x268c193838d072a) (w 0x1df43ba89cf85a2 0x12ba45bc8f7116e 0x273c3f649d58896 0x231c037880b0816)))) (q (q (q (w 0x1f14461898c939f 0x23dc20589cf0f9e 0x21b645b806f10da 0x6aa45bc39d0965) (w 0x1dfa47bc2250436 0xbc420249cf82de 0x1422530c0cb1477 0x1e02531c4050b82)) (q (w 0x99c4364a65873e 0x3ac3b6486d80de 0x99c48749ef93de 0x1e12436c86d00de) (w 0x231c3c04a67903a 0x140c0f4817e94d3 0x5bc48b4a6b8a12 0x29be10282c094db))) (q (q (w 0x21b2538c5e91059 0x162a037c06f082a 0x21b626a894d030a 0x95a037c06f0ef1) (w 0x158c4364a7387d6 0x1b6c183486d8986 0xc7c1b684b094eb 0x274c1604a77871a)) (q (w 0x29e621f85ac93a7 0xc0a51cca390961 0x1b3c38e4a7b807a 0x12ca53ec54505be) (w 0x5d412d4a5d94ba 0x2a060bb825e94ff 0x1abc35586511336 0xdac1b384f49507))))) (q (q (q (q (w 0x3a51cca39150b 0x1204258406980d2 0xb6c05c83e88903 0x2a2614b8604950f) (w 0x2a2e32687190a89 0x2a3609583a10961 0x1c2547c0e502f1 0x8e04980950046)) (q (w 0x184a548c56310a5 0x152c3094a938c62 0x2a5e29884d2952b 0x58a54cc0e3103d) (w 0xb7a26ec02d09ba 0x210a54dc5010d92 0x18941b785670be2 0x138a54ec3f70c52))) (q (q (w 0x265254fc54f02ba 0x2b42824995878e 0x131c27140ad8a06 0x1c3e1c6870e9543) (w 0x2a8e28884c711d5 0x176c28884c70159 0x2a9e2b28620954b 0x1952554c1b91419)) (q (w 0xde2555c0cf01ae 0x1594179837786ee 0x2ab602d896286f3 0xb0a557c4690b61) (w 0xf92558c2991382 0xfea559c437087e 0x131c2e34ab581b2 0x4b407c45c78b96)))) (q (q (q (w 0x2ae614682be956f 0x2aee31883c3097d 0xc7a55ec07d0235 0x137c1f64abf8716) (w 0x2af624d8abc89bf 0x12ba560c23313f1 0x3ac2024ac3824e 0x2b162a584e281d7)) (q (w 0x226a563c25309c5 0x36407e489b82de 0x2b2e23d881c9593 0x2a520ccc19904ad) (w 0x48c15f4a958b9e 0x296e2a58a5a959b 0x21c2567c4950891 0x173c4b348718c6a))) (q (q (w 0x2b4606c883492cf 0x2b4e10583a30b19 0x163256ac1cd0ab9 0x15d42cb4ad7840e) (w 0x2b6e23e84ae95b3 0x21aa56ec5310b1d 0xa5c15f4adf8c62 0x2b8e419825e95c3)) (q (w 0x952109c213043d 0x16ec27188eb038a 0x18ac2a5886b0c26 0x2d405e8654843f) (w 0x2b9622a85e084ab 0x2b3e23283d9159d 0x2212143c2870215 0xf844454ae781b2))))))))) (q (q (q (q (q (q (q (q (w 0x9240dc860a95d3 0xf41fd460b8536 0xc12575c0e504be 0x11ec4424aed86ce) (w 0x2bc6247888495df 0x1c92579c53109a9 0x21541fc4af58daa 0x2bde02c80fe90ab)) (q (w 0x22ba57cc47b07f1 0x131c5104afb82ba 0x2bf61a6831e9443 0x188257fc6dd0dcd) (w 0x1012580c5e908f6 0xe041894b038196 0x175417383ec8703 0x4960928ada960b))) (q (q (w 0x156a43dc28d10f5 0x12b21b1c363039e 0x17bc2d64adb88f6 0x2c261a38460960f) (w 0x19ac1b385a31121 0xd441a3858e9617 0x2c3e14689dc961b 0x165c2cf837d0af9)) (q (w 0x29062c38a409623 0x296a056c5db0159 0x176c2e34a5b8b9e 0x21c62e988708b8f) (w 0x27ba507c459141d 0x172c10f40a5814a 0x24de2db8936843f 0x142a1bcc48b06f1)))) (q (q (q (w 0x28fa283c5070b72 0x147c10f450b868e 0x25261a38948843f 0xde2051c4590145) (w 0x52c4324379871e 0x1134229833893df 0x1c442de84de947f 0x1d6a26fc6170b62)) (q (w 0x230244fc94b113e 0x252e38588e1161e 0x932587c16f1165 0xf244704b1382a2) (w 0x154c113859e962b 0x2c5e0b7825e844f 0x3ea58cc35d0b61 0x23e258dc0d900be))) (q (q (w 0x2c7e2718b1d86b6 0xbdc1e880cf07f5 0x2c8e140825a9643 0x764458c8b109ed) (w 0x2c9e17b84f4964b 0x36407d4b298986 0x154c15685b09657 0x33c17e88a0965b)) (q (w 0x134a597c81f07ee 0x169c1678b318a6a 0xce422883e29667 0x97a59ac6551536) (w 0xf8a59bc0dd0476 0x2fa59cc4590c7e 0x55a59dc5010cce 0x3645714b3d835e))))) (q (q (q (q (w 0x2d060718af0967f 0x36406e80e51675 0x10e421f84ac9687 0x7540ee858c968b) (w 0x2a9e2d18aa6968f 0x27125a4c0bb0d8d 0x2d2e2c4858d0366 0x181a373c43f0dcd)) (q (w 0xe40734b4d8532 0x18825a7c25d04b6 0x45a5a8c5ef090a 0x20bc31141178276) (w 0x195436d830496a7 0x2d5e16c83e696ab 0x2d66242848b1085 0xfb25adc2350c31))) (q (q (w 0x12ba5aec5b30b82 0x1fb25afc4b1068e 0x5e25b0c7f10c56 0x1bf25b1c6510d46) (w 0x2882584cb090dba 0xbe44654a218a26 0x2d9640c889106de 0x2d9e3fa814b0f45)) (q (w 0x19625b4c2550671 0x194434c4b6b8a02 0x122c3144b6d82aa 0x2dc61cf858c96df) (w 0x2dce1c682f3063d 0x2dd612f85a909ed 0x2c625bbc1751165 0x52c1264b1986b6)))) (q (q (q (w 0x1d9c4be875a96f3 0x2dee05d877692fb 0x1be422d4b7d8496 0x10f621e8b7f8d4e) (w 0x924125801d16d9 0x7340e182c89703 0x2e0e0ee88b28387 0x1164228884310ba)) (q (w 0x16225c2c29b0526 0x2e1e2b2862106d2 0x2e2624582f307ed 0xbdc17c82550de5) (w 0x2e3604c8b3a9717 0x2e3e23c84730dc1 0x22825c8c1d90add 0x5944b04b93859a))) (q (q (w 0x2e56021831292c3 0x2e5e28280450a05 0x2e6637086d50609 0x2282075c31101d5) (w 0x12244a8431181ca 0x3ea5cdc623103a 0x14ec4214b9d8176 0x2e860b78b3e973f)) (q (w 0x141a5d1c16f0321 0x1640c84ba585e2 0x2ea601582ee974f 0x2ad25d5c14309c5) (w 0x138a5d6c25f0b56 0x1bbc2d649299252 0x2ec606e83f8975f 0x2ad25d9c1230581)))))) (q (q (q (q (q (w 0xc4a5dac0d906c2 0x1aa25dbc411084e 0xfa25dcc69d036a 0xfd41304bbb848e) (w 0x13525dfc973177b 0x1ac25e0c1b5037a 0x20625e1c28f052a 0x11542af4bc59046)) (q (w 0x5bc4ce825a8abf 0x1865b58060933b 0x254e17f80e512a5 0x2dae2f584510c05) (w 0x2e860b78bbf1741 0x22625dfc05f0325 0x2ef60b7899d177a 0x25425e3c2470585))) (q (q (w 0xbdc4ab4bc9889e 0x20642d38b269797 0x2f3e1cf8ada979b 0x2f4629b85351085) (w 0x2a0a5e9c2d107cd 0x1aaa5eac0b70162 0x33407c4bd79336 0x2f6e32a86f097b3)) (q (w 0x9225eec0b11141 0x1b541834bdf846a 0x2f8e5158a2497c3 0x2f9623f85690c41) (w 0x2f9e32a86d105c5 0x265e05d82d1132d 0xb445f4c4511499 0xf3c24283f697d7)))) (q (q (q (w 0x7f40c94bed85ee 0x28241d54bef828e 0x2fc605980fa9413 0xb6c26b4bf3819e) (w 0xbfc4b94bf5829a 0x122c19c497382e2 0xc9c1a584b297ef 0x27dc2594bf9872a)) (q (w 0x3e25fdc395059e 0x12c35b4bfd9336 0xfda35bc20f00aa 0x21725ffc367154e) (w 0x11643014c018b02 0xda42b2858c9807 0x301e02f8326980b 0x1aac604c16d0c91))) (q (q (w 0x303610382bc9817 0x17ae2f584370c05 0x12bc258844f1349 0x17b41498604981f) (w 0x1aaa609c8431823 0x80c15e4c158ace 0x6cc2c44c178532 0x4b45704c198b1a)) (q (w 0x1b7437e845e9837 0x307260fc48b183b 0xcc5d64c218696 0xc7a611c0d9006a) (w 0x5e2612c36906da 0x256c416484d909a 0x309e071883092b7 0x20b2614c3c91671))))) (q (q (q (q (w 0x5941304c2b8be2 0x30be2d084f6985b 0x210a618c5631286 0x1afc14f4c3386d6) (w 0x115c45b4c358c9a 0x22cc0c28248916f 0x26f45a74c37857a 0x30e616983e8937b)) (q (w 0x12b261dc1bd0b1d 0xb444274c3d873e 0xc141b7858c909f 0x35c32386d315da) (w 0xf2440f83f7019e 0x12406b80fa987f 0x310e01e81909883 0xfec622c305006a))) (q (q (w 0x1ab419c86d31556 0x31265598c05188f 0x2e32394c1290e51 0x207c1fb8c4b8076) (w 0x5340c94c4d8792 0x312461f4c4f8026 0xf241f283e70696 0x31260108192987f)) (q (w 0xfea628c0e50ca9 0x314e555865505fe 0xf8a62ac4371499 0x279a62bc2d713ee) (w 0x15a43578339090a 0x28a450e8185129a 0x7f462986510e3e 0x16b2514c97303e6)))) (q (q (q (w 0xbf451b4c598876 0xf246298339165e 0x210c2a08a1c946f 0x2542597c16b030e) (w 0x2cbc4a6818d028e 0x130c2f485ad047a 0x2fcc40f83fb06da 0xf242288a37019e)) (q (w 0x214a4a6c9730986 0x122c1fb8b2f86de 0xdb450a8a1c98b7 0x207c1fd818b1566) (w 0xd2c51480cf17e6 0xf241f382db07ca 0x17f411e85ac942b 0x62c1b68a1d0e42))) (q (q (w 0x33c5f9881f07f6 0x25cc50a8451146e 0xb6c1f2834b0986 0x62e0f983c907ce) (w 0x2aac559870108bd 0xf9c1a583fb07ee 0x117a11ec3c907ca 0xdb45974721866e)) (q (w 0x12c457683f692e7 0xd2c4f9818b171e 0x1b6c32483e505a2 0x3e406b80cf1556) (w 0xf241f382db025a 0x30fc40d8a3e942b 0x3e45558a15040e 0xb6c16883e5025a))))))) (q (q (q (q (q (q (w 0x1a9a40dc3c907ce 0x25346234a1586da 0xd2c50a86f908be 0xf9c16d82d107ca) (w 0xdb4559881b0792 0x206c0c58b989037 0xb441f2834b0afe 0xdb455983c907ce)) (q (w 0x2aac5fb418b8092 0xfec0248c42929b 0x28d2514caab0caa 0x28de39286ab1722) (w 0x2e4462b85a10c45 0x1ab2597c72d0672 0xa1439185a918ae 0x41451a85f10ade))) (q (q (w 0x2cbe59786850d62 0xbe428584371491 0x2e41e48a0311c2 0x2fac1824a4986da) (w 0x2fce32a86db0672 0xf8a61fc5410c09 0x2cdc4504c4385ae 0xb6c6118b9902de)) (q (w 0x2cac559834b05a2 0x2ad41b683e507ce 0x311e06c881f0792 0x280c524850b17e5) (w 0x2cc05c836d16aa 0xefe1df84be9493 0x117c11e8a150df1 0xf941f3834b1566)))) (q (q (q (w 0x12407d423d8792 0x3176555865517e7 0xfec62fc03d031d 0x982024c0d70092) (w 0x2e845248c6182da 0x207c1e48ab5188e 0x1952524c76f01b2 0xb6c611833913b2)) (q (w 0xf9c5958ab30696 0xf2455a836d07ca 0x207a5d0c0d9103e 0xda419c4c2381b2) (w 0x33c5558a9b11a6 0x14c4554c4787ea 0xfec07d836d00be 0xf9c559834b01b2))) (q (q (w 0x308c52483c907ca 0x31960f882c898c7 0x28a432a8b3d0091 0x5b45aa40498d36) (w 0xd1c6038bbd04c2 0x308c1fd836d07c2 0x318c05c80b301b2 0xfec1b683390792)) (q (w 0x2e405980d90092 0xf241228a4918c6 0x2d5234dcc23086e 0x9840b68339059a) (w 0xfec1b68485177a 0x1246118a298792 0x318c05c80b301b2 0x1a6c1f182451492))))) (q (q (q (q (w 0x2cf40c840498792 0x1243b7469b831e 0x5c18c8a9a8093 0x5c18c88aa9493) (w 0x2cf61fd80fb06da 0xf9c1a5881f1566 0x982631c3c907ca 0x93a633cb5309e6)) (q (w 0x2d265a4814b0c02 0x1ef2634c1b11869 0x31745fb4c6b840e 0x31760a58907046e) (w 0x2cf66208c471679 0x3ec40d818b18d5 0x2d243d7894d07f6 0xf941f3834b1566))) (q (q (w 0x124611823d0792 0xd2c5598b3c8317 0x8f61e483e507ce 0x16408f83bf0e79) (w 0x18d44a680fb01f2 0x11c43db87c10656 0xf9c1a5844b1566 0x8f426483c907ca)) (q (w 0xf9c1a58ab318ba 0xefe11e83c907ca 0x62c1df8b490ee1 0x1241e483e5047a) (w 0x12145fb418b9846 0x17a46148338847b 0x62a1dfc4850916 0x1dc20c5c0491222)))) (q (q (q (w 0x6c45ac40498092 0x124483824f046a 0x840c7819303aa 0x14c1f283e70696) (w 0xf24611818b0172 0x62e23d8c228093 0x7563b780498092 0x30fa40dc43b0c49)) (q (w 0xdbc5b7494d8532 0x37432a8339167b 0xb6c1e483f70076 0xf9440d881f0696) (w 0x1d4a40dc3c907ce 0x8e43574b499532 0x23d409e8b4896df 0x18843b285610a1a))) (q (q (w 0x155c3b381ab1286 0x179c2fa85b110d6 0x21c431a85b70b76 0xf241fb82f10552) (w 0x16b412c869a9693 0x2fde37986990876 0xc142d686d90ded 0x2a6a19bc3370876)) (q (w 0x292417b816f114a 0xb4c17988a0914b 0xcdc59e8b989847 0x2a6c010818f04b2) (w 0xec06e88a51492 0x19445fb43378696 0xf241698c230caa 0xec06e88a51492)))))) (q (q (q (q (q (w 0xf241fb83370696 0xf241f283e7103e 0x7543a843379036 0xbf40b588429037) (w 0x292614185ac914b 0x2e6259ec0171891 0x9943b84bf786de 0x26ca61fc7511853)) (q (w 0x1c462d887110a62 0x64a32dc0130cb5 0x2e424d9c013003a 0x26cc10381fd0bee) (w 0x22641b781dd189a 0xf241fb8bbd0c52 0x7543b98c4193ce 0x1c443b14c47866e))) (q (q (w 0xaa43b08b490c6a 0x2bc0ea8a6704ca 0x311c19b83e10896 0x7d43554b49848a) (w 0xfdc00f8c4a83eb 0x7541e4881f07c6 0x2d265a48245066e 0x1aac4d082950579)) (q (w 0x1eba623c6490ca2 0x2d240ea83371882 0xdbc2f783389883 0x64a624c6290c4a) (w 0x21f46114c5d8366 0x374432814b1536 0xd2c40f83f70076 0x31ae1e483e507ce)))) (q (q (q (w 0x31ac636c14910c9 0x308c5c58b0698d7 0x2d41e482d1059a 0x22cc0b38c469717) (w 0xfdc01d877313ce 0x2d405e881f0792 0x31066208c6b1882 0x1dc2623c4650681)) (q (w 0x159c3144b499692 0x64c045806098df 0xa7a030c1b10376 0xdbc1b880610c4e) (w 0x19243608aed16aa 0x22c168894a8117 0x17ec0a58b0f0492 0x2c3c5aa43718466))) (q (q (w 0x1b445c582df0666 0x8cc05a80bd04aa 0x8cc0a284ea8c4f 0xac411682c89297) (w 0x173c3c9855b0e92 0x1741a185e70c2e 0x1bcc045845f0b5a 0x64c0c6816f10fa)) (q (w 0xa7c2d881ad0362 0x279c4a58249051a 0xdc431383e30896 0x1b0454c82330266) (w 0x192436d87010d16 0x31ac05e80b504aa 0x75431a881b027e 0x207c1e483f70076))))) (q (q (q (q (w 0x2d2462082b90bf6 0x4fe2ab84e88117 0x1dea1b8c14b1295 0x2e42045ca670116) (w 0x1ac436f82010e56 0x1894624836f0be2 0x26440b784530c52 0x26cc0c783e31206)) (q (w 0x3134009801f003a 0xf241fb81d5066e 0x2f3c5aa43378116 0x59c1b7856f08a6) (w 0x2c3c45986291892 0x31ac05e82550e5a 0xfdc01d833701ba 0x22e045881f0792))) (q (q (w 0xb7a19bc3bb0681 0x1bf435386cd05e6 0x189e1a5845f0df2 0xbdc366c6df0ded) (w 0xbf426246fd85e6 0x1bf416f88ab0d92 0xd2c31385ff0b5a 0x206e37b85ac8dfb)) (q (w 0x21f610081f70d55 0x1b822a4c3510a91 0x7d2481c45908a2 0x148427241f583fe) (w 0xa4c5ef41ff8a96 0x1c8619987209297 0x299e0c681670d55 0xf941f3834b1535)))) (q (q (q (w 0x2a6e05e8c6c9533 0xa5414789a114cd 0x1eda533c2330492 0x2bb63b087c904ca) (w 0x1eba151c2a30509 0xbe46114a45948a 0x38412a4b49859a 0xb345a4833907f6)) (q (w 0x123424380b50792 0x121e01a8c5e81c3 0xfec01c8031031d 0x30841f34487890e) (w 0x8140984b8b87ca 0x2f7e12382bd057e 0x308e31886330f91 0x301421b8b0d1839))) (q (q (w 0x122c1e48b8a961b 0x3742804c41890a 0x117c31386f907f6 0xf9c559847b0696) (w 0x8cc5758a9b07ca 0x2f7c53346278792 0x1a1c32486510e2e 0x2bac31380b50a02)) (q (w 0x299e54d83c90466 0xfec12f816f16a9 0xf24071848d01c2 0xa12070c0b50466) (w 0x51412384eb0be2 0x1cc03040e38466 0x16b4141829f033a 0x924030cb0f0de6)))))))) (q (q (q (q (q (q (q (w 0xce4166834501c6 0x4cc242848b020a 0x9541e4823301c2 0x1a0428086bf0d0e) (w 0x2d43238661000e 0xfd418f806081c3 0x414071824904ba 0x1c841a3848f0266)) (q (w 0x3841f1843708be 0x1a1c12a870114ce 0x1c34085010d7e 0x189c05a86470cc2) (w 0x8cc5758a9b0116 0x22c23d81d50792 0x291c21b845e800f 0xf8c16b823c80c3))) (q (q (w 0x1c040a583c900c2 0x28fc621406184aa 0x19240308479171e 0x52c43280b504aa) (w 0x8cc54d8aeb000e 0x13ea003c08b0792 0x210c377816b12a2 0x61c19240618dc2)) (q (w 0x1b4437982df09f6 0x38e12a83be81c3 0x67617c804d0645 0xda41b9865501c1) (w 0x16b41fd806101ba 0x51414985ff0dfa 0x2acc125845508b2 0x2a6c1f283e710ca)))) (q (q (q (w 0x38c1e4823315d6 0x8cc57580070116 0x59c45940618792 0xa6c32886af01c3) (w 0x219412480b50526 0x2a6c57580610296 0x1e1e480070466 0x206a030c47b0115)) (q (w 0x307a071c61f0ac6 0x1b3c34c423d9566 0xc9434d82df08bf 0xda41fd80310072) (w 0xfea16fc00106da 0xbe4026869b0072 0xb7c36f88ab0d32 0x16ec27042df8002))) (q (q (w 0xf9c1a5823c89d7 0x143c270423d87ca 0x189e06e89d68bff 0x63c182825907f5) (w 0x195401082d3002e 0xf2437b86270b5a 0x5c0c746f78916 0x1bf659b86550042)) (q (w 0x1c063b382650f9d 0x1c8610389b31675 0x206e00f8b4916a9 0x1a6a455c013064d) (w 0x299e0b689d7806a 0x3940b689d707f5 0x5824ebc6950c8e 0x280451441618aae))))) (q (q (q (q (w 0x7c5a18a018c4e 0x26cc0fe86a89453 0x1c842b78b3b0e46 0x2d4c11c816d02ce) (w 0xafa5c7c25d04c2 0x68c150868d0262 0x28dc37785ad0be2 0x7cc0fe820504b2)) (q (w 0x4c00e89b3031e 0x2e3c07287211686 0xf242458627177a 0x22c003848f1882) (w 0x131c2ff41d583aa 0x7d40d78a248bff 0x311411c8697136e 0x2d24575848714ce))) (q (q (w 0xf244eb86d31036 0x122c2428627003e 0x1a5c43e41f587ea 0x2bac5338c450472) (w 0x206c5a4868d8da6 0x189c00f83c913ae 0x3104245848503ea 0x1c861a388aa83eb)) (q (w 0x10a460e8b430f62 0x206e2fd87b70eae 0x27c36282a30d61 0x38c2d686830de6) (w 0xa8e2c482010c3e 0xa8c3be8adf0e01 0x63c0b3825915da 0xd1c009801d1366)))) (q (q (q (w 0x30745a1898f06a2 0x75424783fb1036 0x121402480071882 0xf8c225808b0916) (w 0xa8e1e481830bf6 0x17c4341c2390b59 0x1b4c36c86af0dea 0x26cc18289b70402)) (q (w 0x1a345aa46c58002 0x2cea346c6c513ae 0x1b160ce8c1d0e42 0x1b64395856f16a5) (w 0x44d98305136e 0x26dc0d786aa8e03 0x299c62282390d2e 0x2d543698aeb090e))) (q (q (w 0x1b14346870113ae 0xf241f1848b090a 0x17ec62082a307ea 0x60c024808b000e) (w 0x2d0c1fd42a38c4e 0xf24151801f03ea 0x17ec0ea80071882 0x2cea0fac1830116)) (q (w 0x5bc59b89530cb6 0x1c0458c4103ea 0x7d60c185fb0092 0xa8e59b865b017d) (w 0x60c045847b03e9 0x1a3611c8a4883eb 0xefa030c18300c1 0x189c32a47018caa)))))) (q (q (q (q (q (w 0x121424582df0672 0x60c04580070792 0x9943e94721803e 0x22f440dc7c10ed6) (w 0x1240038721069a 0x1c861f081f50306 0x2d6431182011721 0x16b459d82391366)) (q (w 0x5b40b3872b0c4e 0x19bc15186df0dde 0xefc2f484591206 0x10dc02480070792) (w 0x1e14151c1830116 0xf2439083e303ea 0x1c860c1808b0916 0x1d4a2f6c5ed0d05))) (q (q (w 0x4de09b8761027a 0x2cdc4a9865b0e01 0x1c840c1808b02de 0x60c02480071036) (w 0x5bc37b41f583ea 0x1b7c16f86fd0daa 0x1c1e483bf1206 0x60c045848b090a)) (q (w 0x20e41f384590bd2 0x31040fa82df8792 0x60c04581f508f6 0x1a0e103858e83eb) (w 0x28a45de82a307c5 0x1c04583c90916 0x752151c2df0306 0x22c0fa82a308f6)))) (q (q (q (w 0xc41fd41d58306 0x26c2d641f58322 0x22f433784cb017e 0xf8c16d85e9077e) (w 0x124003808b0792 0x26e41c81d50306 0x7d2151c1dd10b9 0x19344d0836d02d2)) (q (w 0x2cec333866d0d4e 0x12145cc4169817e 0x60c380808a83eb 0xb7e0ea82db0c4e) (w 0xb7c336c0e518c1 0xf2438b8b2e85bf 0x4cc043466f83aa 0x1abc512868f0267))) (q (q (w 0x1a1c09982108def 0x27c340867b0d72 0x12341fd86f7050a 0x19bc1b6836906ea) (w 0x64627865b02ce 0x16a42618b3b0026 0x17f42a085330c02 0x1c26c84d7090e)) (q (w 0x22c21b84550092 0xf9c04d86270306 0x4ce0ea83c905be 0x2fc1fd8a150ccd) (w 0xf9c099801d1686 0x26c21b862705be 0x124003808b0792 0x4ce0ea8a0f0306))))) (q (q (q (q (w 0x1a243328a510d51 0x7cc10282bf0262 0x16a459d8717189e 0x12400384d7090e) (w 0x22c21b84550266 0xb7c1f386270306 0x7542a085fd0792 0x5a2108c09b0c02)) (q (w 0x84400e84cd0472 0x283c00380490a82 0x60c04584370266 0xb7c1f3809b0c4e) (w 0x5a2108c1d50792 0x197c51382910532 0x189c16f83e70422 0x1241e4809b086e))) (q (q (w 0x283c0c180070116 0x7d204dc13303aa 0x2cdc1fd816f06da 0x4ce1e4800501ba) (w 0x122c370866d0c91 0xb6c16b8133090a 0x22c1e488e107c6 0x1e12099c1d50306)) (q (w 0x1843bd41698136 0x10c41d7834083eb 0x12fc2d885f306b2 0x7d431a887104ca) (w 0xfbc1ef81690552 0x4cc22584710bbe 0x184045848f026e 0x291a0b4c1830092)))) (q (q (q (w 0x1b1459b8c1d030e 0x1ec4195832712ba 0x18d425f84290716 0x5a43db87570f82) (w 0x11c40248007026e 0x10dc225809b0992 0x123c03081d50266 0x1dcc0c1808b0916)) (q (w 0xb5c1888a008267 0x122c24281d505b6 0x5a60c186270116 0x30745a1801d148d) (w 0x5a41f183e7171e 0x12142458bbd0c4e 0x22c1e4813300c2 0x7540c18049000e))) (q (q (w 0x4e439b40078136 0x2ec1f240498ee6 0x22e1198aea80c3 0xaf204dc3c904aa) (w 0x4ce1248b81035e 0x5a614782950d5d 0x7563b080bb0f6d 0xfea0fac1290e6d)) (q (w 0x24443a8421185f2 0x1ee405d876285bf 0x84607282108623 0x1d42195c3c91569) (w 0x1dc0464375956a 0x85c11081aa80ef 0x2e8406c8c628443 0x10c61a583e6875f))))))) (q (q (q (q (q (q (w 0x1aba243c1c50b61 0x4c2246cb81051e 0x7ec16045fd8112 0x197e003876e8c03) (w 0x1dca332c2d30645 0xb7c1d7466d84c6 0x19dc32f866d0eae 0x4432a43af800e)) (q (w 0x19de0ee81788cdf 0x15bc1f182031619 0x1aa439683bf05b2 0x1a7435286ad0c8e) (w 0x77411c803d02f2 0x2d4c12e826109e6 0x121423d83c907f6 0xefe00386270916))) (q (q (w 0xb4c1f380130645 0x1a061698b928cf7 0x15bc1f383971155 0x1b6439682d9060a) (w 0x1a8c35286ad0c8e 0x13cc0ee81790d3a 0x18a444c85ef06de 0xec003862501ba)) (q (w 0xb6640f83c907ee 0x1a1e05980b90ca9 0xefc1fa83c906e9 0x159c3114375875e) (w 0x197c1348374875f 0xefe1a3832686eb 0x315a344c6f3160d 0xdd416c46c58986)))) (q (q (q (w 0xb7c1f343758ee2 0xb7a37bc2450792 0x160c15e46fd848a 0xaf2380c6050c46) (w 0x12fa38bc6231722 0x1f4a390c6310766 0x30823dcc63b0c62 0x206e23d848b090a)) (q (w 0x240a455c5670b15 0xf8c05a80bd0c92 0x173c275495387ce 0x13ae54a85230a96) (w 0x9724aec1b502a9 0x280611989d787ea 0xce450ac347063d 0x19ec06e86550d02))) (q (q (w 0xf240458a0107f6 0x19ee245848506ea 0x28640ed85fd0581 0x4cc14a848c8bfb) (w 0x17f40bc86c50267 0x1a2c32c869d00ca 0x191c328834706a6 0x2f460e86490a02)) (q (w 0x8cc45983e712a6 0x206c5c28ae886a7 0x122c242883706a6 0x19ec4eb83fb01ba) (w 0xdd400382330116 0x10a43ba43538792 0xd2c01088a08853 0x10a2246c3e7049a))))) (q (q (q (q (w 0x19dc314467b8cf6 0x2f4323869d1166 0x22ec17b800707ce 0x207c06e83c90116) (w 0x1954344467786ea 0x19dc16982d10d02 0x22c1198b8905ee 0x207c06e88bb0792)) (q (w 0x1954624467786ea 0xf841a5824d0042 0x19ec33b84288d13 0x37416f848c8cef) (w 0x121424589d707f6 0xf240458233048a 0x1a2437b448d86ea 0x123445d881f01ba))) (q (q (w 0xf2404582330cee 0x9bc3e4448d86ea 0xcac1a9876104df 0xdd4119847b13ae) (w 0x4ca1a9c2d9091a 0x9ba099c2330bfa 0xd1409982df0852 0xce403282d7069e)) (q (w 0x11ec242848b0d02 0x18441b8245000e 0x1a2c328809b07c6 0x2f428086590c92) (w 0xd4c1f280b50116 0x197c16c83750792 0x18647b82c8800f 0x1e0a032c94f0a09)))) (q (q (q (w 0x7c4c6408b800e 0x564457409b8026 0x9be2b985048267 0x1c8216cc47d1585) (w 0xd6425f434f8936 0xdd62ba859a86a7 0x2a52214c47b103d 0x1584282447d8c62)) (q (w 0x17f64c488aa891b 0x2d8a32fc6870671 0x19de31180550ace 0x139c271802b0c95) (w 0x192e29c8b9e8057 0x22a33dc12b0e6d 0x774311468984d6 0x1b165a38b628d17))) (q (q (w 0x1a1c19c82f30645 0x1dc237bc3c90422 0xbbc45146898d12 0x1106220846e9037) (w 0x17d40d588f104dd 0x11ac1a048378b76 0x122c40e48a188ca 0x22ae0fd88aa9177)) (q (w 0x141a4a9c04b01f5 0xa5c44549d78ac2 0x28961ee85c69403 0x210a513c5651085) (w 0xf9a514c45908a2 0x841f344cf899e 0x4ac1d284b2946f 0x9d613a87509493)))))) (q (q (q (q (q (w 0x1a263448ad10116 0x294602382f10661 0x3072533c3c917a5 0xbc44eb4ab598ae) (w 0x93451b8a9893af 0x93414a8154946f 0xe6c54e4ac38496 0x2bae0da8c3495d3)) (q (w 0x5e2576c3971839 0x5241b84b079772 0x2cbe0f8819286e3 0x12fa59bc2730ea1) (w 0xad25a4c37f06f6 0xad62bb8385070e 0x7ac0f684431289 0x1dca0f6c57b03d2))) (q (q (w 0xaa43b84b37966e 0x7b615a81ec970b 0x2cda15ac38114d5 0x88c4cc43818316) (w 0x4ac57b42238592 0x2e4e0b78ae2971f 0x1e6a5cfc0d907f1 0x2eac47e4ba184ce)) (q (w 0xa341274bab8a96 0x109c13387b69773 0x99c4884bdf95a2 0x99c58d87b0983f) (w 0x2e845688bdf183e 0x2cdc344838115a2 0x2e8613387708703 0x1b1a1c0c3810ee5)))) (q (q (q (w 0x1e1a43dc24f10f6 0xe040454bdf827a 0x307e07283f88703 0x173c270816109cd) (w 0xba40af84e682c3 0xd041d8859e85d3 0x13842f988f705ca 0x2b162e78ac49843)) (q (w 0x259c52d85bb1841 0x1d42610c54b0b9e 0x2774363486390c6 0x19428446c787ca) (w 0x27760b68b9880cb 0x182610c5211841 0x15441a04c418562 0x23f44ae861c9887))) (q (q (w 0x313652d88f6988b 0x167a172c2e51159 0x10b43a848ad8aa2 0x15cc0d54c4f8f06) (w 0x154c2dd85f5015a 0x2b44ea8616815b 0x16c2056c381025a 0x11ec09680ad13aa)) (q (w 0x1e0c213877b0702 0x1f82056c775189e 0x2b605685170a32 0x1dc40a580bb049d) (w 0x14662168751051a 0x1e0a4a0c21d1281 0x1dd4056877d0a32 0x2b43158782815b))))) (q (q (q (q (w 0x2b42e48782815b 0x14662138774815b 0x16524eacb0f0fb9 0x2c3c3bf4c4f8aea) (w 0x2b63b880ad18af 0x167a363c3c90d8d 0x24a4271832f037e 0x2c7c28f84c71546)) (q (w 0xcbe28f84c71546 0xae413b842d13a9 0x152c10f832f0702 0x2b42e7862b07be) (w 0x2444225883893ab 0x87c4ea885f0eae 0x6fc27140ad815a 0x2b43c141bf9252))) (q (q (w 0x20e60b289d6815b 0x1dfa056c0ad0edd 0x1c2a42fc47b1032 0x112c47049d585a2) (w 0xb4446049d78b62 0x2c7c29889d6963f 0x275e3be862b0792 0x275c14689d50ef9)) (q (w 0x110a4eac0ad0ee2 0x2c6447c444383ca 0x259c2dd88eb09c6 0x147c2a5862b0b92) (w 0x138426084f891f3 0x2c7e44d877e93af 0x5bc4eb82cb07c5 0x9dc215880105ee)))) (q (q (w 0xe0415c83c9163e 0x152c10f832f0896 0xf7c31585c90a3e 0x2b63b780ad13aa) (w 0x1e0a197c50f1541 0x10b43b340ad815a 0x2ee436349d58fbe 0x1dd2363c77d0296)) (w 0x1dbc36382df085a 0xd8f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(17,62871669684270893737582734),(20,810742502202318997),(21,604184865318429938479321612437),(36,88521356869648),(48,77380144655278989490208928),(50,74357793388417197140197542),(51,62871559003799854343397511),(52,761188611106349190),(55,8412530502476195242009),(59,53199193144132843315757192),(69,16643711061),(77,508960089105932293),(79,1270064574955216919),(81,68725181653069),(82,7933059317931674083358),(84,12081062043),(86,76473450232009123261243477),(97,33853944789827131569438764),(105,463918595274170393),(112,3557154857),(113,122105677245192745599516722),(117,74357461301979076927676551),(139,68010268423848631332905102),(142,954878033391034500),(146,436899747228540953),(153,9335097462319832473769),(155,869283245211238424),(159,76473561133181838197891236),(176,626467786025566774630070681732),(180,1819489987679658030),(197,53332153114649),(203,74357940935341591244529842),(204,73753072026006976002859156),(206,391853304319385607),(207,22542136057863),(209,220455974060076),(223,604186074354943536044875063464),(225,9445800424966601416864),(234,8264952076524132671509),(237,3355828239),(246,338961119141196149875875578382672245022870),(247,71938096822548198350643345),(250,79169199546393),(255,9335137994714801275044),(264,47834259333127),(265,106115355779241),(271,76473745654667421699965096),(272,132503634845865),(273,42540427918934314938566133290661838993),(275,77380587593332631719485585),(286,37480242610805455710732308),(298,1842018980395655174),(311,74357830281905344559308966),(314,16711491608),(323,119859586490514),(324,9335097462319832735908),(325,74357940935341041152909458),(336,4575067281746565644332),(337,8388993063),(339,139100905971886),(344,106115691282591),(346,4990064567963310287404148496597126),(347,131404458836126),(364,436899747228819487),(366,33853944789827131569438781),(367,98966247743509),(370,76473561146694288360972489),(372,73753035317191153861173381),(392,8412526029114077519893),(405,47834460635161),(407,9003096605238333579428),(411,1085491219885859022),(412,224306412503116),(423,76473450434699699634307231),(425,77379997225459182223335584),(432,679958),(433,131957302001805),(440,2140061025873030168582),(442,77380144848943670346776751),(443,4058707082415199346758),(444,62128246087753),(448,5839167552),(471,8188207151),(479,418877101442629640),(489,14351972260597132320786),(493,68725651431484),(532,53332153114646),(536,418881500093194260),(542,3542193743102302847003),(544,1008928926910283980),(545,4543789649705304956164550270566542),(547,454910296508121096),(548,9335052421375286984858),(559,2662693),(571,436899197338517535),(574,9335178533710396661980),(576,436893149621911583),(579,9445872506202152607909),(582,9076843046387410321519),(592,8560320698775009566884),(603,74357239909522245437104278),(610,213861857525859),(614,37782953708079925550268453),(615,3726688205987186515988),(622,1049447026616762533),(623,5192923329947630627136762545610900),(626,1062977070777794724),(629,77380587593330983257538729),(638,4612122915425703338009),(639,436895898602676292),(640,213856219611140),(643,1071984270166769830),(645,55531042119757),(652,16711950408),(676,13429788191944442880044),(687,4612122914324849532953),(728,1153060608667254972),(730,1153060608666992819),(739,9224493560170953719986),(752,563000536661000252),(757,68726725271643),(758,68726054076475),(763,201764276387884),(764,563009333223923732),(766,67077793480751),(767,9003096605238333579460),(768,62126769430560),(772,68726725247036),(773,563000534513369133),(780,382838957232504857),(782,46733271146521),(787,712723),(799,563017029805252677),(801,1751914000486121476),(802,17593863831559),(803,216055242866692),(804,218254266122244),(805,37783101318059662709833774),(806,213858904293420),(807,3285263),(808,222652312633348),(809,3318039),(810,224851335888900),(811,59380406575172),(813,22542538678277),(814,77380144848943668064821359),(815,27203967239144241109311494),(818,382846105198592005),(820,3252501),(821,67076719501344),(822,12148088896),(823,224859053506566),(825,3252503),(827,20273019100567012086881686797865263110),(828,3350807),(829,79171347030041),(830,16711360552),(832,27203967239142594794635270),(833,508966136890007593),(834,3350811),(835,1842018978516606982),(836,11342110805),(837,8187666471),(838,53881573187643),(839,3318049),(840,3350817),(842,3219749),(843,3252517),(845,88255274414892394825711620),(847,3252519),(848,3285287),(850,3350823),(851,213861052039244),(852,216057927548972),(853,217707194990636),(854,216060075294796),(855,222105241501740),(856,224854020571180),(858,36557826843907597420134768808573517840),(859,18610672678221916912980718385530798089),(860,3285297),(862,56631425687559),(866,279805279438555332391464910852),(867,42540427931310086782961014453565980725),(869,3252549),(870,3763586205431351590988),(871,3318085),(874,3252551),(875,3285319),(876,3318087),(878,220458121805900),(879,222657145061452),(880,217709342736460),(881,14942268070955837972498),(882,14647120165776485146642),(883,14757823148216879308818),(885,33853944789827131770781740),(886,3318097),(887,218259904036963),(888,15052948535398095282194),(889,224307217989731),(890,216060880781411),(891,1825632291587963895033316748992520),(894,83568588398613),(895,3318109),(896,563017031214440508),(900,3318111),(901,454900949786730537),(903,10219933115482406223945),(904,633901772789619494721535385668),(905,3285359),(906,486444289120182308),(907,110621214004751793209745468),(909,633901773896676373164203933900),(912,76473450434700800018735264),(915,1080990366486618164),(916,62126769250321),(919,508966136420106257),(920,454896551270432809),(921,9003002017000365129797),(934,1080943079768596521),(964,109962437271561),(985,139104663273524),(986,508960088569225241),(988,1157557610485874752),(1036,463922444504809545),(1037,41875631369449486008200261808541991044),(1038,1024094),(1039,51682885672982),(1040,563009333223923780),(1041,770131),(1042,463922444504735766),(1043,382835107532316694),(1044,8389402655),(1045,47830903496724),(1046,8188207207),(1047,1007638),(1048,770070),(1049,51682885394454),(1050,434198),(1051,626473529050466816413817733289),(1052,1044962114592628775),(1053,8389361724),(1054,5839167519),(1055,8744711522236567945300),(1056,9297884160865784561694),(1057,3320765255823988736044),(1058,1121479875736698904),(1059,65977140707352),(1060,810732051203948596),(1061,192970331111500),(1062,30829748429675369062522886),(1063,454910297179234340),(1064,74357498236005668642955430),(1065,8389509214),(1066,60479448473622),(1067,7895891064022731325464),(1068,99510097608728),(1069,47834460618772),(1070,1024110),(1071,1035881246448304201),(1072,12953264168),(1073,4295295000),(1074,3557064724),(1075,3556843525),(1076,901171),(1077,9445872508951536042172),(1078,508966138433806377),(1079,117110136283270),(1080,9335178524913699397813),(1081,9445872513898734166197),(1082,55529901023268),(1083,77380587606836832189685934),(1084,7584145502),(1085,633901772789227611178028793876),(1086,1783487578738401321),(1087,770099),(1088,46733808001044),(1089,1957982),(1090,6308945942),(1091,1040445326731427912),(1092,328801260268757017),(1093,4026966036),(1094,8389492796),(1095,117112150016204),(1096,53332153090118),(1097,138555311210671),(1098,201766424133708),(1099,33854018585810625662386222),(1100,770086),(1101,56631359103017),(1102,53330676416543),(1103,900803498021822473),(1104,139103322218702),(1105,623995533130310267332200071364),(1106,2089311044680134223620899460161575),(1107,68723839295520),(1108,4026966052),(1109,62129655259183),(1110,77380587593332631719747760),(1111,9335097462319832473764),(1112,7382818854),(1113,434214),(1114,486444291267928132),(1115,563003284902903825),(1116,4169419059958408093734),(1117,8389320783),(1118,8389492828),(1119,54431530385428),(1120,486444289657053225),(1121,8412616123095850721344),(1122,508960090381426720),(1123,62126769381408),(1124,11879637126),(1125,277332120254906584634660798468),(1126,53332488675360),(1127,508960089106333704),(1128,4169401049959085973529),(1129,360328107062009881),(1130,51682885550105),(1131,53332152991769),(1132,3557081110),(1133,508960090515644448),(1134,16711868500),(1135,130300517498972),(1136,454914145604223049),(1137,604184865318429912086009036892),(1138,1368117),(1139,68726725247027),(1140,2140029502323630850052),(1141,9187541525778134745284),(1142,67627213692996),(1143,81919790981188),(1144,1040433780048076967),(1145,454914145604149268),(1146,9445602263833211363488),(1147,132504104681649),(1148,76473745654667421163258044),(1149,328785314934104084),(1150,46732801245209),(1151,125352715100269),(1152,454910296977907782),(1153,1783494178157273166),(1154,382835107532316680),(1155,382835108740366361),(1156,436899746759057433),(1157,633901773675301931280441508016),(1158,238708374114467845),(1159,105559626096665),(1160,98961750958101),(1161,756683907134595081),(1162,6198754567247072796692),(1163,2550390809),(1164,109413085282471),(1165,139103053717710),(1166,47833453846550),(1167,328785314934104086),(1168,963862685744357416),(1169,130300517253180),(1170,131945757810729),(1171,16711360564),(1172,604186074354943536044875022504),(1173,33854018585804027250196524),(1174,116556621946973),(1175,563017031214342189),(1176,4949492321115697447297210518143173),(1177,73753035317191154129739940),(1178,8187994143),(1179,138004213055654),(1180,1466390),(1181,328789163828887577),(1182,8523404684932469547160),(1183,14315051745353585434628),(1184,72845455265533977341075592),(1185,67077793439838),(1186,1121523316177813670),(1187,68727060865116),(1188,68726255394893),(1189,68723436593188),(1190,563017030409134125),(1191,131957435981998),(1192,4095641104608263618604),(1193,328776518169952263),(1194,60480052314153),(1195,62129320009798),(1196,62129655570480),(1197,62129789788230),(1198,10773348932546904498180),(1199,68727060865084),(1200,9076870067985173766183),(1201,508946894630821896),(1202,508946894631018513),(1203,9445872513900143747260),(1204,41211057936378048911392574108870181030),(1205,8892371100950437871782),(1206,360328106927792145),(1207,463918595878494230),(1208,130299712094288),(1209,8389255239),(1210,463926292795432998),(1211,9335151509363249086587),(1212,76473561092628545058742366),(1213,9445872497403912102053),(1214,8855337958878606925848),(1215,139101174472878),(1216,9076870068535266418886),(1217,9261364533069014925476),(1218,77380587606836832189661356),(1219,9298185943824139460677),(1220,8187682863),(1221,3136320334185749331972),(1222,508960089106317320),(1223,139100905971776),(1224,6308634671),(1225,508960089911697440),(1226,9076766467046702309459),(1227,3726625148993857298457),(1228,106115355779217),(1229,218254736023556),(1230,6912786473),(1231,62129320009769),(1232,1819489987478298665),(1233,794715),(1234,1837530776884428881),(1235,508967237811044429),(1236,8188076111),(1237,2361457992901419450412),(1238,68725651243067),(1239,77380587498735597255950484),(1240,6308487193),(1241,26391030702085),(1242,8892371093253319286929),(1243,3288719382),(1244,200664764760108),(1245,8412584580857035210768),(1246,25993749931243082380001284),(1247,27490005491733),(1248,68725651152941),(1249,73751411787505789170819093),(1250,37480722248671019093557292),(1251,27808430148951558582222852),(1252,1842018978986401800),(1253,2056286),(1254,436895898267099168),(1255,15435374631),(1256,1787975782988161030),(1257,463926291318824992),(1258,1121528256127369240),(1260,204819),(1261,53332421550112),(1262,252566971723193293893406105639),(1263,25692551701197325070286852),(1264,75319768064036),(1265,968361341193601156),(1266,3099287203109908037636),(1267,770107),(1268,4575211414528975290444),(1269,4575220423377497473100),(1270,1826938),(1271,55528894308372),(1272,7382769695),(1273,53330676416537),(1274,1007654),(1275,454917444675936324),(1276,3355697177),(1277,62129655570512),(1278,27490542338055),(1279,1841994790200295428),(1280,68723839246356),(1281,3726625152843020312601),(1282,1787956542407122948),(1283,77378373745322217581052063),(1284,33853465129440271045066768),(1285,35737282355232),(1286,37480832969667857997201452),(1287,68726255427661),(1288,217709812637772),(1289,68725651284027),(1290,418877101442646084),(1291,90712461066248),(1292,401455),(1293,382828510462550021),(1294,59380540940324),(1295,9445872510600199241822),(1296,9076870067985376272585),(1297,167679415926828),(1298,5071218964876397398796687138766994),(1299,34156249986663389503799340),(1300,37782363340203724858834988),(1301,483366),(1302,25390246441303524251942918),(1303,30528771529027799841030148),(1304,56631627014151),(1305,9003002018100078477460),(1306,901179),(1307,2028451434957481429006239620284422),(1308,463924644199129120),(1309,9076798001593969721415),(1310,3468393252709913182252),(1311,1837521980522930254),(1312,1639378441399312433),(1313,59380540940356),(1314,475422778704764485921533329460),(1315,55531578957860),(1316,508960090381033489),(1317,3394583761165180215321),(1318,50583642480708),(1319,14430150728),(1320,8560226109437797523465),(1321,56631627382820),(1322,56627600588808),(1323,139105066926284),(1324,77380144655278989489987729),(1325,9445872508951535780027),(1326,53332488609824),(1327,222657614962764),(1328,9076798001593969074199),(1329,609136625549340423124380074134),(1330,131947905556553),(1331,454911396825079828),(1332,131945757745184),(1333,74357498236005667501834374),(1334,56627600547865),(1335,35736879628305),(1336,8389533799),(1337,604181540181999570305777287332),(1338,15053002578593220976646),(1339,436892599463739424),(1340,549493036985049138),(1341,12027664488512367419431),(1342,277331515718200808123054522372),(1343,6912622639),(1344,56628204453895),(1345,255033179362054345897000714244),(1346,56631426162767),(1347,454914145603756037),(1348,563017030878896181),(1349,33853944789819433645621292),(1350,436900845800595473),(1351,88859811269304740122779671),(1352,68727060881502),(1353,76473782561672966145056988),(1354,9445872513900143747292),(1355,130298906689604),(1356,247613700556333164107648778244),(1357,46732801286149),(1358,34155622797370932303855660),(1359,73753367372096930460377261),(1361,1121526065091354820),(1362,1121527164602982497),(1363,62128715882575),(1364,37480832969667857997201445),(1365,1842020078028251140),(1366,508946894630887441),(1367,9445872506202488479932),(1368,563000535318634528),(1369,52232909922324),(1370,2515268884362967553689804870402126),(1371,436884899660742676),(1372,12684107808),(1373,76473450434700800018350225),(1374,68009715161149554038136982),(1375,114903864623172),(1376,3557023769),(1377,722987208486467894123423760388),(1378,9335137996365948010660),(1379,73753182904656193364926645),(1380,47830903496712),(1381,8389402711),(1382,35738154688537),(1383,1139534415481462938),(1384,5838905369),(1385,508967235931873297),(1386,1135039063399170237),(1387,508967236401635369),(1388,77380144848956864486310063),(1389,53332488675408),(1390,130299711848496),(1391,9335137994716412084412),(1392,68723839246368),(1393,51682885287958),(1394,563003285440069692),(1395,6308945945),(1396,279803768798014854542807146540),(1397,4575080794195117850661),(1398,307043285439372167850207330377),(1399,6510272534),(1400,5838725142),(1401,130298906689572),(1402,3006791),(1403,184665178586120209),(1404,53332153090070),(1405,9335097462319832539309),(1406,490936345016475718),(1407,27204004159657838140555282),(1408,68726859505751),(1409,9076798001593970114583),(1410,8449599694789079015572),(1411,252558206272996199300352745478),(1412,37480131907821365780660300),(1413,436896998047211552),(1414,4575301489820795904048),(1415,6912647209),(1416,77380144848956866029813934),(1417,454892702778163205),(1418,454914145738465353),(1419,56628204609558),(1420,1153060606586691772),(1421,391853302507315220),(1422,995412079304810661),(1424,463918595274121235),(1425,4094124070),(1426,56628137549862),(1427,495452590436966473),(1428,495452590638293065),(1429,47830433693704),(1430,9445872508950931742893),(1431,97309530816520),(1432,508962289807368260),(1433,508962288800735305),(1434,20771215885574268217015515326938398724),(1435,16710631448),(1436,563017029335531597),(1437,1918569481602930360324),(1438,37936372719621),(1439,51682885287961),(1440,712735),(1441,391841756427231236),(1442,53332421533776),(1443,62127776063527),(1444,9445746396615621009568),(1445,307043285955912527111399260236),(1446,563017029805154349),(1447,10256777042040268718098),(1448,7382720599),(1449,901142),(1450,30830486416546749686530052),(1451,382851053470777349),(1452,3505273228957730586668),(1453,382838957635182617),(1454,1022438075987951764),(1455,53332622811168),(1456,9482747966750479745108),(1457,30829305680793252013326340),(1458,18611443528643608144297878235021197316),(1459,8412679160296561352741),(1460,27203967239144242988359686),(1461,68726725238869),(1462,30224768984008543076139012),(1463,222104771739692),(1464,508967237542551600),(1465,436896997912944708),(1466,60480052051990),(1467,6912647215),(1468,454892702778335252),(1469,116551789518869),(1470,954796109908557849),(1471,3542193746401240399948),(1472,247606143699950350403966746630),(1473,7449518127),(1474,139101174472756),(1475,67077793480783),(1476,47834259382345),(1477,37480242588286357860892692),(1478,1918569482702643314692),(1479,436871705521192977),(1480,13503521126143398363185),(1481,463922444504473622),(1482,963883583378350217),(1483,9076870068535266394247),(1484,30830929165428868883472390),(1485,37783433332423693793853471),(1486,382835107062530056),(1487,51682885648409),(1488,16711688244),(1489,56628070391816),(1490,1071984270166507591),(1491,216195324652494865),(1492,954875284611965077),(1493,5132053817309384835312979542450201),(1494,391851653038546966),(1495,14647264289761727758386),(1496,51682885648403),(1497,35737349382169),(1498,5839044633),(1499,1121520016099434630),(1500,103907405889556),(1501,3394583752918373408805),(1502,6912925737),(1503,328789163828871193),(1504,55531914371117),(1505,1842007985816510510),(1506,56631157776457),(1507,2398315446753254703125),(1508,309518561313305554164793163820),(1509,508963389520404553),(1510,495452590168531017),(1511,508960090381541449),(1512,34156176249234388490338350),(1513,454910297112125460),(1514,255033179472752825838554259477),(1515,2140029502324100751364),(1516,17593863929875),(1517,27204004159657834113449988),(1518,222852783928994738480156295172),(1519,8301904120267162320926),(1520,14647174208971610841094),(1521,33852284353152725176074256),(1522,67077122302031),(1523,30226244885681618611650564),(1524,68725584339012),(1525,563005484866117705),(1526,56630956449865),(1527,454899299512557576),(1528,382819713698390024),(1529,184661330094096391),(1530,454917444138770437),(1531,33551455035462749084246022),(1532,436891499951816712),(1533,3726683708984293662752),(1534,1787946645930016772),(1535,508958440778506319),(1536,68727060930641),(1537,563017030879060045),(1538,62128782958640),(1539,360328106927792153),(1540,1787951594671849476),(1541,17531121683047830522052612),(1542,62126769537065),(1543,15053106176229332729888),(1544,68726724976693),(1545,309517654139239919536151314476),(1546,1783487582295244844),(1547,68727060570157),(1548,62129789599789),(1549,563003284097769497),(1550,4575224926977527496780),(1551,51682885648391),(1552,77380587593330981982445756),(1553,1157564208629153856),(1554,52232104517700),(1555,6308945951),(1556,12953264180),(1557,7584145467),(1558,1368086),(1559,67627347927078),(1560,62129319952422),(1561,33551012273072582468943916),(1562,4575080794195117850668),(1563,292766964685094953),(1564,414377899861377029),(1565,508950742452011053),(1566,508960090515800137),(1567,12952436760),(1568,633898145016036473604085645471),(1569,1139543212782469326),(1570,88255274563517779733061636),(1571,1139534415615606988),(1572,224306680922183),(1573,2619671858843062804484),(1574,77380587593330981445533873),(1575,77380144848956864553672879),(1576,1842020077893992452),(1577,123616465476733266517180420),(1578,52232909922372),(1579,15435472937),(1580,441403896880578610),(1581,68725315878991),(1582,490917101146767368),(1586,9445602264933595349041),(1587,6912794646),(1588,4575080794195117875246),(1591,7584071727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691592,get4 s2691592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df24ebc65102d1 0x59c45c4aa193de 0x19440b482489173 0x8cc0a583c9183e) (w 0x159c51348b99172 0xa5414785a10c42 0x114c226870b09ae 0x289e23d814b07c2)) (q (w 0x2d405e847b1171 0x18b41c087810ef6 0x1f6c21683108c5b 0x1b1c0568aa10c5a) (w 0x2a943b243118ede 0x24a2316c5610ac6 0x28da363c6130b76 0x8cc21480e501ba))) (q (q (w 0x9da45cc4c90792 0x211c07783810572 0x275245cc3111172 0x18b431449d58176) (w 0x275423d80bb085a 0x22e405d88470eea 0x5a2188c311015a 0x1dc2216c65101c2)) (q (w 0x2415a43118622 0x11ec4418aa48c5b 0xf245e9877d108f 0x141242fc3c910be) (w 0x20f43c881ed11ca 0x131c21781010206 0xfbc1ef85db0a22 0x220e3ff83170572)))) (q (q (q (w 0x220c400823d1031 0xe045e985fb10be 0xbbc0b0423d8792 0x155c24388ae90bf) (w 0xae42158276890f 0x13a211ec23d0702 0xf7c2174883838a 0x2c52457c31707de)) (q (w 0x67412a48b9944e 0x114c22683790672 0x110a0cecbcf07c2 0x114189817f0706) (w 0x1e440f685050a06 0x211c0808103107a 0xae41f78511098e 0x1df2080c5db062e))) (q (q (w 0x4043bd87811172 0x4061c0823d115e 0x1e040ce8b0f1001 0x8f2080c23d0202) (w 0x1dbc080842b05be 0x40e0fd81688203 0x2b418881010ee1 0x4060a28248815b)) (q (w 0x6765a88a351149 0x2ae055844507b9 0x28820f6c04d0321 0x175c174423d8bba) (w 0xb7e2ee8a6284ab 0x2ffa174c1751649 0x262c59a438386d2 0x1116213877a8887))))) (q (q (q (q (w 0x20f63ba80d90852 0x20f4423c26d0ea1 0xdec281483d815a 0xc5c1f7842e914b) (w 0x1a0c18e8192915f 0x23ac27385310286 0x211a45cc2070596 0x2b441e876f1636)) (q (w 0x16c07f483d8d12 0x22a510c12913ab 0x158c5aa408b907a 0x6f42c5483d8aca) (w 0x28de57a856e944f 0x2c642ca8573054d 0x13840af82ef0776 0x174c28784c7065e))) (q (q (w 0x9321ddc54b0c62 0x4b43a845958292 0x2e45a1842894c7 0x1dec3a88429848a) (w 0xc4618b808b0622 0xf7c21488af0eb5 0x1bdc1cb8c068853 0x10a43bd46f79172)) (q (w 0xc460458311015a 0x1e0c188826d0159 0x4a455d87368623 0x2c5407e844b023e) (w 0x3641c0881f08e2 0x22be11c86aa8853 0x10a602f84290ef9 0x121419c83971405)))) (q (q (q (w 0xde4108881f0d0e 0xf2406c877d0f02 0x109c3ba87510852 0xc44045826d0ede) (w 0x121437b4211815a 0x131c2888781103e 0x17c4b7877f0776 0xf7c06c84270eea)) (q (w 0x1d441c085c90792 0x2b4188808b0ede 0x22e056826d0422 0x1e0a056cc2f1059) (w 0x18a2045c6890116 0x11ec44888991072 0x476194811c8423 0x24a2045c0070115))) (q (q (w 0x716263832f038a 0xc462e982a71309 0xca62dd85b30c2d 0x1dda1c0c14b10f5) (w 0x8dc12643bb8116 0x10a62f9871a846f 0x21da344c5730b39 0x268210cc2c90432)) (q (w 0x2c2c25846f7851e 0xafc08182c0903f 0x21de03c811a8207 0x144c250487b8936) (w 0xb5443a44a1898e 0x40a43ac1511626 0x8d412548b98ca2 0x189c33b8b2a930b)))))) (q (q (q (q (q (w 0x20bc5da82f904c2 0x2e945da467781b2 0x30b406c8b530ac2 0x2b443b84aa181b2) (w 0x2b8c41c885495eb 0x6bc1614b0b91ae 0x2c2a58ac295049e 0x1d42585c47b01b2)) (q (w 0x2d1c0ef4af595ea 0x19340ed8a190ace 0x279c1cf829f0d7e 0xf41fe4b1988f6) (w 0x22ca58fc0e504be 0x1b1a547c835151e 0xdec1a04487890e 0x2c9609d8aba8d8f))) (q (q (w 0xd0238ac14b0e29 0x36457742eb85d6 0x27960b689e4966b 0x1dea5a1cbc70325) (w 0xf3c1fc4b55883a 0x2a3a5e3c485174b 0x302547c6ab0d3e 0x3052060c5010cce)) (q (w 0xe5c2c7858d0a7a 0x92229ec6e110fa 0x2ec2333c0c1003a 0x82c39d4bb187a2) (w 0x1d343d5420b840e 0x107c57a420b8416 0x219431383708e77 0x27f607289fc97ff)))) (q (q (q (w 0x38a5ffc23317fe 0x189c0b683f10ca2 0x2c8c51a89e704ba 0x21944f7814917fe) (w 0x1cec3bd46278466 0x1c2c05787328e77 0x222a385c5d10702 0x3102333c2330cce)) (q (w 0x185c2d885f50aa6 0x22c39d877697ff 0x30562e7832e8e77 0x71258bc233162d) (w 0x2c5a0e2c54b0a1e 0x29cc2744c1f81b2 0x31062dd896694e7 0xbaa46ac2f711a9))) (q (q (w 0x13ae54a84eb0be6 0x230262fc2670ee5 0x16f429883ed0596 0x16a45798a929183) (w 0x174438587310b7a 0x185a579c14b08d2 0x2bcc1468aaf1182 0x11a42e88381015e)) (q (w 0x1c841c2859a8703 0xa41f643858766 0x23dc1ba402989d2 0x25d2460c2a512fe) (w 0x4f41a74af382de 0xd0406c8af10f0e 0x21cc2f982b910b2 0x1d4c09b834e90b3))))) (q (q (q (q (w 0x17cc13283411682 0xaa4557855110e6 0x13741f64af188d2 0x21cc2de85d1135e) (w 0x47c02c86b487db 0x36407c8b1b01f6 0x1744399871089bb 0x1ad643985bd0552)) (q (w 0x17ec5a0841b09b9 0x1ad405784690afe 0x2abc2a8885915e2 0x135a26ec4690552) (w 0x6aa388c14d05aa 0x17d4099822115b2 0x1cce291854b0b76 0x13aa42cc69f0e49))) (q (q (w 0x3645d644eb8e66 0x42a399c16f05ee 0x29e08d8119014e 0x15dc0be830f0a19) (w 0xc3e39987e08237 0x21ac10f85bb158d 0x2b1e28f854b152a 0xc4256cc41f0ec9)) (q (w 0x31a44d94af1965a 0x3844f38bb10182 0x2eb611989fd08f6 0x31860d2821d0045) (w 0x2d92092c1250ea1 0x22642d081dd0e22 0x18945d888230c52 0x1dd42bf876f08f6)))) (q (q (q (w 0x1aa402b8bee96cb 0x7742b787230c8e 0x208c31488991712 0x2bcc4188bb101ca) (w 0x2d943bd4bef93ce 0x4943b64b658efa 0xdbc51b8304824b 0x96c44884f303ba)) (q (w 0x394411862910fe 0x15fc182c47b15de 0x28de3bd8b65062e 0x1e7c46082f7157d) (w 0x1ea416582e705d6 0xaac15481c50052 0x21ac2dd85bd0be6 0x7162a585d1152a))) (q (q (w 0x272e23d89cb1529 0x9244fe89e706e1 0x246a1b8c2331762 0x31342cd48c19182) (w 0x259c2f386210ac2 0x230623d854b1182 0x72e04981cb0045 0x179c0d5865d0c41)) (q (w 0x1dca32ec96714b6 0x112c256838b1182 0x230651b847b1396 0x179c4fec47b0c49) (w 0x2bbe1468370957f 0x1cdc03c8c610cba 0x4bc3b7891b0eda 0x12b4257838b023e))))))) (q (q (q (q (q (q (w 0x112c2a582d908f6 0x72a16cc9cb08da 0xa9c03e83b7043a 0x1dc448d876d0e6e) (w 0x233408f8127025e 0x6aa0e5c46d0896 0xedc03c815d18c2 0x246c3b6873714e6)) (q (w 0x47c093812f0ee2 0x296c2dd85bf119a 0x11b416c81cb12ce 0x174446089cb0896) (w 0x72e3bd8a370a96 0x1dc414687150ef9 0xc4a16cc5310ede 0x14bc282850302fa))) (q (q (w 0x1ea432ecaf50846 0x1eac3ce894312fe 0x1c2c3be471587de 0x19744bf470b851a) (w 0x1c5438587af0e4e 0x179c23d86210ac2 0x184c2db85bb0b7a 0x177c2e883ef05b2)) (q (w 0x1dc216cc1cb131e 0x1c6c2de876f0e16 0xb644c785d10676 0x1ec01142d98396) (w 0xaac152897f1332 0xe2c3de83a50e7a 0x47c3b9834106e2 0xa3423d84af095a)))) (q (q (q (w 0x119c236876f131e 0xb660e582d90896 0xe962e88abf0c2d 0x70c2ad465d85b2) (w 0xd1454e87bc8387 0x208c26a84d30296 0x1c2c574880a8e17 0x1854298855b035a)) (q (w 0x268c41185e70b42 0x11ec256847b0c4a 0x1c5633d87508e17 0x73c04980791235) (w 0xac431285e70c2a 0x49438a8223058e 0x12b408f838b04ca 0x112c236870b095e))) (q (q (w 0x11ec3b785d10cba 0x73e3b981cb05b2 0xa343b78c0d0f01 0x287a111c1cb039e) (w 0x174425782d98896 0x108c3a8465d88f6 0x112c5e787750e17 0x4b43c0871b874a)) (q (w 0x72c0e782230cba 0x88e4c78770839f 0x1dbc111847b15dd 0x1cf62d188188e4f) (w 0x72c3c048c19286 0xdc45d68626919b 0x1c9c32e437188f6 0x163c1588c648c4f))))) (q (q (q (q (w 0x112c2d885310aae 0x1e7a32ec39f179e 0x309c3c3865d0846 0x2f3a32ec11f08f6) (w 0x197216cc47b05b2 0x3bc04585fb06e2 0x22c13288488cbb 0x9962e8865d05b2)) (q (w 0xd0232ec16f1861 0xe9208dc00f0236 0x11c59743a58e4e 0x50c0ae83310046) (w 0x1e425085130612 0xc263ad834105ce 0xc2458585130ee9 0x47c23d865d0efe))) (q (q (w 0x1c5425681250716 0xe94225846708da 0x9943b782d915ea 0x73c0e585d10f02) (w 0x496313872708f6 0x1dca0e5c90f0eb1 0x5bc5ba4125824a 0xa34606876e839f)) (q (w 0x137a132c125119a 0x108c3ba42d98ba2 0x231c096871a8613 0x49413288cd0ede) (w 0x158c0e741258ef6 0x9960578b1a839f 0x1dca1d2ca4713d1 0x128c092846d8c66)))) (q (q (q (w 0x22c2fd837089bf 0xdc63c08c2901de 0xb5602b82d51319 0x4942ef83710c81) (w 0xdc626f876f0946 0x3142313c2011085 0x20cc58f47159762 0x1c565d886550e2a)) (q (w 0x45cc88231121 0x159419c899f0e2a 0x137c3c047158c52 0x27a45e787148e37) (w 0x1dbc38d808b0bf6 0x17c432686f88e2b 0x188423081f70402 0xe442b284ad0b1a))) (q (q (w 0x1dbc04585fb0e2a 0xf3c5cf47158e36 0x20f2393c3710ea2 0x22441fc803b019e) (w 0x53460384d30b4e 0x12b42c483a50696 0x1c54199839b0a6a 0x17ec38d87510e4e)) (q (w 0x1df43b783710116 0x2fbc18240cf88f6 0x1904067857f0ede 0xae425181250bbe) (w 0x33e3be847b019e 0xc1626f8a650961 0x144c0a189e10661 0x1d92198c2e70942)))))) (q (q (q (q (q (w 0xc243ba833101b2 0xc143c089430b0a 0x2d441fb83f905e2 0x207c58483cf0bde) (w 0x17ec25784b10716 0x33c3b784df0116 0x11ec5af430588f6 0x18cc3c04305860a)) (q (w 0x1394263852c8663 0xb2c298814309d2 0x1744b6858f0326 0x2262199c3170412) (w 0xd2c2c7898d0312 0x12b41bc89e906a2 0x268c2fd808b073e 0x128c092876f0662))) (q (q (w 0x4921d2c77308f6 0x1d42198c4a30662 0x11ec32e43f981b2 0x1dfc2898b0a89bf) (w 0xcc43b7875109be 0xdc406783a50eea 0x72e18283710396 0x27a2182c143065d)) (q (w 0x2d7c04585fb103e 0xcc421d89fc8663 0x1402198c47b095e 0xc9400b83d1009a) (w 0xbcc5b986f907ee 0x842026c9e908c2 0x1dfc442850f07e6 0xd2c18f821185ee)))) (q (q (q (w 0x22c2fd84ad009a 0x64a026c0cf0ede 0xbdc18d877f060a 0xc1441183f6860b) (w 0xe5436f89e71342 0x72c2e8804d071a 0x136067854b0ede 0x1341e7821107ed)) (q (w 0x19042118775019e 0xae425181250bbe 0x72c1988a630396 0xe5419c404d88f6) (w 0x18a40ee8a8e819f 0x279c33388b3052a 0x5e442c856e824b 0x3940ee88191712))) (q (q (w 0x20c444c86291046 0x72e2bf804d0306 0x1dc204dc09b0181 0x2f1409240c184d2) (w 0x4961198b1f1762 0x222c43281b51631 0x22c2fd87810136 0x2c7c0e58bb101de)) (q (w 0x26e02680c10466 0x3bc0c1808b0249 0x134060809b009a 0x5c171404d8612) (w 0x13204dc325063e 0x2c432a404d88f6 0x1343a84125816e 0x1382026c47b15ce))))) (q (q (q (q (w 0x1a220e5c35906ae 0x2ee2108caf1042e 0x17445ae861b015e 0x13743b142178b76) (w 0xe043b143058eb2 0x107c56886310eaa 0xc6e17b899c8613 0x13440087a50fb2)) (q (w 0x1d9457987628663 0x2ed21b8c75b0eaa 0x1ea43cf838185ee 0xe945de877e874b) (w 0xdc6198841f06e2 0x1344008bbd0f49 0xdc61b8841b074b 0xc16318804d0609))) (q (q (w 0x1d521e7c41f0749 0xf3c3ab8ad9161e 0x7143ce43cf874a 0x1e343998794838b) (w 0x1f3458b87ae87e7 0xa41a782ea87ef 0xfcc1fb82ab027a 0x2d041e780d9038a)) (q (w 0x106c2f985bb155e 0x17442a58a930b7a 0xe94318837108d2 0x1f0c3998758838b) (w 0xaa420f879d0f9a 0x106c3188aaf038a 0x7161d283710a96 0x11c41c28337097d)))) (q (q (q (w 0x47c15e862503e2 0x18c4557828d057e 0x152c54985f30bce 0xe941b884690ba2) (w 0xbdc44441c5838a 0xd3e026877a866f 0xdc649a848f0e79 0x1e72014c8830051)) (q (w 0x2f2c3d3438597be 0x25c424343a58f56 0xf3e25f84c10716 0x34c2388b27070a) (w 0x107c3aa88c10ac6 0x1e743d58635074a 0x14b42e887a90f3e 0xcc423485df038a))) (q (q (w 0x1d9c5e58762870b 0x2f2c3e543a5883e 0x26ec25f43f38f9e 0x23045e580d308e2) (w 0x234c1c587810746 0x11a417b83f3074a 0xcc40e2877f0eea 0x4dc1e743a5870a)) (q (w 0x158c238848f164e 0x174420f87671182 0x1d6a09bc469009a 0x58209bc137083e) (w 0x13040b883390cde 0xd141bc8b2709f6 0xcdc59088d30596 0x5862b18b5105ee)))))))) (q (q (q (q (q (q (q (w 0x1e040b08c1f0f61 0x5843ac4137826e 0x1f3c3e18161883e 0x14b41d2877f026e) (w 0xe1419885df038a 0x2f2c0b087ca826f 0x18d43e687cf0f86 0x7142968385026e)) (q (w 0x1e0209bc3310bbe 0x11a443885e7105a 0x5860e28331026e 0x1ea440482650d69) (w 0x11a420f87650fba 0x99416c43858662 0x1ea43ee8765070a 0x11a4154841f02c2))) (q (q (w 0x12fa09bc1370662 0x34c238878b0276 0xe2c1d1873f1182 0xbdc20f875911a6) (w 0x1e743e687cf0f86 0xcc423481c5026e 0x158c17b895481a7 0x1e743e687cf0f86)) (q (w 0xcc40e280d30c6a 0x4de55586d081a7 0x2ef43d589570f4d 0x13da0b0c1c505ee) (w 0x14dc29a8957033a 0x1f6c261856310da 0x7140b0879f0fbe 0x2c9c2d0882c82c3)))) (q (q (q (w 0x9963d5819d8ac6 0xe5c0b8802117cd 0xcdc469893b0326 0x5c617b8b2100be) (w 0x1a440de81310585 0x2b5c1a48339138a 0x25640b88ad316a2 0x1e0410383790ac6)) (q (w 0x22c2fd826506e2 0x64a098c4c9009a 0x6e41d382c300fe 0x1ab44e286e9037a) (w 0x256456b83490706 0x1f7c2b1820716a2 0x58426481310f3e 0x34c0e2804d0bf6))) (q (q (w 0x18d43b9407f8efe 0x1fc20d834e81a7 0x4c620f834e80ff 0x16b20b0c2630ee1) (w 0x2ca45e2861f07e2 0xd844b741718986 0x71412c8170838b 0xfd427a417192ea)) (q (w 0x106c3ad41c58b42 0x4c43b1817104cb 0x6bc4ac4171869e 0xcde6338bb48663) (w 0x5c60b8836181b2 0x35e06b82ff07f9 0xbfe23484eb08f9 0x188c2d08b2704c9))))) (q (q (q (q (w 0xbfa132c7670ac6 0x71443c42ff8c62 0x1d9c2b18835105a 0x1fc1a782ff0262) (w 0x9a43db41c582e2 0x13403f81c50ec2 0x67413487bc86e3 0x67413487b0833b)) (q (w 0xdc417f81c50846 0xbfc132807f02e2 0xd840b8807f06e2 0x1cea0b8c77f00ff) (w 0x2a840b8404d809a 0x1341a78131060a 0x6741f68772833b 0xd3c2348631165a))) (q (q (w 0x177c13e419d809a 0x67415c8131038b 0x9960988750833b 0x4c43a887891655) (w 0xc42098c19d015e 0x2a84132419d92f6 0x177c098852f02e2 0x676153819c8263)) (q (w 0x4c61a7841b0261 0x132132c1a915e1 0x66a17fc1310cda 0xecc2838b9504a6) (w 0x2bc410882210ae6 0x23c428d85d10c2e 0x18c42348b2d04ca 0x16ec13783108423)))) (q (q (q (w 0x23c428d82110b6e 0x18c42348b2d04ca 0x1341a7817107de 0x9a43a842118262) (w 0x15ba110c04d0262 0xaf4354872d0406 0x5e4146869d0d4a 0x8c411c81dd0332)) (q (w 0x9745a9848b007a 0x2a844188bb504c2 0x5c427685d101b2 0xbfc0988183009a) (w 0x19dc3ba403d8442 0xf405784ed0f02 0x60c0b882110442 0xf61a7841b0262))) (q (q (w 0x11a44c780d305b1 0x4c601e834f009a 0x15542ab811b0355 0x16c42db85f50be6) (w 0x1dcc26382a910e2 0x4c406280c901a6 0xf41a7804d08d2 0x107c0e2404d82e2)) (q (w 0x1361a7804d0572 0x107c28a8aa10ea1 0x5c401e804d069e 0x2042026c783007b) (w 0xf440287ad1136 0x15c21640d3884a 0x2c3c3d8411b8326 0x1e6a098c7dd0f3e)))))) (q (q (q (q (q (w 0x1eec3ab87b10e66 0x66623d88c082e3 0x1ea43aa892111a9 0x2b443b241c587de) (w 0x1d820e2c1c51136 0x71440087a50e66 0x34c0b880d30262 0x4c6511820e81a7)) (q (w 0x5c64068bcb1029 0x5c20e2c30901a5 0x34c0e2841d007a 0x5c420e881082e3) (w 0x1f820b8c0d3007a 0x34c01e8171083a 0x5c420e87be82e3 0x1d52069c03d01a6))) (q (q (w 0x1320b8c7ad04da 0x1e92069c0d3108e 0x34c39982f711ae 0x132069c7750efe) (w 0x3f2069c0d3083a 0xfe43a8805f025a 0x5c65858170838b 0xf40b881c50ee9)) (q (w 0x34c28b842515ea 0x64a069c04d0ef6 0x81c4c6868309a2 0x37408d4171873e) (w 0x20d4119873101ca 0x1dc40a582070eea 0x34c3b787810efa 0x39602f8ac881bb)))) (q (q (q (w 0x298c3a887b50fbe 0x34c06e826d0ede 0x2bd2069c77b009a 0x37602680d318be) (w 0x13406e82730ee5 0x34e026841d01a6 0x3760a582d109ad 0x101208dc5711301)) (q (w 0x540c641c5878e 0x8860b38c0a8423 0x2812134c34d0a89 0x8cc05880b70442) (w 0x141448c850284db 0xbfe01e877685b3 0x22c3bc43058116 0xd3e2e7855a8613))) (q (q (w 0xd8607e8a610649 0x1dda17fc2ff0ef1 0xde617f8371880e 0xe0e09481230e71) (w 0xe0c3c581210e7d 0x1d0457b879e8243 0xaac2d84383922a 0x290a1c2c5530557)) (q (w 0x15844b443a585a2 0x126425f43a785e2 0x244c44f879e879f 0xfc62b18b5287db) (w 0x11fc1f9c5650c51 0x3f400980f887eb 0x2ac450986aa87ef 0x3fc0188a2e87f3))))) (q (q (q (q (w 0x140a1feca8701f2 0x10b62ed84c70a22 0x69e0d381a9045d 0x20da080c29b0201) (w 0x113c19c443b8a36 0xc400b898a88c3 0x3e407f83e907ca 0xcc01a84f8890f)) (q (w 0xb02247ca3101fa 0xcc47444dd936e 0x9841fb80fd0472 0xfde4ec84dd04ba) (w 0x269a199c3a30665 0x144427344dd8736 0x22c01e87e689bf 0x3742d38bd289d3))) (q (q (w 0x28740d9818c81bb 0x152c60a44eb828e 0x145e2b0885c89f7 0x124a296c34b1429) (w 0xbd418f45359096 0x2f44de4537950a 0xf922b8c233016a 0x37230fc0b5079a)) (q (w 0x14e441040dd8176 0x29ec27a4667859a 0x14c445e466d89ee 0x19de2f487008cdf) (w 0x199a344cb490625 0x2e4328466788b2 0x7a42bd46b58166 0x2e72368c5090a06)))) (q (q (q (w 0x1154256470180be 0x30142b288528e2b 0x1c9e05886468e37 0x12ca398c84f07c5) (w 0xc3408d473b88ae 0x1cf60d2857a8237 0xd823aac05f14a9 0xb0a3abc47100be)) (q (w 0x19123b0c1bd0366 0xa4c11046458096 0x40405880b70f0f 0x8cc12f88651152) (w 0x12bc1b483a88f13 0xd1417143a98966 0x1e761c78aec8f37 0x137e2e584c709bd))) (q (q (w 0x93a3d4c49d05d5 0x12ca3d6c1b1035e 0x22b2051c4550146 0x114c4c543bd877a) (w 0x192c22d86028f5f 0x1ec6087853488b7 0x8823dbc055064d 0x8245d347bb8472)) (q (w 0x1efe1cf85888f7b 0x1a223f0c2010b1d 0x131c2168505008a 0x1a262ed84270a22) (w 0x140c28280451191 0x86c4bf8c4c808b 0x46e2ee811a900b 0x19222a6c54d0bfd))))))) (q (q (q (q (q (q (w 0x3fa40ac0550096 0x6602780870032 0x26e2043c56312b5 0x151e50685470ada) (w 0x151c1fa856717a1 0x135e26984d70372 0x20122a3c6bd1501 0x7a428448058c66)) (q (w 0x177418584c70a26 0x26c20f4c5790af6 0xb3427f45098906 0x46e287811a89ff) (w 0x18842bcc36f063d 0xc8a40cc47f071a 0xd4183481f860e 0x12b2419c31f064e))) (q (q (w 0x271a41bc47f071a 0x27457f483d8172 0x1a041f14849887e 0x213e09682be9097) (w 0xb0226cc1b509b1 0xfdc42788598362 0xe342404883825a 0x131c28a8132910b)) (q (w 0x9c1af82ee8267 0xd7e32b8bd2804f 0x219232bc0b70e4d 0x1c9e48680b7002a) (w 0x3ea246c1650919 0x1c642a143ed87da 0xcd422e45438c9a 0x73412b445d88c6)))) (q (q (q (w 0x7362eb815d09c6 0x1de2231c5d7153d 0xab412b4891800e 0x1db2156c5d702ba) (w 0x14543b7489b8246 0x1d74045875e8a2b 0x23061848776915b 0x23263d0808b0f45)) (q (w 0x4fa466c8910eed 0x1fea09fc5d702ba 0x253a46ac7ef0116 0xb4445a48939126) (w 0xdcc21b8896916b 0x189431181d90b06 0x17a45448351057a 0x29a0ecc2971076))) (q (q (w 0x29e0d3822f03c6 0x13ea0d3c5590555 0x78e2a585ff163a 0x181438b83511129) (w 0x181c21b85e91076 0x217440e83730bd2 0xaae07882be845f 0x240a2acc83d07d1)) (q (w 0x28642fb471793a2 0x6cc30245f79722 0x2bf20d9c299057a 0x181629688bd0692) (w 0x1fa41ec0d904c1 0x173c172407f89da 0x21ee09d887a85cb 0x2b1a44ac6331841))))) (q (q (q (q (w 0x16dc21d49038b96 0x1cc616887308877 0x8da489c5d714e5 0x3bc1f642378162) (w 0xa62ea802887db 0x1f02199c1830665 0xb623e0c76b0176 0x7862cc850503c2)) (q (w 0x16b22ccc29907ed 0x6e445446cd8d9a 0x116a48ac29b111a 0x116e35386f90bd2) (w 0x2f6237cc4550c0d 0x15402586550d0e 0x80c1fb49199392 0xa0412e49358582))) (q (q (w 0x131c28988508503 0x260c4b348518bba 0x250e2e786330a96 0x57c0ad811d03c1) (w 0xcbc26385dd0a06 0x4762eb850f0bfe 0x14e02980b901f5 0x786045803d0fd5)) (q (w 0xcbe1b5836910a5 0x1fe3bb807f0f09 0xda6192879b0645 0x2f4a1b5c4990f31) (w 0x4ac3a7479b8176 0xcec004881a8e9f 0x253e26386d114d6 0x255e06c847b1725)))) (q (q (q (w 0xf941e583cd0d01 0x1c9c4eb495b87d2 0x24dc443834092d3 0x112c29686170be6) (w 0x269432087b30966 0xc1c5c8857f1326 0x1ab436c872d0686 0x5e434e86a30d4a)) (q (w 0x2c8c51a89a902ca 0x128c3c282a10506 0x2cd414682b90bbe 0x3544b481b11346) (w 0x27641608a191106 0x14b6276812d109e 0x210c32584570c05 0x217414889a90bee))) (q (q (w 0x2864276852d0bd2 0x4b416081b11346 0x262a296c77f109e 0xb441f48bd306a2) (w 0x1ab63438a748d4b 0xf3419c8679169d 0x1cea36cc5ab0796 0x11e42398339134a)) (q (w 0x2f044464479981e 0x1a9c49f472d8a82 0x1cee22588bc8d4f 0xc9a3d9c53f1805) (w 0x972167c2cf1292 0x1ad43574883923a 0x2a942b08ad6910f 0x15145b5491d873e)))))) (q (q (q (q (q (w 0x7422a2c71f0672 0x112c337471f804e 0x12b41a48602926f 0x18cc030493f88ae) (w 0x8b41e0806680c3 0x8b629d87e080cf 0x7123f0c4750c95 0x25264808bd305e2)) (q (w 0x2b3406881230b31 0x254e06a89528b33 0x48c49a496992b6 0x6c4619493581a2) (w 0x268c4f38b5f0962 0xb0415f89f11322 0x1434295496d824e 0xecc390859d06fe))) (q (q (w 0x23d4030834103d6 0x15442db85f30436 0x21ac1948af104ca 0x11a4557841b10e2) (w 0x13d2030c2630552 0xd2c31f41eb86da 0x5bc4fa86228437 0x99601e878484c7)) (q (w 0x14f2154c0cd1505 0x7c353434b8c92 0x131c28784628a1b 0x7be2b981ee88c7) (w 0x14f62f882390509 0xf9231fc23b0f75 0xeec3c246a788aa 0x2ddc50286aa8f77)))) (q (q (q (w 0x238c26387f702de 0x2d9c0a485cb0bd2 0x23f408082930286 0x115405d85271116) (w 0x13f411982710f46 0x13f618487848293 0x1e0421087770292 0x2c420a4c4151742)) (q (w 0xb1c15882b30a9e 0x5260a487748567 0x1e12293c99b1421 0x10543af88ad1596) (w 0x5243ad884507be 0x5263ba844504e6 0x77a139c7271335 0xa4c4d644459432))) (q (q (w 0x1e260a58788908b 0xfa401084d114f9 0x22ca2fcc8650bf2 0x29741fe487182e6) (w 0x238e51483e487fb 0x210a47ac9110eed 0x6e412749118e5a 0x1fda4b8c29b111a)) (q (w 0x13a43f941e183c2 0x25ee182877892eb 0x2f224c0c34d1459 0x18e42bd498388ae) (w 0x10ec0f18a948c73 0x78c481498f8266 0x269e022859c9207 0x57c49444bd897a))))) (q (q (q (q (w 0x228c2ae82ef09c6 0x6940be83130676 0x131c16c85050a06 0xc4e05b8bdc82fb) (w 0xd5c31c859f0af5 0xb40d282ef0676 0x172c47581bf1252 0x6fe2e58902805b)) (q (w 0x24121abc28f16b5 0x2e0231cc05f025a 0x1f52451c24b0162 0x1e843f6874312ca) (w 0x1ddc04587f291d7 0x241652f81029207 0x1df24d6c2990d61 0x26e63ba89b781ba))) (q (q (w 0x1d424dec06f0ee1 0x3743b749b99372 0x272e4608784938f 0x9724e8c55f1379) (w 0x18ac0df49e18196 0x904062825693d3 0x11ce2398ba493fb 0x15c2502c92f1825)) (q (w 0x22cc12685718072 0x96a506c233106a 0x15c6119825d0ae2 0x176c4d384b90d11) (w 0x9824d3c511098e 0x30da50ac25d0c7e 0xc1c1904a1f8466 0x288e14b8a1e8643)))) (q (q (q (w 0x137a3c3c29b0f0d 0x288c3b749339266 0x9d459b88470ee2 0x24a410f873c908f) (w 0xb443d0421f8b96 0x27ac258473d8f3e 0x106421289ca8f3f 0x231a20cc751108e)) (q (w 0x1dba212c76714c6 0x82c160427584ea 0x64a090c1210ee6 0x704038420b8412) (w 0xb02047c095011e 0x2a943bd40958e9a 0x17bc21b86248383 0x5f4316881a8e9b))) (q (q (w 0xfcc370462d898e 0x17bc29a43f39422 0xbe4242865e9037 0xcac40e88bb0f66) (w 0x12f44d3465f9636 0x18dc28884c70bb6 0x9ac0df87850a2e 0x3bc21787710c6e)) (q (w 0x131c49944bd8832 0x224c4a745178a22 0xf7428b82510b8e 0x342e6862d067a) (w 0x1444263826b056a 0x94c2d843dd8bb6 0xa26144855508d6 0xc4430b857714ad))))))))) (q (q (q (q (q (q (q (q (w 0x11943068a248623 0x2a8c12882530622 0x2bec14482ef09be 0xad4006800907ba) (w 0x14442ed84c70b9a 0x464090400d84d6 0x183404785c70156 0x252055c4190976)) (q (w 0x25608f80710122 0x4863e2808b0f8d 0x25455180ab0d11 0x3c03682ef0482) (w 0xa2457d88c9008a 0xb6428281e703ca 0x2e5c5db837f06f6 0x5f4090842d098e))) (q (q (w 0x3bc21785e3001a 0x1734288826b0832 0x1d12036c5db0ee2 0x22c3fc87d712ca) (w 0x9c012809111d6 0x1b40af84df0596 0x23245db81e706f6 0x2e5c16c8505008a)) (q (w 0x178c006817d085a 0x1dc42e685db04d6 0x3bc2178511098e 0x20f2006c4bd0832) (w 0x21742b0850502ca 0x109c3f989030f0a 0x131c20c85db001a 0x10443bd400d8a22)))) (q (q (q (w 0x982006c00d008b 0x286c474406d9606 0x229c50589d9033e 0x158461685068123) (w 0x17a4195862305e2 0x1fcc06c87850a3a 0x3bc21789030832 0x238204ac0450832)) (q (w 0xbcc1e48a670e2e 0xfec28c841905f2 0x2ae20c83c901b2 0x1de2090c26b0ee1) (w 0x2543be84fd0156 0x97204ac045001a 0x150450a40ab8b52 0x13540a38a1482fb))) (q (q (w 0x1fa4055871102fa 0x1f944e5841901b2 0x2ae3f384270faa 0x254055826b0f41) (w 0x2d543b8800d008a 0x247a006c77104ce 0x3640068ba1121e 0x2563bc876f0832)) (q (w 0x2a942b0885d0f09 0x27a43c040ab801a 0x247420583170156 0x106404a83ef00de) (w 0x2e843b9800d0ee2 0x1de2037c1210ede 0x14ec4734095882a 0x2c2a055c25d142a))))) (q (q (q (q (w 0x3620c800d0bca 0x2520bec5650c95 0x360378775001a 0x1be210840b0fad) (w 0x67c50d868717f9 0x1f5420a87e483cb 0x10543ba406f80de 0x946426825a83cf)) (q (w 0x1de2133c00b0485 0x3bc0f3826b95ea 0x79e00682450832 0x34135c24504d5) (w 0x2a8a144c41901de 0xad628884c71262 0x10042ab88f11289 0xcf422482b510be))) (q (q (w 0x102c0f383170b92 0x171428884c70512 0x914121800b0152 0x4cc15740a9801a) (w 0x184c10f861b0c5e 0x16fc05483410aaa 0x131c2e4800d048a 0x188a054caa50a22)) (q (w 0x1b441ff85c70bce 0x2a942b085db0152 0x2a61448511098e 0x4b441380d512b5) (w 0x4b4257847f0eee 0x112c0f382710ee6 0x91420c80a911ea 0x4ce144840b001a)))) (q (q (q (w 0x183442f82670b8d 0x6941ff89290aaa 0x9142ed857b0da2 0x79c18b85c9001a) (w 0x144426382890816 0x2a655280a90266 0x1724315898f037d 0xa2420581e7062e)) (q (w 0x4cc054877a8267 0x702054c2890822 0x2a40d484110af6 0x2512054c2890266) (w 0x3bc208893d11ca 0x34144840b0832 0x2ec1f440a98152 0x6a646e82888267))) (q (q (w 0x79c4e380a90ef9 0x9c400684190352 0x16c42a9843a837f 0x92c225828d0c2e) (w 0x172405d823311e6 0x9dc31581a903ce 0x3bc0068245037e 0x6fe054877d0832)) (q (w 0x35432488151219 0x209c1f980cd0383 0x2ec479844d08a6 0x97407a8326843f) (w 0x87e119821f073e 0xc5c3e588c30f9e 0x99e2b686288487 0x70450886e10d56)))))) (q (q (q (q (q (w 0xfa20e0c0cd025a 0xa540e08453059a 0x92c41389a3051e 0x90c05d8233025a) (w 0x1e9c39e821e8383 0x79a10fc3170f56 0x340d480a9136e 0x704138821f0832)) (q (w 0x102c05481a9037e 0x106400681e70512 0x33406a88b88383 0x2c341f4421f904e) (w 0x20d2121c0bb05a2 0x90c31442779336 0xa3c15d86ab0ace 0x9340a8814f043e))) (q (q (w 0x9dc4cb82330176 0x93413881510f92 0x1ffc40180dd0f4a 0x6a405d81bf0382) (w 0x17ec20c800d0466 0x2a4144841103ce 0x37650889e68153 0x6a620c8ad10019)) (q (w 0x10620dfc0a90f09 0x706006814b11fa 0x2dc124878704bd 0x1e1411983d113de) (w 0x364006814b0152 0x106418b81c100de 0x108457c87e683cf 0x70403780d9084e)))) (q (q (q (w 0x1be0f38419062e 0x1e8c2af82710f8d 0x109c20c87f30fca 0x2a43c284150842) (w 0x1be03781a9001a 0x1ffc26f82cb10b5 0x2ec47e818b0286 0x1bc2138419001a)) (q (w 0x1be2108777012a 0x1dcc0068c1b0831 0xa6c3554095837e 0x1ddc4dc876e8153) (w 0x102c00680ef04e2 0x138a0c5c41900de 0x1bc0068245005a 0x19bc28884c70b96))) (q (q (w 0x6fc1388455154a 0x102c3bb818b0816 0xb63bc8045012a 0x340168ad10831) (w 0x222c13686aa801b 0x1dfa016c2330202 0x12643fa406f94e2 0x343bf40958f26)) (q (w 0x16c41a786168203 0x6a619e84288317 0x26e29985390135 0x221a0dfc10f1069) (w 0x241a0e0c17502ee 0x2ec2d485a7099e 0x1be416e88bc83cf 0x11d42f484550c0a))))) (q (q (q (q (w 0x120c4b6421f88fe 0x9de2e88a328487 0x12ba120c2410ee1 0x26242c64289889e) (w 0x257c45142af8ace 0x17a44978293046a 0xb663198384856b 0x256216ec16f1079)) (q (w 0xe5c19342f38372 0x31c3b843118436 0x95e12b8770818f 0x1dc2062c0c50ee1) (w 0x174c3b840c98192 0xcf62ec87708657 0x1dc21a7c5d70ee1 0x56c3b8423f847e))) (q (q (w 0x5760ae877082b7 0x9ea0afc15f0ee1 0x91413c427b848a 0x94e129877084f3) (w 0x1dc2153c2a70ee1 0x26bc3b8437f9386 0xf264378770870b 0x1dc2052c0a50ee1)) (q (w 0x9140ea43d190e6 0x95612a877083ab 0x1dc21eec24515e9 0x91401443f39226) (w 0x6760ce87708053 0x1dc2122c2450f81 0xab43b841cd839a 0x4fe09f8770855b)))) (q (q (q (w 0x1dc208ec11d0ee1 0x1843b843fb93fa 0xffe231877080c3 0x100616d88811625) (w 0x541f385ab120d 0x343f54017802e 0x3545f944298fde 0x71c1208256885b)) (q (w 0xb1c15882870126 0x24e43d8079022e 0x45e3fb8b771505 0x188c40e83730a69) (w 0x25cc19241c78bd2 0x266c07d4241865e 0x10be5598534850f 0x139221dcab30f61))) (q (q (w 0xc942d98165074e 0xb2c0a185310b1a 0x1cbc1d183330322 0x82402e89630416) (w 0x60c18b857f0bbe 0x6444b0832480bb 0xe9e05b85948417 0x1942224c2911359)) (q (w 0x2e6a231c22103da 0x1f9225ec2390bd2 0x2ea412b44cf8776 0x22544a1835b0b7e) (w 0x2e14319886b12ce 0x1c1424944df869e 0x16b4312843f0dca 0x19245af86e08a23))))))) (q (q (q (q (q (q (w 0x30d228bc0b701e2 0x11741aa83ad0252 0x6c2a183e70646 0x1c9c5898021002a) (w 0x2a0c4a886ed0dfe 0x222c43281b50d5e 0x15ac2b485630466 0x17c42f785e90b46)) (q (w 0xb841d683548a33 0x6f4042c369010a 0x6ee5e081b10376 0x6bc0db81b90109) (w 0x11740dd88a9029e 0x1bec37086c900e6 0x140454186610dd2 0x195c07980f10c92))) (q (q (w 0x17c428c80bb016e 0x158c11985e90bde 0x222042c56b0ad2 0x4d410683e9068e) (w 0x8400a801b00e6 0x193c3488bc30e4e 0x1c1c38686470d72 0x14d424981b50e06)) (q (w 0x187405d89070796 0x2142d685110c4a 0x2c3c0bb84f309e2 0x2b04459883515a2) (w 0x15ac2b485630466 0x2260458784810b 0x17e20dbc1e90479 0x17a422a83e90436)))) (q (q (q (w 0x7a646687828377 0x97a0a5c14b0e61 0x3172106c16d01be 0xd3436c4145828a) (w 0x24aa170c3e507d2 0xe7400c43478922 0x284432a820f00e6 0x1b9437886b30cc6)) (q (w 0x56c272401987a6 0xabc3f040738a4a 0x7dc5c1858c8a23 0xec11d80e68a33) (w 0x5bc4ce825b04c2 0x1476355892b0ce6 0x2602292c98b0f35 0x13544328a530162))) (q (q (w 0x135611984c3120e 0x21922a0c03d0ef1 0x103c3bd4553815e 0x4ac56d87448adb) (w 0x15ec56d875e8af7 0x15ee20484230966 0xf042cac67b0e15 0x2e3c23d87448b67)) (q (w 0x2c1405784b11242 0x16cc42b844b07ae 0x10241c583c10af6 0xec41dc83410846) (w 0x16440ca850687af 0xb9c2ea84a10bfe 0x6561eb832d0a42 0x22f422585531609))))) (q (q (q (q (w 0x14c41eb815b0286 0x1d2c4b88982865b 0x12c45ae812b015e 0x2b6c23d8b010896) (w 0x13843a8894b0ef2 0x148421185d5065a 0xb9c1e0838b0812 0xf5c0ad8143032a)) (q (w 0x215c4158778832b 0x108c5828595015e 0x1394298873b0812 0xf041c58521032a) (w 0x1d3c3b5419585ce 0x1d7c0958744865b 0x85a196c32d007a 0x7fc03984e10286))) (q (q (w 0x148417385d50a96 0x7fc23d87fc83ff 0xe2c25984b10896 0xf040ca832d07ae) (w 0x223c3bd84230812 0x65620d83b90762 0x1de20ffc41b0ef5 0x7fc56582178812)) (q (w 0x21542798812865b 0x3645858b3f11ae 0x85c23d832d0ed6 0x7fc29084230a96) (w 0xf459a876a842f 0x2cd408b432d8ef2 0x1d7a08bc233016e 0x16b404e81171596)))) (q (q (q (w 0xcb42f489151296 0x108c039823310ca 0x13042ff81ff0812 0x13940a185d509c2) (w 0x1ce29082e7042e 0x5bc0c78a5109f1 0x2fda08bc7a30fee 0x235c239885502da)) (q (w 0x204c2f48ae3127e 0x1dbc06c847b05ba 0x45c3a8803d062e 0x1394260814300e6) (w 0x175410b84e10bfe 0x1024290842305ce 0x1392039c1ff032a 0x1cc3c141179246))) (q (q (w 0x313c15341958842 0x2d043cb41ff8c1e 0xb9e01a8654842f 0x279a144c4750511) (w 0x11c41b0432d8906 0xa3c4c24361951a 0x162c0de82bc8763 0xe7c38a43b98406)) (q (w 0x108e0d788a887af 0x30ba239c0bb0ae1 0x12862b182af168e 0x13061668395063d) (w 0x19b2270c859057d 0x188c35485a10da6 0x15ac42e44f9946a 0x9840b989aa8a0f)))))) (q (q (q (q (q (w 0x20d20b9c0d50502 0x121a290c8b30072 0x95a243c3e9068a 0xbc4223455391de) (w 0x16461cf879c8af7 0x10022cac8190dc1 0x2a5c30d4401817a 0x13622d9c5e70b42)) (q (w 0x2eec39844d9837a 0xc9c1b384468b7f 0x137c18c8a1686cf 0x1d940b78b0f133a) (w 0x1d8c2e7854b0bfe 0xf7c165875b05a2 0x256c1b283408633 0x137e225846b08ca))) (q (q (w 0x17cc1ac86c70809 0x16c425f85b70b7a 0x16ac1f2844b07a2 0x18d4130825b0196) (w 0x177c13d45c5970a 0x172620987508b8f 0x173620d840f1181 0x1074026c04d0ef1)) (q (w 0x104c46645d3880e 0x10122ecc5d30baf 0x1d422edc5dd061a 0x10443b445d98bb2) (w 0x17662ec85d3115a 0x174c2ec84131181 0x1dbc39987d48bb3 0x23543bc82710116)))) (q (q (q (w 0x178e2ec85d30b9a 0x178c2f2c4110f05 0x3420887f68bc7 0x178c21487830116) (w 0x3a408545e38ba6 0x25fc03e8abd0232 0xcfc31a82c9054a 0x9c43b7407d892e)) (q (w 0x4662e987768217 0x1f2152c0bb09bd 0x155c2fa82b10426 0xa942d8861704f6) (w 0x18d4125828d12a6 0x22442ef80ef0466 0x176408c80bb0bc6 0x1ce203ec76d0b9e))) (q (q (w 0x47c0a0813d13aa 0x176408c80bb00fa 0x134c4a986a480fb 0xb4443281e702a2) (w 0x1492109c0bb0f26 0x79c0a885bf13ee 0xb4c5b142a585a2 0x2ab42b38085030a)) (q (w 0x16242c788b313b2 0xe2c1da85310e92 0x1c8425f85b11016 0x254c15289690896) (w 0x128c1258865051a 0x125c05d82330c6a 0x176403e8213027a 0x178c08c889106ca))))) (q (q (q (q (w 0x17343ba85d91582 0x17cc175802880fb 0x2b7c23e85bb0b7a 0x22841dd80d30a96) (w 0xa603e85cd0ef2 0xa4138804d11a9 0x1bf43ae40298bca 0xa34445804d96f6)) (q (w 0x18d423585510b62 0xb440f384d2810b 0x466560878d0f26 0x18d42d88adf0a62) (w 0x311c30e828d0b9a 0x164c503421380fa 0x311c16c85b1097e 0xa34109813d0932))) (q (q (w 0x1d4403e86350c3a 0xa404283791122 0x1de2042c0290bae 0x21401e8213880e) (w 0x101c13540298052 0x2340218068810b 0x70c0888113080a 0x4244cc83d906c6)) (q (w 0x15543be4043820e 0x112c2d8853109a6 0x1874146863507d2 0x1a605d83e70b4e) (w 0x1d244dd80430b8d 0x202c5608aad0f26 0x62c30b85570b5e 0xd0424a8acf0be6)))) (q (q (q (w 0x16c429884d300d2 0xfa41f3844b0b4e 0xa34014807d0c6a 0x17943a880bb0c3a) (w 0xf14021827a80d3 0x2b043c9813d097e 0x62c30b85570b5e 0x125456785f30b62)) (q (w 0x1f431a834108ca 0x187414685df0052 0x2362f285cd0ea2 0x2543c9813d097d) (w 0x16c42aa83591582 0xfbc31a808d08d6 0x2363a8861d051a 0x25623583530b61))) (q (q (w 0x12fc2d780430789 0x119456781a90b62 0x4f424c80950682 0x132408c40438c6a) (w 0x2b04034878c820f 0x1dbc021810709a2 0xa3404684c916f2 0x8cc05d88fd0c3a)) (q (w 0x1d442e6802900fa 0xc24021c5e506f2 0x10e0428043099e 0x104c184841f099d) (w 0x1a661480438086 0x12fc0f0837d1149 0x1fec3fc849b10da 0x34c3fa852f0682)))))))) (q (q (q (q (q (q (q (w 0xca42e68557034e 0x1dbc2db8aaf0a62 0x4f420e840702c2 0x11a41e885f3170a) (w 0x1d1203ec6350086 0x34c3eb87f90e5e 0x29c24d83410aaa 0xac4164821903e2)) (q (w 0xcac2e6840700fa 0x17cc5c28aaf0a62 0x58431a846907a2 0x18203ec043027a) (w 0x18d409e807d1742 0x10c0b040618086 0xf420e821680fb 0x101c3bb80610ef2))) (q (q (w 0xb443b140618eee 0x1cd44be83270666 0x227c195875b0ece 0x3f4068876c810b) (w 0xe22046c89f010a 0x1ec0d540d38ac2 0x4fa011c33b0046 0x2664011815d0e3e)) (q (w 0x2e1430a85bb0bea 0x23843be407b8656 0x5bc2ed877e820f 0xf1c12e825b0196) (w 0x1dbc3ba81070b56 0x18403e84b50896 0x118c35741078b9a 0x100c0698b528213)))) (q (q (q (w 0x29c03c80930196 0x12244254079858e 0x98441885ab02da 0x3443a8409384ba) (w 0x1e4049c76d0126 0x12d4232844b100a 0x1f43b783650972 0x12ec0578107035a)) (q (w 0x2e14195806900c2 0xadc2cd40798086 0x29e3c0854b14b6 0x1e416482b10125) (w 0x12ec225807d0ede 0x2e14034806106ca 0x1e60d686350086 0x256c049c16d03d9))) (q (q (w 0x1841b2844b00f2 0x171203cc07d0ede 0x112c021895b02da 0x1dbc03084b50976) (w 0xac405340d380fa 0x1dbc0f882010592 0x41c25c84bb00fa 0x6b431a8043170a)) (q (w 0x256c0598750814f 0x26640114005800a 0x88403d827f0aae 0x8e0c9818d113e) (w 0x55c34980930a01 0xf7c31a80790046 0x41c26484b90976 0xd9403e876f000a))))) (q (q (q (q (w 0x1842e680430896 0x25c44f402380d2 0x57c0c78071008e 0x8c412b82ad0286) (w 0x16b2038c32b04b6 0xc342ee86f3038a 0x18fc3bf86550be2 0x1c40b7816d0442)) (q (w 0x285406584c9015e 0x8c0f880a701a6 0x12e425a84bb08d6 0x1dbc0028b85020e) (w 0x10c225836500fa 0x1603480610b9a 0x44ad80b90ea1 0xd942258069000a))) (q (q (w 0xd042e6877500c2 0x310a002c46b08ca 0x18d42d883d10be6 0x4f40464023970a) (w 0x254038c11f0282 0x2e84011834113da 0x179c5c285cd00d2 0x10c00283d10be6)) (q (w 0x1f43b780610c6a 0x14ac18684b68047 0x2409e859d01da 0xecc47b85750016) (w 0x18d42ad81630e42 0x2e0e484970676 0x18403485cd00e1 0x1f43b780431742)))) (q (q (q (w 0x1e63aa877e80e3 0xdf41bd80850a06 0x136c03884bf076a 0x50c0ce800b0a96) (w 0x1a42e680af070a 0x2e1419485b11742 0xf442fa85bd0b6e 0x18431a8043000a)) (q (w 0x8c24b807d0ede 0x21458183ec8017 0x1c425f83b506f6 0x16dc2e680691742) (w 0x10c00283d10b7a 0x1f43b780610c6a 0x1c60058023092e 0xe0c3b1831906bd))) (q (q (w 0x2b7c390811f0282 0x8c24b800b00e2 0x1f43b785cd00d2 0x142d8853100c2) (w 0x1dd40218b850c6a 0x1841ef88c10b9a 0x2e20e8782800b 0x14dc15240239182)) (q (w 0x151c168899711fa 0x2d8a021c2330986 0x25ec01140618a42 0x1a634588b28047) (w 0xcbc2b4848b06ed 0x1ee2b180ac80e3 0xc9c18f801305cd 0x4c01a8b3a80fb)))))) (q (q (q (q (q (w 0x190a009c327063e 0x1a4c12e8085819a 0x24b43c2408d988a 0x256119808c8127) (w 0x18ac27185bb0c29 0x23e204bc54b0a3e 0xcfc23740a784a6 0x262416040ad8676)) (q (w 0xa2419c82bf0892 0x2ce2f4812f116e 0x1f62069c15b0edd 0x1dd2039c7e700e6) (w 0x2f0c15f40ed8332 0x8940e841079416 0x44e1b9892a8223 0x169443f81198c46))) (q (q (w 0x4f61a4881a825f 0x1d420a0c53913f5 0x298c3bd41579136 0x57619a849282b7) (w 0x58e29f821b1485 0x22f20c5c2cb17d1 0xe2c25f844b1802 0x14844ad4199823e)) (q (w 0x90c3c7419d8ae2 0x6a635283a4834f 0xfea0d6c5290edd 0xf243bb41c3867a) (w 0x7266148772838b 0x19a03fc08900fd 0x173c0f140678272 0x5f62b3817c83a3)))) (q (q (q (w 0x1c20f1c61103fd 0x2e400b407185fa 0x7b6261848e802f 0x1dba0f8c2290edd) (w 0x146c3b741ff8a46 0x5860b0876e8403 0x1dba10bc22b0edd 0x1ac3b74215842a)) (q (w 0x5ee0bd876e80d7 0x1dba0acc1590edd 0x4843b740c18182 0x66e0cd876e8243) (w 0x9f20bfc18302fd 0x60c29742198306 0x60e0c1827a8443 0x135a112c57f0665))) (q (q (w 0x279c31485a109fe 0x8a616886251046 0x2b34115c1b107ed 0x9c606881231766) (w 0x8ae160822b057d 0x51614d81451119 0x9ee1a780d309cd 0x1c3c009427d83fe)) (q (w 0x23840a6809d017e 0xb443988beb11e6 0x1e2204eca0f08aa 0x4c20a6c9ef01e2) (w 0x77409741319312 0x4be12e82610472 0x7b44e9864907f1 0x188c4a6812e84ff))))) (q (q (q (q (w 0x27940c8412f8bd2 0x5c33242899366 0xab619e8256854b 0x11fc25282af1085) (w 0x552157c5e908ae 0x193407386930006 0x5a414782950ca6 0x9740bb824b049a)) (q (w 0x5de119825b08e6 0x128c3cc8841079d 0xb1e00e8154856f 0xa4c11a894b0496) (w 0x1f9a173c6950d52 0x27e217ec0bb0812 0x774426430990d2 0xca606d89d68633))) (q (q (w 0x201c1468143012d 0x8cc500824b049a 0xd1450440978b96 0xcd633b822e8667) (w 0xcee010801f10c9 0xb8a19ec2931309 0x28ac4d0433f8d96 0x17a44a88622868b)) (q (w 0x35e23d80d686a7 0xe9452985371551 0xb4c5b643598986 0x8040bd826e86bf) (w 0xd8e00287c484df 0x4721bbcc411589 0x34c27243798a96 0x564271437b83fe)))) (q (q (q (w 0x6a21c1c5cf0aae 0x130c16884010a6e 0x11cc1198a7f02ee 0x2d41f0807c82ef) (w 0x6a60d88c3a816b 0xc9a0dfc1bf0965 0xf9c00a83cb0b22 0x2f419d886507d2)) (q (w 0x2f658a82a8802b 0x12b21c2c43918b1 0x70413041bf837e 0x1444b141c181e2) (w 0xcec433898c80a3 0xe461c884808713 0x264c1c886df0205 0x9cc07c410388ee))) (q (q (w 0x40e093810281f3 0x154a139c2d71661 0x139427182cb0b86 0xe4629882d7869e) (w 0xe9622a83db0d4d 0x45e2f082cb022d 0x1b121c8c28d0721 0x25221dac389073e)) (q (w 0x2ccc4c5838f13c2 0x261c40783e71626 0x2521ddc7e30466 0x254c1dd84c9002a) (w 0x1dac12288170fc6 0x14c41658820848b 0x34c1a784e309ce 0x20416043bb898e))))))) (q (q (q (q (q (w 0x4b41c983391392 0x14541dd4081873a 0xe761ae8ad48727 0x1b7c16086f7057d) (w 0x1f7c23b89cd110a 0x1e1a081c103024e 0xeee380893b019a 0x59c41a8329143d)) (q (w 0x836119820d1166 0x1c041dd899b10f9 0x131c28982e48653 0x65e11f819685cb) (w 0x234c2c682211071 0x8241d1805d1276 0x26cc61c405d8bbe 0x8ec1e685ac8413))) (q (q (w 0xc941b78ad68443 0x1a6a1d1c05f071e 0x196c04280f30d26 0x84610881908777) (w 0x115457282690c11 0x8ec04c825e84d3 0xe9400f8ae484bf 0x30a40688764803f)) (q (w 0x180a1e2c7cd0f2a 0x1d8a0dec607037a 0xe342a243c79852 0xaec05184b30752) (w 0x1ac4376871904d2 0x115450986af0c9a 0x1ad40668ab68147 0x7cc05142698ca2)))) (q (q (q (w 0x28e22a89c1040a 0x7c05f80991429 0x2741d482bb074a 0x283c33486ed13a2) (w 0x284c35586af0992 0x1c10281f30146 0x1f2a00fc4551382 0xa1c355409d878e)) (q (w 0x29fc05e8ab6817f 0x1ada05ec12d0466 0xa3c05e41f380b6 0x2f609687271116) (w 0x276445985210769 0xa1e3cf84b2840b 0x23621d2c2710f21 0x2d0c47d43a99336))) (q (q (w 0x24143b943b580be 0x1ddc46d8861139a 0x2f0a1e3c7510f02 0xf2615f82c105d2) (w 0x8da1e3c3c70ee9 0x149434b881512ba 0x12c00b847f1422 0xe3418e89de802f)) (q (w 0x3bc21942378962 0xc7625185df078e 0x4c21e3c4f10441 0xb040fc8ac30b4a) (w 0xa3c0b482d305a2 0xf2458a82bf1066 0x27344ed8339016a 0xf1c0bc41f98966))))) (q (q (w 0x2c8c51a8b4f0a42 0x6d414f81a10be2 0xf1e11988651116 0xf2651e89910581) (w 0xb0c0d7887f0491 0x12c41c683c9052a 0x222a1e4c9cd13b6 0x4c21e7c86515d6)) (q (w 0x222a059c8a70166 0x2ec07f89cd002e 0x24b41e34017846e 0x15fc25980b503f2) (w 0x1a8c34c83390906 0x1b7433a86df0d86 0x284436a847508fe 0xb5939a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980385985),(3,8120885333),(5,15101239416),(6,2040039),(9,24181209923200708662960146),(10,4575301483772005228549),(11,1081701850762635048533561851267764691109199876),(12,46078999218356088625605892805489175582062193586891177290706862086),(15,2535600815799467865421554488057897),(17,16980386006),(19,116561655931021),(20,1139543211976958005),(21,604184865318429938479321612437),(22,37781145733483925388730393),(30,139102516093015),(33,3800484189480675614745),(34,16711868512),(36,88521356869648),(38,116558433525781),(40,508946894630821893),(41,382828509992763397),(46,40878629220679788398141245636590379025),(48,30829563962232432876470276),(50,74357793388417197140197542),(51,8892235973166648926343),(52,8187715631),(53,110510650499112),(54,9076798001593970114598),(55,15436062833),(56,68726389661775),(57,72846230249440010178297928),(59,53199193144132843315757192),(60,1035868049221386265),(61,7584145446),(62,15089796980401340850194),(63,68177841938519),(64,29319771922438528115613713),(66,213856689512452),(67,7584145478),(68,8322211925),(69,16979255381),(70,30226281675576530717319172),(71,62871669612198455084646532),(72,37782068102207860119961625),(73,138552692973661),(74,3689731649849979510788),(75,616566985794368803163966185492),(77,802222928558244474498941788230),(78,1026875694917255192),(79,1270064574955216919),(81,309518863434079988981044748329),(82,7933059301438864654366),(83,626472924403035514169409708084),(84,14610384289870383587374),(85,4612194975765567291396),(86,123160135106767),(89,20771662165438844146949379631884861472),(90,2687528371988905535127902243730227154366234648),(94,3800466164085707448340),(95,17531121683039033153880068),(96,10268082216),(97,33853944789827131569438764),(98,117107988783156),(99,117108257234996),(100,117107988668468),(103,15052980062794308763721),(105,125905154768936),(107,463924093771784199),(110,217709812482107),(112,3557154857),(113,122105677245192745599516722),(114,391853302507372569),(117,74357461301979076927676551),(118,900782054794076247),(124,1787958191271911444),(128,2039910),(129,594271668727014455415979450399),(131,1842007985279541280),(132,180756776931144553109288796164),(133,16711688232),(136,72846488364282292471103628),(137,33854018585813373099032620),(139,70126146885093315647807548),(140,36876370028338093454901292),(141,1085494519158989007),(142,596759038729724023150615363636),(144,16710533160),(146,1842001386330562566),(151,4612190477667524943894),(153,414377899526103065),(155,1463717709329129476),(158,304566196434990797671465861150),(159,9335083949869669654580),(160,563012082741149773),(162,562979093499682824),(164,136902150586440),(165,3726656680789191073833),(166,4612140911129562193945),(171,86871619674145),(172,125905692565544),(173,123155503390753),(174,105784551419031453856014366),(175,125905155432500),(176,12952436776),(177,563017030543646797),(180,1819489987679658030),(184,34155881083305463906639880),(185,2361457989602347524103),(187,17115554943428577880331031434747904006),(189,127005338427432),(190,4612194986215491715130),(191,95668719894569),(193,136349642825769),(197,108310284689493),(202,132506520821961),(203,74357940935341591244529716),(204,77379554490037280816373793),(205,8560081975006121230376),(206,227806962269929498545985142808),(207,22542136057863),(209,220455974060076),(211,954849988931387457),(212,62127776178221),(214,132506789158952),(217,68727664549933),(219,8855477612803018834121),(221,309518863323345474195628064788),(222,68727664771117),(223,436899746758959135),(224,31132976062802201730555925),(225,959370085729984564),(226,81922609545268),(227,4612118413475410706462),(228,10268180532),(229,9003056068993060839629),(230,70126147164345635039248436),(231,62129319518230),(232,76473450461726246140805320),(234,8264825944947502260245),(236,68726322372661),(237,3355828239),(240,1139537163924217958),(241,626470506219318860588716105780),(242,15091224628078475214873),(243,454917993894682649),(244,16644751572),(245,495452590437032015),(246,463926289104052231),(247,596756921412191515098672783505),(248,132504104607784),(249,2271810629665761341916591599796233),(250,79169199546393),(255,132506789388328),(256,132506789404712),(258,34155917976793610520428569),(260,3394583755666279964677),(261,4990062091780815136696132941717512),(262,292763115588935684),(264,26391030841349),(265,15101239382),(266,97318524297256),(267,132503030603816),(268,136352327991337),(269,68727664648261),(271,309518863434079994479945261126),(272,67076786659347),(273,139100905013300),(274,74962403858601421067067409),(275,77380587593332631719485585),(276,37480427087257240687255625),(277,35736275591190),(278,563012081197359145),(279,563011532918104124),(286,1071983720276877513),(287,12550823988),(288,68724778934280),(289,6510092319),(290,343045504485504372575159193478842244571176),(296,30829748447690867352076294),(297,12684927028),(298,8560320698774203703348),(299,9002857882567748780084),(303,2550308883),(305,7382818857),(306,117106310848599),(307,6308880431),(308,122407318287173207724179460),(309,14362542133),(310,119988027657779468155691029),(311,9076883578784056729640),(312,4362330137),(313,508962289807433805),(314,16710434840),(315,9335043411426850406548),(316,136352327991349),(317,8560320698773867495464),(318,8892362092100639424552),(319,2535556246633323030260554492166148),(320,4094124054),(323,37480279454750158468251680),(324,25389360889486201973784584),(325,74357940935341041152909458),(336,4575067281746565644332),(337,8388993063),(338,3136275293789885767685),(339,139100905914420),(340,255033179362054345897000755204),(341,292766962805825557),(342,7859159749997756579892),(343,309519165554845425396550680620),(344,106115691282591),(345,633898146455071686178689769631),(346,37783101092859337825787910),(347,5192920848324822349292646183731230),(355,10773348923201055662101),(359,563005483926495240),(362,4169419077551936315397),(363,584377824689692690899568074804),(364,1139543211641413805),(366,56630687637529),(367,70126220933327874010955926),(368,269898737031286865928363638804),(370,1139537714687353033),(371,118781573913544846685339688),(372,6912614447),(373,1031444175731146949),(377,508963385963290661),(382,67707778903647234107318293),(383,139102583201876),(386,16979533911),(388,7382229017),(391,74960780054225078624526361),(392,4612235519709502054408),(393,27203708975707365537128454),(396,33551454891329966674599942),(397,56630687899689),(398,594275299304664725666442575904),(400,6612318096553315727870111797805062),(404,20771479556896394978366519982327799812),(405,16980549684),(406,6510043167),(407,8389271631),(408,508966138433347621),(409,33853465129440271045009424),(410,68726322372668),(411,56630687506454),(412,224306412503116),(413,4630945797),(414,68723436593172),(415,14647165200672710238212),(418,1819489986874253350),(419,277332120254983152427275223071),(421,2292135137996457094706871322853380),(423,16443547700),(425,4612149938672131063852),(427,382841706414252057),(428,2515296120555173560501327949799492),(431,2028451432237287613870988656263174),(432,40878122108415084103726418137956098056),(433,1139534415010627648),(435,3726625152293264719880),(436,97926681115942210632744964),(437,9298172445675748294686),(440,15101255764),(442,77380144848943670346776751),(443,77380587593332633128894628),(444,626470506440724837014913581108),(445,8892393618947298459688),(447,73751411710883022854365205),(448,56630687899673),(449,9335097462319832473640),(450,53882311630898),(452,508960089106194437),(456,574473395282612384192801513524),(457,69823915254531130474790952),(462,1135039063399112893),(465,4169319985165457760281),(466,1008893184392568857),(467,238718270792998917),(468,1787958191674564612),(471,8188207151),(472,35738087759892),(474,22065294523413735961526297),(476,62129789476909),(477,30225064136417872282050581),(478,77380587593332631518183569),(479,418877101442629640),(482,8486213898726906691607),(484,29319919496386719745744928),(487,4575080792545514864660),(489,14351972260597132320786),(491,4612194978517903646793),(494,10201260085),(504,7584145430),(505,4787215711312250152694669764755508),(506,7584096335),(510,30528956027997583424299028),(511,1085494519158644788),(512,55531041890309),(524,2039832),(529,32988906004525),(530,8855121755854621450264),(532,116556286443604),(534,22541666254855),(535,237713202704231689755954495508),(536,418881500093194260),(541,1947346556553066002480779428552724),(542,3542193743102302847003),(544,1008928926910283980),(545,2535548814156867580247910194921476),(546,60476293955598),(547,454910296508121096),(548,1842040971433844782),(557,2535581003922877761965156278419502),(558,1567320846489067604),(559,2662693),(560,15053106167432971141196),(566,141304224686144),(569,387356300755058709),(572,15053106176229332672544),(579,27808430162463454560198676),(582,9076843046387409870887),(592,62129319837743),(606,4612149930973871833119),(608,436895898267099206),(610,213861857525859),(614,37782953708079925550268453),(618,31133566421667903223046150),(620,55529901105197),(622,508967237811183693),(624,4362444832),(626,1062977070777794724),(628,1139533859148005463),(629,463926289976598566),(636,33249260456033940211613740),(637,1139543212379906212),(638,14362312789),(643,8389451823),(644,6509813785),(645,55531042119757),(646,27203930345656096844718101),(648,2535603291982220667003220691370042),(650,128108608659496),(651,16118796218247631296296920847959080966),(652,508950741915131945),(654,18611443501404090506667751865548259352),(656,434183),(658,2048733843352354943841789523574788),(659,3579096234047372976132),(662,4464571486330379632665),(666,29017724957496355706208286),(670,4027015194),(672,139102583955577),(673,37480832969673354212917292),(675,56631425908743),(676,13429788191944442880044),(678,9003096602489420095684),(684,27808430148951558582378502),(687,4612122914324849532953),(694,14430052448),(700,499943544405434436),(701,896271856888782856),(714,119688157584300920405565508),(716,68723839066137),(728,1153060608667254972),(729,76473561092628545931092036),(730,1153060608666992819),(740,15101255704),(745,16980386005),(757,68726725271643),(758,68726054076475),(763,33854018585804027250221100),(766,67077793480751),(767,9003096605238333579460),(768,62126769430560),(770,68724644716614),(773,563000534513369133),(780,382838957232504857),(782,46733271146521),(783,50583239565331),(787,279801652587471652243129090089),(796,29319587400945798593454105),(802,40134322102279),(803,216055242866692),(804,218254266122244),(805,37783101318059662709833774),(806,213858904293420),(808,222652312633348),(811,1769943792292634630),(813,22542538678277),(814,62129319952425),(815,309521885785477477705663717401),(819,563012081533165641),(821,67076719501344),(822,98531513046213137300832328),(823,15905824860),(827,68727060570172),(828,3350807),(830,16711360552),(832,27203967239142594794635270),(833,508966136890007593),(834,3350811),(835,1842018978516606982),(838,53881573187643),(839,3318049),(840,3350817),(843,3252517),(845,88255274414892394825711620),(847,3252519),(848,3285287),(850,269901457077455982749745725444),(853,217707194990636),(854,252565763055637102942576877574),(855,222105241501740),(856,224854020571180),(858,1824004580007124998),(862,56631425687559),(869,3252549),(870,302088200883787143912926838834),(871,3318085),(874,3252551),(875,3285319),(878,220458121805900),(879,222657145061452),(880,217709342736460),(881,14942268070955837972498),(882,14647120165776485146642),(883,14757823148216879308818),(885,33853944789827131770781740),(886,3318097),(887,218259904036963),(889,224307217989731),(890,216060880781411),(895,3318109),(900,3318111),(905,3285359),(909,68727060684848),(915,29139205824517),(916,62126769250321),(918,68726255534125),(920,454914145604149284),(921,463918595274252313),(934,761947),(938,463910896545333273),(939,4990005140187314409279372042436633),(944,59927746158624),(980,69219231389185426411004063),(982,29140346839060),(983,29319882602904070756810756),(985,563017030409297997),(986,508960088569225241),(987,360328106927661061),(988,1157557610485874752),(989,14228095063),(990,508929300431577105),(991,508967238280945737),(1034,1787969185918369801),(1037,37178011155901248191430686),(1038,1024094),(1039,807167736395659413863899660294),(1041,770131),(1042,463922444504735766),(1043,382835107532316694),(1044,8389402655),(1046,8188207207),(1047,1007638),(1049,98531217821736868141146180),(1050,434198),(1051,53332488609865),(1053,8389361724),(1054,5838782489),(1055,8744711522236567945300),(1056,9297884160865784561694),(1057,3320765255823988736044),(1058,68725651234869),(1060,28715161434176124608938005),(1062,30829748429675369062522886),(1063,53330676514841),(1064,1040457422434017446),(1065,8389509214),(1070,1024110),(1073,4295295000),(1074,3557064724),(1077,9445872508951536042172),(1080,3557154823),(1082,454903698095767557),(1083,67103020796430335752716433),(1084,7584145502),(1089,5839044630),(1092,328801260268757017),(1093,4026966036),(1094,8389492796),(1096,14362288213),(1098,9335137994714801250492),(1099,33854018585810625662386222),(1100,770086),(1102,53330676416543),(1104,139103322218702),(1107,68723839295520),(1108,4026966052),(1109,62129655259183),(1111,217706725228588),(1112,7382818854),(1113,434214),(1114,486444291267928137),(1117,8389320783),(1118,8389492828),(1119,54431530385428),(1122,508960090381426720),(1125,277332120254906584634660798468),(1126,14363033721),(1127,508960089106333704),(1128,4169401049959085973529),(1131,53332152991769),(1132,3557081110),(1133,508960090515644448),(1135,130300517498972),(1136,454914145604223049),(1137,309510702520629220342969499668),(1138,1368117),(1142,67627213692996),(1145,454914145604149268),(1148,76473745654667421163258044),(1149,328785314934104084),(1150,46732801245209),(1151,125352715100269),(1152,454910296977907782),(1155,382835108740366361),(1156,436899746759057433),(1157,633901773675301931280441508016),(1159,105559626096665),(1160,309515538814257543411032080430),(1162,8389042221),(1163,2550390809),(1164,1842018981737922585),(1165,139103053717710),(1167,328785314934104086),(1170,131945757810729),(1171,16711360564),(1173,33854018585804027250196524),(1174,116556621946973),(1175,563017031214342189),(1178,62126769299481),(1179,15906611325),(1180,1466390),(1181,328789163828887577),(1183,563017030140936269),(1184,72845455265533977341075592),(1187,68727060865116),(1190,563017030409134125),(1193,40133852299271),(1194,60480052314153),(1195,463924093771915289),(1197,3394583758416736583686),(1203,9445872513900143747260),(1205,8892371100950437871782),(1207,463918595878494230),(1208,68723033874452),(1210,1139533865389334624),(1211,9335151509363249086587),(1212,76473561092628545058742366),(1215,139101174472878),(1219,9298185943824139460677),(1220,8187682863),(1221,3136320334185749331972),(1222,508960089106317320),(1226,9076766467046702309459),(1229,218254736023556),(1230,6912786473),(1231,62129320009769),(1232,1819489987478298665),(1233,794715),(1234,1837530776884428881),(1236,8188076111),(1237,2361457992901419450412),(1240,6308487193),(1241,26391030702085),(1242,8892371093253319286929),(1246,8412152194057900466201),(1247,27490005491733),(1250,37480722248671019093557292),(1252,1842018978986401800),(1254,436895898267099168),(1255,15435374631),(1259,19647295310230786880356356),(1260,204819),(1261,53332421550112),(1262,252566971723193293893406105639),(1264,1237042),(1265,968361341193601156),(1267,770107),(1271,55528894308372),(1272,7382769695),(1273,53330676416537),(1274,1007654),(1276,3355697177),(1277,62129655570512),(1279,1841994790200295428),(1281,3726625152843020312601),(1282,2535603291982183741980529763196974),(1284,33853465129440271045066768),(1285,35737282355232),(1286,3173222815785843671064),(1287,68726255427661),(1288,217709812637772),(1289,68725651284027),(1290,24192007454724),(1292,401455),(1293,382828510462550021),(1294,59380540940324),(1295,35738154868777),(1296,328798508603834385),(1297,68723839246377),(1299,508967235126427693),(1303,30528771529027799841030148),(1305,9003002018100078477460),(1306,901179),(1308,463924644199129120),(1309,9076798001593969721415),(1311,1837521980522930254),(1312,1639378441399312433),(1314,475422778704764485921533329460),(1315,55531578957860),(1316,508960090381033489),(1317,3394583761165180215321),(1318,50583642480708),(1319,14430150728),(1324,77380144655278989489987729),(1327,222657614962764),(1332,131945757745184),(1334,56627600547865),(1335,35736879628305),(1336,8389533799),(1339,436892599463739424),(1340,549493036985049138),(1343,6912622639),(1345,255033179362054345897000714244),(1347,454914145603756037),(1349,33853944789819433645621292),(1352,68727060881502),(1354,9445872513900143747292),(1356,247613700556333164107648778244),(1357,46732801286149),(1360,127558851682329),(1363,62128715882575),(1364,37480832969667857997201445),(1366,508946894630887441),(1369,52232909922324),(1370,2515268884362967553689804870402126),(1372,12684107808),(1373,76473450434700800018350225),(1376,3557023769),(1378,9335137996365948010660),(1381,8389402711),(1382,35738154688537),(1384,5838905369),(1390,130299711848496),(1392,68723839246368),(1401,463926292795433001),(1411,252558206272996199300352745478),(1414,4575301489820795904048),(1415,6912647209),(1417,454892702778163205),(1424,463918595274121235),(1425,4094124070),(1426,76473450434700800018342033),(1434,6510272537),(1436,563017029335531597),(1438,37936372719621),(1440,712735),(1442,53332421533776),(1443,62127776063527),(1445,307043285955912527111399260236),(1446,563017029805154349),(1447,10256777042040268718098),(1449,901142),(1451,382851053470777349),(1452,3505273228957730586668),(1456,9482747966750479745108),(1457,30829305680793252013326340),(1460,27203967239144242988359686),(1461,68726725238869),(1463,222104771739692),(1464,508967237542551600),(1467,6912647215),(1469,116551789518869),(1470,954796109908557849),(1471,3542193746401240399948),(1473,7449518127),(1474,139101174472756),(1475,67077793480783),(1477,37480242588286357860892692),(1478,1918569482702643314692),(1480,13503521126143398363185),(1483,9076870068535266394247),(1488,16711688244),(1489,56628070391816),(1493,5132053817309384835312979542450201),(1495,14647264289761727758386),(1497,35737349382169),(1498,5839044633),(1502,6912925737),(1503,328789163828871193),(1505,1842007985816510510),(1506,56631157776457),(1507,6107619350),(1510,495452590168531017),(1514,255033179472752825838554259477),(1515,2140029502324100751364),(1517,27204004159657834113449988),(1520,14647174208971610841094),(1521,33852284353152725176074256),(1522,67077122302031),(1525,563005484866117705),(1526,56630956449865),(1528,382819713698390024),(1530,454917444138770437),(1532,436891499951816712),(1533,3726683708984293662752),(1535,5192923329948073348983536458399903),(1538,62128782958640),(1539,360328106927792153),(1540,1787951594671849476),(1542,62126769537065),(1544,68726724976693),(1547,68727060570157),(1548,62129789599789),(1549,563003284097769497),(1550,4575224926977527496780),(1553,1157564208629153856),(1554,52232104517700),(1556,12953264180),(1557,7584145467),(1562,4575080794195117850668),(1566,508960090515800137),(1567,12952436760),(1572,224306680922183),(1573,2619671858843062804484),(1577,123616465476733266517180420),(1578,52232909922372),(1579,15435472937),(1581,68725315878991),(1591,7584071727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc24183ef0339 0xc741f780b5094a 0x2d41e48862816b 0x12c4e68016816b) (w 0x2d45bd80ff00aa 0xd0200bc7750eee 0x2b742d8404b876e 0x222a05ac28d0576)) (q (w 0x11cc0bb8b83160e 0x283445980390c52 0x4c64f3823304ba 0xf3c0bbcb830c51) (w 0x268c2908b68833b 0x191a0fcc829079e 0x11cc33883e90676 0x187c1198521169e))) (q (q (w 0xb4c1688094846f 0x12ac12e80f5064e 0x23cc1af42bb8466 0x67218ec61f07d2) (w 0x676253845513ce 0xd7e51a85630409 0x1dd409884a7046d 0x5c1f78127025a)) (q (w 0x6d418e412790c6 0x241c3ba82bb12a6 0x8cc0938b7b0c3a 0x139200bc777002e) (w 0x153c0ac8111004e 0xe7c28883d68223 0x28d461a41278bd2 0x5664bc87be8263)))) (q (q (q (w 0x28fa11bc6910671 0x41e23f84a7020e 0xb0462484ab0649 0x287c0c381851786) (w 0x3844598107141a 0x18e422983ef0206 0x163c1b789c48207 0x61c0c288cf16e2)) (q (w 0x21941e781a91646 0x6161cf85191116 0x7e41f0838d0af1 0x11544f8832d079e) (w 0x262c36642bb88a6 0x17c43358b0f0a42 0x2a6c11983cf033a 0x384229844d08aa))) (q (q (w 0x2acc1668184833b 0xe7c256814b07d2 0x52e1cf81bf08e6 0x52c45e8845024d) (w 0xe540fc4127906e 0x52e41b832d037e 0x275a0c2c9ef0339 0x6760708a1f0a42)) (q (w 0x50c3bf84fb0ef9 0x41c5068b0f0452 0xfbc31c8103041a 0x11ca081c44d1536) (w 0x38408181850576 0x5c1f78093125a 0x67409387808207 0x256a083ca9b0c3e))))) (q (q (q (q (w 0x3840a5852108e6 0x2a6c30f819d106e 0x1dd400b83ef0206 0x159c0fb8b708207) (w 0x52e48c8a3e824f 0x4b4355881501fd 0x11fc1334185852a 0x8cc30c81850296)) (q (w 0x209c06680bb0762 0x15a43144185825a 0x72c1a041bf88fe 0x167c2cb85bb0aea) (w 0x1dd40c287508397 0x1e0c33e8777082a 0x138a0c2c7830816 0x127c3d441f78a2a))) (q (q (w 0x131c2878baa83f3 0x8a60808782841b 0x6161148b0f0309 0x112114ca710f01) (w 0x3462b4045830a 0x1e0a133c67d030b 0x11543e94045808a 0x152c0e542bb8f92)) (q (w 0x85403b41cb952a 0x1dcc0c2810a80ef 0x11543f64045808a 0xbec1894215902e) (w 0x1143c1431385ea 0x72e2f981ca808b 0x1eda075c5dd01d5 0xbd4249432d85a6)))) (q (q (q (w 0x1dcc085878286df 0x76c5a38444871b 0x2a614980a883b7 0x180c1e582cd0185) (w 0x19221dbc3e507d2 0x192a06dc0df01b6 0x268c19c40df8526 0xf2609683c79232)) (q (w 0x8cc4ec83571505 0x2314085890e87a3 0x1dd43c180450ea2 0x1e0c208877b0f02) (w 0x5ac17481908217 0x1e0c0c2810a87af 0x1f9c0ea88f28217 0xf6e538876487b3))) (q (q (w 0x6143c1867d0215 0x10543c1410b8f06 0x26940a0410b8216 0xe321f6c47514be) (w 0x23e20c2c783030a 0x2b8415f8813051a 0x2464067438d801a 0x1fc448489a3037e)) (q (w 0xa3447c8297025a 0x102c096838d109e 0xa5e55c88f8819f 0x33c3ea855f0fc6) (w 0x25a067c40b025a 0x33c3f381d50822 0x25e3a884110816 0x20243f582d10265)))))) (q (q (q (q (q (w 0x24241ca83c8819f 0x3406781bf0eee 0x1f5405d83fc819f 0x102c09680cf0fb6) (w 0xf643ec40cf812e 0x102c04b84110ffe 0x6140228751019e 0x1e0c20a810b0f06)) (q (w 0x25e5118812808b 0x1163c182670089 0x33e26385d503ed 0x1dfa085c1a91869) (w 0x1e0a076c78101da 0x1dfc587813384ea 0x1de459a8783001a 0x37c44541d5808a))) (q (q (w 0x50423a847f140a 0x2a442f48b77073e 0x27ec365809a81bf 0x50423a8a110626) (w 0x26e06f8a91073e 0x60206fc0450ef1 0x37a0a0c19b1282 0x16ec56240df95a2)) (q (w 0x72c54a4181952a 0x37e06f81328397 0x2c3c3c1800d012d 0x8e0118784812f) (w 0x2e0ea800b0ef5 0x25e06f85fb012d 0x612005c00b0eed 0x1de40058089012e)))) (q (q (q (w 0x8143c0400b808a 0x13443728594808b 0x17a422b844f099a 0x22a4119883b111a) (w 0x1d44022877a8113 0x25e3738822808b 0x1a740d081791645 0x33435f8647053e)) (q (w 0x2160da825d010a 0x2a406fc84d0751 0x2142f4829300d2 0x254c1268b13036a) (w 0x37c35541338466 0x8cc5c181da81bf 0x113c5c386de830b 0x251c29986af08ae))) (q (q (w 0x21320eac5e90526 0xaac12541db8a42 0x158c60c8a8283ef 0x7453f839f06be) (w 0x8cc12580b11152 0x4144cd867e840b 0x279c1428475106a 0x22a400e85090be2)) (q (w 0x416119824b0162 0x42a102c2050f01 0x29fc04d839f06be 0x2fe4508409b8466) (w 0x26c3c0410b9336 0x1f9204dc20507be 0xe0404d80171122 0x213a04dc00b062e))))) (q (q (q (q (w 0x2c4322865102d2 0x2f453f812d016e 0xcc204dc2330136 0x740588a830372) (w 0x7611988a90496 0x1dea0dcc1b1144d 0x2a42022c0450136 0x1143a8409b87da)) (q (w 0x16b45a283d2808b 0x5560aa8693098a 0x8162b2847f0c41 0x15602a80211319) (w 0x17c48f810b11b5 0xf544f084048217 0x11c425381070eee 0x42c11988d105e2))) (q (q (w 0x9dc5bd41078712 0x279c22583cf015e 0x1dfc2ee8107187a 0x49c02f898d0596) (w 0xc143bc800b060a 0x41e02287850016 0xcfa016c1050059 0xb414980a90652)) (q (w 0x41c2f48311029a 0x17c4c683890216 0x236a083c045024e 0x1dda0a6c39f0eae) (w 0x1e02081c00b0206 0x24941da4107820e 0x2c3c0228107025a 0x1163a8877b008a)))) (q (q (q (w 0x1e12083c1e11025 0x101c02241e18a82 0x254099861c849b 0xd8c00a83630176) (w 0x17741b5824484cf 0x99c40987f11582 0x1492122c045062e 0x79c1398b47071e)) (q (w 0xa5406f808d1166 0x8cc30e801512a6 0x9143bb83570176 0x60a00ac779049a) (w 0x1f1a046c00b0bbe 0x23400a4183800a 0x20d4066819c802b 0x1a415a80de833b))) (q (q (w 0x17a449786450e4e 0xcec028813483cf 0x254c35780df0d1e 0x17a40348915067a) (w 0x37a028c233137e 0x91644589530536 0x1460ec8ac100a1 0x128c02881e70029)) (q (w 0x2dea028c015008a 0x2fa0f3c8fb080e 0xe9c4df80bf867a 0xebc497824d8466) (w 0x1140f3805f0bd2 0x563bc801500a2 0xe3c1cb881b10f1 0x93a028c4a1075e))))))) (q (q (q (q (q (q (w 0x101c5bd87ad05e6 0xd8c3f841e78372 0x21c2f7836e849f 0x1abc38485630c46) (w 0x1442b18a350c52 0x3c441a40518946 0x158c0f3805084cf 0x5600a80450ef2)) (q (w 0x52022c1830ff9 0x4d200ac3dd1582 0x4dc1b44051846e 0x543c040f381e6) (w 0x4de075800e802b 0x20720c1c0e10499 0x79e07f80fb021e 0x2fb4302897106a5))) (q (q (w 0xd4a11bc33d05ee 0x2dfc2d588450c16 0x8dc19c80b718a6 0xbdc0388bed0c0a) (w 0x543a840719642 0xe5c03e870c802b 0x309462a85350926 0x201c27d87fe80fb)) (q (w 0x3fc042812b1626 0x254c445823300b6 0x89a126c8650286 0x2ffc15884670096) (w 0x18cc2e8813914b2 0x4ac1d083608097 0x1dec1ea85dd044f 0x7ba139c05b0ef2)))) (q (q (q (w 0x12c4bf82c502f6 0x8040f88633077a 0x9cc39b87850eda 0x12e00a877f1582) (w 0x1dea0bdca210499 0x2c02587730a5a 0x200400b87f68097 0x5c3f241ef8016)) (q (w 0x1d12126c00b0fce 0x9ce0058747002e 0x4cc3fe84fb0fe9 0x9d60058317002e) (w 0xac41ec844b05b1 0x308c27d8a590ffe 0xae413a88070f22 0x93405d81ef002a))) (q (q (w 0x9cc13c828d062e 0x187447e817b0286 0x12c0f7824d0176 0x5418b85df1582) (w 0x5ee109804b8016 0x66c16f80470af5 0x4440658165101e 0xb24158825d1166)) (q (w 0x23f424c828d0286 0x93c3cc88410c3a 0xae431d81f10052 0x80411984a3062e) (w 0x1de40bd877f04f2 0x2c00a85df1582 0x173c10640478096 0x4460f0800a8097))))) (q (q (q (q (w 0x25aa023c3dd008d 0x63c444816505e2 0x13ec2ff81430596 0x5ee02f85cf0a96) (w 0x2172023c08d008d 0x2362f4866b0ade 0x2dc05884ab02a9 0x17a444588a91076)) (q (w 0x9120aac9150466 0x16b404b80030162 0xa4c05481a30dde 0xb9c391808d02aa) (w 0x17a403489150466 0x1c9432b80f882ab 0x1a404686450e46 0x4cc044408d8bd2))) (q (q (w 0x552044c0cd01e2 0x22441a413387be 0x7641ef8133011a 0x11544a9831c8113) (w 0x22412680bb11fa 0x71a044c915062e 0x21144f3853f086e 0x21d412241339822)) (q (w 0x11c044877a82ab 0x232044c0150afe 0x15fc02f81450306 0x1dec0448047002a) (w 0x262415181908113 0xcbc183408d8bd2 0x2544a9832d054a 0x1b4c0238777009a)))) (q (q (q (w 0x17a4034891505ce 0x1340aa4183808e 0x2b0425181830266 0x11c04485e900d2) (w 0x4ce3bc8089080e 0x8cc1d3804d017d 0x1de40468145080e 0x4cc02f8089008e)) (q (w 0x16c113404795a2 0x246c0e5857c80b7 0x152c2cb859f06fa 0x372044c5d103fe) (w 0x12ba046c3cf01f2 0x192419c8a11070a 0x2fec04680b1024a 0x151c53f87271472))) (q (q (w 0x1a32046c2330986 0x3764ec89a317b6 0x8cc1e7824b10ea 0x130c2a3808d04ce) (w 0x1e1431980890efa 0xf7c1198a7f09da 0xc5c00b877303e2 0x1de40058047002a)) (q (w 0x7fc1bb40178ef6 0x7fc15982c88113 0x10c30e880f051a 0x84c3cc88410fe2) (w 0x128c2768ac10052 0x11c00a81f10f72 0x41200bc773002e 0x8cc5ea40438526)))))) (q (q (q (q (q (w 0x12ac54588bc811b 0xcec5898327072a 0x3e441a899b01ea 0x8cc53f86ab011a) (w 0xe12099c043122a 0x17ac45e885309de 0xbd41cc86df1516 0xcec5898323064e)) (q (w 0x3e44cd80f5026a 0x1abc35588350d1e 0x24541198a7f067a 0x15a421e41459582) (w 0x211451a853d06a2 0x2ec04682931822 0x29fc48a8133028a 0x11c00a857f0466))) (q (q (w 0x5743144017802e 0xc8c17a84f30756 0x1c2440a833b064e 0x2f43558a830dda) (w 0x27640da828f02d2 0x2b04432888b1166 0x2f6510823314fe 0x55c3c284991649)) (q (w 0x2f400b413383ea 0x2f600a857f008e 0x205417d81ed06d1 0x51635586cf0ca2) (w 0x97429089d703ed 0x2c405b823314fe 0x5160a286ae82ab 0xa3c0a282e90581)))) (q (q (q (w 0x5c0aa80bc828b 0x29fc1544017808e 0x11ec5e240bd8466 0x576274880682af) (w 0x5760ae8265049d 0x2c003823702ae 0x20942b4851682af 0x2c8423d80d7179a)) (q (w 0x57400540d797da 0x1c0ab80d700e2 0x8dc03f40718016 0x51415f407f8016) (w 0x16ac079896e828b 0xb0c0d78249143a 0x2c840a282950ec2 0x2c17b8007016e))) (q (q (w 0xc94245833281e7 0x3c407b88250646 0x1fc06b80f30252 0xbdc2bf8bed00e2) (w 0x560238015002e 0x5600a8b0f008d 0x1d4200bc6e70b59 0x6d44324015802a)) (q (w 0x108c15e40479116 0xb1c4454071852a 0x1aac34b8c351152 0xfa4371868c80ff) (w 0x1a7435184a70dea 0x5e4393833b016e 0x2764459852116c6 0x35e4f3810508ea))))) (q (q (q (q (w 0xf2c37340f380fe 0x1bd438485ad0926 0x5e434e86a30d42 0xdcc4ec88b30a42) (w 0x8d44f38a351582 0x1fe079807f0be2 0x11fc2c5839b1389 0x5dc50c81850bde)) (q (w 0x3ce03f856700d2 0x162c60283490a69 0x159c50c8ac1030a 0x5161d785ef0c52) (w 0x1fe03f856701e6 0x222c58985210109 0x22ca079c23310ca 0x18605b80b100c2))) (q (q (w 0x1fca058c07f01e6 0x93c3f34045808a 0x1b0c14f824a816f 0xebc4d186df0b4a) (w 0x159c26e81a107ea 0xe401b81de82af 0xcc01781de806f 0xa1c520803701fa)) (q (w 0x16340eb803e805f 0x3dc07884a9168e 0x49436a8301005e 0xce437084d30e3a) (w 0x18a428685a10dbe 0x13741fa83af1346 0x5140ab80bb0ace 0x5403f80b10ace)))) (q (q (q (w 0xde0ed88b2805f 0xda01cca4f0ef1 0x4f201bc0610762 0x163460283af13e6) (w 0x22ac2b38c6f1766 0xbe017803703f6 0xde07980d7079d 0x21c404281510ef9)) (q (w 0x222c0a184fb006e 0xe201bc23310ca 0x13401b403f802a 0xbc3bf8781007e) (w 0x103c40040378f0a 0x101c3bd40618fba 0x1f2c01487fe80ff 0x97406a80850802))) (q (q (w 0x2dc30e88fd0096 0xa6030823300fe 0xa43f1840f100d 0x543c08037008a) (w 0x177c13c4029805e 0xa601482b90016 0xf9c1f484a71045 0x2ec04a833b0e4e)) (q (w 0xa61ee8028805f 0x13201bc0150ee9 0xa4023804b8812 0x672014c26b006e) (w 0x2142030c233074e 0x265454c408591ca 0x30d406580cd13ce 0x92c04287e904ba)))))))) (q (q (q (q (q (q (q (w 0x177400a89ef085a 0x8cc1d380e10616 0x1dfc204804d0812 0xa403080370052) (w 0x11c02587748053 0x21da014c029002a 0xa41354037893e 0x740dc81308053)) (q (w 0x8cc53f8563146a 0x222c06e83ce803b 0x23412381048097 0x13540a781510096) (w 0x8cc53f84c30a8e 0x1e040ca83df0efa 0x540148775003a 0x10043d78a2e8097))) (q (q (w 0x225427885ad0efa 0x17c459185211352 0x11c1e7828d0262 0x1ddc0268b7d0ee6) (w 0x1e04014823314fe 0x543ba804b003a 0x7600583050052 0x1c415f828f0179)) (q (w 0x740968727106a 0x143ec401d8052 0x12e2b680478f86 0x114003803d049d) (w 0x2c025804592ea 0x15ac0b588b08097 0x17bc53c862480c3 0x13c41d683550672)))) (q (q (q (w 0x21645982330ad2 0x13e431485a103d5 0x4a439340958c46 0x2542b18543010a) (w 0xcec589801b08ba 0x2f0c32886ed0dfe 0x276429083b102d2 0x554432888b14fe)) (q (w 0x12c1f7823300e2 0x21617e87d88037 0x54014801d0035 0x124c36a87048037) (w 0x17bc27a836d0cda 0x188c3148bb30b42 0x208a058c56b05d2 0x1c241f383cb0926))) (q (q (w 0x25435780210ad2 0x2b0403888fd07a2 0x1c61ab80bb0162 0x7402583ef0036) (w 0x2a00dc029002a 0x1c03840b185fe 0x12c005801b0162 0x1e1400a8029003a)) (q (w 0x266c01988d88037 0x2a419e80df017e 0x25c5d7401d9116 0x68c00e80031626) (w 0x8cc4b8833d0152 0xe2f480691116 0x25c400181d5005d 0x6ec2f480691116))))) (q (q (q (q (w 0x6c00a89710006 0x5f415788bc8007 0x7642e881d1346 0x2b44001803f0099) (w 0x151c03180be8007 0x8cc53f84c31626 0xf040a04029922a 0x1d0c0f8806b00ce)) (q (w 0x1df40ca87c50f1e 0x1e040dd81ad0052 0x26c0a1811f0256 0x1abc432865901f2) (w 0x23432686ab0d62 0x8cc53f882909da 0xc3ba8043122a 0x6c60d80150036))) (q (q (w 0xa622b84608007 0x1dd2017c40f0ef1 0xfe3bd8033881e 0x12e2288459038d) (w 0x21201fc03f0ef1 0x5401f404d881e 0x1dd2001cad10006 0x2a2017c015005e)) (q (w 0x61c459403f84da 0x10c01f4063817e 0x18c432402d805a 0x8cc1d3891501c2) (w 0xb402687f2807f 0x5448a80e1007e 0x1dd400d802f0006 0x2a9c62d4003802a)))) (q (q (q (w 0x2b4400140158916 0x1de420980038ea2 0x107c001401b8ef6 0x107c3bd402d8ef6) (w 0xc2068110805f 0x10e1828784807f 0x6a026c40d0005 0x105c001401b87de)) (q (w 0x18e22881c68007 0x40a033c2430ed9 0xe00d804d0006 0xfc0168acb0ef2) (w 0xe001800b119a 0x158c131400b8182 0xb600189268037 0x844323403f8f06))) (q (q (w 0x39c28e867103fa 0x98417d82390142 0x5bc4ce856b04b6 0x782026c2630ad2) (w 0x65a01fc03f081a 0xbac0d580698006 0xffc08d826f04fa 0xc1a785dd098e)) (q (w 0x14b461582a080d7 0x582038c003109e 0xfc3a840858006 0x186c1f582ac811b) (w 0x56c15f40978006 0x25c14684070446 0x7fc56285bb0b86 0xd3c069854b06f6)))))) (q (q (q (q (q (w 0x1c43c040978006 0x14b44f984e105d2 0x25c04dc07f025a 0x25e0468785007e) (w 0x28600181610ee5 0x1e1401e8779012e 0x25e0ca8774807b 0x2a60e785270cb9)) (q (w 0xf5417681f9026d 0xdc07589e28163 0x90c02640bb893e 0x45424e828a809b) (w 0x247c4e783ba817b 0x2fe001812d11f6 0x16ec1f9814300f1 0x2e1443589670b6a))) (q (q (w 0x132405f87730c66 0x2340bd80030a96 0x1e63c28a4f007a 0x2a205fc12d14d1) (w 0x263402a87bf069a 0x17c3aa87810ac6 0x32c49c82ac80ab 0x246c05d803702be)) (q (w 0xc1ea834f1466 0x1d603a80bc806f 0x31405281c5080a 0xb2c09f82b1006e) (w 0x23444c6813905e2 0x16c3c0876d0e6e 0x1543bf85dd098e 0x142405f87730446)))) (q (q (q (w 0x17c1ea83df069e 0x2343c280790006 0xde03f803d149e 0x2c444480e91475) (w 0x17741ea82cb03f2 0x32c03a80ea807b 0x31406480fb001e 0xc2ee83d5015e)) (q (w 0xde01b81e0801f 0x1e0c02ac0030241 0x1e0a03ac03700b7 0x1e62058037806e) (w 0x34c31881ff0301 0x2cd43ec40a58006 0x2be39988008153 0x1dcc0ad80e50151))) (q (q (w 0xc20e81951742 0x255c21087dc8153 0x2ee20e877b001a 0x2bc006831701d9) (w 0xfc03a80a90176 0x1e43bc808d001a 0x1d4201bc037083a 0x1de201fc0030182)) (q (w 0x2b2c01b4075881a 0x8c40a182ac80f3 0x24ac0b3825b031a 0x6cc14682910bee) (w 0x17a442e8bbd045e 0x1e4017408d8006 0x30fa017c75100ea 0xe7427340758006))))) (q (q (q (q (w 0x17ec1a78515019e 0x1e600180d3006e 0x98412e816716dd 0x4b40d980b28153) (w 0x1f0a057c5e913e6 0x70c05840bb810a 0xdc05787728163 0x2f940018161005e)) (q (w 0x2be3bd80370bd2 0x2f6057806b0efd 0x2f429680850f9d 0x200a05ec0af005e) (w 0x2bc05e880100d6 0x2cc4f9406b8ef2 0x17a409681b31352 0x9ec058878a815f))) (q (q (w 0x131c042851500f2 0x1424538852d0efe 0xc2bf803701a6 0xbc03587790ef6) (w 0xe04550880080d7 0x2b2c40181ff00e6 0x1ac017803707be 0x11e422482be80e7)) (q (w 0xdc3b9812d0c02 0x1cc017806b010a 0x1ce109806b8ef6 0x220c13084f30fb9) (w 0x3642f486231542 0xdc0ca81ff00f3 0x2c420d87de8163 0x8e417c83188163)))) (q (q (q (w 0x97444181b304c2 0x3642f483810c46 0x1dcc01b80b10167 0x1ac0178073010a) (w 0x14c4067877e80e7 0x159438684930bd6 0x24d453883af0892 0x17a433b881d0c46)) (q (w 0x128c001803701a6 0x14543ee40b18142 0x36405983f100f2 0x1e601b80b10836) (w 0x1e420d81610f85 0x145455040798006 0x2c403c83810efe 0x1e0c017806b00e6))) (q (q (w 0x229c08c881c80d7 0x862039c5e91416 0xbc077806b0572 0x25e04b878080f3) (w 0x1c8c38986f5002d 0x90442e881d0ade 0x5bc0b380178bd2 0x3f404c83bb04b2)) (q (w 0x2c6001805f11f6 0x2e8c1eb81af17c5 0x2ce02f816f0eaa 0x86c34d845f05c5) (w 0x2cc0418c070042 0x17c0b787551746 0x1dfc010c0030bd2 0xf7c01b80970162))))))) (q (q (q (q (q (q (w 0x96400b40838992 0x3f404c83bb02ce 0xdc1ef84c911f6 0x20c276809700be) (w 0x24dc51940178006 0xac401e800f0bfe 0xd3c48787370eda 0xffc263805f006e)) (q (w 0x1de4001812b023e 0x1fc3bc400f8a12 0x25c0418017001e 0x5e01080b0801f) (w 0x1bc007c00f0f01 0xbc0358079006e 0x5cc5f08a108043 0xf6001883b103a))) (q (q (w 0x129c01489e70d61 0xe7c468822d007a 0xc441d78241029a 0x189a014c05f0bd2) (w 0x276414482390912 0xebc4fc881d03ce 0x1fa01ec0030bd2 0x3c1ea85dd0052)) (q (w 0x843bc84ed006e 0xbc03580790072 0x2dfc10d83be801f 0xd2410d8c068043) (w 0x17a445e81bd0186 0x17c1208acb0042 0x17a41ef84c9012e 0xa601b80d9178e)))) (q (q (q (w 0x11ec41e893f13b9 0x2a8201cc5e911ae 0x1dd2037c7d90a26 0xe43bf806f0836) (w 0x3645e38029002a 0x14201cc03705ba 0x89407e83111596 0xa400a803900be)) (q (w 0xd3c2f48b41178e 0x3c06c807900d6 0x3e0018037005e 0x1a0a00ac6df0151) (w 0x102c00740298c96 0x484007402f8ef2 0x2e843b940398006 0x1ae399877480a3))) (q (q (w 0x3401784190efe 0xbe00781950072 0x1dfc0178229006d 0x22f2007c00f001a) (w 0xbe00181170722 0x17ec41d86770429 0x1f5402687ea806f 0x2d345f2851c8073)) (q (w 0x284c2f482630a0e 0xe400f889d08aa 0xc007857f0f0a 0x1e66258a1480df) (w 0x82414c821f05c2 0xcd440e88bd106e 0x7c44e806f0fba 0x15fc264803908aa))))) (q (q (q (q (w 0xe6001800f0f0a 0x1cc08e84a70cdd 0x207431181b30ac2 0x13b42bf800f0bd2) (w 0x1e0c3c280390006 0x188a01cc03f082e 0x19e436d406f92ee 0x8ec35e830301ce)) (q (w 0x96c130856909de 0x5bc131804d133a 0x90c2bf877f009b 0x1584129806e80e7) (w 0x1cc0e8837909f6 0xc007854b069e 0xe601f8039082e 0x1de2026c2430099))) (q (q (w 0x109201cc7510072 0x1be01c803f082e 0x22f442e8a1302f9 0x1bc3bc407388aa) (w 0x87c03c83b680df 0x85405187df0412 0x6cc148801d0fda 0x17a440e80371352)) (q (w 0xc00787850992 0xde0078776803b 0xa041048c4b05c1 0x2714150844b0982) (w 0x49c34181a9016a 0xc10385fb073e 0x30341fa82c100f3 0xdc3ba8781040e)))) (q (q (q (w 0x7425186410992 0xfc03789a30486 0x72200ec0390572 0x1d4400e80398006) (w 0x11fc2528b4a803b 0x191a037c5630cba 0xf94369865b04be 0x11fc01d85a70606)) (q (w 0x19740e7895509ee 0x1eea01dc56302de 0x7600e8acb001e 0x28d40b7866b1721) (w 0xafc4d083450506 0x1fe395812d0582 0x5e40278563041d 0x1a7c32486bb1392))) (q (q (w 0x19ac5088a5f147e 0xa0c4f38a351646 0x6c422a84530542 0x1aec107404f8006) (w 0x20434386b5134a 0x12bc259847f090e 0x28640d880d5009e 0x276c11582bf13b2)) (q (w 0xdc027c12d0582 0xb04103807e8103 0x67c50d8269025a 0x7409680370102) (w 0x206007809280ff 0x12bc25984750dd5 0x11b443540838cd6 0x1fc22580810446)))))) (q (q (q (q (q (w 0x292c59c40818006 0x268c4d480c3069a 0x17a40de88bd0106 0xdc2bf84c90f0a) (w 0x1dca040c081003a 0x2254219408380fe 0x128c0408083170a 0xc007801d01de)) (q (w 0x192459e83928103 0x1b843e685830ab2 0x268c538885d02e6 0x14ec29c820513b2) (w 0x1f3c41d88bd0bd2 0xc25182bb0fa6 0x1fc0408037010a 0x2cf43244083803a))) (q (q (w 0x14e42c186e10ab2 0x21744d481730f02 0x22f40de89d91346 0x1e1449685e91076) (w 0x7401b808100fe 0x20e0018083001e 0x2d2a049c1e50dc1 0x8f40db856106ca)) (q (w 0x159434040978992 0x3ec25380cd02b2 0xcb41f0810b085a 0x112c02f839f180e) (w 0x24c4d240a3889a 0x6dc04b83650956 0x28c3ba806f0efe 0x114c11187810ef2)))) (q (q (q (w 0x17ec1a784c9089a 0x5fa037c0030116 0x15dc12a808f0082 0xb94289838706fa) (w 0x131c11e81b710a2 0x1de401d87750efe 0x10ca01dc0030116 0x1cdc024803b062e)) (q (w 0x1424077876d0946 0x28403787811492 0x20401b800f0106 0xb5a00ec01d00fe) (w 0xafc146800311be 0xc2f480d3025a 0xafc14c80908077 0x27341e34041825a))) (q (q (w 0x72024c12d106e 0x2cd43bc406f8832 0x1fe037801d082a 0xbbc004831500d9) (w 0x2b41ad84410fca 0x5bc39985b90b82 0x484562818109ca 0x2d843ea87f1014e)) (q (w 0x128c2648429107e 0x3c28f85df001a 0x4b40a540098006 0xa5c40981bf0092) (w 0x1dd4096800f001a 0xc5d087730012 0x2600e806f00fe 0xdc28f84550075))))) (q (q (q (q (w 0xee3b980370082 0x22020c0031741 0x7403780410076 0x1ed409040098f02) (w 0x74004806f0006 0x7400180508013 0xc12b40098012 0xee001829c803b)) (q (w 0xcaa024c00302a5 0xc1a740518006 0x1be001823e80db 0xdfa03fc003054d) (w 0xc15040818006 0x22e00189bc8107 0x2912047c0031719 0xc4d540918006))) (q (q (w 0x25e00181cc8127 0xffa051c0030239 0xc06340a78006 0x2b600181e28153) (w 0x34a058c00304f5 0xc61440b38006 0x4e0018012816b 0xf1204ec0030139)) (q (w 0xc1dd40bd8006 0xe001801e817f 0x7a200fc0090ef5 0x7c209800f005a) (w 0xa6408940c18ea2 0x8bc40e885d0522 0x316209801e8187 0xf92063c00f03d1)))) (q (q (q (w 0x2fc47140c98862 0x96c13085ab0472 0x2c8c0da80928197 0x5fc446818f03a6) (w 0x2e5c282853102ca 0x143c263800f0146 0xecc05640a38bba 0x18c405280891142)) (q (w 0x7c3c281ff0166 0x9c4025802e8113 0x304004800f0eee 0x2240ff80b307de) (w 0xae42088218805f 0x30400f802f01de 0x12e00788cc805f 0x29602d8089805e))) (q (q (w 0x1de2044c0890f05 0x224006877f05ba 0xbe05280c1005e 0x143c540898142) (w 0x103c00f40a18f32 0x16ac5598b8a814b 0x226412d8569017e 0x5bc4fa862304c2)) (q (w 0x3c01780b70992 0x232a056c0c10012 0x27640b681670922 0x245c4d8805316a6) (w 0x5ec3e140cf81a2 0x1e12069c7cd0fa6 0x2b406980d7800a 0x294044802f003e))))))))) (q (q (q (q (q (q (q (w 0x5c3ea40ad8182 0x32a00bc00f0992 0x9045d183d7035e 0x1dd40b7805f0eaa) (w 0xfbc01784c9002e 0x2b40608089014a 0x15340c58534802f 0x6ac03483410686)) (q (w 0x28c2b0857310a6 0x28e052877480d3 0xfbc004806d00d1 0x177408d80a7098e) (w 0x1dfc051805f0482 0x2b400b8037019e 0x5e060802f0112 0xde007805503d1))) (q (q (w 0x3c18b814903d1 0x10418787fa80d3 0x12c3b9803700d2 0xbe060802f002e) (w 0x5c0178101018d 0x6d404140178f02 0xbe0c8819302ce 0xdb42d380c90a69)) (q (w 0x19744aa84f71566 0x73c48b80bf0ac6 0x8e41a5406982de 0x14c4ec816d06e6) (w 0x26c44fc83090912 0xf8a044c0d1122e 0xb3438c85890a92 0x5d4421864d072e)))) (q (q (q (w 0x1ec2d185ef05ea 0x28d41dc882d010e 0x35c3b940878ac6 0x5d40438094814b) (w 0x29c403d83b90eee 0x5c2b1800f0992 0x191c3438b5680f7 0x14d424987030e1a)) (q (w 0x168c2f784f506da 0x276443c80d50b42 0x158c1848b530c46 0x256052801e810f) (w 0x5a03dc3ef00f6 0x1ee3bf807b14e2 0x14f4342809f04b9 0x210c19c82390522))) (q (q (w 0x6ac037801c813f 0x1e3409d807700fe 0xe0c39482710e82 0x7c00b87c30fc6) (w 0xbbc01280270056 0x1b405984e306ba 0x245a00ec00f0162 0x14d2052c309091a)) (q (w 0xd0444c8397086a 0xbc41868165063e 0x15842b285030a0a 0x2f5a053c5dd07de) (w 0x29c1dc8b53146a 0x1bc04840a79156 0x4ec1c180770356 0x29c05087d30e7e))))) (q (q (q (q (w 0x2400e8aad014a 0x21401585dd007e 0x4401382cb0a62 0x138c1ae82ef004a) (w 0x103c007806d0166 0x14540588017003e 0x96a008c07b098e 0x25c032823102ca)) (q (w 0x442fd855d034a 0xac27180b106ba 0x131c2ee840f0a2a 0x3c03680b300f6) (w 0x4600f80170afe 0x256a00ec0c50ea1 0x50c4f38081161a 0x2efc1d1802f02da))) (q (q (w 0x1ddc019805f1276 0x1b460682c1051a 0x81c00f8009001e 0x76008801d002e) (w 0x3022012c0470fc5 0x36c41782610442 0x7404a40278dde 0x23ec32286b4803b)) (q (w 0x2fc2015c68f026a 0x2cf4190402f819a 0xcc084800100ae 0x5f421f85ad0476) (w 0x66436d86f30d06 0x305c16082910892 0x1c6c2b38471181a 0x177c42e863d103a)))) (q (q (q (w 0x7c1f7857f0992 0x20b410382b90bf6 0x5c00e85e90022 0x1ec00687828067) (w 0x110a019c033008f 0x8ec59c808900a6 0x9743b2816d0b56 0x1f3405e80b504c2)) (q (w 0x207453884910fd6 0x17a400784c9021a 0x4400e80170066 0x19620787d480a7) (w 0x10ba037c40f0eb5 0x1de42e881d0aca 0x19403780690efd 0xfbc004800f0992))) (q (q (w 0x5c00f80110826 0x3c53887ea80cb 0x38c12c80be80df 0x114421f802b0156) (w 0x207403b81c70172 0xf6c015c66710ba 0x104c032822500de 0x2403684c900a6)) (q (w 0x5c2ef803307de 0x14e00f8011003a 0x17ac2c085830415 0x217440e81c70ac2) (w 0xf4032c5e90622 0x1d7402f83110482 0x2400787c5016a 0x7401985e907de)))))) (q (q (q (q (q (w 0x14c2ee84c70022 0x207a019c0a3002e 0x9c000805705a6 0x124424486e10daa) (w 0x17c0324027903a 0xcc33380270b92 0x13b426385dd0146 0xfbc00484c900a6)) (q (w 0x5c00e801f0022 0x1f3402088108013 0x2600480468023 0x2401b401d8096) (w 0x9e00e8782803f 0x3e007801b0851 0x17a44168101004d 0x5c00f800f09fa))) (q (q (w 0x1d4a004c009003a 0x1de420687590486 0x69c3f3400f8ef6 0x1e2a007c00f0f8a) (w 0x5e00780670a12 0x3c00b83a50f91 0xfc2068218801f 0x762068750802f)) (q (w 0x5e3bc80170eed 0x28e44f388490d19 0x20c07f8bf90986 0x203c3f181f30a5a) (w 0x276450c81b1015e 0x4b404589f3057e 0x1b74373401f8012 0x2fec0df89e70d1a)))) (q (q (q (w 0x1df43ba80830986 0x276450c89a30a5a 0x22c42782c109c2 0x7c2fd8009025a) (w 0x7e00b87830812 0x24096808b0031 0x1a34261852c8033 0x17c44f3866b0032)) (q (w 0x268c06a81b10106 0x8ac15f89d91432 0x7c3bb401993e6 0x1fd40578018803f) (w 0x22c096801f0ff6 0x240078017021a 0x14b2007c77b0ee6 0x80c0fd807114e2))) (q (q (w 0x74045812d0582 0x1ddc3c18009001e 0x3e3b9877b0ef2 0x5e04188971469) (w 0x112c25385b30c49 0x12a4009401980a2 0x238447983cd1046 0x7e004877c803b)) (q (w 0x29dc50c8359002d 0xb0415f84e1139a 0x23a00bc2d11346 0x26cc13081910062) (w 0x30c4d482e102ce 0x17a422a86030006 0xaf2001c04d0486 0x2264193828d0312))))) (q (q (q (q (w 0x7425384ab0032 0x7c3ba82d1002e 0xc3a88785082e 0x71a001c03f001e) (w 0x20ca00bcbeb141e 0x3074383850b0dae 0x189431183730926 0xb44225874d0b66)) (q (w 0xc3bd401980a2 0x2403c87da8007 0x285404c8012803b 0x6a448080350d4a) (w 0x5c416a82d10d06 0x105c00e8775073e 0x303403982c10f0a 0x15fc320800b040e))) (q (q (w 0x268c00183f50486 0xe3bd8751001e 0x1dec004808b009d 0x1ab2001c00f0006) (w 0xd9c5918a3509e6 0x7cc041844701fe 0xafc27086451432 0x2e16889d90582)) (q (w 0x1de43b980030f05 0x1d2007c0850007 0x1d42001c0030116 0xc00740138116) (w 0x2442001c77b0012 0x27e411c85a9141e 0x7744d884890922 0x3e48b80d116a6)))) (q (q (q (w 0x132c36085ed0075 0x285421f8c551336 0x180c0de881d038e 0x3c2f4883b150e) (w 0xbc4ff401d941e 0x79409a80590f7a 0x9e19c86e10d22 0xbe16d88bf17e9)) (q (w 0x4a018c0550005 0xc0188009005a 0x4e56580038ef6 0x4c00180430f05) (w 0x1dec0018b350832 0x16ac59c843a8007 0xb0412d826101e2 0xc2518a1903ba))) (q (q (w 0x17a4311881d06e6 0xb645d808c8027 0x4ec4da88a11575 0x18c4028890a8063) (w 0x58c42140338006 0xdcc24480c3006f 0xb0442e881d1312 0x7c2f4894d114e)) (q (w 0x1de420980028077 0x9740b184bc807b 0x253401d810f025e 0xee00f881d0bd2) (w 0xdd201ec03d0ea1 0x18c445086110766 0x11e03f821d00fe 0x1e12025c40f0005))))))) (q (q (q (q (q (q (w 0xca026c0030ba6 0xf0c10b88b50a62 0x4cc0fa844b008e 0x1ddc3c287750016) (w 0x3bc001804b009a 0xd1a005c01f007a 0x26c450581fd0502 0x3445d98309159a)) (q (w 0xa019ca6d0246 0x266c4574047880e 0x2fd412d826109d6 0x136261816f00c2) (w 0x2932027c12914dd 0xd9c2858a090e9a 0x261c02f8a0300a3 0x7c00184a30fc6))) (q (q (w 0x126401840538012 0x142018c78d0e82 0xc402f8a0305a2 0x1343bf804f00a6) (w 0x12c01980470eee 0xf400184a30016 0x70413f400b803e 0x1d3426180b90bda)) (q (w 0x27c061842f0796 0xc2518013141e 0x217401d881d06e6 0x7c4ec85e90366) (w 0x2c0018371007a 0x128c20380b68017 0x2ad447040138006 0x16a42d584910912)))) (q (q (q (w 0xc25189f91362 0x1cc45268aa88063 0x142c15b844b116a 0x17c50183670716) (w 0xc43b98005010a 0x1ee4012801305a2 0x2c01e80030946 0x24aa002c04b003e)) (q (w 0x16a411c872d006e 0x27e4248848903ba 0x7c184881d122e 0xdc400140138bd2) (w 0x128c00b80ba804b 0x7c01e80130006 0x128c031801c802f 0xf450780130006))) (q (q (w 0x140128017003e 0x1e043bc800b0096 0x41c1008aa0800b 0x2d4c1308bb509e6) (w 0x4ba005c3ef01b2 0x7c00280d9066e 0x2143b980050016 0x1143c2400b807e)) (q (w 0x1e0a009c3ef0946 0x10c002400b8016 0x2a40168004802f 0x2c00b82b90432) (w 0x5e00283ef119a 0x5c00280130005 0x7601c87508027 0x90400a4017802e))))) (q (q (q (q (w 0x106c3ba805f059e 0x7c06c8bc70006 0x169c62d4015800a 0x6f43968a4716fe) (w 0x1c2518015028e 0x3645e385e90006 0x5c4668005003e 0x2c00283ef0026)) (q (w 0x4e02a800b8f06 0x5600184270015 0x7c0028af30851 0xc6c2158764802f) (w 0x543ba800d000a 0x96009800b0006 0xb6006806b0fb9 0xc6005841d0005))) (q (q (w 0x14009802d0015 0xb432f8016805b 0x9400985df003e 0xc400a80230bd2) (w 0xc00283ef0016 0x1dfc00d80058f02 0x142bf809a8017 0x1ddc043877e8027)) (q (w 0x1400184a30026 0x1f44114015807a 0xa3400c83e907c6 0x1400184a304e2) (w 0x98200bc2d1007a 0xc9c01a80f516c6 0xb444ec832d063e 0x161c47686228033)))) (q (q (q (w 0xaf40fd80190b0a 0x1dd41688017057e 0x5427680130eee 0x7c4ec87850096) (w 0x3bc10c8005007a 0x4e3c182b9007a 0x166424988ff0bd5 0x159419a84490e1a)) (q (w 0x29c440e885d0ace 0xf400280030946 0x152009c0090026 0x1de4009800d0016) (w 0x12200ac7730027 0x5200bc64d0d26 0x5200cc00301ae 0x101c3f44015810a))) (q (q (w 0x1425180690037 0x240018013013a 0x2400d80028047 0x6c044802a8037) (w 0x177402587db00ba 0x128c04e80231012 0x4c002857f0006 0x6e00480150032)) (q (w 0x2dac01380b9005d 0xc25187b3001e 0x17a42998b870026 0x2072007c0050032) (w 0x1dd402f80210bd6 0xc251800f0096 0x251c2f48533170e 0x6400a801b007a)))))) (q (q (q (w 0x1043e5400f800a 0x1f42004c009101a 0x1e0a00ac01300aa 0x3c00a80198082) (w 0x344cf8010802b 0x6400280090fa2 0x1de4009800f002a 0x942007c0430013)) (q (w 0x134c00b85a90002 0x159c5ac821b148e 0x217440e82910532 0x2429988bd111a) (w 0x3c0028a710bd2 0x6640144001803e 0x121460682c10522 0x207438d856708e2))) (q (q (w 0xc000820710ba 0x15fc15c863d0012 0x177c00785fb000a 0x24c10d84d88003) (w 0xc00384a308b6 0x14cc2f485fd170e 0xa040028009001e 0x223400080d9178e)) (q (w 0x2400780050a66 0x6000801f003a 0x43c1400380b6 0x4006800a8003) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h27 h28 h31 h44 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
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
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1195,(R u108 Z2201 108),Z3178⟩,⟨Z372,(R u21 Z1452 21),Z2391,Z3446⟩,⟨(R u108 (R u92 Z601 92) 108),(R Z1786 u33 33),Z2639,Z3749⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1996 101),Z2862,(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u108 Z2263 108),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R Z1525 u14 14),(R Z2429 u127 127),Z3503⟩,⟨Z782,(R (R Z1841 u52 52) u164 164),Z2685,Z3818⟩,⟨(R u21 Z1050 21),Z2029,(R u57 Z2923 57),Z4023⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R u101 Z2304 101),(R Z3315 u127 127)⟩,⟨(R Z481 u14 14),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2488,Z3601⟩,⟨Z823,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771,Z3906⟩,⟨(R u85 Z1105 85),Z2056,(R u121 Z2942 121),Z4048⟩⟩,⟨⟨Z163,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R Z2354 u14 14),Z3384⟩,⟨Z530,(R Z1736 u33 33),Z2588,Z3665⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),Z2806,Z3931⟩,⟨(R u85 Z1156 85),Z2135,(R u92 Z3091 92),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1201,(R u108 Z2251 108),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),(R u63 Z2398 63),Z3470⟩,⟨Z660,Z1797,Z2644,Z3755⟩,⟨Z995,Z2009,(R (R (R Z2880 u52 52) u64 64) u184 184),Z3964⟩⟩,⟨⟨(R u65 Z69 65),Z1226,(R u108 Z2267 108),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z449 65),Z1539,Z2444,Z3519⟩,⟨Z794,Z1845,Z2692,Z3823⟩,⟨(R u85 Z1066 85),Z2034,(R u57 Z2927 57),Z4027⟩⟩,⟨⟨Z149,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3321⟩,⟨Z505,Z1656,Z2541,Z3632⟩,⟨Z897,(R u37 Z1908 37),(R Z2778 u53 53),Z3910⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R u121 Z2973 121),Z4070⟩⟩,⟨⟨Z179,(R u92 Z1434 92),Z2367,Z3415⟩,⟨Z551,Z1754,Z2592,Z3690⟩,⟨Z942,(R u37 Z1960 37),(R u63 Z2823 63),Z3937⟩,⟨(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63),Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,Z1206,(R u108 Z2255 108),Z3204⟩,⟨Z402,Z1504,(R u63 Z2402 63),Z3475⟩,⟨Z762,Z1811,Z2675,Z3767⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2019,Z2888,Z3972⟩⟩,⟨⟨(R u1 Z90 1),Z1235,(R u108 Z2273 108),Z3304⟩,⟨Z462,Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z799 u14 14),Z1867,Z2753,Z3866⟩,⟨(R u21 Z1078 21),Z2043,(R u121 Z2931 121),Z4038⟩⟩,⟨⟨Z154,(R u92 Z1316 92),Z2335,Z3325⟩,⟨(R u27 Z518 27),Z1726,Z2560,Z3641⟩,⟨Z903,(R u37 Z1913 37),Z2793,(R (R Z3918 u14 14) u78 78)⟩,⟨Z1128,(R u57 Z2080 57),(R u121 Z2978 121),Z4076⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u92 Z1438 92),Z2382,Z3424⟩,⟨Z566,Z1765,Z2607,Z3701⟩,⟨Z946,(R u37 Z1971 37),Z2838,(R (R Z3944 u14 14) u78 78)⟩,⟨Z1182,Z2183,(R u63 (R u57 Z3118 57) 63),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1216,(R u108 Z2259 108),Z3208⟩,⟨(R u1 Z408 1),Z1515,Z2415,Z3495⟩,⟨Z774,Z1822,Z2679,Z3810⟩,⟨(R u92 Z1030 92),Z2024,Z2908,Z3979⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),(R u37 Z2281 37),Z3308⟩,⟨Z474,Z1606,(R u108 Z2472 108),Z3548⟩,⟨Z811,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2767,Z3897⟩,⟨(R u21 Z1083 21),Z2049,(R u121 Z2936 121),Z4042⟩⟩,⟨⟨Z158,(R u27 Z1355 27),Z2346,Z3351⟩,⟨(R u27 Z522 27),Z1730,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3649⟩,⟨Z922,(R u101 Z1934 101),Z2799,Z3925⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2982 121),Z4105⟩⟩,⟨⟨Z335,(R u92 (R Z1443 u91 91) 92),Z2387,Z3430⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1774,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3742⟩,⟨(R Z959 u17 17),(R Z1983 u167 167),(R (R Z2853 u117 117) u127 127),(R (R Z3951 u14 14) u78 78)⟩,⟨Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3155 u117 117) u127 127),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4137,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1197,(R u108 Z2205 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z373,(R u21 Z1456 21),(R u63 Z2392 63),Z3447⟩,⟨(R u108 (R u92 Z610 92) 108),(R Z1787 u33 33),Z2641,Z3752⟩,⟨Z989,(R u101 Z1997 101),Z2863,(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z62 65),Z1222,(R u108 Z2264 108),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R Z1526 u14 14),Z2435,Z3505⟩,⟨Z783,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2686,Z3820⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2030,(R u57 Z2924 57),Z4024⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1282 u81 81) u91 91),(R u101 Z2317 101),Z3317⟩,⟨(R Z484 u14 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3603⟩,⟨Z883,Z1905,(R Z2775 u53 53),Z3907⟩,⟨(R u85 Z1106 85),Z2057,(R u121 Z2943 121),Z4067⟩⟩,⟨⟨Z164,(R u92 Z1431 92),(R Z2355 u14 14),Z3385⟩,⟨(R u27 Z531 27),(R Z1737 u33 33),Z2589,Z3666⟩,⟨(R Z932 u81 81),(R u101 Z1941 101),(R u63 Z2811 63),Z3932⟩,⟨(R u85 Z1158 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u108 (R u92 Z3097 92) 108),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,(R u108 Z2252 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),(R u85 Z1493 85),(R u63 Z2399 63),Z3471⟩,⟨(R (R Z669 u69 69) u78 78),Z1799,Z2645,Z3756⟩,⟨Z1001,Z2011,(R (R (R Z2881 u52 52) u64 64) u184 184),Z3966⟩⟩,⟨⟨(R u65 Z70 65),Z1227,(R u108 Z2268 108),Z3301⟩,⟨(R u65 Z450 65),Z1541,Z2450,Z3521⟩,⟨Z795,(R u108 Z1846 108),Z2697,Z3824⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2035,(R u57 Z2928 57),Z4030⟩⟩,⟨⟨Z150,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3322⟩,⟨Z512,Z1712,Z2547,Z3635⟩,⟨Z898,(R u37 Z1910 37),Z2790,Z3911⟩,⟨(R u85 Z1110 85),(R u57 Z2070 57),(R u121 Z2974 121),Z4071⟩⟩,⟨⟨Z186,(R u92 Z1435 92),Z2369,Z3417⟩,⟨Z556,Z1755,Z2593,Z3691⟩,⟨Z943,(R u37 Z1961 37),(R u63 Z2824 63),Z3938⟩,⟨(R u85 Z1170 85),Z2161,(R u57 Z3111 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1213,(R u108 Z2256 108),Z3205⟩,⟨Z403,Z1507,Z2404,Z3488⟩,⟨Z764,(R Z1813 u97 97),Z2676,Z3769⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2020,Z2901,Z3973⟩⟩,⟨⟨(R u1 Z91 1),(R u57 (R u27 Z1239 27) 57),(R u108 Z2275 108),Z3305⟩,⟨Z463,Z1587,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨(R Z800 u14 14),(R u37 Z1873 37),Z2764,Z3868⟩,⟨(R u21 Z1080 21),Z2045,(R u121 Z2932 121),Z4039⟩⟩,⟨⟨Z155,(R u92 Z1325 92),Z2340,Z3326⟩,⟨Z519,Z1727,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩,⟨(R Z904 u17 17),(R u37 Z1914 37),Z2794,Z3919⟩,⟨Z1129,(R Z2086 u33 33),(R u121 Z2979 121),Z4077⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1439 92),Z2383,Z3425⟩,⟨Z567,Z1770,Z2613,Z3703⟩,⟨(R u27 Z953 27),(R u37 Z1972 37),Z2839,(R (R Z3946 u14 14) u78 78)⟩,⟨Z1187,Z2185,(R u121 Z3137 121),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1217,(R u108 Z2260 108),Z3209⟩,⟨(R u1 Z414 1),Z1518,Z2417,Z3496⟩,⟨Z775,Z1825,Z2680,Z3811⟩,⟨Z1038,Z2025,Z2909,Z4017⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),Z3310⟩,⟨Z475,Z1620,(R u108 Z2474 108),Z3550⟩,⟨Z812,(R u101 Z1889 101),Z2768,Z3900⟩,⟨(R u21 Z1084 21),Z2051,(R u121 Z2939 121),Z4043⟩⟩,⟨⟨Z159,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2351 u14 14),Z3372⟩,⟨(R u27 Z524 27),Z1732,Z2580,Z3651⟩,⟨Z924,(R u101 Z1936 101),(R Z2802 u117 117),Z3928⟩,⟨(R u21 Z1141 21),(R u121 Z2106 121),(R u121 Z3027 121),Z4106⟩⟩,⟨⟨Z336,(R u92 (R Z1444 u91 91) 92),(R u63 Z2388 63),Z3441⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1775,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3745⟩,⟨Z969,(R u101 Z1985 101),(R (R Z2856 u117 117) u127 127),(R (R Z3952 u14 14) u78 78)⟩,⟨Z1191,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1199,Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R (R Z1470 u31 31) u157 157),(R u63 Z2394 63),Z3449⟩,⟨(R (R Z640 u5 5) u14 14),(R Z1788 u33 33),Z2642,Z3753⟩,⟨Z990,(R u101 Z1998 101),Z2869,(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z65 65),Z1223,(R u108 Z2265 108),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1530,Z2437,Z3506⟩,⟨Z784,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3821⟩,⟨(R u85 Z1060 85),Z2031,(R u57 Z2925 57),Z4025⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u101 Z2320 101),Z3318⟩,⟨Z495,(R u92 Z1633 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3604⟩,⟨Z894,(R u37 Z1906 37),(R Z2776 u53 53),Z3908⟩,⟨(R u85 Z1107 85),Z2060,(R u121 Z2944 121),Z4068⟩⟩,⟨⟨Z165,(R u92 Z1432 92),Z2358,Z3386⟩,⟨(R u27 Z532 27),Z1750,Z2590,Z3668⟩,⟨Z936,Z1958,(R u63 Z2814 63),Z3933⟩,⟨(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u108 (R u92 Z3098 92) 108),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1204,(R u108 Z2253 108),Z3192⟩,⟨Z400,Z1500,Z2400,Z3472⟩,⟨Z724,Z1808,Z2646,Z3757⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2016,(R (R (R Z2884 u52 52) u64 64) u184 184),Z3969⟩⟩,⟨⟨(R u65 Z71 65),Z1228,(R u108 Z2269 108),Z3302⟩,⟨Z455,Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨Z796,(R u108 Z1849 108),Z2698,Z3825⟩,⟨Z1076,Z2036,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4031⟩⟩,⟨⟨Z151,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3323⟩,⟨(R u27 Z515 27),Z1723,Z2548,Z3637⟩,⟨Z899,(R u37 Z1911 37),Z2791,Z3914⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u121 Z2976 121),Z4072⟩⟩,⟨⟨Z191,(R u92 Z1436 92),Z2372,Z3418⟩,⟨(R Z559 u91 91),Z1758,Z2594,Z3694⟩,⟨(R u27 Z944 27),(R u37 Z1969 37),(R u63 Z2826 63),(R (R Z3940 u14 14) u78 78)⟩,⟨(R u85 Z1171 85),Z2168,(R u57 Z3112 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4162,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,(R u108 Z2257 108),Z3206⟩,⟨Z404,Z1511,Z2409,Z3489⟩,⟨Z771,(R Z1814 u97 97),Z2677,Z3773⟩,⟨(R u92 Z1017 92),Z2022,Z2906,Z3974⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2276,Z3306⟩,⟨Z469,(R (R Z1601 u91 91) u127 127),(R u108 Z2462 108),Z3546⟩,⟨(R Z801 u14 14),(R u37 Z1875 37),Z2765,Z3895⟩,⟨(R u21 Z1081 21),Z2046,(R u121 Z2934 121),Z4040⟩⟩,⟨⟨Z156,(R u92 Z1328 92),Z2341,Z3327⟩,⟨(R u27 Z520 27),Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨(R Z906 u17 17),(R Z1931 u166 166),Z2796,Z3922⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u121 Z2980 121),Z4103⟩⟩,⟨⟨Z331,(R u92 Z1440 92),(R u63 Z2385 63),Z3427⟩,⟨Z570,Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3704⟩,⟨(R u27 Z954 27),(R u37 Z1973 37),Z2842,(R (R Z3949 u14 14) u78 78)⟩,⟨Z1188,Z2188,(R u121 Z3138 121),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1218,(R u108 Z2261 108),Z3210⟩,⟨(R u1 Z415 1),(R Z1521 u14 14),Z2421,Z3500⟩,⟨Z776,Z1831,Z2681,Z3816⟩,⟨(R u21 Z1044 21),Z2026,Z2910,Z4019⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1254 57),(R u37 Z2285 37),(R Z3312 u127 127)⟩,⟨Z479,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u108 Z2479 108),Z3551⟩,⟨Z813,(R u101 Z1891 101),Z2769,Z3901⟩,⟨(R u21 Z1085 21),Z2053,(R u121 Z2940 121),Z4046⟩⟩,⟨⟨Z160,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R Z2352 u14 14),Z3375⟩,⟨(R u27 Z528 27),(R Z1734 u33 33),Z2583,Z3661⟩,⟨Z927,(R u101 Z1937 101),(R Z2803 u117 117),Z3929⟩,⟨(R u21 Z1142 21),(R Z2112 u97 97),(R u121 Z3039 121),Z4107⟩⟩,⟨⟨Z346,(R u92 (R Z1445 u91 91) 92),Z2389,Z3443⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1782,Z2630,Z3746⟩,⟨Z981,(R u101 Z1987 101),(R (R Z2858 u117 117) u127 127),(R (R Z3953 u14 14) u78 78)⟩,⟨Z1193,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4139,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1200,(R u108 Z2250 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u85 Z1487 85),Z2395,Z3469⟩,⟨Z657,(R Z1791 u33 33),Z2643,Z3754⟩,⟨Z992,(R u101 Z2000 101),Z2875,Z3963⟩⟩,⟨⟨(R u65 Z68 65),Z1224,(R u108 Z2266 108),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1533,Z2439,Z3517⟩,⟨Z787,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2690,Z3822⟩,⟨(R u85 Z1062 85),Z2033,(R u57 Z2926 57),Z4026⟩⟩,⟨⟨Z141,Z1305,(R u101 Z2322 101),Z3319⟩,⟨Z501,(R u92 Z1637 92),(R u121 Z2516 121),Z3613⟩,⟨Z896,(R u37 Z1907 37),(R Z2777 u53 53),Z3909⟩,⟨(R u85 Z1108 85),Z2064,(R u121 Z2945 121),Z4069⟩⟩,⟨⟨Z174,(R u92 Z1433 92),Z2361,Z3412⟩,⟨Z534,Z1752,Z2591,Z3670⟩,⟨(R u27 Z941 27),(R u37 Z1959 37),(R u63 Z2815 63),Z3936⟩,⟨(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4146,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1205,(R u108 Z2254 108),Z3200⟩,⟨Z401,Z1501,(R u63 Z2401 63),Z3473⟩,⟨Z731,Z1810,Z2674,Z3765⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2017,(R (R (R Z2885 u52 52) u64 64) u184 184),Z3970⟩⟩,⟨⟨(R u1 Z89 1),Z1231,(R u108 Z2271 108),Z3303⟩,⟨Z459,(R Z1547 u78 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z797,(R u108 Z1855 108),Z2699,Z3854⟩,⟨(R u21 Z1077 21),Z2042,(R u121 Z2930 121),Z4035⟩⟩,⟨⟨Z152,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3324⟩,⟨Z516,Z1724,Z2551,Z3639⟩,⟨Z901,(R u37 Z1912 37),Z2792,Z3916⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z2977 121),Z4075⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u92 Z1437 92),(R Z2377 u78 78),Z3420⟩,⟨Z565,(R Z1760 u97 97),Z2606,Z3697⟩,⟨(R u27 Z945 27),(R u37 Z1970 37),(R Z2829 u53 53),(R (R Z3943 u14 14) u78 78)⟩,⟨Z1180,Z2170,(R u63 (R u57 Z3117 57) 63),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,(R u108 Z2258 108),Z3207⟩,⟨Z405,Z1513,Z2413,Z3491⟩,⟨Z772,Z1818,Z2678,Z3774⟩,⟨(R u92 Z1020 92),Z2023,Z2907,Z3978⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1245 57),(R u37 Z2278 37),Z3307⟩,⟨Z473,(R (R Z1605 u91 91) u127 127),(R u108 Z2468 108),Z3547⟩,⟨Z809,(R u37 Z1879 37),Z2766,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u21 Z1082 21),Z2047,(R u121 Z2935 121),Z4041⟩⟩,⟨⟨Z157,Z1339,Z2343,Z3328⟩,⟨Z521,Z1729,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3647⟩,⟨(R Z908 u17 17),(R u101 Z1932 101),Z2797,Z3923⟩,⟨(R u21 Z1132 21),(R u121 Z2096 121),(R u121 Z2981 121),Z4104⟩⟩,⟨⟨Z334,(R u92 (R Z1441 u91 91) 92),Z2386,Z3428⟩,⟨Z576,Z1773,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3706⟩,⟨(R u27 Z956 27),(R u37 Z1974 37),Z2851,(R (R Z3950 u14 14) u78 78)⟩,⟨Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1219,(R u108 Z2262 108),(R u63 Z3225 63)⟩,⟨(R u1 Z417 1),(R Z1524 u14 14),Z2426,Z3501⟩,⟨Z777,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2684,Z3817⟩,⟨(R u21 Z1046 21),Z2028,Z2911,Z4022⟩⟩,⟨⟨(R Z113 u131 131),(R u121 Z1268 121),(R u37 Z2287 37),(R Z3314 u127 127)⟩,⟨(R Z480 u14 14),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2485,Z3598⟩,⟨Z822,(R u101 Z1895 101),Z2770,Z3903⟩,⟨(R u85 Z1103 85),Z2055,(R u121 Z2941 121),Z4047⟩⟩,⟨⟨Z161,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3376⟩,⟨(R u27 Z529 27),(R Z1735 u33 33),Z2586,Z3663⟩,⟨Z929,(R u101 Z1938 101),(R Z2804 u117 117),Z3930⟩,⟨(R (R Z1154 u31 31) u151 151),Z2117,Z3052,Z4110⟩⟩,⟨⟨Z371,Z1447,(R u63 Z2390 63),Z3445⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1785,Z2636,Z3747⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1995 101),Z2859,(R (R Z3954 u14 14) u78 78)⟩,⟨Z1194,(R u108 Z2198 108),Z3168,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
