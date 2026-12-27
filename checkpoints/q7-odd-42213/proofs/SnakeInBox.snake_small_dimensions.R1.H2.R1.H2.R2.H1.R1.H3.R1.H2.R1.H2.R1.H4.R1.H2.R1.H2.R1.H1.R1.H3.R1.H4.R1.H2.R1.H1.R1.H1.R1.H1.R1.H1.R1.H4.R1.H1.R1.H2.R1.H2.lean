import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2690333 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (lf 303139) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 10268778629) (lf 116560312827956) (lf 10268778629) (lf 10268778629)) (lf 1532077) (lf 1925327) (lf 1974385)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 6107603027) (lf 9445872513900345131228)) (node (lf 10404369013426366930962) (lf 35738222026781) (lf 68725987057741) (lf 3195211))) (node (node (node (lf 1089541) (lf 11274616867) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1630403) (lf 1108016365720617126)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 11879686309) (lf 15906480325) (lf 1153054011597390000)) (node (node (lf 7822230220957683957892) (lf 16107044971) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 50583239688212) (lf 141304157438144)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 14430101703) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 14227767363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 14966972615) (lf 2056419)) (node (lf 5838921751) (lf 1098981675319574692) (lf 51682885550102) (lf 3178773)) (node (lf 1318945) (lf 139100905906333) (lf 6510338135) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 105564391079976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 114362498449544) (lf 1080994218401956012)) (node (node (lf 29138736029715) (lf 16912449603) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 14027448465) (lf 8389615707)) (node (lf 13745439023113) (lf 1107989974220161174) (lf 14832853203) (lf 3309867)) (node (lf 53330676293657) (lf 106115691372719) (lf 1843297) (lf 92369177608216)))) (node (node (node (node (lf 548883) (lf 105563585773596) (lf 548883) (lf 548883)) (lf 1351843) (lf 869299194305052832) (lf 486444291670442020)) (node (node (lf 11342585993) (lf 126455917625396) (lf 11342585993) (lf 11342585993)) (lf 1925295) (lf 1679437) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 14430150867) (lf 9335178535360133824700)) (node (lf 119857237680274) (lf 68723570860061) (lf 68725718556701) (lf 3342667))) (node (node (node (lf 2483200005) (lf 12214255651) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 55531042086981) (lf 925799)) (node (node (lf 113259362508934) (lf 138550679928886) (lf 113259362508934) (lf 113259362508934)) (lf 11611185293) (lf 15906480269) (lf 811059)) (node (node (lf 30238247673875) (lf 138554572243056) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 134704470204565) (lf 3195139)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 121510330736797) (lf 3285391))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 14430036103) (lf 68727060930661)) (node (node (lf 5570224147) (lf 15033172035) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 16040714383) (lf 1859763)) (node (lf 100615582834823) (lf 1098981675319459988) (lf 999917328870719638) (lf 3277083)) (node (lf 2214797329) (lf 1564735) (lf 794719) (lf 116557896908816))) (node (node (node (lf 13745036271621) (lf 117659019165736) (lf 13745036271621) (lf 13745036271621)) (lf 792726454291169416) (lf 630851) (lf 7584211023)) (node (node (lf 46731190542357) (lf 14227898452) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 15101206733) (lf 16980599003)) (node (lf 17593863946248) (lf 4228358203) (lf 14967070875) (lf 3178813)) (node (lf 123705863938201) (lf 35738356260913) (lf 53332622835744) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 1153027620231053472) (lf 6912794663)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 6241755205) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 876644) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 14430134419) (lf 8188051518)) (node (lf 1286173) (lf 35738221912093) (lf 139103322218715) (lf 3178845))) (node (node (node (lf 10000343173) (lf 548899) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 13758931077) (lf 827433)) (node (node (lf 26939175854089) (lf 117660629778496) (lf 26939175854089) (lf 26939175854089)) (lf 8707709976289488437388) (lf 7449747535) (lf 2056437)) (node (lf 5838675991) (lf 32988906012708) (lf 1098995421161226388) (lf 3293443)) (node (lf 6375612439) (lf 106115557138589) (lf 8265136760400524181660) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 127007486173319) (lf 68726792429613)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 53331750412305) (lf 16980549813)) (node (lf 118209782145159) (lf 30239925518358) (lf 9076798001593970114710) (lf 3227941)) (node (lf 6509830161) (lf 4362592311) (lf 778327) (lf 126453501706256))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 745539) (lf 110620845065368920025317422)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (lf 97318524493969) (lf 132505178579089) (lf 68726792364093)) (node (lf 88520954912905) (lf 12819341499) (lf 1810525) (lf 3350935)) (node (lf 106113677861009) (lf 35738289045536) (lf 141302345490593) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 10469859356) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 581699) (lf 1108016365720846534)) (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (lf 4094009381) (lf 14027432133) (lf 1153054011731837104)) (node (node (lf 117110136283269) (lf 15435915366) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 50583239802948) (lf 141304224555201)) (node (lf 88521223397517) (lf 68723570810925) (lf 139103053766813) (lf 3318163))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 1630279) (lf 909419)) (node (node (lf 114910844690577) (lf 12885778496) (lf 114910844690577) (lf 114910844690577)) (lf 3288719375) (lf 7449862223) (lf 2056439)) (node (lf 3691175955) (lf 32988905898004) (lf 52232641372183) (lf 3211529)) (node (lf 279240770828025870) (lf 139101174472861) (lf 53332690034775) (lf 9663963152))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 2751766537) (lf 13356277897) (lf 139104396091597)) (node (node (lf 14161240211) (lf 1597547) (lf 14161240211) (lf 14161240211)) (lf 35737416622121) (lf 12396644407632502292496) (lf 16577650871)) (node (lf 963870386017198214) (lf 105015642742935) (lf 8255152219) (lf 3162411)) (node (lf 53328528777233) (lf 4228309039) (lf 123160269373654) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 100067638165556) (lf 11342520455) (lf 11342520455)) (lf 483363) (lf 1794253) (lf 131407143362735)) (node (node (lf 83418980840616371454885892) (lf 126458199326806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849681) (lf 132506252353681) (lf 139105067180253)) (node (lf 84122707067016) (lf 12550824091) (lf 68725718605909) (lf 3227975)) (node (lf 864779649611399312) (lf 141300197744829) (lf 1153045214564941984) (lf 15771828248))))) (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 319523) (lf 141300197728433) (lf 1053968771877191842)) (node (node (lf 11342520453) (lf 117659824472116) (lf 11342520453) (lf 11342520453)) (lf 1925293) (lf 1794243) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 15033204832) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 5704933395) (lf 9445872513900345131196)) (node (lf 120407060603027) (lf 68723839311931) (lf 53332555702301) (lf 3244363))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 1728707) (lf 9076870067985174806694)) (node (node (lf 9961593105863934074886) (lf 12214689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 13758931085) (lf 1007715)) (node (node (lf 7822230220957885309060) (lf 16108052592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 121510330785989) (lf 141303352131776)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 123709890863261) (lf 3342701))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 15503843527) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 16040714439) (lf 2056403)) (node (lf 47832446984199) (lf 1098981675319574676) (lf 118211661586583) (lf 3227925)) (node (lf 2214830105) (lf 7084401006900703232156) (lf 6510338135) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 13289160840) (lf 1135037413930401964)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605713) (lf 132506252353743) (lf 8389615675)) (node (lf 144128933447761928) (lf 1107986125593821334) (lf 14832853147) (lf 3326251)) (node (lf 53330676293649) (lf 105565935583406) (lf 53332690051153) (lf 98966247473176)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 1153027620231151792) (lf 1892455)) (node (node (lf 11342651529) (lf 12080472116) (lf 11342651529) (lf 11342651529)) (lf 1532067) (lf 5436448837) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 131956428636256) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 14698586323) (lf 9445872510601273245884)) (node (lf 119859250954395) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3178833))) (node (node (node (lf 4630683653) (lf 12215148598) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 55531042021381) (lf 7584145449)) (node (node (lf 113261375783055) (lf 12885450816) (lf 113261375783055) (lf 113261375783055)) (lf 15906218149) (lf 1695823) (lf 679987)) (node (lf 47830433718291) (lf 6863008549520194945170) (lf 1098999269653364932) (lf 3227907)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 139103053717661) (lf 3309935))) (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 6715398561535624495238) (lf 15503777927) (lf 68727060930637)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 8781650092566125265038) (lf 1728691)) (node (lf 118207768879239) (lf 1499191) (lf 1108007568553951382) (lf 3293467)) (node (lf 4362346521) (lf 4362592315) (lf 6376087639) (lf 117657408552976))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 92919873962120) (lf 745549) (lf 7584210991)) (node (node (lf 29138736029701) (lf 126458065109076) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446929) (lf 16174948557) (lf 16980598971)) (node (lf 17593863929864) (lf 4094124083) (lf 14698569883) (lf 3244349)) (node (lf 106113677893777) (lf 35738356260897) (lf 53332488618016) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 1153027620096835744) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 7315497029) (lf 132507057660081)) (node (node (lf 99516339626117) (lf 1925220) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 8043744303020015894674) (lf 7382745150)) (node (lf 33537319477269) (lf 68723839311917) (lf 123709890977949) (lf 3277149))) (node (node (node (lf 11074084997) (lf 1597475) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 14295801989) (lf 925737)) (node (node (lf 44533509398543) (lf 123158187999296) (lf 44533509398543) (lf 44533509398543)) (lf 1433647) (lf 5436465167) (lf 2007267)) (node (lf 30238247673863) (lf 32988906012692) (lf 9003002017000365523092) (lf 3326211)) (node (lf 6375858209) (lf 139101174472885) (lf 9298167940976811278492) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1925283) (lf 10134560903) (lf 10134560903)) (lf 26940786663461) (lf 127008023044231) (lf 110016824881924623630630988)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 62128917192781) (lf 16443416757)) (node (lf 819738705199775878) (lf 34088551759894) (lf 1794139) (lf 3309861)) (node (lf 6510092321) (lf 4362592303) (lf 778319) (lf 9664552976))) (node (node (node (lf 9731907719) (lf 15771959336) (lf 9731907719) (lf 9731907719)) (lf 368675) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 16175079633) (lf 68727664902236)) (node (lf 720660063086346376) (lf 12685107379) (lf 53332555817045) (lf 3178821)) (node (lf 123705863905425) (lf 35738154827808) (lf 123709890896033) (lf 10201366552)))) (node (node (node (node (lf 1335443) (lf 15771861020) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 680003) (lf 1108016365720846502)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 14832771277) (lf 1085498367919390896)) (node (node (lf 6641530511650192507012) (lf 15772467302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 50583239802900) (lf 141303419248833)) (node (lf 103914654638235) (lf 68723570810909) (lf 123709890928845) (lf 3228003))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 56630687948871) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 15772155968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 14027448519) (lf 2023651)) (node (lf 47832446984211) (lf 103915996881045) (lf 51682885648454) (lf 3293449)) (node (lf 423355958903881742) (lf 103915996946589) (lf 6510338139) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 14027382921) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 1925315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 12396716465226540220432) (lf 135805122822326)) (node (lf 963870385950048390) (lf 135801968320663) (lf 6376087635) (lf 3195179)) (node (lf 53330676293661) (lf 516151) (lf 123160269373646) (lf 85772107743256))) (node (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 1925325) (lf 1080995317913796814)) (node (node (lf 86321931657363) (lf 14362173526) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 8855446076609906966672) (lf 139105067049149)) (node (lf 87971199107208) (lf 9224227824150620029082) (lf 53332555767885) (lf 3293511)) (node (lf 1008894837687255184) (lf 106115691323553) (lf 9445746397716005126304) (lf 131951596797976))))) (node (node (node (node (node (lf 548871) (lf 98966515908636) (lf 548871) (lf 548871)) (lf 417827) (lf 141300197728417) (lf 7315693637)) (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 1925339) (lf 7584194609)) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 6107619411) (lf 9445872513900345000124)) (node (lf 120409073885339) (lf 33539064504349) (lf 68725987057693) (lf 3260747))) (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 774711505958748292) (lf 1859779) (lf 7584145509)) (node (node (lf 113809185431687) (lf 15772074038) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 15906611405) (lf 1007699)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 134705007206597) (lf 3162371)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 139103322218653) (lf 3211631))) (node (node (node (lf 1543577607) (lf 819235) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 13893165191) (lf 2056427)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 16040845519) (lf 2056371)) (node (lf 100615582834835) (lf 1098977826827436180) (lf 122609976533143) (lf 3277077)) (node (lf 4362346525) (lf 9298023808194401632412) (lf 6510338127) (lf 9664225296))) (node (node (node (lf 13745036271623) (lf 13087604776) (lf 13745036271623) (lf 13745036271623)) (lf 792726454291169416) (lf 13960265864) (lf 1957999)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 123709085573265) (lf 1007707)) (node (lf 17593863946260) (lf 1107989974220062870) (lf 14967070931) (lf 3178801)) (node (lf 88521223381137) (lf 105015844192430) (lf 53332622934096) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 1153027620231151776) (lf 7449927751)) (node (node (lf 6198790635083801870468) (lf 15772057652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925307) (lf 6241787981) (lf 141303419363537)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 14295916691) (lf 8188182622)) (node (lf 981886983818403986) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3211601))) (node (node (node (lf 4630814725) (lf 12885426211) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 11953940561512599404548) (lf 843817)) (node (node (lf 113261375774854) (lf 13087801408) (lf 113261375774854) (lf 113261375774854)) (lf 15906349229) (lf 5436465223) (lf 67076786634802)) (node (lf 1677910023) (lf 1482805) (lf 990909030104334484) (lf 3252619)) (node (lf 4228128795) (lf 139100906021021) (lf 139103053652125) (lf 3342703))) (node (node (node (lf 2617434119) (lf 876579) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 10403094675) (lf 819267) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 1712209) (lf 9224480056518695862450)) (node (lf 118209782161559) (lf 34088551858214) (lf 1108003719927611542) (lf 3326235)) (node (lf 6509830169) (lf 35738356211759) (lf 778331) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 11275108392) (lf 22541666230281) (lf 22541666230281)) (lf 96768366002312) (lf 647235) (lf 7449927759)) (node (node (lf 46730922074117) (lf 14227955796) (lf 46730922074117) (lf 46730922074117)) (lf 91882494582086001678942224) (lf 14027432081) (lf 2072701)) (node (lf 88520954929301) (lf 8254890043) (lf 16846119067) (lf 3277117)) (node (lf 123705863938193) (lf 35738289143856) (lf 123710025212065) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 10469802012) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 1597507) (lf 131407143526599)) (node (node (lf 112710479126669) (lf 12214362166) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 7315628109) (lf 141303419117745)) (node (node (lf 117108525670533) (lf 16107044964) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 1744981) (lf 141304224686305)) (node (lf 51131384569877) (lf 68723839311901) (lf 139103053766869) (lf 3293533))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 117111747289221) (lf 1925227)) (node (node (lf 2951623176328392572936) (lf 12885721152) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3288719399) (lf 6375989319) (lf 2007251)) (node (lf 47830433718279) (lf 29140413874196) (lf 1098999269653250196) (lf 3350935)) (node (lf 6375530511) (lf 106115557073053) (lf 9298154428528259072156) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 26940786663433) (lf 8486466157489704943750) (lf 110016382146554406048989228)) (node (node (lf 12013723795) (lf 876611) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715618958) (lf 53331750395921) (lf 16577781975)) (node (lf 963853893275631750) (lf 105015642841239) (lf 6376104027) (lf 3211559)) (node (lf 35736342732825) (lf 532543) (lf 123710025195735) (lf 15771762704))) (node (node (node (lf 92919001325703) (lf 131952670539816) (lf 92919001325703) (lf 92919001325703)) (lf 876589) (lf 1695949) (lf 132507192058031)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 15101206673) (lf 68727664902204)) (node (lf 720660063086346376) (lf 12685107355) (lf 68725987057755) (lf 3227973)) (node (lf 123708011454617) (lf 106115691421873) (lf 1153045214564942032) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 811075) (lf 1071983720075411622)) (node (node (lf 918828892453732493) (lf 123157516910646) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315365933) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 7822122132367603810436) (lf 131956831289446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 46734747664404) (lf 141304157569248)) (node (lf 121506840682651) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3342691))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 100616656707719) (lf 56630687883271) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 14966989007) (lf 2023635)) (node (lf 3691175943) (lf 134702322458773) (lf 51682885648406) (lf 3326217)) (node (lf 423372451980984342) (lf 139100905971885) (lf 6510338139) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 216195324652584968) (lf 13960265924) (lf 132507057627309)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 15101206735) (lf 2056315)) (node (lf 1253401) (lf 855784546461073558) (lf 4501428942933745877018) (lf 3244331)) (node (lf 35736342700049) (lf 516143) (lf 123160269340878) (lf 10200834072))) (node (node (node (lf 9731907717) (lf 12080144436) (lf 9731907717) (lf 9731907717)) (lf 1433773) (lf 1695939) (lf 1080995317913600174)) (node (node (lf 99516071190675) (lf 15772336214) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 1728595) (lf 141304224522429)) (node (lf 87971199090824) (lf 1548349) (lf 68725987057749) (lf 3342663)) (node (lf 1008911880453062800) (lf 141300197744817) (lf 1153045214564843680) (lf 138548666662936))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (lf 811043) (lf 141300197630113) (lf 6778560549)) (node (node (lf 10268844169) (lf 12080414772) (lf 10268844169) (lf 10268844169)) (lf 1532079) (lf 1053962173398220994) (lf 141303419363565)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 5839151123) (lf 9445872513899808129212)) (node (lf 102265051635858) (lf 68723570860085) (lf 68725718556749) (lf 3293515))) (node (node (node (lf 4630585349) (lf 12080930868) (lf 4630585349) (lf 4630585349)) (lf 810742502000967812) (lf 1613893) (lf 843877)) (node (node (lf 95667176464518) (lf 131953610063926) (lf 95667176464518) (lf 95667176464518)) (lf 12684992677) (lf 14832738445) (lf 1007667)) (node (node (lf 1677910035) (lf 16913358972) (lf 1677910035) (lf 1677910035)) (lf 12550856883) (lf 121510330671253) (lf 3187075)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 139103053717709) (lf 3244399))) (node (node (node (lf 2617319431) (lf 1335396) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 15503909063) (lf 1941613)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 14966972559) (lf 1859795)) (node (lf 118207768879251) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 3326229)) (node (lf 6509830173) (lf 9298010295745849426076) (lf 6510338127) (lf 13087408144))) (node (node (node (lf 22541666164743) (lf 116559507521576) (lf 22541666164743) (lf 22541666164743)) (lf 96768366002340) (lf 13960249480) (lf 7584211047)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 35737416572945) (lf 132505178595473) (lf 1007675)) (node (lf 13745371906056) (lf 9076653868811560468630) (lf 16846151899) (lf 3309875)) (node (lf 106113677893785) (lf 1581121) (lf 53332622934048) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 9445602264933595480224) (lf 7449927719)) (node (node (lf 24740957921293) (lf 131953475846196) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430754) (lf 7315529805) (lf 141303419363505)) (node (node (lf 117108257235077) (lf 15435874404) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320616) (lf 14698602707) (lf 8188182590)) (node (lf 119859250946194) (lf 68723839311925) (lf 123709890978005) (lf 3293521))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 14295867589) (lf 925797)) (node (node (lf 1187857) (lf 116561118134336) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 6376005711) (lf 2023669)) (node (lf 3691192343) (lf 33538661720085) (lf 1098999269653364884) (lf 3260675)) (node (lf 4228128791) (lf 106115557138605) (lf 9298167940976811344076) (lf 3252619))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 118211393151111) (lf 68726792429645)) (node (node (lf 12013707411) (lf 1597540) (lf 12013707411) (lf 12013707411)) (lf 12819226767) (lf 62128917192783) (lf 16980549845)) (node (lf 118209782145171) (lf 34088551858198) (lf 1108007568553853078) (lf 3178789)) (node (lf 4362346513) (lf 4362592311) (lf 6376054863) (lf 9664495632))) (node (node (node (lf 9740061023700435124228) (lf 126455112319016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96768365985928) (lf 745551) (lf 7449927727)) (node (node (lf 46732801155093) (lf 15772319828) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 132506252353741) (lf 68727732019293)) (node (lf 88520954929289) (lf 4228341811) (lf 9224371956933029675162) (lf 3309885)) (node (lf 123708011454621) (lf 35738289143840) (lf 123710025113761) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 565315) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 7315496973) (lf 1153054011731837136)) (node (node (lf 117110136348821) (lf 16912449636) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 51132995510293) (lf 141304224686273)) (node (lf 88521223397525) (lf 33538661785629) (lf 121510733455517) (lf 3342685))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 954875284410613892) (lf 893035)) (node (node (lf 2951695242168969052172) (lf 126456722931776) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228259887) (lf 7449731143) (lf 2007219)) (node (lf 47832447000599) (lf 270245118056103956) (lf 1761367) (lf 3178761)) (node (lf 6375858199) (lf 139101174472877) (lf 1826911) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 14027382981) (lf 110016824881924623630434348)) (node (node (lf 12013756563) (lf 1925187) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 62128917192721) (lf 16577781943)) (node (lf 963870386017198226) (lf 100617327796375) (lf 6241869907) (lf 3309863)) (node (lf 53328528777241) (lf 516155) (lf 123710025162959) (lf 131951059927056))) (node (node (node (lf 10268778631) (lf 138549740404776) (lf 10268778631) (lf 10268778631)) (lf 483375) (lf 1679555) (lf 132507191861423)) (node (node (lf 83418980732527781374738436) (lf 14362116182) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 16174948497) (lf 68727664771132)) (node (lf 87971199107220) (lf 12819325083) (lf 53332555816989) (lf 3293509)) (node (lf 123708011454609) (lf 106115691421857) (lf 1013431976714698912) (lf 10201423896)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 1614019) (lf 1108012517094375590)) (node (node (lf 918828892453707908) (lf 12214632502) (lf 918828892453707908) (lf 918828892453707908)) (lf 3984766962290204639244) (lf 14832738501) (lf 1153054011731607728)) (node (node (lf 7822230220957885309074) (lf 138553901154406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 92484965266054652776169490) (lf 414377900465750036) (lf 141304157569216)) (node (lf 121506840682645) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3178861))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 12027736546106338197510) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 16040730831) (lf 2023603)) (node (lf 5838659591) (lf 846776247694688404) (lf 47834259308566) (lf 3211535)) (node (lf 423372451980984334) (lf 139100905971869) (lf 53332690001999) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 100066832859176) (lf 13356032135) (lf 13356032135)) (lf 97318121824421) (lf 114362498449544) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 16107724912) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 16174948559) (lf 1024123)) (node (lf 18143619768341) (lf 1107989974220161190) (lf 14967087323) (lf 3260715)) (node (lf 53328528744465) (lf 106115691405495) (lf 122610177982670) (lf 10939990040))) (node (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 1794255) (lf 1076488969238724782)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 5839167571) (lf 139104664395965)) (node (lf 1269787) (lf 35738222026805) (lf 53332555767837) (lf 3162443)) (node (lf 1335331) (lf 141300197744801) (lf 1153045214430625952) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x714495c3cf07dd 0x228431488a6925b 0xd7435f8364925f 0xcfc35b834886bb) (w 0xd961908360867f 0x24c60898221067d 0xf6c499c6df0e21 0x24de27f853c926b)) (q (w 0x24e637986a50a31 0x10da49dc6a50e21 0x1ac4383493d8da6 0x170c2a047078e16) (w 0x24fe07783328e17 0x3bc0b24941862a 0x25162e489349287 0x251e251849f0351))) (q (q (w 0x252635f86c90c35 0x2f24a5c13702c9 0x296243809f014a 0x65c4a6c0cd030d) (w 0x6ac1ba818e929f 0x1a9c1a74951834a 0x14f24aac71112a7 0x1ad429649578d56)) (q (w 0x1b0c297452d8a6a 0x256636787010a6b 0x5044adc315069d 0x257e27f851a92bb) (w 0x14f24b0c1410a7d 0x13fc0a089638ba2 0x152435e854e92cb 0x153e2eb84410a93)))) (q (q (q (w 0x4644b3c4330a61 0x25ae36186b112d3 0x1c2a4b6c0e70665 0x1ae4380470b8262) (w 0x25c6088852e92df 0x17d24b9c7b30f01 0x13fc29d497589e6 0x1b5411f861e92ef)) (q (w 0x22dc4498979888e 0x1f824bdc8b110c2 0x1f943fa87ef12f2 0x25f6223854c92f3) (w 0x1c324bfc6df0e19 0x10bc29549818d4a 0x261636f870e9307 0xa3a4b8c6d312e1))) (q (q (w 0x261e104821d1226 0x1c424c4c4490a91 0x263636f898b87a2 0x11924c7c6271205) (w 0x444407499189e6 0x1afc1a14993900a 0x265e17d828e932b 0x14b24ccc3150669)) (q (w 0xf441f8499b885e 0x267e1838412933b 0x21724d0c4f30bfd 0x22024d1c8670222) (w 0x23c24d2c6d10d9e 0x1e1a4d3c88f0222 0x9ec23987610f32 0x26ae11e83629353))))) (q (q (q (q (w 0x4144d6c3250685 0x26c6183840a935f 0x1c124d9c449003d 0x1c124dac6d10766) (w 0x1cd43b149b786fa 0x189c45b476384f6 0x1ad42a649b9888e 0x26f6284852e9377)) (q (w 0x1c124dfc05f04d5 0xa3a4e0c3bf0da2 0x17042f449c38dd6 0x4240858880938b) (w 0x1b3c29749939326 0x126423249c78b56 0xa8414749c988c6 0x273632c87069397))) (q (q (w 0x40c29649cf8b5a 0x1fca4e8c42f0b52 0x27563fd89d38c5e 0x7a4ebc5690bb5) (w 0x1b5c31049d98652 0xefc1a149db847e 0x277e11b835c93bb 0x278617d821d04dd)) (q (w 0x21ea4f1c57d0ff9 0x26ca4f2c88503ea 0x7d445749b38842 0x7d445849e791ce) (w 0xc1c13749e991ea 0x7a40f388b293d7 0x27be2f8870493db 0x27c6104820b04d5)))) (q (q (q (w 0x26224f9c4ff0a39 0x1b9438849f58baa 0x1af4365836293ef 0x27ee353871093f3) (w 0x23a44fec62711d5 0x2806374856e93ff 0x1472501c5a10be9 0x1d8413d4a058d56)) (q (w 0xdc416483e48ec3 0x2826120826c940f 0x19fa505c5a51381 0x1c6c34f4a0d8986) (w 0x284631487fa941f 0x1b5c22589d906c5 0x127c24349d9847e 0x17f42ff84c10abe))) (q (q (w 0x285633287129427 0x285e27983070d3d 0x286632d82fd0d41 0x9b250dc93b0a79) (w 0x56c147805b05de 0x27844f880d50646 0x79c084817c943b 0x288636c8362943f)) (q (w 0x288e105820d1056 0x289619086d113b9 0x104a513c30704d9 0xcca514c1e70772) (w 0x21c0ba4a2b862a 0x28be36f86f6945b 0x1bd2518c08702f5 0xf441a64a338dbe)))))) (q (q (q (q (q (w 0x28de083817c946b 0x1e9251cc5c10a75 0x1e96338847312e6 0x74c4b9c3d507e1) (w 0x28f63d7872a9477 0xa3a51fc00b0eba 0x1e0a520c3ab077a 0x28f6239800b147a)) (q (w 0x1e0a521c3150661 0xc541a64a458f5e 0xeb41e0828e948f 0xf0639a8732875b) (w 0x26b2399c32501b5 0x1b7438847358202 0xc9c14749ad8792 0x292e0898a249493))) (q (q (w 0x291a526c6df0de5 0x1ba43664a4f87a2 0x15fc079851a94a3 0x29561ef840c94a7) (w 0x198c34f82a50d2d 0x135c2f44a578d2e 0x296e074880494b3 0x146a52ec4cd0bd5)) (q (w 0x1cac0054a5f8d4a 0xb0c205472b8e5a 0x1aac28d472d8592 0x198a531c33514c3) (w 0x299634c869f093a 0x5a2533c6050de5 0xe3c37b4a6980da 0x29b63b187ac94d7)))) (q (q (q (w 0x1bca537c12502c9 0x29241b044938926 0xd02524c20b048a 0x8ec1474a718642) (w 0x28fe51f827a94e7 0xe3c07786a70665 0x1d7413d4a6b94d6 0x146c35286f28ebb)) (q (w 0x1e0e3c1847294eb 0xa3a53bc3a3051d 0x20241d4c3bb0752 0x15fc29043bb9176) (w 0x29ee502833494f3 0xd0a53ec0e91039 0x3bc19a4a7f854e 0x296e0778a5a9503))) (q (q (w 0x28d44c5c6a71315 0x2a1609783529507 0x2a1e0f081d71011 0x1c9639387250015) (w 0x257a393c3db1509 0x10e451c4a858afe 0x2a2e27f8a389513 0x1502546c57f0bcd)) (q (w 0x8145404a8f824a 0xc9c1bd4a918402 0x2a562e085e69527 0x29b254bc57f100d) (w 0x1c4416086710796 0xc541a84a6d8e1a 0x14fc35583509533 0x2a76075816a9537))))) (q (q (q (q (w 0x1bda54fc5b70a95 0x2a8e1998aa18d4e 0x21a2552c5c91265 0xca43664aa78b82) (w 0x8fc4304aa98a1a 0x3cc5424aab9126 0x2ab62d5852e950b 0x5da557c0f30665)) (q (w 0x1e3c26d4ab18382 0x71c2f3478f8f32 0x2ad6284854a9567 0x2ade32683990de9) (w 0xfca55cc08b02f9 0xebc53b4abb85ce 0x2af615383c494ef 0xfba55fc5090a61))) (q (q (w 0xf543884ac18382 0x162437b4ac38ba2 0x5c0aa4ac58736 0x3a44034ac78036) (w 0x2b2e2c4895e9593 0xd02566c0cb0239 0xa9438186c50542 0x2b460e487c0959f)) (q (w 0x1c32569c5890a35 0xa041f14ad58cce 0x340aa4ad784fa 0x175c2a34ad9801e) (w 0x143c2ea854695b7 0x2b7e288854c95bb 0xa3a570c6d9029e 0xd021d2c3a5076a)))) (q (q (q (w 0xed61408323044a 0x2b8e02e805f06c5 0x26a2572c4c30cf9 0x28ba573c66d0cde) (w 0x15c42fa4ae98b12 0x2bb6164824c95d7 0x2bbe36589f906c2 0x2bb2578c05502f5)) (q (w 0x15341b1836115c6 0xcc1a24aed829a 0x24d2579c10d02fa 0xf841d24af58ba2) (w 0x295257bc4110826 0xc0417b828f074a 0x13a42ff4a5595ee 0x5345114af98b42))) (q (q (w 0x17f2576caed15f7 0x28da57ec4e30bae 0x10e43114aff8102 0x2402581c6651603) (w 0xc40bb4b058ba2 0xdc455e4b0782f6 0xcfa55ec3450686 0x1b141a14b098212)) (q (w 0xf84180828e9617 0x2c36206841307be 0xa3a587c4390c3d 0xcc19f4b1187be) (w 0x199430c4b138062 0x2c5e0468464962b 0x187a4e5c2c51395 0xc8c4e54b1980ae))))))) (q (q (q (q (q (q (w 0xd2620983430692 0xd1258dc1110a61 0x188a58ec6b30d92 0x142458d4b1f8daa) (w 0x12742ff4b218da6 0x2c96279869e9647 0x15221e0c3c10015 0xf242064b278baa)) (q (w 0x2cae17b8a769653 0x2cb631986311229 0x29da597c24906c5 0x2cc6209841107c2) (w 0xf8a599c141114d 0xb341af4b3586e2 0xd941648362966f 0x1bac1478b398642))) (q (q (w 0x2ce459a4b3b8d72 0x29fc1a24b3586ca 0x3c006815a94ff 0x2cfe161835c967b) (w 0xd0a5a0c6df1585 0xd1259ac321166a 0x540ab4b43844a 0xd2c57d415782b2)) (q (w 0x2bee2ce852e82b3 0x2d161db83a7051d 0x2b4a58ac4391629 0xa1c1e34b4781e6) (w 0x2cfc20843c784fa 0xd42984b3f87c2 0x2d2e22589909693 0x1dd25a6c43908bd)))) (q (q (q (w 0x1dd62168473148a 0x2c32522c1411151 0x104a595cb311656 0x1c0a598c3af0602) (w 0xd0c1a486c50c7e 0x24a21a4c3b3081a 0x56a5a7c81d15a6 0x24ca5a8c321064a)) (q (w 0xaa41124b538ba2 0xcaa154c209006e 0x190433f432b841a 0x19ee320867a8cff) (w 0x180a22ac42108a9 0x108c2894603884a 0x10de20f84368a27 0x92a49ec41f1279))) (q (q (w 0x82c127424b8416 0x936105824c849f 0x198233ec6410cf9 0x18fc33146618c7e) (w 0x89610482248cc7 0x2832113c209044d 0x8244e54a0d8c82 0x2b963208ae49397)) (q (w 0x195a329c6370ca5 0x18dc32a46578c6e 0x8d610182348cab 0x10b218fc205063d) (w 0x106421f442d882e 0x19c631c8670887f 0x86a300c63b0c01 0x1e4504421b8402))))) (q (q (q (q (w 0xeee41783ba9413 0x2b3a58dc6d31635 0x107c5094acf877a 0x292636b8a489427) (w 0x2bba1dac28b0769 0x10844ec4aef8d7a 0x2d562c28ab293b3 0x2bb2573c63915cd)) (q (w 0x640524aed8696 0x1cc6398800a814b 0x2a394c7290015 0x1d6413d400b8e5e) (w 0x1d663ad827a8e5f 0xc7a13dc75f04f5 0x1dfc239431f8ece 0x1d7e3c084728eb7))) (q (q (w 0x11ca3b3c78508e5 0x1e24239477f8f0e 0x1e063cd860088e7 0x1cba300c79d0c01) (w 0x1ec43ad472f8f62 0x1ca63d987288eb7 0x1d7a3acc7b30eb1 0x1ebc3a1475f8f66)) (q (w 0x1d463d787508e87 0x1e023bcc7af0ef1 0x1ea400547818f5e 0x9ee3d4827a8017) (w 0x1cea3b3c7a90ecd 0x1e643a5473b8f32 0x1dde3cc87768e97 0x1e523bdc7990ef5)))) (q (q (q (w 0x1e6439847858f32 0x1dfe3cc877e8e63 0x1cf23a6c7710e99 0x1dc43a3473d8ee2) (w 0x1dc646d801e8e8f 0x7a23ec47d003d 0x107c00f44238846 0x1e1e419801e883f)) (q (w 0x7a3c4c8d9003d 0x108400f4415882a 0x1096212801e8843 0x7a23bc477003d) (w 0x219400f44838906 0x1e66467801e8f2b 0x7a3cdc8c3003d 0x238c00f479d915a))) (q (q (w 0x1ebe46f801e8f53 0x7a3d8c8c7003d 0x234c00f47b3912e 0x1fae3f5801e9067) (w 0x7a432c8cb003d 0x1f1c00f487f90fe 0x7e406801e8f8f 0x121a00ec01d090d)) (q (w 0x4c243480d906e 0x6600c84868027 0x1dc2243c8531019 0x83c301477190a6) (w 0x1e1e0ff87868c07 0x10523c4c8510f11 0x83c2124415906a 0x18061038600884b)))))) (q (q (q (q (q (w 0x1e523c0c2070f01 0x211c3cc47959046 0x1e6e41d879a8f33 0x1ea23cec82f0f39) (w 0x215c3d747a990b6 0x1ec641f87b08f5f 0x20ca3d9c82b0f65 0x1f7c3f5480d9096)) (q (w 0x20ce42188648fd7 0x1f1a41bc82710fd 0x200400f47bb8f76 0x1f1e3688ace803f) (w 0x2bb2429ca4906b9 0x3405248658db2 0x21fe1908a1c814b 0x225e0a481450f39))) (q (q (w 0x108a456c0771695 0x14bc296850d0866 0x207a461c6cf0b3a 0x28fa463c38d071e) (w 0x892465c319062e 0x233e1a28a7f0066 0x234e0a48145083d 0x23661e78141069d)) (q (w 0x8fc46dc6d70c3d 0x1984156870491bf 0x14b425086c311c7 0x16744ac86cf0a5e) (w 0xc461628310943b 0x282413582a1044d 0xf6c4ae4a3f8482 0x29261ea83ee92bb)))) (q (q (q (w 0x10842314acf871a 0x2bb60a2814911a6 0xc845abc2210689 0x221a5adc6d116b3) (w 0x2d7e4478b5d8c5e 0x2d8644f862f114d 0x2d8e48b862f1251 0x2d96474862f11e1)) (q (w 0x2d9e313862f1239 0x2da61c783951009 0x2dae4fc823d0845 0x17d2471c8e30e01) (w 0x143420f4b6d89c6 0x2dc6296897116df 0x2dce0a481450f29 0x20da5bac3951259))) (q (q (w 0x186a5bbc149028a 0xbfc5884b79847e 0xbfe209840d05ea 0x1c3a588c3e10821) (w 0x1b0436e86230cca 0x2df601d834096f7 0xa3c1dac3b50646 0x104c20687c7058a)) (q (w 0xaa40d54b7f8692 0x140451e4b81867e 0x3a42904a3d8a06 0xaac3304b838afe) (w 0x1c141a084a5170b 0x2e1e35c86bf0e06 0x270a5c4ca050665 0x270e3838705054a))))) (q (q (q (q (w 0x2dfe1d986d116fd 0xd0c01d82ab0449 0x1c1c38286c50682 0xc8c1da83429717) (w 0x2e36094872a876b 0x11ca4fbc5bb13ed 0x15325c7c4cf09a6 0x16f42f34b918d86)) (q (w 0xf6c09789548b7b 0x2e5618e834e9727 0x37428e4b978252 0x2e6e0e08a6e9733) (w 0x5925cec5730b79 0xd3a5cfc0e3024e 0x4bc0b24ba18d56 0x2e9637587049747))) (q (q (w 0xe861d0827b0ed9 0x16f2005c00b0e89 0xa8411245bd8aee 0x2e9e09781688e8b) (w 0x1c4a5d4c1170a5d 0x2eb61ed8bab8b92 0x2ebe08281190829 0x14ba5d8c5a71305)) (q (w 0x743ce4bb38232 0xd325dac0130032 0x1f40614bb78d4e 0x134c2f5407d8122) (w 0x2ee61eb871089a7 0x2eee033812d02d1 0xd3a099c1331719 0x15f42f54b8d825e)))) (q (q (q (w 0x18f437a8924977b 0x1da41ce4bbf8c6e 0x374297439d8eb6 0x2f0631e86f28ed3) (w 0x1bda5e1c31b0d59 0x1b4c4b44bc58dc6 0x2f1e3248a4c92d3 0x2f2615b82bb0e1d)) (q (w 0x2f2e20d84170a31 0x2f3615b82bb0e25 0xadc15a8bb71791 0x1d963978764976f) (w 0x136e26d875b0f15 0x1e2e36a84470a8d 0xd0a32bc2970cad 0x53c3d44bcf8642))) (q (q (w 0xad41a94bd182a2 0x18dc5e04bd3856e 0x2f161c18bc49783 0x5aa005c00b01f1) (w 0x28f207cc06b01da 0x2f2c28d85210852 0xecc1d8881e97ab 0x1b441d98bce97af)) (q (w 0x5a4093872897b3 0xecc5384bdb9776 0x12cc0514bdd8da2 0x38c06f858c8967) (w 0x1e0c3b3872b0f26 0x237438b88aa97bf 0x1b143824be191c2 0x1b441d98be3868e)))))))) (q (q (q (q (q (q (q (w 0x195c3b187a297cb 0x18e438646578c6e 0x1b9c38847a38c7a 0x1b445f14be78796) (w 0x2fa636988f297c7 0x11825f5c4470c31 0x12c43864bed89ee 0xfba5f7c5c50bd2)) (q (w 0x14245d44bf18796 0xfc20f4ba98da6 0x2fc61c18bf097e7 0x14bc22481050f31) (w 0x2fd6284854d12d2 0x2fde284876902c9 0x179a5fcc65b0449 0x643cc4bfb8b92))) (q (q (w 0x25f25fec013003a 0xf4c1f84bff8a12 0x2fa63688be89803 0x1ea2601c6d906c9) (w 0x3c0c74c058232 0x1ba415482250352 0x27045f2865b0dd6 0x1c42603c7170e0e)) (q (w 0x8245f94c098792 0x2ed645d8bb497e7 0x16ca605c6cb0a95 0x2fd2606c531093e) (w 0x2fd63698bf7024a 0x24e25fbc01d0841 0x19c2245c48b091e 0x191c3504c0f8f5a)))) (q (q (q (w 0x1b7c2be87210de6 0x12ca608c5e10dda 0x2f6c0df85e90e7e 0x5fc2e483d51776) (w 0xefc19f82a90352 0x3a440a8c11122e 0x13dc07c816b01ba 0x96c17382d90f9e)) (q (w 0x2114596825105ae 0x22d45fa88e9119a 0x18c4316890f0daa 0x12ce31888b512e6) (w 0x12cc5edc57117f5 0x187c123828e8967 0x1b04375865b0f32 0x270438381130202))) (q (q (w 0x2f5c40a8717180e 0x211c2be857f122e 0x2fd44748bfb1226 0x2f6c22386d504a2) (w 0x18b44878b2d0966 0x1d82259c1cd0c62 0x186a5fac2d905be 0x1ec2603c675048a)) (q (w 0x23f400e80130032 0x304e31888f69823 0xdf451744b38966 0x305e24f81aa982b) (w 0xc940828a7f1685 0x15325a1c9690da6 0x306636c844902a2 0x26a260dc42f08bd))))) (q (q (q (q (w 0x140428c4c1d97ce 0x308639f80a2983f 0x2f3a4c5c98b069d 0x308e36983b1022e) (w 0x1c32612c5090f15 0xb341474c278cca 0x1b04375861f0c32 0x30a638387050cb6)) (q (w 0x102a615c68b0e05 0x111c2324c2d8792 0x30c633a8620985f 0x2eec5cf80f90e55) (w 0x2eee360861881f3 0x30ce33984430c41 0x2e8a61ac3bf17c5 0x15f42f34c3781d2))) (q (q (w 0x30ee26a85ea9873 0xa3a61ec5850bcd 0xd0261fc30105ee 0x472620c20d0412) (w 0x7ac2094c43833e 0x1544363861e988b 0x31262be88a8988f 0x312e08b8119003d)) (q (w 0x2fde220844917ed 0x1eba17cc2f9017d 0x3136491801d0032 0x262a627c1050841) (w 0x25a2628c3cf0b92 0x10c42334c538a12 0x315e223854898ab 0x1cc2324c59824a)))) (q (q (q (w 0x3176270846498b7 0x317e4e4843708c5 0x262a625c1051895 0xb34125498b87a2) (w 0x1192125c61f0c32 0x13ea039c07309ee 0x180a27dc4651392 0xd422e46038c86)) (q (w 0x10dc22e4c6188ca 0x3196082853098c7 0x15225becb7d0685 0x108a633c44902a2) (w 0xea41a14c698a22 0x12fc33e4c6b822e 0xb6e16d8c0098db 0x2302637c0e915a5))) (q (q (w 0xf3c1a74c719796 0x8441344c73825e 0x10b43bb87a098eb 0x146c14e802b0caa) (w 0x193c21489388f43 0xbb63b282ec9273 0xf34118c2310699 0x4cc11983508ecb)) (q (w 0x4ce3b0875d0e62 0x17a263bc2e307e5 0x8dc1af4c798b8e 0x31f62f0872098f7) (w 0x31fe21580ed0a41 0x27a640c38f0de9 0x27e05f80c1005e 0x17f205fc1db1519)))))) (q (q (q (q (q (w 0x1640564c8389ba 0x130422a4c85898e 0x322603b8794990f 0x322e040810d02f9) (w 0x27ba1a4c6d10691 0x1c5438049ef8bda 0x323e2ce852c991b 0xe9c5a28c3f1621)) (q (w 0x1b5c5974b0d961a 0x2c6602a8b18965f 0x161443b4c918dae 0x51c3ca4c939006) (w 0x325e0a6854a992b 0x3266436862f10e9 0xd7264dc5c916a9 0xe6c5174c9d8486))) (q (q (w 0x932650c585193f 0x185e02f82cd0c2e 0x5f2651c7171619 0x27e42a64ca580f6) (w 0x14c0be4ca7829a 0x10cc1124ca982ee 0x1c943b9842c9957 0x32b653f82248ee7)) (q (w 0x1b4c1a14caf868a 0x3ec08387949963 0x32d60e989c49967 0x153259bc2d1166d) (w 0x32ac2964cb78a12 0x32e602d824c9957 0x117265dc6690e19 0x32ac1a24cbd888e)))) (q (q (q (w 0x32fe1ef89ca9957 0x33061ae82c30499 0x1c1a65fccbf14e1 0x13cc3504cc38b3a) (w 0x2b1636f8ac4998b 0x179a663c151196d 0x17f2664c5750b72 0x156c28d4ccb89e6)) (q (w 0x8141a6455b8aaa 0x4dc29f4ccd8406 0x1d843a58180999f 0xfc405882e30372) (w 0x7bc0b487c51156 0x202c41881c103da 0x106c20c8cce8e97 0x334e31788cc99a3))) (q (q (w 0x105c20d80ef0a39 0x191c30488cc99ab 0x1c5c5f187070422 0x272a5f1c41d082e) (w 0x335e209840d06ee 0x218c66cc6311199 0x1c6c0f7899f19b7 0x2f8c470857d1192)) (q (w 0x374074880b0762 0x2374638851d0ae2 0x21f420b841b0a2a 0x1b7c4704be399aa) (w 0x17e466fc71919bb 0x338e2e481bc99c3 0x14ba672c6df0d59 0x28ba673c52b007a))))) (q (q (q (q (w 0x33ae2c48ce9872a 0x2fca676c57d1795 0x33be19f8343064a 0x75c678c0e702c9) (w 0x33d618a8ce499e7 0x105267bc1e102c9 0x170405f4cf9819a 0x33f62c48bca99f7)) (q (w 0xcca67fca391189 0x340618a87698ed2 0x230267cc10f19f1 0xee44058a531a02) (w 0x14ba680c41b06fa 0x74452c4d0399f2 0x105404885c90f8a 0x3740f381830356))) (q (q (w 0x2304529851d1016 0x34043828be11a06 0x15ac2b684170836 0x296647083e70ac6) (w 0x10525c2cb85067d 0x1c5c5c280fd021a 0x21f41d987050e12 0x158c2b6847914b2)) (q (w 0x106c28e4a5991c2 0x30fc2094b85882e 0x20d446b87070cc2 0x34162e485e89a03) (w 0x7446808be109ae 0x105404880970f8a 0x60c0c283b90356 0x374079880b03ce)))) (q (q (q (w 0x1b44460887d170a 0x11e44708a590d9e 0x339204bc3e70ac6 0x296618a841d0836) (w 0x1b4c5c2cced1181 0x2302672ca5910fa 0x25c6728ced1a06 0x2aca04bc56b0ac6)) (q (w 0x33843564ce58b86 0x17e2670c41d0836 0x34060fa85630ad2 0x1c6c683ccd311b9) (w 0x225404b88c91a02 0x34066698be2812f 0x14ba684ccd11189 0x34044608baf0da6))) (q (q (w 0x2372685c5630ad6 0xf408d4d0d92ea 0x15ac297852b019a 0x4bc6784d0f8ac6) (w 0x33840e081ef1016 0x10cc2964d11862a 0x344443e4d13822a 0x22542b185691a16)) (q (w 0x338a685c0970fd2 0x22540bf812f07b6 0x1fa468588c9039a 0x1a1432b4097812e) (w 0xa541bf832f0c12 0x293c1f883ef056a 0x21f428e83cf03a6 0x1b3c36888c1119a))))))) (q (q (q (q (q (q (w 0x107420b88310836 0xe82342c8e108d2 0x1fa466a8c730636 0x1f1404881ab03ca) (w 0xa5416e82eb06fa 0xf3c0e983f107de 0x3744058183082a 0x2304638851d0afe)) (q (w 0x105c46a88310836 0x4546874d0b8ac6 0x3345d78cf9082a 0x158c2b58d0b0a5e) (w 0xe344054d0b8d0a 0x21f408a83150666 0x3740668baf082a 0xe340ed892a9a1f))) (q (q (w 0x34561be892a9a23 0x343c2974d178e12 0x8ec17982689a1f 0x61420a828f0106) (w 0x202c46888630306 0x15fc31386310422 0x196c4668c710c12 0x343c4608d170c8e)) (q (w 0x1a1468588dd03a6 0x107420b88d7106a 0x23842b1856b0ada 0x1c5468a8704830b) (w 0x341c342c5630ada 0x342e47081851192 0x73c3e284f50bed 0x345e2b185690382)))) (q (q (q (w 0x340e2b1856b1a05 0x6144648d171a15 0x342e31788dc830b 0xd3c46281250a95) (w 0x22ac2b583cf11b2 0x21f444a8569062a 0x23840c286af0da2 0x61604b88ab112a)) (q (w 0x61468bca591129 0x33442a588c49a33 0x346e44a87e902a6 0x346c0f484f30bed) (w 0x15ac67e880b0306 0x230435785630ad2 0x233431788dd0da6 0x60e0c28d1910fa))) (q (q (w 0xe4c3ac80b11841 0x2fc45e981690372 0x20c423683f107de 0x72c1e7800511aa) (w 0x10644b040b1825e 0x13cc38f41b98836 0x202c0f485f90bee 0x1bb42b1856919fa)) (q (w 0x7a4675880a92c3 0x340c4b088c09843 0x2c60bf80b092c3 0x60c4b08cfd8fd2) (w 0x25c4558185112a 0x25861e7895a8307 0x1abc43e854b024a 0x15a42b58d0312e2))))) (q (q (q (q (w 0x6e44624d038ac6 0x2c43f48d031a33 0x60c4648ced1182 0x225404b88ab030a) (w 0x60e3678d0e812f 0x28e20c2c4430c31 0x202a681c41b0832 0x3043ac81990702)) (q (w 0x28c042873f017a 0x17a426680b30f8a 0x1446a883108da 0x2841f7829505ae) (w 0xfc40bf81bf0572 0xd32050c1d3079e 0x1cfc3ac831b04ae 0x28443182e70146))) (q (q (w 0xfc40df82950572 0x2354418846d07de 0x74c1e7817f000a 0x22ac46480058b92) (w 0x106c1b68bc28143 0x28444a40a3883a 0x2f652c88e08143 0x25c4297887d0d9e)) (q (w 0x24ca0ccc50919f2 0x2644a842578b6e 0x10540c480130573 0x7a40c4436d91ae) (w 0x175c26e85f688db 0x624083836c8e7f 0x2faa1b6c73f082a 0x22c66d49518daa)))) (q (q (q (w 0xdb406680d302ea 0x1c1c32c8d0686db 0x18a44684bc38be2 0x1b54687c8dd17d7) (w 0x17d42a587151a37 0x308427488e11786 0x34c1ba854f003a 0x7a4236818b01b2)) (q (w 0x235c0cc88c106da 0x225405088ab1a32 0x4c20a4199812e 0x2f0e271836d803a) (w 0x167c4708ce91015 0x2840cc85710b3a 0x15c45e540a19156 0x6640508bcb9182))) (q (q (w 0xdd41d8818c8143 0x308631888628333 0x7040fa8bfb1191 0x33a6069857102ee) (w 0x62268ec08102f9 0x105468e8d1f83ce 0x2f2c67c8ce91a3b 0x15325e5c0970142)) (q (w 0xee43834ce98daa 0x348e04581789a43 0x105431880d310c6 0x33e42968433119a) (w 0x202c2bf8c7099f3 0x7d40f388c91a4b 0x34c68e4d279182 0x14fc4624d1d82ee)))))) (q (q (q (q (q (w 0x25f636a897c9a53 0x3472695c3b90e09 0x25c5e58cf91a4e 0x33e44608b990142) (w 0x2865e584170836 0x14b424c84bd06d9 0x235c0fa85ff0bf2 0x2f0e2778bc29797)) (q (w 0x62a66bccd7067d 0x235c66b83750762 0x34761d9833e99f3 0x349e20a82211841) (w 0x233469380d70685 0x347668e83b30da2 0x62a696c71b1a15 0x33e41a181ef06ea))) (q (q (w 0x16145174d2f9a5a 0xec44058d2f1192 0x34be466834306fa 0x7040f78c371015) (w 0x33b44648d2d19f2 0x35c69786d31182 0x1fa44668d27119a 0x238444a80970142)) (q (w 0x66419f4cf99a3a 0x347631388cc8333 0x349e68e897d11a1 0x66406c80d31a12) (w 0x1fa444a809719f2 0x147446040d98142 0x106c06c80dd175e 0x34c0a940d9882e)))) (q (q (q (w 0x28431388d112fa 0x16ac38441998a12 0x6644604cf98d9e 0x1fa46688cd5118a) (w 0x36443e88950142 0x318463140d9919a 0x331427986590333 0x106c36e86ac98c7)) (q (w 0xe6c1994d2f883a 0x23840508cfc9a63 0x34ce44a80d91156 0x28c14a862f0cad) (w 0x20c41f883ef0c12 0x11a6234841d082e 0x1b4406b80cd13b9 0x277636a8bea8caf))) (q (q (w 0x22ac1f7837d0685 0x754368889507a2 0x195c40587e91156 0x33469980d90142) (w 0xc5463940d781ae 0x2fae3678afa8caf 0x1fa406b865710f9 0x36445588950142)) (q (w 0x339c2848d0881af 0x195e20a86cf0b3a 0xefc1a18323031d 0x147406e80e91016) (w 0x106c66a887d0da2 0x195c3f488c1082e 0x225405087e9012e 0xe8232bc0d71a66))))) (q (q (q (q (w 0xfbc5db80a3052a 0x2e0c1e88d3587e2 0x105c46a883119aa 0x1fa445581e10dda) (w 0x202c2d581829a6f 0x60e68188c50a12 0x25b269ccbaf0685 0x34e443e8315071a)) (q (w 0x6440c6837906ea 0x1b3c3f488ab012e 0x195c4648d371182 0x225405080d901ae) (w 0x34dc46081831a66 0x22ac69986571192 0x25e44a80a101b2 0x1532050c4e50bf9))) (q (q (w 0x2e3206bc54b0982 0x127c29840d9862a 0x303429741838a5e 0x139646b8bc286f3) (w 0x1ab232bc5b71319 0xf6c06c4bc3862a 0x151c02e854a981b 0x113e22785489a67)) (q (w 0x34de00a85a50311 0x34e61e781d307e1 0x6269dc4bd0031 0x17fc2b484bd09de) (w 0x17044c64d3d8bf2 0x350603a826c9a7f 0x14b436586fd0685 0x238237ec1111636)))) (q (q (q (w 0x1b3c5d84d438cae 0x338a6a2c5091763 0x22540bf83db039a 0x15b40c64ce38fd2) (w 0x4bc671418d8dd6 0x2ab2671c8950fd2 0x1424556c6cf0216 0x106c5cc81749a8f)) (q (w 0x15242b48d1f082e 0x52c00a844900ee 0x352e2b481889a93 0x351c00a84490a92) (w 0x22ac0a58d491182 0x107420d8bc29a93 0x5dc2b18d1e9a9b 0x2e14284811112e2))) (q (q (w 0x238436f8d4d10fa 0x5400288ab1a92 0x340c67188c50296 0x2722002c895012e) (w 0x189c4684b858892 0x218c66884b299c7 0x35260e685e69a3f 0x1b444608cd510f9)) (q (w 0x296443e4d4f8d9e 0x1bac2b6818e94b3 0x6e444a456d802a 0x7d438c85f89aa3) (w 0x17e42508d3a9aa7 0x1c1269dc7010bfe 0x33544604d558d86 0x355e382887d0d9e))))))))) (q (q (q (q (q (q (q (q (w 0x16941dc856d1416 0x1c122b6c7190fd2 0x1c640c383751a9e 0x34da0c6c015031a) (w 0x1fa42b6818d0ac6 0x15b600a8188831b 0x353c69986851a35 0x202c0ea80151a96)) (q (w 0x634455856d0ad6 0x20c469a456b8fd2 0x72c2b6c3d111aa 0x2774699468599aa) (w 0x237434288c10a12 0x231437688c90e2a 0x1b0c69946858322 0x66c6ab49dd8d72))) (q (q (w 0x1a142d285f91416 0x63445587e913ba 0x23246a888c50ad6 0x15ae44a8097000a) (w 0x4bc0e583cf0379 0x634455856b0b6e 0x225404b817f0fd2 0x34f20bfc0051192)) (q (w 0x2c8c383418d8e2a 0x16940c68d06837b 0x235c2b48d4b08da 0x5fc0a58989002a) (w 0x232404b8d51118a 0x52c4fa417f800a 0x23145a088e0831b 0x6364708cfd031a)))) (q (q (q (w 0x52c22486570a91 0x230408581888ad7 0x231420b80dd13e6 0x2c43f480150ad6) (w 0x1fa4236807702fa 0x63400a88e10162 0x25c00288c902fe 0xc5469840b1912a)) (q (w 0x5ec0a58d18831b 0x34322b5c1f500ee 0x158c466862f1a5a 0x22ac00a81891a96) (w 0x25c00288c90162 0x15242db89348d0b 0x1fa466888c50892 0x13a42fb49dd8ad6))) (q (q (w 0x2ea4606887c93eb 0x34044604b238b3e 0x199c4c24b239646 0x1fa4591815699fb) (w 0x22ac34289dd0ad6 0x23240bf88e10162 0x1604b8895000a 0x25e2b8859f18e1)) (q (w 0x2c60f783b1034d 0xf3c0abc1cb07dd 0x21f4058880a82ff 0x33542b880dd01d2) (w 0x105c20d8c710a3a 0x263447040b19182 0x16dc38d87151156 0x13922b5c5f70bfe))))) (q (q (q (q (w 0x13cc2b544e58032 0xf3c051874a8d0b 0x1f14097817f05b6 0x22ac074880b03da) (w 0x235420d80b10a3a 0x1423884170012 0x2628a81c1112a 0x10cc0bc805d16e1)) (q (w 0x144406d40a38222 0x2c60a380fd064a 0x6e44628c2f19c5 0x143429741b989e6) (w 0x1d2e3698baf08e3 0x10543a580091181 0x22c03c874b8fd2 0x6e401a84f30ad6))) (q (q (w 0x23346108895119a 0x1e4041874a8373 0x6e461084670116 0x233444a84f30ad6) (w 0x2461288c08373 0x22542f68cd1118a 0x22c6178d188013 0x234443180090fd2)) (q (w 0x6e42f986270c62 0xb5c4b94009912a 0x2600488cc8e97 0x13921b6c01906d9) (w 0x31c2272c4e311ae 0x13924eec5710b1e 0xe544054b238936 0x238436f86f7012e)))) (q (q (q (w 0x350a5b8c5710e2a 0x17f42b88c710b3a 0x27764ee8b2316e2 0xecc53b82d114c9) (w 0xc1c4cf8b310822 0x1c6c61088d7106a 0x2446689dd1156 0xdb2004c1b9112a)) (q (w 0x52c22741b991ae 0x2802227c5d706db 0x2468349dd8baa 0x280618284128013) (w 0x230420b841b1731 0x13bc2d1856a9647 0x202c0f486849663 0x31c428e857101e6))) (q (q (w 0x105c20d8cd50fd2 0x225400488c110fa 0x2dc61e783ec8d0b 0x6e2671c7c505d6) (w 0x2314680c5d50bae 0x13d42fb85b70a76 0x343620d841919c6 0xdf4686809519c5)) (q (w 0x202c0f481a5034e 0x31c428e857101e6 0x105c20d8cd50fd2 0x2c8c460887d000a) (w 0x1a1446e88950012 0x69c1dc80bc8d0b 0x24591887d000a 0x25c34288ab112a)))))) (q (q (q (q (q (w 0x106c079851c812f 0x7bc04b40bd882e 0x1a1445580bd1016 0x25e004887d1182) (w 0x3644708d470fd1 0x14ec46283db0dbe 0x106467085b71a9a 0x2f62cf83150836)) (q (w 0x6941be84a31a19 0x14085852d034e 0x25c05e88ab0b3e 0x1a16004887d112a) (w 0xc543428c730fd1 0x225404b80bd1156 0x267205ec00910fa 0x7bc3e288ab05d6))) (q (q (w 0x225405e81c103da 0x1fa463988aa817b 0x2312342c1e903de 0x15bc2db85d50a76) (w 0x106c20c8d4d0dba 0x15ac272850b000a 0xc543428b310b3e 0x237444a800910fa)) (q (w 0x2f2a05ec097017a 0x1fa428581f51a76 0x374073852d15f6 0x1b3c382837d0666) (w 0xc5446b86df11c2 0xe3449644e58dba 0x3534272856b9156 0x139466f856a89cb)))) (q (q (q (w 0x353405e880b012e 0x2f644a800910fa 0x353405e859d19b9 0x2443e8895012e) (w 0x25e04584648013 0x127429586c30e01 0x188205ec6cf0932 0x258224cc6d5088e)) (q (w 0xe3c19844e5826e 0x1a16288897c8ad7 0x30a3e2c08b119d 0x30e2788095812a) (w 0x15b2278c68117c5 0x33b420b81e11706 0x335400488c9112a 0x233c27888aa919f))) (q (q (w 0x233e68e88d089e3 0x75c2f385b7184a 0x23142b885ab1016 0x232427888c119a2) (w 0x1a7a591c8950012 0xa3c598c67709be 0x196c32c81b9187e 0x1c1438386e90dd6)) (q (w 0x1b3c46b88351646 0x25b2591c4f11182 0x21f44058b83862a 0x2c8c1be83b30772) (w 0x1a0444a88e117c2 0x1d0c3b54b239156 0x1dae32386968e87 0x232444a89451645))))) (q (q (q (q (w 0x20c41764b238012 0x314c46042ed91aa 0x49462848d589e2 0x235420a832501b6) (w 0x2c8c44a8005175e 0x230428480091192 0x157c00c48d589e2 0x90429781831866)) (q (w 0x189c46886d5184a 0x142436988d7119a 0x2446488951a3e 0x235646a84f11182) (w 0x37467b81251a4d 0x244648b2311aa 0x342427888c10a12 0x31cc59144f1912a))) (q (q (w 0x2254278887d062a 0x1dc23144f19a0e 0x22c61048d588fa 0x110426f84651647) (w 0x233446e84f10fd2 0x169c2ca81b919a6 0x2f8e68188c89797 0x2f2e5e58d511189)) (q (w 0x1dc610c4bd08bd 0x1052628c14b0a92 0x2382638c14b028e 0x1fa25e5cbcb1a2e) (w 0x1052639c4f102fa 0x2c84639803500ee 0x179c46281c10162 0x1420d84190a76)))) (q (q (q (w 0x1fa408880091192 0x262420a4c7389e2 0x1424058896918e2 0x16dc27887e9000a) (w 0x106c20c8cff18e6 0x2f2c43e80091192 0x146446049898ae2 0x105c20d85711312)) (q (w 0x79c08481a69313 0x31c6120826a9797 0x186423284bf0371 0x10bc35e86c70a16) (w 0x22c29689710146 0x262441a862711a2 0x233427887e90222 0x244648ced1182))) (q (q (w 0x225452c8cdb11c2 0x1a4c13740a391c2 0x18bc46e808b185e 0x182443188d10422) (w 0x107420b86310c4e 0x354446284f10fd2 0x34bc3844a598c8e 0xc5405189890d9e)) (q (w 0xcbc2344c73912a 0x2924527851d057e 0x23042e481d30e26 0x232420b841b18e6) (w 0xf4405186ed0012 0xbb2234c89514b2 0xcc431881e30526 0xeb415983ef07da))))))) (q (q (q (q (q (q (w 0x2abc6a6880b0dce 0x2446488d7106a 0xf4434083150146 0xbb6234837d112a) (w 0x230436785090ed1 0x2624234837d05da 0xc546a888c50146 0x34bc38042ed912a)) (q (w 0x202c52988c10d9e 0x22ac5f087070772 0x232420d868105da 0x28c37689890012) (w 0x342c52c8895062a 0x69c0e0856c85db 0x140c883bf0212 0x1bb44c484f10fd2))) (q (q (w 0x2254176887d0146 0x15b608889bc88d3 0xefc2348bcb1155 0x262427887e9000a) (w 0x3494176887d0146 0x21f4368856d1182 0x2446488cd05da 0x28c4c484f10fd2)) (q (w 0x2352002cd51118a 0x20d45fb81b915c2 0x147a004c00511ae 0x3fc40588c10afe) (w 0xca406d80dd01f6 0x15a468084151192 0x24287854b1832 0x53436c84170836)))) (q (q (q (w 0xf241b34009800a 0x13ac2238d0e8147 0x26004846708c6 0x14444be862d11a1) (w 0x22c03b8863082a 0x26002814d0012 0x3404176c50f0a95 0x1436c84e90372)) (q (w 0x202c53c88c08373 0x5e406e8107021e 0x118c25d81b91192 0x105c004808108ce) (w 0xd8a004c005029a 0x13cc23341b98652 0x10642e8853a88d3 0x2600488c50836))) (q (q (w 0x5ea278c23f04d5 0x22560a4876980ee 0x235646f8b3715c9 0x218a4c4c55f0bb5) (w 0x189c31888d1047e 0x22c2334a59800a 0xd825f0c4f314f3 0x1b3c2954c738d96)) (q (w 0x8fc1b14cd18b3a 0x444369834499a7 0xd401e817899b7 0x15402b8ca699bb) (w 0x11e42ed4cdf8db2 0x338e189833299c3 0x2f62567c1c5159d 0x276430f4ced8222))))) (q (q (q (q (w 0xd8c46888630d92 0x233452c86270c62 0x2400288350866 0x296436b88ce94b3) (w 0x10cc46948cf800a 0x2441a8005119e 0x20d60a6897c8013 0x233e092814d1a51)) (q (w 0x233a52cc08b02f5 0x233e002841b0832 0x5e23e2c7c502f1 0x2e6446788cd1646) (w 0x2446084170836 0x233e1c783ee8013 0x117463084a1086d 0x2e664ab83509647))) (q (q (w 0x64009801d0f35 0x4343cd4cf791de 0xdc41af4cff81fa 0xea453b83c50d5e) (w 0xc8419f83450546 0x152c2298c689a03 0x19f2634c6d50a92 0xbbc4cb4d07858e)) (q (w 0x19d41798698932f 0x9b2684c707075a 0xd7a685c23b05e6 0x13fc29f4d0d8dae) (w 0x130c02b84549a1f 0x10da68bc45d08ce 0x11ca68cc03d0a4e 0x2ffa68dc4950aaa)))) (q (q (q (w 0xefc4044bff8daa 0x39407a83c09a3f 0x6400e87ea9a4b 0x1cca693c7f90026) (w 0x2772399c50d020a 0x624eec5910a1e 0xa3a694c4dd09d2 0x1c1438082ad06e2)) (q (w 0x20742d588f09a5b 0x3132697c0e701de 0x33c2626c9230026 0xf0468d4cf18386) (w 0x1bdc19986f50052 0xbc1324d318662 0x232c199402f806e 0x34d60a685489197))) (q (q (w 0x1acc36083b90e05 0x260e2cd89829a6f 0x50c1a880510a7d 0x34f6256843e9a77) (w 0x350e1e885c11435 0x15ae10082050ad5 0x5dc58380fb0f0d 0x15ae2b588249a97)) (q (w 0xf540c080b3037d 0x7943a487b912e6 0x12b424687ff0ece 0x32d42f38a8d173a) (w 0x9e400384ff0a76 0x2ce2e1884d1062 0x6fe2e883d51435 0x15323a4c6271089)))))) (q (q (q (q (q (w 0x4645ab4d4d829a 0x5444d54b578da6 0x353e11e87869357 0x1e1a6a8c10d16b5) (w 0x21226abc149028a 0x356636b87498e92 0x13c46adc6271091 0x21146ab822100fe)) (q (w 0xd8c11f8d5a9abb 0x356442283211aba 0x3576031816a9ab7 0xd8c6afc23f0e91) (w 0xc41354d618642 0x6fc4164d638442 0x9b419e833b197e 0x544029883d04d6))) (q (q (w 0x213c1ac8d630f0e 0x59219ec0cb024a 0x18a442a4cbf83aa 0x9bc65f882d060e) (w 0x88408980310ffe 0x16c11f87871092 0x494065833d06be 0x356c3ee83211ac2)) (q (w 0x277a19ecd5901ba 0x4c40df4d6187c2 0x356e6ad87dd1ac7 0xb143c3822104cd) (w 0x8dc59c835f029e 0x359619086d91356 0x8845ad8d0104cd 0x7fc1b1814f0f0e)))) (q (q (q (w 0x1b644d5833d109e 0x20f46af8d650642 0x34c6a74d019ab6 0xf7c1bd836506be) (w 0x1ac4110821d051e 0x29dc1a1833f0d5e 0xcf4190884f03fe 0x1d2219ecd01105a)) (q (w 0xcf41f082371a1a 0xcf61908d01105a 0x20823a4c4f30d35 0x1de43d34d018c5a) (w 0x353e31888448f4f 0xcf619e8d5b9042 0x14f26afc57f1565 0x1b40b549819302))) (q (q (w 0x1b442ce856c9acb 0x35a636583449acf 0x35ae2d086610e05 0x4c00c801d0f0d) (w 0x35be09b83509adb 0x99a6b8c62f1089 0x7d42084d73843a 0x81427f86ac9aeb)) (q (w 0x17043864d77840e 0x15f44af4d798dbe 0x30c611d8c309af7 0xf6c19e8ccd1051) (w 0x2ae219ec33d1052 0x35da6bec1f50222 0x5041a84d778dbe 0x2d0a6bfc2050406))))) (q (q (q (q (w 0xe6c3ff4b438a1a 0x81406e810b066e 0x360619e88250402 0x18c46c1cab91041) (w 0xe6c41687ff03ce 0x360419e8825071e 0x81442283311072 0x360619e88250402)) (q (w 0x35b22b5c33d0ad5 0x35b642785a90b2e 0x116446f86b30a5d 0x2124410823f144e) (w 0x14b442286270c62 0x208411f8c329b0b 0x211431386311092 0x1ab427e8d851ada))) (q (q (w 0x3742b5882d040e 0x81419a80e70ffe 0x20e419e88250402 0x21226b6cd810fba) (w 0x35c442a4d858c52 0x35666ac8d6d1ae3 0x1f746ac8d6f1051 0x356610282031b02)) (q (w 0x187a6b6c1cd1529 0x9ba6b7c2410896 0x1b7c6ac4d81843e 0x361e1a888289ab3) (w 0x79c4208c9b0ffd 0x35dc6ac4d8983ea 0x35de193835e9ab3 0x8141cd80f3066d)))) (q (q (q (w 0xcde19e88250402 0x362e19e8a911049 0x36363ff838d0661 0x8140fa81e9105a) (w 0x363e19e88250402 0x1ffa6c8c7151342 0x15c42d2851b01e6 0xcd26c9c33d104a)) (q (w 0x2094102820101e6 0xee42064d95867a 0xf241ea882d0e32 0x1d6c33485cf0e26) (w 0x1564248858b0f22 0x2134418851b0a3a 0x364442a8d8f0bc2 0x1ab46c587dd1b26))) (q (q (w 0x216427f8207040a 0x15666ca87ff1ab2 0x365625482af0cc1 0x156406e86331b05) (w 0x363c6c98d9110aa 0x1f7427f8d5910b2 0x170c49b45599b16 0x363e0b981251b07)) (q (w 0x22c0b94d918116 0x36466c888409b27 0xb5c1f484091059 0x4940b9806304ba) (w 0x80c66683510792 0xfa61be8201040a 0x363c0408d5702ed 0x208419883e91052)))))))) (q (q (q (q (q (q (q (w 0x209410082051b22 0x134a1f4c841067a 0xfa43ee4d8f8af6 0x20b21f4c5591b16) (w 0x2ce0e081e70166 0x209410082050669 0xfa406e8d91867a 0x210452987ff0166)) (q (w 0x13fc6c587dd0ab2 0x1c12059c33d104a 0x16ac3ff43e98b4a 0x20941be838d0e0a) (w 0x2bea2acc6cf067a 0x2bee367859d1aaa 0x15643ff86c31559 0x20e46ac8859071a))) (q (q (w 0x156619e88250166 0xc1cf874301ed 0x1d0e13c8273000e 0x1d0c0ca81931529) (w 0x2cc3ee8559032b 0x81419883351ab2 0x156619e88250402 0x354c3a1c4bd0bfd)) (q (w 0x1284416801903ea 0x1e1c3ff8cd1071a 0x42c07f86c30dd2 0x2bec6618705021e) (w 0xcf4412884f06fa 0x2104198859d0d9e 0x216410082050ab2 0x209405988391ab2)))) (q (q (q (w 0x355a2acc7dd067a 0x3740be817700fe 0x7a46c64aad9b22 0x21543198821155a) (w 0x81438c8715105a 0x20946ac88590402 0x35fc41487dd067a 0x35640ca45598ab2)) (q (w 0x1b9435641958166 0x2ab610382050a0a 0x179a57dc48d0b19 0x2ab465a8afb03a6) (w 0x3dc3a387970b82 0x36441988195071a 0xc10285591082 0x2cc6ac8201000e))) (q (q (w 0x179a001c33d104a 0xa003c5c103c2 0x1c644d041959ac6 0x216405988390b3a) (w 0x186442445599ab2 0x199433386b90d82 0x15044c087050872 0x364407387ff0772)) (q (w 0x2094367855910aa 0x20e42ce8719067a 0x17446ac88590166 0x1ffa2acc0030262) (w 0x4c42ac81ef19e2 0x1566001833d104a 0x20b42ac8d6d1081 0x17a23a3c003032a))))) (q (q (q (q (w 0x1e1457d8d55839a 0x9e4139839f0ede 0x39c2e080b31ab2 0x28e2139c33d104a) (w 0x9e65f784ad0d4a 0x2bec24687910eb6 0xcc413981e10bd2 0x17046c880e7155a)) (q (w 0x21344188201040a 0xcf441280b31ab2 0x20b2001c7470006 0xc4208559032a) (w 0x150458189808007 0xd741af81250d92 0x1e1a059c5c10dae 0x350403f816f0372))) (q (q (w 0xc1c36b823f04da 0x9ce21c8462832b 0x156635a86b710c9 0x814101812506a1) (w 0x25f442447479052 0x20f43a3876f8c4e 0x5343b747478006 0x1ad4001883d0e8e)) (q (w 0x1fc0be4747908a 0x4940a68d868edf 0x1a160a386848f23 0x20f410282030f21) (w 0xf8433e42038006 0xd8c1ae844d1292 0x53436c823f194e 0x1a8425f867e8f23)))) (q (q (q (w 0xa3c32d84bf8d32 0x213c0ff83e107be 0xd7411b8b449063 0x7fc18388310816) (w 0x35c44248d01109e 0x20c40ca8d5a9063 0x35c442781ff161a 0x1534260801c832b)) (q (w 0x60c2ca878718d2 0x1d403f85090a5e 0x37407981791072 0xc1c51487ff1332) (w 0x7fc36a8d4f1042 0xcf44128201109e 0x35c43a38003107a 0x348a0ffc1951052))) (q (q (w 0x8044cc874781ba 0x654414833d104a 0x6560ff88491a02 0x7fe6c880dd02ed) (w 0x1ee41738d231041 0x7fc0e081e507e2 0x374198838d0ffe 0x209410082051b22)) (q (w 0xf540ca882d067a 0x259a0cac195105a 0x80c0ca41e58a12 0x16ac5488838832b) (w 0xcc20ffc33d104a 0x2094100820506fa 0x109c30447b9867a 0x20e428486cf0a66)))))) (q (q (q (q (q (w 0x8046c880dd01de 0x2094001883d040e 0x1ee43838647067a 0x6543ee81ff108a) (w 0x196427786a083ff 0x1ffc0738d90840f 0x20940ca87dd03fe 0x16840de4195867a)) (q (w 0x7cc27c85fc837b 0x1ee62848bea83ff 0x2162418c3b9139d 0x21362b58195832a) (w 0x1ffc0f7820302ed 0xcf441281950736 0x20e42cf89a0909f 0x7bc42787dd1522))) (q (q (w 0xe6c3ff884d105a 0x65410282010662 0x24ca427c33d104a 0x208418385c9185a) (w 0xdf4426882d1a9e 0x213c42082010662 0x8140ca833d104a 0x6566b88d9101ba)) (q (w 0x1ffc07f83371071 0x5ec66f8d4b0f0e 0x5346c48177160e 0x3612100c003107a) (w 0x216438b88550f22 0x654001883d0402 0x289c0418786832b 0x21245ff823f029e)))) (q (q (q (w 0x142460c88450c4e 0x3bc001883d1072 0x20940ca87dd1b22 0x33320cacd71067a) (w 0x6560ca882907b6 0x2162100c2031a45 0x1ffc284856b138e 0x1f746c580e71072)) (q (w 0xc41e80dd0402 0xcf44128195105a 0x1fa2001cd5b1b22 0x10743c040098012) (w 0x80620e8600832b 0x22101c49f1a31 0x44467f420599aa 0xcf6369856c866f))) (q (q (w 0x2f220ec7171061 0x1b6466340bd8936 0x15b63698bb28ad7 0x2f2a300c6d91355) (w 0x18dc68d47818762 0x1e4600d8b428f0f 0xb6a3eec5871271 0x3451f42db839e)) (q (w 0x1ffe3578b868fd3 0x2e2a410c6d318d5 0x1b4c37e48258da2 0x20a635c8b7a8dfb) (w 0x318a416ca7f1955 0x3c09148318e2a 0x11fc2ee411f823e 0x1aec31041238bb2))))) (q (q (q (q (w 0x1e43f445d98c3a 0x122e2c3848a8bbb 0x317a30ec6d31059 0x243a310c463007a) (w 0x1f4235dc62d0c62 0x2b7a3f4c7cf0c4e 0x8745ee482d8196 0x15cc2bd84729073)) (q (w 0x45c29a89c0907b 0x6aa29ac6cf0b56 0xcd2420c7071b2a 0xc3b948458432) (w 0x196c18186a08ee7 0x21262d288088607 0x213637485991381 0x1c1a427c6030d99))) (q (q (w 0x13d42ff48558942 0x24e627985fa90b3 0x14f24d5c13702cd 0x244c5fe49c18b82) (w 0x196c1de8706947f 0x2ab6095853c9523 0x13cc2cf81ef0bfd 0x8f41354adf8e36)) (q (w 0x13044eb4b0380ea 0x4824ebc54d0a96 0x313a586c015001a 0x2dee2978b438232) (w 0x124e2c384930a31 0x5da5c3c10d1949 0x336a5c5c14701fa 0x2ece08886d3195a)))) (q (q (q (w 0x25a25e5c1f502f9 0x2fea5fecb570d96 0x18bc4914c2d8b0a 0x107c2d98532989f) (w 0x286a2d9c4770906 0x318e0a085d107b6 0x5f2635c23904c9 0x9b2131c40104c6)) (q (w 0x4441318ca58116 0x329e22a84fa84c7 0x1d44cb8c6b051d 0xc941bc85b3090a) (w 0xe8c1d8820d0d96 0xcfc1a283af0766 0x31ae5fe81110da6 0x329a2d9c4230b65))) (q (q (w 0xa3c166823b14ca 0x51c1bc848508fe 0xe8c20285b30a1a 0x8245fe86d30766) (w 0x7c450f825f043a 0x9840bc805b02fa 0x2d422d9c11118d6 0x16cc1a18cef1642)) (q (w 0x1b4c130817900b6 0x21fa130cc6b0222 0x32a40f38379090a 0x107c03a81790296) (w 0xd0c19286cb0a62 0x444635820917fa 0x101c6a043798da6 0x289c33083790e06))))))) (q (q (q (q (q (q (w 0x14c420f8ca900ea 0x1b1436583250306 0x2ff408886d30686 0x984635821d0412) (w 0x60e635826104c6 0x9860e381d10f6d 0x1c22131c7430bf1 0x168c2fd43798b4a)) (q (w 0x1a9465d440789de 0x1d0e1c986f68b67 0x152243fc1dd18ed 0x2b7202bc05300ae) (w 0x1c325a8c6d5088e 0x26025fec6e50b96 0x1c3a635c1310ba2 0x1df421f495392a6))) (q (q (w 0x172c2e789a898ef 0xc5c49f4ca78006 0x1acc3638532927f 0x17a424685e69957) (w 0x29b60018a6c995b 0x1c92573c00315cd 0xc39447258006 0x28f60018a3c8e53)) (q (w 0x1caa1e0c0030781 0xc398472b8006 0x1d8600187608e63 0x1d723b1c0030ec5) (w 0xc397475d8006 0x1d6600187588e5f 0x2f5213dc00304f5 0xc60e4bd58006)))) (q (q (q (w 0x26a600189a8983b 0xe825fac00317e9 0xc07c43a18006 0x2f7e0018bde81f3) (w 0x4ca005c0030015 0xc46541338006 0x32ee0018d309197 0x55a001c0031a49)) (q (w 0xe3c517415787aa 0x1d411e826c998f 0x1cc43ab8234999b 0x227c31388a099ab) (w 0x33fe3b3879299bf 0x74c1f74d0195f6 0x1cc43b04d1987aa 0x4fe09f853c9a37))) (q (q (w 0x1bac1b18237051d 0x1cda692c6b90d8a 0x1c4a39bc06f0e4a 0x15cc2f34d318b9e) (w 0x644194d418b72 0x352e484801d0026 0x353e32c84eb0d2d 0x30f26abc3c108e5)) (q (w 0x53c2a54d5983b6 0x21526adc5110db2 0x1ba42d84855893e 0xcd22d8c7030e0e) (w 0x20c3f54d71842a 0x99a6bfca0904da 0x203a6c2c26d0066 0x36260778d8781ce))))) (q (q (q (q (w 0x6aa6c5c1f50bfd 0x29ca6c6c2af055a 0x36462ec8a738416 0x36562df85b90f05) (w 0x334a557c38d155d 0x43c2964cd38dae 0xc422f4d978866 0xdea6ccc4330a5a)) (q (w 0xd3a6cdc6c10d92 0x14f26cec315026e 0x21ca6cfc5d10262 0x18bc3188923060e) (w 0x1b5c5bc4da19226 0x368e21c85d896f3 0x36963c18779087d 0x369e35786bf16f9))) (q (q (w 0x21ca6d4c14d06c5 0xa243168627130e 0x189c51f428d851a 0x11ee242848108f6) (w 0x261e0bd80cb02f9 0x2b9a6d5c22f148d 0x36b638789330b9a 0x59a6d7c1c902d1)) (q (w 0x19344d44db181de 0x36ce07f87708c9b 0x32e61af8cb906c1 0x2f2a6dac9691765) (w 0x36e60408db7821e 0x60a6ddc10f02f9 0x7dc2ff4d7d9afa 0x23f463188a49b7b)))) (q (q (q (w 0x370609b8b989b7f 0x31da6e1c1370a81 0x10e45474c778782 0x1b5c3118a8f86ce) (w 0xd443558cce9b8b 0x372608381729b8f 0x1dc26e5c13b0a79 0x112c55c80fd021a)) (q (w 0x373e07f81769b9b 0x5e2578c05b15e1 0x5ea6e8c14701fe 0x2d0447e4dd3829a) (w 0x22ec38a8927088e 0x190431f84f90d2e 0xa0c6d0830d061e 0x1b546df430d8512))) (q (q (w 0x190432186190dae 0x334210430d861a 0xb5c51d430f807a 0x368445d830d1212) (w 0x2ece1908bb2861b 0x2de6321864116f1 0xb5c5bc8d391149 0xc346d088bb1212)) (q (w 0x37564fd834c9b7f 0x6c41a94dd78452 0xf446ea8dd987e2 0x368445d82d70452) (w 0x4dc5d08cce9bb7 0x37746e687f89bbb 0x23f41e883f10382 0x186c2ec86d50872)))))) (q (q (q (q (q (w 0xb5c32186411bb6 0x37366d088bb061a 0x206c30d86af06f1 0xe3c1c68229124e) (w 0x19141f68a4706fa 0xb5c321863f0c82 0x37344468da11176 0x368445d83d11b7e)) (q (w 0x19162848cd086f3 0x1674367850919cd 0xf540e583f09b43 0x37364fc854a9b7f) (w 0xc341bc8b791149 0xde60878db2861b 0x26a26d9c32106bd 0x8841354ddb8582))) (q (q (w 0x2bd44934ddf80fe 0x378e35b835e9bc3 0x1df26f2c08708c9 0x4941b34de78782) (w 0x7841f84de98792 0x37b607d87709bd7 0x37be37085790de5 0xd026f8c131126d)) (q (w 0x331a6f9c6af0d7e 0x11ec48d4cc78afa 0x5f2186c30d1beb 0x42c0bb4df78c42) (w 0x37ee10a83309bf3 0xc3431f86410d31 0x17046e14dfd9246 0x1f540ef8d049b87)))) (q (q (q (w 0xc3434d84cd09ee 0x1c6c484863f0c82 0x1c326ffc9231176 0x37f2700c5c50cda) (w 0x31f26fec7f91bfe 0x307a63ec6ed07ce 0x1cbc3cf4dff8af2 0x381607783389c07)) (q (w 0x2422703c5cf08e5 0x18fc3208c7d0e92 0x1a646fe8923061a 0x248c186863f0c82) (w 0x26f636789bc98fb 0x1a6c704c4cd1a09 0x190438a890903c2 0x249c491830d0c7e))) (q (q (w 0x248c6fe8c7d0d32 0x1fe4186863f0c82 0x1d74116872a8ff3 0x31f64ab8334845b) (w 0x37f609581350781 0x246a56ac6df15a9 0x109c4f94e0b92a2 0x1240238dc69c1b)) (q (w 0x13d42fd4dc7826e 0x8d43ac87549c1f 0xf4c1e587609c23 0x385631789129c27) (w 0x13fc24947f98ff2 0x1c642d28d209c2f 0x386611483529a43 0x1a7201cc0390355))))) (q (q (q (q (w 0x19043a44e1b89f2 0x1d26484830d0c7e 0x1d263a48e151245 0x13dc2f481e30fa9) (w 0x364a484c749099a 0x12c44d44e158212 0x387e03f8dc89c3b 0x38860a0895711b1)) (q (w 0x160461d4e238b86 0x389608781789877 0xfb452382530661 0x78c51687d484a7) (w 0x1f563a487f90382 0x1fe2713c4cd08bd 0x79c6fc437986f2 0x1fe40838dec9bf3))) (q (q (w 0x23f42e089089bdb 0x248c48d869b12a2 0x190443986330c5a 0x1d2418686430c7e) (w 0x24245bc8df49213 0x229471188fc9beb 0x313a714c7491bea 0x17ac26689130d36)) (q (w 0x18fc32081db0afe 0x348a627c749061a 0x31d2715c7f90212 0x3746f6899900ea) (w 0x1caa63ac7f9061a 0x1d7409c8e2d81ea 0x1d9414a837f1332 0x246c1f883ef0422)))) (q (q (q (w 0x22c4a887d504d2 0x235c32186350c82 0x13418a87f9061a 0x291c1148c7512b6) (w 0x38a4715888d07a2 0x37d44528c4f1036 0x17042f242699212 0x1c5c493857d0c6b)) (q (w 0x248c34d8699099a 0xc3431f86410c66 0x38543fc47d58e92 0x235e10889989037) (w 0x1d4666826f114a 0x1fe418680dd1bda 0x79c40d888d1b26 0x3784452481b90e6))) (q (q (w 0x246c34c8b790e2e 0x244c31786271246 0x21cc186863f0c82 0x9a445d88fd0faa) (w 0x19043168e0a8c7f 0x1fe440d87d58c86 0x176c6ad824e9037 0xec1468121161a)) (q (w 0x348c136826f1236 0xa24320808b12a2 0xc3432184850902 0x1f5443987490bc2) (w 0x22ec31f881b0ff2 0x2702134c51504d2 0x1d2427f8269024a 0x36144a8824e851b)))))))))) (q (q (q (q (w 0x52c0a388730ee2 0xa3447e87d5029a 0x190c144864104d2 0x244a134c7f9061a) (w 0x56c0bc42898c62 0x9bc1138379001e 0xc34141808b1412 0x60c23d891b16f2)) (q (w 0x1d242f08e291176 0x9a4477828910e6 0x11ec48d89510ff2 0x59a134c6410c86) (w 0xfb2141c067026a 0x34f20c9c3f10326 0xa643b042899bce 0xc367098d30851b))) (q (q (w 0xc7c1b7836b07d9 0x1c541df83e886df 0x1c542d28c3486f3 0x11ee25b897e87d3) (w 0x162a240c5cf0a76 0x11ea242c7670f26 0x11bc21f447b896a 0x7543be87970b16)) (q (w 0x59c0b581351bfa 0x18fe21c846300c6 0x1bda320cd3d0a75 0x1bd2321c5790dc2) (w 0xecc68f47498ca2 0x2f7401d811c8ecf 0x37f441e477197b2 0x1f561e489848f27)))) (q (w 0x1fe61d987191049 0x11cc39e81c900dd 0x156c248842b1b8e 0x146c28e894b1356) (w 0x24dc27f8ccf096a 0x24e4420473d826e 0x206e0f787190b4a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,436899747228819481),(4,548888),(5,207993875794555023565875363844),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,792726454290980997),(28,66498188942734347585355909),(43,122060220211335),(57,132504439890055),(62,7674638256169058181253),(74,62871706577752443885592712),(75,114362498228377),(79,515044718053547161499015979150),(80,9445746397715132317841),(81,9076622340864584368191),(82,38884340957047103400135936313234882695),(88,968373436022988947),(89,8523251546599468048471),(94,1153060607123661005),(95,436900846606229533),(97,72845344589573134576918664),(107,1108003719927685270),(108,34088551882777),(124,14647097636780345917465),(143,954862087519273109),(145,15034212566),(153,144296838723706290810476723457673614475268),(159,51682885648391),(171,4362567705),(172,118209782243481),(191,35738154885145),(193,8265100717857529208985),(194,1108016365720846543),(198,562980193548083220),(201,292768063861006357),(202,218259904036963),(204,116562192859334),(220,1107986124788383891),(222,9445872500153832145056),(223,5839003670),(242,1098996520873787525),(255,9445818456959444263057),(256,224307217989731),(257,14832672917),(258,5704802357),(259,9445872508951267483824),(269,10773348923201055662084),(274,94569275629700),(275,98967590576260),(278,17613609726801645310645872814238875652),(280,463904850171019311),(282,10847144907794660253702),(293,74357461319984127709347974),(294,1035923583082487942),(295,1035927981531652230),(297,19647332235249081842548777),(299,14966300734),(304,85771571437601),(305,1153045214430617760),(308,235),(313,13154451527),(316,436896998047211552),(317,1806001728584532012),(321,391835709247488007),(324,30830597092504843537399812),(326,14905446626656816316453),(340,11275640973),(348,544759511306622050728527675525),(365,4362461201),(374,1108007568822427798),(380,72845455265533976401526924),(383,633896029395852146353091379345),(385,9445872508950126370961),(390,122105566542203157305892908),(391,7342691439533838475398),(392,8855301951524280041616),(399,14905230450026009223186),(405,837769598330101906),(411,815235655193903188),(414,990910129817165977),(415,103366241058964),(420,77380587377131808972079252),(430,104465886920854),(434,1107989974220185750),(438,999917328669024391),(439,122103906101030099490308114),(444,76473782561672965406498973),(462,144294678971646624732480153884450944811036),(464,307041168527758110209454997532),(466,8633945525139679756445),(468,8633927506343123763357),(470,9335106447525364908189),(474,1098981675722252456),(477,7084401004151520624668),(480,1842008532686258180),(483,1135011022027219100),(500,76473450434678256271859860),(515,77380144799411770892746909),(522,80273342496835),(526,1139543210634780829),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(534,1459221259950268420),(539,116561924366468),(543,1468229558850871302),(551,1013428127551135879),(554,1035945575865442438),(564,132506252247176),(566,8302016706409154158738),(568,1098999269652856979),(569,15053020595190753755202),(571,923326993851793540),(573,8389255239),(574,932334193106534532),(576,68725315878991),(577,986377388634980484),(578,2515281263158786803703400460992540),(579,119860593524899),(581,68725181653069),(585,563017029335531597),(588,130857387614374),(601,815204864639705113),(607,9445818463007295275182),(617,508960090381459488),(621,277330608654923736974124138512),(626,391848905400557593),(632,1040432130579267720),(637,8855446074960102162568),(649,981902380739747986),(662,120960574849172),(666,1153060607123431581),(676,122060220711062),(679,123709488226454),(684,9039940542241757790361),(685,52232909922324),(693,968391031162069127),(694,990909030104211589),(728,5192923329947888899567644306800796),(729,62128715882575),(734,53332421115933),(748,130857387475110),(750,127005673988231),(768,968374537145360519),(769,1884387),(779,131404995559591),(782,8117526758670581694612),(784,116561521320072),(794,53332488675408),(799,17904777842357027972801744177490369910742444048388),(800,98531217857769513719308294),(801,68725584339004),(802,1139534415213011140),(806,20771479616327491572077834781940203566),(809,13429788193594314358860),(810,13429734148748914294828),(811,122603935637559),(816,131957301805228),(817,138554371571884),(824,13503521126143398363182),(829,131957436235982),(830,131957436039342),(831,131407076245678),(834,127008022667411),(861,1884201),(894,9482765981703577444505),(899,1153060608667254972),(901,53332152991769),(914,1751936540138848260),(915,3691298841),(916,1769950938648330244),(917,1787965337157812228),(918,1153027620096827559),(919,1751958533056086060),(920,1823994134176776196),(921,959366236768223379),(922,1098981675319402643),(923,19948751844240868136501252),(925,3318025),(926,2150185508172285532132468093820948),(927,1013430876867518624),(929,563017029805154349),(930,97318054699140),(931,92919001432085),(932,563017030409093165),(933,11878801440),(934,3350811),(936,3252517),(940,1769972931565568044),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(946,463906499438460975),(947,1139514621720789020),(948,87971199107207),(949,1153054011731607661),(951,761196308224704645),(952,626461740068109465145184551058),(953,30225949706249592599789572),(954,262473514794756239832709087236),(955,3318085),(956,3252551),(957,3318087),(959,14942340130748496445506),(960,8117436686676624883865),(961,14610298737421724516418),(962,3318109),(963,15053034108739421585474),(964,80273342496875),(965,127008492937426),(967,14942367147398458343440),(968,117110136438931),(969,17614238568164834107961725334996574212),(970,756685010740740136),(972,80273342496868),(973,954843394345042004),(974,864771401797632064),(976,2271899776764091374508365482336317),(977,876638),(978,2271904730338006202848682145497134),(979,3006791),(980,1134987379439861884),(983,1080944183911415920),(984,963850593599782998),(985,819735405523927094),(988,1139534415213011092),(989,657604719426961424),(994,9002826357369619005588),(995,1153060604975915181),(1002,12818817134),(1006,68726255427661),(1012,15436218384),(1013,684627416702812184),(1020,9335065932172424028328),(1023,9445872512250808860853),(1030,1035908187637710950),(1037,76472860125363697364476052),(1040,70730019575680607756501149),(1042,9445872497403912167592),(1044,1130530513351917630),(1046,1108003719121903763),(1048,9335137992516516233392),(1049,1008886589873487968),(1050,1040449725516931225),(1051,810728206269186100),(1052,9334921796642577686697),(1056,633901773527633376707089768596),(1058,454892702778163205),(1060,9335065932722111774748),(1062,1153060607526084765),(1063,9224480056518964297906),(1065,8634116662475879710870),(1066,1153060606586691772),(1068,1153045214430232721),(1074,69521167673649411661299865),(1087,292766964148019217),(1098,100616052613255),(1099,7084373967159050666048),(1110,1085494518890045575),(1121,9335065928322052685958),(1123,1134992872366907445),(1125,2150098844208105591415719610859524),(1127,562985691710398496),(1129,7268841412844082880644),(1130,609139043696168096005036064937),(1131,90713400713236),(1132,47833118335026),(1133,1040455772025577638),(1135,1040455772025577641),(1137,77380587633871627583455436),(1173,35738154885152),(1174,35738154885149),(1175,131956831862838),(1176,846776247090651269),(1177,8389378110),(1178,8389378103),(1179,51682885672982),(1181,6308913214),(1182,1103494072113733764),(1183,382838957635182617),(1184,382838957366747161),(1185,382835107532316694),(1186,8389402679),(1187,7564052382712138514580),(1188,130857387319462),(1189,391843406298685460),(1190,102265051635861),(1191,102265387180181),(1192,130857387704535),(1193,60477300727830),(1194,51681207705622),(1195,51682885394454),(1196,9445872506202152935572),(1197,34088551882774),(1198,5838921781),(1199,50583374045204),(1200,35737819324438),(1201,5839142934),(1202,5839167543),(1203,1098995421160833157),(1204,117112082702469),(1205,138003004956805),(1206,270245118056046617),(1207,9445872512251077689564),(1208,990909030104211609),(1209,4362469408),(1210,1153054010859307228),(1211,51682885673030),(1212,68309917077839400690581528),(1213,68311392817365298125914152),(1214,127008023134358),(1215,8389509214),(1216,60479448473622),(1217,1099002018432434381),(1218,8389509182),(1219,87971199082632),(1220,123160269398222),(1221,51681409032214),(1222,68725785501751),(1223,15033229408),(1224,132506252263560),(1225,689132662241525788),(1226,1112523260997050516),(1227,8633945523490613698722),(1228,30240126828564),(1229,120960574922900),(1230,35737819283488),(1231,9445818439364976648352),(1232,1153054010859290784),(1233,6198795141428650868776),(1234,139104663273524),(1235,8855126288044705611828),(1236,262470492037476332793191841836),(1237,391843405828882440),(1238,16845889630),(1239,1098995419684708499),(1240,9445818439365111021737),(1241,968383332164452484),(1242,9445872513898734166197),(1243,9445872513900344999997),(1244,968383334177349696),(1245,1108020212937572502),(1246,1139531666433941652),(1247,896309245586243719),(1249,5192923329947815094563755007525026),(1250,53332153073696),(1251,1139527817807241364),(1252,13758939272),(1253,1053947328648847525),(1254,9445872508950931939516),(1255,9445872508949925167261),(1256,117111746961555),(1257,10201473048),(1258,16107372568),(1259,9076807008793224503446),(1260,69822808711137822655037572),(1261,1071983718196240553),(1262,1139534415481462938),(1263,855784546259771542),(1264,869294245496037512),(1265,9297843613625530097688),(1266,6641553030194527731764),(1267,7822144650911939199040),(1268,7895931627206777421888),(1269,1085473624411111560),(1270,725165861937872960),(1271,76473782561664169179316385),(1272,11342733448),(1273,47834460618772),(1274,1013431976714674336),(1275,6510305342),(1276,116010759012502),(1277,6308741171),(1278,126458065100884),(1279,15436775508),(1280,9445602263832808652945),(1281,9445872500154973159629),(1282,46733808001044),(1283,105016045519015),(1284,127005405552775),(1285,9445872513899069612189),(1286,131407076188334),(1287,8892402623948336406704),(1288,131951596724248),(1289,77379886544987041975279776),(1290,16039788606),(1291,9445818464106471497897),(1292,9445872508950126370985),(1293,51682885484566),(1294,9445872508401511735444),(1295,869294244422164616),(1296,968374537145335958),(1297,118208439959606),(1298,1139511323186667668),(1299,1085473624411127944),(1300,9445872482559699689625),(1301,32989040254996),(1302,720660063086346385),(1303,8389361724),(1304,87971199107217),(1305,8389492796),(1306,35737819299878),(1307,720662262310830213),(1308,53332153090118),(1309,6510092336),(1310,262468981064678267941168398340),(1311,119860593524836),(1312,9335106447525834768546),(1313,32989040255012),(1314,1135007169977704471),(1315,34088551882790),(1316,4362567712),(1317,1139511323186667653),(1318,8389492828),(1319,35737819324454),(1320,76473634987712128990462130),(1321,436895898602479645),(1322,633898146528692003996467200157),(1323,77380550699847784580382924),(1324,92919471218838),(1325,810733700538114069),(1326,114905475416096),(1327,67626139820052),(1328,50583239548948),(1329,414377898519330836),(1330,77380550699847784580120748),(1331,563017030409355333),(1332,184665178586136593),(1333,4612100396326712680473),(1334,302091223419751159162976346156),(1335,83015275585556),(1336,1098981675453816996),(1337,8634116660276118233255),(1338,563009333223923732),(1339,8633945525140149616802),(1340,114362364010649),(1341,382843355278901268),(1342,8855139778500810186773),(1343,1098977826827509908),(1344,382835108740366361),(1345,51681409032230),(1346,436896998315434013),(1347,864776896871931929),(1348,109407917236306),(1349,53332153114694),(1350,436900846605959197),(1351,609126650398519927660924878935),(1352,9445872508950931742893),(1353,9224227824150620070042),(1354,53332488675360),(1355,6715317457704702353462),(1356,30240126844950),(1357,391851654179504150),(1358,238708374114467845),(1359,1108003719927218271),(1360,68725651243059),(1361,563000534983155732),(1362,8389402686),(1363,963862685744357416),(1364,75566940623001156706558099),(1365,8523260544995784310824),(1366,423386199231766547),(1367,382841706011574301),(1368,84122707066913),(1369,53332622934045),(1370,1108007568553975958),(1371,563017031214342189),(1372,92919471218836),(1373,292766963879641105),(1374,623995531359238162279860240532),(1375,1098996520874180756),(1376,88515048620092),(1377,8187994177),(1378,68725181423645),(1379,117658684162199),(1380,6715317451105014849557),(1381,562997787881611284),(1382,7822122132367738052740),(1383,4362510365),(1384,819734300642779161),(1385,562996688168656916),(1386,68727060881502),(1387,12886466733),(1388,117657945956485),(1389,9076811512392852299974),(1390,1108009218089869510),(1391,1085491219550183581),(1392,118210789040275),(1393,1107994922022486151),(1394,131957435981998),(1395,33551491928950896100589612),(1396,68725181480989),(1397,1153045214564843613),(1398,6752237998240103989380),(1399,69521019978091384634785926),(1400,91819959591047),(1401,9002826357370088792197),(1402,8389320759),(1403,633896029395829624506663829661),(1404,1153060607928934560),(1405,105181121517887267174752284),(1406,9445818456958974943392),(1407,87971467567237),(1408,9076870067985174544455),(1409,824251651548455047),(1410,138552827412575),(1411,87971199107205),(1412,846776246755106969),(1413,1130537659506532500),(1414,954862087519248519),(1415,1108012517094113351),(1416,9445602261084499468448),(1417,103366240837765),(1418,1108012517093662791),(1419,62871448287302216013889668),(1420,1108012517093875847),(1421,959382182505652377),(1422,124806717800596),(1423,8781690634858913120422),(1424,968391031027835033),(1425,130306356674758),(1426,1153054011731746992),(1427,1013430327111630998),(1428,1153027620096704575),(1429,633898146528692003997742284960),(1430,1966121),(1431,1040432131183132807),(1432,1153054009650970799),(1433,1080963973643952151),(1434,74357940782199410422628500),(1435,1108016912255041711),(1436,1107986125795221654),(1437,626473528607483721824894992534),(1438,117659959222405),(1439,9445602261084432236694),(1440,8389320769),(1441,7859209291242790887558),(1442,9335106449725394895010),(1443,562996688168853533),(1444,9002970490149545255045),(1445,1085494518889906311),(1446,114362363740231),(1447,76171181775500138817142804),(1448,127008694296791),(1449,8389320766),(1450,68725987065885),(1451,959366238378991749),(1452,9002835366219214913669),(1453,9334876759545986842757),(1454,12080521268),(1455,16107601972),(1456,16107618358),(1457,16913399932),(1458,16107864148),(1459,16108011621),(1460,810733703222796349),(1461,63777589254200074196631684),(1462,9445818456959444811983),(1463,7859263343234412232836),(1464,35738154885168),(1465,6752265019837868179496),(1466,68723839262749),(1467,6752319063033396625460),(1469,604181237950603219490953248902),(1470,1098981675319574661),(1471,633901773306150846784882360480),(1472,66497856869820221669744788),(1473,270246217769000985),(1474,118211258417287),(1475,815239503753126021),(1476,382843355748802580),(1477,968373436425642131),(1478,34088551858201),(1479,123314603042287727034376258),(1480,1130538760830238870),(1481,6308683801),(1482,34088551628819),(1483,34088551653395),(1484,423386197419933718),(1485,88520819679252),(1486,53332421550112),(1487,46731391868947),(1488,45633893752854),(1489,30238717452308),(1490,9445872510600199241915),(1491,30238717452296),(1492,990910129817165981),(1493,7382769726),(1494,7382769719),(1495,959366236432547907),(1496,139102516822221),(1497,7859137233649155645572),(1498,981897982156210240),(1499,3691388975),(1500,8188051515),(1501,1130538762374013126),(1502,563003285440167968),(1503,16912310332),(1504,8389484636),(1505,549493036112338997),(1506,68725651284027),(1507,68727060865116),(1508,8187682863),(1509,1013416029299310728),(1510,6308634671),(1511,1098981675453816980),(1512,9298127387684947132540),(1513,30239858483222),(1514,262473817100029646078455365636),(1515,869298644079050780),(1516,1139516820879220884),(1517,14831853600),(1518,1139516820879220900),(1519,168797668150216573936684183442075429158916),(1520,1085491218409136281),(1521,15033098307),(1522,77380587498735597255950484),(1523,6308765755),(1524,134702322122836),(1525,1139534415078768788),(1526,1085476375001964680),(1527,67076719501344),(1528,68723839295520),(1529,108312969494662),(1530,14905446628855839596585),(1531,70730204196258027511496836),(1532,9335137999110632939652),(1533,6510313504),(1534,7382720599),(1535,127008023158934),(1536,35737349513248),(1537,968378385771700374),(1538,76170185763930494244798588),(1539,9076883578784056795311),(1540,12818792542),(1541,1108007568553697430),(1542,3691421721),(1543,15053047628335000698926),(1544,981902380337037398),(1545,14362001449),(1546,12684599388),(1547,61964717119179488180207756),(1548,118211594346631),(1549,959381083598143624),(1550,2150168177918171692144604718940204),(1551,50583642480708),(1552,1004416529646256264),(1553,959372835784401053),(1554,127008492937429),(1555,16040018014),(1556,348491185552484634634873119233963940348066),(1557,633901773896676373714697683121),(1558,68725986557981),(1559,127008023117960),(1560,9076883578782177681577),(1561,1108018014988132518),(1563,382836207043977241),(1564,563003286044188704),(1565,563003284902903825),(1566,563003286043754525),(1567,8892384591956164354210),(1568,134153036538019),(1569,66800973678358627643179140),(1570,9445602263833278390417),(1571,74357461301979076122427542),(1572,9297978721614351212598),(1573,959366236432547868),(1574,1080983771162443888),(1576,7933032305682778628231),(1577,118211795656837),(1578,114362967720069),(1579,127008492937366),(1580,127008492937239),(1581,114362498031751),(1582,113812742217864),(1583,116561521213572),(1584,13960265861),(1585,712759),(1586,9002970490152766840979),(1587,122060220588167),(1588,8523395679379461947524),(1589,7382687769),(1590,131957436063918),(1591,562996688168656921),(1592,1040424433662099591),(1593,1108001519562055830),(1595,30830486412040401280090116),(1596,53331683303456),(1597,9076653868811560542377),(1598,3468379728164451172372),(1599,454914145603756037),(1600,563017030878896181),(1601,1153045214564835488),(1602,122607224676495),(1603,1035950524204638342),(1604,6198795139782940852264),(1605,99516540985477),(1606,76473782561672966145056988),(1607,1139534415078654100),(1608,1040455771018567815),(1609,9297915703655429546024),(1610,64985961599428849659052072),(1611,9076798001593969991833),(1612,16107503656),(1613,8389402653),(1614,855784546259615879),(1615,68725651185693),(1616,68725986730013),(1617,76473450475217251263070368),(1618,96768366002329),(1619,262472003526792244406432153644),(1620,87971199090823),(1621,1022438075987951764),(1622,53332622811168),(1623,9002826357370625622148),(1624,959370086871089300),(1625,6198813158030546354216),(1626,53332153073729),(1627,1108003720128938134),(1628,74357424264358147099312296),(1629,170161456337575601869779096912309474443270),(1630,127008023118020),(1631,292749920375586836),(1632,69520245214845237038596230),(1633,9445872506202488479932),(1634,1153054011597529264),(1635,563003285440045109),(1636,563003285842878496),(1637,1153054010859307168),(1638,824255500174696583),(1639,391858252256043033),(1640,1139534415078768836),(1641,1040432131183288470),(1642,252559716987521837668862312452),(1643,633896029395852145253445492884),(1644,548905),(1645,959366238378950809),(1646,108312164221061),(1647,15436529718),(1648,123160269275341),(1649,98410317651988),(1650,53332488675357),(1651,1098999269653364869),(1652,1040449725517054102),(1653,68725181521949),(1654,9335011874132817518745),(1655,9002898420463094104198),(1656,29139004497942),(1657,436878302859436054),(1658,563003834994450485),(1659,981901280825409620),(1660,9335178530960543547549),(1661,436896998315532317),(1662,68727060881470),(1663,12876304794493026664514),(1664,20605184100368234344513846969725632540),(1665,6510272579),(1666,6510215200),(1667,131957436039345),(1668,42540427911505465998566319173846450333),(1669,1085494515534733448),(1670,1040435979809603750),(1671,47834460635158),(1672,436884901674262557),(1673,120960574529669),(1674,103908211351584),(1675,1076486769141743812),(1676,6510092348),(1677,262463237744553761983627837444),(1678,843843),(1680,1139540463197888669),(1681,92919001432212),(1682,626473528607483716876891340950),(1683,981897982155882520),(1684,1053966022494265479),(1685,77380587633871626241056925),(1686,5192923331761572821935160869372066),(1687,76473413523137769741950997),(1688,60478978646078),(1689,1108007568553951367),(1690,999917328065290393),(1691,9445872506202622533789),(1692,53330676473904),(1693,391858251249369095),(1694,1468229559052197894),(1695,563003285574262839),(1696,436899197473169440),(1697,436896996973273110),(1698,139102651064525),(1699,1139528917520195737),(1700,53332622934041),(1701,1008926177124515936),(1702,9076766473646994022553),(1703,1153060609002946765),(1704,9334876759545986883717),(1705,9335065933273747693721),(1706,53332622835737),(1707,262470492037476332790507159556),(1708,563003286044024861),(1709,122060220588179),(1710,75318694191124),(1711,53332622876701),(1712,869295345141883030),(1713,5839003673),(1714,184665178586120209),(1715,9335065929424987136153),(1716,1098994319703179412),(1717,5192923331761572848959509426045100),(1718,53332488675353),(1719,1108012517094137991),(1720,454892702778335252),(1721,815248301188522150),(1722,9445746381771072995481),(1723,1107989974488637606),(1724,68726859505751),(1725,563003285574426644),(1726,959372835650085017),(1727,69821960097858387293913112),(1728,792728653515522181),(1729,53332153114646),(1730,96768366002309),(1731,7822122094977765023765),(1732,954848886466486293),(1733,9445746396615688069273),(1734,8744747577974843482260),(1735,508960089911697440),(1736,71939720383737310022566057),(1737,761196308224721044),(1738,119687567288493311217205314),(1739,120960574496901),(1740,990909029970133125),(1741,1022421581635739802),(1742,391847256133115929),(1743,5839142937),(1744,1139534415213011077),(1745,130857387212871),(1746,262474119257666047147430658054),(1747,135802303979653),(1748,9076766458802244731033),(1749,463904850171043881),(1750,309521885859214903958502326316),(1751,13745371881480),(1752,382835107062530056),(1753,1107989974220185766),(1754,7859258830839765860505),(1755,8301994206003068993669),(1756,1013427027099984005),(1757,959354691828908165),(1758,9445746396615688069265),(1759,4362469401),(1760,423386197419933721),(1761,436896997308817433),(1762,4827785482278566801817606686490711),(1763,391843405828792327),(1764,5903665252851260653701),(1765,423386199232012307),(1766,9076798001592157913238),(1767,959354691829022867),(1768,968391028141875336),(1769,968374535937269896),(1770,51681207705638),(1771,91815529660471),(1772,3505174142069145731110),(1773,2251609936497372893390938420232236),(1774,391851654649405465),(1775,815244452427931781),(1777,1108020211259728038),(1778,114362498097297),(1780,9076622340864583655447),(1781,436884902143983641),(1783,68726725238869),(1784,51682885672985),(1785,135802303979684),(1787,954871983392366728),(1788,959372834039341206),(1789,454896551270432809),(1790,15089828501747556081668),(1791,68725584339012),(1792,67077122302031),(1793,1643872141999194156),(1794,382838957232390169),(1795,123314344738327250707513410),(1796,14026547232),(1798,108307734503444),(1799,9445746397716004733073),(1800,262474118076930293647676858374),(1801,1819512527936544812),(1803,563017029469773901),(1804,91813382119446),(1805,77380144857966263972266129),(1806,2251609936497483573855380341899308),(1807,6235720159176139391109),(1808,51682885509175),(1809,53332152950839),(1810,959350843336884357),(1811,108864805601361),(1814,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690333,get4 s2690333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a371c6e30de9 0x2f6448b483d87a2 0x9c3b94873913e 0x12d40138774911b) (w 0x5aa452c53f02ce 0x156c45248bb804e 0x146c28e8491126e 0x184c1a9455b89fe)) (q (w 0xf44477c953114b 0x22e247ec4b518ee 0x242631b863d1902 0x9ee1cf827b0ed9) (w 0x381a1cfc3b91035 0xce23b6cdfd0b96 0x1d2240dc38b042e 0x1c544d047498726))) (q (q (w 0x246e279845c9227 0x1ea2491c4e91899 0xec45c0492780ee 0x42451249398212) (w 0x285650a85d89383 0x104a371c3830dc5 0x24e25bcc3b30e32 0x9a459d493983ce)) (q (w 0x30d6124861e9677 0x26b638289ad0819 0x1ae436e8c0906c1 0xf84105828e989f) (w 0x9a41b0836307be 0x18f431d86ac98eb 0x37860fa8b789a3f 0x379e31b8a4d1249)))) (q (q (q (w 0x37b6109838b0671 0x2ee26fac2bf0eb9 0x1b942394bb98dce 0x381e3898711096e) (w 0x227c4238ca31229 0xda43884e0b84d2 0x7a44d046e78dce 0x201c1dc88929c2b)) (q (w 0x161c2bc87829c53 0x212642488b29c57 0x146c28e84910ee5 0x38c670588b49c5f) (w 0x22ca70ac5a51c29 0xd7a719c7150e2e 0x20ca71ac20d0416 0x1c544474e378292))) (q (q (w 0x5243d44e39910a 0x2e5609d8b949c77 0x292147c269051d 0x9a450940a584d2) (w 0x214e13488529427 0xeb2532c26914c9 0x9a41d443ad84d2 0x29de1348a768753)) (q (w 0x295a1d2c2690749 0x9a457b4a5784d2 0x2cae1348b2a95ef 0x2d124e5c2691395) (w 0x9a45204b4584d2 0x4e13480129483 0xbfa5bfc26916fd 0x9a44e142ff84d2))))) (q (q (q (q (w 0x6613480189387 0x30a200ec2690039 0x9a44104c2984d2 0x30fe1348c3e9043) (w 0x2952651c2691945 0x9a45fb4a5584d2 0x335e1348cd697ef 0x265a696c2691a59)) (q (w 0x9a4684499784d2 0x34a61348d289a13 0x29ca6c8c2691b21 0x9a46924a7384d2) (w 0x34960a28e3684d3 0x38de0f381f51025 0x20da71ec71b1655 0x31045bf4e3f8026))) (q (q (w 0x390e1d986d11c83 0x3916009801d0f65 0x2032723c01d0f51 0x3926009801d0032) (w 0x13cc725c6650d3d 0x393e25086629c9b 0x39461d881ef133d 0x37407483bb067d)) (q (w 0x394e18a8d3a8777 0x6471f4e558006 0x743ca4e3f803a 0x1bac6b54e578026) (w 0xbbc3e389971386 0x1b441d98b79133e 0x10341ef899696f3 0x265c5884d6b8826)))) (q (q (q (w 0x2c466b583a7168a 0x1f924cac6af1329 0x395272cc87901de 0x647234e5589fe) (w 0xe2c3b04e478026 0x22c4c84e5b86fe 0x83410483449cbb 0x1fec077888e9cbf)) (q (w 0x221c07787f29cc3 0x3996184826c9cc7 0x2b1e1058ac706c5 0x399e17982fd051d) (w 0x1cf639e81370ab5 0x39a60f783b91ad5 0x389a735c125126d 0x389e0b585e900c6))) (q (q (w 0x7a736c5991769 0x39be009801d0032 0x1faa564cac90fc9 0x39c63ed81010226) (w 0x22a22aec6e10ab9 0x22c23146e19c76 0x39ce0168e2e9c77 0x334a73acb450815)) (q (w 0x6472b4e778652 0x391600c8e449caf 0x334a73cc3df051d 0x1b2446f4e7b8642) (w 0xaf411a4e7d99a6 0x37f425684729cff 0x3b42f48b9d195a 0x3a0620c85c102be)))))) (q (q (q (q (q (w 0x3432741c8df1019 0x1c645bc4e85847e 0x8245ee885a96f3 0xecc58589b49d0f) (w 0x1c647344b0b8da2 0x394638d8e509cd3 0x2de273cc3e11cf1 0x992744c6d11882)) (q (w 0xf02745c23900ea 0x3a0a746c0e301da 0x289440a4e83884a 0x19ac3874e8f922e) (w 0x290416282648cd7 0x3a4e14d83309d23 0x22fa52ac71b14a9 0xfb274ac71b0e2a))) (q (q (w 0x2f8445e4e979792 0x1f7c73487da9d33 0x89c1334e698ffa 0x276473e4e9b9b0a) (w 0xccc14c821a93b3 0x1d741ec8e069d3b 0xb414c83c10e56 0xcd419984910dce)) (q (w 0xd2c00283150a3a 0x2bdc17783a49c0f 0x3a860f38e9f9ad6 0x3a8e40980e90fe1) (w 0x2b92752c1350e61 0x334c4a4835d05a2 0x14ea753c23f1cfa 0x3a0627f89371d02)))) (q (q (q (w 0xc8453f8c751669 0x121624884849d53 0x47219dc33b1d21 0x3a46065800d0292) (w 0x3992755c45508c1 0x19d430d4ead8112 0x360e0a08d829d5f 0x17fa758c2f304dd)) (q (w 0x1a72759c71509f2 0xefc5844eb58cee 0x22c4df8e5c9613 0x2de60fa8b78937f) (w 0x10dc26084790bbd 0x2f8472e84f30bea 0x168421b4eb78e2a 0x188275bcbe11d6e))) (q (q (w 0x1d43d44eb98896 0xea419f4ebb80fe 0x177c2fa4ebd8212 0x11d423c849d1d7f) (w 0x1862760c8e30e02 0x1e46384ec39a0e 0x3b1621b846098e3 0xb1c6838c6d08ea)) (q (w 0x904504844b0bb2 0x8741474ec780f2 0x3b261a1833f0646 0x1a3c2ec4ecb8752) (w 0x3b361208a090896 0x1932767c439199d 0x11c39b464d8c96 0x59c013851c9da3))))) (q (q (q (q (w 0x3b5609b89369da7 0x20ba76bc1ef1d3d 0x13cc5094ed99d0e 0x3b6e5f08e5d03ea) (w 0x3b7675b8b3d19b9 0x3b7e2c885a11c7d 0x115274bc3d31d2d 0x3b8623184670976)) (q (w 0x1082771c6650bb1 0xb0c1274ae395c6 0x3b96137826b049f 0x3b9e2c385791351) (w 0x1952774c0dd1b25 0xff46bb4e039c06 0x284c5f043fd932e 0x17926bbc4f31cba))) (q (q (w 0x13bc2ff46418c82 0x3bb627586a09dd7 0x592777c5a31a4d 0x2c8c6624ef18396) (w 0x3bd62c487da9de7 0x3bde104820b04cd 0x10ee21e843b1aad 0x3b8a572cae511bd)) (q (w 0xb428e4d578872 0x86a016c3351c5e 0x3b8e19983350716 0x3be628e84850a35) (w 0x147428d842b0f25 0x1e14186479389fe 0xc36242858b0cd2 0x9b2242c4391c4d)))) (q (q (q (w 0xbbc4e1478587fa 0xce2713ca290772 0xce25c4cb891ce6 0xa6413d4e73804a) (w 0x102a77dc36904f7 0x3bf6183865b1cf2 0x3bfe61883ad1851 0x39b2778c1311de1)) (q (w 0xb144e14e6d8b5a 0x3c0e221861e9e03 0x592782c1df14d1 0x3592783c131039a) (w 0x70c0b24f0983be 0x32e2786c1311e17 0x1762787c35f0e5a 0x1c12788c4430ce6))) (q (q (w 0x3c4e7368bb50dd2 0xd2278ac6730d3d 0x37221a4c1e70212 0x8fc3c24dc98102) (w 0x16c30f47858dae 0x18c43f94f178896 0x1f9278dc7e11e33 0x1f7c6518f1d92ca)) (q (w 0x27142668a189e3f 0x35fc194835f1cf2 0x1f9436b823f138b 0x3c7c0e087df12ca) (w 0x3bf478e4d7f860e 0x33145928675168a 0x1f7c1838d7f0fe2 0x35fe3fa8f1b13aa))))))) (q (q (q (q (q (q (w 0x146c32080030ef9 0x1acc30c464189fe 0x103c382868b0d5e 0x17a41e486dd0382) (w 0x12dc2568d310e1a 0x15ec2b987071b4a 0x10e402786410ae2 0x13fc2e08a39126e)) (q (w 0x200c31888149e3f 0x240a791c3b91e43 0x3c9e4358f258c62 0x38c2794c69f09e6) (w 0x3cae48181f512ca 0x7d4651896510bd 0x1a04795863110d6 0x104c0fa8f269e57))) (q (q (w 0x208c31888469e5b 0x2478f8f2a9e5f 0x3ca2795cf2f1afe 0x30fc33a8f2314a6) (w 0x3cbc79583a7168a 0x1acc7614f2389fe 0x704382840f0d5e 0x1c342f483c90dba)) (q (w 0x12ac25b84ad1a62 0x15c42bd85731b4a 0x24dc21c804f0c82 0x3b0e27f85c11472) (w 0x227264ccb2d1931 0x18cc40e4f2992ca 0x3c8c64c4f2b9006 0x329611f8ca49e47)))) (q (q (q (w 0x7d46528f1f1e51 0x3c7e18380090826 0xedc1d38a731d35 0x3c7e19683071e3e) (w 0x2d82794c3271a19 0x27c46b58f3192ca 0x18bc4814d6b8116 0x35ac0fa8f339216)) (q (w 0x3c8c78f80091d86 0x265c1364d6b9afe 0x3c7e0458ec393e2 0xedc1d38f3594e6) (w 0x35ae6bf8f231ad6 0x21ba791ca531209 0x3c8c40b4f378d76 0x22845888ea103ea))) (q (q (w 0x35ac4258f3712ca 0x27c26b5cd7f09fe 0x18c444349f18116 0x221c318885c9aff) (w 0x15c454a8f2c9e47 0xed441281c1187e 0x3cbc79186d11c82 0x1fea720cd6b1e36)) (q (w 0x2172796c7e10c66 0x326279bc88f0c66 0xecc7914e419c82 0x3392720cd6b1c82) (w 0x20144f28f398afe 0xc1c3f18a290826 0x15fc7388b0a9e77 0x26d279eca950ae2))))) (q (q (q (q (w 0xa3c69386eb0b22 0x2c9450c86730cea 0x3cf43f884f3040e 0xc1c4cf81c11412) (w 0x5c475c801e9e7b 0x15fc585810d01fa 0x70428a8a950ae2 0x20cc07e83429e7f)) (q (w 0x9bc1f282210646 0x3cfc0458a091a16 0x3cf46f08349194a 0x3cec368899f0816) (w 0x3bdc72083071ad6 0x179a79dce41060e 0x357c40e4f3d8ae2 0x18bc6af88149e7f))) (q (q (w 0xd2479985c11e7e 0x3cfe5af89d516f2 0x3cfa7a0c9f10fbd 0x39047a08d6b1e76) (w 0x29cc78f87e29e77 0x3cec1db83a70766 0x2412720cd6b1c82 0x1aec4378b791e72)) (q (w 0x212c4448349102e 0xd266b58e410fea 0x2de673c814510a5 0x314078804f0511) (w 0x146c51c89370bca 0x3c62bf85c109fe 0xa2643786331239 0xd246b5c7171931)))) (q (q (q (w 0xd2438b89d49c83 0x364c0a28f309e3f 0x39ac70f4f3181f6 0x17040f38f310f5e) (w 0x294c40e4e6b9216 0x39ae27f890b1cd6 0x49409d8ee91c0d 0x34ec51c89370c82)) (q (w 0x4ee2e084ff062a 0x79c09d878516c1 0x18bc4818a85102a 0x1c5c2ee808b1cd6) (w 0x19945d6413b8e32 0x1c5c09d8b5e8f0b 0x34ee31787988277 0x3b1c07e8e078f5e))) (q (q (w 0x3b0a735cb7d0686 0x2784735832314e6 0x3c7c09d86d10116 0xd2438b80090a2a) (w 0x243a09dce411e82 0x2a143f14e6b96ce 0x9b404587f10fb6 0xe9c1dc83b314e6)) (q (w 0x39ac09d83b70806 0xd2438c87171c82 0xd2631889108277 0x7d44518bad120d) (w 0xc1c5138413047e 0x2442201c08b0c72 0x21c420189210c5e 0x4ec48c87f70692)))))) (q (q (q (q (q (w 0x241c2e087a28807 0x100e09d84030e32 0x21c2720c6751649 0xedc1d38f350692) (w 0x4ec48c87f70806 0x205454689028277 0x104c0e081f50ba2 0x242a1a4c3071452)) (q (w 0xd2448a440394a6 0x24521a4c7f310da 0x18a431383490e2e 0x20521a4c13b0c5a) (w 0x2c944814e6b8772 0x21b40458ec3059a 0x24ba542cc3f150a 0x22c761823712ca))) (q (q (w 0xe9c5a28a8510ea 0x3b1e4f88822950b 0x182c3f98e6b150a 0x189c314862d0692) (w 0xd241d988870276 0x223a542c13b0c4e 0x1c5c38c881d0806 0xee41d98629150a)) (q (w 0x4ee09d84ff0692 0x14ea1a4c6eb1525 0x20e473c4403961e 0x81418c8e2e950b) (w 0x38be20c8976961f 0x37c2627c6c5189d 0xc1c77b4df18ba2 0x27cc45d87729cd7)))) (q (q (q (w 0x22ee09881648ee7 0x181c4f94ee98382 0x2f0c4454f1f9332 0x4ee6f8813a9787) (w 0x37c64f986070671 0x3cc644e8e411141 0x3c1a74dc2371d35 0x18a44874f3b9d02)) (q (w 0x18c445a4f3f922a 0x179c2b881a89e87 0x22cc52981d11012 0x343474c85d106ee) (w 0xc9c01b803b007e 0xbf473387c3044e 0x8fc278826d1cca 0x20bc27f8627116e))) (q (q (w 0x6a645e808b10f6 0x224c3f38861116a 0xdde09d8f4312ca 0xddc732c62f1169) (w 0x3bc78f43778276 0xc4c6f489fa9d33 0x27cc3038a81126e 0x3c4a7a2c0ef0b82)) (q (w 0x21244e78c290886 0x1b5c4178f0d1012 0x10e44bb48498276 0x3bc42486b30c3e) (w 0x189c45b86d71e8a 0x212609d8e991126 0x30a62c885a11769 0x3a6455585d11091))))) (q (q (q (q (w 0x3d0c43d8627116e 0x4ec45a83770276 0x212673288bc86ef 0x34321bbc13b06ee) (w 0xdce733837306e2 0x25944498aab04da 0x218441787e70116 0x18bc45e83771e86)) (q (w 0x3a6609d8627116e 0xdd432c856f1769 0x1acc363828f0e02 0x16dc46f8c310d82) (w 0x4c429f89370872 0x22cc2798c291432 0x2aac36b8f111e8a 0x22dc74c89411126))) (q (q (w 0x13fc3178627117a 0x3d0c430887b105e 0xdde09d837706fa 0x22d2614c23704d9) (w 0x11821bbc13b06ee 0x176434889c30406 0x1e7422582411412 0x342c764810d01fa)) (q (w 0x1b4441787e70116 0x97c1dd469190c2 0x19cc788869f0476 0x21344e78bb509be) (w 0x3c521ddc0e91012 0x19643504e9989be 0x399c74c8bb509d6 0x3c4e41786e90dd6)))) (q (q (q (w 0xeec382857112bd 0x22dc78986d10d22 0xddc31888610c4e 0x3c445943bb8276) (w 0x1d9c33a82f3164a 0x20bc45583bb1482 0x22dc318886106ee 0x4ec45a813b0c4e)) (q (w 0x224a1bbc13b1092 0x18bc3f389650352 0x3d120d4c63110c2 0x3b544498aab0dae) (w 0x170431388b70c62 0xeb452988088777 0x1f9c0d4808b1a16 0x22f445b8e330776))) (q (q (w 0x18c4317862710c2 0x21ec1bb882f09fe 0x49468741a98276 0x6a445a43bb86ce) (w 0x4ec7a141a98276 0x3f4766879c8d23 0x22c6858ec9021a 0x257e430882f0fce)) (q (w 0x1e7475cc0791d71 0x2f3c73d8b7d0196 0x257c76a88930642 0x189c45b88610a2a) (w 0x3c43b3495f916a 0x22ac45a862712be 0x170434881a90da2 0x212409d83771c66)))))))) (q (q (q (q (q (q (q (w 0x166438240f18276 0x6a632d828e8277 0x1b043758c070e0e 0x19cc0c243778e0a) (w 0x1a461148d56830b 0x1b043758c07051d 0x127624e88e28ecf 0x1c02455c5711a59)) (q (w 0x1b744db449d893a 0x26de18a8aae92bf 0xcc216ec2dd1cb5 0xc845ab4d2d8426) (w 0x81e38a820696af 0x38521bcc6d106f1 0x1b5c6034e158e2a 0x28f620d8a3c980f))) (q (q (w 0x3732623c6d5188d 0x106463b4dcd8db2 0x223620c888c98ef 0x2952563c20d158d) (w 0x397c7654a5583de 0x2de600d8b789d97 0x2dea764cc411d91 0x105c3ba4b7b8da6)) (q (w 0x369620c8da48eeb 0x10ea326c6370c99 0x1c5c77e443b8832 0x29b63d18a6c9d9b) (w 0x1cd247ec41911f9 0x14ba77ec6d1077e 0x1b442d583430d96 0x2232789c3bf022e)))) (q (q (q (w 0xecc744488d8092 0x18ae31587fa9d13 0x3c561df85a51049 0x205a7a2c4f508c9) (w 0x6a27a3c90519f6 0x6a638287070dd6 0x16447604f49875a 0x1dc2324f4b8dd2)) (q (w 0x1e9e3d386709e9b 0x3d3e27484dd0025 0x1c4a146c7310519 0x1bfc3664b15962a) (w 0x11b428985f506f6 0xa3c23f84c10dd6 0x11541ab835b06b2 0x13c41358eb10c06))) (q (q (w 0xfc007800d19ba 0x13cc5f08eb71432 0x2f821abc08b1322 0x15423044559dba) (w 0x11b6031846080ab 0x3a4400451382d2 0xeac1da46ff8fbe 0x3a44014cdd8da2)) (q (w 0x3cc4034edd8fc2 0xd4c0288c769ea3 0x13fc0768137199e 0x289453e4f53972a) (w 0x29f606e88a70ff6 0x3d563fa80e9102d 0xeac5208e671851 0x4a5e7c6d1179e))))) (q (q (q (q (w 0x2904764465f8cbe 0x399e31887989853 0x189c4374f578f2a 0x12127acc6bb10da) (w 0x12162e08a3903c2 0x3c867938cfb1e41 0x3d6e79384851e35 0x3d76314862d10e9)) (q (w 0x3d7e2e087a31d01 0x3d8643586331215 0x1a7c21c82c50775 0x1b5c12286750bb2) (w 0x28e42568cb48777 0x15cc6d24f6389fe 0x14f402786410af6 0x170451c8f6309fe))) (q (q (w 0x2b3c40a464189fe 0x24443208f271c2a 0x3d64305815d0012 0x37c27b1c0f11e46) (w 0x1c4a6f8c0f3071a 0x170451c8dd50d22 0x3d9e1ea87129ecb 0x13fc2e08a390c1a)) (q (w 0x17043d186409ed3 0x3db631989209ed7 0x3dbe42f8633114d 0x217c7b8c631113d) (w 0x3dd61e88f649ee7 0x374124841f1eb5 0xc845128a4b06c6 0x3c8c4e086d71dfa)))) (q (q (q (w 0x4947ba86411ee6 0x28e43d1853d0832 0x13fc7938f210b82 0x3c47ac860b1e5e) (w 0x3c866b187f28c83 0x1f827adc0f10c62 0x3d6e0788f5b1ac6 0x3d8c3188df11005)) (q (w 0x3c47918f5b1c2a 0x1f1c3504df18c82 0xc841dd828f0cb6 0x3d647978df119ba) (w 0xeee32084f30e2a 0xeee1dd89651ee5 0x14ea320c2051ed5 0x1f1e1ea85d1162a))) (q (q (w 0x3dba1ddc3bb1931 0x112c2104b1592ca 0x37c62e78f5299bb 0x3d6e76a81370ab6) (w 0x4947b1c4391a1d 0xd5e1ab8d769ed7 0x3dbe44386271111 0x4fc65684ad1b49)) (q (w 0x74c65a8b9d0a76 0x189c48c89050b86 0x263c482413f89fe 0x343c3b6853a996b) (w 0x109c248842b0c7e 0x13fc07789f30a36 0xf24389463f840a 0x1b2433283670edb)))))) (q (q (q (q (q (w 0x10e4092861f0bb2 0x170436b8a390a7a 0x14643c386089eef 0xcbc23986a30852) (w 0x2ff43898d310e1e 0x33545db82bf16e2 0x394c5ca80f50006 0x22741e88a4f1e3e)) (q (w 0x182c27f8641120e 0x3dd44424003800a 0x3dd444f464190f2 0x13fc32080031206) (w 0x1b240928cd28007 0x13fc2e887c70a7a 0xeec12880030dae 0x228c31f400381e2))) (q (q (w 0x10e477f44e589ca 0x1f6c29d86b30b4a 0x1f7c56785d10f8e 0x3c438a83bb09fe) (w 0x3adc00883568c83 0x145429b8d630c82 0x1b5c38a83bb01e2 0xd5c6b187e28c83)) (q (w 0x145429b8641104e 0xc38a83bb01e2 0x14642db8aea8c83 0x2f8421c84270a76) (w 0x13cc2728f1d1cba 0x21e2272c5e109fe 0x1bb432084e512ca 0x1c5430580f10776)))) (q (q (q (w 0xd5c3f946418006 0x211c4b28d63113e 0xc38a86410d47 0x3c41dd85150a6e) (w 0x243c7b489028007 0x4fe0788003027e 0x246431f83570fe9 0x14dc31384e51096)) (q (w 0x3c41dd85150dda 0x1c5435187150bc2 0x14dc0018f6f027e 0xe1dd80f10a2a) (w 0x3b2a09fc60d0a75 0x31da1abcd0b0212 0x333c0b485bf1b8e 0x3b40f08ed5026e))) (q (q (w 0x30a2272c4ff01c6 0x189c3fa45bf8da2 0x13fc7bb463f8fe6 0x592320c3bb047e) (w 0x354469246a383ba 0x3ab43e686a30fe2 0x49411f80f10c82 0x190600183bb1cf6)) (q (w 0x397c2df8f631861 0x1b5c092864101ba 0xc36883bb1cf6 0x109c24287e48c83) (w 0x121627f89f31eea 0x3dd4403808b06ad 0xd5e2428cfb09fe 0x112c4e1869508c1))))) (q (q (q (q (w 0x43407e88331412 0x22c6858a410b7e 0x146c39e85710fe2 0x241c44e89f3084e) (w 0x94427f83571086 0x3c400186d10776 0x1f921abc641000a 0x121627f8f751ebe)) (q (w 0x1a562df808b1a15 0x1b441dd84851cbe 0x121606e80f10006 0x1fc2351cdf11da9) (w 0x22741e886a30d2a 0xd5c06e84851086 0xc1dd860b0c82 0x12b43c9435781e2))) (q (q (w 0x28e43d185e9111a 0x179c095857b02d6 0x13fc0f089f302ca 0x2052242c5c11c5e) (w 0x18fc4e08f470c4e 0x32d40788cfb090a 0x3a43138e8e8c83 0x1e1e06e863f1eaa)) (q (w 0x289472f8bcf0116 0xeec376864101ba 0x19061ab80030da2 0x19043c9c96519bd) (w 0x83c455435786ae 0x30c446f88290a36 0x1b4427f8d0f0872 0x49436b83570e2a)))) (q (q (q (w 0xc8468683c91cf6 0x19061dd8003047e 0x3746188e5f0b7d 0x49468786410872) (w 0xc3688e7b0dae 0x2e9414746418776 0x27a3e3c6d11482 0x9a427c82cf1416)) (q (w 0x77409287e906ba 0x18c0b581670382 0x8dc179820704da 0x27e38a8a910f8e) (w 0x9a642386271095 0x9a428d8571013d 0x3745128786813f 0x1bb4320863f013e))) (q (q (w 0xeec001835709fe 0x354475b409f81e2 0xeec28a8537013e 0x390204fc3570006) (w 0x3cc2320c7c705e6 0xbcc33a8d911d9e 0x20aa3c3c60b050e 0x1e1c3e388510e7a)) (q (w 0x142f083bb04a2 0x146c2b88a91013e 0xd5c38a800309fe 0x20a43ef86409053) (w 0x13fc28d85711522 0xd5c38a80030776 0x2b241e886a29053 0x1bfa455c0f10b4a))))))) (q (q (q (q (q (q (w 0xfa606e820907d2 0x22ac54887870f8d 0x182c38a85e109fe 0x20a41f4809f0776) (w 0x64a37fc00306ae 0x349c3ed8e9905ae 0x1c542c885a10b4a 0xf442798a190c82)) (q (w 0x20a41f486ff0fca 0xd5c38a80030776 0x254a001c09f01e2 0x64e1e8873d0c72) (w 0x3c400283bb04a2 0x18fc04f8cdf026e 0x10f447e43e98006 0xf4449b8d0f0d46))) (q (q (w 0x4dc1f480e301da 0x3c4001863f19be 0x14dc04f8455013e 0xe1ab83bb0a2a) (w 0x6400e80130849 0x29f43178e8e86af 0x3a45b08b5f07d3 0x121427280dd01de)) (q (w 0x275407886ed0c16 0x2d9c79f44558006 0x1b043598704890b 0x172e2e589fa89cb) (w 0xe2c1c683eb061a 0x4ac5c48773005a 0x244448a855b026a 0x147428d8491082e)))) (q (q (q (w 0x172c2c5430d89fe 0x37f41b387970792 0x31da1f5c313024a 0x343c024855b8b9e) (w 0xe341f581670a7a 0x10ac54083390632 0x182c376830d0c0e 0x121411f86d708aa)) (q (w 0x146c24884170776 0x3c400189d50a3a 0x31b4236430d89fe 0x10e42ec816705a2) (w 0x39ec68681251a1e 0x109c1868b5f0642 0xeec27f823f0a3a 0xc36001848513aa))) (q (q (w 0x145b081370325 0x27541dd8251061a 0xfa20c9c00301e2 0x3a406e86ed0696) (w 0xc364ea80ef16be 0x333c25a83d11ea5 0x64c1868b611daa 0x182c07884ff13aa)) (q (w 0x118a0c9c003090a 0xec01f8d231ed6 0x13c413682a1044e 0xc36242823f0116) (w 0xfa61dd81930006 0x5140a484211d05 0x27c41f48e7b1aa2 0xc242860b0776))))) (q (q (q (q (w 0x18bc40e43e98326 0x109c13943eb902a 0x2d840a089f31a1e 0xc0c9808b07d2) (w 0x9cc68743e98776 0x215c317884684e7 0x2d8418a88d8882f 0xeec0788b5f061a)) (q (w 0x364a186c1930006 0x343c1f981250382 0x252421c834306fa 0x9b416b82c71b22) (w 0x16fc13e82870476 0x37420b830d0da2 0x12140c9808b07d2 0xe00183bb01e2))) (q (q (w 0x3c644786291111 0x29b20c9c08b0ff5 0x4ac0b242c797de 0xc3609a81648257) (w 0x206c19c82191195 0x34f42ab853a8433 0x14f21ddc77b0efe 0x1dfc1dd8557026a)) (q (w 0x1ba447143e9899e 0x155e374870088ab 0x162e2ca85a71cad 0x172e081850d138d) (w 0x1f6c3da83b905fd 0x1f7c0e081c703a2 0x1a8e33a869e8c83 0x14b237fce7910a5)))) (q (q (q (w 0x100435147738076 0x13cc4d08377168a 0x1e1e38c859d0dae 0x206e20782f51385) (w 0xddc0c28659090d 0x1ba438384e50dae 0x170462748298e0a 0x14141e08b8e90af)) (q (w 0x133c63b8a390836 0x22ae2e087a30bd2 0xd8a46cc5051471 0x17a247ec20d0416) (w 0x18cc478496584f2 0x270e18983669383 0xa361b480250519 0x2922505cd6b10c1))) (q (q (w 0x2b263828a7d86fa 0xce4575c2150fe5 0x196c384837d16cf 0xb642588c1c971f) (w 0xf241f889f70e26 0x2b243918b8f10a6 0x179c2f48cad0ae2 0x242f085c110ae)) (q (w 0xc3f686cf0fee 0x74c3f087e71bda 0x12dc6ed48578fce 0x15044c085051276) (w 0x17045f38cad0a7a 0x74c3fb80091593 0x1f9c6f68857024a 0x270a42bc7e10fc6)))))) (q (q (q (q (q (w 0x2d141998e79048a 0x270e36b837d076e 0x3cb25c7c8291e59 0x15c45c78b958e2e) (w 0x17043f686cf0bce 0x1f7c00188571386 0x71c3ed4ba58fc6 0x1b3c5c785ab1853)) (q (w 0xc3f687df1386 0x1f8c0928ba5172a 0x215e78387e510ae 0x215c4ab8aeb0669) (w 0x3c1c3f187e10b82 0x2bae31988bc90af 0x384c1f782dd07e1 0x2e5631888e885bb))) (q (q (w 0x2e960018ef1115d 0xc644ab855b0a7d 0x16dc63e455b8d56 0x13d445a85f7042a) (w 0x3bc445987c30b3a 0x22ec0e08857174a 0x2e96098816700da 0x2e965d28ef110f5)) (q (w 0x2e965d28ef110c1 0x31f62c885a119ed 0x1ac2ad82590669 0x219c141813102ce) (w 0x966001860b1102 0x240a67dc11b0a5d 0x1ac2ad8335042a 0x4c4141860b02ce)))) (q (q (q (w 0x349642b886b110a 0xcd410a88590f9d 0x59c036806b0ab6 0x1c642ce860b0262) (w 0x21643df42838506 0xa0c098816700da 0x31da141c7190b3a 0xf2440d455b8092)) (q (w 0x200c29e83b91276 0x7240e185d10f7a 0xa0c411813102ca 0x3ba438c859d0d9e) (w 0x9665d282591a4a 0xa0e2068f010825 0x2e3a3dec7151e59 0xc3f6859d0d9e))) (q (q (w 0x1f845b387e29037 0x1ef440d4b6784b2 0x1fc43f28b6706fa 0x89a12cc25910ae) (w 0x1ef61338d850556 0x188a162c2c5051d 0x55a25dcc6d0976 0x1b74561481b86fa)) (q (w 0x237c6738cdc90af 0x2d9e36486cb0652 0x1a825c7c2ab04cd 0x186a5d2c3071d9a) (w 0x1c1427286c511aa 0x204a46ac23f0dae 0x33762b885ab000e 0x75465f8de907dd))))) (q (q (q (q (w 0xb961728e12997f 0x32fe1c68ce3197d 0x19942ec8949151d 0x1a9449d870d0792) (w 0x252636b85c11eee 0x2a3e2ce85a5101d 0x237a572cae50c35 0x2b92671c4250842)) (q (w 0x8fc36b820f050a 0x19946d1854095cb 0x8fc0988c6b0ba2 0xfca698c2591a4b) (w 0x3232172c3ef05ca 0x2ec632c8bb10d86 0xb7417282711cb5 0x34c4778889285bb))) (q (q (w 0x1c6442c8ad085cb 0x22640b281c10b3a 0xa3242cc1310006 0x12419983350582) (w 0x255c4c085071276 0x59c2e0853d0a82 0x227409888a3000a 0x34c443c82e510b2)) (q (w 0x10cc225841e851b 0x2242e5846708ca 0x7143da87db09ea 0xc3f687df039e) (w 0x216614689d485cb 0x216438a8a7d06ed 0x1b3c3f286d70fbe 0xb9400187ed0b3a)))) (q (q (q (w 0xa343f38259051a 0x216611f894885cb 0x1f92568c3170665 0x96417287f110b2) (w 0xfdc1af42e5851a 0x235646a8b1116ce 0xf2431186c91a19 0x260449d84390cca)) (q (w 0x2d9e36b853d0a82 0x1c642ce878711a9 0x2356367823f0dae 0x1c5c18386411389) (w 0x1f7c46a87f113aa 0x8fc36b80030fda 0x1994580853a8c83 0xb9246ac7131276))) (q (q (w 0x96414687e50c82 0x19946d18ddc84b3 0x4dc70c813712a6 0x1d62172c3d1051b) (w 0x33543aa85071a3e 0x371c14c8369046a 0x26ac51582bd004a 0xc544cc8d9d06a2)) (q (w 0x190609b834b000a 0x2e64348c6911301 0x318c12c47599b86 0xce414983f284b3) (w 0x4dc3ac49ab8716 0x35c445a47598b82 0x2c0657c8d26938b 0x32362e0893b1ec9))))))))) (q (q (q (q (q (q (q (q (w 0x50c1a880510a81 0x8ec7a488069a63 0x14ba6a8c20b047e 0x1b3c7a48c070d8e) (w 0x309c6e24d6b8b56 0x302436086c50dba 0x37450e4c278dba 0x20226d1c2591b23)) (q (w 0x142c2ef4dc59ac6 0x16744ba8f11138e 0x368c6a88dc50a6e 0x96407380dd0b3a) (w 0x13f42014da38d9e 0x238c25085331956 0x35ac36785ab0e02 0x204c36b823f184e))) (q (q (w 0x3746d1889d1086 0x100e2e8825901ce 0x16742db89751931 0x9140928b668a67) (w 0x35ae1228f489957 0x358c449882f16ce 0x37142ce86cf0262 0x96407385331b22)) (q (w 0x14cc6b188b28a67 0x358c45744038806 0x100e00184030a67 0x17a465683e905b9) (w 0x224c45381e1000e 0x182c3d18859000a 0xbcc3de43e98b82 0x16ac6848f491aa2)))) (q (q (q (w 0x2164367882b100e 0x100c12c80e707d2 0x2fd47528ac887d3 0x20a41be83f305be) (w 0x2a1c4058cdd17ce 0x178440388031012 0x202e2e087a30d9e 0x2b264a4820b1ad5)) (q (w 0x1b3c40585ab1ee6 0x3ac07383e91932 0x14cc201825901c2 0x39c6e243e98006) (w 0x106420d853a8807 0x112c36388de9017 0x100c57288c3138e 0x1774461440381ba))) (q (q (w 0x1c8c06e84031056 0x100e64c825907d2 0x14ca66ec63310cd 0x38ca201c0030806) (w 0xfa61f484031ac6 0x15044c084b70ab5 0x170407080eb02c2 0x34f446c8afa82c3)) (q (w 0x5a2201c77d0f2e 0x182c0b08131039a 0x21020b0c25907d2 0x227471485ab03de) (w 0xfa61f38d25100e 0xa0a299ca1d1ec1 0x38a42d5855b83de 0x1df64158807113a))))) (q (q (q (q (w 0x39c06e83e90a65 0x1e1a1f4c16104b2 0x14ce36788131002 0x14cc1dc85ab1051) (w 0x39c0b083e90d9e 0x964073877d04b2 0xfa6367816107ce 0x271a299c13116cd)) (q (w 0x1df62d587050d86 0x216436788071c52 0x57c455479787ce 0x210607080eb026a) (w 0x1df2455c0e71e55 0x374455877d8772 0x5841f487970d9e 0x1e5e12c80dd01ce))) (q (q (w 0x20a44a482451689 0x35b2414c8010d9e 0x201c41488ab8ae2 0x1b3c1f487970efa) (w 0x58412c80e701ba 0x1304262861887d3 0x6ac2b484a919ee 0x34841cf84e5034e)) (q (w 0x203c1dc8a8f03de 0x12a611f8532873f 0x12a443380031729 0x1b5c1cf88e70b82) (w 0x37400183e91132 0xe7e0b0825901ce 0x1c6444e8d251ec1 0xfa60b0839f0e2e)))) (q (q (q (w 0x3cac254c5c10951 0x3632299c0e7100e 0x2cc67c8e7907fe 0x14dc11f8c27158e) (w 0x1b5c2d583b90b82 0x14f427e89c68167 0x21d43cbc8410efb 0x1df2414c5c101ba)) (q (w 0x100c2f4477d8b82 0x4d40af8dfd152a 0x20a431988dd0efa 0x182c00186ed0166) (w 0x1c5c07580e701ba 0x1e5c45340b38b82 0x37430585330166 0x3372059c5c10e2e))) (q (q (w 0x2cc44c88f10952 0x1c5c12c800307d2 0x136a059c161073e 0x14f44c084b70a0a) (w 0x5862e085411e0a 0x2cc1cfcd6310f5 0x21e46928f3687d3 0x216444244038166)) (q (w 0x269441388810f0e 0xfa42018f230006 0x350a059c0b310f2 0x1c642ad43e9826e) (w 0x318c05944038772 0xfbc1e58bf48167 0x371c66a43cb87e6 0x14ce35c8bba8953)))))) (q (q (q (q (q (w 0x27522adc5050a79 0x1b1c58c477d8166 0x230c2978b4b0d7a 0x1f7c12c80dd0efa) (w 0x1fb43f8859d0d9e 0x3da12cc0030166 0x3de00487250e82 0x3c6a3a0c5071b95)) (q (w 0x1f923bec0b310b2 0x1f8c12c877d12ba 0x355c51c42598166 0x28d449d87130452) (w 0x291a3bec3d10b82 0x6fa3c3c3d90456 0x1e5e66981bf824a 0x3caa414c3330626))) (q (q (w 0x96400f81491d4e 0x1e5410a87989083 0xf240e283ee842b 0x8540a4824906ce) (w 0x1b5c19c83330626 0x21041c68829071a 0x37407f810f0216 0x13142fb421584b2)) (q (w 0x21060a28e769053 0x1e5e5f586cb0f2d 0x188c03084c91cdd 0x1dc225842f0492) (w 0x107a46cc6d7003e 0x7a40ba8c911e5e 0x14343638c8f11b2 0x16746cb8beb0a16)))) (q (q (q (w 0x85412c8797037e 0x1e5e2648060842b 0x3d8210acacf0429 0x85610a81bf1d4e) (w 0x2cfc47e8b451359 0x7d46a987190b6e 0x270c14148d98f3a 0x11443cb8622934b)) (q (w 0x269638c89a48f2f 0x2d9c2ef820b0905 0x354c38c85d104c6 0x4940b68149112e) (w 0x2bac43049c38a6e 0x167436789a515d7 0xd8c18989c4934b 0x3a9c4d281f510c2))) (q (q (w 0x1b5c46c80170492 0x167407f810f01ba 0x43c4e182590d9e 0x9642ce821501fe) (w 0x10bc3cb8018934b 0x1e5e36b824900ee 0x1b3c3cb8d9711b1 0x1b1c647859d0dae)) (q (w 0x1e5e5f5850b0a1a 0x13f43cb812512c5 0x85412c89a517d6 0xf242e888d4842b) (w 0x1b5c1b1835d0d92 0x3fc08788328f2f 0x269611f8f6091b3 0x26945b347978f2e))))) (q (q (q (q (w 0x8543cb81250ba2 0x1e5e0e283f0842b 0x3a9c79b49a587aa 0x13f44b149c3842a) (w 0x4945bb8ce712c7 0x854442859d1386 0x28aa10ac6cf04b2 0x2b3c40349c3871a)) (q (w 0x2bee08589c598c6 0x2bec0bb81e91389 0x26b259fc259042a 0x1c646a9837d0b6e) (w 0x1ecc3ce8a2b03ea 0xa0e38c8282935b 0x1da40fa895d1125 0x167410a86cf135a))) (q (q (w 0x43c07f80dd167e 0x1c6450e49ad84b2 0x323c0ba80350f3a 0x224a5ddcbeb0a1a) (w 0x309e0fa8bf598c6 0x1af40ba8b191775 0x26b46138beb0d8e 0x26b610a8259167e)) (q (w 0x21e458cc5d11c41 0x2f47a58e3e967f 0x279438c85ff04c6 0x14dc59fcb3f10f6) (w 0x26b412c859d0d9e 0x14dc0ad49ad842a 0x96457d8beb0a1a 0x2fac35e86c71e2e)))) (q (q (q (w 0x26b412c821515f6 0xdf41418bf495f7 0x5c2e889570666 0x37407f816d02b6) (w 0x4942ce86cf0a6e 0xa0c4b18bea8507 0x49412c821515f6 0x14dc2ce8b3f135a)) (q (w 0xa0e10a86cf04b2 0x22144b1c95d1139 0x268210ac2150506 0x200a141c7150b3a) (w 0x215c38249ad959e 0xa0c0e08a4906fa 0x85438a859d0d9e 0xddc1b98ca490af))) (q (q (w 0x1c542ce86cf047e 0x3d0c43043738dae 0x2cfe417837315f7 0x215c59f81f51341) (w 0x85438a82590b3a 0x7a44e28c2690af 0x96410a88570506 0x271658389d890af)) (q (w 0x9640df88431e4e 0x2eee3b18c0e967f 0x24ec29d8bcd096e 0xf542e889730e26) (w 0x29240e0837f0716 0x1a043058b3f0382 0x1b5c1bb4b3f920e 0x303e1838ca486ef))))))) (q (q (q (q (q (q (w 0x313c381865b0dfd 0x26041ee8bba984f 0x12ac61381251436 0xddc2ca85a71a96) (w 0x1b3c305837d072e 0x2ee442189070d02 0x32ac42943778ba2 0x32461fb83b7168a)) (q (w 0x4944ab8dfb1205 0x21ac1bb8c91184e 0x328c71b85d1181e 0x96459f8e331166) (w 0x215c4b188430d9e 0xdcc42e4377842a 0x2c644d2887905ce 0x20140f987bf104e))) (q (q (w 0x279412c828303d2 0x8541bb88850506 0x2e54433421584b2 0x9640df89c506e7) (w 0x6fe00182151076 0x8540df8b191131 0x257444c41bf8006 0xc41d8b1106ef)) (q (w 0x270443348578e32 0xc44088e710ae 0x215c651837690af 0x220441d81bf115e) (w 0x203a0dfc003042a 0x6fc4f381e9159e 0x854473888104b2 0x3fc29741bf8006)))) (q (q (q (w 0x2d141fb8c9c842b 0x1a8432d8e7886ef 0x1afc6da48578816 0x3fc3d749638d7a) (w 0x8be1178b98934b 0x208a4e2c6271221 0x37451549e59e82 0x22c5134b3f86fa)) (q (w 0x15bc4a6852e972b 0x253636786e90a16 0x303e35e86cb06bd 0x5041174c278a62) (w 0x29cc3de8698845f 0x327610e834094e7 0xf92038c0710149 0x1b32052c27d0502))) (q (q (w 0x83410784870a16 0x32ae1ed8d9c994b 0x337636785ab1a55 0x14aa67cc1f50505) (w 0x30fc75a4d098d86 0x892695c3a7168a 0xecc1908bdd16fa 0x2fac365861c9aa3)) (q (w 0x29cc65a461d8b3a 0x253432c8d4b0cee 0x1b3c713830712b2 0x14dc091828704fa) (w 0x2d140d446779086 0x43c1138e8a8353 0x9f4183867711b2 0x19de36788430352))))) (q (q (q (q (w 0xc1c6558e9b1139 0x221442181a904fa 0x19de36786770fe2 0x352c27380711065) (w 0x7ec32c81050232 0x267c3838b0b0dd2 0x14d41d98183136a 0x1b3c0d4827d0cee)) (q (w 0x32d2038c3071086 0x137c42b44e79d32 0x137c2324677860e 0x32d4221808b10af) (w 0x16542d38d4a929b 0x5406788c292b3 0x1ba428586cd0656 0x3a6a195c6db0d9e))) (q (q (w 0x33ea36dc27d060e 0x81c2438adf0a16 0x6c183859d0d9e 0xd02539ccf90022) (w 0x2c2e104820d0766 0x14bc07f89bf0841 0x365c2ef82270a16 0x107c29549bf9cba)) (q (w 0x3fc05e84870032 0x17fc7a586c3021e 0x1b3c0fa8ec1143a 0x7d413140bd8b3a) (w 0x91c2288622943b 0x13742fa42478cf2 0x32ae065811a8cf3 0x2f62ce8a1d0179)))) (q (q (q (w 0xecc64e86611985 0x1b3c2ce88e30d8a 0x330e27485f4993b 0x108a6abc5ab1025) (w 0x7d46514d6b890e 0x364654887c69b1b 0x1f826cec1f11945 0x35446768a911156)) (q (w 0x1b3c42e885f10c2 0x160e2c185ea9157 0x1e5216cc2d907e1 0x32441bb8aef042a) (w 0x328c6cb840b16e6 0x1b3c0d483e105ee 0xdde430885f1046 0x11cc26d80690781))) (q (q (w 0x39c0b5812b061a 0x17042f48cad0b7a 0x2a4612c8f58861b 0x17042f3857106ee) (w 0x704651437798c6 0x208c631885f06ee 0x318c455437790c2 0xdde3188377065a)) (q (w 0xa7a455cd971765 0xb84047879f0ca6 0x16f44d4875b0426 0x20545dc84d106fa) (w 0x36740f387cf0816 0x244434086ed1c16 0x17a465688cd108e 0x4c40b0408f913e)))))) (q (q (q (q (q (w 0x227c1f0808f0fe6 0x6a415982f718c6 0x32b42f485e70ae2 0x211c48886810d9e) (w 0x38c2047c5c1119a 0x1a0404781c118c6 0x286a047c8b510da 0x17040b0c3db0282)) (q (w 0x37445d87f28427 0x84c44f887319da 0x704721429f8dda 0x22d40478887053e) (w 0x10fa047cf2706ee 0x184c15f84b70f4e 0x1c4c4fd834d1472 0x350c1e881431276))) (q (q (w 0x16ac4af41438b82 0x1b3c4d68d191586 0x2aa43ca429f8c62 0xdde5648f5885c3) (w 0x136c4d4839110fd 0xacc3f084d184f2 0x32b42b88d911156 0x76c2de85e90bce)) (q (w 0x217c42e85351006 0x1e8c68186811046 0xa7c31885c117ce 0xa7e04786810286) (w 0x16f41f982e709b5 0xddc40a42b3871a 0x227c2b882790566 0x50c2f385e9195a)))) (q (q (q (w 0x233448886810d9e 0xace2e081d310da 0x17a465685bd09a1 0x3c821bbc5c117ce) (w 0x1a040a1889f1156 0x170479e82b3110e 0x23e047829f03a6 0x3c9a14fc3d305b1)) (q (w 0x1042047cc99011e 0x1f6c73c82f503e2 0x71c0e682611c52 0xace5a283b70772) (w 0x343216ccd090e09 0x1b3c16c44d18492 0x14d6620882685b3 0x32b470982790f1d))) (q (q (w 0xb7c17383ef0bd2 0x23a329c5c107e6 0xd0a3c7c5e11416 0x21744d1832114fa) (w 0xb8c26d47a790be 0xe341f983ef1c26 0x9e43bf81430f4e 0x1c8c65685e90d02)) (q (w 0x1b3c00185c10b7a 0x21c443185e1011e 0xb8e3c781db07ce 0xddc1e98bcd1bd5) (w 0x218c29b8681154e 0x1f8439181db10e2 0xf9c2f0808f05c6 0x1b9456142e38f1e))))) (q (q (q (q (w 0x179c2f482791a02 0x1bb40e98cad04f3 0x1e3c43888630006 0xb8e29b8aa705c6) (w 0x3d0a1bbccff0b19 0xb8c2f0808f0e2e 0x1ac54e458d9932 0x16f631882e280d7)) (q (w 0x76e0ed838d0ca5 0x221c5d984330df9 0xb8c0a1889f03b6 0x23c34089110b1a) (w 0x9e20edc5bd0bc2 0x24442c680030dda 0x16f40ed85c1119a 0x25920edc58d03a6))) (q (q (w 0x76c79042798b82 0x32b20edc5bd0b1a 0x16342e081db03a6 0x23c2c683e70e46) (w 0xb04338408f8bc2 0x1a9449d81db8e1a 0x14f40278da485c7 0x1c5c43a404f8a76)) (q (w 0x10ec63b453b90c2 0x10e429c85128b1b 0x1a7c33a81a88a27 0x17a42f384cd0ae2) (w 0xf7438945398e2e 0xace1f382b28b7b 0x7041598a0104c1 0x194e08789a48567)))) (q (q (q (w 0x2f3a372c1c7100d 0x234c0bc46fd8222 0x1c5c15947238a5a 0xace38b83071452) (w 0x7a3c7c8d30a59 0x42c3728895038e 0x22c55c8987021e 0x15dc5ef46e58382)) (q (w 0x179c6568541095a 0x13542c145778bd2 0x1ce403785771b2a 0x8c06f872b0e52) (w 0x31dc075864081bf 0x260402884b70c26 0x15043a0808f04a2 0x1dec3ab44b7826e))) (q (q (w 0x1e404187ae89ab 0x37c283800a8aef 0x14f42a080230092 0x37e405816902ca) (w 0x27dc5fe83d30ce1 0x2a1438b89b08b07 0x182c66f46138766 0x182c242467182c2)) (q (w 0x19c62e086708e73 0x22823abc2590fe9 0x3bdc2e4853902c2 0x1dee04786cf060e) (w 0x1dec0b0c16116c1 0x2a223bdc5c10ce2 0x22c3d5846505c6 0x179c65684cd0776)))))))) (q (q (q (q (q (q (q (w 0x17044b28d310bd2 0x21ec44983151cca 0x19c43ab877b1172 0x2e623bdc005011e) (w 0x2ff225bc137096e 0x13341bb869f0cca 0x17a42f38cad061a 0xc362e089650f46)) (q (w 0x1bb418387171ede 0x574059808f0006 0x170425b43778c52 0xddc078892f096f) (w 0x1dec0ae80b3000a 0x22844ae888881e3 0x1dec0ae80b301e2 0x21ec25b889281e3))) (q (q (w 0x337a078c77b01e2 0x3c4314860b0286 0x12de0a188a086ef 0x8523bdc3150ef9) (w 0x110c72287b30a16 0x11946cb842f0896 0x179c266857108ce 0x1dec2e0808b0bd2)) (q (w 0x1d5c04786cf096e 0x85634080f106ee 0x22243abc3d11919 0xddc078821510f2) (w 0x3c43bd8b60842b 0x8545af8215090a 0xd442548168842b 0x256c07580e1079a)))) (q (q (q (w 0x222409b83150c82 0x2cc1bb80051142 0x944078821502ba 0x27c434a40b3811e) (w 0x170429c40f18222 0x20ac44988a1060e 0x19c404786cf0426 0x1d5c34084b6842b)) (q (w 0x22821bbc2150ce2 0x23c1bb87e501e2 0x13a1bbc6710166 0xeec3d582e30b06) (w 0x37c2f48cad026a 0x228c13c85c1000e 0x19c410a837707d2 0x94400186ed0d02))) (q (q (w 0x2cc1968005011e 0x27540c1884881bf 0x8543ac8484842b 0x2cc5b085e1011e) (w 0xbc40fe421581be 0x3c4c2df823b04da 0xb8e088808b1572 0x105c171875913a9)) (q (w 0xf9c04785e1090a 0xbc650887f485c7 0x37c10a82e316c1 0x189c45a40b38166) (w 0x337a10ac8b701bf 0x3c461442e38426 0xacc44940f19e26 0x3c412c82131056))))) (q (q (q (q (w 0x73417180b3011e 0x1a040a140f18166 0x1b943f2414381e2 0x3c4047814303c2) (w 0x17040b040b38166 0x19fc34c40b38166 0x8dc5a28ecd0cee 0x22c51383070e2e)) (q (w 0x2cc0478269042a 0x1704405830c81e3 0x1c5c6518f6f0382 0x85431f8613060e) (w 0x23c00186ed04d2 0x3c607886810166 0x50e6c882f30d45 0x58628681050a5d))) (q (q (w 0x23c059885901e1 0x2c0c17e822681e3 0x119c07f841f199a 0x15c42668d970e46) (w 0x9a42e085e70bd2 0x2cc1a586e50116 0x23c04586fd011e 0x32fa109c2690166)) (q (w 0x358c31f42b381ce 0x2cc42c80f10426 0x1a3c61540f1811e 0x9b45e7833b0ece) (w 0x1740298ad70bb2 0x343473d86d719c6 0x14c2109c23f0642 0x2f3c2df8c3108b2)))) (q (q (q (w 0x1b3c109850d020a 0x5aa109cb570dae 0x3c424242e39ce6 0x3b0c1ef8f2881e3) (w 0x2cc42c808e861b 0x2cc42ef408f81e2 0x2ce4da82f70dd2 0x142c7a684450bbd)) (q (w 0x13cc08889711186 0x3c638a859d12ea 0xdde2ce86cf1761 0x31ea05ec7190179) (w 0x1b2c35e8b4507ee 0xf360478cb48777 0x32741d9842f05b1 0x3a6c19585de8953))) (q (q (w 0x14dc53981a9050e 0xc1c2ce86030d9e 0x3642195c4c51eb2 0x28641958b0b0166) (w 0xc1c2798975164a 0x38cc7ac86cf0a6e 0x8541e6859d011e 0x1c642ce84a88167)) (q (w 0x2ce05984848657 0x12a64ba8c871cb9 0x111400b80f1137d 0x25d472e84a91432) (w 0x1c542ce86cf09e6 0x14dc1e684850c7e 0x13ac00940f19eb2 0x358c05943cd89be)))))) (q (q (q (q (q (w 0x10f42a040b381e2 0x141c55640f1826a 0x23642388832888b 0x12de1ef8a928953) (w 0x352c34686890aad 0x9044e484650bb2 0x25646cb84a90896 0x3c9c367894d0116)) (q (w 0x139c4ac44a99e66 0x22cc719830700e2 0x1c60478f331e4e 0xf9c10982e51139) (w 0x12a43f8825900e2 0x23c4218f271e66 0x2bb475340718166 0xa2c1e1408f8116))) (q (q (w 0x286437489bf0e0a 0x13cc72e84c10bbe 0x1b3c38a89751c2a 0x1af46b742138b3a) (w 0x2b9404742e58d8e 0xa2c1438d90811f 0xf0e585882e850f 0x50e38a84f30285)) (q (w 0x12a611f86d71b65 0x2fac1728e5f1185 0x341c50444e78d9e 0x1e423285d909ba) (w 0x1fac0a1844b0482 0x44408281190fbe 0x3292273c59d09ce 0x10bc461820b1e06)))) (q (q (q (w 0x1af436186c705ca 0x14e63678beb191e 0x3fc0b884211321 0x1c544d088ad1186) (w 0x16746cb8f2f1932 0x14dc67c821282e3 0x2cc038825902e2 0x155e1c683328427)) (q (w 0x23c5b0831507d6 0x84c5af80bd1092 0x5c429c80dd0216 0x2cc29b82591b2e) (w 0x2d0a047c0710b3a 0x1a7c16185d90896 0x13cc6c886750c3a 0x16747978c990e2a))) (q (q (w 0x50c6b183c2817b 0x2f4273859d0d9e 0x50e0598071011e 0x21240ea80dd1295) (w 0x45c0a183eb0656 0x23c05e84e70a72 0xc420b8c0b300e2 0x112c03c821d1e8a)) (q (w 0x12a46718c711412 0xcac20b817116c2 0x14e408281190286 0x2cc038808f017a) (w 0x23e06280f680e3 0x23b2059c6b90ecd 0x743c440bd9b42 0x151a062c0190026))))) (q (q (q (q (w 0x31cc2a540f78a12 0xd843658a9e8287 0x5c63d1814d0db2 0x18f40b883c90e1d) (w 0x271a0b8c8a30c72 0x23b440c82138a12 0x139e06e80ef01ce 0x13746ad8c610f11)) (q (w 0x228c47d8c670882 0x160e35a85468a73 0x5940f780dd0355 0xf540d980991172) (w 0x26609281510f12 0x4540f780390a59 0x15b4445839b1032 0x24c45c0403986fa))) (q (q (w 0x37407781ef1116 0x23b42c481651032 0x6cc1ea88b90072 0x4940a885430f12) (w 0xf240a1857106fa 0x1bd46f3897f0e1e 0x1b6431c863d0c6e 0x206201ccd5b124a)) (q (w 0xdf42b885890132 0x261437a8de712fe 0x1524476850f018a 0x18dc01c80f70a8e) (w 0x249436c86390c7a 0x23ec0b887f71ab6 0xd7a01cc5391146 0x290401882370676)))) (q (q (q (w 0x356c3c48b7d16b6 0xc8436c88510c02 0x96c1f940998da2 0x22e407481d502d6) (w 0xdf41df83b31032 0x16442d080c4822b 0x3db438a8d90818b 0x1c3c1e48367048a)) (q (w 0x1b6431c863d10a2 0x2df43c441438642 0x6ae3688321029e 0x50e0a1862d1231) (w 0x6ac3c481150179 0x21c40a18151029e 0x1e8a04cc0c50132 0x4940b2870f0366))) (q (q (w 0x302c05ec6390c7a 0x26444586d909ce 0x5c43fb85390072 0xf241b088a311f6) (w 0x222c27380bd0e1e 0x1b6431c863d0132 0x228c47d81710fee 0x1e8a01cc5390072)) (q (w 0x1e8a01cc0390b6e 0xe601c89070b92 0x61a04cc22b0459 0x2f606983750336) (w 0xabc155894f0081 0x115c22d84210502 0x1abc2a38d330cc2 0x34c05e87050e0e))))))) (q (q (q (q (w 0x1ba4279849c817b 0x23fa062c6cf0b22 0x50e47b81158c5e 0x9fc0a180bd05d9) (w 0x15bc0cd87070cc2 0x11e447186af0d6a 0x7e427986e90006 0x17e41f385f509ea)) (q (w 0xa2c0c341718b22 0x5e20c3c0d3017a 0x116c3828375129e 0x61c2a585490d5e) (w 0x1ba423c850f13ba 0x17e40f485f509e6 0x1abc24e41ab8b22 0x8b631788f68457))) (q (q (w 0x96e00188ff0006 0x17d40b881ab09e6 0x8ac2a541718b22 0x17d427985f9030e) (w 0x2f4357854a830f 0x7bc0cd882f0e0a 0x96c28789dd030e 0x17e4374847902e2)) (q (w 0x2f62c885f509e6 0x2f427980c516c9 0xf0205ec5910bea 0x3162398127025a) (w 0x27fa0b8c62711d1 0xc645c4418784b2 0x18cc47f419b8d56 0x72c0e487c28357)))) (q (q (w 0x2f62ea80bc8457 0xc441425b8e32 0x1abc6f142af9102 0xb5436d867a8633) (w 0x8dc13680790152 0x1c141fb8401168a 0x26d423f86af0dae 0x7dc38c86e90b22)) (w 0x677 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,1491011),(3,436899747228819481),(4,548888),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,2028451434957260068077355105665030),(23,792726454290980997),(28,7181353014),(39,262474119405294048980687765580),(42,936857587298918535),(43,122060220211335),(53,238713322386694149),(56,16980287575),(57,132504439890055),(62,7674638256169058181253),(71,25388475337674377253666820),(74,62871706577752443885592712),(75,114362498228377),(76,2150098843603716459575852614696964),(79,1139543209157517397),(80,9445746397715132317841),(81,9076622340864584368191),(82,12819284141),(88,968373436022988947),(89,76473819441644813566705826),(94,1153060607929049303),(95,436900846606229533),(97,72845344589573134576918664),(98,262470492037476332790977060868),(107,1108003719927685270),(108,34088551882777),(111,12885745728),(120,463922444504342535),(123,1108007568553976006),(124,14647097636780345917465),(138,131955757457494),(143,954862087519273109),(145,15034212566),(149,391830761445163027),(153,144296838723706290810476723457673614475268),(157,77380587633871626173907101),(159,499956189795901522),(161,16107880534),(171,4362567705),(172,118209782243481),(176,1098999269653127315),(184,14227923028),(191,35738154885145),(193,8265100717857529208985),(194,1108018014988288207),(195,9335007363384283422804),(198,562980193548083220),(201,1080956828496298008),(202,218259904036963),(204,116562192859334),(205,247613699965983328697571246086),(212,633901773675301922483341738146),(213,131955757334569),(220,1107986124788383891),(222,9445872500153832145056),(223,1139537711398125655),(237,110621214004751794283593791),(242,1098996520873787525),(255,9445818456959444263057),(256,224307217989731),(257,14832672917),(258,5704802357),(259,1139543211977056432),(265,1139528917520195732),(266,15436611648),(268,2150185501824687082370019671310342),(269,10773348923201055662084),(274,94569275629700),(275,98967590576260),(277,105562780213273),(278,14362222678),(279,463922444504588329),(280,463904850171019311),(282,10847144907794660253702),(291,9076838540037728886919),(293,74357461319984127709347974),(294,1035923583082487942),(295,1035927981732978822),(297,19647332235249081842548777),(299,14966300734),(300,1139537711398584407),(301,1139534415481462977),(304,85771571437601),(305,1153045214430617760),(308,1884323),(313,882780299594473494),(316,53332153065504),(317,307041168638452088749129244700),(321,1139543211977121952),(323,9445872508950931792053),(324,131956831748198),(326,1040379346839592985),(327,102266259734690),(335,35737282355232),(340,11275640973),(343,1139528367697461300),(345,74355690162263947768733721),(348,544759511306622050728527675525),(354,860289795288826018),(355,302091223272154688574290493472),(364,9445872497405590012092),(365,4362461201),(366,14905478176593689354272),(368,41543364945224170678379288856768839720),(369,2213847997219260760069),(370,127007754363015),(374,1108007568822427798),(376,131956831617048),(380,72845455265533976401526924),(383,77378373745326065200660625),(385,9445872508950126370961),(390,8523265057398552051848),(391,7342691439533838475398),(392,8855301951524280041616),(396,134702926586022),(399,14905230450026009223186),(405,76473413541207702985154729),(411,815235655193903188),(413,5132061240113437491636975342731425),(414,990910129817165977),(415,103366241058964),(420,9334908288592877379738),(427,124809201172684),(430,104465886920854),(434,1107989974220185750),(438,999917328669024391),(439,122103906101030099490308114),(441,14228455508),(443,1139543211977121997),(444,9335178533710127866013),(462,144294678971646624732480153884450944811036),(463,864790090340532249),(464,307041168527758110209454997532),(466,869298643609600157),(468,851279847053607069),(470,1139514621251829917),(474,1098981675722252456),(477,626461437836681584186039222433),(480,1842008532686258180),(481,1139544858291363904),(483,1135011022027219100),(485,14905446628855973748768),(486,132505782591621),(500,436896996973273113),(501,16107405340),(510,636375536251859229494211821730),(513,76473561115164140952109213),(515,77380144799411770892746909),(522,80273342496835),(523,1966243),(526,1139543210634780829),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(534,1459221259950268420),(539,116561924366468),(541,262474421489161483201370275844),(543,1468229558850871302),(546,51682885181459),(551,1013428127551135879),(554,77380587606847829453791436),(564,132506252247176),(566,114362498449417),(568,1098999269652856979),(569,15053020595190753755202),(571,923326993851793540),(573,8389255239),(574,932334193106534532),(576,68725315878991),(577,986377388634980484),(578,1966310),(579,119860593524899),(581,68725181653069),(585,563017029335531597),(588,130857387614374),(596,1040435979809628329),(601,815204864639705113),(603,9224241334949502181530),(605,609139043400997663483308130470),(607,9445818463007295275182),(616,1040435979809603719),(617,508960090381459488),(618,2679079),(621,277330608654923736974124138512),(626,1153060608063275196),(632,1040432130579267720),(637,8855446074960102162568),(649,62871374171527409349951513),(662,120960574849172),(665,138004683088070),(666,134153036390452),(669,9482765956958927716392),(676,122060220711062),(679,123709488226454),(683,292763116192899092),(684,9039940542241757790361),(685,51683154124822),(686,4612109407376003186714),(693,968391031162069127),(699,1080956829100482672),(705,1108020213407473862),(709,9335047913926496157736),(710,2150158273491163044394179269541892),(728,5192923329947888899567644306800796),(729,62128715882575),(734,7382745135),(741,139102516387987),(748,130857387475110),(750,127005673988231),(768,968374537145360519),(769,1884387),(777,76473450290564168848580770),(779,131404995559591),(784,116561521320072),(789,1080947480365178904),(794,53332488675408),(799,15436283928),(800,30830818381368988665061396),(801,68725584339004),(802,1139534415213011140),(806,309519165997544756919495245870),(809,8855396506223854534768),(810,13429734148748914294828),(811,122603935637559),(815,9335119974269313196165),(816,131957301805228),(817,138554371571884),(821,67077793103919),(827,5192923329040124484075613274316962),(828,1153045214564942031),(830,131957436039342),(831,131407076245678),(834,127008022667411),(840,8522819148252306530326),(849,9445818460257039810735),(861,1884201),(877,8892199938873481355433),(880,76167972019532010070442038),(881,68726725025851),(883,6308732987),(895,8523265057398753345686),(899,1153060608667254972),(901,53332152991769),(914,1751936540138848260),(915,3691298841),(916,1769950938648330244),(917,1787965337157812228),(918,1153027620096827559),(919,1751958533056086060),(920,1823994134176776196),(921,959366236768223379),(922,1098981675319402643),(923,19948751844240868136501252),(924,1966183),(925,3318025),(926,262469585601320996808448745492),(927,1013430876867518624),(928,51682885427219),(929,563017029805154349),(930,97318054699140),(931,92919001432085),(932,563017030409134125),(933,11878801440),(934,3350811),(936,3252517),(939,1040384846075535415),(940,1040384846075453465),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(946,463906499438460975),(948,87971199107207),(949,1153054011731607661),(950,12818694238),(951,761196308224704645),(952,626461740068109465145184551058),(953,990909029164556421),(954,32040223973969267557703684),(955,3318085),(956,3252551),(959,14942340130748496445506),(960,8117436686676624883865),(961,14610298737421724516418),(962,16039813175),(963,30240126918697),(964,80273342496875),(965,127008492937426),(967,544757999337699798199271850116),(968,117110136438931),(969,126456051720277),(970,756685010740740136),(971,35738289045533),(972,80273342496868),(973,954843394345042004),(974,864771401797632064),(976,2271899776764091374508365482336317),(977,876638),(978,2271904730338006202848682145497134),(980,1134987379439861884),(984,963850593599782998),(985,819735405523927094),(988,1139534415213011092),(989,657604719426961424),(990,1067452079545852070),(994,9002826357369619005588),(995,77380587498728999716487330),(1002,12818817134),(1006,68726255427661),(1012,15436218384),(1013,684627416702812184),(1020,9335065932172424028328),(1023,9445872512250808860853),(1030,1035908187637710950),(1037,12684107801),(1040,7859128224801036189853),(1042,9445872497403912167592),(1044,8818557098109563429024),(1046,1108003719121903763),(1048,9335137992516516233392),(1049,1008886589873487968),(1050,1040449725516931225),(1051,810728206269186100),(1052,9334921796642577686697),(1054,67077591801911),(1056,1040432130579177619),(1058,454892702778163205),(1060,16107700288),(1062,1153060607526084765),(1063,9224480056518964297906),(1065,1040435979809554582),(1066,1153060606586691772),(1067,132505044304008),(1068,1040432130578718807),(1074,69521167673649411661299865),(1087,292766964148019217),(1094,3689691127350883926025),(1098,100616052613255),(1099,7084373967159050666048),(1106,4095641094161963606038),(1109,8117526759770294648985),(1110,1085494518890045575),(1123,1134992872366907445),(1125,2150098844208105591415719610859524),(1127,562985691710398496),(1129,7268841412844082880644),(1130,74357461319966529617059902),(1131,90713400713236),(1133,1040455772025577638),(1135,1040455772025577641),(1137,77380587633871627583455436),(1143,463909798443147286),(1150,135252212474006),(1156,105561505751093),(1161,1139543211977179296),(1165,132506252263620),(1169,8855450585157538005104),(1171,9297848144166145523836),(1173,35738154885152),(1174,35738154885149),(1176,846776247090651269),(1177,8389378110),(1178,8389378103),(1179,51682885672982),(1180,8117436686677363105945),(1182,1103494072113733764),(1183,382838957635182617),(1184,382838957366747161),(1185,382835107532316694),(1186,8389402679),(1187,7564052382712138514580),(1188,1040432130377392215),(1192,130857387704535),(1193,60477300727830),(1194,51681207705622),(1195,51682885394454),(1196,9335061429123894853728),(1197,34088551882774),(1200,35737819324438),(1201,1112506218096951449),(1203,1098995421160833157),(1204,117112082702469),(1205,138003004956805),(1206,270245118056046617),(1207,9445872512251077689564),(1208,990909030104211609),(1209,4362469408),(1210,1153054010859307228),(1211,51682885673030),(1212,68309917077839400690581528),(1213,68311392817365298125914152),(1214,127008023134358),(1215,8389509214),(1216,60479448473622),(1217,1099002018432434381),(1218,8389509182),(1219,87971199082632),(1220,123160269398222),(1221,51681409032214),(1222,68725785501751),(1223,15033229408),(1224,132506252263560),(1225,689132662241525788),(1226,135802303979668),(1227,869296994543542434),(1228,30240126828564),(1229,120960574922900),(1230,35737819283488),(1231,9445818439364976648352),(1232,1153054010859290784),(1235,8855126288044705611828),(1236,262470492037476332793191841836),(1237,292763115857379348),(1239,1098995419684708499),(1240,9445818439365111021737),(1241,968383332164452484),(1242,9445872513898734166197),(1243,382841706145816605),(1244,968383334177349696),(1245,1108020212937572502),(1246,1139531666433941652),(1248,131955623100457),(1249,292764215905853460),(1250,876647),(1251,1139527817807241364),(1252,13758939272),(1253,105015844151461),(1254,9445872508950931939516),(1255,9445872508949925167261),(1256,117111746961555),(1257,10201473048),(1258,16107372568),(1259,9076807008793224503446),(1260,8523220013705227059332),(1261,1071983718196240553),(1263,855784546259771542),(1264,869294245496037512),(1265,9297843613625530097688),(1266,10939072536),(1267,7822144650911939199040),(1268,7895931627206777421888),(1269,1085473624411111560),(1270,725165861937872960),(1271,76473782561664169179316385),(1272,11342733465),(1273,47834460618772),(1274,1013431976714674336),(1275,6510305342),(1276,116010759012502),(1277,6308741171),(1278,126458065100884),(1279,15436775508),(1281,9445872500154973159629),(1282,46733808001044),(1283,105016045519015),(1284,127005405552775),(1286,131407076188334),(1287,8892402623948336406704),(1289,9445746390018014355616),(1290,1040440376714575934),(1291,9445818464106471497897),(1294,9445746396615620960409),(1295,869294244422164616),(1296,968374537145335958),(1297,118208439959606),(1298,1139511323186667668),(1299,1085473624411127944),(1300,9445872482559699689625),(1301,32989040254996),(1302,720660063086346385),(1303,8389361724),(1304,87971199107217),(1305,8389492796),(1306,35737819299878),(1307,720662262310830213),(1309,6510092336),(1310,32039670540121858879045636),(1311,119860593524836),(1312,1139514621721690274),(1313,32989040255012),(1314,1135007169977704471),(1315,34088551882790),(1316,4362567712),(1317,1139511323186667653),(1318,8389492828),(1319,35737819324454),(1320,76473634987712128990462130),(1321,436895898602479645),(1322,8892344059559316570269),(1323,9445868005352512553164),(1324,92919471218838),(1325,810733700538114069),(1326,114905475416096),(1327,67626139820052),(1328,50583239548948),(1329,414377898519330836),(1330,9445868005352512290988),(1331,563017030409355333),(1332,184665178586136593),(1333,4612100396326712680473),(1334,36876370028337545041420332),(1335,83015275585556),(1336,1098981675453816996),(1338,563009333223923732),(1339,869298644079460514),(1340,114362364010649),(1341,382843355278901268),(1343,1098977826827509908),(1344,382835108740366361),(1345,51681409032230),(1347,864776896871931929),(1349,53332153114694),(1350,436900846605959197),(1351,1139534415614607388),(1352,1139509673046769751),(1354,53332488675360),(1355,6715317457704702353462),(1356,30240126844950),(1357,391851654179504150),(1358,238708374114467845),(1360,68725651243059),(1361,563000534983155732),(1362,8389402686),(1363,963862685744357416),(1364,75566940623001156706558099),(1365,8523260544995784310824),(1367,382841706011574301),(1368,84122707066913),(1369,53332622934045),(1370,1108007568553975958),(1371,563017031214342189),(1372,92919471218836),(1373,292766963879641105),(1374,623995531359238162279860240532),(1375,1098996520874180756),(1376,88515048620092),(1378,68725181423645),(1379,1108003168359571608),(1381,562997787881611284),(1382,7822122132367738052740),(1383,4362510365),(1384,32989308690452),(1385,562996688168656916),(1386,68727060881502),(1387,12886466733),(1388,117657945956485),(1389,9076811512392852299974),(1390,1108009218089869510),(1391,1085491219550183581),(1392,118210789040275),(1393,74356280534697629862477956),(1395,33551491928950896100589612),(1396,68725181480989),(1397,131954281611328),(1398,6752237998240103989380),(1400,91819959591047),(1401,9002826357370088792197),(1402,8389320759),(1403,77378373722804218773110941),(1404,1153060607928934560),(1405,12886278208),(1406,9445818456958974943392),(1407,87971467567237),(1408,633901772974222057192153088024),(1409,824251651548455047),(1410,138552827412575),(1411,87971199107205),(1412,1139510222534189209),(1413,1139544859096817827),(1414,954862087519248519),(1415,247613700556247612757293187076),(1416,77380587377132908953485472),(1417,103366240837765),(1418,1080963977402048597),(1419,62871448287302216013889668),(1420,5839003703),(1421,959382182505652377),(1422,124806717800596),(1423,8781690634858913120422),(1424,968391031027835033),(1425,130306356674758),(1426,1153054011731746992),(1427,1013430327111630998),(1428,1153027620096704575),(1429,77380144655275140729553056),(1430,1966121),(1431,1040432131183132807),(1432,1153054009650970799),(1433,1080963973643952151),(1434,74357940782199410422628500),(1435,1108016912255041711),(1436,1107986125795221654),(1437,76473819180408546650243222),(1438,117659959222405),(1439,103913848496181),(1440,8389320769),(1441,7859209291242790887558),(1442,1139516821281816738),(1443,562996688168853533),(1444,9002970490149545255045),(1445,1085494518889906311),(1446,114362363740231),(1447,76171181775500138817142804),(1448,127008694296791),(1449,8389320766),(1450,68725987065885),(1451,959367338091946117),(1452,9002835366219214913669),(1453,9334876759545986842757),(1454,12080521268),(1455,16107601972),(1456,16107618358),(1457,16913399932),(1458,16107864148),(1459,8523220012051395698710),(1460,810733703222796349),(1461,63777589254200074196631684),(1462,9445818456959444811983),(1463,7859263343234412232836),(1464,35738154885168),(1465,6752265019837868179496),(1466,68723839262749),(1467,6752319063033396625460),(1468,8523265057398753271955),(1469,66498779337645340180627590),(1470,1098981675319574661),(1471,77380587377131809374748832),(1473,270246217769000985),(1474,118211258417287),(1475,815239503753126021),(1477,968373436425642131),(1478,34088551858201),(1479,1067449880321269926),(1480,1130538760830238870),(1481,6308683801),(1482,1085473624411127961),(1483,34088551653395),(1484,423386197419933718),(1485,88520819679252),(1486,53332421550112),(1487,46731391868947),(1488,45633893752854),(1489,30238717452308),(1490,5192923329040161377563760693420194),(1491,30238717452296),(1492,990910129817165981),(1493,7382769726),(1494,7382769719),(1495,959366236432547907),(1498,981897982156210240),(1499,3691388975),(1500,770107),(1501,277332120402588641210264829996),(1502,563003285440167968),(1503,16912310332),(1504,8389484636),(1505,6641377364520427208759),(1506,68725651284027),(1507,68727060865116),(1508,8187682863),(1509,1013416029299310728),(1510,6308634671),(1512,9298127387684947132540),(1513,30239858483222),(1514,262473817100029646078455365636),(1515,869298644079050780),(1516,1139516820879220884),(1517,14831853600),(1518,1139516820879220900),(1520,1085491218409136281),(1521,15033098307),(1522,77380587498735597255950484),(1523,6308765755),(1524,134702322122836),(1525,1139534415078768788),(1526,1085476375001964680),(1527,67076719501344),(1528,68723839295520),(1529,108312969494662),(1530,105565330792512),(1531,8043748802220791185540),(1532,9335137999110632939652),(1533,6510313504),(1535,127008023158934),(1536,35737349513248),(1537,968378385771700374),(1538,76170185763930494244798588),(1539,1085494518957400239),(1540,12818792542),(1542,3691421721),(1543,116011228913830),(1544,981902380337037398),(1545,14362001449),(1546,12684599388),(1547,61964717119179488180207756),(1548,118211594346631),(1549,959381083598143624),(1550,2150168177918171692144604718940204),(1551,50583642480708),(1552,1004416529646256264),(1553,959372835784401053),(1554,127008492937429),(1555,73752334192277772777603220),(1558,68725986557981),(1559,127008023117960),(1560,9076883578782177681577),(1561,1108018014988132518),(1562,9076838540037124972679),(1563,382836207043977241),(1564,563003286044188704),(1565,563003284902903825),(1566,563003286043754525),(1567,1085473625552068770),(1569,66800973678358627643179140),(1570,9445602263833278390417),(1571,8523395679381877997718),(1572,9297978721614351212598),(1573,959366236432547868),(1574,1080983771162443888),(1575,138000991436894),(1576,7933032305682778628231),(1577,118211795656837),(1578,114362967720069),(1579,127008492937366),(1580,127008492937239),(1581,114362498031751),(1582,113812742217864),(1583,116561521213572),(1584,13960265861),(1585,712759),(1586,9002970490152766840979),(1587,122060220588167),(1588,8523395679379461947524),(1589,7382687769),(1590,131957436063918),(1591,562996688168656921),(1594,9076667379610442629270),(1595,3763487110841554223108),(1596,53331683303456),(1598,9335065932723455115348),(1599,454914145603756037),(1600,563017030878896181),(1601,1153045214564835488),(1602,122607224676495),(1603,1035950524204638342),(1604,6198795139782940852264),(1605,99516540985477),(1606,1040384846075510839),(1609,9297915703655429546024),(1610,64985961599428849659052072),(1611,9076798001593969991833),(1612,1966248),(1613,8389402653),(1614,5192923328738557202039398836117673),(1615,68725651185693),(1616,68725986730013),(1617,9335137974922383736992),(1619,262472003526792244406432153644),(1620,87971199090823),(1621,6641530511650326749316),(1622,53332622811168),(1623,9002826357370625622148),(1624,959370086871089300),(1625,6198813158030546354216),(1626,15436873824),(1627,1108003720128938134),(1628,74357424264358147099312296),(1629,170161456337575601869779096912309474443270),(1630,127008023118020),(1632,69520245214845237038596230),(1633,1153045214564942029),(1634,1153054011597529264),(1635,563003285440045109),(1636,563003285842878496),(1637,1153054010859307168),(1639,391858252256043033),(1640,1139534415078768836),(1641,1040432131183288470),(1642,252559716987521837668862312452),(1643,77378373745324965554774164),(1644,548905),(1645,959366238378950809),(1646,9445872513898264404125),(1647,15436529718),(1648,123160269275341),(1649,69822218352273219801628804),(1650,53332488675357),(1651,1098999269653364869),(1652,1040449725517054102),(1653,68725181521949),(1654,9335011874132817518745),(1655,9002898420463094104198),(1656,29139004497942),(1657,436878302859436054),(1658,563003834994450485),(1659,981901280825409620),(1661,4949452701291341488487751528628356),(1662,68727060881470),(1666,6510215200),(1669,1085494515534733448),(1670,1040435979809603750),(1671,47834460635158),(1672,436884901674262557),(1673,120960574529669),(1674,103908211351584),(1675,1076486769141743812),(1676,6510092348),(1677,262463237744553761983627837444),(1678,843843),(1679,7181320242),(1680,1139540463197888669),(1681,92919001432212),(1682,1040432130578636825),(1683,981897982155882520),(1684,123709689569415),(1685,5192923329041194462796328870584482),(1686,270245118056177705),(1687,76473413523137769741950997),(1688,423386197420032007),(1689,1108007568553951367),(1690,999917328065290393),(1691,9445872506202622533789),(1692,53330676473904),(1693,80273342496881),(1694,1468229559052197894),(1695,563003285574262839),(1696,436899197473169440),(1698,139102651064525),(1699,1139528917520195737),(1700,53332622934041),(1701,1008926177124515936),(1702,9076766473646994022553),(1703,1153060609002946765),(1705,9335065933273747693721),(1706,53332622835737),(1707,9335061429123893952540),(1708,563003286044024861),(1709,122060220588179),(1710,75318694191124),(1711,53332622876701),(1712,869295345141883030),(1713,5839003673),(1714,184665178586120209),(1715,9335065929424987136153),(1716,1098994319703179412),(1717,65894242622850078675615876),(1718,53332488675353),(1720,454892702778335252),(1721,815248301188522150),(1722,9445746381771072995481),(1723,9445818456955887550617),(1724,68726859505751),(1725,563003285574426644),(1726,959372835650085017),(1727,12080021545),(1728,792728653515522181),(1729,53332153114679),(1730,96768366002309),(1731,7822122094977765023765),(1732,954848886466486293),(1733,9445746396615688069273),(1734,76473450434684854616735897),(1735,508960089911697440),(1736,77380587593326032837787810),(1737,761196308224721044),(1739,120960574496901),(1740,990909029970133125),(1741,1022421581635739802),(1743,5839142937),(1744,1139534415213011077),(1746,32040297760945562395926534),(1747,135802303979653),(1748,9076766458802244731033),(1749,463904850171043881),(1750,309521885859214903958502326316),(1751,13745371881480),(1752,382835107062530056),(1755,8301994206003068993669),(1756,1013427027099984005),(1757,959354691828908165),(1758,9445746396615688069265),(1759,4362469401),(1760,423386197419933721),(1761,436896997308817433),(1764,720662262310944901),(1766,999917327058518166),(1767,959354691829022867),(1768,968391028141875336),(1769,968374535937269896),(1770,51681207705638),(1771,91815529660471),(1772,3505174142069145731110),(1774,391851654649405465),(1775,815244452427931781),(1776,9335065917328211706009),(1778,114362498097297),(1782,292763115857453076),(1783,68726725238869),(1785,135802303979684),(1786,14610321264214611951655),(1787,954871983392366728),(1788,959372834039341206),(1791,68725584339012),(1792,67077122302031),(1793,277331515939669825596911108140),(1794,382838957232390169),(1795,131951194325124),(1796,14026547232),(1798,108307734503444),(1799,9445746397716004733073),(1800,262474118076930293647676858374),(1801,1819512527936544812),(1802,1139543211976663193),(1803,563017029469773901),(1804,91813382119446),(1805,77380144857966263972266129),(1806,2251609936497483573855380341899308),(1807,6235720159176139391109),(1809,53332152950839),(1810,959350843336884357),(1812,9334903781686459678748),(1813,119688268305299409180672066),(1814,119989023840511190087385094),(1818,135252682399907),(1819,869283249036984348),(1820,9482765963555997745204),(1821,108864805871769),(1822,72846082535909922618753184),(1823,981897982156111924),(1824,9445818460258180661423),(1825,9445872482560035324064),(1826,981897982156128310),(1827,1135026966690889852),(1828,1035947774888738918),(1829,1153054009718079599),(1830,1153054010858930287),(1831,138554371514540),(1832,8892344059559182409885),(1833,391858251249393671),(1834,123615875171906914477318165),(1835,981897982156013608),(1836,6715425574331791884309),(1837,14905446628856040955950),(1838,1085491218543354009),(1840,8855247886883912065045),(1841,810731502521982997),(1842,12885827648),(1843,80273342496809),(1844,557131355101487052448212418584),(1845,132504104542371),(1846,9335047910077265846336),(1848,6678405983748827086872),(1850,77380587377136757714043042),(1852,869299743725289634),(1853,1040432131384615062),(1854,1040440377856041110),(1855,10847144917140509089798),(1856,32040113311524172215820309),(1857,59848580340443732211957862),(1858,1040435979809603753),(1859,869295345544487036),(1860,9335065917328211648672),(1862,15089819494548301324294),(1864,7822243731756700311687),(1865,490925348289396781),(1866,1157557610485874752),(1867,67074571862063),(1868,1153054011261837488),(1870,722987208043732520057752944644),(1871,77378373722800370482413725),(1872,77378373722800370482389145),(1873,8264843990133075779605),(1875,1080990916444233878),(1876,9076897063191639670932),(1877,69521130771166710578872454),(1878,132502493905041),(1879,9076883578784056729766),(1880,1085463728806461576),(1881,9335137992517052792977),(1884,1040448073497747591),(1885,9297920205609078169724),(1886,6678505071188846551193),(1887,77379554481081215631360206),(1889,869296994006646920),(1890,7822356348138817650820),(1891,10939998248),(1892,9002857884217687482516),(1894,626470506403660189539518193826),(1896,19948751938817560292696068),(1897,3136315801445440061445),(1898,423386199433338905),(1899,77379554359464781218594973),(1900,824258248550875200),(1901,9445818456957498237081),(1902,6198808653876867432469),(1903,9335065932723052249140),(1904,1035945575193837702),(1905,722987208486467894123423760388),(1906,8486322021958314688646),(1907,2535563671855448907461402672087084),(1909,9445818456959310471328),(1910,1153054011597365424),(1911,68010231796101449700802584),(1913,77380144799406273536245936),(1914,5756068766866458976280),(1915,11812544675),(1916,20605184107795874617124120365495451668),(1917,307041168638461097597651427356),(1918,139100368904339),(1924,436871705521192977),(1925,15944596504596),(1926,47830702170132),(1927,5192905994554511962466671706652840),(1928,132506654990502),(1929,139102516584605),(1930,9445872500152221368477),(1932,10200883224),(1933,11275534360),(1934,819738700904308760),(1937,12080971828),(1938,15033172009),(1939,15033761888),(1941,131952670900252),(1943,1376419),(1945,16107962464),(1946,8523265059048020844697),(1947,131953476304948),(1948,53332153114653),(1949,3911146644473165553689),(1950,121502545199136),(1952,11342733336),(1953,12885426217),(1959,123709689569413),(1960,6715317451105015078933),(1963,92368775725188),(1964,1884328),(1965,2150187987981446889191299258703897),(1966,16107503719),(1971,7382745153),(1972,463924093772275777),(1975,15436513332),(1976,12214255657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca4136807902a9 0x2d1411b89df06be 0xdd638283f70802 0xefe367818711c9) (w 0xfec22bc7bd0e0d 0x1adc11f8d0d07ee 0x139e31388f8893b 0xc1df453991ee)) (q (w 0x18c443445438a72 0xc47b8543093a 0x1ba42c889b5077e 0xefe0fa825b0e32) (w 0x58e37f812502c5 0x58c24ec62d11f1 0x1fbc43480e700da 0x26d444188110f96))) (q (q (w 0x7d41ba81f70382 0xefc38283b704b6 0x2a4437485910e32 0x16444da83bf06ea) (w 0x7d412d87190dd2 0x1c644da8a9082c7 0x1274434437583ea 0x58c36b833b06ea)) (q (w 0x58e12d86e90b22 0xcee03880030f35 0x6c0088017107e 0x58e12d816306eb) (w 0x2c441dfcc1310d1 0x96c41f8719093b 0x36344e0454382c6 0x20ec5888a9110ce)))) (q (q (q (w 0x58c2a1800300e2 0x1c643748591136a 0x20fc04f883a82c7 0x10341528e790cc2) (w 0x127204fc3b91452 0x58c0f78003107e 0x3d62152c71904b6 0x239441d82591622)) (q (w 0x7bc66e809f054a 0x26d412d81631a42 0x1c6423c86e90b22 0x58e5888b7e813f) (w 0x61e0388719030e 0x6a212dc0711075 0x167438c86130db6 0x265c20542a58d9e))) (q (q (w 0x20e43ff8c74893b 0x150e19083b30c26 0x32c2a1863110cd 0x7bc38c8bd90ee2) (w 0x1c4474825b030e 0x61c12c89fc830f 0x1dc20c3c07111d2 0x16742f688e51ab6)) (q (w 0x3a1c0b18f150ff2 0x58e0c387190dda 0x9f41268bff06e5 0x1b640a78c7506c6) (w 0x61c1df8329002a 0x15b636783728a87 0x2faa2dfc4410a8d 0x18762848da10236))))) (q (q (q (q (w 0xdcc2ce8403077e 0x58c0c385430ada 0x215413184868807 0x18742ce83b903de) (w 0x6c41f883b0c8a 0x58c20185438e32 0x19e20b1c09f030e 0xa9408a44038bae)) (q (w 0x61c47b8163107e 0x184c42a8c9c822b 0x1c643768e870766 0xfdc42a801c854b) (w 0x53c6ad83610bae 0x3b5c588861d0652 0x1b6432282a50a86 0x61c04f8719022a))) (q (q (w 0x19dc5b2411582c6 0x27c38c885519ee 0x20c23e42a59076 0x1374220845f18ce) (w 0x2d922a1c5d71ab6 0x150c63e87071d9a 0xa9641d8719054a 0x5440a78d850f35)) (q (w 0x10045a2823713be 0x20ec58882a507ee 0x53c63a42a58e32 0x150e19088390ee2) (w 0x58c08a82a511c9 0x1b642a14115830e 0x36c1ef818a82c7 0xca4288814f06c2)))) (q (q (q (w 0x197c38341878db2 0x152c2a685ed0842 0x3b3424242a58a9e 0x1b6404f82a48a87) (w 0x1c0a152c7191622 0xa9436186b50a86 0x334c1b08c7507ee 0x61c58886d90c02)) (q (w 0xa9604f87191dae 0x150e1fb89df1689 0x1b2c2a189ef0a95 0x1b6415286c50d6e) (w 0x1272152c7191622 0x265a1aac32706aa 0x2e3a24ec40b06f6 0x127473c83fb06b2))) (q (q (w 0x3b5c0c48b110e06 0x15b638c8355013e 0x108410f802f0561 0x17b437c802f8a8e) (w 0x39e41ac84570d86 0x15b437589970816 0x54438c8b110db2 0x1c1c2f6802e8563)) (q (w 0x39e41fd83590f7a 0xac435886b5093a 0x62458886d906aa 0x27c38c8ed7030e) (w 0x1172017c2a502a2 0x107c21085470bde 0x2d141dd82371b0a 0xa940a8802f0802)))))) (q (q (q (q (q (w 0x2c440b1811f030e 0x145404f87191dae 0x592017c6d9022a 0x3bdc18287bb0392) (w 0x209c51180ef024a 0x6c00880171db2 0xd2c1f386ed005e 0x10041a4402f822a)) (q (w 0x3732152c3fb132e 0x150c36286b713de 0x2c440a88601047a 0x130c34e42b18e32) (w 0x17b42f98d270a92 0xa9476687070b42 0x58c08f81870312 0x39a40c881150a2a))) (q (q (w 0x1c64588809f0dda 0x8fc178802f0fbe 0xa942058d8506b2 0x1fac38c8b110312) (w 0x47c0c387df0562 0x64408a851502c6 0x27c376802f1cd2 0x2d1411b8d8485e3)) (q (w 0x2c440c482a505e2 0x1f7c15887eb0e32 0x14540b1811f030e 0xbc7348191022a) (w 0x2e92017c09f0dda 0x1c6431788ff09e6 0xc47b8003107e 0x150a0b1c02f022a)))) (q (q (q (w 0x704074816314de 0x1fbc76b8b111022 0xc38c802f107e 0xc1df802f822a) (w 0x175c2df4115822a 0x61e200870682c7 0x319c6ad8c610845 0x1b6426e844102c6)) (q (w 0xf7433542a58bae 0xbc62eb8c828563 0x246a1a4c06d1b5d 0x4c626841f17ee) (w 0x81a1aac019003a 0x24540c3c659030e 0x18c41aa85a115f2 0x32621ddc7190c66))) (q (q (w 0x395c2d08af9030e 0x1c6479782a50776 0xbe08a802f013e 0x5dc583801d0241) (w 0x4560fa814d05e2 0xc12d8d8d16c9 0x27c7218115077e 0xbc0fa871915f2)) (q (w 0x48208ac5a50b3a 0x2c4474489870022 0x169408a808b1572 0xbc0fa87190b3a) (w 0x48636c8d4c822b 0x334467b80031822 0x4c20f84210846 0x4541318487003a))))) (q (q (q (q (w 0x27c38c889515f2 0x33da017c02f03ea 0x188a04fcc110006 0x45636a85470d8e) (w 0x2820c3c6c70a8d 0x1abc4b740a18bae 0x115e357858284b7 0x2be424383bb1cad)) (q (w 0x7d438c80bd05e2 0x121c20f8bf71c76 0x2be40098019003a 0x1c640fa82f1017a) (w 0x12760a9897c8777 0x18a422e84f31899 0x12744068719017a 0x107c23e802f0776))) (q (q (w 0x150e38c80bd17ee 0x175c2b6c05708c9 0x150c2c1cd290032 0x150e38c80bd17ee) (w 0x5c24381530a9d 0x150c2c184228b7f 0xeec01785bf17ee 0x27222a1c719017a)) (q (w 0x2e422c1c44900a6 0x26ec38045bf8d72 0x2c8a12dc5bf04b6 0x1c642d0825b1a8a) (w 0x96e2c1844909d2 0x8245f28c0d106d 0x96c23b87eb0f66 0x351457c81ef023a)))) (q (q (q (w 0xbc38c85430b42 0x74009811d8776 0xbc45cd854e84b7 0x1c6405e825a8a87) (w 0x160e006815284b7 0x15942ed45ef823a 0x107a2b2c5490a9a 0x2e0a2f9c151029e)) (q (w 0x8c0b2461d8736 0x131c055402382d2 0x5ac0228bd48157 0x302263cc7f02ca) (w 0xe64696465f83ee 0x1140138a3c8cd7 0x5940b585210a36 0xca40a780da8ce3))) (q (q (w 0x2f4c1f846778a22 0xc6c0238d1a8cf7 0xd3c1a9802302d2 0x151a33dcb970cf6) (w 0x151a344c6bf0d96 0x2262346c4210846 0x3462347c89b0006 0xc9c61f4695871e)) (q (w 0x1ad665c84110d33 0x2aea35bc0cb02a9 0x1fc67146bf83ba 0x210411f826b1606) (w 0xc03888e68db7 0x1bae53b8ec88dcb 0x111c105820f0c3d 0xaba37cc83f0daa))))))) (q (q (q (q (q (q (w 0x2c7a157c88300e2 0x212a37ec20f0416 0x3bdc41146ff8df2 0xf8e1f18e348e03) (w 0x6c3ce83d51309 0x1be2391c0170022 0x1994391885b0676 0x212c00b80110036)) (q (w 0x1bf622386fc8e47 0x20fc19d8af510b5 0x4400d80170dfa 0x186c36b87b31096) (w 0x82c00b80110036 0x82e391884b041e 0x1f7c105862d1d8d 0x83e2d189f48417))) (q (q (w 0x146a19dc0e51c59 0x396072861b8a06 0x14d237ec62d13c9 0x1c8e41383b30da2) (w 0xf123b3c59f0a59 0x9fc29a8345022e 0x209c1458209041a 0x8241068cda8517)) (q (w 0xf163238a4c841b 0x35923b8c71f0bf1 0xf6c5c6477b83ba 0x1e9e2cf8ba88efb) (w 0x1eae07180ed0e61 0x103620689cb0825 0x28fa3d7c6d30a55 0x175c69947c38c5e)))) (q (q (q (w 0x1ffe2ea8d328ff3 0x202e38d84f91b79 0x1ec241cc10f0a61 0x32c2420c1450292) (w 0xaac25f48518222 0x1dca439c27d0542 0xbd41d24773807e 0x31d4193828e85eb)) (q (w 0x16a42cb80129177 0x1b542268ada9187 0x24be3698c6491b3 0x24ee14e829707e5) (w 0x8fc76183271d09 0x63e2b1818e9297 0x24ba4a6c1310691 0x1434298492f8a1a))) (q (q (w 0x25762ea82ec929f 0x20e24afc4471235 0x42c3b348398866 0x25962cf85f68ecf) (w 0xce20b0c6d302c1 0x10824b7c2950526 0x2dba4d1c03b019e 0x32a40be852f006a)) (q (w 0xd60f4859f0ece 0x245a4d2c62d123d 0x122c2f549ad8c62 0x197477649bb8afa) (w 0x26fe0a3854c8cbb 0x27065fb84410025 0x157c25e849b1c7d 0x16144c9852e93bb))))) (q (q (q (q (w 0xae24efc5150ae2 0x2b215cc4790b46 0x3bac71f40ad85a6 0xb4e05e8afd1dbe) (w 0x1efa4f2c1c3174d 0x7d40fb87e3129a 0x2c94332897e929b 0x27d617d822693df)) (q (w 0x27f634b82f70cfd 0x103a2b5c4530ad5 0xc6c04c43a5874a 0x103e34c840a8133) (w 0x1efa34cc9fd0d41 0x170449949fd83be 0x2bdc17a82fe9403 0x26140db897e85eb))) (q (q (w 0x2d442178e3e836f 0x3dbc28488d912be 0x152c2b386cc85ff 0x5a2067c0cb019e) (w 0x2243f187bf03be 0x49461780630116 0x17a2505c50912fa 0x133427b87bf03a2)) (q (w 0x3c8c61285b71416 0x2d7a505cb5f1ede 0xbfe505888505fe 0x2d7a056c4c90159) (w 0x1b6464b44c989be 0x7660ec85ea9417 0x13345af84f70f7e 0x38fc2cc88050ae2)))) (q (q (q (w 0x132476f88850936 0x22142b88a5c8993 0x17ac0e687e28bd7 0x282c44145eb910a) (w 0x27742b884cd0c6a 0x251444849dd910a 0x277443c88851423 0x126c2d785610bd6)) (q (w 0x13cc5af44c98992 0x137471f44c98992 0x126e264849b0b1e 0x22142b884cd0c69) (w 0x132417f88830936 0x132636a80f68937 0x158628c86051499 0xd3c57386ab0925))) (q (q (w 0x17ae36f83d1107a 0xabc5af895f1edd 0x2a342e284c68c6b 0xb5c41888850afe) (w 0xdf4443888b07e6 0x75417f888114b6 0x1b5461883ad100a 0x2d7c7b784471e46)) (q (w 0x1792263c827055e 0x2214266857f0b92 0x1f8c72e808b08ca 0x209c1d68805098e) (w 0x1b5461882ff1102 0xabc5af84471e46 0x74468244c79ede 0x133427b87bf110f)))))) (q (q (q (q (q (w 0x39740458465110a 0xabc2238f2316be 0x1a1c38249dd9ede 0x78468246878e12) (w 0x2fea50cc9dd0fc6 0x2a0c43c4a1b83c2 0x187c46f82291447 0x8a411f8a2291bf)) (q (w 0x1b0434385d89447 0x178c46f86b31446 0x2d7c50c8a1b0ae2 0x131c22386d51e46) (w 0x3dbc15789dd0fc6 0x18d442a81988bc7 0x178c4428e3909e6 0x2d7c17f8b5d098e))) (q (q (w 0x131e1578f6f088e 0x2e9434f878510f1 0x1b546188827168a 0xc1c41888850e2e) (w 0x2d7c79184c710f6 0x3dbc157844705fe 0x13dc4fe8e088bc7 0x22144ee87e30bc6)) (q (w 0x131c43d83071062 0x111c79182ff16be 0x3d9a263cf6f055e 0xac3ba45e38b92) (w 0x18d62e48d548057 0x2e4a3c2cbf308c5 0x11d467048df8b92 0x27f65dc8ae693bb)))) (q (q (q (w 0x9aa0edc1db0e21 0x33a24fac26d13ea 0x53c1b14a1988a6 0x35b250dc6d90652) (w 0x1c6c70d4a238afa 0x43c5a44a398616 0x29762cd8e3e947b 0x15ba539c5c91a91)) (q (w 0x2972187c52b061e 0xb4433e4a5d8b1e 0x10cc2f98bfe8cfb 0x3c08382b894fb) (w 0x111c62f4a8383d2 0x111c3c24a858116 0x5143cd47858d0a 0xa8c1624a898292))) (q (q (w 0x54a151c26506e2 0x944cc42c58a22 0x1caa1b8ca9d01d6 0x2302093c127025a) (w 0x21da548c8e100e2 0x30e2549c9290c66 0x30d20e3c5d1038e 0x294254ec6d708a6)) (q (w 0x5245974a518a1e 0x2ab60a88b2e953f 0x40608081131c0d 0x44e3f680030fdd) (w 0x2aee433800310d1 0x15723e6c1cf0f99 0x1e922aec5010af2 0xaec34184b90aaa))))) (q (q (q (q (w 0x2efc1f687110e1e 0x1b7c64084950dda 0x11722aac38f145e 0x166c72b468389ba) (w 0xc9c4e54ac38b1e 0x334c1ae826d1397 0x118a36dc6db0116 0x1b6a564c421083e)) (q (w 0x11c54d46db847e 0x135473f4a9b8092 0x7dc050443f887e 0x4dc4778ddc8143) (w 0xfb414b86f489ab 0xb044bf48ef8726 0xb3c0554adb9266 0xa267ae82888157))) (q (q (w 0x2562167c6d11615 0x1b441e149598b3a 0x2b9673584168787 0x26ba420c14d1081) (w 0x8244d149af8da6 0x2bbe2cd8cc29347 0x184a57bc71b1db5 0x143c3ff42cf859e)) (q (w 0x1ffe28889be8c27 0xae20d4c7170351 0x14421f42b9801e 0x26fe31c8bba887f) (w 0xd52581c7171a55 0x1c5c5d24355890e 0x2c7e31389169617 0x265c6b94b49923e)))) (q (q (q (w 0x8fc25483df1cf2 0x38342314b6f95ca 0x2dfe06e8e0700ba 0x2d8c5af8b4707d5) (w 0x261c0be8b7f020e 0x13fc001808b02f6 0xf41394b4783ea 0x7d40bd812502fa)) (q (w 0x9cc5768b1484e7 0x2d1c0fa841702f6 0x2c560a28b1484e7 0x5dc07d8ac51e55) (w 0x1dc7038b151526 0x3cdc0fa82730102 0x381a139c003168e 0x2ae44c384851d72))) (q (q (w 0x9cc6458c990116 0x2d82139c51503ea 0x2d8c2428b6f15ea 0x36147034b158006) (w 0x3a9c76b80cb07fa 0x19045b0823f0dae 0x12145af860b0bba 0x105c06e825113aa)) (q (w 0x59c4468d0e87fb 0x27cc27f851b0922 0x14541fe811e8c83 0x228a08fcb1504e6) (w 0xff631e863b1786 0x24dc00084b50ee9 0x2d82320cd0f0c82 0x2c541fe80050e7a)))))))) (q (q (q (q (q (q (q (w 0x9cc4ea84ff04a2 0x39541008cf487fb 0x18a431784ff0fc6 0x6cc0b442019cc2) (w 0x31dc028804906a6 0x4dc76a8ccf096a 0x13fc10080ed01c6 0x2242028ce610c52)) (q (w 0x396402887fd01de 0x9cc001800507fa 0x18bc7314051962a 0xfe40d341b39cc2) (w 0x35468681ef1dae 0x8fc1f58e0701a6 0x121456585dd13b2 0x146c2b8841716c6))) (q (q (w 0x2c5408f80510366 0x47e27f800304e6 0x13c44a5821f1cf1 0x14408f8083090a) (w 0x3262028cc99082e 0x112c242411f9572 0x27cc703842708c6 0x47c06e80fb020e)) (q (w 0x2ae2083cc990116 0xfac64c8acb01ba 0x41e001810716c6 0x10e429f81251a45) (w 0x37428c842708c6 0x22c27f8acb0b12 0x7a41f5411f9932 0x69c08f8b62834f)))) (q (q (q (w 0x2d8a083c003020e 0x4d4320411f8006 0x27cc24886070336 0x190c5df83390666) (w 0x27541c780ef14d6 0x47c00182051092 0x2d820cdc051020e 0x121409281371cf6)) (q (w 0x369427a87d2834f 0x18c02481dd08c2 0x12442bc816702ca 0x13fc4f9851b084e) (w 0x12143058849023e 0x343c49b84b50872 0x27540cd8b5f034e 0x47e0288c99020e))) (q (q (w 0x14642b8871f1c1d 0x22427a8461084e 0x16dc31787d70367 0x8040d987ce8403) (w 0x1240b481c103ba 0x47c07680e318ee 0x24dc21c85b7096a 0x2d7c30581a71a1e)) (q (w 0x13fc42489d5090a 0x14464c81070006 0x39e474240518336 0x66e1838266823f) (w 0x69e38d81f51995 0x146428d8bc10055 0x31c3ba89f28057 0x1e8c02740018002))))) (q (q (q (q (w 0x37bc3d08c1e818f 0x13fc23585790c86 0x69c2af89a08367 0x18e47ad420183ea) (w 0x9ce1e8883d09aa 0x1f9a1fcc3930cf5 0x4fc4bf43fd9682 0x11ae63188a8827f)) (q (w 0x18fa09fc4ff027d 0x2c943328af718d6 0x14438d8f59060e 0x59c213846c89ab) (w 0x11b6687843913e6 0x11840ee80890fd1 0x13c621c8f590a26 0x3a3463b89c508e5))) (q (q (w 0x161c0e581690092 0x13c421385190af2 0x12d423680ed01c6 0x13fc68789370832) (w 0x135410a805109e6 0x38e09880031692 0x37bc0d98605183d 0x4943a341b38af2)) (q (w 0x10e42138d0f13e6 0x18fc20cce5d17c2 0x38e7ac805101c6 0x13a20cc41900a1) (w 0x6cc3fb860b0ba2 0x120434087f30fba 0xc3fe805101c6 0xaa20cc41909fe)))) (q (q (q (w 0x1744063402b8ac2 0x1b7c2408e17018f 0x1a0427f846d8366 0x12d6071860b00a2) (w 0x135648b863110ed 0x10660018419096a 0x2c9425ac66518d5 0x1c6c289c30709e3)) (q (w 0x135229fc41900a2 0x13fc001853f08da 0x38c30580510d02 0x32041c1831e88db) (w 0xdba18fc6df1466 0x195414b829b1c0a 0x1ab4000831f0de2 0x1d6c3bf81950f3e))) (q (q (w 0x22d448882731c56 0x120436f8e170056 0x31a000c4ff0366 0x13fc0d984810fba) (w 0x38c30580510d02 0x6566b188be818f 0x11b420c8003018e 0x245c4668000818f)) (q (w 0x1a04001846d018e 0x1064071860b00a2 0x14627184ca8003 0x1bda063c0131c0d) (w 0x4843d940e38afa 0x28fa090c4210846 0x23a2139c4ef09c6 0xc7e47b82978006)))))) (q (q (q (q (q (w 0xd7a1b7c6490c11 0x4458446d9cf2 0xe6c4b644cb915e 0x51c0a588328a7f) (w 0xdac1b4834e8ac3 0xdae086833e86d3 0xbe2238c10308e1 0x1c447542f989f2)) (q (w 0x3acc24244f98006 0x23e22eec5a503da 0x100c72444f989f2 0x181e4e784848c0b) (w 0xee445b81cf1491 0x17743e8860706fa 0x13e42d280bd0c0a 0x181e0e789728c0b))) (q (q (w 0x22dc38a891d05d6 0x17743e886050e32 0x11cc2ba84d88bbb 0x12bc4bf448d891a) (w 0x4440be44af8962 0x170461c4087810e 0x5943a0800a89b3 0x7340b48a9b0046)) (q (w 0x2e2be85850b86 0xda414e864b0739 0x219a1cec6f70de6 0x662302c87700e2) (w 0x11a2304c45d093e 0x167c68946419426 0x19560ef87d88c97 0x2402378cb6f1691)))) (q (q (q (w 0x1d2c132471f9ac6 0x22a41e78e190442 0x24040a684d5117e 0x7d40e081250002) (w 0x360239ec10d02fa 0x9c2c647418106 0x4d40b58a8b04f2 0x35044f981650256)) (q (w 0x4d62e085e70af6 0x24342e089251d01 0x249409a82798002 0x117209ac001121a) (w 0x109c545843909ee 0x4d40ef87d913e6 0x9e613c8001121a 0x9e438e8e9f1525))) (q (q (w 0x207c2e08ed51152 0x7040f081d7117e 0x4486885b026a 0x442c890c826b) (w 0x3da4486427989aa 0x9e613c891f0002 0x375448f861112ed 0x9e445483d10eae)) (q (w 0x9e6000890d0b82 0x207a2c6c3070821 0x135442d8ea11abe 0x1ff413c88bf08d6) (w 0x448685c1026a 0x479c890c84f3 0x8f4522446b903e 0x3ec75d87a904da))))) (q (q (q (q (w 0x24dc0928e1f1b26 0x1354183846b03ce 0x170413c87210e3a 0x4d43fe8001121a) (w 0x9e61e3872c826b 0x1b821e3c081124d 0x11ae4548b59028a 0x342c764837d1259)) (q (w 0x11ac45f8b490116 0x207c5b1813517d2 0x60c0458bca8c23 0x348c09a88f30c22) (w 0x28f43658af28c23 0x1c862238de48dc3 0x1d1e0a581470f51 0x1d2e285858f12e1))) (q (q (w 0x1d5e2cd81111335 0x216c01a861109a9 0xcf448081110da6 0x23645a4475b921a) (w 0x240428486111202 0x1d6c2cf84d50c22 0x24343a587571c8e 0x1e441e346118222)) (q (w 0xf1e08881791a46 0x1b4c088846b09a9 0x10cc3a3446b878e 0x388c480475b9642) (w 0x60c45f83c70eb6 0x11ac30885e109aa 0x28f40198d68878f 0x2b8a235c6d30222)))) (q (q (q (w 0x1846190810d01fa 0x3f43d484490c41 0x4d4480808b021a 0x7f23adc3c711e6) (w 0x25c2008ebd0172 0x9bc19f84470476 0x1cf41108ee51bbe 0x5f40a6814b0e8e)) (q (w 0x216c045875b1a46 0xf1c47981351202 0xf1e0a587688173 0x255239ec3211441) (w 0x2e426a474787b6 0x1d6e0e08bfa8173 0x8fc18647699946 0x1dd6085817c861b))) (q (q (w 0x28c23cfc5c115b5 0x112c62d47a183e2 0x261c02e8e068fa3 0x3e23e9c17b15fe) (w 0x10d429647d98392 0x1fa60418466886b 0x2fea446c08318a9 0x24ec519492783a6)) (q (w 0x6ec0258d3c9277 0x1e0c3a687790302 0x1c2c5f7863508e6 0xf5c09885c1088a) (w 0x222c43e86df0c16 0x22442c285810aea 0x1b7c388815d04b2 0x57412c88910b82))))))) (q (q (q (q (q (q (w 0x12e0e685c10bce 0x223c38d894d1341 0x34941cf888510ba 0x110c4ed8f228303) (w 0x223c0c08a5d0ce6 0x2d7444280011102 0x111c4ed404b8096 0x5442298e7c8303)) (q (w 0xc1c50d8d85106e 0x131c44841bb847e 0xf54229c985073f 0x6ec43d81810cca) (w 0x12e025888316be 0x3c8a0c0c0f90f05 0x175c69a404b8096 0x16dc1ea89328377))) (q (q (w 0xf4e1e9872e8e9b 0x21ea397c0fb106d 0x1fc448830d1682 0x5345bb8883055e) (w 0x35fc42e804b0fc6 0x1f8c6bf885d0db6 0x12e7b788270096 0xabc4488b411105)) (q (w 0x8c21d46db85fe 0x342198ee08877 0x179424786f28ef3 0x111421d448f8b02) (w 0x170c0e6870b0262 0x1bce38e8e9e8877 0x2842413c1310a81 0x22140258879098e)))) (q (q (q (w 0x221625685e4906f 0x21e41cf8b691255 0x7a40e0887b0096 0x24ac43c439f906e) (w 0x20140e28b690096 0xabc38a82d2900b 0x153c71f42d3906e 0x201441b85a30b26)) (q (w 0x26fa447c2d31122 0xd4c2e682bf0bd6 0x1bdc1c183931316 0x12ac4478125130a) (w 0x15c42d185931c7e 0xf44340883710fa 0x201436f804b10f2 0xbfc44082d31122))) (q (q (w 0x5d46e4872e8bd7 0x22c2fb85450892 0x20dc2f584f31cba 0x17ae1698891100a) (w 0x21e4279865712c9 0x220c00088810096 0x224440288370bd6 0x3c8c43d839f05a6)) (q (w 0xe7e36d887a85a7 0x1b54223818712a1 0x19943168889030f 0x131c44889850e9a) (w 0xe7c44080011106 0x21ec41b887907a2 0xfe21cfc85d0096 0x5fe0bf812f0396))))) (q (q (q (q (w 0x19b452686e31dcd 0x261432388ef0cde 0x7743df43f98dbe 0x21e416b8309133a) (w 0xe7c16987e30096 0xfe434d439f90f6 0xe7c26384f31122 0x21f444582ff1102)) (q (w 0x21e41e88889106e 0x37721cfc87b0096 0x4dc4488985114a 0x12c43c8883055e) (w 0xe7c3328452855f 0x21e444483d1055e 0xb4c3f1804b10f6 0x161c2bc87a4855f))) (q (q (w 0xd4a13bc277178a 0x9dc4df82bf18b2 0x23bc3a689330972 0x220c17f8881130a) (w 0x131c44886df051a 0x21e443e888b07a2 0x1f8c025887b0d02 0x9de157860b05a6)) (q (w 0x21e426389351121 0x1c6c4ba85b70096 0x2932146c83704ee 0xf6c4c286650ed6) (w 0x9dc38d84c71122 0x15c40258879106e 0x1f52025c28d0936 0x12c5af42778cca)))) (q (q (q (w 0x207407487fa8097 0xabe2e48d5e851b 0x226c49a85b7034d 0xb4e0fa883f1c7a) (w 0x3a2417fc3b5187d 0x7d436883b31bc2 0xe7c16980b8873f 0xb4e41f822d11fe)) (q (w 0xc1c1d986d105fd 0x23d43ad841285ff 0x1c5c1d982ff073e 0x1c5c4128571107e) (w 0x2a3447243b58766 0x7042e483b50306 0x23d451484131022 0xecc38b839f05fe))) (q (q (w 0xf24552439f907e 0x2e41f389e9076b 0xfe64d8899f073e 0xf9c0e08c2d13d1) (w 0x2e41fc83b11022 0xc1c5324453873e 0x114c20882d1075e 0xe7c41f83f914ee)) (q (w 0x3cd427342d1860e 0xed420443f98746 0xfe4157881103ce 0x2394183808b13c2) (w 0x23d41cf80b90306 0xabe47b82d10e36 0x1b7c47280e311e9 0x17a414a8e1c81c7)))))) (q (q (q (q (q (w 0x2f344fb8bb9195a 0x74c1f88a490bc6 0x2c0c38142d187aa 0x636079818c873f) (w 0x23e21daca770095 0x2d1447b86271c82 0x267c41f83a7187e 0x19cc47c43a7877e)) (q (w 0x30421fcc6270d3e 0x12a229c5910b42 0x297c37b449b8766 0x3012263c58901d2) (w 0x1b4c53b86eb135e 0x11644a744e790b6 0x20c2ec87a91686 0x139c685823b0cea))) (q (q (w 0x2d245b183071412 0x1166038885b0da6 0x4ca273c57114e5 0x1fe400c41298252) (w 0x15f45eb45798c26 0x15fc4794587901e 0x161e2c385850bc7 0x24aa2f5c7151405)) (q (w 0x49409787f31562 0xf3c1a78a2b01ba 0x1c414b4613862a 0x184e1c78612852f) (w 0x118a32bc1e107e5 0x20c336c44714fa 0x1b8e50c8e068db7 0x286221ac59b0869)))) (q (q (q (w 0x5bc370472f8296 0xc7404c46e18da6 0x1d361908cda8133 0x13e2e08481009d) (w 0x1d6e480813511e5 0x1dae1d982ff0825 0x248a3dfcc6311fd 0xbc42fc85ff0baa)) (q (w 0x1f5653385208bf3 0x2a5212ec32f04b9 0x8c2197c3b10b0e 0x6f4626423187b2) (w 0x23c20dec0bd05e2 0x23c21ecc0710006 0x3740778d2f137a 0xaf615e827a8b0f))) (q (q (w 0xd441a7836914a6 0x15242a3812509fa 0xda415e47e3862a 0xa2215ec351069e) (w 0x24a21a8cbff1b26 0x1dbc64c4369928a 0x51c0a586531c0e 0x9ec2e486e68edf)) (q (w 0x16dc55947f98462 0x248436a84470fc6 0x38044d447e38afe 0x10a448a48058462) (w 0xe143f1891d100a 0x148435285010532 0x15fc52989991456 0xc5446e892101e6))))) (q (q (q (q (w 0xe161ec88ff0dda 0x10a649083150ff1 0x1b9c43a878704f5 0x31a470385b705ca) (w 0x10a448e868512fa 0x105c15e81251b92 0x1fec47f83151242 0x1dc703427b903a)) (q (w 0x256a0bacdc902ea 0xb9609282bd87b6 0x1a1448e83db1b55 0x5d66c9817510ea) (w 0x3744cc827b1455 0x23fc37682e502ea 0x1fec1c2881d07b2 0xf9c1c2881d03ce))) (q (q (w 0x79470341758ff6 0x7960a581470ca6 0x79413dcbff0909 0x23fc0ba88f10d9e) (w 0x30341b487fb07b2 0x194c3b7835082eb 0xa22172c18d11e2 0xb9440e87d30116)) (q (w 0xeec22384491252 0x24a21a8c90b03ea 0xd443df436995ea 0x79622b81e486a3) (w 0x24a457a88ff164e 0x1efa1c2c58f1aa6 0x20721c2c3850baa 0x51c1728e0715fe)))) (q (q (q (w 0xeec59389290296 0xe14478841911fe 0x3182172c7fb03ea 0x381c541801309ba) (w 0x32621c2c14b028e 0x153c62684e9012e 0x24a40c6881d070a 0xb9420c88ff0776)) (q (w 0x25e48587fb06a2 0x98c47f859d06d1 0x7942a7418d85e2 0x24a457a88ff0bae) (w 0x6360fa818d0e32 0x117c29680770ca5 0x3134274859b085e 0xb9404b88f1031a))) (q (q (w 0x1fec0ba890b06a2 0x166c4cd4097981a 0x2e2c1e38e0682eb 0x32a4703418d9916) (w 0x23c44d38d7d0f22 0x322c0c688ff020e 0x2d32083c04b03ea 0xdf41a38ccf0066)) (q (w 0x15c426e86df0dee 0x13f4285852d189a 0x25a421984350d96 0x1b4c1ec89290232) (w 0x26ba0f2c00111e2 0x15c436f86f706fa 0x23c40f28e0702c2 0x12c1ec80011252))))))))) (q (q (q (q (q (q (q (q (w 0x79604b81070ff6 0x3134172c8d90909 0x1b4c0b089830b1e 0xf6c5d043478a22) (w 0x31342a781250a32 0x36c0928f0a86a3 0x164c2b1881d051a 0x15c43fd851106a2)) (q (w 0xe165a8848486a3 0xe144e086831899 0xc9420b8351084e 0x11ca1a8c34711e2) (w 0x5943558e8d0926 0x7241a782330ba6 0x4bc1ed8727126a 0x17dc27a87d70dbe))) (q (q (w 0x2d442ea8929123a 0x17e462687190aa6 0x237449083510e7e 0x8ce3fd834711e2) (w 0x16dc107828d169d 0x1b7c1a787110d56 0x24a43fd812f07b6 0x20740e18c36841f)) (q (w 0xecc38c81bc86a3 0x8cc0808350837b 0xd1c47881bd041e 0x8c409942338ff6) (w 0x13f4281849d123a 0xa741c4851b0d56 0x23744908a75098e 0x1fec70380210696)))) (q (q (q (w 0x4ce40e8589051a 0x257409983b11b4d 0x54c107854f0026 0x8cc7038c5311e2) (w 0x79447f81bd1252 0x25c083804b0696 0x3a3476983c08267 0x174c2e6849308e6)) (q (w 0x2e5c1a789350d56 0x1e9c47883db0dbe 0x6f449488dd1242 0x1fea0dec7fb025e) (w 0x1b542bc41e586a2 0x1b4c28484851306 0x12c0de81e511e2 0x4cc3df8043020e))) (q (q (w 0x14243df4133812e 0x17b46128484837b 0x318c47f86d30a5e 0x1b5424241e5837a) (w 0x7940828e070af2 0x25a44c18c6311fe 0x6f602586d3037a 0x6f4478828d02c9)) (q (w 0x4cc0e081ef025e 0x41e04b81070ff6 0x41c4858d8311fd 0x4dc0058d6c8267) (w 0x24a404b88dd0ff6 0x41c48588ff07b2 0x277c4428da48017 0x1a9427e8505091e))))) (q (q (q (q (w 0x15044ab822f1a62 0x248459985c30a7a 0x24a402586d30696 0x2c6be887507b2) (w 0x12c47f813311e2 0x2e083890b012e 0xf02099c5b70bcd 0x1a60348473173e)) (q (w 0x6f63698cef157d 0x33bc49e84a3182d 0x1a20f2c33f007e 0x2e7461d85c700ca) (w 0x24a42be85e702d2 0x4bc46e89210da2 0x1fea032c8f103a2 0x2c0c6806991be))) (q (q (w 0x25c02581071216 0x242c0f88068841f 0x192117c20f020e 0x282424240658da6) (w 0x24c403287351c0e 0x242c0ae81fb0762 0x2a1424242318fae 0x35f413782210467)) (q (w 0x41c11887fb0326 0x25c025820f0016 0x51c6914193845e 0x15a4176422f81fa) (w 0x65c066818902da 0x1ac4032837b0ff6 0xc8c19f8df30682 0x1a46be823280cb)))) (q (q (q (w 0xc143eb80650442 0x64c1fd8401132e 0x242c04b804b082e 0x2e107800b020e) (w 0x2e0058b2d10e9 0x12c032cb6f0909 0x1a664c800b114e 0x14fc1cd85851541)) (q (w 0x41e1868484812f 0x1b6c24241938116 0x105c13d814f1c0e 0x2c45385091832) (w 0x15ec4fe8712832f 0xf242e489f70bce 0x31d41b0891d0522 0x3c194814f13b2))) (q (q (w 0x83e36c88dd082e 0x1841ae80ab0aa1 0x381c5b5823d0892 0x1d02030c6d9082e) (w 0x2ae20b8e7907f6 0xc9c4cb8741051d 0x358403080ab06c2 0x83c2bb86d9082e)) (q (w 0x250a030c1eb0382 0x1860e08061024a 0x5ac09680250e6d 0x2bc5318cf1173e) (w 0x18440e81fb0afe 0x23740cb88f101de 0x64c3fd82510382 0x2c45380691932)))))) (q (q (q (q (q (w 0x10ec63b40619216 0x17a465684ad0092 0x8c2a084450093 0x4c44948cc902d2) (w 0x18447f83d90b86 0x70464c81930ff6 0x242c00588a71242 0x3324024870a80c3)) (q (w 0x73401181690b86 0x229c20b86f28093 0x25c40e80610016 0x19c204bc90b1252) (w 0x15f461c89bb0b8e 0xa22055c1cd01de 0x49409888ff17fe 0x18d4258848c815f))) (q (q (w 0x1e342e4897f14e6 0x38403387290782 0xd240b281690046 0x21d405588f1015e) (w 0x73446e8921012e 0xb2011c90b1252 0x2fbc35386a51ae2 0x32b45cf80f90f06)) (q (w 0x5940968b9d0b92 0x1db4204402d839a 0x22ec14882fb15ce 0x21d46b08ea7123a) (w 0x32b45ce8125005a 0xee42e481651772 0x73446e8921082e 0x161c00588a70db2)))) (q (q (q (w 0x2a32016c3d911fe 0x2074033c1cd0b92 0x33c703402d805a 0x26f467385db0c06) (w 0x15c45ff8ab501ae 0x17240b285e7024a 0x23c428486cf1832 0x23fc36c8587005a)) (q (w 0x229c0e6802307b2 0x8e030890b0016 0xca4342851110c9 0xf1c52c8b071c0e) (w 0x2bfc3c7402d829a 0x179c6fc810b0ae2 0x1f5c0e884d911e2 0x1c7464d881d05ea))) (q (q (w 0x24a448584170b92 0x1fec01688ff07b2 0x18400588a70046 0x1860328c988047) (w 0x5da011c02300d1 0x24a2032c8950ca6 0x17c02a406987b2 0x10d4018846680ab)) (q (w 0x318204bc43309d2 0x53c70340ab888e 0x3a9c24240af82a2 0xf245a94193815e) (w 0x33c440e41979252 0x36c025810303a3 0x12a081c50d0e66 0x14bc375859f03a2))))) (q (q (q (q (w 0x1abc0988103019a 0x381c194850d06c2 0x105c6b0835d047a 0x23fc0cb800111e2) (w 0x1212081c02f0326 0x23fc0cb83291d0a 0x74643a802f0326 0x14bc2c78d2908c9)) (q (w 0x27d20f5c00111e2 0x8f400088f11846 0x1212107c19311fe 0x7ac1078cab0952) (w 0x8f402e8319181e 0x5740e88e070aee 0xbc0c988ff032e 0x41a081c8750206))) (q (q (w 0x2cb443a81030106 0x5147034103914e 0x447880651b72 0x7d444a802d11fe) (w 0xb408187fa805b 0x2e00588a70046 0x331444687410cc5 0x13cc38d802f060e)) (q (w 0xd7413c88ba805b 0x19673c86d91806 0x3182081c40f1e1d 0x295403284f30a8a) (w 0x41e017871b0022 0x33120c9c4a50cc5 0x1a7a0cbc71b0802 0x74627982a50cfe)))) (q (q (q (w 0x175c20180f70b69 0x19fc506847508fe 0xf841fa82ad0d3a 0x13cc38d802f1cf2) (w 0x100435a41eb8db2 0x65c208420f85ee 0x41c4ba41978e36 0xbc38d82ad0326)) (q (w 0x7ac1078196820f 0x41c52a86d90e36 0x2ac00886d90206 0x40e38d802d09e6) (w 0xf7c1f08c3f03a1 0x2ac008871b0206 0x296c6c3410389e6 0xc0432e41078096))) (q (q (w 0xefc0008372832f 0x20c1868eaa83a3 0x7442188475001a 0x1fba0e8c10309e6) (w 0x1f220f5c7ed0832 0x409888670692 0x1f2c0748d64841f 0x83c47288691022)) (q (w 0x2bba13cc1f70463 0x11e40e8827b8bbe 0x746081871b08ea 0x163c296803108d1) (w 0x246a144c4330026 0xfec660428d8886 0x69c2fe8ad90d3e 0x13cc38d8c870986))))))) (q (q (q (q (q (q (w 0xa24146802d001a 0xa262798c610866 0xa362fe855f0bfd 0xa340e081ef04f1) (w 0x13cc38d820103d6 0x7dc11881ea84f3 0x8c60e081f503de 0x8c42fe84c118c1)) (q (w 0x1c6c01682790026 0x144c107402d89e6 0x3bc0b542798e36 0x21a4595806d0096) (w 0x724472871b0462 0x744144802c85db 0x20fa016c00b0206 0x2682081c83b0002))) (q (q (w 0x7d452a82010b6a 0x203a0e8c71b005e 0x2392144c8110002 0x12c0838ac51e1a) (w 0x33142c483c4820f 0x8c413c830711ca 0xa240838e3d03ee 0xbc3ad81030e36)) (q (w 0x29343238cc4820f 0x17ec2db89ee83ef 0x1f2c18581f70ae2 0xbc3ad84f305da) (w 0x7ac08381ef1dae 0x7de081871b03a2 0x7dc107830b09e1 0x7ac38d81071dae)))) (q (q (q (w 0x11720e8c10303a2 0x7420f81f78842 0x9e627984870032 0x29a2176cb2b0095) (w 0x70440187b70262 0x295c3398f5885eb 0x13cc38d802f0683 0xca41ac80da868f)) (q (w 0x11f43de818b0816 0x1e43758281055a 0x149423282030cc6 0x345c26189750a46) (w 0x33145988e99098a 0xd1c1838ae5164a 0x2b7c279871b005e 0x1fca0c5c1d104f2))) (q (q (w 0x8fc0cd42038c4e 0x198c13e82ab0cfe 0xbc1838b25198a 0x185c58b419b8e36) (w 0x29c467d42798492 0x187c04686b3002a 0xbd21a3c6d708ca 0x49478d816501ce)) (q (w 0x2aa4234852901b6 0x120c046804b0652 0xd1c225861516f6 0x198c13f82ab055a) (w 0xa340e0850b15be 0x1b5c4ba85690ace 0x66c0178a5704f2 0x8042c7880b08fe))))) (q (q (q (q (w 0x30fa06dc4f30e36 0x331420084b7158e 0xa3410086d701b6 0x25d42b4856709e6) (w 0x198a06dc71b0b1e 0x36c33f869904fa 0x13cc38d802f14ae 0x36e0e8818b08fe)) (q (w 0x62e23f819b077d 0x1c6c18383f911ed 0x13cc38d834109e6 0x36c0c58c11005e) (w 0x66a06dc02d0016 0x7da0c5cae5054a 0x66e0a8814f0be6 0x6400e841f08b9))) (q (q (w 0xa940cd895d1382 0x18b437f41d18db2 0x13cc0c581d11046 0x25744e0418b8a6e) (w 0x74636c814f15c2 0xb4005818b01b5 0x62e5728f2e81b7 0xbc52a819700c9)) (q (w 0x11da032c18b0e36 0x62c0328151029e 0x23e400088ea80cb 0x8c4203810683ef) (w 0x65c2ef811f0463 0x32c0ba81eb03ee 0x11d438d8329028a 0x306c0fb411f88f2)))) (q (q (q (w 0x11dc02e80531696 0x9ea02ec4f3023e 0x47e23c84750e36 0x83c43483490f95) (w 0x9e6185865e841f 0x7ac13c8a27041d 0x52402d805900a6 0x41a107c12509e6)) (q (w 0x3d62083c71b1dae 0x5140f581070c16 0x47c02e820f08ee 0x2c9202ec11f0206) (w 0xc1c4ec8d610cfe 0x8c2083c4750e36 0x11e423a871b0bbe 0x17602e8103020e))) (q (q (w 0x1740f585df034d 0x19413d847908ea 0xb406d847508f2 0x2092016c00b0e36) (w 0x17638b82cf0766 0xe64519829b0671 0x40e31388f681b7 0x18c44338b6f13fd)) (q (w 0x14ba083cc2311d2 0x1b4c2848c191896 0x5843b98422823f 0x312c1a286d30a5e) (w 0x15c42c286d30642 0x14c5138224841f 0x39e453b824306ba 0xc8453f8343068a)))))) (q (q (q (q (q (w 0x122118c00d0da6 0x37409881cd0256 0x47c408820f0462 0x41c40c8801101e) (w 0x29cc2b8857d0b0a 0x1352083c04b0016 0x47e480875b08b2 0x12c08386f109a9)) (q (w 0x4ae05c87fc820f 0x12c78d8b6f0c7d 0x8c6342824c841f 0x90e19b81211a46) (w 0x319c02a89dd086d 0x2ce40ac834b0486 0xc8436c814d06c6 0x936111836a80ab))) (q (q (w 0x15422484df0ac9 0x2ce40ac834b0486 0xc8436c814d06c6 0x984084817680ab) (w 0x319c34642438382 0x90c2f385b71ab6 0x214412680550afa 0x1e8459c88bb14ee)) (q (w 0xc8436c814d02b2 0x79c455880e80ab 0x264c0bc81770116 0x179c2b8857d0b0a) (w 0x83c2e487a10486 0x88457642438096 0xc1c4f8808b04de 0x2a240e3801e849b)))) (q (q (q (w 0x71e0a281491082 0x9e62be8585101d 0x172419088510bce 0x142c1e6869c84f7) (w 0x38c45589690326 0x15c4455427d8f62 0x9f2155ca95065e 0x524190835b166e)) (q (w 0x20fc1af8a77028a 0x10041fb80e312c6 0xdf41d784050556 0xc840e081e704f6) (w 0x2d5440840e380aa 0x9e437b427d8762 0x9f41558261010e 0x172436f837d0762))) (q (q (w 0x10241858260810f 0xdac1118e7904f6 0xc8442881c70022 0x10e42a083be838f) (w 0x894275808108c2 0x63c2b182810b5e 0x79419f82a90346 0x21440e381091272)) (q (w 0x172412680e3010e 0x90c0928149028a 0x41c095820f00aa 0x12c190802d0016) (w 0x3c9c5b78cb480ab 0x38e1188120810f 0x12c0168055010d 0x7ec27b830280ab))))) (q (q (q (q (w 0x196c32e85b119da 0x1745be819f044a 0x2f745ec876b05fe 0x1c5c36882cf0766) (w 0x12c19080550e46 0x1da202ac02d0016 0x2c0168f270ae2 0x1c5c73c865b0e0e)) (q (w 0x34dc0fd40878016 0x8fc045845b11b6 0x2c2c25f84f7061a 0x30fc32d80871622) (w 0x2c38b802d1cf2 0x62c5a283e107be 0xc423e408787c2 0x67e37288f4820f))) (q (q (w 0x1c5c04389b11eb1 0x15fc47241c78016 0x10e42a087691022 0x1c1c2e486930332) (w 0x11e42b1819f1b2e 0x4940a6816f15da 0x2de442984b70312 0x79c2058301187e)) (q (w 0x18620b7c7171946 0x111c38384e50d16 0x13440fd8155033a 0x214c19384b701a6) (w 0x102c1858301187e 0x5bc36b87171946 0x395c3188a3e82ab 0x1ba40598185032e)))) (q (q (q (w 0x71c36b81550d82 0x1c5c04389b1005a 0x13dc05440b38016 0xb5434f836700b2) (w 0x19d41228e990d92 0xbdc38b86d7180e 0x2a614b88f680b3 0x2d1404380591eb1)) (q (w 0x7ea02cc00b0166 0x2c4411b8b951d5a 0x2cc1dc8b4500b2 0x62c0058717005a) (w 0x21e1bf893e80b3 0x2ce14f8e5b0795 0x32020aac0ef1af5 0xe4c3b1416f8d4e))) (q (q (w 0x5be0b783328317 0x395a0cbc4f50fa1 0xc408419d885e 0x31840cd41c7901e) (w 0x83e00588bc83cb 0x27e2111c0af0dc5 0x8c61118d3b0492 0x1902121c4b30095)) (q (w 0x3bbc2ff424589e6 0x11342ec424d851a 0x66c4be427b8ce6 0xc6bd81348337) (w 0xaae156866284fb 0x311a156c5b90ab5 0x258452781250452 0xb560078582859f)))))))) (q (q (q (q (q (q (q (w 0xd4a17ac14b1c0d 0xd2c002834f0132 0xe3c18a82528133 0x6f60de804a84a7) (w 0x2f1a17bc5c91565 0xf4412943018afa 0xc367a78c6084a7 0x35aa197c67d0bb1)) (q (w 0x109412543418026 0x22c41ca8810868f 0x7400c80c68693 0x22bc00188b0818f) (w 0xd0600c834086a3 0x23fa1acc37f1c21 0x107a1adc8f706de 0x14ac673856f019a))) (q (q (w 0xdae27480c6819b 0x1bd21b7c3051889 0x11c21bdc3991d26 0xf4446743858b3e) (w 0xe562d58d128713 0x1654367830f0a5d 0xec4025430f8dd2 0x165423c84548763)) (q (w 0xf062c28ce48767 0x12622281310091 0x365c0858b7302ed 0xf1642f87e103ce) (w 0x21a21e5cb7d0095 0x1a04016885f18c6 0x127c4af869887b3 0xa342ff8e57094a)))) (q (q (q (w 0xf7e1ec871b09e6 0x3d642ea819d12bd 0x2e8a0cecac312ea 0x1c6c0ce88671dba) (w 0x1a04016885f07b2 0x7bc0fa87e10382 0x15c046419d87be 0x11040fa8c6108ca)) (q (w 0x67457e80a10bae 0x23638d84f307b2 0x31842f988df10bd 0x1f84411854908ba) (w 0x30e402c88768143 0x67646f85c910be 0x23443584df0141 0x30947ac40a18882))) (q (q (w 0x3cec024860487b3 0x1f840508869154e 0x286046886b10e2 0x1504156860d0f49) (w 0x37e42c28802855b 0x2a9c49981af0bce 0x123c15683df824a 0x181436f8d790f3e)) (q (w 0x1a04438886310ce 0x21a455380a10956 0xaa1fac08d10d6 0x15f436f8e170366) (w 0xfd400184ff10ee 0x234435868110d2 0x318464a402b8956 0xac220836d0a92))))) (q (q (q (q (w 0x3d62015c4df0142 0x119403b87950d0a 0xac26084df18c2 0x14240f280d68143) (w 0x217c0ce86d910ce 0x2843f088df039a 0x23443586811046 0x48c01584c109be)) (q (w 0x12a015c08d0056 0x217c38289bd167e 0x1643678869136a 0x21dc30286dd0a76) (w 0x1a041f389330e22 0x16464940a190ce 0x2841ed885f078a 0x172443386810ae2))) (q (q (w 0x66a091c08d10d6 0x13347ac819b8156 0x48c46f863510be 0x1424046886b1046) (w 0x52c3ca419d90ce 0xb820f2cbff0d0a 0x30645b98c4f0ab2 0x2841ed885f0db2)) (q (w 0x1f846cb81e50c06 0x1424046886b0b92 0x2344358a7310ce 0x251442f40a1833a) (w 0x29cc3f089891416 0x674050858b10ee 0x234435802b0a12 0x12bc156402b90ce)))) (q (q (q (w 0x25fc3cf85e507be 0x1243f08123091e 0xac43486050dbe 0x1a04438886310ce) (w 0xae046886b0b92 0x6cc3cf8e170f49 0x6dc23d860d0dbe 0x2aec49b8a8b10ee)) (q (w 0x1724438886310d2 0x15744d440a18a2a 0xa741ee81ad095e 0x1bdc2f385e5091e) (w 0x15f436f8a4d1266 0x21ba091c5c91772 0x8a4332860f0932 0x217c1ed8bad1baa))) (q (q (w 0x284091887700b2 0x21c443185c90056 0xae046886b0d02 0x3262046c12512f9) (w 0x110462840a18056 0x6b65a8830c833b 0x384a0dbc5c905a1 0x170c02441e59276)) (q (w 0xa763d3804a8093 0x12a0bfc3cf02fd 0x13bc2f54117822e 0x426084804a855b) (w 0x12a168c38f1545 0x15d42f342e1864a 0x249403888ec864b 0x75407389aa878b)))))) (q (q (q (q (q (w 0xfd60a58bfe87bf 0x12a10ec21d0095 0xd940254345868a 0xd0e1a1804a86cb) (w 0x12a1d1c3a30095 0x44402543af875e 0xcfe19f804a8223 0x46a1fbc9310095)) (q (w 0x3f4025411b865a 0x416082804a81fb 0x12a086c10d0095 0x1b4402541198232) (w 0x1016369804a87f3 0x12a110c2210095 0xc8c02543218642 0xeae1d5804a8647))) (q (q (w 0x89a203c96b0095 0xef40254227865a 0x103e512804a877b 0x12a208ca1f0095) (w 0x292c025441794e2 0xea61d4804a8833 0x12a214cb130095 0x2c8402544319636)) (q (w 0x10e653f804a886b 0x12a21dcabd0095 0x2cd402544459482 0x116659c804a88ab) (w 0x12a22dcb1d0095 0x2fa4025446196b6 0x121e601804a88f3 0x12a246cbd90095)))) (q (q (q (w 0x25a4025449d8f22 0x12ae410804a8947 0x12a256cc8b0095 0x33bc02544b39752) (w 0x12fe66b804a896f 0x12a261c9b50095 0x2ebc02540b18162 0x13466b3804a898f)) (q (w 0x12a19bc3370095 0x1e0402544d58f8a 0x1406629804a89e3 0x12a19ec33d0095) (w 0x2134025450596f6 0x60e0c1804a8a27 0x12a28ccb8b0095 0xcb4586451b970e))) (q (q (w 0x14966be804a8a47 0x12a29dcb570095 0x2cec025453d9be6 0xde61bc804a8a7f) (w 0x12a2a2c9390095 0x39c402545539d52 0x156e73d804a8ab3 0x12a2aece510095)) (q (w 0x2c240254563932a 0x15de789804a8adf 0x12a2c1cefd0095 0x1f1c025458790a2) (w 0x6fe19681be8b17 0x12a2d7c32d0f79 0x12a402545b192c6 0xf0e1e1804a8953))))) (q (q (q (q (w 0x12a143c2870095 0xcac02545b99b22 0x836106804a8657 0x32aa12cc32d04b1) (w 0x584025432d865a 0x170e3d7804a82c3 0x12a2e3ccaf0095 0x26bc02545e5925e)) (q (w 0x406080804a8bd7 0x12a2fcc74b0095 0x2e402545fb8e7a 0x17f6308804a8173) (w 0x12a235c46b0095 0x634025460d8e9a 0xb4e169804a831b 0x12a095c12b0095))) (q (q (w 0xabc025460f8ed6 0x47e08f804a855f 0x12a030c0610095 0xbfc02546118dc2) (w 0x17602e804a85ff 0x12a30ac8250095 0x1d5c025422f845e 0x10ac50288448097)) (q (w 0x14743558a808857 0x226a013c027004a 0x185e0e180e91746 0xe9e38c83a70285) (w 0x7bc08986170511 0x239401783a703ea 0x1866314802c874f 0x29d447b86490059)))) (q (q (q (w 0x1fbc30b858901d2 0x7bc14488e503ea 0xb230bc3a70eb6 0x12e465d46418c5e) (w 0x24cc1be8139027a 0xf24209895b0e1e 0x23fc38d858d060e 0xb4c18a86df045a)) (q (w 0xe9c3ad88c511f6 0x1fba169c89b0c2e 0x163644d82d3181a 0x11c0b3851706b5) (w 0x1d5437a8299046a 0x1d7c326839d1352 0x157447f8cfd0b9a 0xc6c63784930512))) (q (q (w 0xafc25c86a90d56 0x1c3c499834f06a6 0x226c46288fb07ce 0xb4c3f7825111ca) (w 0xe9c3ad858d0dbe 0x1fbc097889b07b6 0x2682023c89b05a6 0x6ac2b886170e36)) (q (w 0x1fba0d5c04710d2 0x23ec3c187d9034e 0x16dc0238869118a 0x199451c87cb0972) (w 0x191c47f86df0e1e 0x24cc2e681ab149a 0x8d647283a70eb6 0x6c405b82550169))))))) (q (q (w 0x1aac1a7834d036a 0x8d42458493092e 0x24cc02388691136 0x1c3c3328a390f96) (w 0x293432388ff0dbe 0xe9c3ad88e50356 0x185c47f871b1652 0x1b7c0d586f706fa)) (w 0x21a431983a70eb6 0x47808e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,16979255381),(2,1491011),(3,436899747228819481),(4,548888),(5,16107708528),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,131956429299824),(19,3136185197056112009221),(21,132504104534056),(22,123708011634800),(23,139103321989303),(26,73752776990681340564414612),(28,7181353014),(35,8301998720050741559382),(36,563008234047856665),(37,1013427027905290292),(39,309517050119137546082376630348),(40,72846562295392469364818062),(42,106115153920052),(43,122060220211335),(44,139101174423664),(46,9335137989766461972532),(48,131954348843060),(50,72846082635001209854288004),(51,53332018438169),(52,131949717749847),(53,238713322386694149),(56,16980287575),(57,132504439890055),(62,7674638256169058181253),(67,382841706414252057),(70,127008023134231),(71,25388475337674377253666820),(74,62871706577752443885592712),(75,123709353992325),(76,32038821863774984626946052),(79,9335034403677772824780),(80,12953387048),(81,9076622340864584368191),(82,12819284141),(84,16980295780),(85,127008023117957),(86,16040190086),(87,1080982120351064196),(88,968358592548855860),(89,14905446628855503986720),(92,138548733771828),(94,1153060607929049303),(95,436900846606229533),(97,72845344589573134576918664),(98,262470492037476332790977060868),(99,131956026753228),(102,41543324325933788479248346887901847686),(103,609140252142318315476731732115),(107,1108003719927685270),(108,34088551882777),(109,68723033874452),(111,12885745728),(113,4361148918699826819486629516836918),(114,50583239565331),(120,463922444504342535),(123,1108007568553976006),(124,14647097636780345917465),(126,84122639949876),(128,1080950232232017972),(129,14362140758),(130,117107988783156),(131,7637681711578803675270),(132,86321931657268),(134,84122639835188),(136,117108257234996),(137,1139528367697231896),(138,8781690632659889864870),(139,117108525670452),(140,117107988668468),(141,5756068780064155664437),(142,9335065929423644672132),(143,1135024766794563636),(144,64985740238497216365363254),(145,563008234047840322),(147,1787965337627713540),(148,144296838723706290810476723457673614516228),(149,138546787024920),(153,122602056810528),(154,138546787311701),(157,77380587633871626173907101),(159,563006584579088469),(161,16107880534),(170,4612122915425703338009),(171,4362567705),(172,118209782243481),(176,120960574447668),(177,1108009217821393103),(183,4612172442925298786324),(184,14227923028),(186,123709353992340),(191,4612163436276135419929),(192,2150158272886700134584117446836249),(193,8265100717856723771444),(194,1108018014988288207),(195,130857387671767),(197,123617277219031559224901678),(198,1080982118807576628),(199,121508518387858),(201,138554371711148),(202,1135012667535843353),(203,127008693690503),(204,116562192859334),(205,8523364151436378562722),(206,968387732492722311),(207,139103255052384),(211,1085491220154163353),(212,76473561187221734990135458),(214,1040455223410737285),(217,563011532180086869),(219,58280626372673),(220,1107986124788383891),(221,8302003220901925413017),(222,7933059321779763331124),(223,1139537705760907317),(227,1139528367697264668),(232,8302003219251651166355),(236,436899746758762513),(237,13503566162689428013134),(242,122106119944513272890753056),(245,1013427578130858008),(251,1035951623716372582),(255,9445818456959444263057),(256,9445818456959243264153),(257,10201391128),(258,5704802357),(259,1139543211977056432),(261,12886237208),(262,117108928356404),(263,16107044928),(265,1139528917520195732),(266,15436611648),(268,2150185501824687082370019671310342),(269,10773348923201055662084),(270,95119098552372),(272,92919806599220),(273,72544072541029185182908548),(274,94569275629700),(275,94569074032693),(277,105562780213273),(278,14362222678),(279,968366838886064180),(280,594281042255989469686505963633),(281,8855405545860044628100),(289,436896446344929305),(290,9445818456957900816520),(291,9076838540037728886919),(293,74357461319984127709347974),(294,633893309866241387797308178456),(295,1035927981732978822),(297,562985691240636457),(299,14966300734),(300,1139537709519003701),(301,9335065929424517562561),(302,18438074320190232779202568),(304,85771571437601),(305,1153045214430617760),(308,1884323),(313,1085491219885858916),(315,16040583293),(316,954848891298914397),(317,1085494518219399334),(318,53332153114644),(321,1139543211977121952),(323,9445872508950931791924),(324,1013427578130890780),(325,9298258008569567010868),(326,1153045214363517088),(327,102266259734690),(331,16979361879),(334,1013428127953821748),(335,35737282355232),(337,57733181517058012800630920),(338,1013428127551381666),(340,11275640973),(341,138554371571901),(342,1139543211977195725),(343,72845676707532602547552308),(344,8188207151),(345,74355690162263947768733721),(348,8301958159064376705157),(350,3691421718),(354,7933050311282242281606),(355,302091223272154688574290493472),(359,69823657405496337778532405),(360,563000535318700052),(362,100065759912069),(364,9445872497405590012092),(365,4362461201),(366,14905478176593689354272),(368,12013690932),(369,2213847997219260760069),(370,1080987620057170127),(374,77380144655275139454468148),(376,1153045214095073440),(378,8855405513423243591812),(379,6510313501),(380,72846082454832482526281868),(383,9335137974921981083700),(384,563012082607071317),(385,9445872508950126370961),(390,123709689479301),(391,626464763342024317485643481222),(392,8855301951524280041616),(396,134702926586022),(399,139102583947364),(400,12282388532),(401,12550823988),(402,563003286044237856),(405,76473413541207702985056308),(406,5756068781163868618805),(407,8855477600157494141094),(411,689132665597231156),(413,14647097636781151133702),(414,990910129816936500),(415,103365100077108),(416,981900731069595794),(417,1098981675118002228),(418,1098976176620339252),(419,609136322100220240775147995268),(420,7896071240446439505981),(424,1139528367697559616),(426,8302016736099391078512),(427,124809201172684),(428,17614339910880350967769306588158156806),(430,104465886920854),(434,1107989974219931700),(436,1135039055009603639),(437,1080987620258488526),(438,999917328669024391),(439,9445602263832808628369),(440,247727118711201797),(441,14228455508),(442,16980295843),(443,1139543211977121997),(444,9335178533710127669300),(445,563017027187785773),(450,1099002018432000147),(452,562985691240636448),(458,139102516387973),(463,42540427933790804815619321815931297954),(464,307041168527758110209454997532),(465,106115557187636),(466,633883637795466583818462560413),(468,851275997957562420),(469,139100906020916),(470,1139514621251829917),(471,106115557072948),(472,106115556941876),(473,9445872510601541673173),(474,869298643609600052),(477,1139534415212847257),(478,139100905906228),(479,14362673238),(480,68725987008541),(481,139099160182836),(482,68176902283348),(483,118208238657671),(485,1098981675117879348),(486,132505782591621),(489,14352044306644888666156),(492,122060220833960),(495,292763115857354777),(497,9076662877660418261155),(500,436896996973273113),(501,16107405340),(506,1040449725718012039),(507,846769649215381556),(508,16980549684),(510,864774699728166936),(513,1153045214430683343),(514,16443416628),(515,138003004563508),(518,9445602263833949544608),(519,1139511321575981108),(520,869281050014056500),(522,80273342496835),(523,1098981675453677620),(524,1139511321575858228),(526,1139543210634780829),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(532,103363288014900),(533,454910295165534213),(534,1459221259950268420),(536,959382182505422900),(538,968391031027605556),(539,116561924366468),(540,1098976177224319028),(541,623995531359238160629116338228),(543,3763487110844574400551),(546,1139514621251829812),(551,1013428127551135879),(553,9335065932723589333078),(554,74357940782199408342237236),(555,134705074331846),(556,1107986125392363572),(557,124805576818740),(560,9334876752947507666996),(564,132506252247176),(565,959350842464444468),(566,74356059173768746019111074),(568,1098999269652930707),(569,15053020595190753755202),(571,923326993851793540),(572,134698496589876),(573,8389255239),(574,932334193106534532),(576,68725315878991),(577,986377388634980484),(578,1966310),(579,968378385771446324),(582,1139516820878950452),(583,563017030140936269),(588,130857387614374),(589,139101174472756),(590,117109263851572),(593,117112082309172),(596,1040435979809529908),(597,7859114711802325475380),(598,87971198967860),(599,8389271631),(601,990910129816969268),(602,16039731225),(603,9002898420460879396916),(605,609139043400997663483308130470),(607,77378373745313420347080756),(609,9445872513898734166068),(611,959348643239321652),(612,1040453574143418566),(613,1013427578131185728),(616,9335065929424986906676),(617,508960090381459488),(618,9002812832826640203828),(620,563003285574426656),(621,277330608654923736974124138512),(626,1153060608063275196),(627,14831853593),(632,8117436673482284015668),(636,139103657705574),(637,8855446074960102162568),(640,118211795263540),(642,66498779337645338905329716),(649,1153060607525888052),(652,968361891083739188),(653,720660062750679092),(657,954848892909838389),(658,959372834844647476),(662,120960574849172),(665,138004683088070),(666,134153036390452),(668,15436791894),(669,959367337286344756),(670,135802303840308),(671,76473819180403598176731188),(673,9445746393866840514580),(674,8117436679529799295028),(676,122060220711062),(679,123709488226454),(681,9076897063189559279668),(682,4612145421877625995317),(683,292763116192899092),(684,5608481308422950846488),(685,1040432130579152948),(688,8265109703064537825376),(689,135802303709236),(690,9076807008792956420246),(693,1040449725718257799),(694,999917328736501895),(695,1139500876215558196),(699,139102516387892),(700,9076811512392852275335),(705,139098758209588),(707,959370086669557812),(709,77380587498725151291490356),(727,1067449880052809781),(728,1112506217224413236),(729,62128715882575),(732,77380587593326032367927348),(734,7382745135),(735,138003139313814),(737,990909030104334388),(739,9002812841072843063348),(741,139102516387987),(748,130857387475110),(750,1139537164662710374),(753,9298113844446847803421),(754,117111142899764),(757,117110606028852),(759,626465669888724988478983692434),(761,7932987261437885997188),(764,1013430326977044532),(765,968374536339898420),(766,74356280534688833165500468),(768,968374537145360519),(769,1884387),(770,756672912958324776),(771,4362469393),(772,121510263652550),(774,959367336950964276),(775,77380587593311188155629620),(776,7859002109165579575348),(777,563004933365227573),(778,9445872497403912060980),(780,123708011634791),(781,50583239294995),(782,562980193548083225),(784,116561521320072),(789,1080947480365178904),(794,6510215193),(799,15436283928),(800,123708011634789),(801,68725584339004),(802,1139534415213011140),(805,123709353599109),(810,9297807599672186118169),(811,436884902009765913),(816,131957301805228),(817,138554371571884),(821,562979093835259945),(822,8523364153083968110728),(827,968374535534575763),(828,1153045214564942031),(829,2150098845719594947859730302967830),(831,131407076245678),(834,127008022667411),(835,76473782561672966346342588),(836,122060220711091),(838,74357129229031411410845828),(839,1139528367697477686),(840,8522819148252306530326),(842,68725986828341),(844,77380144848955765042036929),(849,9445818460257039810735),(859,963853893275656326),(861,1884201),(863,292766963879583761),(892,15503482966),(894,10939588632),(896,11812495400),(899,1153060608667254972),(911,1135024762163568665),(912,1040449725382467729),(913,139101174259764),(914,1751936540138848260),(915,3691298841),(917,1787965337157812228),(918,1153027620096827559),(919,1040449725516685447),(920,1823994134176776196),(923,19948751844240868136501252),(924,1966183),(925,3318025),(927,1013430876867518624),(929,563017029805154349),(930,97318054699140),(931,6308683798),(932,563017030409134125),(936,3252517),(940,1040384846075453465),(941,138552828133500),(942,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(946,463906499438460975),(947,1013427027301343385),(952,76171182086308995305832608),(954,959354692097482888),(955,3318085),(956,1035945576334688389),(957,292756517445337105),(958,3691397145),(959,14942340130748496445506),(961,14610298737421724516418),(962,8523364126693675565190),(964,80273342496875),(965,127008492937426),(969,126456051720277),(970,756685010740740136),(971,35738289045533),(972,80273342496868),(973,954843394345042004),(974,864771401797632064),(975,68725987008559),(976,106113140965521),(977,876638),(978,2271904730338006202848682145497134),(980,1134987379439861884),(981,14942245541958624911366),(984,963850593599782998),(985,819735405523927094),(988,1139534415213011092),(989,657604719426961424),(993,119860593524849),(998,1008885487811174433),(1002,4612235513113439019028),(1006,68726255427661),(1012,114362364010629),(1013,684627416702812184),(1023,1108003719121936531),(1030,1035908187637710950),(1037,12684107801),(1043,51682885550105),(1044,8818557098109563429024),(1046,1108003719121903763),(1048,9335137992516516233392),(1049,1008886589873487968),(1050,1040449725516931225),(1052,1098995421160874117),(1054,67077591801911),(1056,824242854582845526),(1060,16107700288),(1063,9224480056518964297906),(1066,1153060606586691772),(1067,132505044304008),(1068,1040432130578718807),(1081,1153054011194450085),(1087,292766964148019217),(1091,6510215185),(1099,7084373967159050666048),(1110,1085494518890045575),(1117,74356059173766546995822742),(1121,995412629462950021),(1123,1134992872366907445),(1125,2150098844208105591415719610859524),(1127,562985691710398496),(1129,7268841412844082880644),(1130,74357461319966529617059902),(1131,90713400713236),(1132,1040455223410835663),(1135,6510010393),(1137,77380587633871627583455436),(1143,563017027993190445),(1150,135252212474006),(1156,105561505751093),(1161,1139543211977179296),(1165,132506252263620),(1171,6510313537),(1173,35738154885152),(1174,35738154885149),(1177,8389378110),(1184,382838957366747161),(1185,382835107532316694),(1186,8389402679),(1187,7564052382712138514580),(1188,1040432130377392215),(1192,130857387704535),(1193,60477300727830),(1195,51682885394454),(1196,1139532216055480416),(1197,34088551882774),(1198,1108009218089869462),(1199,1085494518890553540),(1200,35737819324438),(1203,1098995421160833157),(1207,29140346839060),(1209,4362469408),(1210,1153054010859307228),(1212,68309917077839400690581528),(1213,68311392817365298125914152),(1214,127008023134358),(1215,8389509214),(1216,60479448473622),(1217,1099002018432434381),(1218,8389509182),(1219,87971199082632),(1220,123160269398222),(1222,68725785501751),(1223,15033229408),(1224,132506252263560),(1225,689132662241525788),(1228,30240126828564),(1230,35737819283488),(1231,9445818439364976648352),(1232,1153054010859290784),(1233,896314743211597958),(1234,138553901154345),(1235,8855126288044705611828),(1236,262470492037476332793191841836),(1237,292763115857379348),(1238,16912449577),(1240,9445818439365111021737),(1241,968383332164452484),(1243,382841706145816605),(1244,968383334177349696),(1246,1139531666433941652),(1247,33854018585804027250196524),(1248,981902929958592674),(1249,292764215905853460),(1251,1139527817807241364),(1252,13758939272),(1253,860288146155643045),(1254,9445872508950931939516),(1255,9445872508949925167261),(1256,117111746961555),(1257,10201473048),(1258,16107372568),(1259,9076807008793224503446),(1262,15034212557),(1265,9297843613625530097688),(1266,30238516125704),(1267,7822144650911939199040),(1269,1085473624411111560),(1270,725165861937872960),(1272,11342733465),(1276,116010759012502),(1277,6308741171),(1280,68725987008574),(1283,105016045519015),(1286,131407076188334),(1287,8892402623948336406704),(1290,1040440376714575934),(1291,9445818464106471497897),(1292,1040449725516660871),(1293,118209782268051),(1294,9445746396615620960409),(1297,563003285574426649),(1299,1085473624411127944),(1301,32989040254996),(1302,720660063086346385),(1303,8389361724),(1305,8389492796),(1306,35737819299878),(1307,720662262310830213),(1309,6510092336),(1311,119860593524836),(1313,32989040255012),(1314,1135007169977704471),(1315,34088551882790),(1316,4362567712),(1318,8389492828),(1319,35737819324454),(1320,76473634987712128990503090),(1328,50583239548948),(1330,9445868005352512290988),(1334,36876370028337545041420332),(1335,83015275585556),(1337,6510313497),(1340,114362364010649),(1341,382843355278901268),(1342,8523364153084907806882),(1344,382835108740366361),(1347,864776896871931929),(1348,7822243730107432730708),(1349,53332153114694),(1351,1139534415614607388),(1352,68175560081475),(1354,53332488675360),(1355,6715317457704702353462),(1356,30240126844950),(1358,1040455773166428295),(1359,1040432131183157383),(1362,8389402686),(1365,8523260544995784310824),(1366,1040449723704950919),(1367,382841706011574301),(1371,563017031214342189),(1372,92919471218836),(1375,1098996520874180756),(1376,88515048620092),(1378,68725181423645),(1380,729663413110751364),(1382,7822122132367738052740),(1383,4362510365),(1384,32989308690452),(1385,562996688168656916),(1386,68727060881502),(1387,12886466733),(1390,1108009218089869510),(1391,1085491219550183581),(1392,118210789040275),(1393,74356280534697629862477956),(1395,33551491928950896100589612),(1396,68725181480989),(1397,131954281611328),(1398,6752237998240103989380),(1400,91819959591047),(1402,8389320759),(1404,1153060607928934560),(1405,12886278208),(1407,87971467567237),(1408,633901772974222057192153088024),(1410,138552827412575),(1415,247613700556247612757293187076),(1420,5839003703),(1423,16912449639),(1425,130306356674758),(1426,1153054011731746992),(1430,1966121),(1431,1040432131183132807),(1432,1153054009650970799),(1438,117659959222405),(1440,8389320769),(1442,1139516821281816738),(1444,16913318012),(1445,1085494518889906311),(1448,127008694296791),(1449,8389320766),(1456,16107618358),(1457,16913399932),(1458,16107864148),(1459,8523220012051395698710),(1461,63777589254200074196631684),(1462,9445818456959444811983),(1464,35738154885168),(1466,68723839262749),(1474,118211258417287),(1478,34088551858201),(1481,6308683801),(1482,1085473624411127961),(1484,423386197419933718),(1486,53332421550112),(1487,46731391868947),(1489,30238717452308),(1493,7382769726),(1494,7382769719),(1498,981897982156210240),(1499,3691388975),(1500,770107),(1502,563003285440167968),(1506,68725651284027),(1507,68727060865116),(1508,8187682863),(1509,1013416029299310728),(1510,6308634671),(1512,9298127387684947132540),(1517,14831853600),(1521,15033098307),(1523,6308765755),(1525,1139534415078768788),(1526,1085476375001964680),(1527,67076719501344),(1528,68723839295520),(1529,108312969494662),(1530,105565330792512),(1532,9335137999110632939652),(1533,6510313504),(1535,127008023158934),(1536,35737349513248),(1540,12818792542),(1542,3691421721),(1544,981902380337037398),(1545,14362001449),(1546,12684599388),(1548,118211594346631),(1550,2150168177918171692144604718940204),(1552,1004416529646256264),(1554,127008492937429),(1555,73752334192277772777603220),(1558,68725986557981),(1559,127008023117960),(1560,9076883578782177681577),(1561,1108018014988132518),(1564,563003286044188704),(1565,563003284902903825),(1566,563003286043754525),(1569,66800973678358627643179140),(1572,9297978721614351212598),(1579,127008492937366),(1582,113812742217864),(1583,116561521213572),(1584,13960265861),(1585,712759),(1588,8523395679379461947524),(1590,131957436063918),(1594,9076667379610442629270),(1595,3763487110841554223108),(1596,53331683303456),(1602,122607224676495),(1604,6198795139782940852264),(1606,1040384846075510839),(1612,1966248),(1613,8389402653),(1615,68725651185693),(1616,68725986730013),(1619,262472003526792244406432153644),(1620,87971199090823),(1622,53332622811168),(1625,6198813158030546354216),(1626,15436873824),(1627,1108003720128938134),(1628,74357424264358147099312296),(1630,127008023118020),(1634,1153054011597529264),(1635,563003285440045109),(1642,252559716987521837668862312452),(1644,548905),(1647,15436529718),(1650,53332488675357),(1651,1098999269653364869),(1653,68725181521949),(1657,436878302859436054),(1659,981901280825409620),(1670,1040435979809603750),(1672,436884901674262557),(1674,103908211351584),(1676,6510092348),(1678,843843),(1679,7181320242),(1680,1139540463197888669),(1681,92919001432212),(1683,981897982155882520),(1692,53330676473904),(1693,80273342496881),(1695,563003285574262839),(1698,139102651064525),(1699,1139528917520195737),(1701,1008926177124515936),(1703,1153060609002946765),(1707,9335061429123893952540),(1708,563003286044024861),(1709,122060220588179),(1710,75318694191124),(1711,53332622876701),(1713,5839003673),(1720,454892702778335252),(1722,9445746381771072995481),(1723,9445818456955887550617),(1724,68726859505751),(1732,954848886466486293),(1733,9445746396615688069273),(1735,508960089911697440),(1739,120960574496901),(1740,990909029970133125),(1741,1022421581635739802),(1743,5839142937),(1744,1139534415213011077),(1748,9076766458802244731033),(1750,309521885859214903958502326316),(1752,382835107062530056),(1755,8301994206003068993669),(1757,959354691828908165),(1759,4362469401),(1760,423386197419933721),(1761,436896997308817433),(1764,720662262310944901),(1767,959354691829022867),(1768,968391028141875336),(1769,968374535937269896),(1770,51681207705638),(1771,91815529660471),(1772,3505174142069145731110),(1782,292763115857453076),(1786,14610321264214611951655),(1787,954871983392366728),(1791,68725584339012),(1792,67077122302031),(1793,277331515939669825596911108140),(1795,131951194325124),(1800,262474118076930293647676858374),(1802,1139543211976663193),(1803,563017029469773901),(1810,959350843336884357),(1812,9334903781686459678748),(1819,869283249036984348),(1826,981897982156128310),(1829,1153054009718079599),(1830,1153054010858930287),(1831,138554371514540),(1833,391858251249393671),(1835,981897982156013608),(1842,12885827648),(1843,80273342496809),(1846,9335047910077265846336),(1850,77380587377136757714043042),(1852,869299743725289634),(1857,59848580340443732211957862),(1864,7822243731756700311687),(1866,1157557610485874752),(1867,67074571862063),(1868,1153054011261837488),(1870,722987208043732520057752944644),(1873,8264843990133075779605),(1879,9076883578784056729766),(1880,1085463728806461576),(1881,9335137992517052792977),(1887,77379554481081215631360206),(1890,7822356348138817650820),(1896,19948751938817560292696068),(1898,423386199433338905),(1902,6198808653876867432469),(1905,722987208486467894123423760388),(1910,1153054011597365424),(1913,77380144799406273536245936),(1914,5756068766866458976280),(1916,20605184107795874617124120365495451668),(1917,307041168638461097597651427356),(1924,436871705521192977),(1925,15944596504596),(1928,132506654990502),(1932,10200883224),(1933,11275534360),(1934,819738700904308760),(1938,15033172009),(1939,15033761888),(1945,16107962464),(1946,8523265059048020844697),(1950,121502545199136),(1952,11342733336),(1953,12885426217),(1960,6715317451105015078933),(1963,92368775725188),(1964,1884328),(1976,12214255657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e023864111ed 0x188a05ac0e91e15 0x92422884bb1052 0x2de36386bd048e) (w 0x3020d5c4dd06d5 0xea40f682c30596 0x62e1c1818a8183 0x1fa20dac1f50959)) (q (w 0xe2445b42358866 0x22d2124c627048f 0x7045a482490712 0x25d42fb830f0e36) (w 0x120c2c785d502c2 0x9a421784491382 0x30bc234846519be 0x1fca124c4f30a12))) (q (q (w 0x22d438d8d8b181a 0x356c44f82558c26 0x15c12442d382c2 0x227c12a85010f32) (w 0x25d438a891705a6 0x233c28242d389e6 0x1b6460c80f707aa 0x70448b88b505a6)) (q (w 0x25d42fb87150e36 0x3de42384f30a12 0xb4e7ac8a790c7d 0xb445a838f02ae) (w 0x170c4af8255113e 0x28fc1bb842f122e 0x142407b85d70baa 0x20b207bc4f30d02)))) (q (q (q (w 0x20bc04b84771372 0x5d460c86d9116a 0x19424242558a12 0x1b644168447001e) (w 0x2b740d5406582ea 0x1a04242431b9b32 0x34ec18d8447069b 0x306436c802d0d02)) (q (w 0x1940e8434f8a12 0x18fa032c34f0036 0x274407f88c702ae 0x111c6a2817504aa) (w 0x6c0b08ae103a2 0x9a423b425580ca 0x142460c8255012e 0x246c6cc8222812f))) (q (q (w 0x13a412a8509088e 0x1dc204bc097085e 0x119c27984f503f2 0x4c29685d50062) (w 0x192c6cb84331b42 0x19428486d902c6 0x189c4064065812e 0x306403281f98f32)) (q (w 0xd52032c2550a12 0x1945a882238f86 0x142436c8163012e 0x1c6c0e0824680cb) (w 0x175427989750bee 0x12140328b511142 0x2b74282830f123e 0x175442585090af2))))) (q (q (q (q (w 0x2644242409796a2 0x14bc06680570892 0x212c04b86af0d72 0x25e2848b510baa) (w 0x14bc065856d1019 0x58c2208d990d5e 0x153c26e85d711b2 0x303416940cd8a12)) (q (w 0x170c27480651142 0x88a032c509085e 0x19404bc0cd012e 0x117c0298e0680cb) (w 0x2ffc223831b0196 0x260c357806512be 0x25c274842f02ea 0x25e39c80658a12))) (q (q (w 0x19404b862701ed 0x25e313879880cb 0x20543f9861d122d 0x36b2066ccdf0c4e) (w 0xc1c66240f78dbe 0x24ac06f42478e36 0xaac123863f0456 0x2644044834306fa)) (q (w 0x236422b80cd0d12 0x167c4e085d70a12 0x742a781470196 0x166c00d81d10b1e) (w 0x175c1ec80650b3a 0x1942cd858f003a 0x95612385c6819b 0x23640e880cd19bd)))) (q (q (q (w 0x166c2c7801d0036 0x22da066c50900ca 0xdf4155892b04aa 0x70c1ed80d9096e) (w 0x33440b88a10fea 0x54007859f0b3a 0x51c34488d903a2 0x27042eb84570a62)) (q (w 0x742a780cb0036 0x1424032859b0b1e 0x142400e88d9090a 0x336032859b0b1e) (w 0x149c22f8057020d 0x142417280c681b3 0x41e032859b0b1e 0x10cc40680530491))) (q (q (w 0x19442580d90a62 0x153c08384f3019a 0x11042eb845711b2 0x74628481630db2) (w 0x3340a9805308c9 0x11042a7810709e6 0x14e28481630db2 0x142406c896708f9)) (q (w 0xdb437e844108ae 0x175c0e8805302ba 0x41c27980cd00ca 0x1942c7859b0446) (w 0x16442d089c080a7 0x2e64348854080cb 0x36663188e4819b 0x23642a785110bdd)))))) (q (q (q (q (q (w 0x13a463041078776 0x126c1a14153888e 0x35460681d187f2 0x474288882d12fa) (w 0x2d440838cf702a6 0x23ac36a834b088e 0x35606c83bb0fda 0x375a0a9c62f11d1)) (q (w 0xf9c4f38b950b92 0x254c72688e68493 0x9243f6812f11be 0xc1c4d8899f0792) (w 0x9261b987170936 0x95646088ed02fd 0x57c3958cad0f05 0x14c44d415f81d6))) (q (q (w 0xc09a42ab9132 0xb4e3198058826b 0x133427986351165 0x1f9c3ce8aeb0156) (w 0xb960a68151029e 0xc2440480890185 0x30e0e0822b0386 0x3bc0b58063185d)) (q (w 0x30c2778053115e 0x30e2eb85d5176a 0x17545da849f12bd 0x12a444941c38bae) (w 0x16e2115c3c907b6 0x22fc74a820705e6 0x70c1158257105e 0x175c2ea8bb50186)))) (q (q (q (w 0x25ea061cafb1092 0x152436382e504a2 0x182c29b84470a8e 0x70e1a580c30daa) (w 0x8ae22b86890689 0x98a128c2af11fd 0x95e23a847f0b6a 0xd0a131c5d3137d)) (q (w 0x4240be42af85c2 0xc3e2e4874685cb 0x76218dc8df11e9 0x104c54341d989ae) (w 0x19543fe434f8382 0x1fbc0ef87ca86ab 0xd021aac35500e2 0x26021a0c50d0a16))) (q (q (w 0x18121adc5c10cce 0x7941f7436b826a 0xdac5a0886083cb 0xdae050805310d2) (w 0xdce4318871036d 0xdae1b5839d90d6 0x2ee2192c5bb0649 0xdac43043a78b92)) (q (w 0x189443a436b8142 0x11461bf8ad087b3 0x2b02149c2931485 0x174c239445f86fa) (w 0x1c544ba448b8b9a 0x291c026895a8927 0xdcc0508860892f 0xdac00088668143))))) (q (q (q (q (w 0x12a6050886b093f 0x395c4e084dd0c11 0xdac41185a30b26 0x17dc27983d8895b) (w 0x21b45a8886f0baa 0x51c3ca82b91cae 0x32cc0f484ad0e7e 0xae60f48cb302ee)) (q (w 0x34224807718bd 0xae61b582b907b3 0x28615c80a110d5 0xdac3ff8c8918bd) (w 0xac1b988608573 0x395c40d89ce86e7 0x124c38a85d50bae 0x218405087e10b4a))) (q (q (w 0xdce1b9886b0056 0xfbc388818b0915 0x25cc4c282bb0fba 0x21c41ea81cb0dbe) (w 0xdac433886d10c6 0xac43080a10fc2 0x28664c837310ee 0x21a21b9c0f50855)) (q (w 0x13a215c0a1093e 0x18bc31381b30fba 0x4d427f842b10d6 0x21b443880a110d2) (w 0x2182050c36b10ce 0x1aac557442b8056 0x30bc7ac448b8a3e 0x3b740ea816b00c6)))) (q (q (q (w 0x200c1b588670fc2 0x13cc25488690142 0xae2015c02b10c2 0x3d6436a84470156) (w 0x13cc01584a910d2 0xae64c842b073a 0x11a050c5a11399 0x31a15cc5150006)) (q (w 0x167450e82830766 0xa0e38c81f515f2 0xa0c1b5c2b901b1 0xa0c36780d88507) (w 0x1c408942838572 0xa0e14187ef0227 0xae605e82f11601 0x1ae436185ed0a8d))) (q (q (w 0x80a1cec7030e0e 0x2152215c2830776 0x257c32c8cc50802 0x349c4ea84938e32) (w 0xae421587f5020e 0xd2c14183bb017a 0x111c59141078e32 0x1212141c4e900a6)) (q (w 0xaa141c2830cb2 0x110459142b98c66 0xa0c029825b09ba 0x250431480d48507) (w 0x1bec00d839f041e 0xe7408e837d0936 0xbc4201845705aa 0x110426e854f0bae))))))) (q (q (q (q (q (q (w 0x57438c83e70696 0x3561418053020e 0xdf424d8d891455 0x35412d85a10e0e) (w 0x1c6402982831a42 0x4761b580d5820e 0x47406a8071077d 0x2c9426280188507)) (q (w 0xcac183841f12ea 0x101c21782830786 0x58426182d90dd2 0x167438c83e70936) (w 0x189c27c42d5823a 0x130429980a905b3 0x131450b88e301aa 0x1c6436784750cf2))) (q (q (w 0x3afa195c11d0b3a 0x167438c83b30356 0xb342d7436b8d9e 0x46c382801b168a) (w 0xd0411a86e90a5e 0x91c1838a170bbe 0x25d42798adf06ee 0x57438c832b06d6)) (q (w 0x1b3c2ce80d5020e 0x35614182d5023a 0xcfa083cbf90e05 0x7345d1411d8442) (w 0x1ac39880b2846b 0x18040a787ea80d7 0xa0e151835e8167 0x14dc08983fd0ff9)))) (q (q (q (w 0x156c29d80b28227 0x2ce190863f1e36 0xa8e3f9862f00b1 0x1fc2166c6410fe5) (w 0x1ff41e482cd154a 0x13cc0cd42a38546 0x1f7c31889790d8e 0x43f7860b0696)) (q (w 0x1fdc00481b70fe2 0x18fc15187e70ff6 0x2cc3f7419b8fe6 0x1fb410185550226) (w 0x1f9c1e480090336 0x1552059c9d30546 0x312444c419b87a2 0x9e42f1881e859b))) (q (q (w 0xcae54b889885ab 0x227444c80011135 0x1f2400187ca86d7 0x354017889a873b) (w 0xece079848a873f 0xeee1cf8d151161 0x3044313818509f1 0x139438286b90dd2)) (q (w 0x26841bb81c10776 0x1c54367859d11ee 0x181c3e543779136 0x22c416b83bf0612) (w 0x19cc27c43bb873e 0x1c541dd86270d3e 0x29221ddc4e311ee 0x1c121e1c9130382))))) (q (q (q (q (w 0xf0c1be838d07f2 0x114c2fa85df0dd2 0x385440884f30e2a 0x2f2460043bb8776) (w 0x1dfc23981e50316 0x1b7c0f18c3b064a 0x18bc12883be8317 0x112465b41e391ee)) (q (w 0x128c029841f0ac2 0x83429285b1093a 0x7960f18509086a 0x24143128eb11215) (w 0x100479382650476 0x4401f833f076a 0x836481810d02fa 0x8ac22386271209))) (q (q (w 0x1041d7809d13ba 0x5f40f88411067e 0x8847934041821a 0x10610689030082) (w 0x10204ec26f0055 0x1060da81e30102 0x381c38d8d771ead 0xcfa106c1f50a32)) (q (w 0x1464419422b8762 0x9460f18041041a 0x30542b1851113ad 0x239c1288e370b12) (w 0x158405881d10172 0x83441980fd05c2 0xf640f181e50082 0xd0a020c1e503c6)))) (q (q (q (w 0x212a058c6b30d92 0x111c1a341e58dfa 0x1dc7ac86d50d0a 0x78c1a5820d8102) (w 0x121c1f080e284a3 0x8340ac814d0bf6 0x78c128808100ee 0x4442fe8c5e81c7)) (q (w 0x1b640a68179021a 0x2b22106c1e302b2 0x1e1422d42518df2 0x43422386d50496) (w 0x51c0a58f5904a2 0x8360f180e3041a 0x111c099c1330a91 0x7944d981328497))) (q (q (w 0x44407e82790496 0x1e840bc8261021a 0x78c0ae8411041a 0x183a071c0e30082) (w 0x1c8c0c681338e2e 0x1c5c5ed8614831b 0xac2f086330046 0x1040c681c10936)) (q (w 0x8e0f180e30172 0x4342f081830465 0x8844d98c5e81c7 0x8bc04589f113d6) (w 0x1784011818303c6 0xbd4691418d8082 0x3cd4242411d823a 0x38c08e83af0746)))))) (q (q (q (q (q (w 0x78c011818d045e 0x3f415740238082 0x38e0a684588083 0x47635886c50685) (w 0x3ccc1f582d519c9 0x68c0c78544831b 0x240c1e08814831f 0x8c0388b6483c7)) (q (w 0x83601180b9026a 0x1bb40c681831931 0x26a0c6c023041a 0xdc15484a706de) (w 0x12fc14084f10346 0xde0f3833f081a 0x79c19f82a9031d 0x63438e80368137))) (q (q (w 0x63e6318898806f 0xdc001848d0aee 0x1022001c023031a 0x5143a28225014a) (w 0x5f40bb80331c0e 0xc0fa833f1952 0xe00181f51572 0x8c01bcc631139)) (q (w 0x68e4a28898831b 0x1024106c1c11871 0x60c0d189330792 0xc0c685c9060e) (w 0x1d1459e8dc88307 0x8c29b830b04c2 0x68c60484088347 0x1b7c011820d09b2)))) (q (q (q (w 0x26c31881e28347 0x63c2f585870646 0xcfc0c1802b0346 0x8c001818d0b92) (w 0x26e001868100aa 0x41c25182490d1d 0xc8c1f2872d172a 0x12340e8840b0d96)) (q (w 0x4d41fc871705fe 0x8c29b809b0172 0xc19f8209023a 0x267c0da87448137) (w 0x26c0fa871b0826 0x177a001c33f0006 0x14dc0ad849d04ae 0x7d41d8849b0046))) (q (q (w 0x26e38d8201034e 0x26c1f382b9041d 0x2ae4654800302ee 0x201a04dc18d03ea) (w 0x26c63181079936 0x126c05c83b10046 0x1a0402a40038006 0x5c2001c00300c2)) (q (w 0x337a04dc0030222 0x1e4c04d411d95ea 0x18a4305802300aa 0x9f456988128137) (w 0x4d4001810901ba 0x56e011800109fe 0x2a7a03ac0750055 0x56c0a941838642))))) (q (q (q (q (w 0x2e20c6c0030222 0x22b447382490782 0x60c44c818d134e 0x56c4c9833711d6) (w 0x26c00181110046 0x8e08580348007 0x4840a589b3196d 0xd66e8815d03ca)) (q (w 0xd601a86d919bd 0x26e3d981590241 0x374404d872f0069 0x26e135802a806b) (w 0x27aa05cca270055 0xc7ac848511ae 0x1cbc0a5817901ba 0x7945644035806a))) (q (q (w 0x5746e8803504a2 0x1a1412840358a6e 0x19d424c41598a6e 0x636318802a82b7) (w 0xfbc1ef82b71195 0x5ac0b283f3008a 0x23a0c7c0e7071a 0x8dc14140298052)) (q (w 0x11841e58031088a 0xc6110832107f2 0x7c46987671511 0x1f6a047c1450292) (w 0x1fc20d1c1c50396 0x7a0dac1d30396 0x78e08680fd038a 0x73c00f807b0f6d)))) (q (q (q (w 0x32a40be8145038a 0xa220f2c1c102ee 0x3a4457885fb038a 0x7040f2811103c6) (w 0x1f2c00087c883c7 0x78c084817683cb 0x404742018382 0x73c0f2408f9082)) (q (w 0x534047807b0c22 0xf9c0ae820b0402 0x7040be81e30322 0x20ca03dc1e30212) (w 0x74c3e6408f83a6 0x514047851b03c7 0x23e03d81c10292 0x78c40981091459))) (q (q (w 0x1ec04781c503a6 0xbe43fd407b8382 0x10a41d4862f0596 0x61c65c408f8122) (w 0xb0c0568c8507ee 0x13d403e80bb0182 0x1fac04887f3011e 0xd941af814f02a2)) (q (w 0xc84207812b0166 0x73c3da820b0382 0xf9c08987ef0db2 0x1f60e5807b036a) (w 0x4ac29f83790c55 0xd9401580b315ae 0x2ab40a886010fea 0x1fbc36c807d0ab2)))))))) (q (q (q (q (q (q (q (w 0x72c0da81130416 0x64403d83e70642 0x2daa03dc07b0346 0x14fc30186cd01a2) (w 0xd0c1e585350ab6 0xfe420b821d0642 0x1ec1a180dd14de 0x1f619086d907f2)) (q (w 0x11145718c3103f1 0xc8430086d90062 0xa141f14031829e 0x11140188458811f) (w 0x1b6403e83ab011e 0x156c16c403187ce 0x37403d8165024a 0x2a419083f90686))) (q (q (w 0xefa018c0311036 0x1644272407d9ac6 0x58c1ab408f94a2 0x61411140918d8e) (w 0x23c32c8091015b 0x1f436c881b0e2a 0x24619083f90062 0x1c0c2d086c10159)) (q (w 0x1c5404780910e0e 0xc403e86d91036 0x3d6203ec32107f2 0x282018c07d0062) (w 0x1c4347407d8e2a 0x1664722408f9136 0x6dc44940918b5a 0x2b60458ac88143)))) (q (q (q (w 0x14dc05dc6f904d1 0x1eca089c41f0183 0x6320b1c02f01aa 0x58c3cc8663048e) (w 0x10bc20f827f1c0e 0x44c6b187b0836b 0x107c0da882f0416 0x6d4000879a836b)) (q (w 0x107a089c1130f62 0x3d040c641b58176 0x30720e2c799083e 0x20aa0fccbef064a) (w 0x18c4015875910b2 0x1e640da81c504d2 0x44e0898833083e 0xdd2051c6d90145))) (q (q (w 0x1a32060c7a90182 0x176c46f87b30db2 0x20cc060848308fa 0x1ea403887b102c6) (w 0x3040568f56836b 0x11f40da8d27015b 0x6d606084770906 0x7c18a80dd0aad)) (q (w 0x44c6a38121157e 0x1e743d486cf0182 0x1c43d84121836a 0x44c21887a90242) (w 0x1ea2090c0c10846 0x357456441c580e2 0x7843678abf01ba 0x20cc06081210fd6))))) (q (q (q (q (w 0x44c0da879d0c8a 0x4860e287b10f52 0x108404b8e830319 0x20ca04bc0c10f32) (w 0x1e6c0778223046a 0x27c04b87b30fd6 0x11f405687a90242 0x25e060848308ee)) (q (w 0x1e7404b80311c0d 0x2a42018c7a902c6 0x4d41e2409f826a 0x63627981aa82c7) (w 0xa2a060c01b0181 0x55409a41ab880a 0x6d661c813482ab 0x4d20e2ce170269))) (q (q (w 0xc8423642019446 0x83647e88ba8413 0x380a112c3010269 0x14c418422f8c6e) (w 0x33e06880ce8467 0x4d2068cb530269 0x18e43d241b38366 0x5be1c7816e846b)) (q (w 0x3a5a057c0af0461 0x3b401342318dbe 0x3b617d802a804f 0xaa123c2fd0055) (w 0x874015421f843e 0x92e177802a843b 0xaa128c3050055 0xc240154257860e)))) (q (q (q (w 0x97e12f802a84c3 0xaa134c2f30055 0x2240154085810a 0x22e045802a8113) (w 0xaa03fc07f0055 0x884015407980f2 0x8de11b802a8443 0xaa11cc2390055)) (q (w 0x904015423b8476 0x8fe11f802a8483 0xaa041c0830055 0x99c015423d847a) (w 0x996132802a84cf 0x1faa015c26d0055 0x19ea135c0ad11be 0x9b66df8157052a))) (q (q (w 0x1e741e8812f0396 0x1e24135883301aa 0x2b43f587a9082a 0x6dc018883284d7) (w 0x2b43f584150f12 0x172018c26b0f66 0x1c5c24682ed1886 0x9ac3d980310f3a)) (q (w 0x4843d48e07015a 0x1172018c0c1012e 0xf6c4c2405d831a 0x2b611f861e812f) (w 0x5aa060c08b08c5 0x5a2090cabf01ba 0x484357854d024a 0x10840898bbd0f36)))))) (q (q (q (q (q (w 0x2fb2090c0310846 0x1334090426b8112 0x77c231845d00c6 0x3043f5826b0f76) (w 0x381c089805d1a96 0x11f424184770842 0x224c11e879c8243 0x82c12b870084d7)) (q (w 0x1084060420b82ba 0x399c0898e070416 0x2b636b80ac8417 0x2ee29b80bb0241) (w 0x2b7c70341219cce 0x15c464f803084df 0x9bc08d801f0a5a 0xb42137c20b0226))) (q (q (w 0x7c29680e70ae2 0x1fac08980310236 0x7e137879d0416 0x8bc10c80f114d9) (w 0xc5c1188481194e 0xa6c37784950d56 0xb440b783330672 0x7c2cf852d01ba)) (q (w 0x1054137879d071e 0x1fac0898d3b0f12 0x4843d880310416 0x48402487b0803f) (w 0x7c41980310f12 0x20ca00fc20b0fd6 0x82c3f5800102aa 0x7c3cd81210f62)))) (q (q (q (w 0x41008832803f 0x4843d8820b0fd6 0x48463187b081e3 0x2b40d584208227) (w 0x203408987b300aa 0x109469d8e670c4e 0x1e6c00f80310dda 0xcd2018c79901e2)) (q (w 0x960758167004a 0x3ae130823f04c9 0x95c45f81510e3d 0x2a7c0158b2f0ffa) (w 0x187c03c86c9047e 0x18c436b823f0896 0x3c65b189171692 0xcc089ca1b0241))) (q (q (w 0x44e03f811282ab 0x10b20b7c6ab161d 0x6520d5c51d0922 0x866113812b00aa) (w 0xacc486864b103d 0x7f2117c6d71292 0x11a40be88c304c2 0x2e42198d970056)) (q (w 0x1ff411788be8463 0x88401d80b90462 0x5a2019cf110066 0x18c044812506aa) (w 0xb405c8363121a 0x240436b815d032a 0x22c015403b8652 0x91c01d87fd045f))))) (q (q (q (q (w 0x2d8c01980310432 0x245c31786311692 0x18c413340339202 0x240201dc033122e) (w 0x26a0cac257032a 0x6543fe42198116 0x2d8c019803b0432 0x2f42019c9170c62)) (q (w 0x29f45ff84630106 0x2d2442d8033088e 0x30ba019c9170c62 0x6dc486403b89e6) (w 0x238405c88bf0076 0x4820cac75b124a 0x111c0ca808315c2 0x2d2431880330eb6))) (q (q (w 0x39e2019c91716c6 0x48604d8d0d043e 0x63a0cac6d91b51 0x63e073838d05c6) (w 0x8fc019c0f10065 0x63e0ea818e81e3 0x7563d5861b0e61 0x4ee37483b90275)) (q (w 0x87e1238269051d 0x8aa137c08b08c9 0x1fc6db422b822e 0x5ec0a4803084f3) (w 0x5146e74149930e 0x1ff403887ec84ff 0x14dc12c84f88503 0xf2436488d48507)))) (q (q (q (w 0x2d9c092835d06c6 0xc2142c6d7047e 0x349a145c14900ea 0x155214dc58f0b36) (w 0x5441ae42a987aa 0xbc3f242af847a 0x53415e889c8567 0x32c29642b7824a)) (q (w 0x20c6a588330abe 0x118c27584df00f2 0x179441940cb88ba 0x14a433b42b98a02) (w 0x27042b385690d9a 0x20cc65b86030652 0x10bc2f98a7d0a96 0x306436c88430866))) (q (q (w 0x88430642bd8a12 0x5dc04281fc8587 0x1fc71242d182f2 0xb8e673832c85b3) (w 0x2e215cc2bd0571 0x18c47998cb5047e 0xc9c09042bd9206 0x3b41258227051e)) (q (w 0x48611f802b0136 0xac04d80ed044d 0x20d411f89f88497 0xc9c10f42ed829a) (w 0x215a0cac1950056 0xbbe4218d4b1382 0xcfa179cdbb0291 0xae217ac10d0442))))))) (q (q (q (q (q (q (w 0x44a15cc5091832 0x10142a94113847e 0xbee03f817c85f3 0x93e04e824f0135) (w 0xd741b189cb0055 0x91e123809c85fb 0x239a17fc8c90551 0xf2441980d10586)) (q (w 0x60c1b1835f028a 0x241411f86d70642 0xaf445940d1931e 0x24344c780d105fe) (w 0x6e2068c537033e 0x1d403f8031028a 0x241436b823f01a2 0xdc4818631131e))) (q (q (w 0x34611f802a806f 0x26720dcc38715a1 0xbf404d41e383c6 0xbf611e8079057b) (w 0xebc1da82370411 0x1e411e80b88413 0xa9e153822685ff 0xedc180c0a50815)) (q (w 0x22c41c8034860b 0x164411140358a12 0x175c5b642238b42 0x45416580a6860f) (w 0x113402881ff06da 0x9a433f40518bae 0x2282053ceed0d2e 0xbc44c4115805e)))) (q (q (q (w 0x61a0ffc8af01aa 0x104a0c3c5d70ce6 0x7bc1d242cb83ea 0x6400980308613) (w 0x9e41454013803a 0x35d200cc1f504fe 0xb2c00c8267140e 0x1294009401d84ae)) (q (w 0xa2e178828d0bfe 0x7e03a807f003d 0x87420b40758652 0x51407e84548617) (w 0x8f40a885fa862f 0xfe41de830a82a3 0xc2e01b88f4847b 0x141e7812f04d9))) (q (q (w 0x2424492426d8696 0xd1e2ee8816864f 0x4a136c1cb04d9 0xacc3fe43558b46) (w 0xd5e0f38a368567 0x1d721aec4cf18f1 0x4b4093873705b6 0x8140138127973e)) (q (w 0xb6e07789ab010e 0x7a40458aff0291 0x91e10e82468293 0xb9604581e905c9) (w 0x17e04d805f049d 0x250c1ae8b9d0189 0x93e01380c5839a 0xd9612880890139))))) (q (q (q (q (w 0x22c0fa82451321 0x125c14a8358848b 0xf3c69c82b507de 0x1fc20e9ca4f03a6) (w 0x70c3f342b58616 0x9a411d802a8387 0xd745ce818086b3 0x224a0c0c1cd1b1e)) (q (w 0x140c356436d8386 0x1604269431d863a 0x224c00187e486df 0xde600187f286eb) (w 0x22d21c3c0f90eb9 0x13dc390437986f2 0xb7c1c983f28747 0xe9613687fa8727))) (q (q (w 0xc21d4c5950025 0x4600d8011002e 0x5e483826d1139 0x57a00dc10f0415) (w 0x5ac0b480e1025a 0xe9445e410f839a 0x20f401c412d9242 0x27ea0afc63d0c72)) (q (w 0x26a2051c3130146 0xcd2105cae70b7a 0x31a1d2c3331df6 0x31e00889c118ba) (w 0x35140098603019d 0x1424196811b01ae 0x46e2ee8904819f 0x2bfc1e389870061)))) (q (q (q (w 0xeae0f4832d8116 0xab405e83070025 0xb8c29742ad8e2a 0x22cc2be88be85c7) (w 0x278c3f643b7915e 0x339c53e80ce8773 0x1b3c28489bd0a56 0x1fb2067c0110db2)) (q (w 0xa8411343bd9dea 0x39e473a43bf8056 0x22405c8303046e 0xc0e008825709ee) (w 0xf062d485970025 0x35c216dc2db02d5 0x257400943c394c2 0x4414743c58a9e))) (q (q (w 0xeb600883ac851f 0x11121dac0110769 0x4457643c78022 0xf8600884aa87b3) (w 0x31a21f1c0111381 0x4429f43e58022 0xfce0088e7887d7 0x6a21fbc0110b15)) (q (w 0x442dc41a98022 0xa9600882a487fb 0x17f2201c01114f9 0x4409944078022) (w 0x19600880648267 0x26ca011c0110045 0x4418444098022 0x65600881948613)))))) (q (q (q (q (q (w 0x482206c0110cd9 0x4410f41218022 0x460088208843f 0x20c04e8bf308d1) (w 0xf8c11942098062 0x81e38a80bd040e 0x6b2032c0650c11 0x3fc00f41ad888e)) (q (w 0x1463398050881f 0x5ec0bb80fb003d 0x137c220826e8823 0x4f409c872a8827) (w 0x2284129891e827b 0x1c6c351830884a7 0x89c59e82d88613 0x1d415e42d9860a))) (q (q (w 0x1d636b823f06c6 0x91200dc0ff0035 0x16241d942458e36 0xece0a2801e860b) (w 0x2160f9808505e5 0xc20f9c4e10025 0x3842041c08300f2 0x17143864415892e)) (q (w 0x13e448f44178cd2 0xdb61b688b6883f 0x249441e80d51171 0x108631e86390072) (w 0x23021cfc39f1161 0x7fc4794423840a 0xe7e1cf890083ff 0x37407787b911e1)))) (q (q (q (w 0xacc06a87fc884b 0x2a743648aac8567 0x95c05c826702aa 0x172c0184155847e) (w 0x3c607888a884cf 0x8d2214c23f1291 0x24cc2ba84af0582 0x29cc31a848f12fe)) (q (w 0x28ca160c6df0b92 0xc22215c3990ca2 0x9de38d869f04ee 0x6be0d781b11265) (w 0x22dc4598aab1291 0x35e448341b18696 0x167415643098c72 0x19bc1ee8984855b))) (q (q (w 0xc543b28128885b 0x23e04788a88253 0xa4e1c5829316e1 0x1b640a7832918e9) (w 0xea62d383a8885f 0x10c6481802f122d 0x110648f811b102d 0x23d2222c5c90b79)) (q (w 0x7fc473439f873e 0x1194288808288a7 0x2d440c680c30a8e 0x293a061c4470daa) (w 0x30ba20ac3d1082a 0x240c22bcb51031a 0x2243e7445991ee 0x16444d445988b2))))) (q (q (q (q (w 0x164450445b9162 0x227222ec91f116e 0x26f2230c8b302aa 0x118e2f380dd0ae2) (w 0x1f46a786750759 0x1034460446d8e2a 0x111c57082050106 0x11ce00288d1118a)) (q (w 0x117208ac0d50229 0x11021a6c34d181a 0xd3423ac18f036e 0x118c0b2434d88e6) (w 0x4942db81cd08c7 0x20a23bcbff184a 0x11f611f81211436 0x1a04606884916c2))) (q (q (w 0x22bc02c88988907 0x111435383a4890f 0x1724332870d0e26 0x3a6404884e512a2) (w 0x95c38b88071c52 0x1a1a048c20f00b2 0x1b043598e6d075a 0x25ec2ec827b02b6)) (q (w 0x3bc04888091556 0x11dc606848700ce 0x22a213dc447041e 0x9ec45f8155181a) (w 0x9ee1a68483041e 0x309409285b708c5 0x6dc13d446397fe 0x14c799427b88e6)))) (q (q (q (w 0x21242188b6088ef 0x120e340862f181a 0x118411982570185 0x111c241820f181a) (w 0x13f40468db08467 0x109c617851d00c6 0x114c02e818d01de 0x8cc486805316a2)) (q (w 0x16dc50a405d888e 0xf4452782cf0452 0x1d3c1e983f0811b 0x1bc0b78ee305d6) (w 0x5ac39d8045004e 0x21c07782dd02ca 0x1bc0ee845880df 0x1a04317847711d2))) (q (q (w 0x227420180ca80df 0x2ffc0298c2508ee 0xb6c0b240cb888e 0x23c448584250396) (w 0xa9423680128467 0x203c44c82cf96a2 0xb3c40a42db91ce 0x5aa167c903113e)) (q (w 0x21c0778165024e 0xb3c093c1cb06e6 0x32c239823305b6 0x63c046806f01e2) (w 0xd3413d844700ba 0x77c768405d88e6 0x250c6d88a99004a 0x23b42a8831d024a))))))))) (q (q (q (q (q (q (q (q (w 0x241c68f8c2509fa 0x1b5418a84470b6e 0x246401c87a30842 0x11cc02e863d0c76) (w 0x237c116845a80bb 0x11cc0db805d1202 0x50a037c05d11f6 0xc4041844b1322)) (q (w 0x32e367864b070a 0x32c472812711ed 0x23ec239818f1022 0x1bc1cf88f511f2) (w 0xa1202ec05d1202 0x107c631808f160a 0x174141806f8a6e 0x266414c8a2a80bb))) (q (q (w 0x23ac10988168197 0x49e06e80ef01ce 0x142436784e719cd 0x7346c780c48287) (w 0x2ec010814311d6 0xfcc48282af085e 0x11cc45b845d022a 0x2ee29b88a1123e)) (q (w 0xe2c1ef86570881 0x49c065896f0176 0x2ee13a8291123e 0x18c20681cd1139) (w 0x494029816502ce 0x100c40340c597fe 0x3740738abf138e 0x31628486cf018a)))) (q (q (q (w 0x19c44f84311169 0xe5c19c821711d2 0x39e1f9835e8197 0x224c44c824f0121) (w 0x17240e68cad02d6 0x19941d287128123 0x24411f85d90146 0x7342e48165024a)) (q (w 0x111c065827504e2 0x24629b84730176 0x1c640f7818d0515 0x224c4038b511a42) (w 0x30c45940a3913a 0x8fc05686c901ce 0xa4406580910146 0x24605d84470daa))) (q (q (w 0x2440778153090d 0x28e1c581568123 0x17405d80c50122 0x30340784091981a) (w 0x24602e80bb0122 0x39c19480830241 0x226c36b823f1162 0x303412c82910146)) (q (w 0x176048841f00ba 0x24402e806f1201 0x172c2b880ce80bb 0x50c60c803114e6) (w 0x604475406f8a12 0x117408a890500de 0x14dc01c805d116e 0x11d460688a111a2))))) (q (q (q (q (w 0x14dc606803911a2 0x136026825c80df 0x7ca048cd570a55 0xf0c44f40a389da) (w 0x11143ae40ad81de 0x3e405dc4db0962 0x7341d386350302 0x3c24056857b0ae6)) (q (w 0x14dc01c889901de 0x32b405d40cb8846 0x17245ce818101f2 0x3c240e683a70c6a) (w 0x32c16988af01de 0x2ee21185370072 0x96c2ff84931659 0x2d442b88543031a))) (q (q (w 0x224c44e80ad0e32 0xbc79240ad81de 0xbc0e188b2805f 0x31405d8453015a) (w 0x2b60f08462805f 0x22740c784030121 0x14c36780ad1192 0x24629b80390a12)) (q (w 0x14dc056c039036d 0x17401780910846 0x23c205dcc0d00de 0x7b46df8eb305d2) (w 0x203c47387c9151e 0x72c14f8386818b 0x1dec22880c50197 0x108c29b8039031e)))) (q (q (q (w 0x13403540e78122 0x77417386bf02d2 0x3bc07080c500da 0x108c0c780bb01ce) (w 0x174037802f0122 0xbe60685370072 0x13644f80591169 0x31205dc6330c62)) (q (w 0x24443f865701de 0xe2c16f8ded07be 0x303402e806f0176 0x26b402e402f805e) (w 0x116a017c02f00df 0xbc20f82590c66 0x6da048c05d181a 0x31646280bb91f6))) (q (q (w 0xc43bd81970f95 0x192c2d286cf08e2 0x231447d818f1022 0x7040c280b681cf) (w 0x5d403586c70682 0x39c06e80e117d6 0x192c23880310086 0x20442d286d70d9e)) (q (w 0x10e46288fb031e 0x3bc0438ded0195 0x31447a804311ca 0x174606889b0122) (w 0x107c12c88fb118a 0x33a017c06f005e 0xba021c80709ce 0x189c026405d8c52)))))) (q (q (q (q (q (w 0x1760178c0d00ba 0x33c09280d70751 0x1b64284819119e6 0x1be0b1803880d7) (w 0xa4c1f7837f0251 0x140af83d112c2 0x784043c3710696 0x306444f40918a6e)) (q (w 0x10c1ca85cb0062 0x2440c786270a12 0x10c1ca8266816f 0x2dc002806b1832) (w 0x174048806f0a12 0x108c0db4043805e 0x244037804300d7 0x21a021c02f00ba))) (q (q (w 0x40a043c1e107d2 0xbc02e806b00e2 0xbc043806f0086 0x58c47d404380ba) (w 0x5bc74e8a8080bb 0x18a4026406b81de 0x3240d5404d8c4e 0x1d4c392877703aa)) (q (w 0x1ae077806b0e9e 0x241a026cc0d0099 0x1c40ff40878842 0x2460cf839f0002) (w 0x32d405bc05311d1 0xbc31380430c16 0x9c022806a818b 0x116077816502d6)))) (q (q (q (w 0x189c02680c50396 0xbc31380a9005e 0x231402988c0809b 0x1ae04f82051192) (w 0x10c035862d0099 0x2c7c0174043805e 0xc944d4402f8086 0xac401c8ab706de)) (q (w 0xb040e683a706ba 0xbc36f8473181a 0x12618480488087 0x10e01785e10086) (w 0x94404480a30129 0x1ae68e820a809b 0x22d432382570d35 0x1ac1cc842b1466))) (q (q (w 0x25fc266820f0cca 0xe9c192858115aa 0x73453985c90c6a 0x1b7c70089450072) (w 0xbc34a802f0086 0x1262f080488087 0x10a012c9570049 0x2272021c02f0092)) (q (w 0x241445988f508fa 0x18bc05b88f68093 0x22402680c680d7 0x228440387c116a2) (w 0xc3457080ae809b 0x1344878b51088e 0x22c2026c68111ee 0x7040e4804d06da))))) (q (q (q (q (w 0x1ac562862f008a 0x10c0178c0d0092 0x95c507404588e6 0x22dc06188b0809b) (w 0x2b1413b880680d7 0xb412b88a10556 0x303402484f300d6 0x10c0178045041e)) (q (w 0x59c0d7816a808b 0x22c402988ae8093 0x27e155802d012b 0x201c35081ef0515) (w 0x13cc01682570e36 0x29ec313821a8147 0x18c0138469084e 0x1d743a8804901de))) (q (q (w 0x3bc06d842d0372 0x83c4c78c0d013e 0x10c01780450c52 0x10e2238ef2804f) (w 0x9c31c80970071 0xa144874027805e 0x10f40ed862f113e 0x1d8423d87ad0e62)) (q (w 0x209c012837b0ec6 0x141c1eb83dd0f46 0x174463186ab0836 0x4c436f8d9f16a6) (w 0x55a013c02f004e 0xbc0138045871e 0x9c0298c12804f 0x2be319809e8093)))) (q (q (q (w 0x2b1430e8153013d 0x11c45840b7808a 0x303402280ae8187 0x17fc1468354815f) (w 0x1c6c403854303de 0x83c2798f43005a 0x2bc3198c0d01de 0x9c02280b70186)) (q (w 0x43a022c049005e 0x18c446684db00da 0x29cc2c085750b92 0x3c943198635095e) (w 0xbc0138c0d0072 0xb445a4045808a 0x10f431981da8093 0x1d8c23d87310f5a))) (q (q (w 0x1e8c413866b0ec2 0x255c28383d707ba 0x367c5a985d1004a 0x9636f8cd90262) (w 0x1b62e785b30901 0x1140138025005d 0x941de8a2e804b 0x73c1c487e4804f)) (q (w 0x22404187b515c2 0x1fec3fa84470076 0x943f98627004a 0x7bc178824c805f) (w 0xbc3f380458e36 0x1fec2798053004e 0x1143ed4027804a 0x9c1c7839b0fce))))))) (q (q (q (q (q (q (w 0x9e01287fb09e6 0x9401386950fe1 0x5544a287e4805f 0x9431f80250fe2) (w 0xbc3f380270ff6 0x9e01287ef004a 0x943f383d507d9 0xc1c03e8012805f)) (q (w 0x1c5405e85a5075a 0x1f6c1c6802e808b 0x1f9c16b8269008a 0x943fe82b3040e) (w 0xbc68c87f0805f 0x943f787fb004e 0x3a641d482e2808b 0x18fc28486cf17fe))) (q (q (w 0x1f6c057cd5f0fda 0x4a05bc0250b92 0x16ac09d81a91662 0x31620e87170d9e) (w 0x2eb419d82171be9 0x125c5158a43074e 0x1fcc06287ed1baa 0x1f942e483db016e)) (q (w 0x1f9c12b80590e2e 0x1ff43fb8009008a 0x1fec013802f0fe2 0x2ba022c0250fde) (w 0x1f9c12b87170b92 0x1fc43fe87db071a 0x1fbc3fd8027005e 0x6da022c045004a)))) (q (q (q (w 0x1fc43fb80af8012 0x335205bc025005e 0x2eb409c82bf0c4e 0x375424b895b06e6) (w 0x1f943f987ed07b6 0x1f9c12b8059018a 0x1fc402285c9016e 0x1fec01387fd005e)) (q (w 0x274c01287ef0012 0x10cc0184027804a 0xbe04184691696 0x24c044822701d5) (w 0x73c0d181a50f6a 0xa6c35b80d30382 0xd9c1ea838f07de 0x2cc19487e71e22))) (q (q (w 0x1f9401686d7047e 0xbc007801515ea 0x1a0429b87f103d6 0x9401382590ffa) (w 0x1f940a080cc801f 0x9c00785c10852 0x94101400f804a 0x3e012800f0fea)) (q (w 0x275200ac13f0269 0xa02007c025001e 0x3c640074027826a 0x1fdc0db400f804a) (w 0x5b46198230804b 0xbcc15e88ff1082 0x8fc36b808b05da 0x23e2049c00f008b))))) (q (q (q (q (w 0x24e049890500a6 0x23fc420803f08d1 0xbb410c82bd0616 0x3c36b823f0116) (w 0x205c2138304816f 0x914045846912f6 0x23ac48e86030292 0x3c04980b7120a)) (q (w 0x196405340938696 0xa9438a84f3078a 0x241448e814d0db2 0x3c05b841f123e) (w 0xbb447b40938126 0x18bc340800f090a 0x66c45840938126 0x24185889b048a))) (q (q (w 0x29e007809302ba 0x104c0ac89891b2d 0x22c1fa8c250076 0x29c48040b7801e) (w 0x24c05b830b06ee 0x66c06140a7801e 0x574004830b1136 0x27b457f40b7801e)) (q (w 0x2274562819b1026 0x111c01d8c5f11ce 0x22c0ae8009016e 0x29e04980a7001e) (w 0xc2c48083bb073d 0x143c15b897c816f 0x111c01d89c905de 0x3c04580a7016e)))) (q (q (q (w 0x23fc22b890a814f 0x29e007808b014e 0x3c0ae80090335 0x30c4db84408187) (w 0x91402988b711d6 0x241447c891d1142 0x24e049800f014e 0x23dc053c08b08ad)) (q (w 0x18bc340800f1e66 0x7c1ab8030818b 0x7e20881470296 0x18bc48780c50125) (w 0xa9c00e40938126 0x95c38d82790596 0x316045803a803b 0x3c0ae80090551))) (q (q (w 0x7e00f800e818f 0x24c0388b4101e1 0x7940e783f08193 0x3441ea82d704c2) (w 0xdac03a8a8900fe 0x429b80c911e2 0x1fe049800f006e 0xdc03a8145005d)) (q (w 0x7444940c9801e 0x32600780370192 0x32445380191179 0x2e2064c00f006e) (w 0x132c11f80750766 0x1fc06488f106d6 0x3c01b80010a6e 0x29144b040758126)))))) (q (q (q (q (q (w 0x24c06180710696 0x7600e800e80ff 0x1fc00e8af5117d 0x1c403a800f006e) (w 0x24c03883690126 0x6fc3ad401d80ea 0x1fe04985370186 0x23c403f82450995)) (q (w 0x429b8075003a 0x76049800f006e 0x1a045b18b410125 0x309a03ac09300e2) (w 0x5b418884330632 0xaf401582a1112e 0x64042821905e6 0x1fe04586d7047e))) (q (q (w 0x2f2c00d82410495 0x22c03f889304f2 0x1fe340800f006e 0x1d403f8af516c5) (w 0x74340809300e2 0x400e868116ca 0x76049800f006e 0x3c0bb840f02f5)) (q (w 0x745a0841e80eb 0x228203fc0930a6e 0x1fc45b801915ea 0xdc00e81f7083e) (w 0x7600780930a6e 0x226c47b862f0089 0x10cc0ac4037801e 0x22c22383f50182)))) (q (q (q (w 0xde0078037008b 0x6c0a6811302f1 0xc9c0db407f8ad6 0x574004803700e2) (w 0xf9c305801d001e 0x2160e9801c806f 0x57419880290665 0xafc5d54029801e)) (q (w 0x57c014837f082a 0x34441498a35092e 0x1454305801d12b6 0x323401b83d1062a) (w 0xdc305801d07a2 0xde0f387748053 0x742e082851125 0x30e0148c630c16))) (q (q (w 0x22c0908037020d 0x3c631860b003a 0x1c463180f10186 0x7e0f3801e8187) (w 0x32630589450039 0x6c297857105ed 0x351c28488090e5e 0x3c45f88b10d9e)) (q (w 0x30c014860b003a 0xafc11a40cf8192 0x1c5c16c809c81b7 0x2a070c00f04ae) (w 0x23dc48080e10c5e 0x32406780450116 0x33e061800f0696 0x1fe458807f1125))))) (q (q (q (q (w 0x11404581211135 0xa406180cf00fe 0x7140274029801e 0x22bc45884ff0366) (w 0x57400486df0336 0x31da022c909001e 0x9f40728e5301ea 0xedc45884ff1516)) (q (w 0x1b7c0cd8417115e 0x57400486ed008a 0xd42022c5e1001e 0x1143ad805d010a) (w 0x116014860b003a 0x1e2c09285b70e8d 0x6641e6850f12fa 0x111c0458c5f1392))) (q (q (w 0x13e0148045001e 0x13c223808d1091 0xf6c5234045808a 0x13e12b802b0452) (w 0x34ec10882410135 0x372406e80fb066a 0x13c005831502e6 0x1fe022800f0116)) (q (w 0x76410883650739 0xc54079857f066a 0x3c045804f0016 0x1d6c022860b003a) (w 0xa463188e50192 0x1fc092830e809f 0x1d6c02781c703ce 0x182c00e800f0192)))) (q (q (q (w 0x366a027c0450052 0xa3c4a8847f0312 0x3b42008c6d09f6 0x27411d83fb04ae) (w 0xfc1ab81f10136 0x6640608c5f02fa 0x1a1422389c90c42 0x3c022804f0116)) (q (w 0xa4305801d0bc2 0x224c6638898807f 0x1704014803f050a 0x22c2022c60b003a) (w 0x1163058045018e 0x1d6c03781b706a1 0x3c0ae8009008a 0xa4305801d007e))) (q (q (w 0x3c0458120808b 0x5740048122809f 0x228c3ad806f801e 0x74027868f1132) (w 0x11401f80290c16 0x57400480a0808b 0x3d44290404f801e 0x109c02783570656)) (q (w 0x111c62f88990182 0x14dc01c808b05da 0x74014803f008a 0x1d2014c00f0c16) (w 0xfe00782f30766 0x47200dc01b02f1 0x1c40148b490052 0x9ac1df8218808b)))))))) (q (q (q (q (q (q (q (w 0x1de41ec817901fe 0x3c014808b0696 0x6a027cb41008a 0x2c17f877907b2) (w 0x70461e88170c52 0x17040458037007e 0xa402780190616 0x1c45a4800f008a)) (q (w 0x6601485390052 0x5600a8af51131 0x228200dcaf506d5 0x170400a802918c6) (w 0x5600c801b0032 0x5600a8c63011d 0x246400dc06f11d5 0x170409f88ae806f))) (q (q (w 0x6401480370d2a 0xc2c5a084ca806f 0xde0078019006e 0x174007815d015d) (w 0x6401b875b06a2 0x5245678288807f 0x1d6c1a8803f033e 0x3c00a8019006e)) (q (w 0x246400d801c806f 0x5c200dc0190052 0x170409f801b0032 0x186400a401d8036) (w 0x74185801b006e 0x18a402c401b801e 0xdc00d875b083e 0x14e40148019002a)))) (q (q (q (w 0x9840f140158052 0x66485826505ae 0x2400dc15f036d 0x5429b800f02ba) (w 0xde0148cb4803b 0x205400a83ab001d 0x14dc0498627006e 0x854567801d002a)) (q (w 0x1b3c01a401d8052 0xaa01ac015001e 0x18a410782571bae 0xf6c007808b07ce) (w 0x7c00740378b92 0x357c475401f802a 0xdc48f8817006a 0x7400f80290b92))) (q (q (w 0x91465a401f928a 0x18a4107800f0052 0xf9c00a85370126 0xa466f801d003e) (w 0x1a5c2f88d5a803f 0xf425084850f32 0x27242338237141a 0x6346e982bd02f2)) (q (w 0xa404583c505fa 0x1b64007814d12ba 0x17840498627003e 0x21ca01ac0150a6e) (w 0x268c106836107fe 0x65404e8565046e 0x374c36c82570826 0xbfc0a6808b02f2))))) (q (q (q (q (w 0x3c00f8029090a 0x5601a801d002a 0x6da00ec077001d 0x1b5400fc9051232) (w 0x152423284bd0aca 0x18b40ae80090892 0x74007814b002a 0x142450c890e8053)) (q (w 0x52c00a862d0c62 0x7a40144035801e 0x5ec0bc80350a46 0xd6007814b003a) (w 0xde00a862d04a5 0x3c0ae8009003d 0x24440db8902803f 0x18c4007815d0012))) (q (q (w 0x6b435d403d802a 0x51c018803d002a 0xfe01a800f02f2 0x2040188685003d) (w 0x11600a862d001e 0x23ac01b89b7068d 0x20401886851142 0x54316800f00a6)) (q (w 0xfe01f8035008a 0x13e04086850061 0x205a02cc1ad02b1 0x228401b811b1386) (w 0x16201bc0150c5a 0x178401b804f809e 0x37401a800f007a 0x18b400f4035807e)))) (q (q (q (w 0x12f42b2401f802a 0x7c2238c5708ca 0x2e1200fc029008a 0x13c35d401d803a) (w 0x1b6400a83c5003a 0x1b6400f800f029a 0x7601a800f029a 0x7600e8f430029)) (q (w 0x15944ee84370339 0x340a583f507ca 0x52006c4470daa 0x221c481401f8d76) (w 0x2ac26684f70f9e 0x7c342800d0062 0x18cc0058631001e 0x13a006c01d002a))) (q (q (w 0xa2c34c801f915a 0x69c38d84f30bae 0x18cc005800d03ea 0x3600e8015001e) (w 0x9fc6548aff0061 0x2a200ec1e70216 0xa600a8631001a 0x54318800d11ed)) (q (w 0x22d201bcc63006b 0x227c00e803d9682 0xd46508815006e 0x3c3188029122e) (w 0xb401e401d802a 0x741858037113e 0x3c0148917006a 0x543188633001a)))))) (q (q (q (q (q (w 0x4037830a803b 0x244405488f70eb6 0x34318801d11d2 0xc2006c00f002a) (w 0x1b54397844d0ffe 0x560a682f8801f 0x7617081050689 0x3702014c00d0455)) (q (w 0xd6c5008dc3087e 0xd609b806d0b82 0x5200ec00d0039 0x5600686d90222) (w 0xde00680530571 0x343f780031161 0x1bb41668926807b 0x1160068344807f))) (q (q (w 0xeba027c00d0685 0x3419f4059801a 0x1b6006811680bb 0x412037c00d01f9) (w 0x340864075801a 0x1fe006811880ef 0xfe2040c00d05c1 0x342024085801a)) (q (w 0x24e0068320811b 0x126a04dc00d0645 0x3420c40a1801a 0x30600683b48157) (w 0x10e2061c00d0869 0x3421d40c7801a 0x33e00683c68193 0x1232070c00d08f1)))) (q (q (q (w 0x341d040e5801a 0x3ae006824281cf 0xf2a076c00d07c1 0x3425940ef801a) (w 0x3ce00684b681e3 0x131a07ac00d0985 0x3426a40f9801a 0x3f6006850081f7)) (q (w 0x144a07fc00d0679 0x3429e4103801a 0x41e00683ea820b 0x158a085c00d0aa5) (w 0x342b7410d801a 0x44e0068582821f 0xa1a08ac00d07ed 0x341fe4117801a))) (q (q (w 0x46e006829c8233 0x17aa08ec00d02c1 0x3422a4121801a 0x49e00685fa8247) (w 0x11aa094c00d080d 0x340de4131801a 0x4ae006812a8273 0x47a099c00d0265)) (q (w 0x34030411f801a 0x156006805480c3 0x1342025c00d0095 0x342fc413b801a) (w 0x5060068336827f 0x442084c00d0211 0x341d84111801a 0x40600681008287))))) (q (q (q (q (w 0xa0a2c00d0491 0x340204003801a 0x52600681d08083 0x60a058c00d0161) (w 0x341104153801a 0x1ee006807a82ab 0x38a0acc00d0439 0x3417a40e3801a)) (q (w 0x58600682e482bf 0x8f20b1c00d062d 0x341234167801a 0x546006815082d7) (w 0xb0a008c00d0021 0x341bc416d801a 0x36006837482df 0x1c9a04cc13d0131))) (q (q (w 0x1c444c284b901b6 0x2fc406540db8dbe 0x1b7c1ea81cb11de 0x4f60a1804e8197) (w 0x1e5a0b9c09b051d 0x2fc0734175879e 0x1f9a05fc5c9074e 0x6840be4025804a)) (q (w 0x3fc20983c082f7 0x3fc2b8892682fb 0x4e4098817a8303 0x5f435d872f001e) (w 0x3fc08885090782 0x60417b88088263 0x9407f85710262 0x24840db4025800a)))) (q (q (q (w 0x960028025117a 0x1401280bb1161 0x241422684c8804b 0x193c40980f70782) (w 0x2dd45e287430b6e 0xf4436f8933149a 0x2ee48180ff0ae2 0x2644828021001d)) (q (w 0x104c1e889070c5a 0xe441c08bb70eba 0x2564409892d02ea 0x3fc05d812b1a8e) (w 0x242c3f889070a12 0x9444e88f51166 0x6dc473400f800a 0x1400788ed115e))) (q (q (w 0x8646f88a8801f 0x1446f88a3036d 0x26646f8892804b 0x22ca05dc00f004a) (w 0x3e00780bb002e 0x23409080ef0061 0x2b61a580ac8177 0x5442b880f90a5d)) (q (w 0x2b400480eb17f6 0x2603d808d0a12 0xe400488c1036d 0x55402240098696) (w 0x3a056c08d00fe 0x23140db40098012 0x3c1a580390012 0x1d40a781228013))))))) (q (q (w 0x24c0a880ad0062 0x23d207bc6d9011a 0x3c00488e7006e 0x3dc07587e68013) (w 0x22bc45988b1002a 0x432004c00f0012 0x3e0bb80d70342 0x3cc01881a105f5)) (q (w 0xf04007814b028e 0x3fc0888509011a 0x3f4018400f8186 0x3c168814b028e) (w 0x244e986330222 0x1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100207189),(1,1581209),(2,1491011),(3,436899747228819481),(4,1008911877164154964),(5,16107708528),(6,100059853537304),(7,67707778957743208408973336),(8,1107991623890296872),(9,14631420108),(11,1008906378532102169),(12,4543670796881993544259235144458280),(13,53332085850177),(14,134154714120339),(15,1085494518890553497),(16,1135007169977786393),(17,1099002018432000153),(18,100062068219929),(19,83571205922840),(20,117110941712541),(21,96768164429864),(22,123708011634800),(23,8892371098751279972392),(24,9798992004),(25,138550747381884),(26,37783101264014816370294809),(28,7181353014),(29,1085494518890553480),(30,117653516058648),(31,7822239211111018143798),(32,134153036308627),(33,633898146418155672337827627184),(34,134152365310100),(35,1013427578131193942),(36,1013410528989315136),(37,123709353992345),(38,8892402623948336406568),(39,134153036513428),(40,77380144826435018595885209),(41,15101255893),(42,12953510000),(43,122060220211335),(44,12953559213),(46,12617810068),(47,8486398590298805567528),(48,16107708599),(50,9335065932723656491216),(51,53332018438169),(52,131949717749847),(53,68009161362461640832122905),(54,14295474325),(55,10268876947),(56,16980287575),(57,132504439890055),(58,14295408787),(59,10268876933),(60,9195020328),(61,12281454625),(62,1139543211977056444),(63,14295408773),(64,1466515),(65,9799016488),(66,2072821),(67,68176902357078),(68,9731907624),(69,10268778536),(70,2007253),(71,117659959001142),(72,1139528361791193152),(73,1499315),(74,1013415475046678592),(75,8389509175),(76,864791190523346969),(77,1532083),(78,96768030212136),(79,8301539283612201386038),(80,16980123837),(81,596755108945875823391920160796),(82,12819284141),(83,1040455223410368552),(84,16980295780),(85,139100503122053),(86,117109934825512),(87,58280626364440),(88,15235252372),(89,860288144343277592),(90,46731190542358),(91,8892294497969222975574),(92,1085473624209555496),(93,117110606282886),(94,1153060607929049303),(95,307041169856045287854313947180),(96,12953559214),(98,8892371098751414247464),(99,134152365383828),(100,76171329511625752029921428),(101,37782842955543044707131417),(102,1040383196808011798),(103,16980091054),(104,1040432131048800296),(106,139103321989175),(108,117661971939383),(109,2535578529856187884591155213951001),(111,12885745728),(112,16442687572),(113,1108003718115483801),(114,139101174423700),(115,37480611392548597035008028),(117,53332085645337),(118,117109935161501),(119,134153036513413),(120,120960709206173),(122,1153060609606779073),(123,968391030759415848),(125,1098976175882158228),(126,14430150789),(128,131951932645510),(129,140754468692125),(130,16577429668),(131,1139548706716352662),(132,10537345173),(133,1108019661033881748),(134,16577429652),(135,139099228053657),(136,14295441557),(137,16979828883),(138,1153060607593136300),(139,1153060609002799291),(140,1153060609002799278),(141,123709488275613),(142,14765695123),(143,138552827977852),(144,14295728275),(147,118209782268054),(148,1107994922022281365),(149,16912449560),(150,1080969473886650423),(153,139104395731104),(154,8322211925),(157,1139534415213011097),(158,1098984423897145492),(159,123709756711065),(160,84122639843412),(161,12953559197),(162,9335137985368414650423),(164,139101174382740),(168,118209782013992),(169,127005875183751),(170,11074052136),(171,4362567705),(172,11611185192),(173,1085494518219137190),(175,103364361756712),(176,123705595469864),(177,9076897068139576238227),(179,139100503253032),(181,132502762094632),(182,959367336212602920),(183,6711410712),(184,14227923028),(185,12013912236),(191,4612163436276135419929),(195,1085494518890553551),(197,37782843009592837372649489),(201,138554371711148),(214,127008694263941),(216,67706930272358350992179240),(218,436900846740611104),(219,58280626372673),(221,8302003220901925413017),(251,1035951623716372582),(252,170161456337580558466008478801594526564384),(255,1013426472713093184),(256,53332153114649),(259,1139543211977138352),(260,8892344050210984476712),(263,16107044928),(266,15436611648),(268,91270472212520),(271,132503634845736),(273,1139534415615680718),(274,508962289740341333),(278,14362222678),(279,96768164569128),(283,100617059360808),(284,96218475716648),(285,127005338427432),(287,127005875298344),(288,127004801294376),(298,7821982483390122090521),(299,132504104607784),(303,97317987590184),(305,33854018585813373099032620),(308,132503030849576),(310,58278478798873),(311,114362498097192),(313,1085491219885858916),(322,1040432125545472040),(324,1013427578130890780),(327,12483674284),(331,16979361879),(333,8302030245798761136152),(337,869299743725125656),(338,123709488226487),(341,1013409977488539702),(342,9335137992517187461333),(345,1013416029232005144),(346,123159664394264),(354,7933050311282242281606),(355,302091223272154688574290493472),(358,9298113876332685008950),(362,1135023664799686749),(384,9445602263833681199277),(385,77380587593311189564792872),(388,123153691795543),(397,1008923970046976025),(399,139102583947364),(405,7822239228153448603702),(406,968361891352223784),(407,8855477600157494141094),(420,7896071240446439505981),(423,77378189223827284806606873),(428,1085494515534463016),(437,963886880704430134),(443,76473450434696401502257238),(457,562985690569449504),(465,1085494518218956945),(468,139103053717710),(475,9298167936027263213632),(476,9298113859840010592280),(497,119861197504711),(498,1040453574142902404),(516,118210855846020),(526,1139543210634780829),(527,126458199507046),(535,968380035039068307),(536,869295341718765664),(551,1013428127551135879),(553,954831297166606400),(555,127008694263944),(559,103914653884478),(578,1966310),(583,563017030140936269),(602,16039731225),(613,1013427578131185728),(620,563003285574426656),(621,277330608654923736974124138512),(627,14831853593),(676,122060220711062),(688,8265109703064537825376),(735,138003139313814),(772,121510263652550),(784,116561521320072),(799,15436283928),(801,68725584339004),(816,131957301805228),(861,1884201),(915,3691298841),(932,563017030409134125),(941,138552828133500),(958,3691397145),(965,127008492937426),(975,68725987008559),(1002,4612235513113439019028),(1006,68726255427661),(1046,1108003719121903763),(1054,67077591801911),(1056,824242854582845526),(1060,16107700288),(1063,9224480056518964297906),(1099,7084373967159050666048),(1135,6510010393),(1143,563017027993190445),(1177,8389378110),(1187,7564052382712138514580),(1193,60477300727830),(1199,1085494518890553540),(1209,4362469408),(1210,1153054010859307228),(1214,127008023134358),(1218,8389509182),(1222,68725785501751),(1234,138553901154345),(1236,262470492037476332793191841836),(1238,16912449577),(1247,33854018585804027250196524),(1258,16107372568),(1266,30238516125704),(1293,118209782268051),(1309,6510092336),(1311,119860593524836),(1330,9445868005352512290988),(1337,6510313497),(1348,7822243730107432730708),(1354,53332488675360),(1382,7822122132367738052740),(1396,68725181480989),(1420,5839003703),(1440,8389320769),(1444,16913318012),(1448,127008694296791),(1456,16107618358),(1457,16913399932),(1458,16107864148),(1466,68723839262749),(1478,34088551858201),(1481,6308683801),(1499,3691388975),(1507,68727060865116),(1508,8187682863),(1510,6308634671),(1521,15033098307),(1523,6308765755),(1527,67076719501344),(1528,68723839295520),(1530,105565330792512),(1533,6510313504),(1552,1004416529646256264),(1558,68725986557981),(1564,563003286044188704),(1585,712759),(1594,9076667379610442629270),(1613,8389402653),(1626,15436873824),(1627,1108003720128938134),(1630,127008023118020),(1634,1153054011597529264),(1653,68725181521949),(1670,1040435979809603750),(1683,981897982155882520),(1695,563003285574262839),(1698,139102651064525),(1708,563003286044024861),(1709,122060220588179),(1711,53332622876701),(1713,5839003673),(1759,4362469401),(1772,3505174142069145731110),(1787,954871983392366728),(1791,68725584339012),(1829,1153054009718079599),(1831,138554371514540),(1842,12885827648),(1866,1157557610485874752),(1868,1153054011261837488),(1873,8264843990133075779605),(1879,9076883578784056729766),(1890,7822356348138817650820),(1898,423386199433338905),(1916,20605184107795874617124120365495451668),(1928,132506654990502),(1934,819738700904308760),(1938,15033172009),(1945,16107962464),(1950,121502545199136),(1953,12885426217),(1976,12214255657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690333 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3a00ac62f113d 0x243408b65004a 0x1a047998009045a 0x2434088490012) (w 0x3c31980f6801f 0x243408b650012 0x6a004c009045a 0x1024310400f800a)) (q (w 0x22c0bc806f00ee 0x55411480188037 0x6c092856106a6 0x240c28a86310116) (w 0x3c44e83d10fe2 0x3c79940198012 0x5a00cc0190d02 0x2fea007c019001e))) (q (q (w 0xc40aa810f076e 0x5e40e0814b028e 0x424459808b065a 0x22d431885150fce) (w 0x37da00bc00f0012 0x8541d1844703fa 0x1f9c28a808b1092 0x3c45a80170c62)) (q (w 0x3c45980990012 0x1bc03b8030801f 0x5440a6808b02f2 0x2f3414a80be802f) (w 0x1ec61c8a3b02ae 0xd2c01c80af0b92 0x1fc200cc00f0012 0x39a012cf25002e)))) (q (q (q (w 0xa545f38933179a 0x44c0558030806f 0x1f745e489a880df 0x1bc48686df0706) (w 0xa5401b85d30b9a 0x6441ea8dbf02ae 0xde0a888c91206 0x494093823f1969)) (q (w 0xe401b8ea302ca 0x3c940ae807b0696 0x240078019004a 0x18c400b87e68033) (w 0xedc5394025916a 0x544459851500de 0xdc0338808806f 0x64459802501d6))) (q (q (w 0x23d2004c00f0012 0x22c446288fb036e 0x3abc31f40098012 0x26c147823913aa) (w 0x13c08680b10062 0x50c0ac81550242 0x234001806d0052 0x1cc0fd8132801f)) (q (w 0x198200cc00313aa 0x28407a87090e2e 0x149c61083a8804b 0x4340828159004a) (w 0x23465b85490b7e 0x28409084090106 0x64018402581fa 0x28409080fd0812))))) (q (q (q (q (w 0x1c5c2054019801e 0x17201bc0a104ae 0x13e018803982aa 0x2e200cc0190255) (w 0x2ea033c0790472 0x24c36c81510022 0x1f6c64d80188023 0x3e00187ed001e)) (q (w 0x2e400588df0029 0x20c018802500b6 0x48400880fd1a8a 0x5600880210142) (w 0x66018807f0071 0x560048015001d 0x3bc63a806f1599 0x1b640a880e502ce))) (q (q (w 0x8605080030126 0x8444c814516c9 0x24070801511e6 0x201c27380f0802b) (w 0x30b2012c01111be 0xc2012c02503ae 0x484027403982aa 0x5542178030809f)) (q (w 0x15202dc15102b2 0x237c44c806f8c5e 0x3c00a802511d2 0x3740a4400f8012) (w 0x234036813c802b 0x242c03180b8804b 0x94409862f13ca 0x1df439383130452)))) (q (q (q (w 0x1ce48180030fe2 0x227200cc1210031 0x3c473801100e6 0x18c40b7400f8012) (w 0x24008c3e701d6 0x3e0078f25001e 0x107474c81031a4d 0x275431f82570e2e)) (q (w 0x4aa039c0030fb6 0xf6c2e480731266 0x2e2039c5c91abe 0x56a03bc0790482) (w 0x1cc00740798476 0x18fa039c8df0012 0x1b64151835f047e 0xc1f3800d0126))) (q (q (w 0x2661668a7280ff 0x15402e86810201 0x50c04c815100b6 0x145416a8a7280b7) (w 0x18bc030889e80bb 0x145402d805c8133 0x137c762405b80fe 0x2741f1801302aa)) (q (w 0x95c38b841d0206 0x845b081130106 0xcac2f3405d810a 0x840e685c900ba) (w 0x1fc28a805b010a 0x86004800f00e6 0x1f74317862701b5 0x16e1ed8b930b9a)))))) (q (q (q (q (q (w 0x16c48680151df1 0xc4c35585d30b9a 0xf6c5c68b93016a 0x241c4648903025e) (w 0x8400780030fe2 0x1bc44e400f8012 0x240108903001e 0x3c0088f24801f)) (q (w 0xc6c01e400f8012 0x4600483e7001e 0x4444d806f11ed 0xa3a004c00f0012) (w 0x13c0ac809b00ce 0x1b40148143004a 0xb2479e8114801f 0xc0c04480a50056))) (q (q (w 0x4601b871704ae 0x5645a898d122d 0x3b2010c14d0215 0x22c1ac816b02e6) (w 0xa66318008804b 0x2a22015c627052d 0x5041b1804502aa 0x107c0a9823f0dae)) (q (w 0x23c03880930056 0x21409a8537004e 0xae01480090256 0x3b411b8269045d) (w 0x23a444f80378126 0x205403d84d90fe6 0x35643138915113e 0x58c01840458b82)))) (q (q (q (w 0x13e0a986d702da 0x16e046890f113e 0x9601b80251141 0x24c11f80c91a19) (w 0x229a01bc807102e 0xdc012891d009e 0x3564376808d0222 0x6d447540258b82)) (q (w 0x55410c40378b82 0xda02eca89009f 0xfc2e0807b050a 0x2cc1af4025804a) (w 0x1f9411f86d70126 0x9602280250fea 0x1b5c1b1804f112d 0x24c06f88b7047e))) (q (q (w 0xac01287e71126 0x2d22012c0290012 0x4d40b8860b00e2 0xac142841e8057) (w 0xa42e08537011e 0x1d24163402b8012 0x224c44f81e10c4e 0x136a01bc6df0b82)) (q (w 0x1c2f4818b0aea 0x123c5f1830917de 0x1b7c00485c103c2 0x2406f81b0800f) (w 0x940148037000e 0x26b2003c02b0012 0x22fa012c00900e2 0x94003402b80e2))))) (q (q (q (q (w 0x1d6c318831e804b 0x240038537004a 0x1e7c1c981f8804b 0xc242e086df091e) (w 0x3dc201bc00917c6 0x2469f803700f6 0x1e00380251e86 0x1704099801103f5)) (q (w 0x1c5c1a780030012 0x3c12b811f0142 0x2400180270a6e 0x33403889a48023) (w 0xc01385c1026e 0x9402a808e804b 0x1c29b800b0022 0x15400640118012))) (q (q (w 0x161454a402587ce 0x3c02a880703ae 0x1c01480250016 0x3dc2007c0110012) (w 0x1c014800f00aa 0x1fb402a8f1c801f 0x80444c40118006 0x3c0088c6300aa)) (q (w 0x245a003c0070012 0x14dc317800f8152 0x3992008c0070012 0x4400380091a7e) (w 0x1fcc314805a804b 0x9601280070c5e 0x943178d631169 0x1c31980070012)))) (q (q (q (w 0xde69f88ae804b 0x170401b82250029 0x1ec61c40158dda 0x170445a88e9113e) (w 0x44012862f002a 0x47a00ac0070012 0x54004853700e2 0xf9c317816e804b)) (q (w 0x240038025006a 0x2640038633002a 0x9600a80070d02 0xf9c0b783b9178d) (w 0x23a201ac6ed0006 0x89406c40379daa 0x2642e08537006e 0x9400880350d02))) (q (q (w 0x1e0048007002a 0x22cc29b8d630569 0x2272004c009000e 0x24003802900aa) (w 0x1e00389030c5e 0x1c54279806512e9 0x88c08b4009855a 0x81c004821f0bae)) (q (w 0x1c38a86bb0013 0x4630588f7122a 0x9cc2ff845f00f9 0x14405e8223147e) (w 0x9b43f940158e2a 0xf44008890f002a 0x244400380d5116a 0x88a008c8f7122a))))))) (q (q (q (q (q (q (w 0x8408c81290376 0x1c38a808501c6 0xb5c6df40158db2 0x1fcc47b8007040e) (w 0x10c445a88f7002a 0x1c2f08011113e 0x3a008c915122e 0xe2008c0110a6e)) (q (w 0x6c224805f028e 0x14c279826f0116 0xd2c305862d002b 0x1c47b89150fe6) (w 0x8600f890e8037 0x245400387f30036 0x14c003401b91ee 0x2444466817e804b))) (q (q (w 0x254a014c01b0022 0x4bc1ed82571c96 0xa445a871b0c5a 0x6c003891509e6) (w 0x2edc15f8dd88053 0x1b7c41e898d07a2 0xde2db8b92806b 0x12246ff83db01b5)) (q (w 0x32f40c38013084e 0x23a446684f316a2 0x1c014890f004a 0x245447b801b0022) (w 0xa631680168037 0x245400387f30042 0x8647b801b113e 0xb5c2db8d5b0411)))) (q (q (q (w 0x1ec1ea89731266 0x23dc44f8151000e 0x32c00d8011122a 0x2444466802511d2) (w 0x12400888f70042 0x6e003801b113e 0x6c010cb4102dd 0x4600d8d630022)) (q (w 0x227a00dcc630035 0x4445a801b005a 0x14c1bb4011800e 0x23fc09d87fa8037) (w 0x8c3f7401b8036 0x2042011c08d0236 0x1c0118b7500a6 0x1c1a5801b0256))) (q (q (w 0x8e05b87ee8037 0x1fbc420811101f5 0xaac04980f7015a 0x23428a83e7000e) (w 0x6e008801b0c62 0x104009844f0061 0x2f4042807d02be 0x9a410340258e2a)) (q (w 0x2472012c025019e 0x462012c025014e 0x13cc22380790c12 0x943fd863f0e2a) (w 0x6c00880070c4e 0x8c47f40258256 0x4431880248047 0x8e00385e10046))))) (q (q (q (q (w 0xd2c00ac0c50029 0x5c00a4025800e 0xd245744015800e 0xf9c00381610512) (w 0x8c00d801511ca 0x33ac0b0881c802b 0x6c00a800711e2 0x5600886310046)) (q (w 0xfbc3ed837d128d 0x73c4be80d319d6 0x1ed4288882d07aa 0x111c04480831a4e) (w 0x61c4af8b510daa 0x8c003863f0076 0x543f687fb0fde 0x5600886310036))) (q (q (w 0xf400886310049 0x5e00a8003117a 0x224c00f8029116d 0x1c00188bd002e) (w 0x13200bc015007a 0x164180401b89e6 0x3314727895e803f 0x1c6c12b801f0c7e)) (q (w 0xd2c00382b30dda 0x1fec008803d0c62 0x8e00b80150fce 0x1f9c011802d0019) (w 0x3600a8007002e 0x1c2f0808704d9 0xe0c4df4015801a 0x23bc06d846f0c86)))) (q (q (q (w 0x344c287dd006a 0xd2c00283d10022 0x14c12a40058dbe 0x1c00a8627000a) (w 0x213a002c00d0022 0x53c50d8107047e 0x59c07780310a22 0x21404986d902a2)) (q (w 0xcc11f8b48802b 0x1c5400440179152 0x1c31880170013 0x24ca002c0050022) (w 0xaec5f888ef04c6 0x72c1ea8973130a 0x1400680178dbe 0x114a002c0110c4e))) (q (q (w 0x199404b85e100a6 0x35412b801f14ca 0xd2c00380950e36 0x2d2412b80428047) (w 0x3a54279800900d6 0x6c33280968013 0x1454004800700d6 0x1c31386310046)) (q (w 0x6e002800d0022 0x3a42c486df0fa9 0x27c03580a30012 0x6c313863100a6) (w 0x440068007000a 0x23ec136800c800b 0x2600288b1000a 0x19d403b80c10031)))))) (q (q (q (q (q (w 0x189c318804d11f2 0x24023801109e6 0x4a004c005000e 0xb5c06840138886) (w 0x1ec0b483f100c6 0xd7c1e48363024a 0x23e404986d7047e 0x4400686270c62)) (q (w 0x1445880091136 0x14004889b005a 0xdf400a4005800e 0x5c0ab88a716c6) (w 0x83c3138631025a 0x340ae80110016 0xb12002c00511fe 0x263c583e500ae))) (q (q (w 0x13cc137804b0025 0x1c45a0812a8017 0x24c02e8362801b 0x7dc1b586d7047e) (w 0x14dc2f08b19001a 0x1a6a006c0070002 0x64c3398f1104be 0x47400e80c70536)) (q (w 0x13cc017808100ea 0x1fb431f86ed011a 0x2a009c001004e 0x342658215027e) (w 0x1c31380130006 0x2e00285370022 0x360028d6317e9 0xaa009cd630009)))) (q (q (q (w 0x17840ff8091023e 0x2992000c0010a6e 0x1c6c12b801f096a 0x1bb40028007001a) (w 0x174414288b6801b 0x1c0068627005a 0x40098011000a 0x2c00280070026)) (q (w 0x431880108003 0x145a080688003 0x6000820f0002 0x29c48740058c52) (w 0x2005c8f70fe6 0x1c005800d8c5e 0x2e0008633000a 0x18bc44f891104d9))) (q (q (w 0x3432005c00b0002 0xa9411f8447065e 0x43408007090a 0x4319800b0126) (w 0x2c00688f68017 0x460008e650017 0x115c0d680370011 0x243c44f87f3000e)) (q (w 0x18bc0088003000a 0x18445a40038002 0x400580058d02 0x8b4000862f0006) (w 0x3400740038002 0xa003c0030a6e 0xc6b180070042 0x227a003c0010c5e))))) (q (w 0x4317800318c6 0x1c00280008007 0x862f0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690333 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3942,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),Z1646,Z2511⟩,⟨⟨(R u100 Z182 100),Z4039,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1062 85),(R u101 Z1896 101),Z2859⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,Z1223,(R u57 Z2070 57),Z3205⟩,⟨(R Z643 u5 5),Z1503,Z2343,Z3663⟩⟩,⟨⟨⟨Z35,Z3981,Z35,Z35⟩,Z923,(R u101 (R u65 Z1698 65) 101),(R Z2645 u116 116)⟩,⟨⟨Z300,Z4058,Z300,Z300⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R Z2911 u116 116)⟩,⟨⟨Z510,Z4154,Z510,Z510⟩,(R u121 Z1265 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3313 u124 124) u127 127)⟩,⟨Z713,Z1525,Z2369,Z3816⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z972,(R u100 Z1796 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4081,Z404,Z404⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨(R u15 Z531 15),(R Z1336 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨Z777,Z1546,(R u63 Z2388 63),Z3902⟩⟩,⟨⟨⟨Z139,Z4019,Z139,Z139⟩,Z1018,(R (R u100 Z1867 100) u116 116),(R Z2802 u114 114)⟩,⟨⟨Z462,Z4099,Z462,Z462⟩,Z1194,(R u100 Z2044 100),(R u57 Z3111 57)⟩,⟨Z567,(R Z1390 u92 92),(R u101 Z2307 101),Z3524⟩,⟨Z796,Z1584,Z2435,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3946,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u100 Z186 100),Z4043,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1068 85),Z1905,Z2888⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,Z1227,(R u121 Z2093 121),Z3209⟩,⟨(R (R Z666 u69 69) u79 79),Z1510,Z2348,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1729,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4063,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨Z515,Z4163,Z515,Z515⟩,(R u121 Z1277 121),Z2163,Z3319⟩,⟨Z722,Z1532,Z2373,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,(R u100 Z1800 100),Z2764⟩,⟨⟨(R u1 Z421 1),Z4085,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨Z546,(R Z1340 u92 92),(R Z2218 u108 108),Z3446⟩,⟨(R u15 Z782 15),Z1553,(R u63 (R u15 Z2392 15) 63),Z3907⟩⟩,⟨⟨⟨Z152,Z4024,Z152,Z152⟩,(R Z1038 u116 116),(R u37 Z1874 37),(R u63 Z2814 63)⟩,⟨⟨Z472,(R Z4116 u114 114),Z472,Z472⟩,Z1200,(R u100 Z2048 100),(R u121 Z3137 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R u101 Z2317 101),Z3598⟩,⟨Z816,Z1608,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R Z1657 u92 92),(R u52 Z2604 52)⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,Z1076,(R u37 Z1910 37),Z2895⟩,⟨⟨Z501,(R Z4142 u114 114),Z501,Z501⟩,Z1232,(R u121 Z2106 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z671,Z1514,Z2358,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R u100 Z1751 100),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z359,Z4069,Z359,Z359⟩,Z1128,(R u37 Z1961 37),(R u121 Z2931 121)⟩,⟨(R u15 Z519 15),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2167 u108 108),Z3325⟩,⟨(R u15 Z731 15),Z1538,Z2377,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1810,Z2771⟩,⟨⟨(R u65 Z441 65),Z4089,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),Z2020,(R u121 Z2979 121)⟩,⟨Z558,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2222,Z3491⟩,⟨(R u15 Z786 15),(R u63 Z1560 63),(R u63 (R u15 Z2401 15) 63),Z3911⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,(R u21 Z1044 21),(R u37 Z1882 37),Z2829⟩,⟨⟨Z477,Z4120,Z477,Z477⟩,Z1214,Z2053,Z3178⟩,⟨Z602,(R u85 Z1475 85),Z2329,Z3613⟩,⟨Z820,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2471,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,(R u37 (R u1 Z1672 1) 37),(R Z2641 u116 116)⟩,⟨⟨Z291,Z4054,Z291,Z291⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R Z2907 u116 116)⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306⟩,⟨Z699,Z1518,Z2365,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z399,Z4073,Z399,Z399⟩,(R u21 Z1132 21),(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨(R u15 Z524 15),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3352⟩,⟨(R (R u15 Z745 15) u143 143),Z1542,Z2383,Z3898⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u52 Z1005 52),(R u100 Z1848 100),Z2793⟩,⟨⟨(R u65 Z450 65),Z4093,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1187,(R Z2033 u36 36),(R u121 Z3041 121)⟩,⟨(R Z563 u79 79),Z1384,(R u37 Z2284 37),Z3517⟩,⟨Z792,(R u63 Z1571 63),(R (R Z2431 u79 79) u127 127),Z3916⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4034,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1053 21),(R u101 Z1891 101),Z2851⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,Z1218,Z2057,Z3192⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1490 85),Z2335,Z3645⟩,⟨(R Z824 u79 79),Z1636,(R Z2484 u108 108),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),Z1647,(R Z2537 u114 114)⟩,⟨⟨(R u100 Z183 100),Z4040,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1064 85),(R u101 Z1898 101),Z2863⟩,⟨⟨Z492,(R Z4133 u114 114),Z492,Z492⟩,Z1224,(R u57 Z2074 57),Z3206⟩,⟨Z651,Z1504,Z2344,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u101 (R u65 Z1703 65) 101),Z2646⟩,⟨⟨(R Z323 u5 5),Z4059,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z511,Z4155,Z511,Z511⟩,(R u121 Z1268 121),Z2148,(R (R Z3315 u124 124) u127 127)⟩,⟨Z718,Z1527,Z2370,Z3817⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z979,(R u100 Z1797 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4082,Z405,Z405⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨Z532,(R Z1337 u92 92),Z2211,Z3415⟩,⟨(R u15 Z778 15),Z1547,(R u15 Z2389 15),Z3903⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z1027,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2804 u114 114)⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,Z1196,Z2045,(R u57 Z3112 57)⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1391 u92 92),(R u101 Z2311 101),Z3525⟩,⟨Z797,(R (R Z1603 u79 79) u127 127),Z2437,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),Z2594⟩,⟨⟨(R u100 Z187 100),Z4044,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1069 85),(R u37 Z1906 37),Z2889⟩,⟨⟨Z498,Z4137,Z498,Z498⟩,Z1228,(R u121 Z2096 121),Z3210⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,Z2353,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1732,(R u52 Z2654 52)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4065,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1109 85),Z1958,(R u57 Z2928 57)⟩,⟨Z516,Z1282,(R Z2164 u108 108),Z3321⟩,⟨Z723,Z1533,Z2374,Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,Z983,(R u100 Z1801 100),Z2767⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),Z2009,(R u121 Z2944 121)⟩,⟨Z547,Z1341,(R Z2219 u108 108),Z3447⟩,⟨(R u15 Z783 15),(R u63 Z1557 63),(R u63 Z2394 63),Z3908⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1875 37),(R u63 Z2815 63)⟩,⟨⟨Z473,Z4117,Z473,Z473⟩,Z1202,(R u100 Z2049 100),(R u121 Z3138 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1452 21),(R u101 Z2320 101),Z3601⟩,⟨Z817,Z1609,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R Z1658 u92 92),Z2613⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,(R u21 Z1077 21),(R u37 Z1911 37),Z2901⟩,⟨⟨Z502,(R Z4143 u114 114),Z502,Z502⟩,Z1235,Z2112,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z683,Z1515,Z2359,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,(R u100 Z1753 100),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z363,Z4070,Z363,Z363⟩,Z1129,(R u37 Z1962 37),(R u121 Z2932 121)⟩,⟨Z520,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2168,Z3327⟩,⟨(R u15 Z734 15),Z1539,Z2379,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,Z990,Z1811,Z2774⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),Z2025,(R u121 Z2982 121)⟩,⟨(R Z559 u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3495⟩,⟨(R u15 Z787 15),(R u63 Z1562 63),(R u63 (R u15 Z2402 15) 63),Z3912⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4029,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1045 21),(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,Z1215,(R u100 Z2054 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z612 u92 92),(R u85 Z1478 85),Z2330,Z3632⟩,⟨Z821,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2476,(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u37 (R u1 Z1677 1) 37),(R Z2642 u116 116)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R Z2908 u116 116)⟩,⟨⟨Z506,Z4149,Z506,Z506⟩,(R u57 Z1248 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3310⟩,⟨Z700,Z1519,Z2366,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1782,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z4074,Z401,Z401⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨Z528,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R (R u15 Z746 15) u143 143),Z1543,(R u63 Z2385 63),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z1008 52),(R u100 Z1851 100),Z2794⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,Z1190,(R Z2034 u36 36),(R (R Z3050 u124 124) u127 127)⟩,⟨(R Z564 u79 79),Z1387,(R u37 Z2287 37),Z3519⟩,⟨Z793,(R u63 (R u15 Z1572 15) 63),(R (R Z2432 u79 79) u127 127),Z3918⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R Z2853 u127 127)⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,Z1219,Z2061,Z3194⟩,⟨(R (R Z616 u92 92) u108 108),Z1496,Z2340,Z3649⟩,⟨(R Z825 u79 79),Z1640,Z2485,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3944,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z847 1) 21),Z1648,(R u52 Z2553 52)⟩,⟨⟨Z184,Z4041,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1901 101),(R u52 Z2872 52)⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,Z1225,(R u57 Z2076 57),Z3207⟩,⟨Z654,Z1506,Z2345,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z932 u114 114),(R u101 (R u65 Z1704 65) 101),(R u52 Z2648 52)⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u121 Z1271 121),Z2160,Z3317⟩,⟨Z719,Z1529,Z2371,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4001 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u100 Z1798 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨Z541,(R Z1338 u92 92),Z2214,Z3417⟩,⟨(R u15 Z780 15),Z1550,(R u63 Z2390 63),Z3904⟩⟩,⟨⟨⟨Z146,Z4021,Z146,Z146⟩,(R Z1036 u92 92),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2806⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1197,Z2046,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1392 u92 92),(R u101 Z2313 101),Z3545⟩,⟨Z814,(R (R Z1605 u79 79) u127 127),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),(R u52 Z2600 52)⟩,⟨⟨Z188,Z4045,Z188,Z188⟩,(R u85 Z1073 85),(R u37 Z1907 37),Z2893⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,Z1229,(R u121 Z2100 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z669 u69 69),Z1512,Z2354,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,(R Z1735 u36 36),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4066,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z517 15),Z1288,(R Z2165 u108 108),Z3322⟩,⟨(R u15 Z727 15),Z1536,Z2375,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,Z1808,Z2768⟩,⟨⟨(R u65 Z437 65),(R Z4087 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),Z2011,(R u121 Z2945 121)⟩,⟨Z548,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3449⟩,⟨(R u15 Z784 15),Z1558,(R u63 (R u15 Z2398 15) 63),Z3909⟩⟩,⟨⟨⟨Z158,(R Z4026 u114 114),Z158,Z158⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1878 37),(R u63 Z2823 63)⟩,⟨⟨Z474,Z4118,Z474,Z474⟩,Z1205,(R u100 Z2050 100),Z3158⟩,⟨Z592,(R u21 Z1456 21),(R u101 Z2322 101),Z3602⟩,⟨Z818,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2465,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3953 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1659,Z2632⟩,⟨⟨Z288,Z4051,Z288,Z288⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z2905⟩,⟨⟨Z503,(R Z4144 u114 114),Z503,Z503⟩,(R u57 Z1239 57),Z2117,Z3304⟩,⟨Z690,Z1516,Z2361,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1756,Z2700⟩,⟨⟨(R Z375 u136 136),(R Z4071 u114 114),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨Z521,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2169 u108 108),Z3328⟩,⟨(R u15 Z742 15),Z1540,Z2380,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,Z1817,Z2776⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1180,Z2026,(R u121 Z3039 121)⟩,⟨(R Z560 u79 79),Z1379,(R u37 Z2278 37),Z3500⟩,⟨Z789,(R u63 (R u15 Z1563 15) 63),Z2409,Z3913⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R u21 Z1048 21),(R u101 Z1889 101),Z2839⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1216,(R u100 Z2055 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u108 108),(R u85 Z1481 85),Z2332,Z3635⟩,⟨Z822,Z1634,(R Z2482 u108 108),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u37 (R u1 Z1678 1) 37),(R Z2643 u116 116)⟩,⟨⟨(R Z297 u69 69),Z4056,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2909⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,(R u57 Z1251 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3311 u124 124) u127 127)⟩,⟨Z701,Z1521,Z2367,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,Z1785,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z4075,Z402,Z402⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨(R u15 Z529 15),Z1334,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3359⟩,⟨(R (R u15 Z747 15) u143 143),Z1544,(R u15 Z2386 15),Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1010 u28 28) u148 148),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2795⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,Z1191,(R u100 Z2042 100),Z3105⟩,⟨Z565,(R Z1388 u92 92),(R Z2299 u173 173),Z3521⟩,⟨Z794,(R u63 (R u15 Z1573 15) 63),(R (R Z2433 u79 79) u127 127),Z3920⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4036,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R Z2856 u127 127)⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,Z1221,Z2064,Z3200⟩,⟨(R (R Z617 u92 92) u108 108),Z1500,Z2341,Z3651⟩,⟨(R Z827 u79 79),Z1641,(R Z2486 u108 108),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R u1 Z849 1) 21),Z1652,(R u52 Z2557 52)⟩,⟨⟨(R u100 Z185 100),(R Z4042 u114 114),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2887⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,Z1226,(R u57 Z2080 57),Z3208⟩,⟨(R (R Z665 u69 69) u79 79),Z1507,Z2346,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u114 114),Z1712,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4061,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1107 85),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z513 15),Z4159,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u121 Z1274 121),Z2161,Z3318⟩,⟨Z720,Z1530,Z2372,Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4002 u114 114),(R u1 Z91 1),(R u1 Z91 1)⟩,Z981,(R u100 Z1799 100),Z2753⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨Z542,Z1339,(R Z2217 u108 108),Z3420⟩,⟨(R u15 Z781 15),Z1551,(R u15 Z2391 15),Z3905⟩⟩,⟨⟨⟨Z149,Z4023,Z149,Z149⟩,(R (R Z1037 u92 92) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z2811 63)⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,Z1199,Z2047,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1393,(R u101 Z2316 101),Z3560⟩,⟨Z815,Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),Z1656,(R u52 Z2601 52)⟩,⟨⟨Z261,Z4046,Z261,Z261⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2894⟩,⟨⟨Z500,(R Z4141 u114 114),Z500,Z500⟩,Z1230,(R u121 Z2102 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z670 u69 69) u79 79),Z1513,Z2356,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,(R u100 Z1749 100),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2930 121)⟩,⟨(R u15 Z518 15),Z1305,(R Z2166 u108 108),Z3323⟩,⟨(R u15 Z730 15),Z1537,Z2376,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,Z1809,Z2770⟩,⟨⟨(R u65 Z440 65),(R Z4088 u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1169 85),Z2019,(R u121 Z2978 121)⟩,⟨Z554,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3488⟩,⟨(R u15 Z785 15),(R u15 Z1559 15),(R u63 Z2399 63),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4027,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1879 37),(R u63 Z2824 63)⟩,⟨⟨Z475,Z4119,Z475,Z475⟩,Z1213,Z2051,Z3166⟩,⟨Z596,(R u21 Z1458 21),Z2325,Z3603⟩,⟨Z819,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2470,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R Z2906 u116 116)⟩,⟨⟨Z504,(R Z4146 u114 114),Z504,Z504⟩,(R u57 Z1242 57),Z2135,Z3305⟩,⟨Z698,Z1517,Z2362,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R Z1763 u114 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z377 u136 136),Z4072,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨Z522,(R (R Z1313 u58 58) u154 154),Z2170,Z3351⟩,⟨(R u15 Z743 15),Z1541,Z2382,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u52 Z996 52),(R u100 Z1845 100),Z2777⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,Z2031,(R u121 Z3040 121)⟩,⟨(R Z561 u79 79),Z1381,(R u37 Z2281 37),Z3505⟩,⟨Z790,(R u63 (R u15 Z1569 15) 63),Z2413,Z3914⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4032,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1050 21),(R u101 Z1890 101),Z2842⟩,⟨⟨Z481,(R Z4125 u114 114),Z481,Z481⟩,Z1217,(R u100 Z2056 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z614 u92 92) u108 108),(R u85 Z1487 85),Z2333,Z3639⟩,⟨Z823,Z1635,(R Z2483 u108 108),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u101 (R u65 Z1692 65) 101),(R Z2644 u116 116)⟩,⟨⟨(R Z298 u69 69),(R Z4057 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1102 u150 150),(R u101 Z1936 101),(R Z2910 u116 116)⟩,⟨⟨Z508,Z4152,Z508,Z508⟩,Z1256,(R (R Z2142 u58 58) u170 170),(R (R Z3312 u124 124) u127 127)⟩,⟨Z710,Z1524,Z2368,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R Z1788 u36 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z4077,Z403,Z403⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R u15 Z530 15),(R Z1335 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3384⟩,⟨(R (R u15 Z748 15) u143 143),Z1545,Z2387,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1016,(R (R u100 Z1866 100) u108 108),Z2799⟩,⟨⟨Z460,Z4096,Z460,Z460⟩,Z1193,(R u100 Z2043 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z566,(R Z1389 u92 92),(R u101 Z2304 101),Z3522⟩,⟨Z795,Z1580,(R (R Z2434 u79 79) u127 127),Z3921⟩⟩,⟨⟨⟨Z181,Z4037,Z181,Z181⟩,(R u85 Z1061 85),(R u101 Z1895 101),(R Z2858 u127 127)⟩,⟨⟨Z489,Z4129,Z489,Z489⟩,Z1222,(R u57 Z2067 57),Z3203⟩,⟨Z618,Z1501,Z2342,Z3661⟩,⟨Z830,Z1642,(R Z2487 u108 108),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
