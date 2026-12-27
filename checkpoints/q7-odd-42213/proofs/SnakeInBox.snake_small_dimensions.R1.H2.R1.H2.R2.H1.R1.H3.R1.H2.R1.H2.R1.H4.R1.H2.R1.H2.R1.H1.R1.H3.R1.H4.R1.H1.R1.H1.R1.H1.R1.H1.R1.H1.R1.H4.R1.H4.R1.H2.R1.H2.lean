import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362664) (lf 57349) (lf 57349)) (lf 7449485359) (lf 14698569875) (lf 811091)) (node (node (lf 13490069641) (lf 13422649416) (lf 13490069641) (lf 13490069641)) (lf 3557138461) (lf 68725718605909) (lf 69826438225983)) (node (lf 14429642899) (lf 56630687948871) (lf 53332690051153) (lf 3178801)) (node (lf 1859747) (lf 7315628109) (lf 66527500738633) (lf 9664200720))) (node (node (node (lf 1597587) (lf 14362001460) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 9003002018649834291348) (lf 1859795)) (node (node (lf 113261375774854) (lf 126458199326806) (lf 113261375774854) (lf 113261375774854)) (lf 11732696719620923932718) (lf 123709890977949) (lf 17249067233)) (node (lf 120407060603027) (lf 8486430125394151096454) (lf 9445746396616225063072) (lf 3227973)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 1925347) (lf 10469531676))) (node (node (node (lf 7231862348606289805445) (lf 15435874368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187621) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 1812111379) (lf 15301804132) (lf 1812111379) (lf 1812111379)) (lf 1728707) (lf 9298167940976811278492) (lf 3244301)) (node (lf 6375612439) (lf 114912455614601) (lf 486445941139210276) (lf 3211601)) (node (lf 483373) (lf 1712209) (lf 1957999) (lf 524323))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 8254873627) (lf 8255152219) (lf 8389615709)) (node (node (lf 14295408787) (lf 139654889193596) (lf 14295408787) (lf 14295408787)) (lf 125908377215173) (lf 6376054863) (lf 3195173)) (node (lf 53328528777233) (lf 1679555) (lf 135805726957799) (lf 3342701)) (node (lf 3288703013) (lf 123709085556881) (lf 16040960209) (lf 15435874339)))) (node (node (node (node (lf 155655) (lf 15301640232) (lf 155655) (lf 155655)) (lf 7449600047) (lf 46734814781461) (lf 2023669)) (node (node (lf 112709673787525) (lf 139651399532616) (lf 112709673787525) (lf 112709673787525)) (lf 11658900736126495391788) (lf 68725987057749) (lf 69826371108926)) (node (lf 14563942551) (lf 98531217821735768159698950) (lf 53332622934048) (lf 3277107)) (node (lf 29139809902597) (lf 14832738501) (lf 15638257893) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 876596) (lf 4630585349) (lf 4630585349)) (lf 11215908654132681342992) (lf 51682885648454) (lf 16980549861)) (node (node (lf 26940249612297) (lf 138552827412566) (lf 26940249612297) (lf 26940249612297)) (lf 4362592305) (lf 123709890928845) (lf 3195139)) (node (lf 1286173) (lf 57729259987013) (lf 15504023779) (lf 3162439)) (node (lf 1035923583015338118) (lf 4058707078566841466894) (lf 68726792429613) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 16912449600) (lf 2617319431) (lf 2617319431)) (lf 29140413874196) (lf 14564384981) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 55530505183301) (lf 69825498701915) (lf 3178773)) (node (lf 279240770828025870) (lf 7969930299079227113608) (lf 9003056068993060733092) (lf 3244381)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 13503516619794991923246) (lf 1335363))) (node (node (node (lf 22541129293831) (lf 1925315) (lf 22541129293831) (lf 22541129293831)) (lf 4362559541) (lf 8255135771) (lf 139105067180253)) (node (lf 14295408773) (lf 125907840311429) (lf 140202833862875) (lf 3326245)) (node (lf 10805813393) (lf 1794255) (lf 9076870068535266394310) (lf 3309935)) (node (lf 7315234853) (lf 15101206673) (lf 17248919785) (lf 1335403)))) (node (node (node (node (lf 9518817198302440767492) (lf 983080) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 46734747664404) (lf 2007219)) (node (node (lf 112711552835717) (lf 126458065109076) (lf 112711552835717) (lf 112711552835717)) (lf 1564735) (lf 68725987057693) (lf 9445881521099734106334)) (node (lf 1777813) (lf 127008023060679) (lf 123709890961617) (lf 3244349)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 128108541542600) (lf 9664659472))) (node (node (node (lf 9463472261) (lf 17046683700) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 122610110882003) (lf 17114783975)) (node (node (lf 2951695242168969052172) (lf 15033262176) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35738289045536) (lf 123709890863261) (lf 3293443)) (node (lf 6241361941) (lf 468418346611163204) (lf 59930162520101) (lf 3342663)) (node (lf 26940786647049) (lf 14027448463) (lf 15906676941) (lf 15771861020))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 1368215) (lf 123709622493385) (lf 16980598971)) (node (node (lf 46732801122323) (lf 983147) (lf 46732801122323) (lf 46732801122323)) (lf 55531042086981) (lf 6510338135) (lf 3326229)) (node (lf 1318945) (lf 8560262142083443753096) (lf 61029942616135) (lf 3318163)) (node (lf 1925293) (lf 14027448521) (lf 16040911023) (lf 14227767331))) (node (node (node (lf 9740061023700435124228) (lf 16913031292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8389091381) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 5838659603) (lf 8412670172895966150788) (lf 140202699612375) (lf 3309863)) (node (lf 1335331) (lf 1053962173398220994) (lf 9076870067985174806694) (lf 3219847)) (node (lf 11611185293) (lf 5704933395) (lf 1153052362330144944) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 548916) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 8117540287063797563540) (lf 2023603)) (node (node (lf 3154239495) (lf 138552693194836) (lf 3154239495) (lf 3154239495)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 9445881518900173848766)) (node (lf 972865490509791368) (lf 118211393151111) (lf 8302034753247350751392) (lf 3244351)) (node (lf 1368103) (lf 6376005711) (lf 876643) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 14227767360) (lf 11074117765) (lf 11074117765)) (lf 11289668610479358230546) (lf 9076798002144061571270) (lf 2023655)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 680003) (lf 139103053717661) (lf 3211529)) (node (lf 990879889489035404) (lf 114912455614661) (lf 486445941139456068) (lf 3260747)) (node (lf 468400752277372936) (lf 16040845519) (lf 15906480301) (lf 327715))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 483355) (lf 1008925627905638600) (lf 9372081034554964132026)) (node (node (lf 46732801122309) (lf 17046683755) (lf 46732801122309) (lf 46732801122309)) (lf 97926681115943859833552900) (lf 69825364451415) (lf 3293467)) (node (lf 4362346513) (lf 745551) (lf 495453140528414790) (lf 3178861)) (node (lf 1532067) (lf 14027448465) (lf 140203773452463) (lf 15033172003))) (node (node (node (lf 13490004103) (lf 117661166649416) (lf 13490004103) (lf 13490004103)) (lf 8389140533) (lf 1810525) (lf 1139548161054703836)) (node (lf 14429642899) (lf 43435608825863) (lf 1144037465621479630) (lf 3244331)) (node (lf 811043) (lf 7315529805) (lf 57731273498665) (lf 85771570872336)) (node (lf 1433647) (lf 14698586323) (lf 1153051262549885104) (lf 426024))))) (node (node (node (node (node (lf 155653) (lf 14227767336) (lf 155653) (lf 155653)) (lf 4228243495) (lf 1744981) (lf 811059)) (node (node (lf 900799099506311300) (lf 15772221512) (lf 900799099506311300) (lf 900799099506311300)) (lf 8389042221) (lf 51133398294557) (lf 69827176546398)) (node (lf 14429642887) (lf 56630687883271) (lf 53332555735073) (lf 3244337)) (node (lf 1351717) (lf 14027432133) (lf 66527500738601) (lf 9664225296))) (node (node (node (lf 873787397950718084) (lf 15033172020) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 1761367) (lf 1859763)) (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 17114325179) (lf 139103053766869) (lf 17249050849)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 1859683) (lf 3260741)) (node (lf 10847144907794593103878) (lf 5302181903) (lf 2056427) (lf 13087506460))) (node (node (node (lf 1105927) (lf 876608) (lf 1105927) (lf 1105927)) (lf 3557187605) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 3422724115) (lf 138553766936676) (lf 3422724115) (lf 3422724115)) (lf 1859779) (lf 9298154428528259072156) (lf 3244303)) (node (lf 6375612431) (lf 128107668906183) (lf 9003074085041039229124) (lf 3293521)) (node (lf 483375) (lf 53331750412361) (lf 69826438291535) (lf 1335360))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 12819325083) (lf 6241869851) (lf 8389501021)) (node (lf 117108525670547) (lf 117111478853765) (lf 8523604055) (lf 3227941)) (node (lf 53330676293661) (lf 1794253) (lf 131407277777095) (lf 3211631)) (node (lf 401453) (lf 14027432081) (lf 16040927441) (lf 15436374118)))) (node (node (node (node (lf 286727) (lf 15435874344) (lf 286727) (lf 286727)) (lf 7449468943) (lf 51132995510293) (lf 2056437)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 11658900736126495391772) (lf 53332555767837) (lf 572024230268092478)) (node (lf 1777815) (lf 118211393167559) (lf 53332622835744) (lf 3309875)) (node (lf 55528894308389) (lf 15906480325) (lf 128108608659657) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 1925172) (lf 2483200005) (lf 2483200005)) (lf 11879702673) (lf 51682885648406) (lf 16980549845)) (node (node (lf 44533509398537) (lf 139652339056726) (lf 44533509398537) (lf 44533509398537)) (lf 4362592289) (lf 139103322218709) (lf 3227907)) (node (lf 1946378261) (lf 40136939708425) (lf 8634112179769926238370) (lf 3211591)) (node (lf 26940786663461) (lf 14027448519) (lf 13429720636300764741676) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 17046683712) (lf 4764803079) (lf 4764803079)) (lf 1564851) (lf 123709622509769) (lf 114248139091603012690067514)) (node (node (lf 1220629) (lf 15436021862) (lf 1220629) (lf 1220629)) (lf 55531042054213) (lf 6510338139) (lf 3227925)) (node (lf 423355958903881742) (lf 8560226109437932765320) (lf 9003074083391570215076) (lf 3277149)) (node (lf 1433773) (lf 12396576851988690042896) (lf 13503584176538449985582) (lf 1597603))) (node (node (node (lf 40134925950983) (lf 983107) (lf 40134925950983) (lf 40134925950983)) (lf 4362559517) (lf 4501428942933745877018) (lf 141304224719085)) (node (lf 117108525670533) (lf 125908377182341) (lf 123710025162959) (lf 3162407)) (node (lf 15100813469) (lf 1925327) (lf 9076870068535266394278) (lf 3342703)) (node (lf 892973) (lf 1728595) (lf 17248919761) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 16912449576) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 414377900465750036) (lf 2056439)) (node (node (lf 112711552966797) (lf 14227955796) (lf 112711552966797) (lf 112711552966797)) (lf 4362592315) (lf 68725718556749) (lf 9445881521099734106302)) (node (lf 1319049) (lf 118210990497927) (lf 141302345474257) (lf 3277117)) (node (lf 88255274378863047984037892) (lf 8707854109071898083468) (lf 1925227) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 548928) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 122610110881991) (lf 17114783959)) (node (node (lf 88520417992841) (lf 15772418144) (lf 88520417992841) (lf 88520417992841)) (lf 1597507) (lf 139103322218653) (lf 3326211)) (node (lf 88521223348365) (lf 468414498119122952) (lf 55531981545509) (lf 3162443)) (node (lf 216195324652584968) (lf 14966972615) (lf 15906676909) (lf 10469965852))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 1107989973884518550) (lf 15101272277) (lf 17114816731)) (node (node (lf 29139004465157) (lf 1925240) (lf 29139004465157) (lf 29139004465157)) (lf 55531042021381) (lf 69825498701903) (lf 3227927)) (node (lf 2214830097) (lf 647245) (lf 61029808365639) (lf 3162467)) (node (lf 1433763) (lf 114912858284177) (lf 17114718415) (lf 14228414548))) (node (node (node (lf 9740205138888510980100) (lf 17046683715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8389091357) (lf 14967070931) (lf 1153060609606975724)) (node (lf 5838659591) (lf 1630279) (lf 140202699579599) (lf 3326247)) (node (lf 303139) (lf 1679437) (lf 1908841) (lf 3277179)) (node (lf 15906218149) (lf 6107619411) (lf 1071986469257216176) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 1597492) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 9003002018649834406036) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 139652204838996) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8523358271) (lf 105181121517887267174711324) (lf 9408965512754617893054)) (node (lf 6107144219) (lf 127007486173319) (lf 9445746397716005191840) (lf 3277119)) (node (lf 25841275035655) (lf 7449747535) (lf 1007723) (lf 10469310492))) (node (node (node (lf 13221601413) (lf 14362001472) (lf 13221601413) (lf 13221601413)) (lf 1532083) (lf 8191327264458147414166) (lf 2023639)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 811075) (lf 139103053652125) (lf 3227913)) (node (lf 4228128795) (lf 119310502125765) (lf 486445941139456036) (lf 3293515)) (node (lf 468400752277356552) (lf 14966972559) (lf 139104127590605) (lf 1335336))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 1007675) (lf 1794139) (lf 2072701)) (node (node (lf 10182836931262867980292) (lf 17047576702) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 117111747322053) (lf 6376087639) (lf 3244321)) (node (lf 6509830161) (lf 876635) (lf 495453140528414758) (lf 3195245)) (node (lf 1925307) (lf 123709085556937) (lf 9372022478413690945710) (lf 15033720928))) (node (node (node (lf 9731907717) (lf 123158724870216) (lf 9731907717) (lf 9731907717)) (lf 4362444829) (lf 53332555817045) (lf 1153060609204256988)) (node (lf 1237127) (lf 56630687899719) (lf 1144037465621446862) (lf 3260715)) (node (lf 1351843) (lf 6241755205) (lf 66527500755017) (lf 9663963152)) (node (lf 3288719399) (lf 14295916691) (lf 1007715) (lf 524328))))) (node (node (node (node (node (lf 286725) (lf 14362001448) (lf 286725) (lf 286725)) (lf 3154436111) (lf 51132995625029) (lf 679987)) (node (node (lf 9887797121271134789636) (lf 13422755912) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8389042205) (lf 68725718605853) (lf 69827176546366)) (node (lf 10134659209) (lf 98530627489893313900199942) (lf 53332622934096) (lf 3326257)) (node (lf 29140078370853) (lf 14832771277) (lf 57731139051561) (lf 116557896908816))) (node (node (node (lf 1089541) (lf 15301640244) (lf 1089541) (lf 1089541)) (lf 35737416605713) (lf 47834326425623) (lf 1728691)) (node (node (lf 26939175854089) (lf 15772336214) (lf 26939175854089) (lf 26939175854089)) (lf 17114325167) (lf 121510733455517) (lf 3162371)) (node (lf 119859250954395) (lf 1646665) (lf 6913040483) (lf 3293509)) (node (lf 15503581351) (lf 7449862223) (lf 1941613) (lf 109961632350236))) (node (node (node (lf 1006706695) (lf 1925184) (lf 1006706695) (lf 1006706695)) (lf 29140480991253) (lf 123709622509781) (lf 8523833435)) (node (node (lf 5570207763) (lf 139653278580836) (lf 5570207763) (lf 5570207763)) (lf 1613893) (lf 1826911) (lf 3293455)) (node (lf 4228079639) (lf 128106595147913) (lf 9003074085041039229092) (lf 3342673)) (node (lf 483363) (lf 53331750412305) (lf 69826438291503) (lf 548899))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16845856923) (lf 6376087635) (lf 68727664902236)) (node (lf 10537312389) (lf 125907571875973) (lf 8523604047) (lf 3260709)) (node (lf 53330676293649) (lf 1925325) (lf 128108608413863) (lf 3244399)) (node (lf 7315267629) (lf 15101206729) (lf 17248936145) (lf 876579)))) (node (node (node (node (lf 548871) (lf 876584) (lf 548871) (lf 548871)) (lf 4058562945784431820814) (lf 50583239802948) (lf 2007267)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 11658900736126495326236) (lf 68725987057741) (lf 141304358756543)) (node (lf 1319061) (lf 127007486189767) (lf 53332488618016) (lf 3178813)) (node (lf 55528088969221) (lf 13758931085) (lf 15638257865) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 983092) (lf 4630683653) (lf 4630683653)) (lf 11879686289) (lf 47834259308566) (lf 16443547861)) (node (node (lf 44533509529617) (lf 125359358771296) (lf 44533509529617) (lf 44533509529617)) (lf 35738356162593) (lf 123709890928797) (lf 3252619)) (node (lf 2214830101) (lf 44535120453641) (lf 1876069) (lf 3227975)) (node (lf 22542605918217) (lf 14966989007) (lf 13429788191944845393964) (lf 125354795368476))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (lf 1466535) (lf 15101272279) (lf 17114833147)) (node (node (lf 29139004465171) (lf 138553901154406) (lf 29139004465171) (lf 29139004465171)) (lf 46734143692805) (lf 53332690001999) (lf 3277077)) (node (lf 423372451980984334) (lf 8560262138234951729288) (lf 9003074085041038983332) (lf 3293533)) (node (lf 1417379) (lf 12396644407632502292496) (lf 17114718439) (lf 13422362659))) (node (node (node (lf 40134925950981) (lf 1597560) (lf 40134925950981) (lf 40134925950981)) (lf 8389140539) (lf 14967087323) (lf 141304224719069)) (node (lf 954848892909928580) (lf 7822338331541218279556) (lf 140202833862871) (lf 3211559)) (node (lf 123705863938193) (lf 1794243) (lf 9076843046387410583718) (lf 3252619)) (node (lf 11879686309) (lf 5839167571) (lf 17248886961) (lf 983075)))) (node (node (node (node (lf 1335429) (lf 17046683688) (lf 1335429) (lf 1335429)) (lf 11745419407) (lf 50583239688212) (lf 2023651)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 69823350956091) (lf 51132995575837) (lf 9445881521099733975230)) (node (lf 1777825) (lf 127007083520135) (lf 123709890896033) (lf 3309885)) (node (lf 88255274414894044026257412) (lf 1695823) (lf 893035) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 1597504) (lf 13221568645) (lf 13221568645)) (lf 3557187603) (lf 122609976631495) (lf 2089207)) (node (node (lf 6493974569610265067656) (lf 15033368672) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 565315) (lf 139103053717709) (lf 3350935)) (node (lf 990879889489084564) (lf 468418346611163144) (lf 59930430971973) (lf 3195211)) (node (lf 468400752277372964) (lf 16040714439) (lf 16980484301) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 516155) (lf 14564368585) (lf 17114816699)) (node (node (lf 46731190509573) (lf 16912449643) (lf 46731190509573) (lf 46731190509573)) (lf 97926090784102505085681668) (lf 6510338127) (lf 3244315)) (node (lf 4362346525) (lf 745549) (lf 56631493189671) (lf 3309923)) (node (lf 1532079) (lf 15101206735) (lf 17114718383) (lf 14362001443))) (node (node (node (lf 9731907719) (lf 17047249022) (lf 9731907719) (lf 9731907719)) (lf 4362510381) (lf 14967070875) (lf 1153060609606975708)) (node (lf 1252047976952643590) (lf 47834058006599) (lf 1008928926708973774) (lf 3162411)) (node (lf 319523) (lf 5436448837) (lf 66527500755045) (lf 3309947)) (node (lf 15906218125) (lf 5839151123) (lf 1153052362329948336) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 13422362676) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 9002984002601856041108) (lf 2056403)) (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 8523341883) (lf 123709890978005) (lf 17249067261)) (node (lf 10404369013426366930962) (lf 127008023044231) (lf 9445746397716005126304) (lf 3350935)) (node (lf 56628003282983) (lf 5436465167) (lf 1941739) (lf 10469408796))) (node (node (node (lf 13221666949) (lf 15033172032) (lf 13221666949) (lf 13221666949)) (lf 1466515) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1614019) (lf 9298167940976811344076) (lf 3293449)) (node (lf 2214780943) (lf 128106595147973) (lf 468429893160960036) (lf 3342667)) (node (lf 385069) (lf 16040714383) (lf 139104127590573) (lf 426019))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 8254906427) (lf 6376104027) (lf 68727732019293)) (node (node (lf 10182981046450943836164) (lf 16912449656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125907840344261) (lf 8523604059) (lf 3326241)) (node (lf 6510092321) (lf 12175328519692063703106) (lf 468430992672604198) (lf 3244397)) (node (lf 1053944579064430754) (lf 14027432137) (lf 16040960233) (lf 15301640227))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 8389140525) (lf 68725987057755) (lf 2089087)) (node (lf 14429642887) (lf 47833655336967) (lf 1144036915530088654) (lf 3309867)) (node (lf 1368227) (lf 7315497029) (lf 66527500754985) (lf 9664004112)) (node (lf 4228259887) (lf 14698602707) (lf 1007699) (lf 548904))))) (node (node (node (node (node (lf 548869) (lf 15033172008) (lf 548869) (lf 548869)) (lf 7449468967) (lf 51132995624981) (lf 67076786634802)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 11658630516849915559964) (lf 53332555767885) (lf 69827176415294)) (node (lf 1319063) (lf 98531217785703672605851654) (lf 436900847076114464) (lf 3227955)) (node (lf 55528357437477) (lf 15906513101) (lf 66527500509225) (lf 117657408552976))) (node (node (node (lf 1409359877) (lf 15435874356) (lf 1409359877) (lf 1409359877)) (lf 35737416572945) (lf 52232641372183) (lf 9224480056518695862450)) (node (node (lf 44533509398543) (lf 14362280022) (lf 44533509398543) (lf 44533509398543)) (lf 139650796044462) (lf 139103053766813) (lf 3187075)) (node (lf 119859250946194) (lf 44535120453701) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 15503515783) (lf 7449731087) (lf 68726792429645) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 983104) (lf 1543577607) (lf 1543577607)) (lf 3557072917) (lf 119311441764553) (lf 8523833403)) (node (node (lf 3422740499) (lf 15435915366) (lf 3422740499) (lf 3422740499)) (lf 46734412161093) (lf 53332690034775) (lf 3326223)) (node (lf 6375858199) (lf 8560262142083443769540) (lf 8707908163813707907236) (lf 3178845)) (node (lf 876603) (lf 53331750395977) (lf 13503584176538450182222) (lf 1597475))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 1126004372998078618) (lf 8255168603) (lf 141304224768237)) (node (lf 14295474325) (lf 125908377247941) (lf 123710025195735) (lf 3309861)) (node (lf 10625756967207516209168) (lf 1695939) (lf 127008828350631) (lf 3285391)) (node (lf 368677) (lf 14027399313) (lf 17248936113) (lf 1925155)))) (node (node (node (node (lf 286739) (lf 1925160) (lf 286739) (lf 286739)) (lf 11879702695) (lf 50583239802900) (lf 2007251)) (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 11658900732827557789724) (lf 53332555702301) (lf 140203773386943)) (node (lf 1220745) (lf 113812943986823) (lf 141302345490593) (lf 3195197)) (node (lf 55528894341157) (lf 15906611405) (lf 15638241481) (lf 15771762704))) (node (node (node (lf 4630814725) (lf 16912449588) (lf 4630814725) (lf 4630814725)) (lf 97318457409680) (lf 51682885550102) (lf 138554908639444)) (node (node (lf 2951695233922430500872) (lf 126458870415456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4362477601) (lf 139103322218701) (lf 3260675)) (node (lf 6241394717) (lf 44535120437257) (lf 59930162520133) (lf 3293511)) (node (lf 26940786663433) (lf 16040730831) (lf 16980484325) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 1564839) (lf 14564384969) (lf 16980599003)) (node (node (lf 46731190509587) (lf 139653412798566) (lf 46731190509587) (lf 46731190509587)) (lf 55530236715013) (lf 69825498701911) (lf 3293461)) (node (lf 423372451980951566) (lf 8560262142083443769480) (lf 1892455) (lf 3342685)) (node (lf 1532077) (lf 123709085573321) (lf 16040911055) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 3959857181) (lf 14832853203) (lf 139104664527069)) (node (lf 1237015) (lf 8412634141899923931268) (lf 140202833862863) (lf 3227943)) (node (lf 15100813457) (lf 1925339) (lf 9076870068535266164902) (lf 3187075)) (node (lf 15906250925) (lf 6107603027) (lf 1153052362330144976) (lf 1335416)))) (node (node (node (node (lf 1597573) (lf 524340) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 9003002018649834406084) (lf 2023635)) (node (node (lf 3154255887) (lf 14228062292) (lf 3154255887) (lf 3154255887)) (lf 4362592303) (lf 68725718556701) (lf 9445881521099197104318)) (node (lf 1777801) (lf 127008023109831) (lf 9445746397716005191888) (lf 3326269)) (node (lf 94569074278532) (lf 5436465223) (lf 909419) (lf 10469269532))) (node (node (node (lf 10000375941) (lf 13422362688) (lf 10000375941) (lf 10000375941)) (lf 3959840787) (lf 122609976533143) (lf 16577781975)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 581699) (lf 121510330736797) (lf 3178761)) (node (lf 990879889489084556) (lf 468418346611146760) (lf 59930162274341) (lf 3244363)) (node (lf 468396903785332744) (lf 13893165199) (lf 16980484269) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 483379) (lf 15101272265) (lf 16846119099)) (node (node (lf 46732801187861) (lf 16913358972) (lf 46732801187861) (lf 46732801187861)) (lf 97926681079912863791333380) (lf 8523620447) (lf 3277083)) (node (lf 6509830173) (lf 876621) (lf 61029808136231) (lf 3342691)) (node (lf 1925295) (lf 123709085573265) (lf 140203773452495) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 4362510365) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (lf 1237139) (lf 56630151028807) (lf 1144037465621479638) (lf 3195179)) (node (lf 417827) (lf 6241787981) (lf 57731273498697) (lf 3342715)) (node (lf 1062946280693858444) (lf 14430150867) (lf 1153052362061512880) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 14227767348) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 9003002017000365523092) (lf 2056371)) (node (node (lf 95667176464518) (lf 125358687682646) (lf 95667176464518) (lf 95667176464518)) (lf 8523341871) (lf 139103322218715) (lf 141304359002337)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 9445746397715736690848) (lf 3178821)) (node (lf 56627600613383) (lf 6375989319) (lf 1958123) (lf 10469507100))) (node (node (node (lf 13221798021) (lf 15301640256) (lf 13221798021) (lf 13221798021)) (lf 12550824083) (lf 9076770979996205891734) (lf 8523849851)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 1630403) (lf 8265136760400524181660) (lf 3326217)) (node (lf 4228128791) (lf 110514274869385) (lf 486444291670442020) (lf 3178833)) (node (lf 368675) (lf 8781650092566125265038) (lf 9298226494919463764140) (lf 1335348))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (lf 3959840795) (lf 6241869907) (lf 8389615725)) (node (node (lf 10537312403) (lf 17046683768) (lf 10537312403) (lf 10537312403)) (lf 112713432342661) (lf 69825364418639) (lf 3178789)) (node (lf 35736342732817) (lf 1695949) (lf 495453140528185382) (lf 3309933)) (node (lf 1417261) (lf 15101206733) (lf 17248936173) (lf 15302156388))) (node (node (node (lf 13490004101) (lf 126457259802696) (lf 13490004101) (lf 13490004101)) (lf 8389140509) (lf 53332555816989) (lf 69827243663423)) (node (lf 1761431) (lf 56629748359175) (lf 1843297) (lf 3326251)) (node (lf 1466531) (lf 5167947789) (lf 57731273269289) (lf 9664102416)) (node (lf 3288719375) (lf 14430134419) (lf 1007667) (lf 1597480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a2325c59b0c95 0x133421448e385f6 0x12e43d948e58602 0x23a613b867911cf) (w 0x10aa475c63f0d0d 0x3940cb48ed87da 0x19942fe840c91df 0x23ce2fe868691e3)) (q (w 0x19da47ac38d0129 0x10e233bc67b0c16 0x153233dc63309e6 0x15aa2a3c5470c1a) (w 0x1a422a6c6190c46 0x187434846198c6a 0xf417748f78c2e 0x19c420b841b0b5e))) (q (q (w 0x23e61fc862b0c9e 0x1066210860f0831 0x18ac338861d0835 0x18ac32686708843) (w 0x23f61f6840e91f7 0x110247fc6330879 0xc2c21dc43b0c2e 0x16bc412444189d6)) (q (w 0x16bc4474901905e 0x184c33849039132 0x241e2928558920b 0x24264428455112d) (w 0x242e40e8455103d 0x212c41f85af11f5 0x1cd2486c8391092 0xf9428b490f8ee2)))) (q (q (q (w 0x244e32686749223 0x245643d84551119 0x245422b845310ed 0x21ec227889c922b) (w 0x113422b8878922f 0x180429e4917922e 0x246e2d785429233 0x247641b84551071)) (q (w 0x1a0a48fc311087d 0x248e21489218bfa 0x20f2492c2db082d 0x22e2493c83708ae) (w 0x19ca494c88908ae 0xc4c21d492b8c9a 0x1062497c4ed125b 0xf94290493185b6))) (q (q (w 0x24d62d786769267 0x207a49bc62b112d 0x1d4439d49398c56 0x24ee0e4835d0dfa) (w 0xe9e1d183a71245 0x1bfa491c3130045 0x10fa37fc1c90d6a 0x1db4369493d8c1e)) (q (w 0x1e74073881e8da7 0x12e4315841a927f 0xd341c1834e9283 0x1fbc43680229287) (w 0x2516307867490db 0x12ec4a3c5b50ced 0x252e31c856e9293 0x248a4a6c2a303b9))))) (q (q (q (q (w 0x5ac41e4923857e 0x25462d28676929f 0x24b24a9c3ed0821 0x5ac08c492d89ce) (w 0x255e322868692ab 0x10424acc64f08ed 0x1bf40e4495b8c0a 0x100409084768dfb)) (q (w 0x257e479842a92bb 0x24c2238c4710c4d 0x20408c4961896e 0x2596170854892c7) (w 0x10a24b3c3dd06a1 0x13442144969899e 0x25b60ae850892d7 0x17241ae890f0ec5))) (q (q (w 0x25be14d82b0921f 0x25ce10c897182ba 0x1aaa4bac64d0d21 0x4437c89778eda) (w 0x25ee14d88ea92f3 0xd7400889770e6d 0x25f63b6873692ef 0x25a24bfc2cb0819)) (q (w 0x16ec2a1498187da 0x26162dd85449307 0x14f24c3c08d016d 0x135c28549898316) (w 0x1ace35a86b29317 0x1ad620686010a71 0x195c4c6c23b0c4d 0x62c0da465787fa)))) (q (q (q (w 0x2646262897a931f 0x103a4c9c64f0c4d 0x265e245899581ae 0x26660c585850a79) (w 0x7be2fb81ef0bdd 0x7722dfc5ef0b7e 0x16140db499b8caa 0x1ab43558010933b)) (q (w 0x1ab616584148d57 0x18161248605081d 0x20924cfc4d70a11 0x1daa4d0c81d0596) (w 0xdf433249a38dfe 0x269e1e4877e934b 0x7224bcc9790391 0x17f433246f98df2))) (q (q (w 0x1cdc1ae49a9881e 0x26ae2d785448e6f 0x4e24adc95b0491 0xb1420849ad810e) (w 0x26c62ff8686935f 0x424d9c4870819 0x1422352c6a70d4a 0x3bc21746a78916)) (q (w 0x266e2d1899a936b 0x1a4a4dbc4c50a11 0xa544d149b98c9a 0x1a0c34382090b92) (w 0x26760c5899c9347 0x20524ddc22d0171 0x2da4dec805099e 0x12e420d49bf80f6)))))) (q (q (q (q (q (w 0x270e0ab85089383 0x25b24e2c3f70879 0x21c4df49c789a2 0x272e142879e9393) (w 0x2736271829b0d0d 0x273e12486030a75 0x35c4e8c49711f9 0x17dc1c385f093a7)) (q (w 0x85610a80a093ab 0xd224ebc497081d 0xa9a4ecc44b07ca 0x10e24edc1cb039e) (w 0x10fa4eec3fd09ce 0x277e31d810107fe 0x152a4f0c2e7082d 0x7c409c49e3858a))) (q (q (w 0x170c2e2893a93cb 0x27a6300855c93cf 0x14824f5c5290ad5 0x10424f6c4af07b6) (w 0x27be19283ed1342 0x147a4f8c3d50a3d 0x10ba4f9c3d509d6 0xbcc2ae49f585f6)) (q (w 0x27e6162853c93ef 0x21fa4fdc5c10ad1 0x19ca4fec5870afa 0x19cc46b49ff8b5e) (w 0x280e02d856c9403 0x1a42502c4e311d9 0x18dc2b84a078b9a 0x282e1c385209413)))) (q (q (q (w 0x15aa359c6b30021 0x18dc2b64a0d8c62 0xcda507c5290b12 0x28144524a1180de) (w 0x2532502c0ef01fe 0x14942ad42a5854a 0x284e27688fe929b 0x157250ac6a31091)) (q (w 0x286617d8a178a4a 0xd3a50dc63f1399 0x106a50ec3e50b1a 0xbcc4fd4a1f8956) (w 0x275e06b89d693f7 0x1072510c5290ad1 0x18fc3424a23806a 0x1a542ea899a944b))) (q (q (w 0x25f43904a278d32 0x152a4bec2d706ba 0x28ae3388a298c36 0x1a5e34b86130d31) (w 0x85234cc03b11e9 0x168c32c405d80ba 0x176e2cf85da842b 0xc82191c2bf0645)) (q (w 0xb0c2954321857e 0xc7e15f831e8a57 0xbb2178c2bd05e1 0xaf417742ed857a) (w 0x1106225844085df 0x65a0d4c17d0351 0x16542d6419782f6 0x16ae2ca85aa8b5b))))) (q (q (q (q (w 0x68a0d0c1750341 0x5dc11c41a382ea 0x19660bd88ee8473 0xb5a16cc2b505b1) (w 0xadc18242d7856a 0xc2615b8308860b 0x642183c2b7060d 0x165c2e5419182e6)) (q (w 0xb5615a82d48b97 0x17222e3c5970b8d 0x166429345c98b2e 0x64e0b981928a4f) (w 0x24ba0cac1730329 0x18a44c248ef8896 0x24be316896491eb 0x28624b2c1691391))) (q (q (w 0x18a451549858aee 0x23e61b688f89393 0xe9a474c62b11d1 0x12444e143a789be) (w 0x279e2cb89e69433 0x42358c6b10021 0x1abc00846a98d52 0x1abe37a81c88023)) (q (w 0x72237ac6f70391 0x1c1c11c41c98df6 0x1bee38482388def 0xd7211cc70b0471) (w 0x1cd41ae47078e66 0x1c2e39c835c8e13 0xd72399c73b06b9 0x1d5c293435d8e7a)))) (q (q (q (w 0x1ce63aa85268e6b 0x192a293c7530a4d 0x1ddc325473b8ee6 0x192e3ba864a8e7b) (w 0x1ca2375c76f0dd5 0x1dbc35747298ede 0x1c1e3b787068d5f 0x1b82293c76f0a4d)) (q (w 0x1dc438746e18ee2 0x1d4e3b8875a8e1f 0x1bd2354c7710d51 0x1dc438446f58ee2) (w 0x1aee3b686ba8e13 0x1b8a365c76d0d95 0x1db437746e38eda 0x1c863b687208ddf))) (q (q (w 0x1bda396c76d0e59 0x1d9c37246f78eda 0x1c8e3b387228dcb 0x722008c7670021) (w 0x1d9c38541c98ece 0x1af63a886bc8e17 0x1b3a362c7510d89 0x1d4436c46cf8ea2)) (q (w 0x1c963a887248db3 0x1d0a397c7510e5d 0x1d443a647438ea2 0x1ac63a886b08e9b) (w 0x1b1a399c7510e65 0x1c7437446c78e3a 0x1bce38e86f28dd3 0x1b4235fc71d0d7d))))))) (q (q (q (q (q (q (w 0x1c7438b46d18e3a 0x1b7638e86dc8e2f 0x8a382c71d0e09 0xd9c011471d90d2) (w 0xb06160802286cf 0x8a15ec2bd0045 0x219c01147518f8e 0xace15980228eab)) (q (w 0x8a15fc2bf0045 0xd8401142c38586 0xdb61b6802286c3 0x8a3abc7ff0045) (w 0x213c011475b90be 0x1db642980228ecf 0x8a3b7c8350045 0x21d4011477190e2))) (q (q (w 0x1dd642b80228ee7 0x8a3bbc8630045 0x206c01147c790b6 0x8e3d180228fff) (w 0xdc2010c02106e1 0x5c1b847a38f96 0x7600e8370802f 0x1c721b8c7eb0f45)) (q (w 0x604295471d8fd6 0x5c60b887508a57 0xaca3a8c7e90ea9 0x60416142b38f92) (w 0x1cd60bc87348587 0x149a39cc1790e71 0x1eec3ab452782f2 0x1d5e3ef875a8eab)))) (q (q (q (w 0x1db23adc7cf0ecd 0x1f0c3b747678fa6 0x1dbe3f987708edb 0x1dd23b8c7f70ee5) (w 0x1f8c3bb47738fae 0x1dde3ed87c68eeb 0x8a3d1c7bf0ffd 0xd8c47c40238f32)) (q (w 0x1f2e0ae898a8f8f 0x273a3e7c6030491 0x3dc3b647d38316 0x62c2a047ff81f6) (w 0x9dc13c87b49037 0x161c2c1887c906b 0x163c1708350909f 0x21b242bc3e510a7))) (q (q (w 0x234c00b801d0042 0xf94172835090b7 0x3dc15e485f8b1e 0x3dc436486381f6) (w 0xf7c2f7486781f6 0x13bc00e48698b62 0x35c208487189d2 0x207417d882690eb)) (q (w 0xfd417e86aa91f3 0x1cca1fac42b085e 0x22224e7c4e109b6 0x21da515c8c50596) (w 0x1e72516c88f0b02 0x28c613c8a2f84fe 0x28ce27783d50a2d 0x28d607d80f70f45))))) (q (q (q (q (w 0x199251bc2c5083d 0x25da51cc53b0bf6 0x25e24bbc3f107de 0x1a524bcc19d033e) (w 0x6640da4a3b8c9a 0x13244ab4a3d8306 0x28fe30e843e92af 0x6d2520c4cb0a11)) (q (w 0xd72521c17502e6 0x11ec2064a4588f6 0x29262648508948f 0x18cc51d4a4b88f6) (w 0x293e23c8950949b 0x2922528c47b1481 0x135c3444a4988fe 0x2956187834894a7))) (q (q (w 0x1db2492c4b51249 0x295e00b801d0042 0x236c00b801d0ee1 0x21c03e80bc94b3) (w 0x296e23c840e80fb 0xa743434a5d8cf2 0x5e429d87dc853b 0xec1774a5f82e6)) (q (w 0x166c3324a61871a 0x7f4100868494c7 0xae415a840c94cb 0x7f4100868894cf) (w 0x1c22535c22914d3 0x29b61e5874114a2 0x29be38387590b59 0x29c62ca81e506f2)))) (q (q (q (w 0x1a0a537c59514dd 0x1abc3804a738b92 0xb42a047018452 0x29de383873e94eb) (w 0xc4421c4a798796 0x7942d64a7b8c6e 0xb54359872694fb 0x10f253fc2b5005a)) (q (w 0x25d2540c3f7088e 0x166429d4a838d3a 0x2a1e34e8a4c950b 0x6da531c59514c5) (w 0x1ad2544c17502e6 0xf2a545c5a705a2 0x14c43034a8d8e86 0x8040fd894c8a63))) (q (q (w 0x2a46292853a951f 0x2a4e1cf83a50ab1 0x14e254ac5cd0bed 0x4740a64a978a4a) (w 0x29d60c68a749533 0x150254dc3c30e6d 0x1d8254ec37b0702 0x2a7e2ca8a7d0dfe)) (q (w 0x2a862cd85970d05 0x2a8e14a86470d0d 0x2a96424869d1095 0x15a2553c3810a71) (w 0x17342c68aa98622 0x1d6437581a29557 0x142c1cd8682955b 0x16545424aaf89a6)))))) (q (q (q (q (q (w 0x14c632e8530950b 0xaf2558c39d0a15 0x198c2a04ab3807e 0x2ade2928606956b) (w 0x1d5a54cc1ff1531 0x2ae600b8021003a 0xac255dc5cd0d35 0x16341a54abd852e)) (q (w 0x1a7433a4abf87ce 0xa443434ac18c9a 0x2ace0bd8ab29587 0x1ad252bc84514ad) (w 0x1722562c37506f2 0x8b42fa47658eca 0x2b2637781a2958f 0x14f2565c6470d09))) (q (q (w 0x174c4ba4acd8a46 0x2b462db892a959f 0xafa569c19904a5 0xde44784ad58042) (w 0x1d7c2d54ad786ea 0x1dac2e44ad98e66 0x22c2db81f695b7 0x2b7e244850895bb)) (q (w 0x2b8610d82210df9 0x2b8e2e881a50ad5 0x8400b801d0ee5 0x18d43494ae5914a) (w 0x110c310856895cf 0x2ba62c683110b9a 0x10fa575c61b0d35 0x2bb631d83130206)))) (q (q (q (w 0x1032577c12b08d5 0xa6c3444af187de 0x2bd6328867895e7 0x27562c685cd13a9) (w 0x29ee22383f714f5 0x10ea57bc5c10d05 0x85c0ee4af985e6 0x186c328856d0ad2)) (q (w 0x85e33b86750b6e 0x2bee1e883dd10b5 0xbba57ec4790a11 0x27dc2214aff802e) (w 0x134c264873293ef 0x2c0633185088993 0x2962523c3ef148d 0x1a6a52cc8db0042))) (q (q (w 0x12442844b03876a 0x168c34888da960b 0xc4c56a4b078b3e 0xc4421d4ad58616) (w 0x250c178834c9613 0x5fc4c983709617 0xd3a586c2c3057e 0x14aa587c07707ce)) (q (w 0xd41a3452b8b42 0xbc41a34b11869e 0xc4c081843a9627 0x2c5e1ff82c0962b) (w 0x4e258cc63f0d05 0x12d447d4b1b811a 0xe7c2854b1d8b6a 0x1ba40c84b1f8662))))) (q (q (q (q (w 0x2c7e1e18b1e9643 0xac210fc21f1579 0x299c4284abd951e 0x2c961c582ee9647) (w 0x2c9e1e184d50a15 0xc12549ca930a15 0x1c943af4b2980a6 0xb4595c5ab05ae)) (q (w 0x23c2596c40f03d6 0x1562478c5a705a2 0x2a4c597c39b072e 0x2cc63b185ca9527) (w 0xadc15a83311099 0x2cd627884389667 0xc82555c6331555 0x1a9a2b1c563076a))) (q (q (w 0xf3c28f4b3782c6 0x2cee31a89b89673 0x19c259ec4c50d0d 0x13142144b3f8d46) (w 0x18a42d786709683 0x146a5a2c64f1687 0xb2c1994b478d42 0x2d2e02d83209693)) (q (w 0x2d3621e843f09d6 0x17e2501c0591405 0x3fc21e4b4f8b62 0x2d4e2db867696a3) (w 0xc825aac0790581 0x15ec4054b578766 0x1c7c16b4b599002 0x13442824b5b8d4a)))) (q (q (q (w 0x27a64f488e296bb 0x2d7e06f80e50ea9 0x2d860ae84d10a15 0xd725b1c5290a89) (w 0x10fa5b2c3c30da2 0x16bc33c4b6787ee 0x2dae1e085f496d3 0x14f45b6c1e914dd)) (q (w 0xe9e1d383a896df 0x19da1d4c3f7082d 0xf942fc4b718956 0x2dd60818b6696e7) (w 0x103a5bbc3e50a3d 0x106a232c45d08ca 0xc825bcc417007a 0x12245334b7b8a52))) (q (q (w 0x2df6245841494cf 0x21ca59bc4cf166d 0x112c28b4b7f92d2 0xb8c20c4b8187ca) (w 0xb844264b8381d6 0xfa428e4b8590ba 0x217e03f885e970f 0x2aea5c4c3e50a31)) (q (w 0x2043c14abb8c62 0x2e3618685689717 0x14f25c7c6310bae 0x18c45034b918b06) (w 0x13b44758872940f 0x23c09c4b93898a 0x2e560658410811f 0x2e5e27583cf0a31)))))))) (q (q (q (q (q (q (q (w 0x1ff25ccc6371551 0x19c1998b9b8b0e 0x1a5a5cec2b5056e 0xaca5cfc5d309de) (w 0xf545d0c021002e 0x27fe31489fe9747 0x2e9603f8b9d1099 0xad415b85870665)) (q (w 0xad40c58b90974f 0x7cc0cb4b918576 0x247e31b891e9753 0x10725d1c3df1745) (w 0xf945884bab85c2 0x12e433c4bad8622 0x2c445894baf8c56 0x2ec63158a1e9627))) (q (q (w 0x4625d9c5b50ce1 0x2ed607281390062 0x2ede21e83b3087d 0x2e8a5dcc2270561) (w 0x98c34a4ba390ca 0x18421e426584ca 0xc6421d40618872 0x2ef60ae82b09777)) (q (w 0x14825dfc94905d9 0x18f43034bc187be 0x2f1617085429787 0x24925d5c62d1755) (w 0x24961fb84470c56 0x270631580e71381 0x4625e3c3f70892 0x2e5615a82b9172a)))) (q (q (q (w 0x25125e4c3131285 0x187433a49458c3a 0x184c30e80609797 0x282e5058676979b) (w 0xd225e7cba70ff9 0x2e8a5e8c3db05ba 0x193c1ef83d5003a 0x1a8c2d786710a42)) (q (w 0x24b400e4ba390ca 0x13b428b492d8882 0x2f561fd841a97a7 0x2e86432801d1741) (w 0x13ac5ddc0fd1775 0xc4c5e8892c97af 0x462496c07901fa 0xfec5d54bd18196))) (q (q (w 0x2f6e273895897b3 0x2f7615a82b70665 0x2f7e27384eb1741 0x1825f0c42910a9) (w 0xffc48f4be387fa 0x2f9e04680bc97cb 0x2fa617085290a85 0xd1a5f5c4c50a15)) (q (w 0xc2c1e8858f05c2 0x1e41d6834897db 0xd9a5f7c0fd0876 0x13442844bf180f2) (w 0x2fd6190843897e7 0xea25fbc4890819 0x2fc41a643a985c2 0x1f2456a8ba113be))))) (q (q (q (q (w 0x2df44284bf190ca 0x32c06f80e10f42 0xacc42c823d0192 0x10f4576847517be) (w 0x18ec15a8bf107fa 0xa441294b7d81fe 0x2df64b38b7c97e3 0xa4412981990371)) (q (w 0x89c0b282b117f3 0x2ff60ac896e97f7 0x2fec42c8a1310e6 0x21842be8833044e) (w 0xacc11e83ff123e 0x20403c87fd0f06 0x21ac07f8b7d00ce 0xff421e4b7d8c76))) (q (q (w 0xf6c5d08bdf17f7 0xf9c3c14bff8c76 0x21cc0ae896f044e 0x18ec1fe843d09e2) (w 0x30041ee8ba09803 0x2ffc42c88330ffa 0x1fc1a8834d0756 0x142a5becb7d01fe)) (q (w 0x2f7c42c883302ba 0x18ec1fe843d098a 0x10ea5ffc3c101fe 0x2ffc5d083ab075a) (w 0x25943d04bff81fe 0x2e9c03788750f06 0x214415987fd1032 0xfdc1ff8319076e)))) (q (q (q (w 0xad415c843d0876 0x213431d886b01fe 0x299c437431996fa 0x150c600c8510b5e) (w 0x10fc307862107ee 0xc645ef83b310b2 0x1e0a18cc63b01fe 0x1a9c1e487a102d2)) (q (w 0x54415a82b70662 0x18b420b4c03972a 0x11b442c8c0310a2 0xff421e84c517be) (w 0x2e6c5ff83191742 0x3fc4358b7d109a 0x286443743198c76 0x131425484b510b2))) (q (q (w 0x39c21e84170f42 0x18ec1fb862d083a 0x18842a14bdf81fe 0x10f42d8860f17ff) (w 0x2f7c4288c03098a 0x21ac07f8b9b0632 0x30165be884d0c76 0x1e8403788750ff1)) (q (w 0x2e540b7816b0f06 0xae4602885917ba 0xc645ef8851056a 0x213443580ff1736) (w 0x2df44268b9d16fa 0x2ea42a1431990d6 0x2df630786210a92 0x13142688b8910b1)))))) (q (q (q (q (q (w 0xadc206842908f2 0x2f6442882b50572 0x213403f80790566 0x19c0878113174e) (w 0xc6442a886b0ffa 0x2e7626888589737 0x4643d08ba982d6 0x10a406580d701de)) (q (w 0xae415b8411085a 0x9dc3d04c05856a 0x1074604c0e7180f 0x2e6c60288510c5a) (w 0xc6442a88331032 0x12ac25688349817 0x3a420c8429173a 0x30144288c0b16fa))) (q (q (w 0xadc41988191736 0xc6618c88550572 0x215415c82b712d5 0x2f660708bd89737) (w 0x10f423683b31741 0xfdc5ef8417087e 0x21325efc0ff0c76 0x163c18c4c058b1e)) (q (w 0x3fc21688549817 0x303615c82b701de 0x2e4e5338b9310b1 0x2164509829b10e5) (w 0x21bc4288a671726 0x183c314862d087a 0x277c1594b938c76 0x2f3c4268345125a)))) (q (q (q (w 0x5ac5ca8067174a 0xae443288750f42 0x2e964358819056a 0x2e9c28080671805) (w 0x100c591884d1666 0x2e9442c858f179f 0x2e9643587fd0ae6 0x2e4c5d28bdf10a1)) (q (w 0x2e725c9c8330632 0x302408c4b9d82de 0x1bc3c18429173a 0x302c4268ba700ce) (w 0x1ff441982b9056e 0x21ac5c988551032 0x19c5d38c04973b 0x10a40658ba90232))) (q (q (w 0x214443a87a10822 0xadc5c98855173a 0x1ff418c82b50572 0xc66606886b1032) (w 0x16cc2a1410b8216 0x1a4434b860b054a 0x21943e486a10b9a 0x10a426285290c72)) (q (w 0x21542c482b9056e 0x21d618c8859089a 0x18a448d4b9389a2 0x11244288a6710de) (w 0x2e4c2144b9d8632 0xae415b8b9d10aa 0x21d643a85890a52 0xadc5c9c4e30851))))) (q (q (q (q (w 0x300442c4b9d8572 0x2e7442a844d0892 0x21cc29483190a86 0x299c42c4b9d90ea) (w 0x18b44288319089a 0x2e765ce862910de 0x2e745d2cb9310a9 0x21d443982b9056e)) (q (w 0x1a8c49a48758b12 0x140c4378859173b 0x140e23c82b104f2 0x8c45d3c63b04a5) (w 0x19fc214860710aa 0xae415b82910d02 0x140c40c467f8576 0x1c435e86f08a07))) (q (q (w 0x1c0d780ab0342 0x140c4194007801a 0x664103867f000e 0x2c8c2ae85591666) (w 0xc9415d82b717ba 0xac2006c4030af6 0x10b421481470282 0xae415b844d10aa)) (q (w 0x16bc34e86708157 0x21bc0d7c6290c9a 0x2ac419450394ce 0x81c003850310b2) (w 0x15742ac8b3308f2 0x344398bdd1646 0xc9415d82b70806 0x2e6c42c40078af6)))) (q (q (q (w 0x21442298449001b 0x113c0064007800e 0xc64003884d08ae 0x21ac43a88610216) (w 0x21ac5c887fc801b 0x3442e80ab9032 0x12ac3158416801b 0xc661b184f88217)) (q (w 0x19fe41982791031 0x2e92340c63b1389 0xadc13b87a1178e 0x13c45f046bd8572) (w 0x13141dc838b1742 0xadc51d86930ce2 0x193431a800d0572 0x19fc437862b0d3a))) (q (q (w 0x16f429c885c90eb 0x21d415286790b4a 0xaec15a88650f92 0x19fc437864d0c56) (w 0x21d425c8c0690eb 0x21ca43ac67f10de 0x19fc43788750d7a 0x2e1233fc8331032)) (q (w 0x21ac3fe85830b0e 0x17ca33fc00d0cfe 0x13b434846bd8706 0x27162778ace90eb) (w 0x193442a8b9310e5 0x16bc5d18b3f089a 0x5ac2068479056e 0xad420880d70f42))))))) (q (q (q (q (q (q (w 0x19fc42888190572 0x21bc055885d0c52 0x20cc40c827910b2 0x103423c8502959f) (w 0x214456782b9056a 0x140e055885d0cfe 0x5440b28b8b0231 0xad420880cb1066)) (q (w 0x215407f87fd179e 0x21ac281887312d2 0x214456782b9056e 0x21cc419896f0cfe) (w 0x7c40cb4b238a06 0x151409c803f03e3 0x16bc43085290b12 0x454227884d000e))) (q (q (w 0x1044065800d1646 0x1e8415a840d08f2 0x21bc3148819132e 0x3fc33f885114ce) (w 0x140c439896910aa 0xadc43580ab10ba 0x1512591cacf0572 0x1624045803b032e)) (q (w 0xf0443080bd0a52 0x113c4268b33000e 0x3fc314800d022e 0x140c439896910aa) (w 0x21bc2d78219056e 0x89c3c1816914ce 0x1e843fe88331646 0x21ac055885d132e)))) (q (q (q (w 0x206433f8851159e 0x258c5e740078572 0x89c3c18169000e 0x25a442a80ff1646) (w 0x32c3d0850310e6 0xadc5678411132e 0x21ac41982b50572 0x19fc42888190ffa)) (q (w 0x277c0d382b2800f 0x15f44308311141e 0x21742c3884d05ca 0x21ac3fe80070b06) (w 0x48406440ab801a 0x173c5d085038802 0x37c08c833f0ad2 0x15cc12681a70566))) (q (q (w 0x2184294863905ba 0x213417288630afa 0x1c2c1885d0b0e 0x343e4886b0ffa) (w 0x15b419f8b94849b 0x18e42b9867f10a2 0x218c2be88610a52 0x21742c3884d05ca)) (q (w 0x21ac3fe80070b06 0x2ea4126800d0f92 0x254c06b87a10852 0xae415b80ab10aa) (w 0x206433f8851056a 0x15a42e68b7e8157 0x113c19d885910aa 0x18e429480ab08ae))))) (q (q (q (q (w 0x15f4426885d10c2 0x1c2b985870b06 0xadc006886b0ffa 0x1d0c37840078572) (w 0xe2c178400d879a 0x1d9a055c3471622 0x225400e80170042 0x10f418e8b16849b)) (q (w 0x10b219fc6370876 0x16c191467f87da 0xc8e1a38351076a 0xd723c1c6310ad1) (w 0x26321c0c38108ba 0x18c42b747a18c72 0xfc0cb456f8b9a 0x215657a81dc909b))) (q (q (w 0x218606880d90d65 0x21be24f83fd17b5 0x21ce1e783db0039 0xea24c6c2a51675) (w 0xff459a43a98c5a 0x56c2854acf8c66 0x113421d4af58792 0xe5c1834b1181fe)) (q (w 0x2c8e26888ec962f 0x532599c2790f79 0x25bc14d811d014e 0x5a432586d70ef6) (w 0xddc3cb87330e16 0x14243538a51072e 0xfb4303842916c2 0x7140bc800f02ee)))) (q (q (q (w 0x71626887e50f8a 0x1b5e271829b12bd 0x10fa3e2c5fd1399 0x13b458847e581fe) (w 0x2cd6165853c92bf 0x1ae259dc17902e6 0xdf403985ad0ea6 0x1f7452f853d1676)) (q (w 0x5e40b9800b000a 0x169452f41bf837e 0x2dfe1f285f28ea7 0x283a4f5c1a513d5) (w 0x160c3e687dd0622 0x264c0104b858b0e 0x150c55982dd07fe 0x1f624c9c5af0a8a))) (q (q (w 0x131421c844b09ae 0x18fc303868307d6 0x17042e789930fe2 0x2aac0d385690fea) (w 0x1f9c0bb8b850622 0x1f74294863902f2 0x1f342be87e10b06 0x248421549938b0e)) (q (w 0x2e162948aaa9243 0xbcc1888a170fc1 0x840b84b8b82ea 0x26e25c8c017003a) (w 0x1dea5c9c5cd0c62 0xf041f3850b02ca 0x2aa62948aa8972b 0x1a0a5cdc37d0661)))))) (q (q (q (q (q (w 0x23f25d0c63f099e 0xee400e4ba38912 0x2ea61938504974b 0x2f3e2b583b5063d) (w 0x2f6e3de82790f81 0x2cea499c4571265 0x9dc3cb4bdd8b02 0x2f7e3de816b0f82)) (q (w 0x24cc3ee8bdd0f99 0x2f7e3518bdf1686 0x12cc20780d70f2d 0x1fc45ef87bd08f2) (w 0x5dc303863d17b6 0x2c8a5efc3ed02f2 0x18a45b44b2381de 0x4e401d838d05e2))) (q (q (w 0x100c162840d08f2 0x290c11381be96d3 0xd2c2b9858f1512 0x13442148b9505e6) (w 0x2f6c211811908b2 0x6fe3ec83ed0806 0x89c3e680810ef5 0x19c0db81b30b0e)) (q (w 0x1f045918b69037e 0x18f45ed87f102ea 0x1e5c0b981790c0e 0xfb43de87d9132e) (w 0x1ee40bb87ed17be 0x5440e287c0837f 0x5cc0bb8248838b 0x6fc06584598f7a)))) (q (q (q (w 0x2f6c5ef87d9038a 0x1c8c38941bf8fda 0x1e5a0e2c28d05ae 0x1c4e13b86750972) (w 0x1ef2521c61d083d 0x287a389c62b0e26 0x18ac22984ab1796 0x169429f87dc9647)) (q (w 0x107c33b8935058a 0x1c4c3cb861d0972 0x5e40b987c104ee 0x6fc3e8862b0f7a) (w 0x9240658bdb0fe2 0x14fe3de817302ee 0x1fc2389c3ad0a41 0x2da629f8bdb0d46))) (q (q (w 0x181a5cac4cf0a11 0x5dc1f98bcb8c8a 0xddc24d4bdf82f2 0x2f7c5b0896d17c3) (w 0x1d3c34e87f5099e 0x1f0413b80dd0da2 0x14fc5b487d908b2 0x2f6c3f8800f000a)) (q (w 0x1482002c7bd037e 0x25a2007c3e508a2 0x6fe55783970bfa 0x1f8229fc63913d5) (w 0x16042ba87cd123e 0x1ee42c18a8893d7 0x3fc3f6811900ce 0x1f32557c0050faa))))) (q (q (q (q (w 0x143ea8b3b1716 0x1f5407f843f13d6 0x1f743078609000a 0x18ac3e887ed0c52) (w 0x2cee3f38b9093d7 0xd325b4cbdd0fd9 0x2f925c5c2e500fe 0xff45d24b9181f2)) (q (w 0x280c48f843b1286 0x2e2c5c8817101fa 0x18dc29483110ad2 0x5c600287d50fce) (w 0x1f9e00280ff0fa9 0x161c3ee81710f99 0x264a0b8c7ed0b06 0x1ee44ff81b70c3e))) (q (q (w 0x46455780670fba 0x27ac00287d502ea 0x1fb40b984590196 0x1dec11387b89287) (w 0x250c0a881690562 0x1f043de82770f2e 0x2cec2da892a9287 0x143ea84f309e2)) (q (w 0x280e14d87f49327 0x1f044a189eb1326 0xa445438a029327 0x1f544c989430f82) (w 0xbb24a1c7e7000a 0x150c25d8993807e 0x186c31486770a8a 0x116406b879713fe)))) (q (q (q (w 0x1f345ee87dd0b5e 0x250c224844f0fa2 0x1ef43f680050faa 0x16dc2e6898c9287) (w 0x247e227891e9407 0x19ca505c4af1415 0x10f430e89ff0ea6 0x143ea87e713d6)) (q (w 0x15723a9c9430ae6 0x18dc3f087e715f2 0x1f540bc81750ea6 0x1d4e4a18573000a) (w 0x27ae002863b0fa9 0x162430e89f70fc1 0x3fc5b487dd13fe 0x250c2b9817902ea))) (q (q (w 0x1f4422787cd13d6 0x1d4c00287d50892 0x5bc1f4851e8ea7 0x18ac2228a1e93d7) (w 0x2bf449a49f787ee 0x1f445b487dd02ba 0x1ef413b8797178e 0x1d4c26280050faa)) (q (w 0xc1250fc7f10f82 0x156c3ac83a10e52 0x14f41be8a7d0aba 0x1f7452f87e1036a) (w 0x1f342c7858d0f72 0x5cc0058175143e 0x250c2b9800502f2 0x12bc4a3400b8fe2))))))))) (q (q (q (q (q (q (q (q (w 0x13ac2738b3b060b 0x1fc43a9800b0fb2 0x2e59980050faa 0x10643a9c62d14c1) (w 0x1f024a1c41b0272 0x2f0c33c400b8016 0x5e40bb8479080e 0x6d4157899e82f3)) (q (w 0x5e40ba87d90f72 0x1f742d7862902e6 0x1fd43e0845917ba 0x1fb4005844d0d3a) (w 0x143ea84490fa2 0x2c2c387b88017 0x2f6c3f8400b8fda 0x113c3e6400b8016))) (q (q (w 0x1600287d50016 0x1f82005c0ff176d 0x1fb42b9857d02e2 0x1dea0b8c7b9000a) (w 0x9dc113879702d2 0x143f381190f82 0x2a240338175036a 0x5dc3dc82490196)) (q (w 0x160b881730f7a 0x1cd20b8c2bb0e71 0xaec29341738576 0x5de34e8b9282eb) (w 0x2f620bcc4470751 0x113c5c842bb88aa 0x116622888568753 0x285a293c6a11465)))) (q (q (q (w 0x112c5cb47358aea 0x1dee31d8b748e73 0x2fb23cbc45710bd 0x16541c047b9888e) (w 0x1ef625187c68703 0x2a423e0c63315d1 0x124c47847c78aea 0x87e0ac821e8f9b)) (q (w 0x24323e8c44f1259 0xda427d47d5954a 0x124c54544f789ee 0x1f661bb8ac489f7) (w 0x2c2a3eec49315ad 0x22ea3f0c34d007a 0x10323f3c57d0b06 0x1ac4bb8861148a))) (q (q (w 0xcc419983c70786 0xd723f6c00501b2 0x26223f8c47b090e 0x27f45ac47f58a4a) (w 0x217e2ba87f490af 0x25fc478ca4f1035 0x145ad490d8b02 0x262634f8974925b)) (q (w 0x17e250bc6a1170d 0x19c250fc5b7045a 0x12cc3cf4a3394b6 0x296e1c58676948b) (w 0x1fc252fc3891325 0x144bf841110c2 0x2a2e17d85589513 0xfac51b4aaf8a4a))))) (q (q (q (q (w 0x2ae251bc4290662 0x11344f54ab9917e 0x18042074ac589da 0x68602481a095af) (w 0x2052574c58d0699 0x4c0764af98b06 0xbec2164b0b8032 0x18cc1fe84429667)) (q (w 0xd74240840c9677 0x124c4d2840c96b3 0x1a9436480da96b7 0x7840ca4b69800a) (w 0x5860b0850c83c3 0x2dd626b84d11155 0x1de25c3c525115d 0x146a5c5c15702b6))) (q (q (w 0x12c428e47138e26 0x11140854b9187be 0x15c02d843a9727 0x18dc18889dc80af) (w 0x191426c8682972f 0x2f0e3988306974b 0x107a5ecc5810661 0x14225edc60d0c42)) (q (w 0x268a5eec50b06ee 0x144f349a3800a 0x25e6002897893cf 0x42352c0050d49) (w 0x143544011800a 0x25de00289768d53 0x1aaa359c0050d65 0x1435846ab800a)))) (q (q (q (w 0x1bf600286fc8d63 0x1be237fc0050dfd 0x1435746f9800a 0x1bd600286f48d5f) (w 0xfd20e4c0050391 0x1449d43f5800a 0x2b860028ae09277 0x29fa380c0050e01)) (q (w 0x1454f4a7f800a 0x160028860953f 0x10aa430c3c31275 0x1c2c3a54bdf81de) (w 0x13e25f0cbe117cb 0x162c5544bed88da 0x24be2c7892e9553 0x89653c82251275))) (q (q (w 0x16b2600c09b0299 0x14943fa853b06fa 0x7b42f94c038316 0x1a9435b41f383e6) (w 0x1bf436a8a98980b 0x1a2254cc6b10d56 0x133c3444c0789be 0x1dda39dc6070e76)) (q (w 0x22cc0108017003a 0x16d41ee85ee9813 0x3036359835c9817 0xbd41984c0f872e) (w 0x58c5824c118786 0x18ec080843c9827 0x16bc2fc4c1587fe 0x296e1c48a5a982f)))))) (q (q (q (q (q (w 0x19cc33b864f097d 0x30660c58248897f 0x4620fac1f50271 0x1a0202bc0fd00ae) (w 0xbd4214468181fe 0x140b94c1b89be 0x258a60ec2fb05fa 0x2fc5b44c1f889e)) (q (w 0x133426387369843 0x309610085c89847 0x3032613c2a50d35 0x12244b64c29858e) (w 0x30b622a84189857 0x2662617c2e301d2 0x19ca618c2490c06 0x30ce2ce85a30c52))) (q (q (w 0xd942a189930a89 0x2f1261ac5a10b3a 0x16842ce862d0b16 0x30e65ba88ea986f) (w 0x16742d1862b0ce5 0x30f626288ea9877 0x62c61fc547117d 0x66419d81b50306)) (q (w 0x16742cf856b0ad2 0x16242b5433b8b42 0x310e0c581ba9883 0x167c2b580630ad1) (w 0x1cb41834c458b42 0x13d45834c478e6e 0x235a624c36f06d6 0x13744f34c3b9876)))) (q (q (q (w 0x278a625c68511d6 0x16740dd83370306 0x135c28249e38b42 0x167c2d18ae6989b) (w 0x313e318869295cf 0x31462d086390ad1 0x19925e1c6b31785 0x1bfc56d4c538c7e)) (q (w 0x94c17989b495b7 0x315631c8571136b 0x315e46b8baf0f61 0x310a62cc18b1055) (w 0x16244418ab900de 0xdac1b285730b1a 0x21342a14c5b86de 0x16740e88c5d8a8a))) (q (q (w 0x5544b74c5f8b42 0x318e13c882a98c3 0x1a8c46b8c65908a 0x319e2ce83e90bde) (w 0x167c0eb81d1045e 0x31462cf8c5098d3 0x167416282cb187d 0x1044068882a987f)) (q (w 0xf0c1ae89770d66 0x30fc19883c7148e 0x1b40c18449112a 0x161c0dc81b500d6) (w 0x21942c983111106 0x115444a4c3f85e6 0xdac452831f1302 0x86446d8c3f05e6))))) (q (q (q (q (w 0x234c63488b3101e 0x16842b58c450332 0xa445de49818b3e 0xc7c219869b187f) (w 0x8641b5859f0b46 0xcec4154433908a 0x225461b88bf0b06 0x2e64452842907da)) (q (w 0x2294268859f0b42 0x31144c084331732 0x203c10c85a10b3e 0xbcc63488b311a6) (w 0x25c446d433b8c72 0x211463488b30432 0x260662c81b48867 0x225461b88bf0b06))) (q (q (w 0x134418f842907da 0xbcc469836b0846 0x18c42b58199188a 0xafa61bc59f0b42) (w 0x5a408c80e501be 0x5dc13f88d698b3 0x1ec40b182b10522 0x6e403380ff18b2)) (q (w 0x229418888830b0e 0x15ac6228199186e 0x314419d84330c62 0x167c4698c691166) (w 0x211410c85a10fd6 0x75c0e8822f101e 0x211413b882a8677 0x30de621882a8867)))) (q (q (q (w 0x10cc3d88c5900ce 0x203c10c87eb01fe 0x162445f8573045e 0xc7419d81d703a2) (w 0x25dc544882a8fd7 0x1ac03683c70786 0x225416583330662 0x1fac22688b30892)) (q (w 0x203c432859305e6 0x22fc2c688830ae6 0x26023f5c33b0b12 0x15c40cc88bf0432) (w 0x18e42d0859f0fd6 0x203c19d85730b12 0x22fc61b880e8fd7 0x20ac13c8c3a986f))) (q (q (w 0x11741cc8c0c9877 0x10b419880bf06ee 0xb2c208840d0852 0x310e432859307da) (w 0x1b46218c3b1129 0xbcc18f8043186e 0x203c422821906d6 0x30de45288bf1106)) (q (w 0x30dc2b881991301 0x16842cf86390fd6 0x17b42b9880f0432 0xcec2c488bf0b1a) (w 0x1fae4b888b28677 0x235a4c0c3f71725 0x27e420f4b9398c6 0x9dc13c8c5693f3))))))) (q (q (q (q (q (q (w 0x103261bc59d0b46 0x91c20a4c3b88f2 0x31164328a6e9887 0x14ea628c0f10d65) (w 0x4e262bc1e703d6 0x21d201ec03b007a 0x21d62cf85a30c66 0x318e13482750dfd)) (q (w 0x2fd2634c081069d 0x167c6334bf580c2 0x75c0e8822f1166 0x319c4b9884498cf) (w 0x31a62278c6898cf 0x2254635c2cb0fe9 0x20ac62f8c37117e 0xcec46488450c22))) (q (q (w 0x6240dd4c6d901e 0x211410c8c3e98df 0xdac07f84f4987f 0x31b4129436b86de) (w 0x13fc61f869b06d6 0x203c2be859f0b46 0x236c31a833b1192 0x1a842f7436b98ce)) (q (w 0x16742cf83e906df 0x27a617d89e898db 0x236c636836b1165 0x75c0e8822f18ce) (w 0x3016602807286d7 0xf9c2f7869d1725 0x16742cf836b1106 0x8bc63388db108a)))) (q (q (q (w 0xdae46981d703a2 0xdac2f68c3f15cd 0x1904240866498cf 0x31ce2f6836a98e3) (w 0x31d64228c331725 0x2254316824b0c4d 0x168c21483eb07da 0x18d434884c50b42)) (q (w 0x2b9c17d859f0b46 0xcec4648875114a 0x31cc1b5858f1106 0x2f42125cc671166) (w 0xfb4476840f01de 0x12b421987b095cf 0x11e42628ae7112a 0x115c040893313d6))) (q (q (w 0x164443a88a502de 0xcec0eb81d1045e 0x22cc639836b0867 0x2802125c24b18ce) (w 0x21d62ce85a304f2 0x280621f8b4b0231 0xa9a5a5c9790369 0x76e12581db03ae)) (q (w 0x21145028c371129 0x94a125c24b11b6 0x76e415824b03b6 0x17b40ed860910e9) (w 0x76e422836b1056 0xdac2f688751055 0x76e0ed8611108a 0x1dea125c0590351))))) (q (q (q (q (w 0x75c1b5c1a900c6 0x21d6224833b03b6 0x76c0cc84d113d1 0x281619d88c90af6) (w 0x10a426286a10c31 0x167c2d1855d0c02 0xbec2bd81db0332 0x2814459833b1192)) (q (w 0x18664418875114a 0x157443ac5fb1399 0x236c0ed819905f6 0x220c2bd88450c32) (w 0xdaa30cc33b1192 0x75c30c88a50892 0x20aa1b5c1db0676 0xb1417088bf10be))) (q (q (w 0x8bc1f3824b0692 0xdac0d4806303a2 0x232440781db03ae 0x11443f546198676) (w 0xdac42282190c32 0x31b435084328c33 0xcec0ed824b08b2 0x75c0e8822f06d6)) (q (w 0x17b422a8b0e8497 0x92c4598c3f0d26 0x168c30c88db0c6a 0x18c0e8822f0b3e) (w 0xcec0ed836b0352 0x17b463a41a983ae 0x92e13c88d683af 0x75c61a86291725)))) (q (q (q (w 0x21120d4c8450352 0x18a462f41d784f2 0x20ac0eb88d706d7 0x203a0d4c1a90b1e) (w 0x76c0cc8219131e 0x23240d488bf0aea 0x6a6469882b0676 0x75e47186011515)) (q (w 0x103a0edc3ed0819 0xb2c208433b87d6 0x134c2e186828867 0xb2c2408af08c33) (w 0xfcc26c84288fd7 0x1abc3ac4a0585f6 0x2e4e2ab81b6961f 0x2f460c382210375))) (q (q (w 0x14f253bca770799 0x1cd261ac18d05a6 0x2b2a61fc19f0606 0x11743324acb852a) (w 0x9c3554c5f8c82 0x31b6162895298cf 0x312646d86351891 0x152a639c4870a19)) (q (w 0x31d62d0859d0c52 0x1bf263bc6371191 0x2d6a14ac299052a 0x9dc3d84c7987da) (w 0x18a44f14c7b81ca 0x89c62d806f0b22 0xfa43c78883101e 0x17c42fa83c107ca)))))) (q (q (q (q (q (w 0x6a42ce859f0d46 0x22cc46b882b108a 0x316e01a841893c7 0xd724f1cc6513c5) (w 0x2dfc4414c658742 0x6a42ce859f0b0e 0x278c2b988b311a6 0x5943c748b3901e)) (q (w 0x22cc1e083e70a16 0x86c5ee886093c7 0x5745b089570442 0x2d825bfc29b12e2) (w 0x17ec2ad4c7d8782 0x32061cd893a98ff 0x255c13a8a6917ba 0x25c40ae8b610d12))) (q (q (w 0x21942c98aa30536 0x20ac45988db099e 0x321603783349907 0x3122641cc831089) (w 0x320c33e84230d3a 0x235a624c8b309fe 0x92a641c2790d3a 0x92e422882b1892)) (q (w 0x312610182090ab5 0x1e3a643c1570d4d 0x22cc0a88165183e 0x183c1f58a5c8f1f) (w 0x2bb252ec59d0b46 0xb2c6184c89889e 0x31d445f8c318316 0x2974644888305da)))) (q (q (q (w 0x31ec06f86590e3a 0x22541b281d10196 0x2a4c62241d1901e 0x23240c585250f8e) (w 0x183c314891f117e 0x2f7423c847b0cf2 0x16742d1878f0a12 0x235c13a824b114a)) (q (w 0x22cc61b889504f2 0x2a7a1b2c8d31056 0x15c40cc81b50436 0x10343f6848705e6) (w 0x150446486010f9e 0x62c1658c6b1332 0x21942d085930b3e 0x255c4f345939166))) (q (q (w 0x162446d88c90d12 0x141415583c70d3a 0x30cc33c84790a12 0x16742d1836b0c52) (w 0x164a1b5c8b310ca 0xdac45f8c6b18ee 0x9a413a824b114a 0x30dc44a827911ae)) (q (w 0xd921b5c80f1056 0x235c12588a503a2 0x30dc13b87b104f2 0xdac441880f1056) (w 0x211412588a501fe 0x87c1e2893a83a3 0xdae166841486cb 0x2c1a2c9c2cb1231))))) (q (q (q (q (w 0x131426b88db1906 0x2ee20e8c8b303a2 0x74442245a382ca 0x92c452863b1056) (w 0x229426889e283a3 0x232444185f31732 0x167c407857d0b0e 0x15cc0d485a10b3a)) (q (w 0x6a645988d303a2 0x21120e8c0d90d55 0x14c0dc41a98352 0xa52125c3070096) (w 0x144610459d84f6 0xfb447684290b3f 0x2fc33f45a1800e 0x1b4439680db0496))) (q (q (w 0x1966003835d0e6e 0x1b46013818d0375 0x301a38ec69f1475 0xb5c4be8725052a) (w 0x95c11c478f856a 0x97e12f846a8f63 0x1f3e1688aa70819 0x166c0e386fb0c0d)) (q (w 0x1cd41d085ca838f 0x29f43e381ab129a 0x1bee54787610ed6 0x1fb639382d716b1) (w 0x279a407c4610c0d 0x20ae4a681b5030e 0x10a4422c3a11631 0x1d2c24c486589be)))) (q (q (q (w 0xd6424c48838e16 0x229658b8428912b 0x1cda459c599038d 0x2f74284839708f6) (w 0x22fe1f6850b0852 0x23263f887d90a19 0x1cc41ae87eb060d 0x235e168840c91a7)) (q (w 0x236e35987f106ba 0x97e2ff825f0471 0x6dc0dd81fb0345 0x12842588a569233) (w 0x297602981b693c7 0x1262553c4d1100d 0x18f43414b078e8e 0x6f40d14b598cf2))) (q (q (w 0x24640f081950372 0x30de37989189867 0x95c3034c4586ba 0x31d6325860684af) (w 0x1ac437686e71865 0x7840dc4c778d52 0xcac49641e1836e 0x81c0dc4c7b8052)) (q (w 0x27262d789c89907 0xac2644c2791085 0x2a8c2cecae10b3a 0x32362ab86889917) (w 0x16b2647c0210f45 0xd6c24c4c9183d6 0x2a841d0893a86b7 0x24ea649c2b71632)))))))) (q (q (q (q (q (q (q (w 0x1ac411c4c958602 0x5c00e8c8e8473 0x1bb42ac8918992f 0x7ec49d86f5074a) (w 0x319264cc1b70376 0xa54343868908c2 0x8246494c658d62 0x205a649cb1911d6)) (q (w 0x322a64dc461139a 0x2c1c0038733025e 0x24ca583c0070e0e 0xa6c6034c9d8d46) (w 0xc1a583cb070742 0x1acc39680c7156e 0x18fc1d0835d0e6e 0x205a64fc0511632))) (q (q (w 0x1c64d8c9f160e 0x23b4214840f06f6 0xfb420882cb05a6 0x31c35887b0960f) (w 0xa3a3d8c5250c0e 0x6d40d181c3037a 0x14cc48c8073044e 0x181c38786f30d7e)) (q (w 0xc1c063872b0e62 0x14400387b11786 0x21cc00b8c8e851f 0x5ac389852113da) (w 0x20c43ce84570d3e 0x120441189a1105e 0x14b423c845b0906 0x31441ae45338352)))) (q (q (q (w 0x16341f283468f63 0xbcc180882710e7 0x208c4d084570f62 0x1441bd82c5000e) (w 0xb4c29688ed0852 0x103c2088b070a66 0x440e3453387da 0x166c2cc8607018e)) (q (w 0x104400382d30a66 0x23b41f6842900a2 0xc1c2a98606838f 0x14ce1ac8461174a) (w 0x322c619815f00e5 0x14cc4be84990602 0x1ca437486bf0e92 0x1c9c39287210dd6))) (q (q (w 0x24b416b80c70e3e 0x10a4028837b000e 0x1bae23089cc82bf 0x1cdc36f86ef1865) (w 0xbec37587298e0e 0x1c0af82f50656 0x57e214805106f6 0x1bae2d7858f0bf1)) (q (w 0x1a7c3a4c64d1685 0x3146078892c960f 0x30ca647c6f31865 0x1ba44be832b05f6) (w 0x311a64dc35d0de6 0xb34014802f1726 0x120458c83a11936 0x5cc36f8c8e9727))))) (q (q (q (q (w 0x57c40b4c8f82ea 0x32520afc3ed11da 0x1be437b81a30a66 0x2b8439786f50dda) (w 0x7ec40b8aa30442 0xa401781bb036e 0x1c0af8003059a 0xfb4214805106f6)) (q (w 0xdec0038b9311da 0x23b41f6842900a2 0x181c230872882bf 0x14ce63b80c7191e) (w 0x1bde17a832b05f6 0x20bc4188b071049 0x30dc0b947299046 0x15ba583c1b70aaa))) (q (q (w 0x21ec45c88af0b16 0x11e4394456f915a 0xdec628415f82be 0x9b449d4b9380a2) (w 0x9b437a4c378902 0x30dc18089190dda 0x6ec0db81fb0442 0x31461bd8029005e)) (q (w 0x205c62886f71725 0x1bde028837b07da 0x2e4e16682f51819 0x104400386f702bd) (w 0x23b41f68429081e 0x31920afc829038e 0xab460341c78d66 0x24ec1cb83a10a16)))) (q (q (q (w 0x24ea156caa30436 0x1be237bc301033a 0x8841564ac99592 0x20ac62b86f6855b) (w 0x20ae23d80070a4a 0x15b4148862304a5 0xe8431c858d180e 0x66437b8c47104e)) (q (w 0xdec0778bd10372 0x2a8c214805105e6 0x59455f877e97a3 0x311c41383970a16) (w 0xab45e880671056 0x1c40b89a11546 0x144179837b058a 0x11ec47683ed0852))) (q (q (w 0x2d82156c2cb0a5a 0x96c325482b872e 0x20ac0038733051e 0x192e12d8606851f) (w 0xb2c156828f102d 0xfb4214837b05a6 0x122c244847b11da 0xbd41958532851f)) (q (w 0xdec1f688e3059a 0x89c1e542ad80a2 0xa40178b610376 0x1c383897d0e7e) (w 0x20ac299c47b06f6 0xf9c2c5834a8e7f 0x22243ca88cf0102 0x1cfc40b4abf918a)))))) (q (q (q (q (q (w 0x10a4003828f055a 0x311a147c8ed07da 0x20a414742ad8742 0xfb4207841102be) (w 0xa3e0d3856c82bf 0x35424184951819 0x9c01581ba892b 0x246414d8c8c8e7f)) (q (w 0x86c11086f90dde 0x9c015873f036e 0x29dc19b4bd180a2 0x16643034c0785ea) (w 0x5546454c518b36 0xcac4938ae698cb 0xfb4214840d00ce 0x322e10e86f895cf))) (q (q (w 0x9240dd82a91361 0x1be2646c029005e 0x91c13a81b5040e 0x1ac4570829b0d12) (w 0x1c06c80d10d56 0xdec64681c6991f 0x31920e3c41104ea 0x1c5e88c210d62)) (q (w 0x205c55180bf00a2 0xfb4214815f1052 0x191c14e4bd191da 0x78c53486f8853b) (w 0xe84322835c98cb 0x31ea646c6890d0e 0x9240dd860318ae 0x323414f86f9030a)))) (q (q (q (w 0x10441bd829d18ca 0x14435986ab081e 0x1c47683ed0852 0x20fa64acaa118cb) (w 0x1bfc6464c9b973a 0x220a64fc21b0552 0x1a1c34486450742 0xbec0d181b89943)) (q (w 0x1c9437782d70656 0x328414c82950df2 0x2a8c13b8c9f993e 0x62c0c28c9b1947) (w 0x1c64a82350492 0x196c476842900a2 0x10441bd84791542 0x327a64ac3ed081e))) (q (q (w 0x8d412482770316 0x20f45518275038e 0x10a40288007192a 0xdec550865b11da) (w 0x32561f6840f0822 0xb4c0e38c9b1079 0x104423c8c950006 0x10a40288007081e)) (q (w 0x325655088ed07da 0x327e259818b1935 0x32962a081eb0519 0x102c14e8c9f1936) (w 0x1e7c25987110cb6 0x327441b4ca781ae 0x2b9c64f891905f6 0x1e7c4a784b3194e))))) (q (q (q (q (w 0x23b41f6842900a2 0x2a8c6474c9f81ae 0x1aac5508c9f194f 0x14406886a90dda) (w 0x36447683ed0852 0x2f2a64fc007192a 0xb2c1638b93183a 0x20f25e5c0d107da)) (q (w 0x2a8464a8c9f194e 0xfb4214805117a2 0xb2c63b4c9591da 0x163c1a34c77805a) (w 0x1f4a64fc45707ca 0x8046414ca79922 0x8cc37c829f0d16 0x5cc23081850c0e))) (q (q (w 0x31ec17d8b931232 0x10441bd8ca7125a 0x1acc3b086ab081e 0x10a402886a90dda) (w 0x5ce00388ed07da 0x2462345c8f10819 0x2432641c32b05f6 0x8d40b9490d8596)) (q (w 0x10440c582d30492 0x328c424417387da 0xdec476842900a2 0x2a841f6840f0822) (w 0x12041388c929947 0x6240c581851946 0x10441bd8429000e 0x324a651c3ed081e)))) (q (q (q (w 0x71c42484810506 0x328c12482350466 0x10a402880071542 0x103c208837b11da) (w 0x2c6446a4c9387da 0x120c1464ca38b2e 0x24642ab86f71632 0x1be435786ef0e1a)) (q (w 0x6ec11981fb03c6 0x6240148249036e 0xdec476842900a2 0x32a61f6840f0822) (w 0xe8439b848108d5 0x23ac58c8b5b028a 0xa7464788490c7e 0x36406886ab1946))) (q (q (w 0x10a4649800700a2 0x32545e888ed07da 0x1bdc3778918991f 0x142a649c1b70df2) (w 0x32566468397027e 0x328e47288e312f9 0x6e414a82070d11 0x1c5c1958a69051a)) (q (w 0x1fc462387331276 0x1224243847b1542 0x1e3c0e24cab853a 0xa7465583a105ea) (w 0x1c0c481851946 0x265c476842900a2 0x5cc243847b0822 0x2a841f6840f0912))))))) (q (q (q (q (q (q (w 0x71c6548c6482e7 0x103c0b98249046a 0x10a40288aa1000e 0x1fc20b9c8ed07da) (w 0x7165508487192a 0x71e09f83751919 0x71420685090a0a 0x2a840038173000a)) (q (w 0x23b41f6842900a2 0x19da0b9cc8f17a2 0x23143ef88bb1406 0x1e3e16289c90352) (w 0x16242e685290f05 0x272612086069177 0xbec5c9817108c2 0x6240c586b1125a))) (q (q (w 0x1441bd800707da 0x320c60281ba9407 0x1be43768ae1043e 0x1c35586a90d62) (w 0x118c6004bd180a2 0xabc64986c506b2 0x7ec57082270552 0x2f4401481b70376)) (q (w 0x9d450182490466 0x1b16028837b000e 0x1204552878f1091 0x62c49682fb1726) (w 0x11e400381830312 0x198c2d6478f86f6 0x320c49687d318ae 0x1acc35487610dda)))) (q (q (q (w 0x144207841106f6 0x180c47683ed0852 0x12041464a038492 0x1abc649870d0906) (w 0x6dc0dd81e303f6 0x9241198a030052 0xdec00386c50f1e 0x10a4028840f0822)) (q (w 0xb5a241c8ed07da 0x1d2c383872305ea 0x1c361bd84990e8e 0xbec3a3c73302e1) (w 0xc040ba478f85ea 0x1e3c16b897d0e3e 0xdec38686610c0e 0x1e3c3998c748e1b))) (q (q (w 0x3c42414a0385ea 0x9e446a448391da 0x22f442186a10e92 0x165445888d90fa6) (w 0x57c20784790906 0x21f2241c17307da 0x1eb40b588ad193a 0x5ac3894c65915a)) (q (w 0x22e43db8a591252 0x31945a187490c9e 0x31960b589329253 0x181c13484610e79) (w 0xd6e1ab835a98eb 0x323e0d487c30549 0x325624984810e6d 0x1eb2645c2231915))))) (q (q (q (q (w 0x1e92654c8ad0966 0x20f2655c87b0966 0x59c6004a45948a 0x2b9c4a7879e995b) (w 0x30140db4ae78376 0x1aac37c8c8b03f6 0x2adc0d14caf800e 0x246255bc1c304b6)) (q (w 0xa5c37c4cb1980a 0x30140dc4cb38526 0x1be40a68097040a 0x32cc0aa826b0256) (w 0x31da65ac0070d56 0x21ca63bc2fb0656 0x20f441b8841124e 0xfb41218c74924f))) (q (q (w 0x1c60e8007000a 0x22561a9889498eb 0x2d2a65bc26915c1 0x1ac413a826915c2) (w 0x1c44a8bc306b6 0x1d3c06b8c75048e 0x2fc02880d9000a 0x16b21adc279000e)) (q (w 0x206c54e827904ea 0x1d84205835b0316 0xd6e0038051000a 0x1aa437682471905) (w 0x9a45e84b4b81b2 0xd5c1238bd184ea 0x2fc06c8b4b125a 0x2f421abc051000e)))) (q (q (q (w 0x10341ab818b150a 0x2fc06c83ed06b6 0xcdc0378cac86af 0x12640e1825d06ee) (w 0x1d3c230873d04c2 0x80c102814c86b7 0x7fc0fe814c9697 0x30025e8cb4b036a)) (q (w 0x472600cbd10542 0x1bc0b38c0108c6 0x181c11982451232 0xbec60e8c9506b6) (w 0x141f6842905ea 0x1b6c36a86c30e32 0x36435486ed0d56 0x102c06b8843000e))) (q (q (w 0x7f40b3814c86b7 0x2c20ffcc8b03fe 0x301404b820d027e 0x2ba04bc0070372) (w 0x6d2057c167027a 0x4f60038979195e 0x29464582550299 0x155460281b50152)) (q (w 0x118c1218607160e 0x210c355849908c2 0x1c6600388951786 0x78c30385550369) (w 0x532600c28d0e7a 0x6d4052c0a9014a 0x181c5838555180a 0x2a612d825504b2)))))) (q (q (q (q (q (w 0x1c641aa82431802 0x1d3c44a8bc3048e 0x14405f86ab0e22 0x2bc5a54719800e) (w 0x1b6c04b81ad015f 0x2a6204bc0070d56 0x25c64581fd02ce 0x181c321811d0df2)) (q (w 0x1b040c28245010a 0x2fc35586db0daa 0x24cc41b4097800e 0x2d2c2b781510d42) (w 0x322c0da81990346 0x1aac36a82f3023a 0x2464602884b1086 0x10a402886a90dda))) (q (q (w 0x9c400388ed07da 0xe841808171012e 0x124c2408c95072e 0x1423c835b0e32) (w 0x2fc06c86b10d56 0xd5c4218051000e 0x35c47683ed0852 0x7fc05781b8812f)) (q (w 0x181c23486490df2 0x2e4c0c28245010a 0xc9c60e82c71906 0x1b0406b83ed0656) (w 0x1aa437686ab0db6 0x1c05f805101b2 0x4f41418c00810b 0x2a400386ab0e22)))) (q (q (q (w 0xd545e182470486 0x1034042892d06a6 0x14406c8005012e 0xd5c4218007017e) (w 0x35c47683ed0852 0x70c12a8cac810b 0x1264652806f08c6 0x25fc64a8919153a)) (q (w 0xfb417a82fb0596 0x1c4436d86c3000e 0x198c44a40978316 0x102c40d87f51786) (w 0x143a780d901ae 0x30146458ae68153 0x25c054818b1232 0x1aa437683571086))) (q (q (w 0x36435580050e9e 0x1440b9808501ae 0x120c47680bf0852 0x2b9a057c3ed000e) (w 0x62c3e3813d03ca 0xd5c42180970152 0x143a786a90dda 0x21406b80d90d56)) (q (w 0x2fc214805102e6 0xfb4003848311da 0x29460240a9815e 0x95412c898f036e) (w 0x25c0548233156e 0xd5c42180850316 0x1aac354874f0dda 0x1c06b80d9000a))))) (w 0x14424180bf02e6 0x21647683ed0852 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,1108004270019068111),(6,10884011393588319059984),(7,9445746396616023679136),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(30,990900230655549573),(43,8191327264454791561351),(46,13825794191),(48,9076798002144061571207),(62,62871559003799854209179781),(66,299612925120570255235797655593),(71,8117490718327281188997),(85,586853704731496090487578239174),(133,9335065929974743187652),(158,144297005627689582487645614026992335765508),(175,31435539689726116253474836),(176,436899746758762513),(184,222108194734179),(185,4685941420766358315049),(186,213861857525859),(187,140204712976574),(188,1031445275377049801),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(203,11544076420),(208,1324083581899038729),(209,1324114368627269638),(212,235),(215,140204712960220),(223,4685909891720273322016),(226,8275537584379779551982417139482647),(227,67793203913522074354191896891502108695),(228,1806001728584532012),(232,119989023840511190087385094),(235,4058752127208505663561),(237,50583374045252),(240,722988418703555085364703068164),(247,1153052362061512877),(248,11074117764),(249,1071984268623061157),(250,8744747577974843482260),(266,1144052860663316666),(267,42540427923887284243063860831551275170),(271,4362461201),(274,144294679032498808326202026140991415001134),(284,19949416080169151068422148),(293,807168341448865030987638505513),(294,981901280825409620),(299,67076786634811),(303,1000283964893958988116212998162),(306,9445881518899099820187),(327,9076843046387410583687),(330,14905541226988472623148),(334,8523595835),(338,1148546560659128482),(342,2251609940124593074095894045409286),(345,80273342496835),(349,125908377215123),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(362,11953868503918762827780),(363,11953940561512800755716),(364,11953940565911115702276),(374,954875284611965060),(375,1026932878649892996),(376,1026937276964839556),(386,140754468741325),(387,12027736546106405347334),(388,12027736550504854511622),(396,1144037465621381325),(399,963883583378350214),(400,1035941177416278150),(401,591805464962424588981524570308),(413,116004651442196),(415,69823657410009289765077124),(430,15053020595190753755202),(432,923326993851793540),(434,17614238560735380151424584671998345233),(435,932334193106534532),(437,414377899861377029),(438,986377388634980484),(439,9408911464061128679632),(440,119860593524899),(448,15053034108739421585474),(467,38387453479846891496267846),(468,127008023060627),(506,119989355976491107170304004),(524,990910679573102740),(528,77380587570808037050065044),(537,454910297112125460),(541,999917878962077846),(544,1013428127551529110),(556,1031448024021803144),(562,52232909922324),(568,74357940935342691024781490),(577,31435613508228710209495060),(586,2150165700526935801809428260470790),(607,633901773675279406685503455388),(612,122408425186410819356295234),(635,139653010940118),(637,563007134804648013),(641,8080475631340185878675),(659,1148541614803321039),(661,15436906723),(664,37782953708079925550268453),(665,1182081069604079708228341035570928116667260969),(671,1071984270167023791),(675,1062977070777794724),(678,1071984270166614182),(689,1076488417469587590),(713,3837377677628765970468),(718,1000293939048362536085582250013),(719,21460868502579972841578500),(720,28412966877247168575610884),(721,436884902143926289),(725,1639370194458083372),(726,1639378441399271468),(735,633901471222454571343560704204),(739,1648386740300070990),(740,1648378493358686254),(741,1648386740299874350),(749,1144045712428351662),(770,414377898519330836),(780,572024229798355023),(805,53881573171250),(811,9076897086833690337467),(812,649855940684398061813355949069501236170217301732237680644),(827,140754468831452),(829,9408812373322977894598),(831,47834460635158),(832,122060287959253),(837,5192923287630503966083896024932393),(843,1153061708313116862),(844,108313439240333),(850,1751936540138848260),(851,436900846605959197),(852,1769950938648330244),(853,1787965337157812228),(854,454914145604149268),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(858,3984965149814021595204),(861,3252489),(862,8781713156154913759408),(863,3350793),(866,79328117670127037874231218738790359093563732961427474),(867,3350799),(869,3252501),(871,3318037),(872,3837377657284981858309),(873,3252503),(875,69824827367446),(876,3318043),(878,3350817),(880,3219749),(881,3252517),(882,3285285),(884,3350821),(885,9445872502353056833712),(887,3252519),(889,3350823),(890,1769972931565568044),(891,144296839210555928168030771995941166981159),(892,1783483730447679532),(893,67793183675686473214771921759121055785),(894,1819512527466643500),(895,1842030525603495980),(896,32038895664264827462058000),(898,3350833),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(902,9683563515261041362980149100702408300282033438724),(903,3219773),(905,9445746396616225054880),(907,3350845),(910,9408979023552627589310),(912,3252549),(913,3285317),(914,3318085),(916,8117134914161683988532),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,544992186539229222),(923,14610298737421724516418),(924,8302025743298712903840),(925,544472392338743929706584993514618278592562),(926,15053110685878018850874),(927,468400752277233669),(929,3318097),(931,262474119626695511910847709250),(932,1153061709319807196),(934,3318109),(936,80273342496875),(937,1103499020117516429),(938,80273342496808),(939,1026900988382969956),(941,900800198816596040),(946,1783486482179801134),(947,954843394345042004),(950,80273342496832),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(954,1035908187637710950),(955,1008886589873487968),(957,972895731307823239),(961,9408911461862038323398),(967,2150183035919168982243682177048642),(971,125909182521477),(976,9224471042172615540923),(977,80273342496820),(984,2150158273491163044391430826016772),(988,1031442526463713481),(990,9445872496856035664072),(992,9408879931166014644374),(994,69824827514945),(995,544994935452770340),(997,69825498579009),(998,68726255427661),(999,3837377684775725842509),(1000,8634107674520226177159),(1001,3984965149811403989012),(1002,8117134914161683890240),(1004,468429892288651341),(1006,68725181653069),(1008,574473094970082794893888102536),(1010,1108004270019068102),(1011,1035953266741813289),(1013,563005484866117705),(1014,555361594152588743370374906468866600747012),(1016,123314344747336099095494722),(1018,3837386693623106936873),(1023,10134519872),(1031,441403896880578610),(1037,3984965149812410720297),(1045,436896997912928321),(1050,138548934615093),(1058,572025878461669447),(1062,13221855397),(1063,1026930674324283433),(1065,8449581680390435315848),(1066,626471413061316077540284399778),(1067,126457259958377),(1069,119860593524856),(1071,4464575992129231691817),(1072,17614238560735380151456110419145769004),(1073,108312768209028),(1074,572025877991931983),(1075,10134519928),(1076,9445804950009323200717),(1078,80273342496888),(1079,1139534415481462938),(1080,9408893443614701092999),(1081,8523409190730717511876),(1082,69825632854081),(1089,2515281263158786803703400460992540),(1098,12839492374438441771036),(1106,807167736690847856388574085126),(1113,1801498680323637266),(1117,140203236565190),(1119,980480551227332701892322541600),(1124,67792777977970753722514664202713972768),(1129,555361594152593699966346006912925086269446),(1131,454914145604223053),(1133,144296507045541279525348927843585333706756),(1137,463922444504809545),(1138,463924093772251215),(1139,1139532216054775836),(1140,76473782525628768177365045),(1141,69827377741886),(1142,51682885672982),(1143,9408852905719019782279),(1144,633901768509583008069457453097),(1145,69825297276990),(1146,9335097462319832735908),(1147,1153061708313116883),(1148,1035937871297044532),(1149,9445881522748330311893),(1150,50583374045204),(1151,9408839395470833500310),(1152,130300450209844),(1153,1067469668241670228),(1154,9445872512251077689564),(1155,495453140528439366),(1156,119305065365576),(1157,119302649348148),(1158,5192923292768438699446070352977961),(1159,274854729019115366590001463342),(1160,9445746397716005191881),(1161,1153061709319930076),(1162,119303454752840),(1163,119303454769224),(1164,88859885123832280323784710),(1165,9335151507164830122180),(1166,119302649348160),(1167,1040449725517078678),(1168,572017632124526614),(1169,7933005284632488460420),(1170,1139528917520589001),(1171,7305793414797483114560),(1172,5192923322693152948844808465088540),(1173,1153061709319930092),(1174,247610980104290664207699984388),(1175,1031448573777617060),(1176,8117540287063462060180),(1177,1153045214430568608),(1178,140754468774108),(1179,139104663568468),(1180,139104663273524),(1181,262470492037476332793191841836),(1182,9076901584935490994326),(1183,81919253839900),(1184,9335025395928627650708),(1185,544758907139085352214967066772),(1186,140754468700371),(1187,140754468700365),(1188,140754468577437),(1189,1071984270166769830),(1190,495453140528439334),(1191,88521222914112),(1192,140754468700269),(1193,47834460618772),(1194,8302007697010540576904),(1195,69825498669118),(1196,9335052421375286984858),(1197,382843355278901268),(1198,9224371956933029240979),(1199,140202833797318),(1200,7969952819276588228756),(1201,7969898751338625532049),(1202,936835043887792261),(1203,8560262140434176311432),(1204,572010484829143110),(1205,53332153090118),(1206,53332622934081),(1207,69823350833184),(1208,69825498456112),(1209,97315302678593),(1210,9445881522749001547998),(1211,262468981064678267941168398340),(1212,2150190453584585897409895756611588),(1213,69827377741889),(1214,2150183033198643116711202311913476),(1215,454914145604223049),(1216,1139534415213011140),(1217,76473561146694288360972484),(1218,463926292795432998),(1219,62871706505693199774892168),(1220,9408979023553500029150),(1221,69825498578976),(1222,77380661434355422365843618),(1223,3837377660034230853670),(1224,122604070346817),(1225,954875284611965093),(1226,414377900465627165),(1227,436895898602479645),(1228,3726683695789549985833),(1229,1148555905367113890),(1230,3726571094801937383432),(1231,69825498677280),(1232,1026930671908069428),(1233,314473646127153998484904353836),(1234,563017029805252677),(1235,648571678091714612),(1236,563009333223923732),(1237,9335151507164830122148),(1238,8117288054694178070661),(1239,108307600261140),(1240,69825297104947),(1241,436895898602676292),(1242,74356280566222827522080855),(1243,122602056810528),(1244,9445881522749001547966),(1245,7674624745369370738828),(1246,1144031959606616104),(1247,7674566190327676371077),(1248,1139529467276443805),(1249,53332622934045),(1250,9445881522749001441487),(1251,53332488675393),(1252,549493036112322597),(1253,85770296098869),(1254,69827176357953),(1255,14942340133497879494722),(1256,562997787881611284),(1257,562997787881807901),(1258,9445881510651621875888),(1259,562996688168853533),(1260,8302003217603390636168),(1261,17047216301),(1262,9076811514592278274246),(1263,118761685827731),(1264,73752924596188818204934349),(1265,1013431426018943040),(1266,8117346605888185802900),(1267,314470321470415540720478142508),(1268,3837386689776091471910),(1269,1153045214564909201),(1270,77380587521266241387438240),(1271,8412107157513280323604),(1272,9445746397715736682656),(1273,9445746394417134690464),(1274,463922444504735766),(1275,1139534415213011092),(1276,4949452701291341344343972727504932),(1277,9076843046387409870919),(1278,1035937873579024425),(1279,140754468946149),(1280,40878426359450087458638502489129926804),(1281,11510708184479510129546303910325294441523952697394),(1282,572013783632502857),(1283,1153061709118496990),(1284,8781690634858913120422),(1285,9445872500154570481824),(1286,9408911461862038323366),(1287,1040457422433992870),(1288,3837283095438514528273),(1289,9408852906269715611798),(1290,141302344679488),(1291,9408852909568585629841),(1292,68725987065885),(1293,69827377684545),(1294,8523409190730717511816),(1295,9445872504002324045969),(1296,9076870068535266418886),(1297,73752444949314401467441285),(1298,69827377872958),(1299,77380661402821425928437922),(1300,9261364533069014925476),(1301,9371972920119111884869),(1302,8412670170691841892436),(1303,85770296107060),(1304,10470006849),(1305,633901773896676370955582980116),(1306,10134519860),(1307,40545916528959928319303275651009159238),(1308,4612172464368527310884),(1309,9445881522749001416894),(1310,752191854459879465),(1311,9261373529272213880982),(1312,53332488708128),(1313,9261364524271848161428),(1314,1139532208202579996),(1315,53332421550148),(1316,572010485097168925),(1317,572010485097603104),(1318,9445881522747390746814),(1319,140754467790941),(1320,53332421550112),(1321,69826371133502),(1322,65289669037080275546341511),(1323,119860593524800),(1324,1144034165945630846),(1325,140754468577477),(1326,3837242545447534395399),(1327,995412079304810661),(1328,125357748953229),(1329,8389484636),(1330,69827176046639),(1331,68725986992195),(1332,69825296998447),(1333,91883048187080092137390096),(1334,17614238548355979832402798062946484240),(1335,37480722203628425615786028),(1336,37480722203630075017445425),(1337,110621398517228527652814894),(1338,3984965149810598518789),(1339,262472305868950137102397882384),(1340,262470492148165809933201719312),(1341,1040453574143418569),(1342,1639378441399271473),(1343,25390246441303524251942918),(1344,9076798001594171465878),(1345,1148557009711120606),(1346,58830852235300),(1347,1148557008100319422),(1348,144296507045528899218114112860379381407750),(1349,4058752127208774099017),(1350,14942227534160608165904),(1351,468430992873758767),(1352,486445941273698340),(1353,3837386691975785865248),(1354,9445881511203122577584),(1355,486445941273698372),(1357,980480551227314684194674253890),(1358,468429892825489444),(1359,37480722140567033904218156),(1360,8523702366),(1361,69825297129531),(1362,141295700901952),(1363,123151678365736),(1364,9076870067985376272585),(1365,1148544913740849353),(1366,1643869942170574854),(1367,4058752127208975425609),(1368,436900846203305999),(1369,108312969494662),(1370,4612154448320213319716),(1371,88859774353305742063493126),(1372,1026940575633997924),(1373,1148555359436914878),(1374,31435871794158843363450912),(1375,628933389016735290321900470288),(1376,140204713083100),(1377,105011884277854),(1378,1153061707440644241),(1379,9445804952206936744081),(1380,32040297616812779986280454),(1381,69826370871355),(1382,1022374296796299300),(1383,1148538315999994054),(1384,1153061709319930029),(1385,1107989973884387367),(1386,579421832775745762476176982148),(1387,54432000286740),(1388,269902968788186869195566759980),(1389,33551602663459632861003820),(1390,9334845229950213267601),(1391,563003286044188704),(1392,14905446628855839596585),(1393,1108013067185963183),(1394,981902380337037398),(1396,8523368650087532626056),(1397,9408947493957323702462),(1398,972895731106521223),(1399,36875705900513246224556053),(1400,50583642480708),(1401,69826371108929),(1402,53332622778385),(1403,131400163344478),(1404,1143983582705688677),(1405,119860794826872),(1406,121502545199136),(1407,70730573144651400432124101),(1408,563009883315355680),(1409,77078245480477032680317118),(1410,563003286043754525),(1412,8523395679932774949014),(1413,116558702747783),(1414,42041825443638678169279933591151755396),(1415,1643872141999194156),(1416,123709958054086),(1417,574473094970082798742581878982),(1418,999917878962102407),(1419,12027736547755672788998),(1420,69827377872990),(1421,8117490718327281189009),(1422,1153061709319676109),(1423,3837359659931050475552),(1424,15089670863666976956420),(1425,1153060607929000084),(1426,1067478469435760772),(1427,53331616145440),(1428,12027664488512367419431),(1429,32946918275626545650696196),(1430,269901155104287026273338327109),(1431,468430992672694351),(1432,1765480330611507246),(1433,463918595878494230),(1434,3837377684775725768740),(1435,4685909891720541642781),(1436,77379554490087314904653984),(1437,9408839397120100843670),(1438,122604070322238),(1439,9335178535360133865692),(1440,122601385640006),(1441,1153060609606852828),(1442,1153060608197492955),(1443,9408852909568586088608),(1444,3837377677628094857224),(1445,423364206113587226),(1446,4990042282926429514369593045598345),(1447,9445777926760882086064),(1448,1108007568621101266),(1449,140754468700333),(1450,7785431311700773118084),(1451,1035950523265114246),(1452,76473561164703732423573598),(1453,563017029335531597),(1454,53332488675408),(1455,86321663098920),(1456,53332153073729),(1457,9003074085041173471396),(1458,685850821877394178768682688578),(1459,9076770979996407218326),(1460,19949194611137382822494212),(1461,1153052362329686097),(1462,37480722203628425615786021),(1463,20605244974835051226356791550004461634),(1464,1153060608667295957),(1465,9445795942809799827632),(1466,139652338819167),(1467,9445746397715736633504),(1468,9003002018649834406021),(1469,8449631216137508806790),(1470,1044961021792911492),(1471,21103644608692307147599860493128777769),(1472,9445746397716005183689),(1473,8117540287063193264261),(1474,1148544913942175945),(1475,1035951066376331360),(1476,8302034753247350694048),(1477,85771571437601),(1478,74357719601440902302261449),(1479,9408884439714182586569),(1480,9445746397714998100125),(1481,144294679154210597108698960016868626284550),(1482,572010485164728352),(1483,8523409192380991725769),(1484,8781695141208057897161),(1485,4021858626415561875526),(1486,139103590686940),(1487,1153061707440578750),(1488,572025879535558743),(1489,563003285574426644),(1490,69826371084375),(1491,968378385436033174),(1492,3579091739247060246597),(1493,8449581680390569533588),(1494,70126220946839223790018693),(1495,1139548160517644445),(1496,9335065929974743187604),(1497,9445872513900345000141),(1498,8117540257923182280837),(1499,9076770979996205965462),(1500,292768063391268881),(1501,999917878962151559),(1502,53330676531248),(1503,77380587462710649601368196),(1504,9445746396616225038496),(1505,252563344724350999821138575364),(1506,73753182904656193365123273),(1507,139102651064477),(1508,70125667499474967975755911),(1509,1416241614287347687134003805873288013120970758),(1510,1130525566757953671),(1511,4990047236500344315685013342699654),(1512,31435539509557940829028378),(1513,77380661308244735987212496),(1514,9003002018649833898131),(1515,1013428677844263047),(1516,4464566973385440542788),(1517,1022438075987951764),(1518,53332622811168),(1519,83019436843090),(1520,20605184100368234344513846969725632540),(1521,9076798003793396162695),(1522,12876304794493026664514),(1523,62871706577752443885592712),(1524,73753182904657293078077641),(1525,122602056712224),(1526,1144037465621504206),(1527,65289927291497307614773383),(1528,1107983376009314367),(1529,53332488675360),(1530,609136020754362200886062203080),(1531,563003285440184388),(1532,609120302061871577360593395720),(1533,9076798003793396162710),(1534,69823350833169),(1535,9003074085041039106244),(1537,901257829137551587253078556713),(1538,21763099804354644795244548),(1539,1182081068939323718610052077244168261102338056),(1540,1008926177124515936),(1541,9445872507302469804233),(1542,262470492037476332790507159556),(1543,2150158271677700505475193753354244),(1544,3837359664329499680836),(1545,563003286044024861),(1546,122060287959187),(1547,9445872504003733618864),(1548,454892702778335252),(1549,572004986935435337),(1551,7933005263191206428817),(1552,19949194611138482535448580),(1553,119687567288493311217205314),(1554,1648378493358686257),(1555,631424986976139924156146090146),(1556,17614096571487847391846150224063021060),(1557,563003286044188737),(1558,990909029500354708),(1559,120960574890117),(1560,3726625148993387438100),(1561,48855051566222284086320996748709904388),(1562,3837377684775725506565),(1563,20771337599839837449968851085332693036),(1564,9371909829592087273534),(1565,121501739794500),(1566,122604070346814),(1567,4464575992130506661895),(1568,9076870067985376362662),(1569,414377899526103077),(1570,144297005607451744771218019579545409093638),(1571,2150187984958800258232302042628102),(1572,468430992672546863),(1573,2576175541549621358745259415650348),(1574,69825498677328),(1575,9445881521099197178046),(1576,7181320242),(1577,69827377856604),(1578,589329282504707858800415850583),(1579,57181383442477),(1580,534850247008262334054359171206),(1581,8117540287059636330629),(1582,9003074085041039229100),(1583,68726725271643),(1584,69823350833181),(1585,1842030526073315374),(1586,1153045214430568605),(1587,14647012043646870560774),(1588,8560257638483816398993),(1589,31435871794169839217975337),(1590,108307734503444),(1591,3837161484502867968005),(1592,68726725238869),(1593,436895898468458528),(1595,1159757182711809136869282310201778059092312070),(1596,563017029469773901),(1597,247610980067397176060280905734),(1598,114905475375169),(1599,554003234286264358),(1600,2251609936497483573855380341899308),(1602,3837283095438648746001),(1603,53332622876701),(1604,8389484597),(1605,14610298719827592028177),(1606,1010197459362776192571587182654),(1607,140200551743552),(1608,200119438647372),(1609,79328117625517378872391409611159713054468502150250502),(1610,119688268305299409180672066),(1611,1053962173398220852),(1612,79328117714731251028505786785693058710411083075616774),(1613,1139534415547629632),(1614,1139534415548457120),(1615,1031448023216472260),(1616,172884047579944536523232365190066219761692),(1617,1182079708474612026951274028812962803644645380),(1619,901257829137542566309928443924),(1620,9335079443514820132892),(1621,9335047906772287815708),(1623,144297004998900219733260746104014727331844),(1624,400189345531952899826192584628656995876868),(1625,1783483730917580844),(1626,9683608114025689758213178160007292831768263049220),(1627,14905446628855504052265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246411383770019 0x9c015873f066e 0x103441484950b42 0xfb417a82fb18ee) (w 0x9ac570400d800e 0x9ec00386b1196a 0x1c2d080111166 0xfb42148051017e)) (q (w 0x5bc4b1409791da 0x208c40e877f08ae 0x3404b873f044e 0x120c05f80ef0196) (w 0x23b41f6842900a2 0x54c0a6400d810a 0x253460282090416 0x46c5e189790372))) (q (q (w 0x1c35586f906b2 0x340428816812f 0xfb43208aee801b 0xc9c5b04085892e) (w 0x22f40d788d4814b 0x143f880a991b2 0xfb423c80a50822 0x29617a8051000e)) (q (w 0x294057cba90819 0x192c50140a587da 0xfb43c78b93046a 0x1fc400284110237) (w 0xbd41f6847b090e 0x1c0528843015e 0xfb4476842900a2 0x29424480ae814b)))) (q (q (q (w 0x1cea052c3ed0852 0x1c8c13482ab02ea 0xe8416b850b0e3e 0xc11a88e5072e) (w 0xfb421486c50a66 0x102c243847b11da 0x2be23c80a50152 0x54e4968c7b18dd)) (q (w 0x31443038ca302e1 0x61438b828d04b6 0xb5c12487270e4a 0x324a0bac003046a) (w 0x6dc11981fb1086 0x54c0c481e30492 0x2bc0ba892d18f6 0x1444cb80070816))) (q (q (w 0x29447683ed0852 0x22fa057c48708f6 0x2fc06c86ab02ba 0xfb42148051000e) (w 0x104423c88ed0152 0x68a054c3ed015e 0x91408e81b517a2 0x9740a641538466)) (q (w 0x54c303873d04c2 0x9140e1873a82a7 0x30140dc81bb0346 0x440a9813f02b6) (w 0x1aa437686ab0daa 0xe8c0b88007017e 0x2fc35888e50742 0x54e003842900a2))))) (q (q (q (q (w 0x8cc1228c8b1961 0x1c35486ed0d56 0x5340ad822882eb 0x98412e81c10386) (w 0x1c0c0ba86070e7a 0x2fc35881710d56 0x23941d18153000e 0x1405488430fe2)) (q (w 0x11ec057841101b2 0x10a40288997000e 0x2a605288ed07da 0x36449683750a09) (w 0x2a4207840d017e 0xfb42148051000e 0x5cc00680a511da 0xe5c1ba87ec8153))) (q (q (w 0x298c28280d9000a 0x2a4244840f081a 0x23b42148051014a 0x340b9800707da) (w 0x20940d7882e814b 0x11e40b980a99062 0x2be052800d0912 0x24b40ab83750a0d)) (q (w 0xb405f800718ee 0x10a401685a100a2 0x341f688ed081a 0x29605780a502be) (w 0x1034214802d0b3d 0x2be00383ed11da 0x8d43598761194d 0x121c244815385a6)))) (q (q (q (w 0x1c20784110492 0x324440d41758316 0x143b084870816 0x23b40288175000e) (w 0x24620e0c3ed0852 0x300a0ffc1bb0df6 0x141c58b87c703d6 0x62c0ff8c0502b6)) (q (w 0x1aa437687610e62 0x140b9800700a2 0x5d406c80d1000e 0x25fc21488ed00a2) (w 0x340e0840d05a2 0x4f20e0c0a507da 0x14142d48b1704e2 0x7042448a3912fe))) (q (q (w 0x36400280d10e62 0x2a14214805102ea 0x1c1f6818b11da 0x29f20bac0a5001a) (w 0x14940fd8051155a 0x1b4461a8a75036e 0x122c2d080270056 0x57c052800d090e)) (q (w 0xfb421488ed02ea 0x192462b80968383 0x149437d825f0c0e 0x141c1cb8b1706ba) (w 0x4435888b302ae 0x1c02886b30e62 0xb44006897f02e6 0x70420682d30b42)))))) (q (q (q (q (q (w 0x2fc1f68429014a 0x460ba815f11da 0x14141698085181d 0x1f34531840d015e) (w 0x10a402880110912 0x1c1f688ed017e 0x5d40af80a5001a 0x1d2c13b8498801b)) (q (w 0x22f427080118e16 0x3212042c479035e 0x14743c988870782 0x25e3508a171266) (w 0x22dc04b816b1069 0x13140038427010a 0x22f4008408588f2 0x46a008c479035e))) (q (q (w 0x230c64f888705fa 0xe7c00888d5116e 0x1c042842d05e6 0xb14207837b08ca) (w 0x4626883ed0822 0x23145ce84d11171 0x103c23c801111c2 0x178433b401187da)) (q (w 0x18d40b589890a3a 0x1a7445687ad1952 0xb1c17e8b92810b 0x29632689fe812f) (w 0x35c262869d010a 0x3cc002411b89a2 0xb1c04b835d085a 0x2dda0afc0d107da)))) (q (q (q (w 0x136c0af417388ae 0xf04508415f89c2 0x11e450b851d0f26 0x5cc443815f081a) (w 0x13141f686a102d6 0x5d606b87b511aa 0x7060ba84d1116d 0x3400880070236)) (q (w 0xf543278a588237 0x5ac5c8851d167e 0x22e20ffc4b30d46 0x18a42d781ff16ea) (w 0x46c47088c50f6e 0x1314211801101ae 0x1d3444a4011801a 0x29bc13b875f099a))) (q (q (w 0x119413a8a9d0b5a 0x62c1f6840f0fa6 0x7fe2598c648237 0x3cc216804b14b9) (w 0x136c1ae80050417 0xb44114c3ed09c2 0x1a74345818b000e 0x7040c58a8507da)) (q (w 0x1c006811b0383 0x1a2c0ff8a2a848b 0x236a12cc52d0d46 0x22e426684c70416) (w 0x91447087b704b2 0x46c06b80d901a2 0xfb4008818b150a 0x32008c00d000e))))) (q (q (q (q (w 0x235a008c01109c6 0x20fa08dc35d153a 0x11e45528849126a 0x24a2122c3ed081e) (w 0x57c4be8373148a 0x36400384e109b6 0x22da12cc0d71086 0x964470817582ea)) (q (w 0x21212ccaa5000e 0x11e40ba80858e92 0x1c1f68259081a 0x2a9406b884b098a) (w 0x20f20bac24509a2 0x138c0ba42458d46 0x92454e815282eb 0x54e0c5840f0822))) (q (q (w 0x82c0a981c11095 0x3400881750316 0x46a0e0c3ed000e 0x140e084d909be) (w 0x62c542820b02a6 0x1c1f6801102ea 0xe40f84011801a 0x54e079842c8237)) (q (w 0xb4c1c082350d65 0x103c20887d30492 0x1c1f684e10316 0x7062e68c4e82eb) (w 0x210c0f8c4e106b9 0x96600382350d66 0x6b60d881ad0419 0x1c3421684e10f61)))) (q (q (q (w 0x12244eb825918a2 0x1194207849304f2 0x6c61f680070822 0xcd40dc821d0799) (w 0xbf403587410336 0x8364be87091276 0x5c210ec2410415 0xcd42af82d70e4a)) (q (w 0xe641d28047009e 0x1c341068607085a 0x87462882710cc2 0x275c0d8820b030a) (w 0x119420784930912 0x6c61f680070822 0x7ec4218c931931 0x6ec30182330506))) (q (q (w 0x6240148249036e 0x124c13c81b10002 0x1c207841108ca 0x1c11441b187da) (w 0x90c0d8420d8926 0x8ce1be85aa843b 0xfb4628800702bd 0x14a42e68c408483)) (q (w 0x50405842598c62 0x6d4039842d040a 0x4f46578919060e 0x91c13882830dfa) (w 0x1bb435286b70d62 0xdd41bf80070d52 0x1cc412082d706a6 0x36400380050e4e))))))) (q (q (q (q (q (q (w 0xfb410e8c5101a2 0x91c10540b18362 0x440d883ed0162 0x140f840b1801a) (w 0x1ac19941f1800e 0x91c106420585fa 0x87462880b1081a 0xfb4008800d0362)) (q (w 0x82c11481748163 0x2c40c584fb150a 0x44006800707da 0x2c62708c948023) (w 0x10b4599832b1865 0xb5c35980c702eb 0x83600888288363 0x87634e86a31171))) (q (q (w 0x54a114c6a31045 0x1c94373415385fa 0x13c19a81e105ae 0xe7c1cc842d008e) (w 0x13c21642418002 0x1b9c17e806b03c2 0x4120873312fa 0x21634e80848483)) (q (w 0x325a12dc0fb0edd 0x1ca424f84af138a 0x6a441188310d3e 0x303212ec8310c6a) (w 0x97e26d84e10482 0x2fc37386f102e9 0x97c4e7824112fa 0x5d626d84e1005a)))) (q (q (q (w 0x125212ec25d105d 0x138c12e4261819e 0x342688011001a 0xaae2c4854284bb) (w 0xaaa17ac5bd032d 0x240431482ab8a52 0x77217ec825104e 0x6a42df41dd8352)) (q (w 0xa960d482a48657 0x7200bc1a9002d 0x6a4010401d8352 0xd4e0d488708043) (w 0x2bfa10bc1a9042d 0x6a456a43578352 0xd6e0d487d086b3 0x21521bfc1a91319))) (q (q (w 0x6a461343818352 0x1b3437281948353 0xe96268800c8747 0x10b4027804703c1) (w 0x4ac096814883c3 0x1b941cf81e08257 0x20a436486cd0e0e 0x1c004800101b6)) (q (w 0x7860088816825b 0x7821e6c0170f45 0x3cc610442784fe 0x87c0394469800e) (w 0x1bd437986bf1866 0xc1c39587310dc2 0x82c1d180da860f 0x327c41243a38012))))) (q (q (q (q (w 0xc1c2a788f91046 0x11a421682f30746 0x340ba82c704fa 0x109c1d280070022) (w 0x103401682c504da 0x3427083ed03c2 0x6d42aa817082eb 0x198457081950c0e)) (q (w 0x1ccc371826d04fa 0x30c216839f192a 0x441f68b691842 0x3422e81e1000e) (w 0x138461b41718926 0x1cfc0cac21b0442 0x1174249812d02e2 0x4400683ed02ea))) (q (q (w 0x20a421381e1000e 0x1c34216412d8022 0x1bc407887210362 0x97c39b835d0dce) (w 0x1c12084e1139e 0x3423284110022 0x103c24989d11746 0x6ea0b8c3ed025a)) (q (w 0x10440178029032a 0x784096840f0926 0x5c41f68007001a 0x4b612e80111052) (w 0x5c60dc80470859 0x4ac21681fd0495 0x1aac04c8c3f01e6 0x26639b893b0e5a)))) (q (q (q (w 0x14bc10582390c0d 0x4ae2338c5f0a6e 0x1aac10581870131 0x4ac27082730e6e) (w 0x33c00680070022 0x4b44bf84fb01aa 0x35613983ed081a 0x6d2095cc57050d)) (q (w 0x4aa0bac6f7151e 0x311c29286070c86 0x10b406d80090186 0xd7423486cb0e2e) (w 0x2da20cac0070e6e 0x14bc10586070186 0x1c2338c5f0a6e 0x6c427081948363))) (q (q (w 0x13ec06a800d0022 0xfb420682d312fe 0x3561f6840f025a 0x26e0b3809b0291) (w 0x6e405380ad0291 0x2adc04d8a1100de 0x1b7414381c304aa 0x311c36386f30e2e)) (q (w 0x304216839f11a6 0x1c1f68009017e 0x180c249800d08ba 0x15040c385390a4a) (w 0x122424b840b0cc6 0x26e096801101aa 0x36c36484e10e0d 0x1c3318a750136)))))) (q (q (q (q (q (w 0x125c249800d08ba 0x26e06a8011025a 0x29e10382031449 0xac61a85251231) (w 0x2b606d8001004e 0x181c11b81750df9 0x149429d865d0b52 0x14940e1812a8183)) (q (w 0x24ec32182568257 0x149406081870256 0x3c438b842d188e 0x1174003835d0e66) (w 0x124c00684e10012 0xfb404d84110596 0x4b400880d5092e 0xb2c16289268257))) (q (q (w 0x30fc079842d05e6 0x1c1f687370d56 0x4ac270812d05a6 0x1044249800d08ba) (w 0x35424483ed0136 0x168c039409b9086 0x6744a681b90412 0x36c32c86ff0012)) (q (w 0x1aec3658ae104fa 0x1ccc4bf826d05a6 0x2fdc5d18c2306ba 0xfb426684c70912) (w 0x13ec0038011001a 0x1cc0dc40d5825a 0x24ec35d8ae1043e 0x311c37b87370e66)))) (q (q (q (w 0x2fc216839f00e7 0x5c2095c0070012 0x1abc570839f0336 0x2da436486cf0e0e) (w 0x6c4095800701b6 0x103413682d304fa 0x341f688fd12fe 0x4ae09684fb0022)) (q (w 0x61c136800700e5 0x3c42168c470182 0x2422e80070e66 0x13ec00683ed09c2) (w 0xb2c169809b0256 0x9b45704073825a 0x3cc61f842d0496 0x1cdc399872d0d56))) (q (q (w 0xb4c165807309c2 0x4b427d800707da 0x3404d812b08ba 0x304298853880e7) (w 0x171c0d640c18a4a 0x87c1588143180e 0x9b449d8ae1052e 0x3046238ab5030e)) (q (w 0x10b41cf87330ed2 0x117400480bf0186 0x1b2c37780ac8183 0x1cc20880c10162) (w 0x13ec003801107da 0x26c09580d5025a 0x9fc00684e3001a 0x1ce00888290136))))) (q (q (q (q (w 0x26e0398011105d 0x33c13d826b0131 0xf9428f816b0f3a 0x1a7c27084db08ae) (w 0x26c4118831103a 0x3426280070022 0xb4c4bf840f074a 0xfb40f0840d05a2)) (q (w 0x26600684e3025a 0x1f3c29285cd104d 0x2b622b89108137 0x2684102826113dd) (w 0x26c44180ad103a 0x1a7c31a84e11312 0xfb4411882f1062 0x14b426280070022))) (q (q (w 0x11e41d28073025a 0x138c006809908ba 0x843b7400d801a 0x8400e87748023) (w 0x8340064073802e 0xe7c1cc8330801b 0x26e00687fa8133 0x2b6010801d0799)) (q (w 0x2c600b80210ea9 0x19dc30485e11311 0x30628e864d0cea 0x4600b801d0021) (w 0x30e13482750df9 0x26c067c2790ff1 0x3440980d5801a 0x4b6292853c8257)))) (q (q (q (w 0x1e6a0a1c00d0ff1 0x35c403814982d6 0x19dc2538c0882cf 0xa942e985b71292) (w 0x5c634e87db0f56 0xb44483830303e1 0x5cc43f8cab010a 0x5c426d815f0b9a)) (q (w 0x103c20680d702ce 0x25d451d85c10286 0x18d400683ed0d3a 0x131409584d1000e) (w 0x208a095c00d102a 0x1a7c060415f89a2 0x37c07287768183 0x34244880682cf))) (q (q (w 0x281c5c341758256 0x1934042869d0f9e 0x117423c83ed1106 0x22dc27080070256) (w 0x21626284d102ea 0x50c04282771079 0x5ac3cf408589a2 0x526006814882eb)) (q (w 0x3406a80c11025 0x2140a48479098a 0x9dc04d40858256 0x2052042c143010a) (w 0x21604280c1801a 0x103c2848163015d 0xee427a40af87da 0x295a06aca3b1372)))))))) (q (q (q (q (q (q (q (w 0x1a745a9412b894e 0xc9c3a283ca8293 0x5940028375072e 0x23f4282840d015e) (w 0x10a402880070a12 0x204a057c8ed07da 0x26c0578489001a 0x8ec5694195810a)) (q (w 0x175440581dd129a 0xa941bf81770b82 0x1a743a481491012 0x3bc0cdc6350f76) (w 0x2bc23c88ed035b 0x654042809b001a 0x6560f78c8e815f 0x201a0d8c64108d5))) (q (q (w 0x258a057c0af001a 0x20043be816b08ae 0x5bc3bc41c38f36 0x12cc0cd41e182d6) (w 0x30a0cdc8130f36 0x340cd41f1843e 0x23b406b827901de 0x50c057809b010a)) (q (w 0x66e13b879a815f 0x6b2058c01d0161 0x204c057840f08f2 0x23b41f68279001a) (w 0x2160a1809b010a 0x30204dc48b0f6d 0x2be2718085810a 0x1722060c2cd1851)))) (q (q (q (w 0xddc19b41ad8412 0x83629287ce83fb 0x1c6646807103f9 0x36402886b30389) (w 0x23b4208842901a2 0x50c04283ed000e 0xa6c65041c5815e 0x2141bd82b504ee)) (q (w 0x50c05783ed0852 0xfb4214832716c2 0x279c34441fd815e 0x1ccc13a8295046f) (w 0x273211cc37b056a 0xc0411c42418c8a 0x8e44158c468473 0x11ec1bd82b51546))) (q (q (w 0x514235423980a2 0x2f2c0608c8d0bfe 0x34420682c71836 0x103c2148051000a) (w 0x1ae4038414587da 0x1ac4354829b03e2 0x104406880d9000a 0x50c042827903fa)) (q (w 0xfb421480510ffa 0x1fec057800d11da 0x5ac64e4071801a 0x9e440982770f36) (w 0x1c440084790286 0x1c600687fb001a 0x5140e181f10ff5 0x34406b80d90d62))))) (q (q (q (q (w 0x214038840f0196 0x14407787fd0286 0x3447683ed0852 0x79c0c94071815e) (w 0x1fc411a86e90492 0x306c16682cb012e 0x25e205847b07da 0x71404b82390ff5)) (q (w 0x23b421487fd010a 0xfb40388807015e 0x71a04bc00d0286 0x103c2848505000a) (w 0x1c44038097081a 0x1443fe8143010a 0x3447683ed0852 0xddc1984071815e))) (q (q (w 0x344068070810b 0x1c65e7856c801b 0xd2204bc2c50695 0x1482057c3db05be) (w 0x1a8c5a1414387d2 0x12842588020828b 0x16c416e85468327 0x127c25780ac8387)) (q (w 0x71e1798428838b 0x24ea0f8c3b70691 0x16aa0fec4930902 0x22942824239961e) (w 0x95e26788ec8497 0x129c2068afb012d 0x12bc42d409788f2 0x16dc0ee425d893e)))) (q (q (q (w 0x98606b87b684bf 0x206a095c4bb0255 0x2842139c6770b4a 0xee451d42878792) (w 0x30214ac64d0d26 0x25443e940c1856a 0xb7e2e7894a859b 0xc0e0bb85b70549)) (q (w 0x216c57d85cf0bdd 0xdde253866f060f 0x37c3f0831510d9 0xe8e08780e50222) (w 0x15221d2c46d10b5 0xbd6314854305ea 0x103c12580050e61 0x160c456424b87da))) (q (q (w 0x18a44d54427900e 0x6043dd85830fbe 0x2312216c57302f6 0x160c3fc446595f2) (w 0xe142fc4467904a 0x18a42d78935097e 0x103c52787d28907 0x126631488c0892b)) (q (w 0x1d6a25fc3e50dd5 0x136e0108017003a 0x17c432785cf14ad 0x150c0f68a5b13fe) (w 0x16bc294854518ba 0x15f441f88410c52 0x1fec270c5730b06 0xb7a27dc847001a)))))) (q (q (q (q (q (w 0x12bc52b42df861a 0xb744c14507893e 0x342c187fa8a5f 0xab45ac4531908e) (w 0x23b423c848700a2 0xb142068a4712d2 0x15f442085290a86 0x210c41983ed0b0e)) (q (w 0x18a4423800d0ae6 0x133c298883f0b5e 0x196c27d8aa5048a 0x35c24a42ad8ff6) (w 0x85a27dc1ff0f66 0x193c334885b061a 0x129c18342178fde 0x16dc1bf43078cee))) (q (q (w 0x14ce23c896c8a63 0x216c32884a70ce9 0x1fbc2e885cf03ba 0x184c10b45379292) (w 0x8bc0408096842f 0x17dc16f830d041e 0x19d42538afb10b6 0x25242db8537042e)) (q (w 0x2cdc3d98949060e 0x1eca04bc2ad07da 0x22d40ff821784ee 0xab44168097060f) (w 0x14de298892a812f 0x1fbc46f85558b9a 0x221204bc885012e 0x25e04b856f8b1a)))) (q (q (q (w 0x167e2ef85d10701 0xefc1b38087013d 0x94c42d81a7061a 0x8ec131811f0246) (w 0x27e31c87ef03ba 0xc54012895d10d9 0xb7c4a586b110b6 0x27c0fc81a50dfa)) (q (w 0x234433385eb0b6a 0x186c571409f90d6 0xb7e31c86790702 0x27e09a809f0271) (w 0x27c0b485a30f21 0x3c423c859f05be 0x9a45ca80ef01e6 0xa6c0ae825704ea))) (q (q (w 0x108c20183a309ee 0x237c59b87b30fde 0xab435188b50d3a 0x1ac45708970813f) (w 0x36412b826901e6 0x18f44e643a381a2 0x168623c86790b3f 0x16dc156815d172a)) (q (w 0x1a7446f8885013e 0x20b42b786a3116a 0x14c433b4097812e 0x2e3c605885b08da) (w 0x1fbc34e8a070b9a 0x182c0918476813f 0x173c5c641238c1e 0x77427b812288ef))))) (q (q (q (q (w 0xddc42d86770b6e 0x13fc59b87b31292 0x237c3f782ad0846 0x18243068ae308ee) (w 0x221441682ad060e 0x5a45f343078ade 0x25c411387910102 0x5a44c343778bce)) (q (w 0x17cc02e822f0102 0x2bec42d83770ad6 0x11dc3f781dd0246 0x1f2117c6090c1a) (w 0x25743c8836d02d2 0xddc4b8885b044e 0x1f63f785e50bce 0x69c03e81c70ad1))) (q (q (w 0x3bc11789db04a6 0x108c57184f704ae 0x11dc308860b07da 0x1ecc26786090c1a) (w 0x19ac46f88b5166e 0x27c18386a30cda 0x25c305860d110a 0xdfa03ec2ad0ade)) (q (w 0x15e454840978bba 0x71e1e880ac813f 0xa942e983a50d29 0x19d42db85b506fe) (w 0x1a7432687ef1256 0xfb424a422f8c6a 0xc1e34e82578af2 0xd2c1ae845b15f5)))) (q (q (q (w 0xbcc29e82c505a2 0x23441f688e50852 0x2bea1a5c52510d6 0x45c06483470242) (w 0x1fc03c82f110da 0x14214834b05e6 0xfb420180ef01e6 0x15e40c5888510d6)) (q (w 0x32c11786110c1e 0xc1c06b87b31292 0x1a7446088cb09a2 0x300a090c4d111da) (w 0x196c06a82a503be 0x1a7431a85790fde 0x19dc0a480968697 0x129c1a540978d3a))) (q (q (w 0x3cc0028761012e 0x1ecc3f7886b0846 0xc1c09088ed01ae 0x230403e88cb105a) (w 0x13ea04bc4d109fe 0x1a74090c57907da 0x25c46f88b5110a 0x1f4465882d11be)) (q (w 0x8d412440979182 0xb4c13a8269027a 0x15e4292818b0a7a 0xab41d18256827b) (w 0x22d20a4c86b11a2 0x48644281490242 0xfb44b480510279 0xe8c26788ed055a))))))) (q (q (q (q (q (q (w 0x234415686a3116a 0x20b404b812110d6 0x1f603e88cb1182 0x28ca04bc1ed0bf1) (w 0x16bc31483ed0c9a 0x317404b85448243 0x19cc253861b15f6 0x163c2d786290cee)) (q (w 0x237c59b80978f66 0x1512090c2ad0242 0x27fa09ecc5d03da 0x22d425f813d0c36) (w 0x22142c785af0c52 0x48406b80968293 0x1f4442882d0292 0x193c2538678812f))) (q (q (w 0x1a8c29988b48243 0x186c4d785428293 0x16bc31481490cf2 0x237c26783ed0b1e) (w 0x1a8c45a82ad0d3a 0x237c43588d10746 0x1a8c45a82ad0d3a 0x1f44428097105a)) (q (w 0x1344471407d9022 0x30441028a88812f 0x2344165858507da 0x1614139414990d6) (w 0x22d425986a30596 0x10cc06b87b30292 0x2efc241414987da 0x150c2a2813d007e)))) (q (q (q (w 0x16bc31485890a52 0x22d41f68096840b 0x52446082051196 0x20b44088403064a) (w 0x17045ac420580fa 0xe0c25d82578be6 0x151409e803f05da 0x100c2c485290a86)) (q (w 0x133c2d78629064a 0x9cc47188ca84e7 0x23041568b370f66 0x133c41688110292) (w 0x22d4102869d11be 0x1eca102c3ed00fa 0x24d423c84b3132a 0x1a8c0a488c107da))) (q (q (w 0x1f44168811040a 0x5262c48b6280fb 0x19d2102c4790ce9 0x16f433b42738c7a) (w 0xc1e2ec853e85a7 0x49a1a5c0e51359 0x1ac0dc437788ea 0xe962258b968747)) (q (w 0x2aa2241c4f11675 0x112434044958c6e 0x70e2c781c289ef 0x1fd227dc69f1389) (w 0x1a8456245318af2 0x7fe35181fe8a67 0x11da25fc6a3097d 0xae44bb44778b1a))))) (q (q (q (q (w 0x7960f28a9e8adf 0x6a22dec00716d1 0x161463541a98c6a 0xbf632d82fc8b7f) (w 0x25f22e3c2b718f5 0xadc62345d9856a 0x179e2bc8c028bc3 0x2aba2f8caa11345)) (q (w 0x12c2e345778aee 0x19dc328825e8b8f 0xe2433846438cea 0x184c30f82528c93) (w 0x19662c7891a8c97 0x1a2232ec079069d 0x1ec08c466193f6 0x98613088308ccf))) (q (q (w 0x19a641380d70f5d 0x13a41a980210799 0x213c400435389de 0x20242ba880a879b) (w 0x15f4457466b8fce 0x1604404466d900e 0x233a337c84f079a 0x19ca340c8150afa)) (q (w 0x93c2db856b0c1a 0x1a740bb85cd054a 0x25a2339c6390c9a 0x1782345c3ed1056) (w 0x144125848708f6 0x2022125c3ed0856 0x92a349c5810b0e 0xfb426789690d16)))) (q (q (q (w 0x7fc13b87ac8497 0x1c45e824b084e 0x1a4c1e6866b0a9e 0x1f4156800d08ce) (w 0x201c0ff819a8d17 0x1a2c2c1880d0496 0x15cc233867308ca 0x153c003842d055a)) (q (w 0x3434983cd0cd6 0x9844a943cd80fa 0x11dc2978a590242 0xb1440a85871112) (w 0x1f400685730a86 0x1a2e31485af0a52 0x19cc34585a10819 0x10b415683ed0c72))) (q (q (w 0x18a42948543058a 0x342b983cd0b5e 0xe0c17645a180fa 0x1a744ff43398672) (w 0x1a2e1e686738c9a 0x17bc3348c6d0645 0x1a8c1f2845703fe 0x209c463824b0cda)) (q (w 0xc9400385730846 0x1f4156800d10ae 0x25a42a88af28497 0x34334c3ed099e) (w 0xc8c06b8c6c8d27 0x115c0ff85ef0f36 0x1a4c40386a307ca 0x1a04125857d0ff2)))))) (q (q (q (q (q (w 0xab42b984230d16 0x168442b83cd0b5e 0x1e2a03ec07d001a 0x1984214424b943e) (w 0x1a22156c29b09c6 0x188c2e082530522 0xbcc077856d1296 0x133c31c89690856)) (q (w 0xf3623c89c68647 0x28322a8c5510851 0x5f40c087f70b9a 0x198613481e48b43) (w 0x1a2e33a84b90f49 0x1a2a349c0490345 0x12d4058468b84ee 0xfec4a046a98946))) (q (q (w 0x18ac48946b781c6 0x1aee34e88b88d73 0x21e04380eb0271 0x3ae24f84af0499) (w 0x216a05dc3ad0175 0x77235fc4a3096a 0x15344da46c18422 0x1a0c14885c11296)) (q (w 0x133c19185fd11e6 0x12cc3d343238c72 0x9ec37e454d8956 0xa0437e426b84d6) (w 0x12e433a427b84de 0x18f457b8c548d87 0x18f4561861b0c3e 0x1b1611381ba8c3f)))) (q (q (q (w 0xdc400e80210579 0x107a173c2eb05ce 0x5c1ab80210582 0x190a1abc371003a) (w 0x10a2363c17d034a 0x1d92365c2b70572 0x10bc49083f50742 0xadc15c89688d9b)) (q (w 0x128c25a80ac856f 0xec01a80b68573 0x1b2406e403585de 0xfd206ec0070d4a) (w 0x2a6a079c6ab01e6 0x1a965ee850b1492 0x192367c0ef0dad 0x19618d8571077a))) (q (q (w 0x136c06585810599 0xf7c1ab8ab90162 0x24cc29087130f7a 0x1a8c22984ab0c56) (w 0xd5e2cf86748637 0xd5c1dec2770f6d 0x18ac5ce831b02d6 0x2c8a18dc6a30956)) (q (w 0x13841abc2cd0196 0x12ac5ce87fb107e 0x42a18dc31b0d46 0x841b882c1057a) (w 0x1ef41ef801d002e 0x12ac49985210e26 0x211a085c6a308a6 0x5ac18d84e1842e))))) (q (q (q (q (w 0x62c29d431b8216 0x16942d788ad0da3 0x18f42fd86790dab 0x24542c3862b139a) (w 0x1eaa36bc80700fa 0x1b7625c86db84ee 0x73c04a46d78dae 0x1ddc093838d00ea)) (q (w 0x4d420c811907f2 0x270435b8bb50272 0x1b7413b87ab01ce 0x2b6a04ac6cf0dae) (w 0x23cc2148a690742 0xa6c271896f0d12 0x2540a8826904ea 0x22d441e88b10a9e))) (q (q (w 0x1fe204ac31b1172 0x5bc3bf8c61044e 0x205c085816b0f3a 0x25604a88311046) (w 0x16940c588750a75 0x24d433b888f145a 0x1f413b854d1266 0x207c44688030d46)) (q (w 0x1f404a889b112e 0x153631481488637 0x1f404a831b1071 0x1b3e13b87a68637) (w 0x207c18d883902d6 0x25603e8095111a 0x18ac13b88e70ce9 0x163c5ff8baa8637)))) (q (q (q (w 0x1b5e31585af05c2 0x1f1a117c62b045d 0xecc18f46e18316 0x16842b8858d0dc7) (w 0x1b9600d817d0302 0x27e2373c6010851 0x19d2374c3eb0c02 0x193431580d50946)) (q (w 0x1bae0fd870081ab 0x107c37bc2c51035 0x19d433b861d0b4a 0x1bee31582cd0196) (w 0x105a1abc4ab06ad 0x13a450347038c3a 0x128c25a8c088e17 0xf3e1e785168e1b))) (q (q (w 0x29ba388c3710581 0x14c43e382c918ae 0xb2629285810316 0x24aa38cc1ef0549) (w 0x1c7e0c587c70b4a 0xa92391c7fb107e 0x1554420472995a2 0x1c8e31587c30e46)) (q (w 0x17041e081ef06fd 0x201c400857716c2 0x92a39dc71f0f76 0x2d8457a82a50782) (w 0x22b421180d509a2 0x1cec43e86350fbe 0x1c8c315854f0b22 0x19d425c87ae81ab))))))))) (q (q (q (q (q (q (q (q (w 0x92e326862b04ee 0x1734372862b0a6d 0x108c1258631140e 0x1c8c06a864d0cfa) (w 0x1422125c81701ab 0x18ac268815d040a 0x35441182058c9a 0x170c16440d58496)) (q (w 0x92e471857707e6 0x212c365865b106e 0x14de2118b750ff6 0xb3406680d301e5) (w 0x55c28486a508f2 0x3c453a80dc819b 0x19c4105842b0b4a 0x39c166861f0dd2))) (q (q (w 0x3343cf84b90d8e 0x1b2c315807d1082 0x62c542842316ea 0x1fec41b884b0b06) (w 0x136416440cd8a6e 0x2541ca88af0496 0x21ec37d870d1172 0x33442c8807084e)) (q (w 0x33641f80d50cb6 0x17042d28c7d0bdd 0x22240c585770f8e 0x1f1447140d3902a) (w 0x2a4c538424b9002 0x5745b0897112ae 0x92c0c587c70536 0xadc26785250aea)))) (q (q (q (w 0x196c2a7859101a6 0xc9c566857081a7 0x2dd42148b6105e6 0x1ba432185d10846) (w 0x1edc07384b90d8e 0x22240c582770c72 0x20543fb8465119e 0x19d2164c0d30c56)) (q (w 0x66c25c86c70c3e 0x136640584cf0c56 0x14de2678aa116fd 0x273429b863d0d15) (w 0xadc2678aa30c56 0x187e60d85f08aeb 0x34c164857509b1 0x1bea069c0cd01aa))) (q (q (w 0x34c40384270dba 0x2a8c29b40d3819a 0x202446282c9899e 0x34c456885d10fa) (w 0x205c066c0d5019a 0xf1c247850c81a7 0x136610d82b0891f 0x14de52487330b39)) (q (w 0x1fe440c82c91061 0x34e06a80cd01a6 0x35628581bf0a6d 0x34e06680d31039) (w 0x208a164c06f0d89 0x2d52066c0cd01a6 0x34e20d811907f6 0x2f742848a7f11e1))))) (q (q (q (q (w 0x17340ca457580fa 0xf04420858d02ee 0x1c7c35c84790a0a 0x2fc2ba41958c56) (w 0x32c374842b0416 0x18ac2848479059a 0x212a05fc18b0b06 0x1fec40b84d1032a)) (q (w 0x30bc0694195819a 0x32c52140d388aa 0x15d631582cd0ce2 0x39c0698c2f0ffd) (w 0x18ac0ab879f0972 0xc9405f87c302a2 0x6543fd8817099e 0x65641e883f019a))) (q (q (w 0x2fa2cec2051029 0x167426880bf82ba 0x16760ca80cd064a 0x20c232ec4550cb9) (w 0x8160ca859d040a 0x66c4e684b904e5 0x133c19280bf0c56 0x9ce1208be0817f)) (q (w 0x14245ee81bf0a6e 0xadc03e865b0a16 0x1fe42678aa31542 0x334102815d017e) (w 0x9dc0ca40bf832a 0x33436187ac819b 0x209432680bf0c56 0x9dc13940cd817e)))) (q (q (q (w 0x14242858bdd037e 0x217445e807d0cb6 0x231441284cf02ba 0x2fe0ca80bf019a) (w 0x109c40386fb1045 0x1362066c0bf115a 0x9dc41142058532 0x65406684b90f56)) (q (w 0x11e44e140bf817e 0x1f432d87d4819b 0x11e45f941958a5a 0x18ac49542b7832a) (w 0x55c3db44278b5e 0xadc0ca84b9084e 0xade0ab879e832b 0x24d423c85090972))) (q (q (w 0x65605f8195099e 0x2fc0ca83cd1269 0xf3621380be832b 0x27fa213c22b03b9) (w 0x20f41e688b90b3e 0x2f7a05fc0bf032a 0x115420b419587d6 0x1c0c33a43cd85c2)) (q (w 0x11545d544d98c56 0x7260e4871a8a6f 0x16763fd82770ff1 0x142428581bf04e5) (w 0x1f432d8bdd04e7 0x26f440a880d0ffa 0x108c27f80bf0d3a 0x1a2e2ce87fb02ba)))))) (q (q (q (q (q (w 0x3ce1fa80f101e5 0x315c3e385fb14e5 0xa240de818703d6 0x1da414e8131194e) (w 0x6fc39987150ebe 0x29245ee85090a16 0x2a9426788431066 0x20fc34585830cb6)) (q (w 0x4c60ab84ff017e 0x1bcc145818f1231 0x1d8c3b5870f0dea 0x160c471832d0b92) (w 0xa74215896900a2 0x17a45d7418f899e 0x1db4144c61d0cba 0x247461786b71382))) (q (q (w 0x824179818f106e 0xfcc4ab8ba512d2 0x142c1e081bf17c2 0x20cc03e8bdd0a12) (w 0x196c55284cf1086 0x1e7c25c883f0d16 0x63e27f80bf0262 0x255a145cbe50935)) (q (w 0x2a7414543f5827e 0xf1c1968c448937 0x306c1fa849b0a0a 0x3bc069883711c6) (w 0x1ba410589690856 0x63c0a888170316 0x4c43cf84b901ce 0x1f0c419862b00fa)))) (q (q (q (w 0x196c55284cf1086 0x2fc41f868b0b06 0x654069413189fe 0x142a069c4550836) (w 0x133c552418f837e 0x6fe13b8830832b 0x2a8406acaa301a9 0x6fa105c16317ba)) (q (w 0x13fc05f81bf8d3a 0x1a2c09880070416 0x196c14589c68417 0x82c003813100fa) (w 0x9a45a581e487eb 0x62c40d899d0376 0x5744e384631062 0x2d8432d8327065a))) (q (q (w 0x270414482c083cb 0x222422a8c2f0d6e 0x12e45b083c103ca 0x1a742c187b70fee) (w 0x9041f9842905e6 0x4c427f80bf07ea 0x23620f2c20b0d16 0x5745ee42419542)) (q (w 0x90409881e50513 0x79627f80bf0d3a 0x22243ca816901a5 0x39c5b083c3078a) (w 0x18ac3db87f70972 0x34c0ae818e81a7 0x82c27f80bf0d3a 0x2dd2069c13103ca))))) (q (q (q (q (w 0x13fc05f84230d3a 0x133c06a40d381a6 0x9dc41240d582c6 0x9ca0f2c0d30262) (w 0x22f4098807d0cb6 0x1a7446284cf10ba 0x34c0f284ff017e 0x63a0f2c13102ba)) (q (w 0xa240f2420b899e 0x2fc34e88c5099e 0x34e069813109fe 0x4c64f4819d04f5) (w 0x1624294813d04ad 0x2df420b41e58b5e 0x2474170858f185e 0x7944208131106e))) (q (q (w 0x34c315807d102e 0x196c55284cf1086 0x292439984ff017e 0x63c42188330ff6) (w 0x142c1e0850908f2 0x2fc32d8aa5099e 0x247436b425789fe 0x8ac1c04273906e)) (q (w 0x16240a485f303e6 0xf2447187811082 0xfcc5d285c104e6 0x95c3cf8be101ce) (w 0x34c2d7862b00fa 0x63c42187c31066 0x142c1e0850908f2 0x2fc32d8aa5099e)))) (q (q (q (w 0x6b4341418f89fe 0x95e2fe88f3035b 0x10a421580510bc1 0x9ce073841880a3) (w 0x196c0c7819517b9 0x21020c7c4ff017e 0x18ac2d7883717d2 0x15cc13dc57d0b0e)) (q (w 0x63e06987fb031e 0x205a144c12f0a09 0x1ccc3b482570262 0xfcc14483c70786) (w 0x4c65528843000e 0xcb40db81990645 0x16240a481830512 0x4c421488e31082))) (q (q (w 0x10943664131954a 0xcdc51b806d05f6 0x23cc2fe86830412 0xa261f5841f058a) (w 0x1da412b813f13e9 0x304414483c70e66 0xfcc479841f058a 0x15a212bc00707d6)) (q (w 0x2a9431c81e50bca 0x210429485890cb6 0x95c21488e305e6 0x4c43cf84b901ce) (w 0x18ac32d8aa50b5e 0x63c06984ff017e 0x196c0ca88430ff6 0x270a098c4ff017e))))))) (q (q (q (q (q (q (w 0x1b5c073879f025e 0x2a942678837123a 0x13fc05f807d0cb6 0x4be098818f01a6) (w 0xb8422a84b904e5 0x1fea098c8890f6e 0x34c097857304f6 0x15640ce85ca825f)) (q (w 0x238c17d89e90c02 0x31846128688831f 0x65640a824b0536 0x233c48c81830291) (w 0x65406a818f00da 0x1bc43b480f30002 0x9042d787330e6e 0x11e423f83c3035e))) (q (q (w 0x1c26889c716c2 0x4bc069862b091e 0x65634e8888831f 0x3564408bdd01aa) (w 0x200406a84cf0329 0x1c27f80bf031e 0x163c5be40d5825e 0x142423c8c2f079a)) (q (w 0x133c0df418f85c2 0x2fc31580d5031e 0x35609780d309fe 0x65627f869d017d) (w 0x162409c808b05bd 0x1e5446780e702d2 0x18ac4e687b70fee 0xfcc23088e30b5e)))) (q (q (q (w 0x196c1e483c317c2 0x35400380d300fa 0x142423c824117ba 0x6d20dfc50b025e) (w 0xaa42ab85531392 0x10a440e81e510fe 0xfcc2308957174a 0x2004098820b17c2)) (q (w 0x90423c83c1037e 0x196c284850b17ba 0x1c069862b00fa 0x1344097819501aa) (w 0x133c34e8130832b 0x3540ca8325031e 0x34c27f80bf0c56 0x30b206ac12f02ba))) (q (q (w 0x66c3fc419585c2 0x20720dfc12f0337 0x63a0f2c58704ee 0x1e920c7c0d30c56) (w 0x161c097818f03ca 0x1e920c7c0d5037e 0x63c0b187af17d2 0x18ac0df857d0b0e)) (q (w 0x16bc06a8573025e 0x167c5d7418f81a6 0x1a7409788150b5e 0x34c0c784ff017e) (w 0x77c31e85f0837f 0x18ac1058c5d175e 0x153c2d78573025e 0x39c0ca88570a52))))) (q (q (q (q (w 0x6fc2c381310972 0x13fc05f869d01aa 0x574069818f0252 0x2f14444412f825e) (w 0x26f434085870a52 0x15cc315869d0b5e 0x34c06a812f099e 0x34e27f80bf0846)) (q (w 0x231a06ac29f0d11 0x231a097c8d902ee 0x2cc2098c5970aee 0x15dc4c28709040e) (w 0xa416c41318262 0x150a0c7c3350662 0x22220cac3870706 0x20720dfc8cf0af6))) (q (q (w 0x19e20f2c8270af6 0x9ca125c61b0c56 0x1714342425788aa 0x1d6431e86af0532) (w 0x9d43d585e7175e 0x149436a827704d2 0x9ce06988b10cb6 0x273427185fd11c5)) (q (w 0x91410e887b04f7 0x92a144c0d3017e 0xb842c785430dba 0x9cc45685af0512) (w 0x874403862b1046 0x19b406980bf048a 0x1082125c0d3115e 0xbba139c5af021a)))) (q (q (q (w 0x2c8c26c85b501d2 0x114c35184ab16e2 0x114c08582730513 0x9ce12586a30956) (w 0x3c351810d1645 0x9cc16cc4ab0d46 0x5bc28c424b8496 0xb7e0748b7c84e7)) (q (w 0x2fa191c05904a5 0x25205fc0d30d76 0x92c06980bf0cfa 0x2fc16c8288817f) (w 0x2fe05f84ab173a 0x15e42ba40d3908e 0x1ecc0b185088497 0x169412584790972))) (q (q (w 0x134429e809f058a 0x232c2bc818b0a4a 0x25a2125c0bf1022 0x1ecc25c80e70dd2) (w 0x92c34e88df04ee 0x20b40c5857905f6 0x221446088111196 0x34c05f862b116a)) (q (w 0x92e23c89b681a7 0x2302144c0bf1021 0x15fc16cc6a306ae 0x232c06980bf0512) (w 0x20b405f8885017e 0x2fc11740d3817e 0x187401a841e845f 0x16d442d831b013a)))))) (q (q (q (q (q (w 0x116c11581690bea 0xf0c1e48be10f22 0x142c5ee85090782 0x12e407386430ba2) (w 0x1f432d82770f66 0x1fbc468886b0c56 0x2fc442882d099e 0x211c11788df02ba)) (q (w 0x2fc45a80bf01a6 0x69c03a8064813b 0xfec1fc82c110b6 0x234177841f17b6) (w 0x5a4043813910ce 0x1fbc5b083c90f22 0x18ac0738639110a 0x133c0ae850908f2))) (q (q (w 0x34c05f8217017e 0x1a7442388df105a 0x27605f88b5013a 0x23042c282d91059) (w 0x2fc44280bf1022 0x3fc48f409d813a 0x235413c882881a7 0x962097c843025e)) (q (w 0x161c440422b849e 0x8be2e68495101a 0x4bc11586d11179 0x236446385990b2a) (w 0x22f40c58a84825f 0x20a4097880c8457 0x234445e822f025f 0x8be45188d9118e)))) (q (q (q (w 0x8bc46885831019 0x1b8445e412f825e 0x93e2be8558845f 0x110c543860f0e51) (w 0xa2634e863b0fd2 0x142423c8b43045d 0x1a7414484c502ba 0x22c413c88d50c9a)) (q (w 0x15f42ac82f312be 0x203446888291086 0x3fc2cc85970b2a 0x4be45188d9025e) (w 0x166c421829b0d09 0x2882097c12f0b2e 0x183c21c422f8b9e 0xf742ed81f28513))) (q (q (w 0x3720e5c1cb06be 0x1aac39b8c95090a 0xb7c20b40dd800e 0x3fc12942d98832) (w 0x230c22c888685bf 0x1b9a18dc8b71132 0x1ef2193cb2f0732 0x127c488432d87ca)) (q (w 0x19d43048bf486af 0x18dc07f8bfa8707 0x193c1b483fd0706 0x20821abc357093e) (w 0xd5c41d87a904ee 0x1f424f851b02d6 0x20e413b881e86af 0x146c0b5832d0f4e))))) (q (q (q (q (w 0xcb61ab849f0a2e 0xd5e0bf81810c4d 0xe0e40f807d1041 0xe1e05f807d0ecd) (w 0xf3a1fac30b0871 0xb2c54b43cf89d6 0x109663f86848843 0xfd6275844b07e9)) (q (w 0x10ae22584eb1671 0x1cc15e835910e5 0x112c00e8021002e 0x118631d87e488b3) (w 0x936572807d0499 0x2622231c6210871 0x74190447f8c66 0xf7c05644858756))) (q (q (w 0x12563048904891f 0xa2224dc4e70659 0x163c17842898c12 0x184c51f42f1869e) (w 0x125449e867089b3 0x11cc27c44d989b2 0x1e0a239c43b087e 0x1a5a2a9c5d7062e)) (q (w 0x155e35088bb0dc6 0x15d631984ed0e39 0x15e63bf80811039 0x18e45d806304b1) (w 0x187431e8b3d0879 0x40406445998c26 0x1dc22cdc3ff047a 0x167e2e085cd0d0a)))) (q (q (q (w 0x22322e4c00d1075 0x15b22e8c07d017e 0x18dc188817d0302 0x13c4056456d8fae) (w 0x2fc1c145d789e6 0x13dc3b343839042 0x1a242fd84c5166a 0x15ac2e085a10b3e)) (q (w 0x18e416f82910586 0xdc22cfc17f02fa 0x5f450445db8942 0x16bc2a645e18302) (w 0x7c0c5859e8a9b 0x10b43df801b002a 0x1dcc2a687570eaa 0x5400f817b070e))) (q (q (w 0x18ac1ab442d8036 0x10b43ad435787ee 0x6c00f80150fe6 0x167e14882de885b) (w 0x5f431b85e782fe 0x176e25885da8be3 0x15ac2e08a250b41 0x17c40be81810c6e)) (q (w 0x1c2216c7e3085a 0x18e40c0817d0036 0x1efa038c7e3085a 0x1174214442d84f2) (w 0xdec042466d87e6 0x1ccc57087ba810b 0x1fca338c7e90f92 0x1a961c3868b885a)))))))) (q (q (q (q (q (q (w 0x1db400a801f0036 0x1f5c00d8015003e 0x23ac26284f68d77 0x6c00f80150ece) (w 0xd5c07f85988d87 0x1d9c22486c30fe6 0x1b0e00d801f002a 0x1dc4345864d06ad)) (q (w 0x543b3876d0d86 0x5fc2cf801b003e 0x5f42f3435782fa 0x1aec2f887e28b3f) (w 0x19f415382de8bcf 0x7640e9817d02fe 0x17c635d87e30c6e 0xdc223fc4ed08fd))) (q (q (w 0x1a74503894909e2 0x1a2e2f083170c9a 0x176e0b585db168d 0x30ac3ed84ed089a) (w 0x178418b868b0fe6 0x11fc35387da8d17 0x8c0aa827f0fe6 0x6c00a801f0d16)) (q (w 0x1b0e31b8a828d17 0xac428687dd0ce1 0x57426584d504da 0x176c3cc46718912) (w 0x19c43ed844d04fe 0x1a2c26286c30fe6 0xd5c2f385f10ee2 0x1aec31b85e1062e)))) (q (q (q (w 0x6c00a87e30eda 0x13145794357803e 0x294c3ed45db9622 0x1c42b187f70bb6) (w 0x7c3b683570b82 0x15842cf801b002a 0x17341ab80710fc6 0x1fda038c7e306ae)) (q (w 0xe1c3f985cd1436 0x1db41ab80710fae 0x1f8c00d8015003e 0x7c216876c80e3) (w 0x15b21abc01b002a 0x1fcc1c385618b1a 0x6c00a801f06ae 0x1fba038c0710fc6))) (q (q (w 0x5400f876d0d4a 0x2d5c21f43578036 0xbdc198456389ee 0xc2c586456d965e) (w 0x167e00d8015003e 0x1fcc5e382770045 0x1dcc3b3876d085a 0x1efc00d801f002a)) (q (w 0xb742dd854a885b 0x16ee314818102f6 0xc2c2cf83fd06e1 0xa9a2cfc5bb0c52) (w 0xff41b885db89e6 0x16ec2cf843f0876 0x10ea2cfc1d903a6 0x7640e9830b0bb6))))) (q (q (q (q (w 0x1f1c10d86608b77 0x176e0c5815d0562 0x12bc34f860f1765 0x19342ed87db1426) (w 0xa9c1b987f30522 0x1d5c3aa81d903a6 0x1db413c87f30b3e 0xb7c07f844f00e2)) (q (w 0x1dcc0bf817d0c76 0x167e00d801f002a 0xdc45fd84f1054d 0x74c22785bb0b3e) (w 0x5f431d82df03b2 0x543b980ff02fe 0x1fca2cfc01b003e 0x74c15382790ce6))) (q (q (w 0x6c00a876d03b2 0x5f431d82df003e 0x1d6c2df87df02fe 0x1d5421680710b3e) (w 0x7c00d80150ee6 0x6e13c876c802b 0x742038c39f1275 0x543df417d81a2)) (q (w 0x1aaa00ac7ef06ae 0xfc4207417f85fe 0x5ec49741d181a2 0x1354282417b8302) (w 0x156c59485588303 0x766256841883a7 0xa9e254849d06e1 0xb7e0fa89e50a95)))) (q (q (q (w 0xd5e1f98c5f0851 0x1820ecc45303b1 0x1a7c196406189ce 0x10b6074841c865b) (w 0x156607b80fb0ee5 0x167e2928c491579 0x14322c9c5930819 0x8ba2ddc3c7091a)) (q (w 0xec405a422f862e 0x18ec1fa40b5817a 0xed41dc843a8763 0x12dc25280168773) (w 0x176e2548bc087eb 0x143428483990795 0x178622885188797 0x2fea2f3cb750a11))) (q (q (w 0xc4443945f189ce 0x10b6171842c8cc3 0x762338c4a50835 0x12b42f041d981ce) (w 0x5660ac8bb88bc3 0x1432345c6a11529 0x57a352c4890fba 0x178c08d83930952)) (q (w 0x18b4214854b0a86 0x209430085230b62 0xb9c2e085771516 0xd7c40e88f90b22) (w 0x207c2e6882706c6 0x28c20afc573001a 0x3c1c984190266 0x205c254845105b6)))))) (q (q (q (q (w 0xe0c40f882f02be 0x15cc211882d001a 0x4ce1ef85f50bf2 0x5a0afc0f9087d) (w 0x2b21acc3590616 0xd8e23683ad070a 0x11e4248893f0835 0xeac21d454b8806)) (q (w 0x13ac3898517020e 0x23e258808e8aef 0x50a2f1c0e50231 0x3e43d1414382de) (w 0x7c44b2416f81fa 0x20c20f8c07f07a6 0x2f0405646bb89ae 0x1b0e24d89f3038a))) (q (q (w 0x23aa247c3d5091d 0xc743bd41418282 0x2c644fd84288d8b 0xf745a746c789c6) (w 0x8fe11f80c887bb 0x1b3640e85870ff1 0xaaa117c637045d 0xd8c1a346d18b62)) (q (w 0x1fe236aca7b0622 0x1b7641386d78afa 0x1b3417081790daa 0x30bc0b746d58ae6) (w 0x1b5636a84668dc3 0x1b5636a84470d99 0x1e8c18e816f087d 0x175c47f46e38c6e)))) (q (q (w 0x152c33c882e8dcb 0x106c49f81570a12 0x2f8c19046e78806 0x3440f46e9959e) (w 0x1bc622684531042 0x2a0a379c62d05dd 0x141435d83af06c6 0x1aee41184790782)) (q (w 0x144c28885150d85 0xf0462645138706 0x1bee289882308f2 0x1bec41886330d75) (w 0x1432289c3830a26 0x1e7423c83c102ae 0x208c1c280ad094e 0x289c513038a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,1108004270019068111),(6,66527433515093),(7,9445746396616023679136),(8,1135026966690889852),(10,163),(11,119860593524869),(13,657599221734547509),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(26,564563529583925776382690467982),(30,990900230655549573),(40,2150187986168168849249794175631432),(43,8191327264454791561351),(46,13825794191),(48,74357239927539943622721671),(49,140203236565127),(50,609136323133350497794323972231),(56,2150170653798176453410861072367660),(57,1035947774888738918),(62,16979255381),(66,468425493705203782),(67,8117526747124300128389),(71,8301958159064376705157),(74,1144053409075953751),(75,463924093772251209),(76,468426593351049284),(77,9371648620262064889941),(78,1139536064346128471),(79,486445391383175204),(82,140754603188453),(83,69827377356839),(84,990861195576377396),(85,586853704731496090487578239174),(86,119860593524788),(87,68010047270111171421732997),(88,119860593524776),(90,7637744768020833730696),(93,67405252188283597323616392),(95,139102516093015),(96,262470492295739760873408970758),(97,1819512527936462894),(102,121502545199133),(103,8389140520),(105,127008023134409),(106,69826371108911),(110,2535563671855190644012429787316228),(117,9335065932723455115348),(121,14647138180724012105732),(133,139103322153120),(141,1351821),(144,1139544861982810269),(145,9039904516195933970589),(149,1139532215585316928),(150,468430992873914404),(151,876630),(152,38217860717472568246997265673957744706),(153,633902377842991758777059565620),(158,9003074085041039229105),(160,572025876313808919),(161,1153045214430691473),(162,1139548160047980764),(164,1099008066954502308),(169,47834259333127),(172,35738288988177),(175,9076770979996205891731),(176,436899746758762513),(179,1008892638194090080),(183,118207634505780),(184,77078356129417375983075356),(185,1153045214564786336),(186,123705863176220),(187,140204712976574),(188,1031445275377049801),(189,125908377215139),(190,14647097636781151133702),(191,119989687954832939647385604),(192,53332488618063),(199,802216581217963559589350285382),(200,10773132750418941878276),(201,1013431426018943123),(202,9003056068993060839629),(203,11544076420),(205,10469515304),(208,1324083581899038729),(209,1324114368627269638),(212,9408965508355497230498),(214,110621398517228527652814911),(215,140204712960220),(216,4612109407376003186714),(223,9371981927318366920809),(224,1153061709118496958),(225,125907840344228),(226,1139534415615606836),(227,981899631423725620),(228,1436706559140151340),(229,76775349870719781553152165),(232,50583239565331),(233,807170154911494033511581073480),(235,4058752127208505663561),(236,123709353918621),(237,50583374045252),(238,102266259734690),(240,123705862881296),(242,1035937873579024436),(247,1153052362061512877),(248,65289632116567778966773893),(249,1071984268623061157),(250,8744747577974843482260),(254,2535563671855448907461402672087084),(255,139103322054813),(258,571992889958408224),(261,572010484829118496),(262,3837386693624248025165),(266,1144052860663316666),(267,85769960562741),(270,141304223744096),(271,4362461201),(274,144294679032498808326202026140991415001134),(276,141304223498292),(277,1026879545892315177),(279,1044962122512654543),(281,1639370194458026028),(283,2576121063724932449364843182899244),(284,32947139744644019507281964),(287,7748474768760792842387),(288,17046528094),(290,141304223498304),(293,122610378350624),(294,9335034403677772824780),(295,4464607518428148318249),(299,990909029500354717),(300,140203236565158),(301,1134990129024237692),(302,1139534415615606904),(303,1139541010336301218),(304,1144000075715485717),(306,9445881518899099820187),(309,1819512527936405533),(313,8302034753247350751377),(317,572013783363952705),(323,3837359656632179826705),(324,1103503968993730758),(325,2515281262251981731506388558430236),(327,9076843046387410583687),(330,9445881522749001294014),(334,8523595835),(338,140200551743650),(339,1013431426489106595),(341,1099008066954502340),(342,609136625549358389136928161857),(345,80273342496835),(347,85768417050657),(348,1139532216055480372),(349,125908377215123),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(356,3837251565841264443409),(358,633901772789241148365995319316),(361,1153060608197492909),(362,11953868503918762827780),(363,11953940561512800755716),(364,73753035317187856333185220),(367,4949474988141426546028659145416852),(371,1031444175731146949),(374,954875284611965060),(375,1026932878649892996),(376,4381525423837087609684344062410884),(378,9335097462319832662148),(382,1139518464710180916),(385,1148557009107083426),(386,140754468741325),(387,1148545463832322223),(388,12027736550504854511622),(396,1144037465621381325),(397,76167344708611022822998088),(399,963883583378350214),(400,1035941177416278150),(401,9076653866060902113415),(403,3837386685927398170694),(405,77380550686333686760734924),(406,9408979012007554146520),(412,954878033323925636),(413,116004651442196),(415,69823657410009289765077124),(421,990879889489010821),(425,1148541615004549172),(427,563009333156831302),(428,8043748802220925706402),(429,1031448024156020871),(430,15053020595190753755202),(432,923326993851793540),(433,122610379268148),(434,17614238560735380151424584671998345233),(435,932334193106534532),(437,414377899861377029),(438,986377388634980484),(439,9408911464061128679632),(440,119860593524899),(443,122608030015634),(447,9445881522748464136354),(448,76473561164703735578198178),(449,139102583201844),(451,9334710100518767632471),(465,3837251556495415623687),(466,1040455223679312073),(467,38387453479846891496267846),(468,127008023060627),(472,1013428127752904905),(476,1076479072627450006),(478,1144000075715321909),(485,101553347930352102320373776),(486,9003042553245503996105),(487,77379554481080116186833097),(494,9445777926760680726704),(506,995412629462950021),(524,990910679573102740),(528,3984965150914137202761),(530,4685968447862754230310),(531,837766849014022289),(533,9445746393866841956512),(534,9002984002601856082053),(537,454910297112125460),(541,999917878962077846),(544,1013428127551529110),(556,557138912068617926376649146470),(560,118761685926086),(561,9076820523440800456902),(562,1144039658134380649),(563,125352446599220),(564,3209967671400791711748),(568,74357940935342691024781490),(569,628947897159993720095716720790),(571,1108012517094449353),(575,1148557009174143191),(577,1148538315932745878),(578,8486484173537817460935),(583,123709689569332),(586,1153060609405583580),(588,139104663568484),(589,9445872500154771898583),(607,1139536614907257008),(612,122408425186410819356295234),(620,633901773380059439514267467926),(621,981897982156275784),(624,10469965877),(635,14899929301),(637,1148557009711014095),(641,8080475631340185878675),(643,1139534415615606848),(649,1139532215786348596),(659,1148541614803321039),(661,15436906723),(663,76473561146694288360972489),(664,463926291520200745),(665,140202833797265),(667,1031441426750709908),(671,1071984270167023791),(675,1062977070777794724),(677,604180029024783564174210605108),(678,139103724937380),(680,4095650118955552137298),(681,9408884439714182652111),(682,9445881522748867272866),(683,5172603778213791504075572200849542),(684,117657878691926),(688,127007083225174),(689,4990042280206309517741330728665222),(694,3837386691974577856580),(695,32039670540121858879045636),(698,1148557008301646014),(699,9445746396616225120463),(700,75321378766864),(713,31435797966661147733557284),(716,9261238420729274294334),(717,118207835963539),(718,327709),(719,3837386693622905561120),(720,127558852305022),(721,436884902143926289),(725,1639370194458083372),(726,1639378441399271468),(733,563003284903239712),(734,1918587496001439842308),(735,3800484189480675614761),(739,3689691127350883926025),(740,963836847690784832),(741,1648386740299874350),(744,1139533859148005463),(747,1148540514956050484),(748,262473514794756239832910438404),(749,9445746394417000456352),(752,68010268667072701447536797),(753,7969714102104635801733),(755,1144031959606591520),(760,9076811514592278274198),(770,414377898519330836),(780,572024229798355023),(783,2576168107864424556545530107797548),(801,9445872510600199127202),(804,77380587633871627314897093),(805,138001461330070),(811,9076897086833690337467),(812,9335151505515361149124),(814,8560248631284561657991),(816,8523409190731657060548),(819,7969714098256210960517),(820,38387269052944049075036225),(821,126459139006569),(822,51133398310982),(823,125357748330601),(824,73752555643291296035217556),(825,17114833125),(827,140754468831452),(829,9408812373322977894598),(831,47834460635158),(832,1144040757646008425),(837,9408884439714115485872),(841,1324114368627269641),(843,1153061708313116862),(844,108313439240333),(850,563003285440143392),(851,436900846605959197),(852,1139532216055480360),(853,1787965337157812228),(854,454914145604149268),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(858,3984965149814021595204),(859,1139529467276009619),(860,1153061709319733461),(862,8781713156154913759408),(863,1139532216055480440),(864,860289795288826018),(865,77380587521266242058190900),(866,1040450275608535175),(867,609136625549358389139478339666),(869,6308945987),(870,109959283810356),(871,954848888547188789),(872,1099005318041018564),(873,3252503),(874,968391025994047540),(875,66527500754996),(876,3318043),(877,1008892084880941109),(878,126451958226996),(880,8117535783463565844532),(881,69823436044574055770128436),(882,77076990962261834710827060),(883,41543324360596109468558530138457489460),(884,5172623584951930333818784113606856),(885,32038895664264827327799312),(887,3252519),(888,1013429221290999860),(889,9039863975001919627396),(890,1769972931565568044),(891,7268503610982702424105),(892,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(896,32038895664264827462058000),(898,3350833),(899,14352044320389790793794),(900,14499618272979467206722),(901,9445881521098727366875),(904,65894242622850078675615876),(907,3350845),(908,77380661366798127675728034),(912,3252549),(914,3318085),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,544992186539229222),(923,14610298737421724516418),(924,8302025743298712903840),(927,468400752277233669),(929,3318097),(931,262474119626695511910847709250),(936,80273342496875),(937,1103499020117516429),(938,80273342496808),(939,1026900988382969956),(941,900800198816596040),(947,954843394345042004),(950,80273342496832),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(955,1008886589873487968),(957,972895731307823239),(961,9408911461862038323398),(971,125909182521477),(976,9224471042172615540923),(977,80273342496820),(988,1031442526463713481),(992,9408879931166014644374),(995,544994935452770340),(997,69825498579009),(998,68726255427661),(1001,3984965149811403989012),(1004,468429892288651341),(1006,68725181653069),(1011,1035953266741813289),(1013,563005484866117705),(1016,123314344747336099095494722),(1023,10134519872),(1031,441403896880578610),(1037,3984965149812410720297),(1050,138548934615093),(1058,572025878461669447),(1062,13221855397),(1063,1026930674324283433),(1065,8449581680390435315848),(1067,126457259958377),(1069,119860593524856),(1071,4464575992129231691817),(1072,17614238560735380151456110419145769004),(1073,108312768209028),(1074,572025877991931983),(1075,10134519928),(1076,9445804950009323200717),(1078,80273342496888),(1079,1139534415481462938),(1117,140203236565190),(1124,67792777977970753722514664202713972768),(1137,463922444504809545),(1138,463924093772251215),(1140,76473782525628768177365045),(1141,69827377741886),(1142,51682885672982),(1143,9408852905719019782279),(1146,9335097462319832735908),(1147,1153061708313116883),(1148,1035937871297044532),(1149,9445881522748330311893),(1151,9408839395470833500310),(1153,1067469668241670228),(1155,495453140528439366),(1156,119305065365576),(1157,119302649348148),(1158,5192923292768438699446070352977961),(1159,274854729019115366590001463342),(1163,119303454769224),(1166,119302649348160),(1167,1040449725517078678),(1169,7933005284632488460420),(1170,1139528917520589001),(1176,8117540287063462060180),(1179,139104663568468),(1180,139104663273524),(1181,262470492037476332793191841836),(1183,81919253839900),(1185,544758907139085352214967066772),(1186,140754468700371),(1187,140754468700365),(1188,140754468577437),(1189,1071984270166769830),(1191,88521222914112),(1192,140754468700269),(1193,47834460618772),(1194,8302007697010540576904),(1195,69825498669118),(1196,9335052421375286984858),(1197,382843355278901268),(1198,9224371956933029240979),(1200,7969952819276588228756),(1202,936835043887792261),(1203,8560262140434176311432),(1204,572010484829143110),(1205,53332153090118),(1206,53332622934081),(1207,69823350833184),(1208,69825498456112),(1209,97315302678593),(1210,9445881522749001547998),(1212,2150190453584585897409895756611588),(1213,69827377741889),(1215,454914145604223049),(1216,1139534415213011140),(1218,463926292795432998),(1221,69825498578976),(1223,3837377660034230853670),(1224,122604070346817),(1225,954875284611965093),(1228,3726683695789549985833),(1229,1148555905367113890),(1231,69825498677280),(1232,1026930671908069428),(1234,563017029805252677),(1235,648571678091714612),(1236,563009333223923732),(1239,108307600261140),(1240,69825297104947),(1241,436895898602676292),(1245,7674624745369370738828),(1247,7674566190327676371077),(1248,1139529467276443805),(1249,53332622934045),(1251,53332488675393),(1253,85770296098869),(1257,562997787881807901),(1258,9445881510651621875888),(1260,8302003217603390636168),(1262,9076811514592278274246),(1263,118761685827731),(1264,73752924596188818204934349),(1265,1013431426018943040),(1267,314470321470415540720478142508),(1268,3837386689776091471910),(1269,1153045214564909201),(1270,77380587521266241387438240),(1272,9445746397715736682656),(1273,9445746394417134690464),(1275,1139534415213011092),(1278,1035937873579024425),(1279,140754468946149),(1280,40878426359450087458638502489129926804),(1282,572013783632502857),(1283,1153061709118496990),(1285,9445872500154570481824),(1287,1040457422433992870),(1289,9408852906269715611798),(1290,141302344679488),(1292,68725987065885),(1293,69827377684545),(1294,8523409190730717511816),(1297,73752444949314401467441285),(1298,69827377872958),(1299,77380661402821425928437922),(1300,9261364533069014925476),(1303,85770296107060),(1304,10470006849),(1306,10134519860),(1307,40545916528959928319303275651009159238),(1308,4612172464368527310884),(1309,9445881522749001416894),(1310,752191854459879465),(1312,53332488708128),(1314,1139532208202579996),(1315,53332421550148),(1316,572010485097168925),(1317,572010485097603104),(1318,9445881522747390746814),(1320,53332421550112),(1322,65289669037080275546341511),(1323,119860593524800),(1324,1144034165945630846),(1327,995412079304810661),(1328,125357748953229),(1329,8389484636),(1330,69827176046639),(1331,68725986992195),(1332,69825296998447),(1333,91883048187080092137390096),(1334,17614238548355979832402798062946484240),(1335,37480722203628425615786028),(1339,262472305868950137102397882384),(1340,262470492148165809933201719312),(1344,9076798001594171465878),(1345,1148557009711120606),(1347,1148557008100319422),(1349,4058752127208774099017),(1350,14942227534160608165904),(1353,3837386691975785865248),(1355,486445941273698372),(1361,69825297129531),(1362,141295700901952),(1363,123151678365736),(1365,1148544913740849353),(1368,436900846203305999),(1369,108312969494662),(1370,4612154448320213319716),(1372,1026940575633997924),(1373,1148555359436914878),(1375,628933389016735290321900470288),(1376,140204713083100),(1379,9445804952206936744081),(1380,32040297616812779986280454),(1381,69826370871355),(1383,1148538315999994054),(1387,54432000286740),(1388,269902968788186869195566759980),(1389,33551602663459632861003820),(1390,9334845229950213267601),(1391,563003286044188704),(1392,14905446628855839596585),(1394,981902380337037398),(1396,8523368650087532626056),(1397,9408947493957323702462),(1398,972895731106521223),(1400,50583642480708),(1401,69826371108929),(1402,53332622778385),(1406,121502545199136),(1408,563009883315355680),(1409,77078245480477032680317118),(1410,563003286043754525),(1412,8523395679932774949014),(1413,116558702747783),(1416,123709958054086),(1417,574473094970082798742581878982),(1418,999917878962102407),(1420,69827377872990),(1421,8117490718327281189009),(1422,1153061709319676109),(1423,3837359659931050475552),(1424,15089670863666976956420),(1426,1067478469435760772),(1427,53331616145440),(1429,32946918275626545650696196),(1430,269901155104287026273338327109),(1431,468430992672694351),(1433,463918595878494230),(1434,3837377684775725768740),(1440,122601385640006),(1441,1153060609606852828),(1442,1153060608197492955),(1444,3837377677628094857224),(1446,4990042282926429514369593045598345),(1448,1108007568621101266),(1449,140754468700333),(1450,7785431311700773118084),(1453,563017029335531597),(1454,53332488675408),(1455,86321663098920),(1456,53332153073729),(1458,685850821877394178768682688578),(1459,9076770979996407218326),(1461,1153052362329686097),(1462,37480722203628425615786021),(1463,20605244974835051226356791550004461634),(1465,9445795942809799827632),(1466,139652338819167),(1468,9003002018649834406021),(1469,8449631216137508806790),(1472,9445746397716005183689),(1473,8117540287063193264261),(1474,1148544913942175945),(1476,8302034753247350694048),(1477,85771571437601),(1479,9408884439714182586569),(1484,8781695141208057897161),(1485,4021858626415561875526),(1486,139103590686940),(1487,1153061707440578750),(1488,572025879535558743),(1489,563003285574426644),(1491,968378385436033174),(1494,70126220946839223790018693),(1496,9335065929974743187604),(1498,8117540257923182280837),(1499,9076770979996205965462),(1501,999917878962151559),(1502,53330676531248),(1507,139102651064477),(1508,70125667499474967975755911),(1510,1130525566757953671),(1513,77380661308244735987212496),(1514,9003002018649833898131),(1515,1013428677844263047),(1516,4464566973385440542788),(1517,1022438075987951764),(1518,53332622811168),(1521,9076798003793396162695),(1525,122602056712224),(1526,1144037465621504206),(1527,65289927291497307614773383),(1528,1107983376009314367),(1532,609120302061871577360593395720),(1533,9076798003793396162710),(1534,69823350833169),(1540,1008926177124515936),(1545,563003286044024861),(1546,122060287959187),(1547,9445872504003733618864),(1548,454892702778335252),(1551,7933005263191206428817),(1557,563003286044188737),(1559,120960574890117),(1560,3726625148993387438100),(1564,9371909829592087273534),(1565,121501739794500),(1566,122604070346814),(1569,414377899526103077),(1572,468430992672546863),(1573,2576175541549621358745259415650348),(1574,69825498677328),(1576,7181320242),(1577,69827377856604),(1579,57181383442477),(1580,534850247008262334054359171206),(1581,8117540287059636330629),(1582,9003074085041039229100),(1584,69823350833181),(1585,1842030526073315374),(1587,14647012043646870560774),(1588,8560257638483816398993),(1592,68726725238869),(1593,436895898468458528),(1596,563017029469773901),(1599,554003234286264358),(1600,2251609936497483573855380341899308),(1603,53332622876701),(1604,8389484597),(1607,140200551743552),(1613,1139534415547629632),(1615,1031448023216472260),(1625,1783483730917580844),(1627,14905446628855504052265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa35dc63b16a1 0x11e41e083e702c2 0x1bee22786ba82c3 0x208c23c89c7102d) (w 0xd8c36686fb1042 0x144c1c284bd08de 0x22ec031831e897b 0x1b341f284bc8a27)) (q (w 0x1c0e24e848e897b 0x584411470d897a 0x12943ce86cd0e1a 0xe1436681c7097a) (w 0x71e0ad850c82c3 0xf9c1f2877f1046 0x57440b44bd8782 0x1c3623c83c10a1a))) (q (q (w 0x1444247846f0d75 0xd8e386882306c6 0x208a237c8f70cf5 0x11e41e0870316ba) (w 0xd8c410800d103e 0xd8e416816182c2 0xebe1d783ab08dd 0x1e72288c5b30555)) (q (w 0x1bcc20d425784ae 0x2604411467b8832 0xdd41688505103e 0x20bc416838306f6) (w 0x86463042d1858a 0x58425985f50f3a 0x1a2431e85c1028a 0x20b440b829b0d0e)))) (q (q (q (w 0x20c21bac82f0b5e 0x281a381c69d1316 0x119c416470d8bae 0x19e42ef86748e1f) (w 0x183c3108b990c3a 0xf445a280ac8bbf 0x15cc1ee85f906c6 0x1c0a1eec70f0b5e)) (q (w 0xf041f3877f02ca 0x1c3c25f8823102e 0x135c579416587ba 0x205c25f88230bf3) (w 0x17041ee869d1062 0x1c3c2d781650be6 0x14a441341658ae6 0x15cc3fc813d0afa))) (q (q (w 0x8a4225849a87bb 0x1c0e41683831046 0x1c4e4b786731061 0x18a42d783dd02c9) (w 0x7120b2c82d0e1e 0x20b41c181450882 0x58c62c879c87bb 0x168c158877f0af2)) (q (w 0x15740cc8ba70522 0xf7417983131046 0x59419287bf087e 0xf764168383089e) (w 0x1e5c411815d0e25 0xe0c3fc83dd02de 0x1ee415c43dd905a 0x5e6416838302f2))))) (q (q (q (q (w 0x148c29483dd104d 0x185430d86230c42 0x163c2d78629027a 0x151209ec8170432) (w 0x57441143dd947a 0x17e2311c13d097e 0x142c53482250736 0x20a440c8aa317ba)) (q (w 0x20c45258713064a 0x12fc41186230ce6 0x5e60bc881f027a 0x74a2ecc02d0bb1) (w 0x135c0bc46238b82 0x12fc41186731062 0x270a09ec817027a 0x1764207417989ae))) (q (q (w 0x249437244bf881a 0x20b41c183f7088e 0xd241c586488e1f 0x2d521c5c60f086a) (w 0xd7c18c443580fe 0x19263198a828633 0xf9422581c50a2d 0x20b41c188230452)) (q (w 0x1c5662b89e68e27 0x116c483829d17ba 0x206427f815b09f2 0x149418582f302ca) (w 0x4f44128311104e 0x20b41c184c50efe 0x251c1ac471b8cfa 0x208c1148703038a)))) (q (q (q (w 0xc2c3df871b0e3b 0x1e7238dc82d0706 0x207c0ad86a71292 0x13b42eb870f1046) (w 0x10dc38d88310d3a 0x1dfc4168383098a 0x2f744ab8714886f 0x20c426b829b053a)) (q (w 0x206448385c10c92 0x209c29282f302ca 0x56c09e88250622 0xe0c18584370e26) (w 0x10de40b877f105a 0x169429d81ab12e1 0x192441885250aba 0xc2c38989070b82))) (q (q (w 0x594179813d104a 0x1fe41c18311104e 0x1bea353c82d102e 0x1c3e416838307fa) (w 0x5442868a4b14f1 0x207c1c980bd08f2 0xd641b989250112 0xcf460a87a30e1e)) (q (w 0x1a9c2f98343068a 0x1efc414881912e6 0xf9c0518313064a 0x192441885c3086e) (w 0xc2c38989070b82 0x594179813d104a 0x20b41c18311104e 0x1a741bf4089902e)))))) (q (q (q (q (q (w 0x93c2e089731062 0xbcc3df822d102e 0xe0c18888270a4a 0x10dc09e8825105a) (w 0x8944c5433d8ff2 0x116c0ae897117ba 0x1efc414881906b2 0x2242628aa3064a)) (q (w 0x205c12785c30b8a 0x209429282f30ff2 0xe0c1888827027a 0xc6434e8831105a) (w 0x89627f80890d3a 0x61c22d829d13cd 0x2a5c29d835905a2 0x17042fa85a50b6a))) (q (q (w 0x5943df8819120e 0xc44413852505e6 0x209432d882d0706 0x131421b83e7027a) (w 0x89419e87f90112 0x17d42e0824e830f 0x61c41885d70b6a 0x1494179833d044a)) (q (w 0x4f44128311104e 0xe0c044843707ce 0xc2c38e87f9105a 0x22641683830f7e) (w 0x61e41182290609 0x86439786230be9 0x2762112cc6104d6 0x2a5c1df82c50166)))) (q (q (q (w 0x5642d285dd0efe 0x205c102829b044a 0x16343fc88270a4a 0x12ac2598b130f3a) (w 0x2b41ca84eb079e 0xc942118829030e 0x22409e882502ca 0x1b0c0a883e50e06)) (q (w 0xe0c411844b0452 0x13b438940b3905a 0x2cc418863309f6 0x2ce41683831046) (w 0xffc1c484350691 0x1efc5678439015a 0x5841c186330112 0x20b41c1844f105a))) (q (q (w 0x19d4227828882c3 0x19341c1808902c2 0x58641688310d3a 0x190c33b812304bd) (w 0x1efc4a480ad094e 0x142423c86768247 0x57405985b50d3a 0x58426285d7102e)) (q (w 0x2cc41683831062 0x121c3ec8c4c82c3 0x18ec07f8472830f 0x19f427f80890706) (w 0x113c41681610166 0x2a0b0c82d0706 0x20b41c1863b089e 0x2dbc54b400b82c2))))) (q (q (q (q (w 0x174c2798648844b 0xb14523822484bf 0x83422784350692 0x11dc40f88270a4a) (w 0xfac31083ff07ee 0xe541e8800b0c2e 0x209404480b302c2 0x1efc40c8165027a)) (q (w 0x2e32d882d0706 0x26ca044caa3046d 0x162411740b3858e 0x205c14c86fe827b) (w 0xe8434486830c8e 0x134c1e187610662 0x20a440c8a6f0b5a 0x61c32d800b103a))) (q (q (w 0x291c59a853903d2 0x20b4005881d0b02 0x5960d6868682c3 0x2418483310a02) (w 0x1b24396876301b6 0x2638387370e12 0xf0c34183a10661 0xc24199418789a6)) (q (w 0x243968001004e 0x10cc24581870e6e 0x180429280b312fe 0x268452381610bf6) (w 0xe0c21188291032 0x2c40e88250b02 0x55c5244009905a 0x15b429e81e914de)))) (q (q (q (w 0xdcc4138525152e 0x24fc16282ef0dc6 0x106c20b8b7901c2 0x24e41fb84490572) (w 0x160440c8009103e 0xe0c412800b103a 0x2b20b0c65b105a 0x71424d81ad928e)) (q (w 0x58441182290de2 0x2094005881d0b02 0x145a0b0c82d0706 0x714276832d091e) (w 0x1a7441683830de2 0x20c434e894683d3 0x175c374420d82c2 0x2c10680ad0e1a))) (q (q (w 0x193441683830c66 0x8360b088310d3a 0xf1c1e18a6f0d69 0x77c40b81630a1a) (w 0x116c4ac826503ba 0x207431985811032 0x1efc33a860f0016 0x19341c186490baa)) (q (w 0x122c32d882d0d3a 0x1754091879d035a 0x20b434e83830c92 0x6b44a385d6835b) (w 0x834224881f1342 0x7a4411869d0706 0x20742c081611062 0x83641688250016))))))) (q (q (q (q (q (q (w 0x175c25d89c30f39 0x11e44188383098a 0x42421c4225905a 0x291c5b641098886) (w 0xe641e386b50b26 0x205c0b185090a1a 0x19242ea81230f3a 0xae440f89a1044a)) (q (w 0x7a4411820d08f2 0x20640b088310d3a 0x2094005881d0b02 0x48e32d882d0706) (w 0xcc419b804b0611 0x7a61e1850482c3 0xd8c28d420d89a6 0x131c25f42258a3e))) (q (q (w 0x11d41ac422f87da 0x1b840af8a810192 0x182420c82db0f7e 0xfdc223841b0c22) (w 0x111c1fb8aec82bf 0x3a45114237903a 0x5bc0828c5a84cb 0x3a462d41058892)) (q (w 0x20bc4bd881684d7 0x9ac3d180e11762 0x13ac27380ad0952 0x11241fb84f7098a) (w 0xa2602d877a84d7 0x284a135c44904d6 0xfdc135883101fe 0xf240e3426b8892)))) (q (q (q (w 0x1fc23c877f103a 0x4160b7810500f6 0xd6425b8a31102d 0x57c27b89df08da) (w 0x1fc3d1882f01c2 0x1efc40e82370016 0x25b440b415f8892 0x71e23c84f7098a)) (q (w 0xb1421f82f30665 0x71c20d84190c12 0x11241fb87a301c2 0x71e0af86d500ce) (w 0x10f211bc4490511 0x18241e4815b17d6 0x71c03d82650efe 0x11241fb815f046e))) (q (q (w 0x71e135882282bf 0x71a0afc82d02be 0x205a082c15f020a 0x19940f586f504da) (w 0x1d8c384864108fa 0x2a4c41488190b96 0x57e1b9811902a2 0x20bc0af8a19127d)) (q (w 0x241c39a82070246 0x1b9436a81050a4a 0x208c5db84030cfa 0xbcc47f84c51426) (w 0x3fc2248633087e 0x20ba0afc52d07ee 0x55c28484910246 0x2bd43bf8c590f3a))))) (q (q (q (q (w 0x209c188831d103a 0x4143df852d02be 0x208c3198bb7087e 0x112447f84c51426) (w 0x24fa082c0ff07ee 0xb9c20e8417019a 0x100c08288250c5a 0x284c4118633176e)) (q (w 0x112447f84f1098a 0x48a066c0ff07ee 0x41631584b513c2 0x8a42558b430245) (w 0x39c4aa415f9046 0x193c373815e838f 0x41409180ad0b5e 0x11241fb862b0572))) (q (q (w 0x26444184105898a 0x2edc082882f102e 0x112407f83f70c76 0x33641680cd09ee) (w 0x24ea082c1e70a81 0x57e54b859f03d6 0x14620f3c69d1639 0x18ac560416d82da)) (q (w 0x99613186c0846f 0x9ae0b580e5011d 0xee01d838d05d9 0x1d9a144c397064d) (w 0x4c214cc0fb01ee 0xa416a41318a9e 0xc7c1d98b028573 0x18e418a828e85a3)))) (q (q (q (w 0xc7e200847085ab 0xa3e31c831d051d 0x94a193c4b50cf1 0x20b2196c5710d1e) (w 0x34410433d8de2 0x229a1a1c81f105a 0xe4a1a2c89700fa 0x12040d8411b8236)) (q (w 0xb8428841b187de 0xaf4574437f8c5a 0x297c2a642bd857e 0x16821c6c5af0556) (w 0x8444cd43938b1a 0x2182108c68b140e 0x2f74284850b08fa 0x314c1bc8b9a872f))) (q (q (w 0x82458c43a1810a 0x3aa1dfc8eb0413 0x3fc2ac40eb8956 0xd2e0b4834a879f) (w 0xf32200c6290a5d 0xff403043cd8c5a 0x1076225866080c3 0x71a1d7c4f3075d)) (q (w 0x18ac19341c788a6 0x10ce2c08b48864f 0x11ba21bc44d0aed 0x165c56d444789e6) (w 0xdc61b8845888db 0x3ca22cc2cb0b25 0x18b416c40f38d96 0x11be031855685b3)))))) (q (q (q (q (q (w 0xe2a238cbb71401 0x84c050438b8c3a 0x2332050c0bd016e 0x1a2a109c8870af6) (w 0x1a6409c44ab87ca 0x16c408d81c2897f 0xfb415688488237 0x14a431c800d0ae6)) (q (w 0x298c2ec44c780fa 0x131a288c40d081e 0x15cc1f686390d8e 0x142263c529001a) (w 0x2bc2120c4e30482 0xd542408c71165a 0xafc45d435587da 0x2964010801d002e))) (q (q (w 0x986130840e8a5f 0x12c413085cd06dd 0xb742d8811b08f2 0xfb431c84770a5e) (w 0x14a41f2800d0ae6 0x1c2a08dc4c70726 0x140a130c6a10ca6 0x9e4425436f847a)) (q (w 0x984418807d11c2 0x1eba08dc4c70236 0x15f40b9816b04fe 0x54461d851c82e7) (w 0x15f43fd43938562 0xb141c984c79082 0x2dcc10c81ed0a8e 0x5414882a50b66)))) (q (q (q (w 0x18d432984e90d2a 0x7b61f285730d42 0xe4e466857d1025 0x7b43408a1b098d) (w 0x1f408d839307da 0x219412041ed801a 0x2c62120c63f18f2 0x151e27185038aa2)) (q (w 0xe4a2a8c2a5144d 0xe4e03e800d0236 0xa922a8c6350aa1 0x11e42934557802a) (w 0xb1416e840d0162 0x140c1798c9f0d02 0x7b408d83ed0852 0x342be84570726))) (q (q (w 0x5ac27187b68a07 0x125c28b85190d42 0x115c1c983e508f2 0x9fc2344497898a) (w 0x131c17982790cfe 0x1034162802d193e 0xfb42818497081e 0xb600683930236)) (q (w 0x18fc4328c790a21 0x125c0b986a10d02 0x202c1f6800d098a 0x14b41aa811b005a) (w 0x1420b9c393064a 0x10340398493072a 0xbcc64f82c505ba 0xfb41aa81730852))))) (q (q (q (q (w 0xe4c0f6852d064a 0x210408d802d118e 0x2bc2016c11b005a 0x120463883550a6a) (w 0x19ac0064073801a 0x1cc120411b805a 0x46c2a7832507da 0x160c40941738cfa)) (q (w 0x2d0428b41ed9186 0x17bc055838f05e6 0x11942e686a10656 0x100c22b81ed02e6) (w 0x342b983ed00fa 0xb608d802d07ca 0x186c4cd820f0ad5 0x160455c40ab8c62))) (q (q (w 0xf541ef84db0a5e 0x15cc2e6826103de 0x215c0e686a10cfa 0x1734237866e8237) (w 0x46c211855710ae 0x181a08dc00d005a 0x204a0b9cc510e8e 0x16aa0e6c8870b0e)) (q (w 0x3743b08c530506 0x37606c80d1000a 0x19fc0b980c70181 0x254c20783290902) (w 0x342c08c7907da 0xb4337800c82e7 0x54e1f68152841f 0x90644483550481)))) (q (q (q (w 0xb408d83ed02a6 0x54e107852d0a9e 0x18fc4a982b502e5 0x20520b9c3ed10ca) (w 0xad600685870236 0x20340b980dd0d99 0x161c003852d0a9e 0x31e41f68865001a)) (q (w 0x83c0a982b50c7e 0x46c1f68241005a 0x83c296854f005a 0x3401681cc81bb) (w 0x210206ec07d01ba 0x6fc03e82131436 0x342bd811b005a 0x151c43f415381ba))) (q (q (w 0x3740df821302a6 0x1f41f6802d0236 0xb741b8402d801a 0x153c20e813d074a) (w 0xafc160846081bb 0x54e03e888e8237 0xf1c6394173913e 0x7361c28138837f)) (q (w 0x211c41c802d1075 0x38e0718bd4841f 0x2242109c2e90555 0x1462120c07d017e) (w 0xc8215ac3d709d6 0x145c5e6843907b6 0xba630e861306be 0x2c62194c39f1089)))))))) (q (q (q (q (q (q (q (w 0x200a195c39b0732 0x421aac813017e 0xebc28f401187be 0xe3e03f85e286e3) (w 0x2c221c9c4ad1705 0xb446e439b889e 0x7b429482ac874b 0x342b983ed0c72)) (q (w 0x22da156c8dd11c2 0x237400683a50cd2 0x212447082ad119a 0x22ec179896a855b) (w 0x7b42be88cd075f 0x237400682ad1026 0x7b61d288b707da 0xab603d80750edd))) (q (q (w 0x3021d2c4d50e65 0x105420783ef07e2 0x115e2c488c2883b 0x113407c83ff1425) (w 0x1196537853888c3 0x205c1138bf902b1 0x106c3048611146a 0x119c3fc857900ce)) (q (w 0xfec070882d0576 0x207403f80790f46 0x208a234c81f1216 0x205c51884ad138e) (w 0x334410800b105e 0x11a423c881d103e 0xefe26783be88d3 0x141451b8491127d)))) (q (q (q (w 0x172c13d881688df 0xa241e387330ed2 0xfcc545820708de 0x20a447189e90c02) (w 0x11be17d881f1032 0x1a842ed83530449 0x1206518882e86a7 0x5ac41684ed0706)) (q (w 0x842248c823102e 0x98434b848f03de 0x84635087bf0b9a 0x125e41685730dba) (w 0x8940b5800b0901 0x136e350833d09da 0x2b2240c4af0901 0x2772271c0611776))) (q (q (w 0x149a281c0ad0642 0x140c1b484fb0986 0x5ac066863309c6 0x109a271c6a1044a) (w 0x286c4184427845a 0x144626a893a8a07 0x3162297c15d133d 0x76a29ac3130102)) (q (w 0x122429741db8912 0xd742d58c708a8f 0x1da40b245598ec2 0x22c4dd456b8e66) (w 0x15de565893a8adb 0x15e618b84eb1621 0x15e40e28b9d0245 0x84a0e2c82d0706))))) (q (q (q (q (w 0x3fc35d833f0c1e 0x264440b42138b62 0x2b441887bf0426 0x3fc22685f10af2) (w 0x208c0e2882f0c72 0x714281882e8427 0x208c1098821102e 0x140e50d88168427)) (q (w 0x164e06688211062 0x20ba2d0c1d91461 0x164e41181c50b26 0x1fac037832b14ed) (w 0x20744d0843317b2 0x2b4179831106e6 0x205c4c885f10876 0x207c1a180ff0af2))) (q (q (w 0x2094233833d0b26 0x208c0e2882f0426 0x20c431c88191052 0x151c40f41c5905a) (w 0x15da109c1c51062 0x213458f81df121e 0x292c17e854d058a 0x20644148205037e)) (q (w 0x2c40e881f0a9e 0x24366815d0a5a 0x714418881f0016 0x84c4174009905a) (w 0x20ba004c8170012 0x33441083830a06 0x1fe4418882d0012 0x208c2a584bc8013)))) (q (q (q (w 0x28741a7860d0c42 0x17341c1882f0f06 0x11a41a184550b1a 0x2084416800d064a) (w 0xf945b08822838b 0x11d434d42138782 0xfec07086530192 0x28d43d180ad047a)) (q (w 0x84c1a882e305b6 0x11a40e2830d062a 0x18e4192858d08aa 0x242e6800d0686) (w 0x20b441087f90b06 0xfac5a0869a8193 0x124434b41c58c3a 0x208c19e86a106a6))) (q (q (w 0x6341678ab48427 0x11f41e1873701e6 0x5744e38b6117ba 0x32440e858309a2) (w 0x20bc41088191052 0xd0c2e682130706 0x2441687f90b06 0x21a405640c9902e)) (q (w 0x84e2e682610d42 0xdfc0ee899b0f41 0x162c18385290c5a 0x8bc31e8c78859f) (w 0x10a426284cd0d36 0xb3c40f83ed0912 0x84c1798823038a 0x162c5c785cd1176)))))) (q (q (q (q (q (w 0x18e441487bf064a 0xe0c41788210012 0x3244128529105a 0x16cc0f98544838b) (w 0x69416883ab1336 0x18c2c488bb0a26 0x1efc294863904b2 0x1b341a1862d0012)) (q (w 0x324412882d038a 0x34a031c0090b9a 0x24064caab0c42 0xe240f98040838b) (w 0x2b40488139039a 0x45408b81111336 0x110c0d28565062e 0x18743df864b11fe))) (q (q (w 0x1a6c0318a310ca6 0x20bc40b86390b9a 0x18c07f800902ee 0x208c61588168083) (w 0x20bc02084c509da 0x24066881f02ee 0x30ac411404180c6 0x269a048c4c509da)) (q (w 0x5741b1850d0142 0x2b451880930272 0x45408b81111336 0x6940d38489062e) (w 0x194c32588230886 0x1a5c34d86a10c3a 0x207440b8091067e 0x17340bb81c5105e)))) (q (q (q (w 0x5bc00486390f7e 0x207a020c0630082 0x1060318041019a 0x5643bf833d13d5) (w 0x18e35082110ae6 0x4cc11681590efd 0x18c27780ad0b72 0x18e41082610d42)) (q (w 0x53c0a680f10239 0x11f436c8a79073a 0x304c5ee86fd072e 0x86c136850916c2) (w 0x57426882b1044e 0xe0c41780631046 0x20a440f80cd1042 0x20b43fc81df1032))) (q (q (w 0x1a942888c2a80c7 0x2460ae8a5104da 0x16dc33b83630be9 0x1734048882f0d3a) (w 0x20a415882190436 0x1fe40ae81df1032 0xa442ab881700c6 0x2082049c0090082)) (q (w 0x205c031802d0a66 0x104148882d0aae 0x1dfc04988230012 0xa4440b87f902b2) (w 0x120428b40098082 0x136c247816b09c6 0x113424b85f1044a 0x18ec00486a101fe))))) (q (q (q (q (w 0x9b45ad89e68083 0x289447584dd04fa 0x209c31f829b1032 0xfac02088310012) (w 0x18ec07f844d087a 0x10344ff89a08083 0x2c114851708f2 0x18741f58041105e)) (q (w 0x11342f8843d091e 0x10627f863b01fe 0x20bc11483750245 0x13ac26284ff1322) (w 0x10602084ed1062 0x208c0058c2b105d 0x87c04840638082 0x14341b98a7904fa))) (q (q (w 0x132c21d8bfb06b2 0x113c03184c509aa 0x206441487bf01fe 0x1224192815d0c76) (w 0x104411800b105e 0x25c40f180888017 0x6bc09140638536 0x2064031883104be)) (q (w 0x30ac41781bf14a2 0x20740ae850908f2 0x208c00488270016 0xb2c0d640638082) (w 0x122441780a904be 0x1992044c83108f2 0x16ac0fd820118fe 0x24ec14b859f0562)))) (q (q (q (w 0x1ccc3af826d04fa 0x1a744ff81228123 0x244417864d04be 0x131426b88310112) (w 0x29440df8b2700c6 0x574005881d03ca 0x206441480411046 0x2e4168009104e)) (q (w 0x209c00586d70685 0x2e201882d0012 0x2082020c0e50ccd 0x3341c1882f1436) (w 0x18e005882d103e 0x4c4237862d1049 0x208440c83c30a02 0x20bc23e848d08f2))) (q (q (w 0x20b440f80cd0706 0x20b42bd89c716c2 0x22640f80cd1042 0x2094162826d02bd) (w 0xa2449f83cd0832 0x304c5ee847908fa 0x206441489c716c2 0x13444168383105e)) (q (w 0x57440f80cd1042 0x22440e890b0dae 0x2c0048827105a 0xa241ae408980c6) (w 0x22604488228127 0x2a60fd82010abd 0x207c1a9816b1461 0x114c0318831105e))))))) (q (q (q (q (q (q (w 0x207c06683830112 0xd22031c82d0016 0x22661782e306c6 0x28d4056c1c7145d) (w 0xbcc47c84350112 0x20841fd80090f7e 0x20b41fb8383105e 0x2c40f806308a6)) (q (w 0x1efc21a80ac8113 0xfdc1c1882f07f6 0x20b4005881f00c6 0xe0c056882e819b) (w 0x1682056c82d07ee 0x2b40338333058a 0x1fe42be80cd103a 0xe0c4178009104e))) (q (q (w 0x207c031882d07ee 0x28c2044c0890016 0x28d4599881d0726 0x209c229808901de) (w 0x20bc41083eb0012 0x207c03183f70706 0x209a044c82d0016 0x20841f58009012e)) (q (w 0x2c40f806307ee 0x95a04bc0891046 0x13444e38c1308f2 0x57c41240ad903e) (w 0x2f7423e82c505c2 0x134413689c7015a 0x1fe42be88e502ba 0x2244118097103a)))) (q (q (q (w 0xfdc4108383105e 0x2c40f806307d6 0x209c41688191052 0x1992004c8170012) (w 0x2e246850506f2 0xa6014802f0375 0x5b2017c5b10be5 0x78c6404063895a)) (q (w 0x255c14e8bdd0a16 0x57415885f914d2 0x13bc4f840898536 0x2b60bb88a0812f) (w 0x33624f84af15c9 0x54a078c37b1349 0x21940284115817e 0x7b444c4051899e))) (q (q (w 0x122420741179152 0x4c611984148247 0x2caa099c4cf15bd 0x1bdc20c414f86fa) (w 0x2fea0a9c4790cc6 0x24c20afc63309e2 0x13b42a8416d8952 0x22ac016889a82df)) (q (w 0x277c2f88358835b 0x40631d844b0202 0x40c03084410039 0x46a030c63b0896) (w 0x186030844b0202 0x2242081c45102d9 0xa2a0b6c8a1005a 0x90445041c597ba))))) (q (q (q (q (w 0x7962e8889c839b 0xae208ac115113d 0x8463e3812d06fa 0x19da109c2050185) (w 0x9f437f42258966 0x1e9c03e87a88453 0x62c0a98a38845f 0x12c4250801682a7)) (q (w 0x1f45d181ec8483 0x10403a82c084af 0xf7c52b42b98232 0x5d44f1851a859f) (w 0xfe433842d18f3e 0x2004165880285b7 0xc5600b871085fb 0xcf641c807d1075))) (q (q (w 0x130a18ac01d0629 0xd7c28b851f02d6 0x12b4071434386d2 0xd4e25c8b8281c7) (w 0x146c1ed84e70161 0xd8e215844b0a42 0x2c21bac2e7082d 0xde625d84a704be)) (q (w 0x24ea1bdc0e712c1 0xa7c09d832b0362 0x1424282800b03d6 0x122431f8c5311d6) (w 0x2fba0d8c4d7053a 0x14042b5430b8616 0x135c044437f8786 0x115417082d88113)))) (q (q (q (w 0xe0e2c684aa85b3 0x1fec1c4c2790011 0x27cc50580b08727 0xf6e4e387fa8757) (w 0xda61b484f10dd1 0xda220bc60b1451 0xca419a4369889a 0x18b41ba442b8656)) (q (w 0x8a21bac44507ee 0x384081422984da 0x46a00fc01f0202 0x2bb46178101802a) (w 0x7e00f844b07ee 0xec2081c63f1895 0x5c03043b187ee 0x127425483b1054e))) (q (q (w 0x4b4447401f803e 0x194c278869080c3 0x1f40f6412d8c66 0x37606e883e83db) (w 0x1162153c4ed06e1 0x97429043718b0a 0x163c2a1425d93e6 0xd821d8c2dd0b62)) (q (w 0x22a221ec0e501be 0x9dc13c87a9044a 0x1146339889e844b 0x214a233c0e70a6d) (w 0xaec0bd843508aa 0xb662c782d8886b 0x10d41c283d10629 0xb6616c82bb07f2)))))) (q (q (q (q (q (w 0xafa1e9c3d314a9 0xafe1a8834700f2 0x1eaa1a3cb8b0a19 0x128c1a3831b050a) (w 0xc942968079003a 0xf0423c84670806 0xf9c1f283cd070a 0x10b42c782bf07a2)) (q (w 0x240bd82bb0c5a 0xc6e170845505b2 0xdb416182f50981 0xafc1c283e50636) (w 0x119c1e6842d0b1e 0x5ec15d845505b2 0xc520bdc2e10c5a 0x2baa15dc3fb07f2))) (q (q (w 0x30e442542bf8c2a 0x1dc1e942c38522 0x1934346867480ef 0xb860f6835485b3) (w 0x1fea17ac3e50bc1 0x9dc3fd431584fe 0xd1e2ce879a8637 0x39c256816b1285)) (q (w 0x11141a3801f07ee 0xb861c982e0868f 0x2e7a1a3c347100a 0x12c35943558d42) (w 0x13241048956870b 0x1d643af8ad90d5e 0x82633185ab041a 0x2c6a1e6c4d70539)))) (q (q (q (w 0x2243fd43d1896e 0x1ff4406808887a7 0x8dc12f86a887f3 0xfe4403442d902a) (w 0xb84402842d068e 0x20443fd83931026 0xfe45ce880685c3 0x204a1a3c97b1026)) (q (w 0xd1c3fd43f992f6 0x9540f58208868f 0x23ac2448c530016 0x30ac40942098c7e) (w 0xd1c3fd8815035e 0x145a12ac2e11006 0x10b627683df089a 0x11341b485270161))) (q (q (w 0x13b42a78b810c66 0x2054216c6a1085a 0x10d612a8807068e 0xb84401802d1021) (w 0x201c21a8467900a 0x21a4058425584aa 0x16242e682610d42 0x200c0168805027a)) (q (w 0x200a21ac81105c2 0x204c40382e11856 0x20540d784350ff6 0x95612a880b068e) (w 0x1fec1a3c3891025 0x11a626b8254886b 0x10d423481af1029 0x14fc32b81dc88df))))) (q (q (q (q (w 0x16c405886370a52 0x15a418b87bb0b66 0x3172240c6370a52 0x151401f833903e6) (w 0x15a417084810a86 0x1aea19cc6370a52 0x9542628481889a 0xce4307846f100e)) (q (w 0x14642f2851a8673 0xa143cd844d02d6 0x11bc4038255098a 0x2e7440943398672) (w 0xce623788070672 0x22237c63d0289 0x9ca19cc5890672 0x11bc4094273889a))) (q (q (w 0x171414f8a250d0a 0x201a237c3391016 0xcc2237c46f08d2 0x1212247c2c7078e) (w 0x187421c851705d2 0x51424a864f089a 0x16bc23488070d46 0xce41928255098a)) (q (w 0xcdc17f8c6685d3 0x10343ee83a107e2 0x314c11985ab082a 0x68419a42338af6) (w 0x279c1cf83990abe 0x8cc249845d03fa 0x1bd437c87610dda 0x15ec136827d0452)))) (q (q (q (w 0x11bc17488130ff6 0x200c3fe880d1022 0x202c12a852d05c2 0x13941ae41a18672) (w 0x7ec63f41fd89ba 0x1a8c5c0423394ca 0x131426b8807086a 0x6860d0880104aa)) (q (w 0xd341a8819506b1 0x188430785490066 0x1eec2c782e507fa 0xcc58a82c08067) (w 0x95426287bb07fe 0x113c12a84c50d76 0x65613c88128067 0x2034265815d0121))) (q (q (w 0x204c3fd84890ffa 0x16f2048c2e11006 0x10541f882ff004e 0xf1c247827f066e) (w 0x24424482c70166 0x204c408857b032a 0x1fec19c880b04aa 0xb8440180331002)) (q (w 0x13540d08815035e 0x10b4403403384aa 0x202c0d088150066 0xb455340338672) (w 0x200c019880504aa 0x7b2019c81105c2 0xc543cd409193a6 0xee408382a68167))))))))) (q (q (q (q (q (q (q (q (w 0x41e226847f0d3e 0x184c30e83b50211 0x8644ff85af0bea 0x13ac0a8851512de) (w 0xcc257849f0162 0xb84401802d100a 0x1134019849f0756 0xb84401802d100a)) (q (w 0x1fec08386a3102a 0x204c257849f0162 0x204401688050166 0x2ce01982e11006) (w 0x2cc01984b3068d 0xde43cd40b38ff6 0x204c01980090636 0x200c1c981ed100a))) (q (q (w 0x5f420e403385c2 0x1ff440683d2820f 0x20540598109900e 0x9dc00440338066) (w 0x2c407f84408167 0x2e220cac4b10942 0x1d5404780b109ce 0x65439c844f01f2)) (q (w 0x40a047cb5f02d6 0x1fec409829b18ae 0x2044335829d0d46 0x131427380b106e6) (w 0x113c3fe83410a32 0x202429283630e72 0x20544ef880b0066 0x4643aa83a908c2)))) (q (q (q (w 0x113c5af808f071e 0x1fea047c19502d6 0x205426286a307f2 0xc4c07e88ef0876) (w 0x5ac0ca8363011e 0x3fc1c7408f889e 0x23c0844103889e 0x2f8c4ae87548213)) (q (w 0x2c20cac63309e2 0x97c08181951292 0x9e4409869d0c9a 0x42440a87fb0012) (w 0x1cac3114103889e 0x131440987090c92 0x14342858489090e 0x2a4c21187fd101a))) (q (q (w 0x202429282e11006 0x172c0e941098066 0x1c243958763032b 0x2a4c08487d90343) (w 0x19ac292821f14a2 0x22440a80c91016 0x5a43fd877d1022 0x1ff4406810302a2)) (q (w 0xcc40482e11006 0x23c40383250846 0x87c52881a08207 0x149428687d9078a) (w 0x2054064880b0cd6 0x200c3fe880d0112 0x108c019880905c2 0x29b2084c811064a))))) (q (q (q (q (w 0x19ac28687d9165e 0xb8440187fd101a 0xcc404880b0a4a 0x68406488148343) (w 0x20340ae81090112 0x20443fd83250ffa 0x23c403810308f2 0xd642e98446811f)) (q (w 0x29342db85568207 0x2c425384f10cee 0x2c634e825f1292 0x1b7c383809903d1) (w 0x116413e802b0322 0x122413c87cd082a 0x19bc52380b11026 0x1ff440687fb1022))) (q (q (w 0x2004019880905fa 0x2661708803011e 0xd7401582471641 0x16a422c8a47082a) (w 0x314c106866f0b4e 0x203440984891022 0xcc40482fd0ffa 0xae17088031002)) (q (w 0x1162058c1eb0209 0x17ec0c341059886 0x4262a0853d14de 0x17f4300818708c9) (w 0x121c08482470822 0x196c0588009020a 0xdfc0b04109948e 0x108429c872b0bf6)))) (q (q (q (w 0x5862438a6f0e12 0xbe42d6817d0eb9 0xf0c2fd83310a72 0x5862438161030e) (w 0xbf43fe866f0211 0x200c40080331012 0x26440a802b05c2 0xeaa015c811011e)) (q (w 0x1a8c0b5844d0936 0x94422140339026 0x33c019408f8ae2 0xae3fd802b100e) (w 0x12241ed403388ce 0x20140f68033100e 0x66c17088030056 0xf84139402b8ff6))) (q (q (w 0x2662c383a28067 0x216a067c10b0689 0xc8426c410989ce 0x1240298432830f) (w 0x276040809c8323 0x1cdc53b8721031d 0x170c26f83a68337 0x1c0d841a18656)) (q (w 0x16341f381f283a7 0xcc4013838483d3 0x12c2de41f3866e 0x9e19b8331004e) (w 0x22aa106c4891351 0x25ba03ec89b00fa 0x1704342421f8432 0x55414d821f0bea)))))) (q (q (q (q (q (w 0x33431e87a907aa 0x22ac5ce89ff0966 0x20ec35180a50b5e 0x33613b87a8814b) (w 0x5ac066415583fe 0xaa085c10b0012 0x2411285a51036 0x222c16585810d46)) (q (w 0x29444f88790216 0x554004410b914e 0xbc4185410b8216 0x213c50789fc82ab) (w 0x8962b082bc843f 0x22320edc1db03d9 0x16cc2fa425189a2 0x12d4251801c84ab))) (q (q (w 0x108c1d4822484e7 0xc442314225889e 0x41214ec6311556 0x24341658c31080e) (w 0xa9e0158583020b 0x62c4c786930375 0x218c0ec8298857b 0x8e07b80fb0046)) (q (w 0x23a07dc3cf005a 0x18ec27585cf062e 0xa663518304811f 0x1d6a170c4170cf1) (w 0xe1c3b9844f054e 0xe1c3b9811b0eae 0xb96224811a854f 0xe1c3b982a70ece)))) (q (q (q (w 0xba63148658854f 0x2fc2178c6a117a5 0xb943b942f98c76 0x1dbc00a886d017e) (w 0x1d44044876c85cb 0x19cc159c7710566 0x1a7415942fd8ede 0xbf400a876f054e)) (q (w 0x1ddc226811a854f 0xdb4172824d054e 0x541b383610ede 0xd9c1b0836d10b6) (w 0x5a4020411b802a 0xa9e227830a8083 0xe32159cadf03d9 0x1a840b742e58c52))) (q (q (w 0xbf6319836882df 0x7b211cc5950471 0x165c487407380e6 0xc16227853485ff) (w 0xe2a119c2010465 0x4cc0f6430b8862 0xae60b482b88267 0xb0a0d0c3010341)) (q (w 0x46c00442c3991e 0xc0623e8a408237 0x6e004801b0235 0x20fc41b817b1071) (w 0x36c5b280268237 0x25fc0c680c504fe 0xb2c22c87eb0d5a 0x1ab2013c7cd0912))))) (q (q (q (q (w 0x3162448459048e 0x92430186630a75 0x6dc0f186ea81b7 0x1024302418d8376) (w 0x9fe0c5885f080a 0x1a741e187cb11bd 0x169433b88dd14de 0x11e4243827511ba)) (q (w 0xdc413c8a471036 0x62c16588b5000e 0x13ac08443158b0a 0xc6e34e89488213) (w 0x8400e80170035 0x2f402a80b88043 0xe601c819680ab 0x69c0ee811f0035))) (q (q (w 0x2fc43b40b9834a 0xcae1fa8b82817b 0xcde13c894f0269 0x1894310832d0875) (w 0x3fc31980d30622 0x47e08f823e865b 0x65a11fc6f30831 0x163c4b341cb8396)) (q (w 0xfdc2b142dd85ba 0xd062c1898e8673 0x79445b83891079 0x31240384347916a) (w 0x279c34289071632 0xba2038c63f0a4a 0x9dc0b842e98a52 0x794278812d149a)))) (q (q (q (w 0x9dc18d87aa82e3 0x20f441181711812 0x5c645b81e504be 0x79619080f90905) (w 0x79422780f911fd 0x3e62a783ff09e2 0x62c06b848b0c09 0x281c07c884083cb)) (q (w 0x3e612f864d09e2 0x20e40f2831b0f3d 0x3e452b81e70012 0x19cc12f883f0056) (w 0xc8424140f98036 0x13c41fe86fb01fe 0x7943fd432184be 0x20fc41c834d8f3e))) (q (q (w 0xc8400b831b03ce 0xc6c1a6401784be 0x20fc0f388390012 0x1734096801d0643) (w 0x9cc47d434d84be 0x1e7c095867684e7 0x1694139883903ca 0x2104015818b0f8e)) (q (w 0x19cc12f883f069a 0x12bc24f80208257 0x9ce5a9855083cb 0x42169c2d31099) (w 0x113417e82f10a4e 0xbc429382ce8023 0xd0a167c44d05fa 0xd6c00d42f187aa))))))) (q (q (q (q (q (q (w 0x114c0a142fd8f2e 0xd0e2c488688287 0x1a2c055c1ef0155 0x9542c841ef8b9a) (w 0x9561ea85d30bee 0xd3624e84e90a39 0xd461ef85b90be9 0x20e21b0c08b0169)) (q (w 0x102c0f943638b92 0x322446a41f381a2 0xda618d87a486cf 0x6021b6c45f101d) (w 0x1a740b841818786 0x7241504371916e 0xa8608581168393 0x97c2db81e50ced))) (q (q (w 0x98c43743798d42 0xde42ea802103ba 0x15d423f825f0532 0xdfe258802086f3) (w 0x19cc095801701f1 0x5e33e8849154a 0x8427884a704e5 0x3e634e825f0636)) (q (w 0x652095c25f03c9 0x30c631872f0ed6 0x656292859f1526 0x227c13c8673022d) (w 0x7b4228811684e7 0x40c010431b84f2 0x112c00a84b10942 0x40e27686a11702)))) (q (q (q (w 0x1840f5837d14dd 0x2122030c8510f8e 0x7ae41b883f018a 0x15521bec2e5035d) (w 0x4b452b43858d3a 0x2124552825f0642 0x82190c5cd0cfa 0x7bc2a9838787be)) (q (w 0x1a842768a070c36 0x32dc15841ef84c2 0xe360b48b1a8717 0x20419681a70141) (w 0x20dc3c0808d089e 0x9c437c41a78f3e 0xcb600381d10d56 0xe4e294858b0801))) (q (q (w 0x1cca1b5c73f06d5 0x6fe52881bf164e 0xe663d280f9110d 0x31c2088c1905ad) (w 0x3d40be800307e2 0x1c0a3804f17ba 0xb5a027c7210da6 0x8d42088c19090e)) (q (w 0xc06883f103a2 0x2a1c14e88cc8007 0x1340a584c5018f 0x256a026c6b112f2) (w 0xa60c480d90052 0x6fc148804f0099 0x1360f6812f000e 0xa742e5855f1199))))) (q (q (q (q (w 0x52c26284d5150e 0x6e4023804b008a 0x19f41cc844f009a 0x1bfc3b58291002a) (w 0x1b6413b8a51023a 0x6fc00180290d62 0xa4c14b86fd02ba 0x4bc6598721000e)) (q (w 0xaf2022c02b03da 0x6fc022831b032a 0x1c33e837102ba 0x1bbc14982970dfa) (w 0xac0f6812f1966 0x13400081a2808b 0x1bbc0f6812f0dfa 0x70c48f87e68097))) (q (q (w 0xe54208802107d6 0x1fc416b8183048e 0x57c2848bdd0366 0x161c0778147008e) (w 0x4227802b0b06 0x1fc41ce814b01ea 0x31c26285090a16 0xe6408e844f0096)) (q (w 0x57413b800314a2 0x1bfc0038291002a 0x1b6465987210da6 0x4bc14982970dfa) (w 0xac2c3857d03da 0x22dc0bb88ae8003 0x11c0008272808f 0xa44022857d0b06)))) (q (q (q (w 0x45a000c02b03da 0x40044045815a 0x413a80088003 0x7b400b883a8003) (w 0x5c44248177002f 0x1eb2023c67d154a 0x4023404b81f2 0x600088170522)) (q (w 0xc041d2404d84f2 0x1bf453386a51856 0x271c097815d04fa 0x13e2448293052e) (w 0x2056c3b10041 0x1360268823009e 0xfbc0c080990181 0x8340918415029e))) (q (q (w 0x80c0da8189048e 0x74414182710392 0xa0c0e4404f8912 0x13c4c782710406) (w 0x20fc5c28836809f 0x161c2c18841018f 0x19f402780ef8afa 0x205c211812f0056)) (q (w 0xaca000c001009a 0x20ec26888ed027e 0x13441e804d0002 0x1224098820c8003) (w 0x8340a78414809b 0x1874240404f8912 0x1a8431984ed0d2a 0xa8400080f58522)))))) (q (q (q (q (q (w 0x4c61c48001005a 0x7041c1858d0155 0x2ae1f286a10b9a 0x4c401680f51075) (w 0x194c05640018002 0x1f9c4fe860b0c36 0x18cc27681ef0d2a 0xd54350802b002a)) (q (w 0x2ac43c40ad8ae6 0x15f42c380ad02da 0x20ea055c02b002a 0x2ef41b840ad8216) (w 0x42e000838901eb 0x1572023c047102d 0x17f430080f10b8e 0x6e4123840f082a))) (q (q (w 0x9c44bc8341036a 0x205c24481d10052 0x20cc006812f0056 0x9642d283dc81e3) (w 0xac0f586650b12 0x2aac40b84890cb6 0x2aec15f860b0c7a 0x20f407888410b9a)) (q (w 0x13a078c10b008e 0x6e41238415065e 0x9c44bc8341036a 0x13e24481d10052) (w 0x96435981990131 0xdac0c081eb0ab2 0x21040d38325018a 0x5440ad83c1009e)))) (q (q (q (w 0xa140e885090a0a 0x20f44198489102e 0x196c006812f0056 0xdcc262810b008e) (w 0x3c427884f30042 0x1c0278840808f 0x407a404f8056 0x205c190801681e3)) (q (w 0x5c400bc8490ce6 0x3c633e80f1154a 0x20fc0c185b303ed 0xd040da808b045a) (w 0x9c40ad89790f02 0x2104027850d0052 0x1e7c24481d114ce 0x1072014c02b050a))) (q (q (w 0x6640da8099048e 0x20dc0f5818104b2 0xa9407f80290f82 0x196c006812f002a) (w 0x302014c02b0912 0xa4004404f80d6 0x16e456387808053 0x1a3c34682a502b6)) (q (w 0xf0427884f30042 0x131400a85050a12 0xe2441e84890052 0x2272014c04701e2) (w 0x4014883b177a 0x5c41d4029801a 0x20f440b8283001a 0x1e4a014c0290216))))) (q (q (q (q (w 0x541bc81590a66 0xa8401580290002 0x61c48029001a 0x4ac5038b81059d) (w 0x11e27686a10c9a 0xbc416840f19092 0x11c27686a1089a 0x20ec40b80f1050a)) (q (w 0xa4000800d008f 0x2e141be88868003 0x2aac30683848053 0x54014884f1186) (w 0x3d601585830b0e 0x20fa077c0ef0055 0xac2c1883d075e 0x131c077883b07da))) (q (q (w 0x42e000810b01df 0x13b42258c1505f9 0x5b43f389fd0263 0x42c000802b0afa) (w 0x21e41f28718828f 0x540a385cd03de 0x1a8401585870ae6 0x42c000802d0156)) (q (w 0x2a1c12581ae8003 0x6fc1c540ab82ba 0x1c006812f0217 0xc1463441478056) (w 0x221c2c783e701fe 0x1e4c0ae81470297 0x9dc15480ab0f6a 0x4113801506e2)))) (q (q (q (w 0x57408540ab8056 0x52c3c9410b800e 0xa4408586730f6a 0x9e41b880ab04ee) (w 0x89c006812f002a 0x532055c02b0002 0x220a5c4d51562 0xf0c2ac40ab8156)) (q (w 0xabc352850d0796 0x9b437e86ff0e86 0xdc20a6ca670912 0x1a40db4017802e) (w 0x91c0be884112f2 0x1c043ac804d01b2 0x74400386f90d5e 0xac138800103c6))) (q (q (w 0x171c0db404d8912 0x48c5ad840d048e 0x156c63f80a90c02 0x8040fd848903a2) (w 0x4bc000804d1082 0x205c026c02b001a 0x20f405580170a5a 0x12c46140698156)) (q (w 0x52c46487328097 0xc36c8a51023a 0x9dc0ae8003828e 0x30c13482a9000e) (w 0xac10d8c630e4e 0x12c006812f0002 0xdc4004801504ee 0x5741e5406980d2)))))))) (q (q (q (q (q (q (w 0x1f340138ae10e86 0x299c0a6826d04f2 0x89c006812f0912 0x208a013c2210436) (w 0x1a401380a984f2 0x181a034c0010056 0x90c420852504fe 0x62c51c86050cbe)) (q (w 0x205c244802b009a 0x1360348017107a 0x242df82af0329 0x19f408b867302e6) (w 0xac006883b0002 0x20ec450889d0712 0x136006812f009a 0x2332034c69d182d))) (q (q (w 0x1e341f38069029a 0x231c113821b0442 0x1f9c4fe84c7115e 0x1342b9857d0b06) (w 0x13600082190056 0xa400482a90215 0x34097804d0002 0x18a41c240298056)) (q (w 0x54014811700d3 0x4143c54029809a 0x27542fa836907c6 0x97c09680210b6a) (w 0x410c802b0d3a 0x1c00140ab8b9a 0x318c13482af0552 0x2ac46180c30e4a)))) (q (q (q (w 0xa4026822704ee 0xac10d800d025e 0x21e2001c0090002 0x8bc0828add03d2) (w 0x227c152869d0166 0x11408b80090f0e 0x5411380290006 0x153c00082190056)) (q (w 0xe006804d0b9a 0x5e00680171075 0xe00b800306e1 0x182c32986d10041) (w 0x841e0802e802f 0xa626284f10a0a 0x5c01085b30d79 0xc1c55d86531336))) (q (q (w 0x162409e8029002a 0x86402685cd0912 0x132c02740178002 0xf0428283350662) (w 0x31c2d985f30302 0x540e88017054a 0x4bc24485cd0432 0x400180271076)) (q (w 0x1624296800d0056 0x2402688bb05e6 0x3140648836802f 0x9c41d804d107e) (w 0x3401580010006 0xac0138817002e 0xa00bc0030002 0xe00b883d0152))))) (q (q (q (q (w 0x3d408b8069113d 0x7b40158583002a 0x3bc1c48003009a 0x6bc00840038006) (w 0x20d4250837e8023 0x86412a80110256 0xc0b780010d42 0x460018131002a)) (q (w 0x5400882770095 0x11fc22b40118012 0x5400885cd03de 0x29408b40118006) (w 0xc0168011113e 0x40c2df88868023 0x9dc1bc87b5119a 0x4401580150012))) (q (q (w 0x23c01040118006 0x23dc30d82a506a2 0x17341308a070d2e 0x86400a84ed0022) (w 0xa8400080030d42 0x20ea000c003005a 0x4001802d01e2 0xb4023800904f2)) (q (w 0xe2444c40018006 0x3e436780088007 0xe0008003002a 0x2f741c582891519) (w 0x5745b081d70b46 0x28ec12885c10522 0x224c34e800912ea 0x44458891111a)))) (q (q (q (w 0x4631a802b0006 0x4400bc2791131 0xdb2008c0090002 0x62c16680610486) (w 0xa240d7888f0a4a 0xac284850b08f2 0x57400088990d3a 0x109c5b54027898a)) (q (w 0x168c2db878516c2 0xa44151868f054a 0x22014c69d002a 0x9e40008891004e) (w 0x4446888b0022 0x1e9a001c0090006 0xa4445827701f2 0x1a74004817712ea))) (q (q (w 0x5c2e68631002a 0xac44680030023 0x27a001c0090002 0x6bc447818b12a2) (w 0x444c84fb01d6 0x18d401580030d42 0x24000889104f2 0xc0c0758676804f)) (q (w 0x5c31a86a109f6 0x400a8003004e 0x4400440038012 0xac001857d1122) (w 0xd0c01040118002 0x5e2e686a104c2 0xc3400b80111119 0x224443b888f1176)))))) (q (q (q (w 0xc2be85870b06 0x441c80010056 0x8a2001c4f70003 0x1ccc57082b1052e) (w 0xc041368b2706ba 0x39c1c640118b76 0x9e074801a802f 0xa613c8b050f3d)) (q (w 0x2122017c0170041 0x13cc278802103ce 0x1ed2022c0010006 0x142423c802f04ee) (w 0x2bd43c9804502ba 0x13c401081e7098a 0xbe000800309e6 0x4401480170f01))) (q (q (w 0x142423c850b0792 0x79c0158367098a 0xc27984f10042 0x5e01780070002) (w 0x23425b80e70271 0x55c0ae87810f3e 0x13140a8802115ea 0xc27984f1002e)) (w 0x1eaa00bc0090002 0x9e413b88b7178e 0x5c0008009107a 0xbc00309da))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,140202632470649),(2,15089819494550180372486),(3,67),(4,52),(5,563017030140936269),(6,66527433515093),(7,9445746396616023679136),(8,309517049934562005758607958048),(10,163),(11,140202161938505),(13,9798992004),(14,119860593524871),(15,123709488275657),(16,14631420108),(17,8301764499330919202844),(19,117107988775046),(21,40),(22,123703179010133),(25,8302034753247283617937),(26,564563529583925776382690467982),(28,11544076429),(29,116561655931021),(30,990900230655549573),(32,972863841242325125),(40,21104029996760115457125443911306281032),(42,7674638256168252833927),(43,8191327264454791561351),(46,13825794191),(49,68010268680586249578455185),(50,609136323133350497794323972231),(56,172884213733463819398723349341585698930732),(57,544985588530061384),(59,7969925795479465107591),(62,1144053407936053374),(66,468425493705203782),(67,8117526747124300128389),(68,572015433302425665),(72,47834460495901),(73,8275485593014081778220100504617026),(74,1144053409075953751),(75,9445881507353825239200),(76,4464440855001540378631),(77,9371648620262064889941),(78,9335079439119793856599),(80,62871743399174749788635270),(83,69827377356839),(86,139103322161238),(87,68010047270111171421732997),(88,57181383196717),(90,7637744768020833730696),(92,69821812514896399675121796),(93,67405252188283597323616392),(94,9334953287748799856712),(95,139102516093015),(96,262470492295739760873408970758),(97,1819512527936462894),(102,963856087936147509),(103,1139534415145468024),(105,127008023134409),(106,69826371108911),(109,37782769240639186508480532),(110,8523409190180960895040),(113,9003024536647970824339),(121,1787980734951661572),(124,1148557007630123165),(125,8301764499330919505948),(128,972895726811005060),(131,8052379083746471807875246555832326),(132,1013432526134935672),(133,262472607915901564077811867689),(138,1139536064412590180),(139,138552828133500),(141,54981219123264),(143,7748474770410060284051),(144,1139544861982810269),(151,876630),(153,572010484829167648),(158,127008962699471),(160,572025876313808919),(161,1153045214430666897),(162,1139548160047980764),(164,1099008066954502308),(167,4021840607618468773892),(169,4381527881580363881775361295818793),(170,294039692322463433646375140678487245906052),(172,35738288988177),(176,6378295560269254885115999378086036411438195153046683466956821),(178,13503588686185123004494),(179,1008892638194090080),(182,8486515701484524347494),(186,123705863176220),(188,69825498677277),(189,15369674953),(191,119989687954832939647385604),(195,348491185349625869929731716518047055528070),(198,262474722761255071392771211272),(199,802216581217963559589350285382),(200,4464566976134219358215),(201,1013431426018943123),(203,11544076420),(205,1182081069604059418390190195560087866774667280),(208,572025879065714767),(212,9408965508355497230498),(214,9371959417022582866041),(215,140204712960220),(216,4686036002956273950786),(223,122407650382620728362549280),(224,1153061709118496958),(225,125907840344228),(226,168797668231356120405593561662920270807068),(227,1013427024684040328),(229,76775349870719781553086596),(230,1139537163924217958),(232,50583239565331),(233,572025879267123285),(235,4058752127208505663561),(236,123709353918621),(237,53332153114692),(238,102266259734690),(240,123705862881296),(242,139103322218702),(243,140204712829133),(246,8322211925),(248,65289632116567778966773893),(249,8295763047532366175352370523185173),(250,8744747577974843482260),(254,15053115179580162408514),(255,139103322054813),(258,571992889958408224),(260,2576175536713807494413287340712002),(261,572010484829118496),(263,123709421158464),(264,6571800324508520073554724399644681),(265,122106193731489567057715232),(266,1144052860663316666),(267,85769960562741),(270,141304223744096),(271,64987142393719795766599721),(274,8523364146483743998084),(277,1026879545892315177),(281,572014334193311791),(283,140204712886485),(284,4021840609816753848364),(287,606657118139867958031944941700),(288,1013431426018943109),(290,141304223498304),(294,9335034403677772824780),(295,4464607518428148318249),(299,53332153114644),(300,140203236565158),(301,1134990129024237692),(302,633901772974213054943921963128),(306,860284847150874779),(309,123708816728197),(317,572013783363952705),(323,3837359656632179826705),(325,2515281262251981731506388558430236),(327,1044962122311327879),(330,9445881522749001294014),(332,16980385997),(339,968387732828618887),(341,1099008066954502340),(342,1134987380178100348),(345,436900846740611104),(346,68010194893611054184792209),(347,85768417050657),(348,534853873785721177942084698257),(349,117112150016204),(352,950348591616016516),(353,7896066745642905247808),(356,3837251565841264443409),(358,633901772789241148365995319316),(361,9445872502353862107301),(362,1044962122311213191),(364,9408979022452981727423),(365,9002997515050206601364),(366,1031443075682607240),(367,4949474988141426546028659145416852),(368,76473561164708686467727524),(370,9335092958719869878472),(371,1031444175731146949),(372,1139537714687320260),(374,954875284611965060),(375,1026932878649892996),(378,8302034749398053027997),(380,968371787560828991),(383,33551455035463848864268334),(386,64987179291709346206105745),(388,12027736550504854511622),(389,5192923323600253524790751226568840),(394,554633409101063951024241680425),(396,139653010940109),(399,74357940935342691024519315),(401,9076653866060902113415),(403,1139548160517644493),(404,69827377619015),(405,7969952819826344042629),(406,2535563671553217339956758638018564),(411,66496713050079464272953397),(412,609136020532996767301737037958),(413,116004651442196),(414,139102583947328),(415,69823657410009289765077124),(418,139102583947384),(419,15034138720),(421,120956816334981),(422,77380661308244186030014624),(425,9335025395928023670917),(427,563009333156831302),(428,8043748802220925706402),(429,1031448024156020871),(432,62568405198181712555810952),(433,963886876610854976),(434,17614238560735380151424584671998345233),(435,16912310325),(437,31435465893736024822325253),(439,986374640124461203),(442,69219305198682468769243342),(443,122608030015634),(445,972894631259349149),(448,76473561164703735578198178),(451,123709689569486),(454,990904628500660369),(455,7969898751339095310469),(457,1139537714687353033),(459,20771337609746077662833545067477958688),(461,1040453574143320214),(464,4686036001855420047430),(468,127008023060627),(478,1144000075715321909),(479,572025878663061551),(486,8523620411),(488,7859236301295347466385),(524,990910679573102740),(526,32039928803546089866297350),(530,4685968447862754230310),(531,102266460979345),(533,4686036001855554265096),(537,4464566976134219612168),(539,1153045214430683343),(541,999917878962077846),(542,923326994590113926),(544,1013428127551529110),(556,3837377681477190885412),(566,4095636594410358423596),(568,4990042280206309504225031604060308),(569,628947897159993720095716720790),(571,1108012517094449353),(588,139104663568484),(589,9445872500154771898583),(607,66498188870676753547427984),(624,10469965877),(635,14899929301),(643,1139534415615606848),(649,9408879935014238273736),(659,1148541614803321039),(661,15436906723),(663,69825498677313),(664,463926291520200745),(678,139103724937380),(684,8275532635339926829490472726577196),(694,7674624745370176069774),(695,32039670540121858879045636),(700,127008694264015),(716,9261238420729274294334),(717,118207835963539),(721,436884902143926289),(726,1639378441399271468),(735,3800484189480675614761),(749,9445746394417000456352),(751,76473118420327971163889865),(755,1144031959606591520),(760,9076811514592278274198),(770,414377898519330836),(780,572024229798355023),(783,2576168107864424556545530107797548),(814,8560248631284561657991),(822,51133398310982),(829,544758907139085354416674603140),(843,1153061708313116862),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(859,1139529467276009619),(860,1153061709319733461),(863,1139532216055480440),(866,1040450275608535175),(877,1008892084880941109),(892,1783483730447679532),(894,1819512527466643500),(895,1842030525603495980),(898,3350833),(907,3350845),(912,3252549),(921,14942340130748496445506),(923,14610298737421724516418),(937,1103499020117516429),(952,1143994578694602878),(1001,3984965149811403989012),(1011,1035953266741813289),(1016,123314344747336099095494722),(1023,10134519872),(1050,138548934615093),(1063,1026930674324283433),(1075,10134519928),(1117,140203236565190),(1137,463922444504809545),(1140,76473782525628768177365045),(1141,69827377741886),(1146,9335097462319832735908),(1153,1067469668241670228),(1156,119305065365576),(1163,119303454769224),(1166,119302649348160),(1169,7933005284632488460420),(1170,1139528917520589001),(1179,139104663568468),(1181,262470492037476332793191841836),(1186,140754468700371),(1189,1071984270166769830),(1191,88521222914112),(1195,69825498669118),(1197,382843355278901268),(1202,936835043887792261),(1204,572010484829143110),(1207,69823350833184),(1208,69825498456112),(1212,2150190453584585897409895756611588),(1216,1139534415213011140),(1218,463926292795432998),(1223,3837377660034230853670),(1225,954875284611965093),(1228,3726683695789549985833),(1229,1148555905367113890),(1239,108307600261140),(1240,69825297104947),(1247,7674566190327676371077),(1248,1139529467276443805),(1251,53332488675393),(1253,85770296098869),(1263,118761685827731),(1265,1013431426018943040),(1267,314470321470415540720478142508),(1268,3837386689776091471910),(1270,77380587521266241387438240),(1273,9445746394417134690464),(1275,1139534415213011092),(1278,1035937873579024425),(1282,572013783632502857),(1285,9445872500154570481824),(1290,141302344679488),(1293,69827377684545),(1314,1139532208202579996),(1317,572010485097603104),(1320,53332421550112),(1328,125357748953229),(1330,69827176046639),(1333,91883048187080092137390096),(1369,108312969494662),(1373,1148555359436914878),(1375,628933389016735290321900470288),(1376,140204713083100),(1380,32040297616812779986280454),(1387,54432000286740),(1398,972895731106521223),(1402,53332622778385),(1406,121502545199136),(1408,563009883315355680),(1413,116558702747783),(1416,123709958054086),(1418,999917878962102407),(1421,8117490718327281189009),(1426,1067478469435760772),(1427,53331616145440),(1446,4990042282926429514369593045598345),(1453,563017029335531597),(1454,53332488675408),(1456,53332153073729),(1459,9076770979996407218326),(1466,139652338819167),(1469,8449631216137508806790),(1486,139103590686940),(1488,572025879535558743),(1491,968378385436033174),(1494,70126220946839223790018693),(1498,8117540257923182280837),(1499,9076770979996205965462),(1507,139102651064477),(1508,70125667499474967975755911),(1515,1013428677844263047),(1517,1022438075987951764),(1518,53332622811168),(1526,1144037465621504206),(1533,9076798003793396162710),(1534,69823350833169),(1545,563003286044024861),(1546,122060287959187),(1551,7933005263191206428817),(1559,120960574890117),(1560,3726625148993387438100),(1566,122604070346814),(1577,69827377856604),(1599,554003234286264358),(1603,53332622876701),(1613,1139534415547629632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa65e3837b110d 0x2122017c1e7110d 0xa40178925106a 0xc27984f10042) (w 0xa60008449002e 0xa400b8279106d 0xbe13c89ca802f 0x84224801706f6)) (q (w 0x400184f309e2 0x57415b40038052 0xe0018008802f 0x226a014c3bd1095) (w 0x3943b840458136 0xc40a404781be 0x13609780888097 0x12c027c0070846))) (q (q (w 0xbe44d8404b8ff6 0xa5c06140618462 0x4bc085815d037e 0x12c003884b0846) (w 0xe417040698006 0x4e430d803b05be 0x4e201cc6290cf2 0xaac147803b087a)) (q (w 0x16d431485290b12 0x62c22c403b802a 0x1c0448068811f 0xaaa04dc423025e) (w 0x16bc314803b1326 0x65a01dc2e50a9a 0xa341a582e103be 0xa3204fc6290252)))) (q (q (q (w 0xb144ad80a5830a 0x1fc438b81f3013e 0x27e24484790252 0x170c17b85fb049d) (w 0x16bc04f40a98c32 0x279c06a893a813f 0x1e0404f88488157 0x6da04fc489107e)) (q (w 0x6ea059c06b033e 0x140f1895b065e 0x2ac0c2809f0166 0x16fc26b83cd15ea) (w 0x1c3f8848708f6 0x2a404d8423025e 0x2ca04fc04b00d2 0x1cdc0558107030a))) (q (q (w 0x255c09d846a818b 0xf1c06283ef0c8a 0x135c1e685050a12 0x12c00380a9013e) (w 0x27e0348423025e 0x29aa052c0a50491 0xa1c0db81b9030a 0x14035833300a6)) (q (w 0x17fc32380a50816 0x1c143b484d702ca 0x4bc3f887330e2e 0x11ec24481290846) (w 0xec4204053890e 0x2c40b040a59092 0x11ec24482cb1862 0x296052883e8163))))) (q (q (q (q (w 0xf0c28581510162 0x1c244805309a6 0x1a4211812f0096 0x1a2029c09f0136) (w 0x54405240b189ae 0x23c05882090a12 0x1c04d809f00a6 0x1a4211812f0096)) (q (w 0x14e00380888097 0x20dc034c0031112 0x12e211812f0096 0x114245804d0f3d) (w 0x12c21180070006 0x1360978052808b 0xc025804f0051 0x23c0bc879e811f))) (q (q (w 0xc0258029008a 0x135c0de80aa8053 0x134c2e18688808b 0x23e3128ba68097) (w 0x9a402580451275 0x121c23d829b04ea 0x12e00a80f8808b 0x225c46e8bc7042d)) (q (w 0x13fc18a409b84f2 0x89c4b8409f910a 0xbb41c68791014b 0x16bc15588df007e) (w 0x230424c854d035e 0x32c20188dd013e 0x16342ef80d2807f 0xac23c803f013f)))) (q (q (q (w 0x122c3d9827911ba 0xb144ad403f8136 0x15342d782ab0306 0x221461888c10932) (w 0x26c13c88dd0056 0x237423c809f007e 0x307a01fc8cb04f2 0x3e446f409f82d2)) (q (w 0x237443588d1008a 0x26c24587b304f2 0x24ea01fc015007e 0xf8401040458502) (w 0xf7c084409b87ae 0x2c6351825d0a36 0x2c4062c27911b9 0xfc45a844d02d6))) (q (q (w 0x2ea01fc21708f2 0x13ac1ba40bb8776 0xfc42340c789ce 0x12dc2528020807f) (w 0x9c414186f88193 0x11042f8802081ab 0x540ee40e98896 0x3be00a899a81d7)) (q (w 0xd62078c0150581 0x5419f40f5802a 0x40e00a838081f3 0x992082c0150351) (w 0x542134107802a 0x42e00a83048213 0x10f208ec0150571 0x544914123802a)))))) (q (q (q (q (q (w 0x3ee00a80fa8257 0x2e2011c0150045 0x9dc4234015802a 0x70c03f81ca8173) (w 0x11da096c58f05ba 0x3fc06984730c42 0x34e1888637089e 0x4c623883ff0239)) (q (w 0x211c46f803f0a5d 0x9e402588dc807f 0x22d401f884709c2 0x12e2268bd6807f) (w 0x211c06284b30161 0x138401f816b089a 0x67411981b8807f 0x41607781048163))) (q (q (w 0x13ac06384a90041 0x42c21f40c789ee 0x51e25c8ac08277 0x15fc4f4414b926e) (w 0x9e0708026829b 0xfec15d806501e1 0x274177841f17b6 0x22c0cb80150a9a)) (q (w 0xd2c09a813910ce 0x2943c8816907a2 0x24dc01588df0c72 0x39c25c88a703da) (w 0x211c13c88dd068a 0x19605c87b3007e 0x2214032827b1195 0xfc45388df108e)))) (q (q (q (w 0x17ac2f4865c80cb 0x3c44a288e9061e 0xd4c1bd861d0576 0x242425c89c10d6e) (w 0x4cc46e87b3112e 0x229c0ae827904ee 0xc9446f8847007e 0x174c35f406580ca)) (q (w 0x1a7432682370d22 0x2962688c12813b 0x18d414a86bf0d71 0x2bf416c40b98d3a) (w 0x237449b80b9013a 0x18d40488897014a 0x211c032816309a2 0x52a048c03f114e))) (q (q (w 0x211c03280c50806 0xaca032c0910f66 0x229c032889709a2 0x196423815d007e) (w 0x24605083b7137d 0x8c071811d0835 0xeec01a803d0c5a 0x100c0b5812906be)) (q (w 0x39c0ec845300c6 0x5ac06780c48047 0x22d4270803f108e 0x5ec461403580ca) (w 0xfe0e28508807b 0x226a01ec03d110d 0x2332032c0350052 0x2fc3d4409d839a))))) (q (q (q (q (w 0x27dc41c40a58f6a 0x2fc47040b99076 0x502062c423035a 0xa445540cf827e) (w 0xd4000889b1172 0x238400188a881c3 0x299405381b881e3 0xc41d40a78c7e)) (q (w 0x1d4c20d411d9096 0x4ce1fb84450832 0xb4a0a0c17f0ab9 0x16bc31482ab03ca) (w 0x52e351813d0a9a 0x11b419480cf085d 0x133c5d08271072e 0x1bf2067c007077e))) (q (q (w 0x24ea0a8c3bf04e2 0x66c138806f0162 0x2c601a85870742 0x544058827100e1) (w 0x28140d083a10e66 0xbec01a8587001a 0x63c1ab809280e3 0xbec01a800d0472)) (q (w 0x2d72049c6ff0e4e 0x1c04983c7091a 0x1c2049c0350b0e 0x7b443b40718506) (w 0x403e40b190f2 0x67414f842480fb 0x21e20a8c57d0b8a 0x31fc34140bd817a)))) (q (q (q (w 0x22220abc5c5033a 0x1ea20afc8790006 0x21020b0c7b70006 0x3762be858301ba) (w 0x2b61a380ad1151 0x51a0b1ca610271 0x7fc3d341478c56 0xe1c2904165911a)) (q (w 0x5d4522816f93e6 0x5c641e844d0936 0x5be10e849b02dd 0x189a0b9c6db1079) (w 0x4aa0bbc52b0c5e 0x2fb423a8c2f0b36 0x9c0bcc4f709f2 0x2d9c01a800315da))) (q (q (w 0xb6a0bec3f7176e 0x5f20bfc0e7047e 0x1120bec0ff0c76 0x5fc00b879f17ba) (w 0x13e45f683cd08b6 0x2a426280070632 0xce4420801302ae 0xac211812f0006)) (q (w 0x3fc1fb8bb7006a 0x20dc27b84c50c76 0x212200bc04f02fa 0x1e0431580411396) (w 0x2fb457a867b0836 0x9c41b84c50632 0x13c0be80170d8a 0xc1fb84f7176e))))))) (q (q (q (q (q (q (w 0x5e01a80ff0c76 0xc6423983ad02a9 0x1840028248808b 0x6140da8199033e) (w 0x34c42080ab0446 0x14245ee83c50fe2 0x1c0ad8a4b0a16 0x108c09780ff0006)) (q (w 0xd401583cd09ae 0x4044d78076800b 0x32c06f847307d6 0x27c085813b0082) (w 0x321c3cf80050f02 0x3fc31d800309ae 0xd400b804f1072 0xa40448838800b))) (q (q (w 0x4bc0038017000a 0xa9a002c0350846 0x11cc1f5888d135e 0x4ec06580e702ce) (w 0x5643c4809f0216 0x18ec001829b02e6 0x20f401a802b01fe 0xc5c0104017800a)) (q (w 0x40418c89df06de 0x464098807501f2 0x10431d80350006 0x72020c16901fe) (w 0x11e425d841d072a 0x16642d781210cf2 0x22dc61888ad0c52 0x2234015804304f2)))) (q (q (q (w 0x10406580e702ce 0xa6c0b981590f12 0xac211812f01fe 0x1400b887b107a) (w 0x5e4008815e800b 0x2d9c4e08bb701e2 0x18ec015800707ee 0x108c0ae812f01fe)) (q (w 0x4601a80031172 0x1c2858bdd06c9 0xdcc07a401782ba 0x135421d8bfb0e66) (w 0x30c5288017098a 0xac414b829304ea 0x226c04f8795044e 0xac003801100ca))) (q (q (w 0x57409780ff0c76 0xd400188b90846 0x5e13b81608023 0x4601a84230022) (w 0x4ac03c80451629 0x39c06f80e500ca 0x22e407f863b008e 0x5c00880350006)) (q (w 0x1408e80350846 0x382002c0350846 0x20e4211812f00a6 0x14224844f0052) (w 0x6ac0a04011806a 0x18140e88ad70312 0x16bc457803908f2 0x9e437c88b70076))))) (q (q (q (q (w 0x4bc003820512de 0xa6c0ac878902d2 0x9d4134842301c2 0xac4468c31115a) (w 0x5a42d780388053 0x20f414d81590f12 0x223461888ad116e 0x81c04c40398056)) (q (w 0xe542b786851276 0x8416385fd07de 0x129c20a840f06d6 0x22dc01c84790976) (w 0x22340038279055e 0x20f413a82690536 0x4bc01480350056 0x384008883d122e))) (q (q (w 0x108c0028449089e 0x64401d88ac8053 0x1ac05981b7115e 0x9e43588247116e) (w 0x5a409780070426 0x38414d81590f12 0x34401a802b0846 0x103201cc88d01b2)) (q (w 0x17f418480c1010a 0x1a1427284dd03fa 0x1acc10387310d12 0x6ec4bc806b1592) (w 0x9a41578247036a 0xac097800704ea 0xe406c80d10536 0x20f422780e10052)))) (q (q (q (w 0x444468423122e 0x1eac08880050892 0x14008883d04ee 0x12b40998138800b) (w 0x82008c16b003e 0x5ac22682b5071a 0xe443078102803f 0x7421f81cf03aa)) (q (w 0x12c02b805b06ee 0x4d400f80830032 0xa62598bb50272 0xe610a812d02ed) (w 0x8f41ff811f03fe 0x1e41c781010752 0x4642f8800301d2 0x4401a816b089a))) (q (q (w 0xee002863b01fe 0xab400f85790325 0xa6c0ac87930262 0x46431d85f10056) (w 0x9e40b5844d01fe 0x46431d85f10052 0xec0b5844d01fe 0x12cc0b74029800a)) (q (w 0x113427f827901e2 0x1401a842302d6 0x1a8c50540298052 0x49c11d8ba68077) (w 0x4dc02e822d020e 0x26c04680b700aa 0xac14d81590f26 0x17c400e84b102d6)))))) (q (q (q (q (q (w 0x12c22680fd0c76 0x17c4087801d0076 0x5ac22682790c76 0x6c07e80050096) (w 0xee01480df01ca 0x108c01d827901e1 0x74258816f006a 0x13fc01d863b0be2)) (q (w 0x14025816b089a 0x37c072801b01fa 0xee41a80298052 0x65c2b3856511e9) (w 0x840e782530f5a 0x2d3409282630866 0xffc2cd82f309d6 0x6c4ef8c15047a))) (q (q (w 0x19c03d80750f4a 0x27dc08c8c1f0f4e 0x3fc31d85f1006a 0xa640744041889a) (w 0x31c59283268087 0x12c585801d1302 0x3fc31d85f10026 0x2dec3134013889a)) (q (w 0x305411e83ff09d6 0x2c42022c63b13be 0x26fc05080910776 0x18a402280ed006e) (w 0x9c3d38c310f5a 0x166402187a50026 0x3fc31d85f10136 0x1de402080cb089a)))) (q (q (q (w 0x9dc14d815903c2 0x1de4020810f0056 0x9dc14d815903c2 0x14014803b0056) (w 0xa401a8423002e 0x49c13182528027 0x278c21f81350c4a 0x64025805b00b2)) (q (w 0x253c08c863b0be2 0x5e07f844d09fe 0x6623c833b176d 0x253c2268bb50482) (w 0x18ec009800509fe 0xea401c402981fe 0x8f41ff811f01d2 0xd4001801b0106))) (q (q (w 0x113408c863b0be2 0x29c196403781fe 0x15e412388410166 0x904014883708f2) (w 0x1134012807f176a 0x1427f894f1086 0x212c033828301fe 0xd401580030026)) (q (w 0x7c27589e2804b 0x9400d8037182a 0x113408c85f1002e 0x18ec07f80111072) (w 0x212400284ff129e 0xc409c40118026 0x7c0ff8082804b 0x442598025002e))))) (q (q (q (q (w 0x3fc31d85f10232 0x1427f894f089a 0x36c20940118026 0x20fc1f582c50316) (w 0xc4c1ad8aed0692 0x1134015801307ca 0x10ac2ac4017800a 0x1c03780a70dfe)) (q (w 0xa44047401f8056 0x17c02e88eb087e 0xcc04680b7098a 0x30c400f87810136) (w 0xa0c1388017106e 0xac001884b1086 0x39c41c80cb006a 0x741b989e3021e))) (q (q (w 0x3fc31d85f10096 0x113400984ff129e 0x39406f801b000a 0x28540b840118022) (w 0x4a4008884909fe 0xbc008c013000a 0x3a412289ec802f 0x113407f863b09fe)) (q (w 0x4c00b8849000a 0x28544f98506803f 0x2124002844d173a 0x30c441f8013002e) (w 0x7e015801f106e 0x5c42480b901ae 0x443cf8423000a 0x143c18540258026)))) (q (q (q (w 0xa61f28b1515da 0x35c0158c311935 0x12c0f280110f3e 0x4c00b8849000a) (w 0x20dc03c8028805f 0x17c4025801d005e 0x212422680ff0c76 0x760028013002e)) (q (w 0x16b45ce87d3107d 0x21040a886af0eb2 0x9bc22680af0622 0x11040f2802b0502) (w 0x3a41b980171092 0x443cf80ff0c76 0x210c01a80031096 0x20fa014c0050026))) (q (q (w 0x4941668651028a 0x6c60a859b0a1e 0xac22081e50052 0x113407f863b0be2) (w 0x2e4012801d01ae 0x108c00280171092 0xa600980110f3e 0x18ec2268019086d)) (q (w 0x7940c3401981fe 0x28540a585af0032 0xa441b8c31107e 0x35c07f802b089a) (w 0x212405c8025003a 0x1e7c2118005002e 0x9408980130022 0x20fc29888408033)))))))) (q (q (q (q (q (q (w 0x260406386c5058a 0x18ec2f8802b1616 0x2124002844d01fe 0x640098011002e) (w 0x20e4065801e800b 0x4c00c8005004e 0x87a002c019021a 0xd402d807900b2)) (q (w 0x231c04440118056 0x18dc009c8af119e 0x10ec1a783ad08e6 0x15cc00180070626) (w 0x3f401580350afa 0x4f423940178022 0x27f44278637063a 0xd4001802b002e))) (q (q (w 0x1c009401781fa 0x1fc00d83a90027 0xac01a857d0006 0x1fc1d4801a8033) (w 0x745d68224803b 0xd42be8012803b 0xeb423940138056 0x4c188839b069e)) (q (w 0xd400180170032 0x445e440138ae6 0x4b43f340118ae6 0xc0748011003a) (w 0x18ec01580350ae6 0x3fc31d801301fe 0x4e03480348023 0x12c40918b1b006d)))) (q (q (q (w 0x9dc3d2816b04d6 0x17c40a580c70042 0x3fc31d801310f6 0x4f42118587025e) (w 0x15cc4278529051e 0xac01a801113fa 0x2240af4011800a 0x4bc008844f122e)) (q (w 0x142c38423000e 0x34a008c0350056 0x3742be88410006 0xac0028587106e) (w 0x33a001c011006a 0xac00380710506 0x9c41418092800b 0x2b2008c14d040e))) (q (q (w 0x228c02940138006 0xd1c026883a802f 0x51c06640198006 0x22a400c88ab1076) (w 0x45200cc0031116 0x13fc009401d82f6 0x1f200cc019003f 0xc2018347002e)) (q (w 0x2241b14017806a 0xd1c03e88a3000e 0x22a400c8403006a 0x6613c801f0006) (w 0x7e17181f10655 0x6600180191075 0xd9c012c05311c1 0x6405f8003068e))))) (q (q (q (q (w 0x22ec04e4027806a 0xfcc33688e305e6 0x13441e383c30516 0xc00389c716c2) (w 0x9c01a8019001a 0x2fc1b3852d007a 0xc1a380350032 0x2b243908210804f)) (q (w 0x9a410180490df2 0xb244c781bb04ea 0xd9c00682270b46 0xac0c580350032) (w 0x3dc00f825a8053 0x39c22a80810232 0x941a3402f82d2 0x542b840258006))) (q (q (w 0xbcc5ed85d3013a 0xbbc045802111c6 0x4d422d83f30cda 0x11e401f80870272) (w 0x271c268815d164e 0x5a407383d1000e 0xbc44380250c6a 0x230c0148793001a)) (q (w 0xc0528347004e 0xd400c80bf06ce 0x1a845fe80c4804b 0x5ac01a8019001e) (w 0x3e0158227095a 0xbec31681490139 0x60c0c583331186 0x3c44382c900de)))) (q (q (q (w 0xc3c984bf03ea 0x6405f80e70056 0xb14256816b006a 0xb6c173400f83b2) (w 0x180430f40278c5a 0x266429882750bf6 0x131406280271186 0x8c03188870d42)) (q (w 0x3c1f4802f0286 0x7642568453058a 0x6405f802b004a 0xd400180a501ce) (w 0x15b4082400f84f2 0xf640d283b3076e 0x173428982591176 0x176c1a680208047))) (q (q (w 0x71a010c6a1012e 0x6c30b86250646 0xbac071841b01f6 0x39c22980350c5a) (w 0x212200dc4ad03b2 0x640078025817e 0x5ec41b4029806a 0x134457a8780805f)) (q (w 0x1400c40318032 0x3c018802e800b 0x212a019c003068e 0x440eb4037800a) (w 0x2102008c0190056 0x5a400180370046 0x1344421852d0022 0x640148033005e)))))) (q (q (q (q (q (w 0x5ec0018347001e 0x56c58081528023 0x3408d8781123a 0x6426880350056) (w 0x6405f884901ce 0x8e0078031006a 0x20408c801f0ffd 0x5a40738837123a)) (q (w 0x7e01a8019001a 0xd82014c19d1309 0x194c07784f50212 0x17340e086970caa) (w 0x4e405a80c8805f 0x252a018c08b045a 0x2ec4b285ed002a 0x13d41ec83bb0766))) (q (q (w 0x8ec1338abb08ea 0x173407580ef005e 0x3540fc80291082 0xb0c0b484d101e6) (w 0xd1c424802b0032 0x19c03680310006 0x62c4258271031a 0x2fc424883f000a)) (q (w 0xd400c822b01ce 0x7c0b480a30056 0xc1a380110046 0x16007879f001e) (w 0x11dc010847509f9 0x148c1f282f50c72 0x14c429e83371082 0xc08d88370316)))) (q (q (q (w 0x114c27f802b001a 0xb1425680e702ea 0x3c002884903b2 0x4601a8019017e) (w 0xf544258c3d0a31 0x6c01382910a4e 0x764073817508a6 0x3c0028849095a)) (q (w 0x5601a8019017e 0x4400a832502c5 0x5d407381d9095a 0x1e7a002c00f000a) (w 0x9dc002c005001e 0xd40128018801f 0x160028285001e 0xc0038089068d))) (q (q (w 0x1444980011136 0x3e01a8019001a 0xc05e827702c9 0x64006800509fe) (w 0x9ec0b64011806a 0x226c0018011012a 0x3400288990002 0x3c27f80350032)) (q (w 0x14000889b1436 0x3601a8019001a 0x14006800306c5 0x7405e4005806a) (w 0x142c185870006 0x36201802b006a 0xf420182790235 0x142c18587001a))))) (q (q (q (q (w 0x22aa006c02b006a 0x1c451888b0362 0x2d6c0288346801f 0xfb401680730c7e) (w 0x21e443b88811112 0x142be85870162 0xd400680010056 0x5c44540118006)) (q (w 0xc00684ff067a 0x193c18f8678802b 0x11dc559824d047a 0x7b448182e90a9a) (w 0x45c1c986290b06 0x14a416a8639001a 0x15f4001809d0022 0x142b980350056))) (q (q (w 0x4400a80128023 0x460068003022e 0xd40068001001e 0x4fc105400f8006) (w 0x25a421783f305fe 0x2c2e0856905e6 0x2e84294863911d6 0x224431f84cf077e)) (q (w 0x15f42b980071136 0x40158011000a 0x1e0078035001a 0x56c21482f3157d) (w 0x53c6298b750bce 0x76c14180d9058a 0x1c1f6848904ae 0x15f42c18587001e)))) (q (q (w 0x34000802b000a 0x1e0088003006a 0xd1c0088279041d 0x1e001800d000e) (w 0x45c01681d3068d 0x22f408a889f118a 0x340008007111e 0xac00180050b06)) (w 0x9006a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h58 h59 h64 h76 h91 h92 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u90 := (R u92 (R u91 (R u76 Z1423 76) 91) 92)
  have u96 := (R u92 (R u91 (R u76 Z1426 76) 91) 92)
  have u84 := (R u92 (R u91 (R u76 Z1428 76) 91) 92)
  have u124 := (R u92 (R u91 (R u76 Z1430 76) 91) 92)
  have u94 := (R u30 Z1500 30)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4022 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z185 76),Z4108,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u30 Z1517 30),Z2335,Z3231⟩,⟨(R u91 Z554 91),Z1782,Z2437,Z3545⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),Z2661,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4040 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2169,(R u121 Z2942 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4126,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1575 u27 27),Z2359,(R u120 Z3298 120)⟩,⟨Z651,Z1814,Z2487,Z3635⟩,⟨(R Z957 u27 27),(R u37 Z1970 37),(R u101 (R u85 Z2745 85) 101),Z3947⟩⟩,⟨⟨⟨Z87,(R Z4072 u96 96),Z87,Z87⟩,(R u30 Z1293 30),Z2221,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z411 1),(R Z4145 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 (R u65 Z1703 65) 101),Z2379,Z3375⟩,⟨(R u15 Z731 15),Z1851,(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨(R u21 Z1046 21),Z2011,Z2806,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1467 21),(R u37 Z2284 37),(R u30 Z3168 30)⟩,⟨⟨(R u76 Z489 76),Z4167,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1752,(R u15 Z2400 15),Z3489⟩,⟨Z792,(R u101 Z1890 101),Z2625,Z3817⟩,⟨(R u21 Z1077 21),Z2052,(R u120 Z2888 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),Z2126,(R u121 Z2930 121)⟩,⟨⟨Z286,Z4113,Z286,Z286⟩,(R u30 Z1522 30),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z598 76),Z1791,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3559⟩,⟨Z897,(R u101 Z1936 101),(R u120 Z2674 120),Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1206 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨⟨Z370,Z4131,Z370,Z370⟩,(R u30 Z1608 30),Z2366,Z3319⟩,⟨Z671,Z1821,(R u121 Z2516 121),Z3642⟩,⟨(R Z985 u84 84),(R Z1983 u167 167),Z2771,Z3951⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4077 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2253 76),(R u57 Z3124 57)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1724,Z2385,Z3412⟩,⟨(R (R u15 Z745 15) u143 143),Z1866,Z2591,Z3745⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R Z2829 u56 56),Z3991⟩⟩,⟨⟨⟨Z147,Z4094,Z147,Z147⟩,(R u30 Z1501 30),(R u37 Z2296 37),Z3192⟩,⟨(R u76 Z500 76),Z1757,Z2411,Z3496⟩,⟨(R u76 Z814 76),(R u101 Z1895 101),Z2641,Z3824⟩,⟨(R u21 Z1083 21),(R u120 Z2057 120),(R u120 Z2896 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4031 u84 84) u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨Z292,Z4117,Z292,Z292⟩,Z1553,Z2345,Z3258⟩,⟨(R u92 (R u76 Z607 76) 92),Z1799,Z2472,Z3601⟩,⟨Z904,(R u101 Z1941 101),(R (R Z2697 u84 84) u124 124),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4049 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1235,Z2197,(R u121 Z3036 121)⟩,⟨⟨(R Z377 u136 136),Z4135,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2370,Z3325⟩,⟨(R u30 Z690 30),(R (R Z1839 u44 44) u164 164),Z2548,Z3651⟩,⟨Z1001,(R u101 Z1988 101),(R u120 Z2791 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u91 Z1375 91) 92),Z2260,(R u121 Z3138 121)⟩,⟨⟨Z469,(R Z4156 u124 124),Z469,Z469⟩,Z1729,(R u15 Z2389 15),Z3420⟩,⟨Z777,Z1870,Z2600,Z3756⟩,⟨(R u85 Z1064 85),(R u120 Z2043 120),(R u120 Z2839 120),Z3995⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4100,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u30 Z1507 30),(R u101 Z2310 101),Z3205⟩,⟨(R u15 Z525 15),Z1763,Z2420,Z3505⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2646,Z3868⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u120 Z2907 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2165,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z317 15),Z4122,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1562,Z2353,Z3262⟩,⟨(R u76 Z613 76),Z1809,Z2483,Z3609⟩,⟨Z936,(R u37 Z1960 37),(R u37 (R u21 Z2719 21) 37),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1256 u27 27),Z2217,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,(R u37 (R u1 Z1677 1) 37),Z2374,Z3352⟩,⟨(R Z723 u94 94),Z1845,(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),(R u120 Z2795 120),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 (R u21 Z1455 21) 30),(R Z2270 u124 124),Z3155⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,Z1737,Z2394,Z3447⟩,⟨(R u15 Z785 15),(R u37 Z1879 37),(R (R Z2615 u59 59) u179 179),Z3810⟩,⟨(R u85 Z1069 85),(R u120 Z2047 120),Z2850,Z3999⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4104,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u30 Z1513 30),Z2329,(R Z3209 u94 94)⟩,⟨(R u76 Z542 76),Z1772,(R Z2432 u79 79),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),Z2651,Z3896⟩,⟨Z1129,(R u121 Z2096 121),(R u120 Z2911 120),(R (R Z4017 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R Z190 u84 84),Z4109,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u30 Z1518 30),Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z558 91),Z1785,Z2450,Z3547⟩,⟨Z883,(R u101 Z1932 101),Z2662,Z3904⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4041 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,Z2170,(R u121 Z2943 121)⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R u91 Z1592 91),Z2361,(R u120 Z3304 120)⟩,⟨Z654,Z1817,Z2488,Z3637⟩,⟨(R Z962 u27 27),(R u37 Z1971 37),(R u101 (R u85 Z2746 85) 101),Z3948⟩⟩,⟨⟨⟨Z88,(R Z4073 u96 96),Z88,Z88⟩,(R u30 Z1294 30),Z2222,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2380,Z3385⟩,⟨(R u15 Z733 15),Z1852,Z2588,Z3694⟩,⟨(R u21 Z1050 21),Z2016,Z2823,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1487 85),(R u37 Z2285 37),(R u30 Z3178 30)⟩,⟨Z492,Z1753,(R u15 Z2401 15),Z3491⟩,⟨Z793,(R u101 Z1891 101),Z2626,Z3820⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u120 Z2053 120),(R u120 Z2891 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4027 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1145 21),Z2135,(R u121 Z2931 121)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u30 Z1523 30),Z2342,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u92 (R u76 Z601 76) 92),Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨Z898,(R u101 Z1937 101),Z2676,Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4045 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u120 Z1218 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨Z372,Z4132,Z372,Z372⟩,(R u30 Z1609 30),Z2367,Z3321⟩,⟨(R u30 Z677 30),Z1822,Z2537,Z3644⟩,⟨Z990,(R u101 Z1985 101),(R Z2776 u56 56),Z3952⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4078 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 (R u91 Z1368 91) 92),Z2254,Z3129⟩,⟨⟨Z459,(R Z4151 u124 124),Z459,Z459⟩,Z1726,(R u15 Z2386 15),Z3415⟩,⟨(R (R u15 Z746 15) u143 143),Z1867,Z2592,Z3746⟩,⟨(R u85 Z1060 85),(R Z2034 u56 56),(R Z2830 u56 56),Z3992⟩⟩,⟨⟨⟨Z151,(R Z4097 u124 124),Z151,Z151⟩,(R u30 Z1503 30),(R Z2299 u173 173),Z3195⟩,⟨Z503,Z1758,Z2413,Z3498⟩,⟨(R u76 Z816 76),(R u101 Z1896 101),Z2642,Z3825⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2064,(R u120 Z2899 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),(R (R Z2142 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,(R u15 Z1556 15),Z2346,Z3259⟩,⟨(R u92 (R u76 Z608 76) 92),Z1800,Z2475,Z3602⟩,⟨Z906,Z1957,Z2700,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4065 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),Z2201,(R u121 Z3037 121)⟩,⟨⟨Z384,Z4136,Z384,Z384⟩,Z1659,Z2371,Z3327⟩,⟨Z708,(R (R Z1842 u44 44) u164 164),Z2551,Z3661⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1995 101),(R u120 Z2792 120),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1393 91),(R u76 Z2262 76),(R u121 Z3143 121)⟩,⟨⟨Z476,(R Z4157 u124 124),Z476,Z476⟩,Z1732,Z2390,Z3425⟩,⟨(R u15 Z779 15),(R u37 Z1873 37),Z2606,Z3765⟩,⟨(R u85 Z1065 85),Z2044,(R u120 Z2840 120),Z3996⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4101,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u30 Z1510 30),(R u101 Z2313 101),(R Z3206 u94 94)⟩,⟨(R u15 Z530 15),Z1765,Z2425,Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2647,Z3870⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u120 Z2908 120),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4037 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2166,(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),Z4123,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u15 Z1563 15),Z2354,Z3263⟩,⟨(R u15 Z622 15),Z1810,Z2484,Z3610⟩,⟨Z942,(R u37 Z1961 37),(R u37 (R u21 Z2720 21) 37),(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4069 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2218,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u37 (R u1 Z1678 1) 37),Z2375,Z3353⟩,⟨(R u15 Z727 15),Z1846,(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1999 101),Z2796,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 (R u21 Z1456 21) 30),Z2276,Z3158⟩,⟨⟨(R Z480 u12 12),Z4161,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1749,(R u15 Z2395 15),Z3471⟩,⟨(R u15 Z786 15),(R u37 Z1885 37),(R (R Z2616 u59 59) u179 179),Z3811⟩,⟨(R u85 Z1073 85),Z2048,Z2858,Z4000⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4105,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u30 Z1514 30),Z2330,(R Z3210 u94 94)⟩,⟨(R u91 (R u76 Z546 76) 91),Z1773,(R Z2433 u79 79),Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),Z2655,Z3898⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R u57 Z2923 57),(R (R Z4019 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4024 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1141 21),Z2122,(R u57 Z2928 57)⟩,⟨⟨(R Z272 u5 5),(R Z4111 u124 124),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u30 Z1519 30),Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z593 76),Z1787,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3551⟩,⟨Z894,(R u101 Z1933 101),Z2663,Z3907⟩⟩,⟨⟨⟨Z35,(R Z4042 u90 90),Z35,Z35⟩,Z1196,Z2185,(R u121 Z2944 121)⟩,⟨⟨Z359,Z4128,Z359,Z359⟩,(R u91 Z1597 91),Z2362,Z3317⟩,⟨(R (R Z668 u69 69) u79 79),Z1818,(R u57 Z2490 57),Z3639⟩,⟨(R u91 Z980 91),(R u37 Z1972 37),Z2753,Z3949⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4074 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1296,Z2250,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z415 1),Z4147,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1712,Z2382,Z3388⟩,⟨(R u15 Z736 15),Z1854,Z2589,Z3696⟩,⟨(R u21 Z1053 21),Z2020,Z2824,Z3989⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u85 Z1493 85),(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z496 76),Z1754,(R u15 Z2402 15),Z3493⟩,⟨Z797,(R u101 Z1892 101),Z2630,Z3821⟩,⟨(R u21 Z1080 21),(R u120 Z2054 120),(R u120 Z2893 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4028 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u30 Z1524 30),Z2343,Z3247⟩,⟨(R u92 (R u76 Z603 76) 92),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨Z899,(R u101 Z1938 101),(R u120 Z2679 120),Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4047 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1224 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨Z373,Z4133,Z373,Z373⟩,Z1614,Z2368,Z3322⟩,⟨(R u30 Z683 30),Z1825,Z2541,Z3645⟩,⟨Z992,(R u101 Z1986 101),(R Z2777 u56 56),Z3953⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u92 (R u91 Z1369 91) 92),(R u76 Z2256 76),(R u121 Z3132 121)⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,Z1727,Z2387,Z3417⟩,⟨(R (R u15 Z748 15) u143 143),Z1868,Z2593,Z3747⟩,⟨(R u85 Z1061 85),(R Z2035 u56 56),(R u120 Z2837 120),Z3993⟩⟩,⟨⟨⟨Z157,(R Z4098 u124 124),Z157,Z157⟩,(R u30 Z1504 30),(R u101 Z2304 101),Z3196⟩,⟨(R Z510 u90 90),Z1760,Z2414,Z3500⟩,⟨Z818,(R u101 Z1898 101),Z2644,Z3854⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R u120 Z2903 120),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4033 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1557,Z2347,Z3260⟩,⟨(R u92 (R u76 Z610 76) 92),Z1801,Z2476,Z3603⟩,⟨Z908,Z1958,(R u37 (R u21 Z2710 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4066 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1245 57),Z2207,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z400,(R Z4138 u124 124),Z400,Z400⟩,(R u37 (R u1 Z1666 1) 37),Z2372,Z3328⟩,⟨(R Z720 u94 94),(R (R Z1843 u44 44) u164 164),Z2553,Z3663⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),(R u120 Z2793 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u30 (R u21 Z1449 21) 30),(R u76 Z2264 76),(R u121 Z3144 121)⟩,⟨⟨Z477,Z4158,Z477,Z477⟩,Z1734,(R u15 Z2391 15),Z3445⟩,⟨(R u15 Z780 15),(R u37 Z1875 37),Z2610,Z3773⟩,⟨(R u85 Z1066 85),(R u120 Z2045 120),(R u120 Z2841 120),Z3997⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4102,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u30 Z1511 30),(R u101 Z2317 101),(R Z3207 u94 94)⟩,⟨(R (R Z536 u12 12) u27 27),Z1770,(R Z2430 u79 79),Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2649,Z3871⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u120 Z2909 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4038 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,Z2167,(R u121 Z2940 121)⟩,⟨⟨Z336,Z4124,Z336,Z336⟩,(R u15 Z1569 15),Z2356,(R u120 Z3292 120)⟩,⟨(R Z643 u5 5),Z1811,Z2485,Z3613⟩,⟨Z943,(R u37 Z1962 37),(R u101 (R u85 Z2736 85) 101),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4070 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2219,Z3105⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u101 (R u65 Z1692 65) 101),Z2376,Z3357⟩,⟨(R u15 Z729 15),Z1847,(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z2797,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3166⟩,⟨⟨(R Z481 u12 12),(R Z4165 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1750,(R u15 Z2398 15),Z3475⟩,⟨(R u15 Z787 15),(R u37 (R Z1888 u5 5) 37),(R (R Z2618 u59 59) u179 179),Z3813⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2049 120),(R u120 Z2886 120),Z4001⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,(R u30 Z1515 30),Z2332,Z3211⟩,⟨(R u76 Z547 76),Z1774,(R Z2434 u79 79),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),Z2656,(R Z3900 u84 84)⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R u57 Z2924 57),(R Z4020 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4025 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1142 21),Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,(R u30 Z1521 30),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z597 76) 92),Z1788,(R (R Z2457 u44 44) u176 176),Z3557⟩,⟨Z896,(R u101 Z1934 101),Z2667,Z3908⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4043 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1199,Z2188,(R u121 Z2945 121)⟩,⟨⟨Z363,(R Z4130 u124 124),Z363,Z363⟩,(R (R Z1603 u79 79) u96 96),Z2365,Z3318⟩,⟨(R (R Z670 u69 69) u79 79),Z1819,Z2511,Z3641⟩,⟨(R u91 Z982 91),(R u37 Z1974 37),Z2770,Z3950⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4076 u96 96) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u30 Z1305 30),Z2251,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z420 1),Z4148,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1723,Z2383,Z3390⟩,⟨(R u15 Z743 15),Z1865,Z2590,Z3742⟩,⟨(R u21 Z1057 21),Z2022,(R Z2827 u56 56),Z3990⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R Z1496 u94 94),(R u37 Z2290 37),Z3186⟩,⟨(R u76 Z498 76),Z1755,Z2409,Z3495⟩,⟨(R Z803 u12 12),(R u101 Z1894 101),Z2636,Z3823⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u120 Z2056 120),(R u120 Z2894 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4029 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,(R u30 Z1525 30),Z2344,Z3257⟩,⟨(R u92 (R u76 Z605 76) 92),Z1798,Z2471,Z3599⟩,⟨Z901,(R u101 Z1939 101),(R u120 Z2685 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1229 u84 84) u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R Z376 u136 136),Z4134,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u30 Z1620 30),Z2369,Z3323⟩,⟨(R u30 Z687 30),Z1831,Z2547,Z3649⟩,⟨Z995,(R u101 Z1987 101),(R u120 Z2790 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u91 Z1372 91) 92),(R u76 Z2258 76),(R u121 Z3137 121)⟩,⟨⟨Z466,Z4153,Z466,Z466⟩,Z1728,Z2388,Z3418⟩,⟨(R (R u15 Z749 15) u143 143),Z1869,Z2594,Z3749⟩,⟨(R u85 Z1062 85),Z2042,(R u120 Z2838 120),Z3994⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,(R u30 Z1506 30),(R u101 Z2307 101),Z3201⟩,⟨Z512,Z1761,Z2416,Z3501⟩,⟨(R u76 Z821 76),(R u101 Z1901 101),Z2645,Z3866⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),(R u120 Z2906 120),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4035 u90 90) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),Z2164,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z308 15),(R Z4121 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u15 Z1561 15),Z2348,Z3261⟩,⟨(R u92 (R u76 Z611 76) 92),Z1808,Z2482,Z3604⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1959 37),(R u37 (R u21 Z2716 21) 37),Z3941⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4067 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1254 57),Z2214,(R u121 Z3039 121)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u37 (R u1 Z1672 1) 37),Z2373,Z3351⟩,⟨(R Z721 u94 94),(R (R Z1844 u44 44) u164 164),Z2560,Z3665⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),(R u120 Z2794 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u30 (R u21 Z1452 21) 30),(R u76 Z2267 76),(R u121 Z3150 121)⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,Z1735,(R u15 Z2392 15),Z3446⟩,⟨(R u15 Z781 15),(R u37 Z1876 37),Z2613,Z3774⟩,⟨(R u85 Z1068 85),Z2046,Z2849,Z3998⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,(R u30 Z1512 30),Z2325,(R Z3208 u94 94)⟩,⟨(R u91 (R u76 Z541 76) 91),Z1771,(R Z2431 u79 79),Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),Z2650,Z3872⟩,⟨(R Z1128 u94 94),(R u121 Z2093 121),(R u120 Z2910 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4039 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,Z2168,(R u121 Z2941 121)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4125,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u15 Z1573 15),Z2358,Z3293⟩,⟨Z650,Z1813,Z2486,Z3632⟩,⟨Z946,(R u37 Z1969 37),(R u101 (R u85 Z2742 85) 101),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4071 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1280 121),Z2220,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2377,Z3359⟩,⟨(R u15 Z730 15),Z1848,(R (R Z2566 u58 58) u178 178),Z3689⟩,⟨(R u21 Z1045 21),Z2009,Z2804,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1464 21),(R u37 Z2281 37),(R u30 Z3167 30)⟩,⟨⟨(R u76 Z486 76),(R Z4166 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1751,Z2399,Z3488⟩,⟨Z791,(R u101 Z1889 101),(R (R Z2619 u59 59) u179 179),Z3816⟩,⟨Z1076,(R u120 Z2051 120),(R u120 Z2887 120),Z4002⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4107,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u30 Z1516 30),Z2333,Z3226⟩,⟨(R u91 (R u76 Z548 76) 91),Z1775,Z2435,Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1912 37),Z2657,(R Z3901 u90 90)⟩,⟨(R u21 Z1132 21),(R u121 Z2106 121),(R u57 Z2925 57),(R Z4021 u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
