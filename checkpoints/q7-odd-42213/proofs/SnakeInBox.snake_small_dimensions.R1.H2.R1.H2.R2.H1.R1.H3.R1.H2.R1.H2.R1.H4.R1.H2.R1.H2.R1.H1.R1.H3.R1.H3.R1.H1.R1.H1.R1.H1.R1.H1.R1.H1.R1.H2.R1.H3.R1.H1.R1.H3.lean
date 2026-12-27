import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211583) (lf 57349) (lf 57349)) (lf 3837174991453258285064) (lf 114912455614601) (lf 495453140528185382)) (node (node (lf 11342585993) (lf 15771762704) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 12396576851988690042896) (lf 69826438094895)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 4501284810151336230938) (lf 14967087323) (lf 17114783959)) (node (node (lf 52228882882575) (lf 138553498501216) (lf 52228882882575) (lf 52228882882575)) (lf 811075) (lf 105785658223678075989245982) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 1925325) (lf 66527500754985)) (node (node (lf 9961593105863934074886) (lf 10469859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686289) (lf 1728595) (lf 16040927409)) (node (node (lf 10671546515) (lf 14362894422) (lf 10671546515) (lf 10671546515)) (lf 11658900734477227884572) (lf 68725987057749) (lf 8523833435)) (node (node (lf 303139) (lf 16913358972) (lf 303139) (lf 303139)) (lf 125907840344261) (lf 9371954918371161129118) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 14832771277) (lf 136904835899593)) (node (node (lf 114908697059469) (lf 15771877406) (lf 114908697059469) (lf 114908697059469)) (lf 33538661834773) (lf 50583239802900) (lf 67076786634802)) (node (node (lf 10067542152) (lf 116561655005256) (lf 10067542152) (lf 10067542152)) (lf 9298010295745849426076) (lf 139103322218709) (lf 68727664771132)) (node (lf 99517145063557) (lf 47833655336967) (lf 15101313232) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 7449731087) (lf 1941613)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 16577454231) (lf 47834259308566) (lf 9224480056518695862450)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325087) (lf 69825498701915) (lf 572024230268092478)) (node (lf 10847144907794593103878) (lf 7896134315035445444742) (lf 486445941139210276) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3326271) (lf 548871) (lf 548871)) (lf 92919941079177) (lf 936859236700815496) (lf 131407143297191)) (node (node (lf 7379454313395251101828) (lf 86871887822876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 15101206735) (lf 17114718439)) (node (node (lf 14295474325) (lf 125356405981236) (lf 14295474325) (lf 14295474325)) (lf 12819325083) (lf 14967070931) (lf 2023639)) (node (node (lf 122606218076303) (lf 15772450916) (lf 122606218076303) (lf 122606218076303)) (lf 1859779) (lf 123710025162959) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 1794243) (lf 57731139051561)) (node (node (lf 113810124972175) (lf 139648446742556) (lf 113810124972175) (lf 113810124972175)) (lf 1450129) (lf 6107619411) (lf 130857723298000)) (node (node (lf 1302679) (lf 15302418532) (lf 1302679) (lf 1302679)) (lf 103916399665309) (lf 68725718556749) (lf 16980599003)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 125907571875973) (lf 53332690051105) (lf 3162395))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 4094009357) (lf 13758931085) (lf 15638012073)) (node (node (lf 936845489248256136) (lf 11274616867) (lf 936845489248256136) (lf 936845489248256136)) (lf 270246767524986900) (lf 121510330785941) (lf 2007251)) (node (node (lf 1212552) (lf 126457259802696) (lf 1212552) (lf 1212552)) (lf 1432179320012783646) (lf 139103322218653) (lf 1139548161054703836)) (node (lf 125905692565637) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3162407))) (node (node (node (lf 40134925950981) (lf 3342715) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 16040730831) (lf 13429788191944845393964)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 135252682358934) (lf 1108007568553951430) (lf 16712114357)) (node (node (lf 33537319477269) (lf 125358687682646) (lf 33537319477269) (lf 33537319477269)) (lf 17114325151) (lf 53332690001951) (lf 1148555359906676926)) (node (lf 15503532199) (lf 44535120453701) (lf 8707908163813707907236) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 1044949476249731208) (lf 9076843046387410583718)) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 14027432137) (lf 17114718383)) (node (node (lf 99516339626117) (lf 136351522422836) (lf 99516339626117) (lf 99516339626117)) (lf 33539064504349) (lf 1810525) (lf 16712122612)) (node (node (lf 999903581552427150) (lf 15435915366) (lf 999903581552427150) (lf 999903581552427150)) (lf 46734143692805) (lf 123710025097375) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 5436448837) (lf 128108608659625)) (node (node (lf 927837190414786694) (lf 13087522846) (lf 927837190414786694) (lf 927837190414786694)) (lf 11289668610479358230546) (lf 14295916691) (lf 130857454665904)) (node (node (lf 1761431) (lf 1597547) (lf 1761431) (lf 1761431)) (lf 16980091061) (lf 105181121531399715726917660) (lf 16846119099)) (node (lf 55528894308389) (lf 7822338331541218279556) (lf 53332622934048) (lf 3178785))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 5436465223) (lf 893035)) (node (node (lf 3422724115) (lf 14227767331) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 1098999269653364884) (lf 2023635)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325087) (lf 9298167940976811344076) (lf 9335178535360133824700)) (node (lf 1026919682362613892) (lf 127007486189767) (lf 59930162520133) (lf 3309863))) (node (node (node (lf 11342520455) (lf 98965710602256) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 16040845519) (lf 16980484301)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 66524279119913) (lf 1108007568553853078) (lf 16443547861)) (node (node (lf 990878240020267148) (lf 136353804124246) (lf 990878240020267148) (lf 990878240020267148)) (lf 1556668) (lf 52232909938719) (lf 3187075)) (node (lf 1035923583082487942) (lf 468418346611163204) (lf 1892455) (lf 3326259)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 66527500755045)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 11879702673) (lf 15101206729) (lf 9372022478413690945710)) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810925) (lf 68725718605909) (lf 2056315)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 97926090784102505085681668) (lf 122609976598687) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 7315497029) (lf 128108608430249)) (node (node (lf 44533509529617) (lf 123155906297886) (lf 44533509529617) (lf 44533509529617)) (lf 1532083) (lf 1744981) (lf 1007667)) (node (node (lf 14429708439) (lf 16912449603) (lf 14429708439) (lf 14429708439)) (lf 103915996946589) (lf 139103053766869) (lf 68727731888189)) (node (lf 88255274414894044026257412) (lf 47834058006599) (lf 123709958095056) (lf 3293473))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 7449731143) (lf 1941739)) (node (node (lf 10403094675) (lf 1925155) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 1761367) (lf 2056371)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 2089151) (lf 9298154428528259072156) (lf 69827176546398)) (node (lf 56628003282983) (lf 127007083520135) (lf 59930162274341) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 117657408552976) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 53331750412361) (lf 9298226494919463764140)) (node (node (lf 10182981046450943836164) (lf 138549740404776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254890043) (lf 8255152219) (lf 16712130791)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 69825364418591) (lf 3260675)) (node (lf 31338833174537) (lf 468418346611163144) (lf 61029808136231) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 155653) (lf 155653)) (lf 3837174995301750325256) (lf 128106595147913) (lf 495452590436827174)) (node (node (lf 13490069641) (lf 136349106503696) (lf 13490069641) (lf 13490069641)) (lf 16040583343) (lf 12396644407632502292496) (lf 13503584176538450182222)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 14832853203) (lf 2089207)) (node (node (lf 2287540397372235497486) (lf 139653010145376) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 1614019) (lf 123710025195735) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 368675) (lf 1695939) (lf 57731273269289)) (node (node (lf 9961593105864873598982) (lf 15771861020) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1450157) (lf 5839167571) (lf 16040730801)) (node (node (lf 1237139) (lf 15033172035) (lf 1237139) (lf 1237139)) (lf 12685107381) (lf 53332555767837) (lf 8523833403)) (node (node (lf 319523) (lf 17046683755) (lf 319523) (lf 319523)) (lf 112713432342661) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 15906513101) (lf 128108474212521)) (node (node (lf 792713258540826760) (lf 136350046027806) (lf 792713258540826760) (lf 792713258540826760)) (lf 29140480991253) (lf 46734747664404) (lf 2023669)) (node (node (lf 1228948) (lf 117661166649416) (lf 1228948) (lf 1228948)) (lf 1564735) (lf 123709890928797) (lf 563017030879117372)) (node (lf 125906229469349) (lf 56629748359175) (lf 15101296848) (lf 3260709))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 4058707078566841466894) (lf 68726792429645)) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (lf 16577257623) (lf 51682885550102) (lf 16980582645)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 53332690034719) (lf 1148555360443678942)) (node (lf 11745435815) (lf 8486430125394151096454) (lf 128108474179749) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 8560226109437932765320) (lf 9076870068535266394310)) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 26941189333009) (lf 123709085573265) (lf 16040911055)) (node (node (lf 12147925125) (lf 126455917625396) (lf 12147925125) (lf 12147925125)) (lf 16845889723) (lf 16846151899) (lf 2039929)) (node (node (lf 855771350710796430) (lf 136354743648356) (lf 855771350710796430) (lf 855771350710796430)) (lf 1613893) (lf 140202833862871) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (lf 876591) (lf 1925339) (lf 66527500509225)) (node (node (lf 113811198713999) (lf 92369580261406) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 5839151123) (lf 130857723297968)) (node (node (lf 14429708439) (lf 15435874371) (lf 14429708439) (lf 14429708439)) (lf 139100906021021) (lf 51132995575837) (lf 16980598971)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 125908377247941) (lf 53332689952801) (lf 3195163))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 15906611405) (lf 136904835670185)) (node (node (lf 936845489248239752) (lf 12080021539) (lf 936845489248239752) (lf 936845489248239752)) (lf 252230719546621972) (lf 121510330671253) (lf 2007219)) (node (node (lf 17044376608787) (lf 13422649416) (lf 17044376608787) (lf 17044376608787)) (lf 1432213954964701214) (lf 139103053717709) (lf 1139548161054703804)) (node (lf 125906229436549) (lf 98531217785703672605851654) (lf 15504023779) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 85771570872336) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14966972615) (lf 16980484325)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 135251876954262) (lf 999917328870719638) (lf 16980549861)) (node (node (lf 103914386186381) (lf 126458199326806) (lf 103914386186381) (lf 103914386186381)) (lf 12819341489) (lf 69825498701903) (lf 1148553160883421374)) (node (lf 127004935774343) (lf 57729259987013) (lf 9003056068993060733092) (lf 3162419)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 647245) (lf 9076870068535266164902)) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 11879702697) (lf 15101206733) (lf 16040714415)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 53332555817045) (lf 136905708437736)) (node (node (lf 18144022470673) (lf 15772467302) (lf 18144022470673) (lf 18144022470673)) (lf 55530236715013) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 6241787981) (lf 16712016103)) (node (node (lf 927837191354310790) (lf 109961766567966) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482931) (lf 14698602707) (lf 129757943038128)) (node (node (lf 10671546515) (lf 1925315) (lf 10671546515) (lf 10671546515)) (lf 12684992669) (lf 123709890978005) (lf 9372081034554964132026)) (node (lf 55528088969221) (lf 8412634141899923931268) (lf 53332622835744) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 6376005711) (lf 909419)) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (lf 1098981675319574692) (lf 1098995421161226388) (lf 2023603)) (node (node (lf 10404369013426501156891) (lf 139651399532616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17114325179) (lf 8265136760400524181660) (lf 1139544861982818492)) (node (lf 1026919682631049348) (lf 113812943986823) (lf 59930162520101) (lf 3326247))) (node (node (node (lf 13490004103) (lf 13087408144) (lf 13490004103) (lf 13490004103)) (lf 4058562945784431820814) (lf 14966972559) (lf 16980484269)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 4228358203) (lf 9076798001593970114710) (lf 16443547829)) (node (node (lf 990895282651873428) (lf 138552827412566) (lf 990895282651873428) (lf 990895282651873428)) (lf 12752224432) (lf 69825364451359) (lf 3195139)) (node (lf 1384489) (lf 360328107062231048) (lf 61029942616135) (lf 3178813)))) (node (node (node (node (lf 106662426886276) (lf 3260743) (lf 106662426886276) (lf 106662426886276)) (lf 1044928033423917192) (lf 1695949) (lf 57731273498697)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 14027399313) (lf 16040960233)) (node (node (lf 47830836371463) (lf 14227767363) (lf 47830836371463) (lf 47830836371463)) (lf 68723570810909) (lf 51133398294557) (lf 8523849851)) (node (node (lf 1297054836638056464) (lf 16643981419) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 97926681079912863791333380) (lf 140202699579551) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 5167947789) (lf 16712016101)) (node (node (lf 2951623176328392572936) (lf 125354929586206) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466515) (lf 51132995625029) (lf 811091)) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (lf 139100905971885) (lf 121510733455517) (lf 68726792364093)) (node (lf 99517413531813) (lf 56630151028807) (lf 123709958095056) (lf 3326241))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 5302181903) (lf 1958123)) (node (node (lf 12013707411) (lf 16643981347) (lf 12013707411) (lf 12013707411)) (lf 1098981675319459988) (lf 52232641372183) (lf 1859795)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 12819226783) (lf 9298167940976408625308) (lf 69827176546366)) (node (lf 56627600613383) (lf 127008023109831) (lf 486445941139456068) (lf 3260715))) (node (node (node (lf 11342520453) (lf 123154966773776) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 53331750395977) (lf 1957999)) (node (node (lf 10537312403) (lf 139649252048936) (lf 10537312403) (lf 10537312403)) (lf 4228341811) (lf 6376087635) (lf 16712130775)) (node (node (lf 34636831121435) (lf 15033262176) (lf 34636831121435) (lf 34636831121435)) (lf 565315) (lf 69825364353055) (lf 3293443)) (node (lf 26940786647049) (lf 468418346611146760) (lf 495453140528414790) (lf 3309885))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 286725) (lf 286725)) (lf 3837174995301750308872) (lf 114912455598217) (lf 131407277777063)) (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 123709085573321) (lf 13503516619794991923246)) (node (node (lf 10537312389) (lf 117659824472116) (lf 10537312389) (lf 10537312389)) (lf 12685107379) (lf 16846135515) (lf 16577781975)) (node (node (lf 3468267126628559306774) (lf 126459138850916) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1630403) (lf 140202833862875) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 1794255) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 11879653521) (lf 6107603027) (lf 15906513073)) (node (node (lf 14429642899) (lf 15033983072) (lf 14429642899) (lf 14429642899)) (lf 12685107357) (lf 68725987057741) (lf 114248139091603012690067514)) (node (node (lf 417827) (lf 17047576702) (lf 417827) (lf 417827)) (lf 125908377215173) (lf 1843297) (lf 3293463))) (node (node (node (lf 1543626759) (lf 3228003) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 14832738501) (lf 16712016073)) (node (node (lf 936828446616682632) (lf 138549069316126) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661720085) (lf 414377900465750036) (lf 2056437)) (node (node (lf 10067542152) (lf 123158724870216) (lf 10067542152) (lf 10067542152)) (lf 69823216705567) (lf 139103322218701) (lf 68726725247036)) (node (lf 125905424130181) (lf 56630687948871) (lf 1859683) (lf 3309861))) (node (node (node (lf 40133315338247) (lf 3277179) (lf 40133315338247) (lf 40133315338247)) (lf 4228259887) (lf 14027448519) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104465551376534) (lf 423386199232135190) (lf 16712114405)) (node (node (lf 33537319477275) (lf 139652204838996) (lf 33537319477275) (lf 33537319477275)) (lf 12819226783) (lf 53332690001999) (lf 1148555360443678910)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 9003074085041039229124) (lf 3260721)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 1044945627757707400) (lf 9076870068535266394278)) (node (node (lf 9887797121271134789636) (lf 92369446043676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 14027448465) (lf 16040911023)) (node (node (lf 14295408773) (lf 12080472116) (lf 14295408773) (lf 14295408773)) (lf 9224227824150620029082) (lf 14967070875) (lf 136905708437736)) (node (node (lf 999886538786652302) (lf 138553766936676) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734412161093) (lf 123710025162911) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (lf 876603) (lf 1053962173398220994) (lf 15638257893)) (node (node (lf 113810124955783) (lf 98966650126366) (lf 113810124955783) (lf 113810124955783)) (lf 3959857203) (lf 14430150867) (lf 1071986469257216176)) (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 12685058221) (lf 68725718556701) (lf 17114816731)) (node (lf 55528357437477) (lf 125907840311429) (lf 53332622934096) (lf 3244315))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (lf 7315234829) (lf 14832738445) (lf 9150634525732254580904)) (node (node (lf 1543675923) (lf 1597475) (lf 1543675923) (lf 1543675923)) (lf 270245118056103956) (lf 1098999269653364932) (lf 2056439)) (node (node (lf 32437673631771) (lf 15772221512) (lf 32437673631771) (lf 32437673631771)) (lf 1432213954964602910) (lf 121510330736797) (lf 1139548161054572732)) (node (lf 810742502202318980) (lf 98531217821735768159698950) (lf 1876069) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 86871082516496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154436111) (lf 16040714439) (lf 15906676941)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 135252682260630) (lf 1108007568553951382) (lf 16980549845)) (node (node (lf 103914386137229) (lf 14362173526) (lf 103914386137229) (lf 103914386137229)) (lf 12752224432) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 15503581351) (lf 40136939708425) (lf 9003074083391570215076) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 745549) (lf 9076870067985174806694)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 123709085556881) (lf 140203773452495)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860061) (lf 68725987057755) (lf 16712122600)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (lf 55531042086981) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 7315529805) (lf 15638257865)) (node (node (lf 44533509398543) (lf 116558836432926) (lf 44533509398543) (lf 44533509398543)) (lf 12550840499) (lf 14430134419) (lf 1007715)) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (lf 16980091053) (lf 139103322218715) (lf 2072701)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 53332488618016) (lf 3244321))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 7449747535) (lf 876643)) (node (node (lf 3025491222364862709779) (lf 15301640227) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 2056419)) (node (node (lf 10404369013426366930962) (lf 117661971955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1564847) (lf 9298167940976811344028) (lf 2089087)) (node (lf 1368103) (lf 127008023060679) (lf 55531981545509) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 109960827043856) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 16040714383) (lf 15906480301)) (node (node (lf 46732801122309) (lf 15771959336) (lf 46732801122309) (lf 46732801122309)) (lf 4094124083) (lf 1794139) (lf 16443416757)) (node (node (lf 990895282651873420) (lf 139652339056726) (lf 990895282651873420) (lf 990895282651873420)) (lf 1556656) (lf 69825364418639) (lf 3227907)) (node (lf 26940786663461) (lf 3837283095438648967176) (lf 61029808365639) (lf 3195197)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 1679555) (lf 57731273498665)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 15101206673) (lf 16040960209)) (node (node (lf 1252017190627065862) (lf 14228676692) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 68723570745373) (lf 68725718605853) (lf 8389615707)) (node (node (lf 1297089471455674396) (lf 16644923512) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 97926681115943859833552900) (lf 9371954918371161194702) (lf 3326229))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 7315628109) (lf 15638241481)) (node (node (lf 2951695233922430500872) (lf 126454441230366) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1482805) (lf 51132995510293) (lf 811059)) (node (node (lf 10134659209) (lf 17046683715) (lf 10134659209) (lf 10134659209)) (lf 139100905971869) (lf 139103053766813) (lf 68727664902236)) (node (lf 95119098552453) (lf 43435608825863) (lf 15101313244) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 7449862223) (lf 1925347)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 12013854871) (lf 51682885648454) (lf 1859763)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 17114325167) (lf 1826911) (lf 69827176415294)) (node (lf 56628003266567) (lf 118211393151111) (lf 486445941139456036) (lf 3309867))) (node (node (node (lf 13490004101) (lf 125353990062096) (lf 13490004101) (lf 13490004101)) (lf 11745419407) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 12147925139) (lf 12080144436) (lf 12147925139) (lf 12147925139)) (lf 8254906427) (lf 8255168603) (lf 2040055)) (node (node (lf 34636831121431) (lf 15772418144) (lf 34636831121431) (lf 34636831121431)) (lf 581699) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 3837174995301750325284) (lf 110514274869385) (lf 495453140528414758) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3309887) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 1044949476249747652) (lf 128108608413863)) (node (node (lf 13490266249) (lf 139647641436176) (lf 13490266249) (lf 13490266249)) (lf 8781505959783715618958) (lf 14027448521) (lf 13503584176538449985582)) (node (node (lf 12147990677) (lf 123157382692916) (lf 12147990677) (lf 12147990677)) (lf 16845873339) (lf 14832853147) (lf 2023655)) (node (node (lf 3468267126628559306766) (lf 15301697636) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 1728707) (lf 123710025195679) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (lf 385059) (lf 1925327) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 138548935098396) (lf 96217938927759) (lf 96217938927759)) (lf 1450153) (lf 5704933395) (lf 15638077617)) (node (node (lf 10671546503) (lf 15301640259) (lf 10671546503) (lf 10671546503)) (lf 16980091067) (lf 68725987057693) (lf 17114833147)) (node (node (lf 811043) (lf 138555109113976) (lf 811043) (lf 811043)) (lf 117111478853765) (lf 53332690051153) (lf 3326231))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 15906480325) (lf 16712016041)) (node (node (lf 936845489248256140) (lf 139648580960286) (lf 936845489248256140) (lf 936845489248256140)) (lf 270246767524986916) (lf 50583239688212) (lf 2007267)) (node (node (lf 1228936) (lf 125357748158536) (lf 1228936) (lf 1228936)) (lf 69823216607263) (lf 123709890863261) (lf 139104664395965)) (node (lf 125906229502117) (lf 47834057990151) (lf 6913040483) (lf 3326245))) (node (node (node (lf 40134925950983) (lf 3309947) (lf 40134925950983) (lf 40134925950983)) (lf 3288719375) (lf 14966989007) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 135252682358950) (lf 122609976533143) (lf 16712114389)) (node (node (lf 33537051025429) (lf 123159664394326) (lf 33537051025429) (lf 33537051025429)) (lf 17114325167) (lf 69825498701911) (lf 1148555360443547838)) (node (lf 11342766215) (lf 1646665) (lf 9003074085041039229092) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 1044949476249747592) (lf 8781695141208057757862)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 1369121227842879504) (lf 123709085556937) (lf 17114718415)) (node (node (lf 14295670933) (lf 15772057652) (lf 14295670933) (lf 14295670933)) (lf 1548349) (lf 9224371956933029675162) (lf 136905708437736)) (node (node (lf 999903581552459926) (lf 139653278580836) (lf 999903581552459926) (lf 999903581552459926)) (lf 55531042054213) (lf 140202833862863) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 1679437) (lf 128108608659657)) (node (node (lf 927828394321764486) (lf 10603749406) (lf 927828394321764486) (lf 927828394321764486)) (lf 3557187603) (lf 14698586323) (lf 130857723101360)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 12685058205) (lf 105180088500219139439820828) (lf 17114816699)) (node (lf 29139809902597) (lf 125908377182341) (lf 436900847076114464) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 1695823) (lf 1925227)) (node (node (lf 1812111379) (lf 13422362659) (lf 1812111379) (lf 1812111379)) (lf 270246767524872212) (lf 990909030104334484) (lf 2023651)) (node (node (lf 50029859676187) (lf 136352864600136) (lf 50029859676187) (lf 50029859676187)) (lf 1564859) (lf 139103053652125) (lf 1139548160517701820)) (node (lf 1026915284316102788) (lf 118211393167559) (lf 57731139264581) (lf 3260711))) (node (node (node (lf 9731907719) (lf 92368640737296) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 13893165199) (lf 15906676909)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 1107989973884518550) (lf 1108003719927611542) (lf 16980549813)) (node (node (lf 846763051944411276) (lf 15772336214) (lf 846763051944411276) (lf 846763051944411276)) (lf 12752224432) (lf 69825364451415) (lf 3162371)) (node (lf 15503515783) (lf 44535120437257) (lf 9003074085041038983332) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 745551) (lf 1908841)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (lf 1450159) (lf 14027432081) (lf 140203773452463)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 53332555816989) (lf 16712106216)) (node (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 55531042021381) (lf 122610245099679) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 6241755205) (lf 15638257833)) (node (node (lf 44533509398537) (lf 117658348077086) (lf 44533509398537) (lf 44533509398537)) (lf 12148170899) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (lf 16980091037) (lf 123709890977949) (lf 68727732019293)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 123710025212113) (lf 3277089))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 6375989319) (lf 1007723)) (node (node (lf 10134659219) (lf 15435874339) (lf 10134659219) (lf 10134659219)) (lf 1098977826827436180) (lf 1098999269653250196) (lf 2056403)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 1564831) (lf 9298167940976811278492) (lf 69827243663455)) (node (lf 25841275035655) (lf 118210990497927) (lf 59930430971973) (lf 3195179))) (node (node (node (lf 9731907717) (lf 116557896908816) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 1712209) (lf 139104127590573)) (node (node (lf 10182836931262867980292) (lf 136350717116456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124059) (lf 6376104027) (lf 17114800375)) (node (node (lf 990895282651824268) (lf 125359358771296) (lf 990895282651824268) (lf 990895282651824268)) (lf 1540272) (lf 52232641437727) (lf 3252619)) (node (lf 22542605918217) (lf 468414498119122952) (lf 56631493189671) (lf 3244349)))) (node (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 1794253) (lf 66527500755017)) (node (node (lf 25840603750407) (lf 126454307012636) (lf 25840603750407) (lf 25840603750407)) (lf 11879686313) (lf 8265082710607389065360) (lf 16040960177)) (node (node (lf 1252047977422446598) (lf 14362001475) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 11658617006051033448476) (lf 53332555767885) (lf 8389615675)) (node (node (lf 1297089471455658000) (lf 16912449643) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 117111747322053) (lf 8265145767599913156766) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 14027432133) (lf 15638241449)) (node (node (lf 2951695242168969052172) (lf 10604077086) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 33538661834789) (lf 50583239802948) (lf 679987)) (node (node (lf 10067542152) (lf 17047249022) (lf 10067542152) (lf 10067542152)) (lf 139100905906333) (lf 123709890928845) (lf 68727664902204)) (node (lf 125905692598437) (lf 56630687899719) (lf 123709958095056) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3162491) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 6375989263) (lf 2056427)) (node (node (lf 10403111059) (lf 17046683683) (lf 10403111059) (lf 10403111059)) (lf 12819161239) (lf 51682885648406) (lf 1728691)) (node (node (lf 102815008776339) (lf 15772319828) (lf 102815008776339) (lf 102815008776339)) (lf 17114325151) (lf 53332690034775) (lf 69826371108926)) (node (lf 10846892702916925472774) (lf 127008023044231) (lf 468429893160960036) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 12396644407632502292552) (lf 69826438291503)) (node (node (lf 14295408787) (lf 13087703092) (lf 14295408787) (lf 14295408787)) (lf 8254873627) (lf 4501428942933745877018) (lf 17114783975)) (node (node (lf 52229017165847) (lf 136354475212896) (lf 52229017165847) (lf 52229017165847)) (lf 680003) (lf 105785658228184424664121374) (lf 3326211)) (node (lf 3837138962656239321096) (lf 128107132035271) (lf 468430992672604198) (lf 3162431))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1372392c6570e49 0x159426e49ad877e 0x1dc00d49af878a 0x1b4c17649b180de) (w 0x1b2c16d42e585ca 0xacc17442d185a2 0x4440e082d085db 0x26ce38d875c8223)) (q (w 0x12fa4dac4a309bd 0x8ea4dbc73d0d6e 0x1d724dcc35306ba 0x1f400d49bb8d6e) (w 0x1b143a749bd80e6 0xcbc16a474f8ea6 0x26fe1df84e28ea7 0xd9c3b2827f05dd))) (q (q (w 0x1d3c195833f0476 0x17a436385ee9383 0x17be106836c8bd3 0x18324e1c2850161) (w 0xeca4e2c6d30dba 0x1334268866b0072 0x12bc37687290e92 0x16442c3842c938f)) (q (w 0x272e35f84de9393 0x133e26b86c9099d 0x13b226bc4a30981 0x42c00d49cd8e02) (w 0x1c6c3a049cf81fa 0x484093801a93a3 0x13ac36884f093a7 0x27562c483cf09d7)))) (q (q (q (w 0x134a4ebc6c305a9 0xae40b049d9874e 0x215c3e749db8576 0x244c33589088f9f) (w 0x258c335895893bb 0x1ba437789a693bf 0xd441ad823a93c3 0x278e2e385fa86a3)) (q (w 0x13424f2c7270e99 0x128c26e49e7821e 0x1c5c361871493d3 0x1c5e43188228e2b) (w 0x27924f5c35f0315 0x27324f6c3310dde 0x240c48a84ad0b36 0xb924f7c905115a))) (q (q (w 0x192c38a49f186d2 0x27ce35d85de8c97 0x27d6381836905d1 0xba24fbc6430bc9) (w 0xf5427749f98e12 0x27f6371871093f7 0x13744ffc6b70eb1 0x280e1cf84cc9403)) (q (w 0x279a502c7270e95 0x18644bb49e78dea 0x1eae43187aa940f 0x1c52504c7a10239) (w 0x43c44b4a0b8c8a 0xa6c11d4a0d911e 0x28461cf84ce941f 0x170a509c2a706ed))))) (q (q (q (q (w 0x43c4704a158932 0x1b8c4894a1791d2 0x19ac3a74a198dd2 0x1df63be87a49437) (w 0x1e9637186ed12c1 0x287648a810f12c9 0x287e48289fb1215 0x10643ee883d1051)) (q (w 0x1a4411d4a21845e 0x289637d87109447 0x1c42513c1e705d5 0x1ba44804a298dfa) (w 0x11845004a2b929e 0xa9c1b7446188b6 0x28b61a182e89403 0x28be37783310e99))) (q (q (w 0x1f7a518c35f06e9 0x13423efc22f0f02 0x1c0c1744a33895a 0x28de0f382e4946b) (w 0xaec1744a3986ae 0x28f635e85de9477 0x283408381091205 0x28fe15982d4941b)) (q (w 0x8ea3d3c7810f4d 0x24dc00d4a41849e 0x153c338874e9487 0x291e15d801a948b) (w 0xb9219ec33d05a9 0xaac1654a4983c6 0x2936330874e9497 0x10b2527c4a30985)))) (q (q (q (w 0x1d72528c53f0a66 0x1b7c1754a538e42 0x3640c54a558da2 0x296638182ea94af) (w 0x8ba52dc6bf0985 0x1bdc3884a5d8fba 0x2986236869894bf 0x1c1c1ec8a4705d5)) (q (w 0x11142164a4783d2 0x17042e1846b0a02 0x2996365874894c7 0xa7c10f49c19382) (w 0x29a6153837494cf 0x6a535c1070291 0x4bc0928a6d9162 0x274c45a4a6f8256))) (q (q (w 0x1bbc19e49d3923a 0x48c00d433d8566 0x159c2d94a71825a 0x1924153821c94e7) (w 0x29de49f8a7094eb 0x1d0253cc33706ed 0x18c0a44a7b8a4e 0x29fe041814694fb)) (q (w 0x1d02540c6e70e25 0x9d41b64a838a22 0x39c0a24a8584f6 0x2a260828148950f) (w 0x11ac545c50d0b39 0x1b82546c1910316 0x1afc16447318e62 0x106438b8852951f)))))) (q (q (q (q (q (w 0x1c9c3b14a918d0a 0x1f6442e87749527 0x1ccc3704a95801a 0x2a5e28884d48e67) (w 0x209254cc6d90ed9 0x159c26e4a9b90ba 0x56c29e850e953b 0x2a7e18782d48a7b)) (q (w 0xcae195833f0475 0x1dfa550c1b10bbd 0x1aec2ed477f8f02 0x95c11d4781897e) (w 0xbb416b82d506c2 0x1c643ae43618566 0x6c40fe4aa38686 0x2a9e15c823a954b))) (q (q (w 0x1302554c71b0e79 0x177a555c52301e6 0xdc2556c1b10c52 0x19d42164aaf869e) (w 0xe1435886ab08ca 0x1ac412a86a89563 0x2ad635486791567 0xd4255bc72f0475)) (q (w 0x2ae61bb83750666 0x1cf255dc38f097d 0x1dd40064abd8cc2 0x1b942f247778eee) (w 0xb2c35f84c0957f 0x1ac422186789583 0x5640c74ac38d56 0x2b1e1878740958b)))) (q (q (q (w 0x2422398c4b30e61 0x1cf2564c901071e 0x2a9c1744acb8872 0xacc1694acd83da) (w 0xae418586e0959f 0x2b460f6823b159a 0x1d6a569c1e50475 0x5640ba4ad58686)) (q (w 0xe5c1c8894682eb 0x2a5654a822e95af 0x8ba56cc38b0bd5 0x1adc39e47d98fb2) (w 0x1ad42ed4adb8982 0x2b7e412841895bb 0x8ea570c3230475 0x1d02194c3390652))) (q (q (w 0x2b8e25f83398d6e 0xb52572ca5b0595 0x95c16a4ae7806e 0x2bae047817695d3) (w 0x1d72576c38b0985 0x147c25f4aef8d72 0x1dc43b7800c95e3 0x28640d8898c8edf)) (q (w 0x148c2d847718dca 0x2bd61ac876495e7 0x2ada57bc11709c5 0x1c9c3b24ab78cbe) (w 0x2bee2518a9c95f3 0x17aa57ec01d0eed 0x1ae43a04aff875e 0x1ea2581c2c91603))))) (q (q (q (q (w 0xa8406347a990c2 0x12c415d86e0960b 0x40c0ab80e4960f 0x2c2629184d68207) (w 0x2c22585c6070e29 0x39c0a14b0981e6 0x2c3e0ca85b0961b 0x2a02588c4ad09d9)) (q (w 0x18c09f4b138df2 0x106438b8838962b 0x2c22c0c5810e2f 0x21c0a44b1784fa) (w 0x2c6e08b84e09633 0x4a41b48a9913e9 0x2b861968ae09533 0x149c58ec1990b61))) (q (q (w 0x2c8623286b0963f 0x134a591c38b099d 0x4a41744b25895a 0x2ca62968740964f) (w 0x1af42ee4b2b8636 0x14b426b4b2d8596 0x1aaa598c0f3165f 0x2ca599c6b10886)) (q (w 0x93c1bb4b3584fa 0x188c56483f6966f 0x1aec2fd4b399202 0x93c1694b3b89c2) (w 0x2cf612a874b0db2 0x288259fc52d0981 0x10225a0c14d029e 0x1b9c3884b438932)))) (q (q (q (w 0x2d1e36582e6968b 0xdc412883250475 0x2b9c5674b4986ea 0x13ba5a5c2b315cf) (w 0x2d363848135096a 0x2d3e1bb824f05a1 0x2d4635786050d65 0x1c241ac858b0ecd)) (q (w 0xcc44d08ae096a7 0xc94199823a96ab 0x15e43b38914864b 0x164c3b34b578aba) (w 0x2d6e1c585ec96b3 0xb4a594c71b1651 0x2d7611982b5039e 0x2d7e02f806105d5))) (q (q (w 0x2d8633e867f1441 0x18325b1c6bb0bfd 0x9ec0f84b658b96 0x2da6029814696cf) (w 0xbac1748b5f16cd 0x7c25b3c13109de 0xbac174827b16d2 0x52401682d696d7)) (q (w 0xa5c1ba4b6d8216 0x2ab61c78aac96df 0xd541924b718b8e 0x2aba5b9c37506ee) (w 0xa8c14b823b064a 0xe542624aaf96e6 0x2dd63328742898b 0x22b25bbc6451299))))))) (q (q (q (q (q (q (w 0x272647f890f1392 0xdc41bb82a306a1 0x2dee2e385fe96f3 0x17025bec4890b81) (w 0x7e459c4b7f8b1a 0x24242e383e70bfe 0x2ce618e8b7483f3 0x7e41df8b671209)) (q (w 0x1b9436586c903e6 0x17020fcc7110dd2 0x170a5bac4890b12 0x16f25c0c4930a8e) (w 0x13825c1c5830a6e 0x2e1e2518b85877e 0xd643b286a106e9 0x25a408b8b869713))) (q (q (w 0x7cc5568b6716d6 0x2e365b8898c9717 0x7c411d834f05cd 0x22725c7c2970546) (w 0x4b45c78b731662 0x26245b38b6b12d2 0x7e45c68b8b0b8e 0x1b8c36586c90c2e)) (q (w 0x7e60f987110dca 0x1f74117814d0309 0x76c006877b107a 0x12ac2ff819303b2) (w 0x170c24e887709ca 0x234448d895d0a22 0x15e4272414d877e 0x1abc2388698830b)))) (q (q (q (w 0x5344e847dd8b82 0xc3c44b823b047a 0x2dcc1a1834f06aa 0x2e3c2bc837506ee) (w 0x4b44b288b5003a 0x255408b812914e2 0x171c5b38b6b1712 0x24744af896312b2)) (q (w 0x1c5430b81f303f2 0x1b8c36586c90d8a 0x1bf438886e70dca 0x7e63228940829b) (w 0x1dd400682af0d81 0x13d420c882510ba 0xf242448493085a 0x13140c287dd078a))) (q (q (w 0x8ec29680f304be 0x2dcc1a78355112a 0x2e3c38d837506ee 0x254c25188b3003a) (w 0x45c0948a71025a 0x2d9c5b58b891286 0x233c4a589470b8e 0x28ac4a889171232)) (q (w 0x1b1438581f30c8a 0x1b9437186cb0d92 0x1c4437381f916ee 0x7e609681f0830b) (w 0x131617382e904ea 0x2ca23bac07d1511 0x5340c247dd8636 0x28a20a6c7150dfa))))) (q (q (q (q (w 0x15e44da41858dce 0x22f45c5c117104b 0xd5c5b5896b1332 0x1b243658b671712) (w 0x256c0f987110d8a 0x2e3637e8715030a 0x1bf438886cb0989 0x2e360f98b8d06ea)) (q (w 0x2e325c8c6e31451 0xedc30a414d829a 0x11dc2e14b8d8cf6 0x2e561a189b29727) (w 0x18141734b978aba 0x23125ccc3590eca 0x2e6e4b989ab0af2 0x4c4277860705d5))) (q (q (w 0x75408b82ea973b 0x14c0158088973f 0x2e860a3814305d6 0x50a5d1c6330e29) (w 0x1c4a5d2c1470056 0x3f44d84ba78dca 0x5324d8c1470286 0x9d41ba414d9746)) (q (w 0xa1e05382869753 0x8ea5d5c11705d1 0xddc1a783550546 0xa5c1924bad86e2) (w 0x8ea5d8cb73175f 0xd641734bb3869e 0x2d7c00d4bb58e06 0x13c627684f101ba)))) (q (q (q (w 0xb425dbc38b0bbd 0x182a5dcc02b005a 0x2ca44d24bbb8cf6 0x257c45182ed0e06) (w 0xdd413a8ae116aa 0x2ef6087832f061e 0x273c4998ba915c1 0x2ef61b88bbd00ba)) (q (w 0xe1c1c484290e65 0x18ac31089488e67 0x24cc5b68a70977f 0x50c1598ba915c2) (w 0xdda5dec371177a 0x2da44e74bc18546 0x2f16335874a9787 0x197c32c874b1341))) (q (q (w 0x2b3c1bb824f0476 0x24cc5e14bc796aa 0x2b3c1bb824f0476 0x2f0c0a14bc9947e) (w 0x2f0e5e48ae11266 0x2f0a5e4c5791365 0x2ef413d82df069e 0x2f0e1598bb4977b)) (q (w 0x2f0c4ba4bcb92ca 0x2b3a5e1cbcb0946 0xd5411d8ae1166e 0x2f1a59bc96f069e) (w 0x22225e6c355069e 0x2ca44ad4bcf967e 0x290613b8a4097a3 0xb5416d82b506ee)))))) (q (q (q (q (q (w 0x2f4e02a861085b7 0x29c25eac29715c1 0x2cda5ebc1311242 0x2f5c17282eb0e12) (w 0x1cd45e34b378566 0x2f3a5e3c355069e 0x2f3e25189b30af2 0x2f345e78bc91169)) (q (w 0x41c07383570686 0x22a25e6c143021e 0x2f2c5e189ab167e 0x39c083810f179a) (w 0x2cdc26c8bb50286 0x2f0e5e382b316da 0x29c417089330e65 0x2ed41a78bc71786))) (q (q (w 0x134a170c2b316da 0x26d448e4733821e 0xe0c45885790e66 0x4a453b8a710da2) (w 0xb8417282e7022e 0xacc5da8b6d166e 0x22c65b681ce85c3 0x135a59bc51113a1)) (q (w 0x1a243b14bc381ce 0x1bd42568732978f 0xdd413c87649797 0x325ecc9b9179b) (w 0x160c275477f8efe 0x2f7603583fa97b7 0xdc25efc9b916dd 0x26cc1878be18686)))) (q (q (q (w 0x2ea41734be393a2 0x2b843618ba986aa 0x5245388bb916da 0xb825f2c2b30286) (w 0x2902171c6c305c6 0xddc1688be7869e 0xb8c5d48ae106e2 0xb82171c2b30286)) (q (w 0x2f3c48e42e1977a 0x2ef65388bd714ee 0x13bc2ac85a30b79 0x108c1c2841d0852) (w 0x2ef40a38ba1137a 0xd5c1a7823b0542 0xdc41bb834306b2 0x39c083810b01fa))) (q (q (w 0x1cd40f982e315c2 0x1b0c5d486f50d92 0x2bd2171c2b305c2 0x25ba5dec6c50d86) (w 0x4a409888c1104a 0x3f44de4be9822e 0x50c0a389b11742 0x257c5de89a517d2)) (q (w 0x7cc171865b1266 0xb8437a86c30566 0x26cc2bc88c085c7 0x2e861a183571363) (w 0x2fae0a3805305d5 0x2f9408589cf14e2 0x1b0c377893b1342 0xb8617182b305c2))))) (q (q (q (q (w 0x28a2171c1ef05d5 0xd5457049cf8dd2 0x22d25f2c37706ea 0x171c2ef4bed8af2) (w 0x2fc61c784c697df 0x6425f9c3bf0c01 0x1a240f84bf5814e 0x1c0c3b282e70d22)) (q (w 0xb5a5fbc363060e 0x1d925fcc6f30396 0x9fc1734bfb8cf6 0xbb413d82ea97fb) (w 0x1cac11d8bff8566 0x171c2fe4c018d9a 0x301638382ec9807 0x2732574cae905ad))) (q (q (w 0xc1c37049cd8b16 0xb9413e8190980f 0x9d41724c0986ca 0x30364dc82ec9817) (w 0x3032607c3bf16f5 0x1c0c1764c0d8e06 0x2adc3b24c1186b2 0x126431a840e9827)) (q (w 0x14c02c80c2982b 0x30661a88374982f 0xc9c11d835516dd 0xbc44878b6f866a) (w 0x20944564c1b85c2 0x9d417281170252 0x223c5b9832504ee 0x3076187890f1652)))) (q (q (q (w 0xae45fb812d05d1 0x9441ac82970476 0x1dac13c8ab697ef 0x26d4456855d16ae) (w 0x8ea5abc1170252 0xba417282b904ea 0xd641ba825116ae 0x244c4878c1d122a)) (q (w 0x2d5e17882e11836 0x5240178b37099d 0x307e47f8a71021a 0x26cc610c55d0b79) (w 0x27441a185111847 0x3fc00d805305ca 0x307c0a18147174a 0x6a60fc90311fe))) (q (q (w 0x2fdc1ba4c2580a6 0x307c48a835917ef 0x7cc5ab830f121e 0xbc41708c1b1226) (w 0x245460e8c1e96af 0x306c4898b570e06 0x2d5e18782e105e2 0x306e19a83270475)) (q (w 0x6a5ddc3b71775 0x1b7c15d84ef00aa 0x12540634c1d8e12 0x9742f88a1f0112) (w 0x14c487823b03e2 0x2cd400d80dd06aa 0xd3c1b58053085a 0xbac2c685830b12)))))))) (q (q (q (q (q (q (q (w 0x2e9460e84f105d2 0x1c240988143028e 0x23fc0f98b57120a 0x287e17082f1121e) (w 0xb84178890f1759 0x2e946124a1f943e 0x12545824b57828e 0x2cd41ea8089012e)) (q (w 0x8ec5a681f1085a 0x2d5c02985830b12 0x13c41ab834f06aa 0x2e9460e82e905d6) (w 0x1c240988143028e 0x30760798b3e89e3 0x307e11882370681 0x230a612c1171369))) (q (q (w 0x287c613c1291716 0x306c13c8af89853 0x30b636c87649857 0x26a41ac8bf706e1) (w 0x287c4ce81f31852 0xd3c12f823a97ef 0x182a614c3750d5e 0x30c655a8c2f8b96)) (q (w 0x18b44c581b103fd 0xb9c0ea8c310c2e 0xdac1a082b9171e 0x11c4614828904a2) (w 0x7cc24485c108d6 0xb8460f8911133a 0x14cc216899d175a 0x133c2a085430a7e)))) (q (q (q (w 0x4340a48063005e 0x4b45388bf712c2 0x2e3e50f8937133a 0x2fde1aa8c0b06e9) (w 0xc94452830f1651 0x2fdc605cc1b134e 0x18b44ca4c31933a 0xecc1fa85e7077e)) (q (w 0x133423b84930716 0xfd64a789370b86 0x12242e084711851 0x179c30b83f49853) (w 0x170c26684930766 0x267449b8c2914a2 0xfd611d825704be 0xd3c1b586cb0dba))) (q (q (w 0x26f417282eb14aa 0x30c44b080ff16ae 0x50c0a38ba500c6 0x26745c78bf7126e) (w 0xae41a04a51943e 0x2cc44b04c2984a2 0x26745288bac9863 0x306c6144a51943e)) (q (w 0xdc41ba82e9064a 0x2fdc52889a906b2 0x2e3c50f82e1133a 0x294633d861485c3) (w 0x26a25c7c2971835 0x287c1708703184e 0x30a601784d2984f 0x1b44361810d0292))))) (q (q (q (q (w 0x30cc61389609867 0x287c170893714e2 0x26a44ce8c0a94e3 0x26745d64c0b97ee) (w 0xd3c1b583f4984f 0x3fc5ab89bd05ca 0x2fdc6138c0b12c2 0x1b3c3618937133a)) (q (w 0x2e9417087030da2 0x29c40a380630286 0xd5c17242e1943e 0xb84278897087eb) (w 0x287c0f9899d126e 0x4a40a1414d829a 0x13c62888c2085c3 0x305249bc71b0eb5))) (q (q (w 0x1a4455b49bd87b2 0x203a50fc76b0ece 0x29c61cd84191536 0x2a6e159812913e9) (w 0x2d5e5f28bd51759 0x17b25e0c32d1781 0x2f963a48bd58daa 0xb6c36c86590e95)) (q (w 0xb6e198837105aa 0x1da63b486cd0ed5 0x1dae4a8838f1319 0xce0198259039d) (w 0x2cd212cc4751385 0x16458b49c380b2 0x1a6632d8698966b 0xf8a1f2c38507c9)))) (q (q (q (w 0xe141f043e3870a 0x12de1c384b687c3 0xec21dac3830769 0xe0c1d943b18706) (w 0x19e632c86788767 0x2b3a530c65b14c1 0x1b8c3b84c0b8dd2 0x305608387528ee3)) (q (w 0x199a334c6510cd1 0x1b4c4eb46678ca2 0x77e0d181de93af 0xac20f0c1a303c1) (w 0xdec1ce42b1834a 0xe6e1bd839a873b 0xf2a1e6c37d0799 0x194c34343cb86fa))) (q (q (w 0xe661bd83988d0f 0x1a12341c6530d05 0x19542e446858ca6 0x6de0d081b68b93) (w 0x28e20dcc1a10371 0x1bf45934a39826e 0x2bfe3788afe964f 0x303a399c6f50e65)) (q (w 0x1bac5f24c0f8c36 0x2cf619d8b3c97cb 0x2b32531c38314c5 0x8d45584acd8e0e) (w 0x271e21489c69563 0x1182523c385148d 0x149c58744618aea 0x2e763828b9c9843)))))) (q (q (q (q (q (w 0x2e625c4c7031711 0x194c5b04b998e06 0x2b463838ad096c3 0x27021b0cbff06c1) (w 0x1dec00649c18e4e 0x1dce3b9800c8ef7 0x8ba006c7790019 0x1f5c11747798faa)) (q (w 0x8be3ed822e8fab 0xac23ebc7ed0561 0x1fac15847db8fde 0xac63f882b08fd7) (w 0x10623f6c8210831 0x209c20c47ef9046 0x208641484188fe3 0x172220cc82b0831))) (q (q (w 0x21242e44823908a 0x20a642185c8904f 0x1722415c8470b91 0x219439245c99082) (w 0x210e43487249083 0x1c92422c8670e49 0x21843ff472590be 0x1e3e430878e8fff)) (q (w 0x1f223cfc8610f3d 0x21843bc47c990c2 0x1fae43087ea8ef3 0x17223f6c8610fd9) (w 0x218439245c990c2 0x1efe43187be8e4b 0x1dca3fac8630fe9 0x218c3ea477390c6)))) (q (q (q (w 0x1fbe43187ee8fab 0x1e12414c8631051 0x21743cb478590ba 0x1f0642e87c08f2f) (w 0x203a3e6c85d0f99 0x217440c480f90ba 0x208e42e88229033 0x20423e1c8570f85)) (q (w 0x215c3c4481190ae 0x1f9642b87e48f13 0x3240dc8571035 0x215c117400d90ae) (w 0x1fc642b87f0845f 0x1e423c5c83d0f15 0x20f43cd4791907a 0x1ee641e87b88f37))) (q (q (w 0x2072409c83d1025 0x20f4419481d907a 0x1dee41e877a9067 0x2022410c83d1041) (w 0x202c3c948099016 0x1f1e40587c68f27 0x1f4a3d7c80b0f5d 0x202c3c347d39016)) (q (w 0x1e76405879c8f0f 0x1e323fec80b0ff9 0x202c3dd478d9016 0x1fa640587e88f77) (w 0x6a158c80b0561 0x108c00d480b9266 0xe1e1c3801a8847 0x6a1c1c3830035))))) (q (q (q (q (w 0x24c400d483d919a 0xde61bc801a908f 0x6a1c2c3850035 0x107400d43898712) (w 0x10a6214801a883b 0x6a424c8e50035 0x246400d48579252 0x217e48e801a90bb)) (q (w 0x6a430c93b0035 0x248400d4863927e 0x219e496801a90cb 0x6a434c9250035) (w 0x21cc00d48cd91fe 0x6e449801a90e7 0x10b200cc0190859 0x5c21640138026))) (q (q (w 0x10b63748b4a802f 0x20aa413c1a7104d 0x69c2e4482b834e 0x20a60d388288b93) (w 0x2cf2411c1a71045 0x2b3417248938dde 0x23fe20f89c691cb 0x2d9a48cc36b1855)) (q (w 0x1c0c4e0491d8e12 0x24960d88b2c9243 0x1b6c3a286610bd9 0x1bc426784d30a22) (w 0x24b60d885e09253 0x24c60d88a3d058d 0x251a499c0731379 0x2a5249dc62b0c4e)))) (q (q (q (w 0x104249fc2af055a 0x26f624c863d074a 0x4c00b80191485 0xea420849c1933a) (w 0xe0a4e3c63d0932 0x290a51ec12d0246 0x1842566c12d0246 0x2cf60f48b2d8e0e)) (q (w 0x2d2e33684930d51 0x2d9e2c2858f002d 0x2122613c9b91469 0x103a615c0ff021a) (w 0x288261ac4990c92 0x177c32882430872 0xefc4854c378bba 0x1a243554c399202))) (q (q (w 0xf043bb4c3b8c6e 0x30f626f84e30956 0x30fe2bb85711041 0x31064c7838f12a5) (w 0x4b451e83850819 0x18944c74c438246 0x18944594c4592a6 0x18944a04c479176)) (q (w 0x79c1c34c4992b2 0x12c41c14c4b94aa 0x24224f3c4cf13ce 0x2542626c9010c4a) (w 0x2902627c98d0c4a 0x87410d82e706c6 0x1c0c3448637138a 0x48c4244c5183d2))))))) (q (q (q (q (q (q (w 0x48c4664c53825a 0x79455b4c55825a 0x30ec3b2860d0cde 0x18fc2e586ff0d12) (w 0x1a240f4860c98af 0x1c0c31f85cb18b3 0x24641ae837498b7 0xa845d949199836)) (q (w 0x2ece1bb8371052a 0x135262ec35506e9 0x24641b84c5f8716 0xad401b82d29233) (w 0x224c13b823b16ba 0xad616d837706e2 0xce168803302ed 0x224e2ee86b50e79))) (q (q (w 0x1aec16881a90bbd 0x2d7626384bf01ce 0x2d1252dca5b0591 0x76c54a4c618df6) (w 0x1c9c3b34a9583b2 0xcc437782b498c7 0xdc12d81ce856b 0x1d3436c82d305aa)) (q (w 0xa5411d4c658e9e 0xd0c1b64c678542 0x294e2b08a5298d3 0x7f2635c5630b61) (w 0x14f2636c1a30342 0x14f639485970966 0x4e4637c35705d1 0x130a638c7090566)))) (q (q (q (w 0x144c25f4c7381ce 0x31de2b085b098eb 0x7840fe4c798a26 0x29362888a4c98f7) (w 0xd2e1a582290699 0xd361ab8359118d 0x64263ec5d10d81 0x145c63b4c7f814a)) (q (w 0x31de1c783fa8a2f 0x2694009801710c5 0x320e1af83729903 0x2a5a642c3450eb9) (w 0x1cfc4cf4a9781ce 0xc7a643c6510cae 0xd643b64c898fe6 0x323632b873c9917))) (q (q (w 0x1d02647c59909d5 0x324e18a8c918e3e 0x325613282690eb5 0x325e1bf837b097d) (w 0x326613282690ebd 0x19cc5024c9b851e 0x1fb44258668993b 0x6a41004c9f8ca2)) (q (w 0x328e01285e09943 0x1204652c7ed1059 0x32a61ea84e8994f 0x90c3344cab8e0a) (w 0xe643bf8814995b 0xa1a657c37b004a 0xda4631428786ca 0x32ce3448a929963))))) (q (q (q (q (w 0x287a65ac6550bb9 0x32de1ac836f065a 0x802646c6511919 0x1d1265cc1a30342) (w 0xe543c04cbb8482 0x12c2ff47818cc6 0x9a41318c02997b 0x33062e385dc997f)) (q (w 0x330e198832f114d 0x32f216dc6ef05b5 0x1a243584cbd8092 0x331e2e385da998b) (w 0x2b7a651c1b31945 0xcc45674cc988f2 0x10f42f04ccb8dde 0x194c3ac4ccd886e))) (q (q (w 0x1a243b44ccf8cae 0x334e1ea860a99a3 0x1d6266ac49b0815 0x335e2b585b308aa) (w 0x1b0265ac6511969 0x1cfa2e9c7370ba6 0x11e41fc4add95ba 0x336e01d838299b3)) (q (w 0x60a66ec5c70d81 0x73a66fc26504ce 0x8c1004ce18ce6 0x6400b885699c7) (w 0x90c65d4ce58026 0x339e25689fa9977 0xbb2674c56d1365 0x1a243094ceb8e12)))) (q (q (q (w 0xd0c3ae4ced8e02 0x33c62b5875c99df 0x3272679c7230eb5 0x2b5264ec6ef0676) (w 0x641c24cf58cf6 0x10c421a89b699ef 0x33ee151837299f3 0x199a67ec35f143e)) (q (w 0x1a1267fc821109e 0x26e43b24d0190b6 0x1a340f6860c9a07 0x32dc1518a1e9a0b) (w 0x219265bc70306b2 0x25bc00c8013002e 0xf5c09d84ee9a0f 0x26e43b34d098e12))) (q (q (w 0x12fa64ec727193a 0x26e450f4d0b894a 0xa5c4dc8c129a1b 0x44c51f4c138546) (w 0xdca089c6f5065e 0x1a245994d0f8552 0x2cce3448c130c6a 0x32aa688c4a1097d)) (q (w 0xf542074cab895a 0x12444e04d138c6a 0x11141d94d15890e 0x1d2a68bc4d109a6) (w 0x175c39e4d198e56 0x15b44d54d1b897e 0x5c66d4d1d918a 0x15ac2b088209a3f)))))) (q (q (q (q (q (w 0x15ac2b08ade9a43 0x31d62528c749a47 0x32064d280191901 0x349649e859b115d) (w 0x349e15182970475 0x196c32f87631349 0x34a61878ae28ec7 0xaa44404b5d96ba)) (q (w 0xf3c1eb8cf69a57 0x34b61d1841099ef 0x34be207802f080d 0xe1a698c0510811) (w 0x1c6c3ac4d33896a 0x34de04a81769a6b 0x34e614c80a7018d 0xb4a386c6f70e19))) (q (q (w 0x1b4c3a58ae719c2 0x204c4274ce18d9a 0x9469dc6670736 0x26da69ec4c10496) (w 0x17ea4dbc663072a 0xb9a69fc45508a2 0x7a46764d4183c6 0x13a2676c64907aa)) (q (w 0x18d430545958b2a 0x18dc62c4d438d12 0x182c585860c98b3 0xf8a6a2c6f71617) (w 0x139c1f04d4788da 0x1552273c05f08d6 0x199a2aac55b083e 0xa404e455b9096)))) (q (q (q (w 0x2c2014c0c70192 0x2760c7818d0502 0x134a6a4c46b07c9 0x306c5d64d4b8dce) (w 0x21226a6c8f506aa 0x51c07e8d4f80e6 0x3ec6a74d518286 0x1dd46298143028e)) (q (w 0x30ac3ee88e89a9f 0x22340a1814700e6 0x4344744d539a9e 0x314c03e81490fba) (w 0x23ec6a7888d1aa6 0x42c0a44d5386b2 0x35446abc07d1aab 0x26e41968b4e9ab3))) (q (q (w 0x355c6298d58969f 0x23e46a98d5991c2 0x1f46294d4d9a9a 0x10326a9c1430292) (w 0x131401c86090c0a 0x2ed409e8c530eca 0x181647a8c270e06 0x434475882511d1)) (q (w 0x356e08b8c530262 0xb94472807303e1 0x181447d8d5b028e 0x94411d8307060a) (w 0x23d41b88375183e 0x356415e8d4f0e6a 0x18166a98d4d1156 0xdd26a7c70315f1))))) (q (q (q (q (w 0x181447c8371171e 0x2c5a302c8f51a9a 0x62c172818f08e6 0x20c42480d906ae) (w 0x2e940a1814700e6 0x50a302c6050252 0x14c4244a17942e 0x2e3e28884d6962f)) (q (w 0x1d226a6c55d09b9 0x35663758d538cd6 0x24661ac87031231 0x51c27780551855) (w 0x1c2409884ad0286 0x2dbe5b78bac9ab7 0x1c1c1714d5d91ea 0xacc5b68c5285c7))) (q (q (w 0x357e098814296db 0x4144758b2f1119 0x23e40a38c530262 0x2d226b0c0e71aba) (w 0x22aa5a4c35917ee 0xb941a183571792 0x2cc45d8888c9ac7 0x23e447a8b5711c2)) (q (w 0x2ec647a8bad1aba 0x304a6b2c66f1371 0x13126b3c6ff0d12 0x349c1a98371060a) (w 0xd4e38188f51ace 0xd4c6b4c35906e9 0x35866b0814886a7 0x3584474810d18a5)))) (q (q (q (w 0xfd26b0c149028e 0x223407d884900a6 0x35846ae88f9165e 0x35ae0a180e7174a) (w 0x35aa6b6c30f1505 0x2bf44244d6b8252 0xba411e82bb0fb2 0xefc478870711ca)) (q (w 0xd1417284dd00a6 0x46c08c8343068e 0x23d441289b3022e 0x128c47988e31192) (w 0x35846b588ab0af2 0x18144738d5d11f2 0x35ae02a83e295fb 0x35be27684ef0b12))) (q (q (w 0x27442968baf1119 0x23d41b88375061e 0x2c5a5d7c9b30686 0x2e9417482e50576) (w 0x35c61a18b178262 0x1fb26b9cd610e12 0x199c455884b0ae6 0x92c1c6838f16f2)) (q (w 0x274439e83fb061e 0x16f42e0851108ee 0x1c6c47988e311ea 0x35cc3ad845d0aba) (w 0x239c57e88eb175e 0x1c6c6b080630c0a 0xdd257ecd5d11f2 0xb416f85e90d4a))))))))) (q (q (q (q (q (q (q (q (w 0xfcc044838b174a 0x182c30683b700aa 0xfce23b85cb00c6 0xfcc38d867b0eb5) (w 0x239c2e08d71093a 0x4c04443f38e0a 0x2ebe24e8493002e 0x17a25e9c05317a5)) (q (w 0xb401780130cda 0x6433686b29ae3 0x35c404488490552 0xfcc2c18baf17a6) (w 0x172c47a870516ea 0xfcc5d888ea87e7 0x187c31288f111de 0x2bf430b871511ee))) (q (q (w 0x23e46b0860511ce 0x1b9452f43f39aba 0xfcc1a988fa91ef 0x297c3628b8887e7) (w 0x1bd45b64afd8e2a 0x285e47488e1142e 0xd144e883190fb1 0x2f242888c3d068e)) (q (w 0xbc45584cf0af2 0x4f46298129003a 0x23cc47188c9022e 0x30ac0298d6296db) (w 0x23ac50b8b6d0286 0x357447c860511ce 0x23ec1f988e91ac2 0xfcc4748d5b06a6)))) (q (q (q (w 0xc6c29389d086a7 0x29cc1ac88fa87e7 0x14c1728d5b11d6 0x11f4084888d0332) (w 0x1cc473806f10de 0x30ac0868c53028e 0x16ba302c35311da 0x15a423e81970a22)) (q (w 0x22ac473886f099e 0x23ac03e8077005e 0x23b46ad8c530252 0x18140a1814906a6) (w 0x285e09884ec8c0b 0x2812539c5270b61 0x1a4460d836f0d3e 0x15b46104a0595f2))) (q (q (w 0x2db629085b095f3 0x1c240988b17028d 0x22ac07382e0962f 0x23ac25185690982) (w 0x23b45b68521162e 0x2c5e30288e906a6 0x23d458b8b6f11f1 0x2e2603b8148962f)) (q (w 0x65c446886f020a 0x314c09488ab032a 0x2ec6053818a975f 0x1c1c455886f03e2) (w 0x223417481950332 0x212407d80d901b6 0x50c5d282e500a6 0x23b458b8baf028e))))) (q (q (q (q (w 0x9fc0f84b1786a6 0xba41738b99025a 0x2ef436286cb0e2a 0x212213fc6fd14be) (w 0x2e94437806f01f6 0x2ebc0cb81470286 0x23a457c8b6d111a 0xd5c455856d0c0a)) (q (w 0xd6447d835311da 0x4140bb4353962e 0x23e204cc0990c0b 0xd4e1a98b179aba) (w 0x2ebe0988a5509dd 0x2ef61998bd90649 0x21225e9c073070d 0x11ac1f14bd9856e))) (q (q (w 0x314e03b88489857 0x356e0378127028d 0x35765e089b906e1 0x23c26b0c12f028d) (w 0x50a6b1c8e70c3e 0x1540a34d7181fa 0xec2f181ce9ae7 0x35de09781449aeb)) (q (w 0x35e60a180510291 0xe6a68dc71b1a35 0x1db26bdc76f101a 0x1c1c0f8425984b2) (w 0x19dc3a84d7d84fa 0x96636c82589aff 0x26b26c0c5690b59 0xb940ea8b6396c6)))) (q (q (q (w 0x360e4df8343022e 0x36161df861f1366 0x179a6c3c30f13a1 0x179a6c4c66f038e) (w 0x128426f4d8b8b96 0x363e31d870e9b1b 0x36460828077027d 0x13ba5fec28317f9)) (q (w 0x11dc3574d93895a 0x30b66168bb49b2b 0x118a6cbc1ed0d2e 0x12b4266446188c2) (w 0x1da413c832488c7 0x366655c835f06e2 0x177a6bacae91ae9 0x319c1b64d9b871e))) (q (q (w 0x2f9e5f38ace9b3b 0x364a6cfc4990d65 0x12642e04da18276 0x13dc27d84c09b47) (w 0xdc41848a4089f7 0x172c3704da586ee 0x36a638d86c09b4f 0x36ae266803909a1)) (q (w 0x1ec5444dad8dce 0x36c62908c969b5f 0x2c3a64bc52d192d 0x1b0c2684db38ad2) (w 0x12742df4db589da 0x36e61e8860a9b6f 0x177a34ac6ff0d2a 0x70c1684dbb8c4e)))))) (q (q (q (q (q (w 0x2f1e37f8bc69b7b 0x1da26dfc70519a5 0xde26e0c68f0b1e 0x2c6a6e1c0190026) (w 0xfda6e2c37f06fa 0x371e1bd837d0c56 0x36ea6e4c70509dd 0x36ee1c0837b0362)) (q (w 0x24a26e5c25b0399 0xcdc3a74dcd874a 0x374623b85be9b9f 0x13846e9c1170285) (w 0x375e04381449bab 0x1d324fdc70513f5 0xb426ecc6eb066e 0xe942694da59b4a))) (q (q (w 0xe041bd8aa09bb7 0x13b423584ee9bbb 0x378637d84ec9bbf 0x4fa6f1c6e31449) (w 0x11142694de58102 0x1ec0a44de789a2 0x37ae08281429bd3 0x363a6f6c6e905a9)) (q (w 0x17c2764d8f8dca 0xf742754def89d2 0x37c602e84ee87bb 0x1c3c36386891a89) (w 0x1c526a2c6f90c66 0x1c40a34df38c76 0x6a407389289beb 0x872494c2c70592)))) (q (q (q (w 0x1bc46ed4df780e2 0x37e603981469bb7 0x245a6d8cdb11271 0xa9c6fb4dfb80e6) (w 0x37f6038813e9bef 0x37ba6ffc3d90819 0x246a700c6cd0dae 0xcc45094e038986)) (q (w 0x43c1d284ce9c0b 0x382604384109c0f 0xdd26e1c0171b85 0x382e149821904f6) (w 0x370a68cc66b1a31 0x4bc1ee4dc3925e 0x271e03e89c687bb 0xfda706c4b11bb5))) (q (q (w 0x51a707c37b06fa 0x1bac5e24e1180c6 0x119c2348768978b 0x385603e84089c27) (w 0xde270bc6470e29 0x12d44fd4e1981fe 0x38660868e189c37 0x1b8e38786e31b61)) (q (w 0x36c624b80950195 0x101a70ec4870d61 0xf3c243863d074a 0x388603981409c3f) (w 0x388e038807b06f1 0x12fa712c10702e5 0xaa40654e278a42 0x118e1d284629c53))))) (q (q (q (q (w 0x80a715c131028d 0x27ec48e4e2d83aa 0x1cc1bc82bb096a 0x38be0988e2b010e) (w 0x51a718c4b309d9 0x38be0988e2f00fa 0x2902701c10f1c05 0x87417582e50572)) (q (w 0x24ac47181e90436 0x38ce497861f0c56 0x29cc4e881951a49 0x152c49189390636) (w 0x22442ae85110a7e 0x42427688fd099a 0x12b45e586f109a6 0x2d4a539c1310e12))) (q (q (w 0xbaa4e6c9cd0dae 0x238c0f48e230576 0x349630f862b1256 0x38ac03181311c1e) (w 0x2e9c49a8e2f122e 0x372c2f24e2f8e12 0x38d636486db0bd6 0x245a71bc4990821)) (q (w 0x238c0398dc79b8e 0x51a71cce2306f2 0x3716717891f1b8a 0xdec1bf80e71c05) (w 0x246c07f8e389c07 0x50c5d280e70986 0x3714031837b06fe 0x38e6383892a9c5f)))) (q (q (q (w 0xde4471807d1b8d 0x38bc02881231c46 0x38326e2cdc500c6 0x4b46fc4dc781fe) (w 0x24d437e8ba69bf3 0x2c342614ba79b8a 0x18c63981449b8b 0x31ce1bd837f1c1e)) (q (w 0x13b4280846b1b85 0x12b453984cd09de 0x246a539c1310e12 0x2e9c30b8a7318e6) (w 0x100c5d74a738262 0x17fc07381d5028a 0xdec1bf837d0986 0x4c438486170702))) (q (q (w 0xde2639c62f1256 0x371c2698d09021a 0x245c639891b095a 0x2e9a539cba714e6) (w 0x388c0a34c738c7a 0x38447074dc381fe 0x245c5d386171c1b 0x29cc48f8b1b18e6)) (q (w 0x247a539c37f06fa 0xdf408b813109c2 0xdfc6e24ba786fe 0x246c5d38c7386f6) (w 0x29ce53986f11c47 0xbba692cd251c65 0x1c9c6a94e2f8e12 0x1b643b34d538dd6))))))) (q (q (q (q (q (q (w 0x17fa719c36913ea 0x1a2454c4e3b83aa 0x159c2b4893d115e 0x29d254cc7070aba) (w 0x2a6426e4a75810e 0x2a661bf837d1256 0x45c0ea89f1115d 0x2dec457c93d0ad2)) (q (w 0xdf454e84dd09c2 0x27c654c861906fe 0x137427088af0bfd 0xe041bf837d153a) (w 0x245c32588e2915f 0x192e457861b0c3a 0x18cc54086e31235 0x24d437e864b1256))) (q (q (w 0x192e539892713e2 0x1b8e3258d5f123d 0x13bc3718d731c31 0x247c0988709095a) (w 0xd6417246e38c96 0x246c0988c72915f 0x192e325891f0dc6 0x238a371c087028d)) (q (w 0x185c4938ddd0c8e 0x28a437488fd14e6 0x1264704491f8e2a 0x1894313891711c6) (w 0x192c4918a73124e 0x238a325c91f126a 0x247c49a80871b76 0x51a48fca73124e)))) (q (q (q (w 0x1b7c174492b974e 0x247c707891693e3 0x192c48fc92b00c6 0x24ac30b891e9257) (w 0x192e30b864a923f 0x24ae2a086ed0999 0xb5a54cc1e905d5 0x2ffa639c10f0dea)) (q (w 0x325c4488329174e 0x246c36186ef1272 0x6a463982d105ae 0xdec4978e030bbe) (w 0xacc53989270702 0xca6325891f11fa 0x1c240298055175d 0x224620f85a08c97))) (q (q (w 0x52248dc64b028d 0x50a48fc02f0072 0x1c2458849399b86 0x38346fd8e1894e7) (w 0x189c5ffc143028e 0x24e44718185126a 0x1bf431d8a809273 0x187c71c8d249503)) (q (w 0x2a0449a8bff0c2e 0x24e449383a5122e 0xb5a194cba70652 0x388a49ac2b30de6) (w 0x70c49a43298652 0x34bc22383b49273 0xf7c6994a81880e 0x2e9e38284eb09da))))) (q (q (q (q (w 0x872507c291141d 0xb9a0f2c1e50526 0x128c27042938e0e 0x11b402a83e497ff) (w 0xed264bc4070822 0x182a1dac0390996 0x13dc20c4d258dfe 0x1c146734d33887a)) (q (w 0x1a2437f861299cf 0x370e01d81cc9b77 0x17ec2ff826f03bd 0x37762e58b3c83bf) (w 0x37ee07680f50efd 0x5a571c52115c5 0x353a701c485091e 0xc0c11d4d4f9372))) (q (q (w 0x15c09480ae9c13 0x85a02bcb3505ca 0xb22057c0370056 0x1bc4231493f927e) (w 0x1c04259859488c7 0x383609381408b2b 0x29ea707c0ff09a5 0xc643a04a7b8636)) (q (w 0x11f40cb85b29c33 0xf6c23984f29c47 0x4c42754e398162 0x37763188ddc9c7b) (w 0x1d12501c53f1405 0x38fe18c82c7048e 0xc945de86d91751 0x2ea6381835906e2)))) (q (q (q (w 0x2fe25dec4510795 0xd546a04e418216 0x68c1df85fe9c87 0x4c42774e45834e) (w 0x2e765ce891c9c8f 0xb541878b3709a9 0x289a724c6f5021e 0x6846cd4a278276)) (q (w 0x23645ab4e4b834e 0x237446c8b6e9c9b 0x4b4091883c91bb 0x39462ae87689c9f) (w 0x2af25b2c1ed16c9 0x148c5874abd8a22 0x2c3e2b68b0e9ca7 0x27a24ffc9ff09bd))) (q (q (w 0x12b46ed49e9877e 0x334e2e58cd29cab 0x394272bc43907e1 0x111c1d84e518cf6) (w 0x396e37b8b449cb3 0x397638d85670eb1 0x20f272fc52109ad 0x50c0a4812500f6)) (q (w 0xe3c3128b5c9cc3 0x17ac33683b096bb 0x43c58c4e638bce 0x2b0e3448ac29ccb) (w 0x2b82733c3e90b59 0x2f7e6ae8bc117be 0x424166831b1115 0x232c0d081a501ce)))))) (q (q (q (q (q (w 0x393c0a14d5d9c9a 0x2c4c46d4e698eea 0x185c30e862711ae 0xc6c734888a9627) (w 0x23446ae8e4d1196 0xe9c7274e69919e 0x21c0a28a83099e 0x2c4c5db4e6b9aba)) (q (w 0x232417888db1a96 0x235473482c71cd6 0x6840d288cf1bb6 0x357472688cb034e) (w 0xd645344b1391a2 0x183423683e0976f 0x37f60968dfc9cd3 0xbac03d82bb1079))) (q (q (w 0x1c1c0f48dfd027e 0x391630f8e449cd7 0x235c7358de91c9d 0x232c17888c91c8a) (w 0x393a736cd5d1c9a 0x352c0a18149005e 0x23446ae8e6d11b6 0x69c36084a11626)) (q (w 0x18ac1004e6d834a 0x4fc73580631192 0xa3a0d1c1a10346 0x18ac65c8c6d00d6) (w 0x2322111c2270446 0x68c72782231bd2 0x236a0d1ce4511ae 0x1e643f281a3030a)))) (q (q (q (w 0xb2c163831b01f2 0x146ae8b131cda 0x128446881a10016 0x69c72688cb0d82) (w 0x39a459e4223834a 0x315c6b28c3a844f 0x1a3e3478e1c9627 0x1c3261dcd5d1631)) (q (w 0x19bc681470d8dce 0x1bc41d285cb0bca 0x235c46a86ff0d12 0x1c3446d86210c4e) (w 0x1c6446c8c3b1192 0x1c3630b871b11be 0x232446a8d671625 0x187c315862511ae))) (q (q (w 0x185c3874b1391b2 0x2c4c46d86f70dce 0x1c6c46f870d119e 0x1c6c72d88de8e1b) (w 0x2c6463688c89627 0x68c1b688cf0512 0x3e43cc87e506b2 0x1c6c46f800b000a)) (q (w 0xc6c18782cb01ce 0x232c0d281a1058e 0x2c4c46d870d1c9a 0x87a002c8d10446) (w 0x8ec03d800b837a 0x79c0f18a0f107a 0x28d417282bb0572 0x10320d1c35911b2))))) (q (q (q (q (w 0x3914467868f07ca 0x87c0f4803b11ae 0x1ec09684d9043a 0x232415381a31c9e) (w 0x3934465800505e2 0x2c4c46d871b11be 0x233a0d1c8d10446 0x18dc46b8e450c92)) (q (w 0x232c00282f11192 0x88c58988db1c9a 0x2c6a002c1a311a2 0x36a446f41a3876e) (w 0x30745d4888a8447 0x232c00284a311b2 0x69c0d282231c9a 0xdc2002c0050946))) (q (q (w 0x69416541a7866e 0x88e72688cb0342 0xc841cd88110ff1 0x1c360738b228d1f) (w 0x237241ec4670b85 0x159c2d84005800a 0x114435b8a9c9117 0x1c1c5b248d799ae)) (q (w 0x237e3148e4a91bb 0x2c4e36486cb1239 0x191446a88df119d 0x385c46487150c76) (w 0x233c63088d0919f 0x2932467c00511a6 0x49470d48d1861e 0x1409888d291ab)))) (q (q (q (w 0x1acc234869891bf 0xec1d84a4d8d56 0x19cc3448d4e9637 0x2d961448a789647) (w 0x291261dc4b51895 0x124c2e14a45866e 0x39c6fe8e609897 0x23245d6830f059a)) (q (w 0x68446c81a505e2 0x3934465800511a6 0x50a002c8cf11b6 0x1411180e711be) (w 0x6861ac8a34800b 0x208a0d2c3811055 0xe0441342238702 0x17261c085c89047))) (q (q (w 0xed21c0c3811051 0x1b9c51943b5888a 0x20a62568de0904f 0x300a415c61916f5) (w 0x1be458548c98c32 0x233e37f8c589197 0x3682469c6eb1a31 0x1c2451348d98e12)) (q (w 0x79631b81e491b7 0x34ca46fc32f1c49 0x14e447f4a278ca2 0x28ce30c8cc091ff) (w 0x2eba4dbc529136d 0x43c4f34a358e12 0x2c2e3818c9c93cf 0x3382599c6ff1665)))))))) (q (q (q (q (q (q (q (w 0x1bbc6324baf8d86 0x31663838d9698af 0x2fba632c7051c71 0x1b3c3094bef8c3a) (w 0x1084599460f8c1e 0x1e0629487808c27 0x33e2599c36718b1 0x189c4c24c598a52)) (q (w 0x147c20c4c6d8c42 0x171c5504c9d8a26 0x32e600c8d1e9543 0x2a8266bcbbf1ac5) (w 0x32fc0fe4ce18c32 0x340e2518aba99f3 0x1c3a68cc0051af5 0x20cc4274d1f8dfa))) (q (q (w 0x111e223874e9067 0x1b4c3998d7518e5 0x31ce08787110da2 0x347a699c4451635) (w 0x1c0c6584d1f8c8e 0xec2f183b29963 0xefc2fd45e39bce 0x317a6aec5c71a9f)) (q (w 0x317e26e83f10942 0x1302672c98919c9 0x2a6c4624d638d76 0x170a54dc9131356) (w 0x86a6b2c4990a86 0x218a6bac07103ce 0x23ea6bdc12f024a 0x3c08a4d978c4e)))) (q (q (q (w 0x20e42bf4015802a 0x12fa6f0c7ef1b43 0x346470dc4190a32 0x12fa70ec0050efe) (w 0x3da712c5291596 0x38e6002876f0f2a 0x120a722c23f0371 0x42c5c44e4b851a)) (q (w 0x35c60928d709713 0x11f4726c1990b69 0x15a44ba4e4f8a4e 0x159c4634e5b8ada) (w 0x16c472dce5b116e 0xefc5bd89769cc3 0x84e109814896f7 0x39a643681991111))) (q (q (w 0x39a40ca819710d5 0x1b2c3618a989cd3 0x4c00c88729cd7 0x16f2736c881002e) (w 0x151c2df483d907a 0xd7c5ac4e6f8926 0xa0412e8e0896b3 0x63c0c6817102e6)) (q (w 0x14402a84ea82e3 0x1c842b787589c13 0x39ce40f83ca9ce3 0x39d60a686e306a5) (w 0x39de2d984330b61 0x2d825a0c0051681 0x1454a4b61800a 0x30de0028c36952b))))) (q (q (q (q (w 0x323b7c0050edd 0x143b9400d800a 0x1dfe002877e8ee7 0x1dea3bbc0050eed) (w 0x1452e477b800a 0x1f7e00287de94bb 0x1de23ecc0050fb1 0x143ea4779800a)) (q (w 0x8be002822e8fab 0x288261ec0051879 0x146574a21800a 0x24fe002893e995f) (w 0x2882002c0051bf5 0x79c10e4dfb88f2 0x4145214e7980e2 0x14042d04e7b81f6))) (q (q (w 0x334e3178cd29cfb 0xbaa73fc77b14b9 0x18c43064e81938a 0x23aa741c5cb03d2) (w 0x2212742c9690362 0x19a2743c95108fa 0x171c55085dd0872 0x93c3564e898362)) (q (w 0x1dbc3c14e8b84b6 0x6dc3bd87c49d1b 0x3a3e2ba875e836f 0x1b0442085670ebd) (w 0x4c00b88689083 0x1062748c97d0032 0xc941bb4e938efe 0x1c2409a84ec9d2b)))) (q (q (q (w 0x11142234e97896a 0x1d3c3948552888f 0x1b6453245538e96 0x3a66569860e94cb) (w 0x1b4474dc13105d1 0x4c45394e9d8dbe 0x1fb441a852e94e7 0x2e9c1f184ea8a5f)) (q (w 0xb2401181b69d3f 0xb2448a41b7858e 0x3a863a086b90e36 0xf040ee867f0c01) (w 0x106456f80050446 0xee426e41dd9442 0x144114ea38aea 0x2822752c3bf0782))) (q (q (w 0xf7c3084a098ee6 0x38e2753c70503d6 0x157c56f4ea9819a 0x9a43424eab8aca) (w 0x309c0f18aa69d5b 0x3cc5814aa785ca 0x1c043b14eaf8a5a 0x3a4a758c0131902)) (q (w 0x247c1d84eb3871a 0x2a663838a98923f 0x3ad61d3810d099d 0xe9c267802b0811) (w 0x8140358d2a9d6f 0x6c417886250512 0x3ae60f486149a57 0x34ac75dc2a711e9)))))) (q (q (q (q (q (w 0x25ba695cba3133a 0x18e475ecdbf09ae 0x2b0275fc65d0cb6 0x3afc47a82f10362) (w 0x189c75d4ebf933a 0x37c04d816e9d83 0x5240a1880b0106 0x3cc45187751af2)) (q (w 0x26e210823501ce 0x2e8c75f85111429 0xdac695894d0136 0x196c24c86a89a57) (w 0x26243178ec38cb2 0x1bac3a54ec59a56 0x1832763c6590cbe 0x3b2632e865b1c5a))) (q (q (w 0x1b0c2f28b1b0bcd 0xbc4315806b1d92 0x39b431682a711ea 0x10ac21384210512) (w 0x267425c865d0cb2 0x2624762894d1746 0x3392695c2a91a56 0x1ac354862d18ee)) (q (w 0xaa4736849f08fa 0x3a4432c865b11ea 0x25342158421084e 0x3b161ac89a498ef) (w 0x3aea63bc2a718ed 0x253463b8ec98c56 0x3a0a63bcba3133a 0x1d3c4d04e838e0e)))) (q (q (q (w 0x3b2e32c85110a42 0x3afc4c4862f1d79 0x3a4463b809b1d96 0x109c210865b1a56) (w 0x2e8c1b5865d0856 0x269472d89b28137 0x13641a1835906ae 0x34ae2b389b298ef)) (q (w 0x196432f86ed0e95 0x29cc2ae89b29d7b 0x3afe1a18359134a 0x2692765c31b1145) (w 0xd0c1ac83571362 0x1541f049b192de 0x268475f89b09d9b 0xdac04d895f1d7a))) (q (q (w 0x17941538dc28137 0x196411a86f10bce 0x3b044c486170cba 0x3af6316860c9363) (w 0x28fa75fc1b10409 0x182a767c6f5021e 0x197432d860d00c2 0x243c1b58ece9da3)) (q (w 0x2d7c30a4ed38136 0x3b5632e865b03de 0xfc276bc05f028d 0x1444290897d1726) (w 0xe3c37789a116ba 0x108421586f319ca 0x2d761db894d084e 0x1b845c9c0dd1015))))) (q (q (q (q (w 0x197432f8ae705aa 0x2cbc08388a29db3 0x15e42768d069db7 0x10ac21384210aba) (w 0x18341ff8b5c9dbb 0x341c16f85c109d2 0x15b42bc8edd12fa 0x269446089b30aba)) (q (w 0x2684760835906ae 0x1b2437986ef19ca 0x108432d8ed51db2 0xd0c32e842b084e) (w 0x243c5d1899d06d6 0xb7e769895f0136 0xffe56f88190795 0x26845aec0e71db5))) (q (q (w 0x1c143a582d512de 0x196432f82df0d86 0x257c04d890f06d6 0xacc48742df9da6) (w 0x355204dc2df0136 0x1bbc3a542df9772 0x257a5dcc6590cbe 0x73a087c10f16ba)) (q (w 0x43c16881490422 0x2ee44d082df046a 0x384405421186d6 0x43c6bc814305aa) (w 0x268416f82110de6 0x246a108c36b1772 0x35c4405891b825e 0x108416f82111a0e)))) (q (q (q (w 0x8461b5842b084e 0x3b1c10281b119c9 0x25bc2bc89b31342 0x23040a380630c96) (w 0xd641ab812d134a 0x109c21082f10c42 0xa2475d83430856 0x243c04d899306d6)) (q (w 0x2f3c4d042118422 0x1b0c4b7895f0e96 0x247407380ff01f6 0x29544d2814305d6) (w 0xd641ab81230576 0xb7e1a186590cbe 0x1d2e0a380d70291 0x202c15381f105bd))) (q (q (w 0x26c1b582390422 0x48c096880a8423 0x14c10a81f085bf 0x1b2c16f814705d6) (w 0x267438a86fd0e22 0x84604d82390422 0x52403e89bf1299 0x45c4da895f021a)) (q (w 0x23044b78579174a 0xd641ab8131134a 0x8445d2809b1326 0x8463108eba8137) (w 0x19641d286f10bc9 0x2f744a642158cba 0x10ac21382a91cda 0x19742f2838b0842))))))) (q (q (q (q (q (q (w 0x196c32c86a908ee 0x66429185b496bb 0x10842138e911146 0x29ac5e7c95f0856) (w 0x2d747618215080a 0x179c3548dc308ee 0x196432d82350bca 0xaa473688f50cba)) (q (w 0x856210842b084e 0x1c7c1018e3f1529 0x1d0407a80ed0d72 0x268417885211606) (w 0xc3c1978337121e 0x193c4af8bcf06e2 0x3a4423e806b125e 0x10162158421084e))) (q (q (w 0x8141fd81a916b5 0x29ae32e865905e2 0x2d5445185271c99 0x243c11c8ecf0226) (w 0x2674035847d14d6 0x109c2108e91080a 0x341a089c99d0856 0xb941fb83bf0262)) (q (w 0x6a40ea85ed0716 0x109c21082050406 0x1ac32e86590856 0x18f44a68113029a) (w 0x23d404d8289042a 0x10ac21382a91cda 0x37cc4ce82110842 0x341c09584ec8227)))) (q (q (q (w 0x15742b685671182 0x11dc74885210b5a 0x196c31e86a91d86 0x196421584270842) (w 0x80c0ea82e6842b 0x269410a894d00d6 0xbc432d865f0eca 0x1bac487895f1342)) (q (w 0x1b2436586f30de2 0x267410881130d86 0xa241548e6d1be6 0x26c21584270842) (w 0x4bc405411391ea 0x2622108c74b028e 0x4c467541138226 0x101607f880a842b))) (q (q (w 0x196c04d87030ec9 0x192c0f84a6b8cbe 0x51c2f8823905ca 0x10ac68381310136) (w 0xba25adc421084e 0xb925aec2e703f2 0x43c4d04bcf8262 0x43e1598ccb05ae)) (q (w 0xacc17681f905cd 0x8d4458810e83f3 0x8e40fc82b30d86 0x44c2e685f10136) (w 0x12ac657410f96b6 0x272c26f83bf0596 0x23042bc89b509c6 0x76c17281170252))))) (q (q (q (q (w 0x28cc21c81fd03aa 0x187404d828919c2 0x6c45ad8a6b134a 0x243c47a82f10226) (w 0x4340a4410f821e 0x2d7436587108227 0x8e4087899d0dfa 0x43e15385f10136)) (q (w 0x8e44d08b551771 0x1ec089895e83f3 0x1d9216bc2df17d2 0x1dfc73948b18dfe) (w 0x2d6e3ef8d0094d7 0x2bde17783b715ed 0x202a5dcc0e70291 0x1ac75f4be98576))) (q (q (w 0x18d4316894d19ca 0x10ac21384210c2e 0x262436185e699c3 0x7540d481b10c1a) (w 0x3b240358203040a 0xaa473686590512 0x267415388f505e2 0x197408789931196)) (q (w 0x196c21084270856 0x179c6e185e49a03 0x197432c82351aab 0x1974383860c846b) (w 0x370e08789930cb6 0x3b44405812305d1 0x17a436186cb0752 0x6a40d889890bce)))) (q (q (q (w 0xa246e181d503fa 0x23d4178809b0cb2 0x264c465899d054e 0x253432d865d021e) (w 0x2eac5ff4dc39a02 0x1b0c365860b076e 0x26c44c4895f046a 0x36fc4b78dc31d82)) (q (w 0x26c1538d01129a 0x264c465899d057a 0x8d632d865d021e 0x39b24d8c4ab0d81) (w 0x108414482a919c2 0x43c4c9842b084e 0x15e43b689a49757 0x4fa670c4e30aba))) (q (q (w 0xb7c51d4d01820a 0xbc45d542df9016 0x18cc4c94a3b933a 0x8d447a8a3b021e) (w 0x388c7484235854e 0x26941018579029a 0xaa473688b100d6 0x196c32f8289129a)) (q (w 0x75421584270842 0x4a4460813112de 0x185c47a870705da 0x243c159829303d2) (w 0x43c4c9809b046a 0x28ee08789930c6a 0x28ec30583b719c1 0x4c4094896f1182)))))) (q (q (q (q (q (w 0x197c38382ed022e 0x264c04d865d0cb6 0x26e11a890f021e 0x50a087c14d06a5) (w 0x1745b4423581fe 0x49407f814480bb 0x197c37687489477 0x29542764b698cb2)) (q (w 0x196c3838eb89757 0x4342024ce18cba 0x21c0948146880b 0x370e09482e49b7f) (w 0x39b6122824b0bb9 0xb92739c12b027d 0x6bc1024eb98272 0x2d8e1df8b629d77))) (q (q (w 0x202a746ce8d00d9 0x146439e4ebf81f6 0x4ac2754ec18e3a 0x1b0c36982d29d87) (w 0x14c10681f09d8f 0x37c60308df0841b 0xf8a764c7df10b5 0x1c6c39f4ed180c2)) (q (w 0x196c04d86aa9da7 0x6a41674ed58cb2 0x202c03782109db3 0x1332108cd711712) (w 0xcbc4514b898766 0xe3c55088f49db7 0x3b5430b8b770c8e 0x243c4af8ba31326)))) (q (q (q (w 0x1bf438886e90dce 0x1c4431d89888e23 0xd5c75c47119daa 0x3ae62b385ac96ef) (w 0x202a76ac1090285 0x3b760a38ba50c96 0xf8a76fc1b1058d 0x1c0c57a4ee180b6)) (q (w 0x361257ac65b0cbe 0xab41634d858ace 0x15ac33e87589dc7 0xe3c28c8d0a9dcb) (w 0x3ba63bc884a9dcf 0x802775ca950bfd 0x32942414eed8bf2 0xaec0998102994b))) (q (q (w 0xe5c2ef41038962 0xf2441541338366 0x1c8c51045df83b6 0x1c7427b873c9ddf) (w 0x1c7c189873e9de3 0x2da62a08b689de7 0x167a77ac05f07c1 0x197c3b2876306d2)) (q (w 0x1c0c21584270cb6 0x5441804763934a 0xc0628f85b482a3 0x322a77bc35706e9) (w 0x322e32d865f0e06 0xdd2712c4a31c49 0x2e865d08ef98136 0x25bc0988d711db9))))) (q (q (q (q (w 0x35ba6b8c1f91742 0x2e940a1864b1726 0x2e4e0988709028e 0x3fc4518eaf12bd) (w 0xbc2674edd81f6 0x1dfc22c84189df7 0x9c21b851b0ec2 0xb3c26084dd0d72)) (q (w 0x296c08d81190592 0x193c2bc84a3136a 0x296a327c0f3125e 0x170c200894d071e) (w 0x1b8437587471312 0x45425a82bb169a 0x4c40a38ba50286 0x3cc327896f0e12))) (q (q (w 0xd5c451830f1182 0xdd453c83770686 0x243c04d865d0cbe 0x10065b4895f1ae2) (w 0x2682327c5491b9d 0x3b2a32fc4011742 0x192c4058edd01f6 0x4c40a38ba50286)) (q (w 0x10044d0865f12de 0x3832200cd71121e 0x14442de465f80de 0x1006200897c8e8f) (w 0x3cc3b0cb8f0b79 0x3bdc451895f0b46 0x10ac213864f16d2 0x13643aa809b0cb2)))) (q (q (q (w 0x257a327cd71121e 0x3ec07f88a30fba 0x2e940a380711016 0x193c4d082d70286) (w 0xb5e6b8890f021e 0x2e4c3258be91531 0x4c473a8ba5028e 0x100408782d712de)) (q (w 0x2bd44d242d792fa 0x127435742d785ae 0x7e639a81f88803 0x276a327c6b50bf9) (w 0x1c1c17482df1b22 0xb9402b805903e2 0xd5c0948191031e 0x8e621584270472))) (q (q (w 0x8e23eec06b07f1 0x10ac21385a50b3a 0x16ca497c2d709b2 0x29e423b88a3032a) (w 0x3be463b89a10d5e 0x196432d892f1182 0xb5c4d285670136 0x253432486aa925f)) (q (w 0xedc6708993135a 0x3be41a189bb153a 0x26c32c865b125e 0x24be16b89a50ace) (w 0xb5c26c85a50ec5 0x17f23b1c92f0eaa 0x512497c26b04e2 0x2c34164497d821a)))))))))) (q (q (q (q (w 0xba448782ab13b7 0x25bc098870919d6 0x3b6c1b64af58ec6 0x2da616b809b0332) (w 0x196c5b48d950b65 0x196e16b809b0cb2 0x84632d82111101 0x2bd232dc76312de)) (q (w 0x8544874b698686 0x267447a8b6905e2 0xd0c3b1896f0e22 0x25bc1a18210842b) (w 0x379444042118ec6 0x26241db882a96d3 0x1c444ce864309de 0x2e3c76884ee971f))) (q (q (w 0x2c3416681a9043e 0x75474e809b084e 0xb7c03d82e90556 0x7a44c9870903ce) (w 0x1d8c4b7813105ca 0x854108890f0686 0x26944d989a08423 0x196c108835903f2)) (q (w 0x856290874083f3 0xd644d28aef13b5 0x23d4178821115ea 0x1c444ce81f9121e) (w 0x196e3b1896f0262 0xaac5778ec505d1 0x23047118b688e23 0x148c5f8894c91eb)))) (q (q (q (w 0x228c4af8b8f1312 0x414086821f0bda 0xb7c4c9807b0072 0x7540f381e90d96) (w 0x196417282e91d3a 0x1c2416b809b0cba 0x13cc0188c3a8cb3 0x7a44e18ed10186)) (q (w 0x388c4408081042e 0x168446086e3129a 0x109c32c835906ae 0xb5c2d2809b0856) (w 0x1ec09f42178e12 0x1c2417281e705be 0xb7c1ab88f485bf 0x6a410b8dd7129a))) (q (q (w 0x1c4416b8b0d059a 0x8443b1896f0e12 0x4c432d81f9121e 0xdda0fcc76312de) (w 0x26e0fc830f0136 0x7e62028dd707c5 0x27ca108c56d1349 0x41475f4217871e)) (q (w 0x84610888c085bf 0x25bc16b8c711822 0x842202c09b0ec6 0x157416b8c8b0472) (w 0x16c0c642398136 0x322c51c82108cb3 0xb7c108c55d05ae 0xb7e11c81430136))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,8560081978854747472005),(6,1805979735667294212),(9,1053962173398220933),(10,954862087519248519),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,62871669684270893469147278),(25,68916889132202542184505492),(43,113262449524879),(46,1368199),(76,990895283725639813),(77,1925214),(78,67102983763327300746215558),(87,792726454291046533),(129,117108659953811),(135,15100870713),(136,846776247090651269),(137,14295302277),(153,3837377684775725506565),(166,15099961385),(168,46857761528237877659098425386554589202),(184,579423041885830131666939723924),(186,8117414171977157157004),(194,2040021),(208,17114218646),(209,109411541114962),(210,222108194734179),(211,16980099229),(219,16616688734915021052845882554951286790),(220,10773348927599370608644),(238,6378185219093369466771746161303119284288754260086903527538709),(239,88859885128367218314510342),(240,1324114368627269638),(242,127005338443912),(252,581901339557997396716390891654),(262,1035925232752582793),(264,129203958767711),(265,128104447385748),(266,563017030140862524),(267,3837377677628765970468),(273,218259904036963),(275,4990047236500344315685011329433734),(279,1806001728584532012),(282,14295416979),(284,1925288),(300,631423777164660390964994629766),(319,140204444205224),(323,8781442908838572581009),(329,127006345150630),(344,1842004136921817106),(346,1139539363887489192),(360,103366241058964),(363,1925216),(365,16980025492),(367,15771869334),(368,1302676),(369,127005539614855),(370,12752044182),(374,135252682383510),(384,436895898468458528),(402,128655545450653),(404,67),(405,1139539361270186141),(412,68725651431484),(414,139100368904340),(421,174830805049374),(422,12818825246),(424,128655679651999),(425,1376296),(432,74357940971349493784166548),(444,80273342496835),(448,216060880781411),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(460,11953868503918762827780),(461,11953940561512800755716),(462,11953940565911115702276),(472,954875284611965060),(473,1026932878649892996),(474,125359158239381),(485,12027736546106405347334),(486,12027736550504854511622),(494,122060220784775),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(505,572025878662783005),(506,11141374102),(511,2150187984958800258232302042628102),(512,1071986468787191953),(514,15772065942),(524,15053020595190753755202),(526,112709740839044),(529,113809252466820),(532,120406322233476),(534,136901815607429),(547,139101979844796),(560,38387453479846891496267846),(561,1031445275377049801),(603,981902380739747986),(610,9076834016644946075816),(615,120960574849172),(619,50583374045204),(627,122608969900183),(629,122060220711062),(632,15100272733),(637,52232909922324),(651,572010485097168925),(663,2150173130585465956269840052797468),(670,1139531116677685405),(681,626471413061271037147977580700),(682,1135030266232471708),(685,1747456585514975276),(704,2555846082063747991168796903096350),(714,140202431144134),(740,213861857525859),(745,37782953708079925550268453),(751,4464575992130506661895),(753,604185166959516967586600624276),(756,1062977070777794724),(759,855787294636171401),(770,990895282651758725),(775,1071984270166769830),(777,140203236368585),(805,14429528199),(807,554003234286264358),(812,8191250672474398048391),(815,87421107708039),(819,1639370194458083372),(820,1639378441399271468),(828,1135037413527748780),(833,1648386740300070990),(834,1648378493358686254),(835,1648386740299874350),(839,20605062363815210379107702907263483908),(842,9408884439714182586569),(844,1144045712428351662),(881,13490266262),(902,120960573808661),(906,2040040),(907,12950091770787864870978),(914,14352134411077055889466),(920,74357940935341591244529842),(921,117112082825397),(931,15101313117),(933,1204360),(935,139104060407996),(937,1098977826827378836),(944,1013431967788212244),(945,1925207),(948,140203706269886),(949,9298185943824139460677),(951,1751936540138848260),(952,1121531005711491109),(953,1769950938648330244),(954,13490167941),(955,1787965337157812228),(956,1751958533056086060),(957,1823994134176776196),(958,3318039),(959,1842008532686258180),(960,563007134804648013),(962,3252489),(963,3350793),(964,3285261),(965,3318029),(966,3350797),(967,3186959),(968,3318031),(969,3350799),(971,3252501),(973,3318037),(974,3350805),(975,3186967),(978,139104663568468),(979,3350807),(980,3186971),(981,3219739),(983,3350811),(988,3318049),(989,3350817),(991,3219749),(992,3252517),(993,3285285),(995,3350821),(996,3186983),(998,3252519),(999,3285287),(1001,3350823),(1002,1769972931565568044),(1003,1801471740275482642),(1004,1783483730447679532),(1005,1819486138784964626),(1006,3837283095438648746001),(1007,1842030525603495980),(1010,3285297),(1012,3350833),(1013,1751932144374407186),(1014,14352044320389790793794),(1015,14499618272979467206722),(1016,14794766178158820032578),(1018,3219773),(1022,3350845),(1023,3187007),(1028,3350847),(1029,129202415255684),(1031,3252549),(1032,3285317),(1033,3318085),(1036,3252551),(1037,3285319),(1038,3318087),(1040,14942340130748496445506),(1041,224307217989731),(1042,572004987136368662),(1043,1121517267924459668),(1044,1121518367436087446),(1045,544992186539229222),(1049,2990417),(1054,15101296847),(1056,544472392338743929706584993514618278592562),(1057,15053110685878018850874),(1058,14905536733288342437946),(1059,80273342496875),(1060,756685010740740136),(1067,1026900988382969956),(1070,900800198816596040),(1071,954843394345042004),(1072,1134987379439861884),(1073,1143994578694602878),(1074,963850593599782998),(1075,1035908187637710950),(1076,1008886589873487968),(1081,657604719426961424),(1093,572010485164728352),(1096,9371954918370355814558),(1097,4612172464368527310884),(1111,17114120342),(1112,1148555359906750654),(1124,544996034964398118),(1125,1121527164670107874),(1126,810728206269186100),(1127,140203236540585),(1128,139095536541757),(1129,139103590383803),(1130,127008023060627),(1131,4685909891720273322016),(1132,118211795796103),(1133,118209446748295),(1134,1071984270167023791),(1135,120958427046042),(1138,1053969319149797526),(1147,17114800357),(1151,139102919499976),(1164,17114833130),(1165,1761415),(1166,1035946125889519784),(1167,116561924391109),(1168,77078356115912076605759638),(1170,32644834507256671550906388),(1172,567040920524285304744024907826),(1173,1139534415078768836),(1174,3984965149812410720297),(1175,468430992672546863),(1176,31435797858561011640344617),(1177,127008694149255),(1178,125906229428372),(1179,69827377872958),(1180,125906229469332),(1181,1026930674324283433),(1183,17613609731753707957505723450309787652),(1214,117108055801989),(1238,463922444504809545),(1239,463924093772251215),(1240,549493036447842323),(1241,69827377741886),(1242,51682885672982),(1243,68726255427661),(1244,140203437580460),(1245,69825297276990),(1246,1031448024021803144),(1247,463922444504735766),(1248,1117012568181407864),(1249,113260906135695),(1250,1071984270166614182),(1251,125909182521477),(1252,8302039248048467902494),(1253,51682885394454),(1254,140202833797270),(1255,2039989),(1256,69827377725500),(1257,954846142989500446),(1258,1013428127551529110),(1259,135802303979668),(1260,9002970490153102114949),(1262,1067452076055625780),(1263,1067469668241670228),(1264,134702322122872),(1265,495453140528439366),(1266,1148557009576755388),(1267,990909028157669508),(1268,463922444504834121),(1269,1148505326489878670),(1270,140204712886453),(1271,54407196473381263413510174),(1272,135254091743382),(1274,140199679221910),(1275,73753182891143743537709225),(1276,118210252128406),(1277,1040449725517078678),(1278,16980582646),(1279,572017632124526614),(1280,12752224425),(1281,9003024534998502449353),(1282,9408979023553902756030),(1283,8412724170455587283040),(1284,2435105338364073656324),(1285,2040009),(1286,81919253839900),(1287,128655344148649),(1288,990909029768831124),(1289,1540265),(1290,15101296841),(1291,135254830145746),(1292,136905640345652),(1293,139103590645948),(1294,1143996227424780340),(1295,1148553159809417388),(1296,262470492037476332793191841836),(1297,1148549312323993772),(1298,16712106199),(1299,15053034108739421585474),(1300,2040052),(1301,1103491867922202676),(1302,135251876823103),(1303,139104999932085),(1304,17114202271),(1305,544994935452770340),(1306,14430027942),(1307,104464947265671),(1308,11342700679),(1309,118211795378312),(1310,13221683332),(1311,134153036538004),(1312,1053947328648847525),(1313,1116972980930379896),(1314,16980222109),(1315,8523301094991663906948),(1316,104465350074518),(1317,806175123181961236),(1318,9372008966515296960686),(1319,47834460618772),(1320,9076838540037124833391),(1321,69825498669118),(1322,14161330326),(1323,7010478902823754031246),(1324,140199679279254),(1325,3136252770294392332308),(1326,1819512527466643500),(1327,17114800372),(1328,1144045712428294318),(1329,1053966021823094981),(1330,139104060407987),(1331,1044930232648499336),(1332,1556649),(1333,252563344724350999821138575364),(1334,711649014467035166),(1335,118207634505758),(1336,2150183033198643116711202311913476),(1337,14899929301),(1338,13490266278),(1339,139648111247486),(1340,16979984541),(1341,563017030140600349),(1342,1212425),(1343,13490110609),(1344,71637415128354257066598598),(1345,121504424476732),(1346,12617900199),(1347,10067443733),(1348,10537205893),(1349,9371954918370892693659),(1350,628941247698974383220349649038),(1351,373831758179115028),(1352,274854729019115366590001463342),(1353,1148557009711120606),(1354,2150190453584585897409895756611588),(1355,9002970490152766119957),(1356,127005539770518),(1357,1134976383651840030),(1358,572010484829143110),(1359,1098977826827305021),(1360,3837386693623106936873),(1361,138001528119390),(1362,31435797804513967284232230),(1363,9408893424369824768150),(1364,69827377856604),(1365,436895898602479645),(1366,3726683702386955296809),(1367,1917085),(1368,8781695134059420057773),(1369,130857454665901),(1370,76171108339870595209101516),(1371,140204578291884),(1372,128654672912541),(1373,454914145604223049),(1374,130306959974522),(1375,9187541525778134745284),(1376,3394583746320766631956),(1377,631425590996300850455075225772),(1378,8191210155471250104470),(1379,103912238432348),(1380,8412616116498780954676),(1381,563017029805252677),(1382,136349576364152),(1383,134153036538020),(1384,604185469855126720987356520598),(1385,8634116660276118233255),(1386,105011884277870),(1387,1026930671908069381),(1388,9003056068993060470853),(1389,563009333223923732),(1390,4612172464368527114300),(1391,14610298737421724516418),(1392,128655545508014),(1393,563003285440069692),(1394,3136252768095167610900),(1395,1098981675319574661),(1396,1098977826827509908),(1397,8117414155483744444549),(1398,108307600261140),(1399,69825297104947),(1400,436895898602676292),(1401,436900846605959197),(1403,74356280566222827522080855),(1404,572025878662602781),(1405,572010484829167686),(1406,2089209),(1407,8560320698775009263749),(1408,68725651243059),(1409,4612100382582213353492),(1410,936843839980814476),(1411,9224480056518695886995),(1412,436896998315434013),(1413,1148557008905683125),(1414,1228821),(1415,572010485164269597),(1416,1108007568553975958),(1417,134705611202728),(1418,10067542025),(1419,11275305000),(1420,13490266260),(1421,954875284611965093),(1422,436900847075696657),(1423,563003286043729937),(1424,1071984268556165296),(1425,1148557009107108071),(1426,1098996520874180756),(1427,136901949800607),(1428,572025877857533981),(1429,563017029335293981),(1430,1044962122311188646),(1431,562997787881611284),(1432,562997787881807901),(1433,17114652847),(1434,113260906021007),(1435,121504558719036),(1436,4612235513113438691357),(1437,4058752127208035762198),(1438,1044962122311188649),(1439,562996688168656916),(1440,2150128559605231334346751075393563),(1441,1013420430366113928),(1442,16712122581),(1443,135256373444774),(1444,140203437301910),(1445,1071984270032773325),(1446,14430027923),(1447,1148546560659202196),(1448,1062976519612530855),(1449,140204511600855),(1450,103915996954748),(1451,1917109),(1452,1148555360443572383),(1453,33551602663459632861003820),(1454,9076834016644946051240),(1455,135253286338695),(1456,314470321470415540720478142508),(1457,3837386689776091471910),(1458,16979828785),(1459,9408893443614701092999),(1461,1108011964117090454),(1462,563003286044188704),(1463,2072810),(1464,3800484189480675614761),(1465,15704916125),(1466,15101255887),(1467,14429765791),(1468,15705014431),(1469,564568361597418515463387291686),(1470,15101313231),(1471,123709488234655),(1472,15101173917),(1473,123709756727453),(1474,463918595878494230),(1475,463918596079820822),(1476,604183656060510382628976263300),(1477,680113368560476191),(1478,9076838540034976899143),(1480,2072825),(1482,105011884302430),(1483,122608365330557),(1484,1148555359571206322),(1485,9372081014208897974367),(1486,1049456924771631272),(1487,135251875913751),(1489,2040039),(1490,1228933),(1491,1040453574142902404),(1492,17114677405),(1493,1108007568553590934),(1494,1917116),(1495,9335165015761937146024),(1496,7010550965365929853073),(1497,15705014417),(1498,17114218662),(1499,2089129),(1500,1114133),(1501,9076843046387409870919),(1502,12027736547755672788998),(1503,1035937873579024425),(1504,1482925),(1505,81919790997589),(1506,139105000005820),(1507,140204511650014),(1508,572025877991768095),(1509,118211795779765),(1510,1148555360443285679),(1511,14429962406),(1512,69521056619354309393874973),(1513,950370032092782724),(1514,9261364533069014925476),(1515,10134519894),(1516,6678527591384127406120),(1517,1013430327111630998),(1518,3837283095438514528273),(1519,17114677429),(1520,1540159),(1521,69827377741916),(1522,9335115476717939490980),(1523,9003065055299044286641),(1525,135251876823175),(1526,7822131125819338842196),(1527,463926291520102436),(1528,454914145604149268),(1529,4058752127208035786790),(1530,8191210148874180280465),(1531,1433750),(1532,1031423832416747653),(1533,1148555360443285615),(1534,135255970693295),(1535,47834460635158),(1536,9335183033458511675542),(1537,495453140528439334),(1538,127006345175190),(1539,74357940935336641697374386),(1540,122057536037014),(1541,136901815607460),(1542,1148546559988039830),(1543,463926292795432998),(1544,17114243222),(1545,1148553160883519665),(1546,134152566751389),(1547,792725353370058887),(1548,128654673019039),(1549,139103925936302),(1550,562996688168853533),(1551,1135011022027219100),(1552,563003286043746333),(1553,1013430870961266750),(1554,83019436843093),(1555,1148546559786713238),(1556,9002970490149545255045),(1557,1035950523265114246),(1558,1148553160883159206),(1559,9076870068535266418886),(1560,74961222798610191639552029),(1561,16577634437),(1562,1013420430365892744),(1563,17282012711237326575327518455906025508),(1564,8486403092793753395252),(1566,119989355976491107170304004),(1567,122407650373614628820762655),(1568,9371972920119111884869),(1569,1044945624603099268),(1570,9371972920119112179817),(1571,8412616104406569263134),(1572,8412670170691841892436),(1573,15101296845),(1574,8412616116501197168692),(1575,9298185943824139755625),(1576,1148546563343458440),(1577,6198763614035793461288),(1578,98966181019700),(1579,9335079442970970595496),(1580,68725181653069),(1581,140203236565161),(1582,1441967),(1583,40545916528959928319303275651009159238),(1584,16711868629),(1585,1148557009710989502),(1586,571993285661066193087746924678),(1587,128655344148625),(1588,12617908287),(1589,436899747496984607),(1590,1035953266741813289),(1591,135251876896918),(1593,9187577555123835412648),(1594,53332421550148),(1596,572010485097603104),(1597,5963285945831437115445043953696774),(1598,4501496501875354673202),(1599,8191210140077483237511),(1600,1144034165945630846),(1601,140200350449823),(1602,572024229194063903),(1603,16912310332),(1604,14314948152665208881180),(1605,17114685662),(1606,8389484636),(1607,968387732626989206),(1608,68725651243067),(1609,68725651234845),(1610,69827176046639),(1611,72241878047169870420320452),(1612,69825296998447),(1613,11216192405648418635792),(1614,123314344747336099095494722),(1615,37480722203628425615786028),(1616,6087893949474475917320),(1617,3984965149810598518789),(1618,262472305868950137102397882384),(1619,262470492148165809933201719312),(1620,9076838537839242789065),(1621,1040453574143418569),(1622,1639378441399271473),(1623,25390246441303524251942918),(1624,140204712902815),(1625,1148557009711063262),(1626,58830852235300),(1627,17114579125),(1628,8634058124478226407589),(1629,68725651152941),(1630,468430992672219143),(1631,468430992873758767),(1632,486445941273698340),(1633,103915996545052),(1634,1148545463832150192),(1635,486445941273698372),(1636,980480551227314684194674253890),(1637,16980025508),(1638,468429892825489444),(1639,8523702366),(1640,140203236507838),(1641,9076870067985376272585),(1642,8560194582591139094664),(1643,1035937876733272169),(1644,3837359659931050491912),(1645,108312969494662),(1646,549495786166698034),(1647,1807992606000289103894),(1649,31434137529985090864611333),(1650,1026940575633997924),(1651,1040449725718405270),(1652,572025878662856735),(1653,118210252152982),(1654,1148544913002537129),(1655,105011884277854),(1656,572024229395554366),(1657,69826370846779),(1658,131404458352762),(1659,70730204196258027646017668),(1660,257522661737708704190003724324),(1661,12752224429),(1662,1148553159809400991),(1663,269902968788186869195566759980),(1664,86321730224261),(1665,454914145738465353),(1666,1108013067185963183),(1667,981902380337037398),(1668,118211594494087),(1669,50583642480708),(1670,1148553160614985900),(1671,12752224401),(1672,116004651442244),(1673,1040449725382860936),(1674,1117012568382709880),(1675,73752887671172173986431108),(1676,247610980104290664207699984388),(1677,38388006931716396070641746),(1678,9372080983420290474079),(1679,16712106153),(1680,122408425186410819356295234),(1681,119688342092277903713206338),(1682,9408911461862038323398),(1683,15704998065),(1684,851249055224471620),(1685,572025878663061566),(1686,8560226111637156855941),(1687,1044949476249747589),(1688,7674750867053080666247),(1689,995412079304810661),(1690,69827377872990),(1691,8117490733720443977873),(1692,936844940431990924),(1693,32946918275626545650696196),(1694,2211030262614319319231187575676989),(1695,468430992672694351),(1696,1107989973884592297),(1697,9408947490108965724358),(1698,17114800359),(1699,1076486768202145926),(1700,1035950524204638342),(1701,1121513419298078868),(1702,122601385640006),(1703,4058752127208774099017),(1704,7416406361532837953576),(1705,140204712960220),(1706,604186074354943536044875022504),(1707,13490364549),(1708,139105000005852),(1709,10671497351),(1710,4058752127208975425609),(1711,1761428),(1712,14429520007),(1713,54432000286740),(1714,123709353959581),(1715,140203437908145),(1716,2089136),(1717,1035941177416278153),(1718,121508719468666),(1719,609136020865038158979241525385),(1721,13355892871),(1722,127554691563655),(1723,118207433212039),(1724,1212551),(1725,1144032512986611838),(1726,1112481478145597574),(1727,76473782561666368001245357),(1728,436899747228942367),(1729,31435871762645741338148927),(1730,38388007003775089955758153),(1731,103912372674652),(1732,9003056068993060610221),(1733,9003074085041173471396),(1734,116004785676310),(1735,16712122597),(1736,86321730297989),(1737,1108003720128938134),(1739,9371702663459204046949),(1740,1148546562739396765),(1741,3837377684775725768740),(1742,1053946779027325073),(1743,1062977070509400240),(1744,118479379334138030998536222),(1745,15101313225),(1746,1053945679045681300),(1747,75566940623003906559590578),(1748,572025878730129458),(1749,1098999269653364869),(1750,1121517267790217349),(1751,11342684293),(1752,923334691171475592),(1753,436899747228540957),(1754,67103500524395383366008980),(1755,123709958094993),(1756,74357719601440902302261449),(1757,1148545463832068262),(1758,1031427680908943508),(1759,13490266271),(1760,140202833731774),(1761,12752044191),(1762,82469077008452),(1763,125908377215123),(1764,1040449725517054102),(1765,1067452079008948356),(1766,69218862391226615509000252),(1767,139104060407965),(1768,123709958094929),(1769,1212439),(1770,81369699598406),(1772,1139548160047939741),(1773,1031441426750709908),(1774,127008962560169),(1775,1108003719927685270),(1776,2555846082366163931527589801771038),(1777,16980582615),(1778,92918800089233),(1779,1098995421161300116),(1780,11342610565),(1781,10537320581),(1782,1121499673456427156),(1783,1108007568553951367),(1784,1108003719927357575),(1785,2040037),(1786,11342626951),(1787,127554691580039),(1788,1646727),(1789,17614238560735380151456110419145769004),(1790,11342610567),(1791,8560329692229227577479),(1792,138003609215111),(1793,8634089656273023344775),(1794,16980025513),(1795,1031445275242733749),(1796,122060220211335),(1797,127555094257828),(1798,87421107634311),(1799,1098995421161226387),(1800,1228809),(1801,140201759989950),(1802,936859236700815493),(1803,2039977),(1804,563017029805056045),(1805,8275532635339373413657462557933634),(1806,1393940871248812579427992966671942448186441732),(1807,1031442526463713481),(1808,110510986133639),(1809,436900845800644625),(1810,563017029469773901),(1811,563003285440184388),(1812,114358941221000),(1813,1761416),(1814,6161680925769783910408),(1815,968378385436033174),(1816,1108007568822427798),(1817,1148553159809163414),(1818,70126147096801536703266948),(1819,1044958822098567304),(1820,19949194611137382822494212),(1821,752158319288533062),(1822,14899929286),(1823,4612100380382988746797),(1824,125906229543045),(1825,135251877028009),(1826,10773348927599706152964),(1827,135254360342726),(1828,64383048409795006278131837),(1829,831924723608170158329017245737),(1830,436899746758762513),(1831,563003284634443793),(1832,140200484135007),(1833,436900846605951005),(1834,1031442526463664276),(1835,4021858626415561875526),(1836,1067469673342738564),(1837,1144031963700273247),(1838,572025879535558743),(1839,563003285574426644),(1840,9371909846632638414880),(1841,604184865318429938479321612420),(1842,117111478722729),(1843,3579091739247060246597),(1844,711654512695975969),(1845,134705677934742),(1846,468429893160902701),(1847,123709957972125),(1848,69826371084375),(1849,118208171507848),(1851,53332622811168),(1852,127555161366663),(1853,1116979029250982008),(1854,9371954918371362455710),(1855,262463237744553761983627837444),(1856,9076870068535265902742),(1857,130857387729065),(1858,8412679160296561352741),(1859,9298059812248247607377),(1860,901257829137551587253078556713),(1861,1071984268623061157),(1862,21763099804354644795244548),(1863,572017631654699070),(1864,1008926177124515936),(1865,262470492037476332790507159556),(1866,128654673035421),(1867,14899929235),(1868,589330189420618157237992784041),(1869,135254360178866),(1870,14430134462),(1871,67103316016415098771914884),(1872,76773430936396023015604244),(1873,572004986935435337),(1874,2028486098790218399601680219283477),(1875,8560329705974398263431),(1876,19949194611138482535448580),(1877,119687567288493311217205314),(1878,1648378493358686257),(1879,4612068857384821760029),(1880,67103426737415239834312830),(1881,17614096571487847391846150224063021060),(1882,120960574890117),(1883,8117526773515532419205),(1884,572010485164728400),(1885,31434137584033785293373445),(1886,9076870067985376362662),(1888,68726725238869),(1889,122060220711071),(1891,135802303979684),(1892,1652879341253935148),(1894,963883583378350217),(1895,14295728309),(1896,1035941177416278183),(1897,69827377856572),(1898,14295474326),(1899,13355778183),(1900,743126927623495700),(1903,3726512549656854413353),(1904,1035941177416278159),(1905,270248416993779748),(1906,572024229798355023),(1907,563005484866117705),(1908,1643872141999194156),(1909,144297005627753958997277645950011090026500),(1910,274854124593013466932936212488),(1911,2576170584953281332432423753203756),(1912,68726725271643),(1913,68726724976693),(1914,963883583378350231),(1915,1441951),(1917,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc0f486e307c5 0x230425083571b86 0x322c4d2856d1556 0x1d8c4b784270e12) (w 0x8e416b809b0aba 0x101448782df1146 0x84611c809b0422 0x1c146fa842703f1)) (q (w 0x257c25684eb09da 0x1d8c4b782390422 0x3ac20fcc09b0aba 0x4bc092880b0aba) (w 0x15b42158421084e 0x4ac16b809b1182 0x26e3b1896f03f2 0x80a0fcc0f50eed))) (q (q (w 0x8461e58043009a 0x137411cc04b1d51 0xb5e19484a3136a 0x6ce00f81b30409) (w 0x138216fc5931961 0x1f5c360440588ae 0x1a1a210c657045a 0x7d4601882b08b2)) (q (w 0x214442d8cad1466 0xe6c70d41f5997e 0x6b45b04427902a 0x34d2215cc0303fa) (w 0x15d426e859388b2 0x1fc441b85308cb7 0x1c463838cb28cbb 0x1d8e28c871d0e81)))) (q (q (q (w 0x207c20c8ee70795 0x202e1ca84be8fe3 0x2662440cc111151 0xcc41a689e5180a) (w 0xbec3ed48a38dde 0x1c1c1ab82ec9183 0x78247ac997118a 0x243e100820504c6)) (q (w 0x15dc27081171145 0x8024a6c4570aea 0xcc462b495f809a 0x6e411287da92df) (w 0x1d4438c87589313 0x264e38f873e8ea3 0x6e4101822103c1 0xdda4cec90f1c8a))) (q (q (w 0xfd446249a18662 0x211642286c0934b 0x1dec3e587c51339 0x391410149db8ee6) (w 0xfb468c49f38402 0x1c0c4cc4af58042 0x24525b4c2eb0e0e 0x22b4489890705be)) (q (w 0xc8411787f8971f 0x333c22c8a20845f 0x1f6a5c9c37d1a6a 0xccc50f4ba18ef6) (w 0x389420c4be999fa 0x30ee2b785750e36 0x11743e585fb121d 0x8141318a210faa))))) (q (q (q (q (w 0x9c45c94c718402 0xf2a5c9cd351366 0x1dfc40c80d319ba 0x1c6c22c841915be) (w 0x101a63bc04b1a6a 0x2182645c6350932 0x50c0a380fd00e6 0x32b64b7876b1aae)) (q (w 0x32b2659c96f1301 0x33862e689b5022e 0x33844838a151591 0xcbc0194ce18b9a) (w 0x35c64408033820e 0x24526cac0331135 0x31dc6b8888f1752 0xca46708b2f0a32))) (q (q (w 0x144426e89b5022e 0xe5c2e684c1086e 0x26c25184c3071e 0x34c006842098ef) (w 0x31dc32b86550d82 0x12c2618329072e 0x10864da84a309ba 0x2b7c3de87cd1339)) (q (w 0xefc4ce4c778fda 0x1f4c3e38a7107da 0x41c19e4ce18832 0x1ef43e9899c867b) (w 0x27ca6b8c5c91046 0x13e436085f71c22 0x1f1c25183c514e2 0x375e21b839b102a)))) (q (q (q (w 0x35c436084f918ed 0x69263bc9db01a6 0x13e41e586c1103a 0xee4749481d882e) (w 0x17dc4f94e1b8722 0x13e440a86c10f8e 0x3464538839b01a6 0x2d5273ac04b086e)) (q (w 0x286a758c37717ee 0x240275fc9810662 0xa247588907142a 0x39d4758c027040a) (w 0xefc4da8511022e 0x39d625184dd078a 0x13e436085f51ce1 0x8457a8a7101a6))) (q (q (w 0x10dc1df83c51cea 0x26d425184dd0096 0x1f243e3899c9ceb 0x3ac41cd880d102a) (w 0xe441dc8c768f93 0x144408b84a30f92 0x39d4708804b086e 0x26d425184dd022e)) (q (w 0x26ac3668a2e8f93 0x39d61598c1105d6 0x39d673a88af1229 0x2a6c5c783bf1145) (w 0x1dbc40981190736 0x9c72287bd0f8a 0x45c19482030402 0x375c4514eb18096)))))) (q (q (q (q (q (w 0x34c08c8a9b171e 0x3ac401083ed15ea 0x45c1948e7503aa 0x1f2402584370a22) (w 0x26d425184dd0652 0x9c77683ca8f93 0x2b7c67088190722 0x13740258d3508b2)) (q (w 0x3692451c9b50946 0x220408388df065e 0x2d2444748df8136 0x237e04d88df122a) (w 0x144408b83291146 0x1f2428c89b5086e 0x116469a88de9147 0x228c01083ed14e2))) (q (q (w 0xca43e48b2f0a32 0x130c21b8511022e 0x26d425184dd0982 0x1cac52047c98842) (w 0x28bc4d082d306e2 0x228459f899f0662 0x1b0437982ab182a 0x195c32a890d130e)) (q (w 0x130428884210f92 0x2882169c09b0946 0x22a2210c3c503b2 0xbe4360472b867a) (w 0xee41f68c768f93 0x10dc25189ad0722 0x18bc20548a38096 0x221c4cc80830936)))) (q (q (q (w 0x30da4d0c98f12a6 0x19fc5b0842b035a 0xd22215c5c70bf2 0x10ac601875f03b2) (w 0x34c08c86c10e46 0xffc404877f0b8e 0x144c02584a3193a 0xcc602889e8857)) (q (w 0x26bc22c8e8f0686 0x128c26e81170856 0x2d262e685230a22 0x239436582550ea1) (w 0x1c1c1a182e906da 0x26bc22c890b1d1e 0x128c26e81170856 0x148c44783370a22))) (q (q (w 0x2d2404d85211226 0x229a215c9b50652 0x2d266618c570066 0x22a262bc35905d1) (w 0x31de01988a713da 0x338636186cb18ad 0x223c39383370e9a 0x10ac63b8913122a)) (q (w 0x45c2e68397071e 0x14844da84370a22 0x2f84747442b8a46 0xca426e8a7108b2) (w 0x11642fc83fe9b4b 0xa241b683430ebe 0x8401382050402 0x12c1948cc31b4a))))) (q (q (q (q (w 0x19dc4724da589ba 0x22b4485875106ae 0x29c408c89af08b2 0x137402581171a32) (w 0x1d4604d89090dd6 0x840138b650409 0x244c44783370ea2 0x30523a8c3291b4a)) (q (w 0x1bcc4408b658566 0x26d4288811718ee 0x3762440c5230a42 0x24244478da58e4e) (w 0x22044898dd7922a 0xca421588a30ea2 0x144425184dd136a 0x148c2908513086e))) (q (q (w 0x267c19e88a08857 0x1484291842b121a 0x128c26084c305a6 0x226c2968cb285a7) (w 0x173426b85110066 0x14442968ebe867b 0xacc3798c151136 0x241c19e897709ae)) (q (w 0x14442e68b48867b 0x3272215c5230a42 0x22b422c81190efe 0x12c1a183570ebe) (w 0x244c447833706e2 0x137466783970856 0xca425189b50986 0x53419e85230a42)))) (q (q (q (w 0xd640d3442b85a6 0x31dc4898915111e 0x1484291842b034f 0xb4c0a6833d0a22) (w 0x3002215c4d70b9a 0x7bc30847518136 0x228e019889c9103 0x332c0e38751145d)) (q (w 0x1bcc5b288a69693 0x26d408b88a31692 0x228e29085230a22 0x228a5a4c12d0035) (w 0xb4c0a6833d0856 0x1d3455183709147 0x1c6467782e89547 0xd5411d4b658d9a))) (q (q (w 0x300604d82e9069e 0xcdc4f28aa31229 0x244c484888f0dd6 0x144429085231146) (w 0x10ac169814d067a 0x14ac74942d389ae 0x338a19ec0f10a36 0x8c102442b803e)) (q (w 0x2fc03648a3803e 0x195c32a86c09547 0x332e31a8dba9967 0x229c01986f3147d) (w 0x374c4da4ce39986 0xb4c6ddc0e719df 0x1f62747c2bd1bb3 0x9041674eb18516))))))) (q (q (q (q (q (q (w 0x1c8c6424ebf8356 0x3afc64c87d8990b 0x116439084189d8b 0x2bd2765c75f0eba) (w 0xb3c10286bd1cda 0xd1c3ec81ab0596 0x3b166428ec51d96 0x276a76dc2430409)) (q (w 0x374a76ec025071e 0x18f42034eed81ce 0x92c3344ef98932 0x6c449282cf1dfb) (w 0x130c21b8ec49dff 0x12c3bf87770982 0x28244da84a309ba 0x128c26e804b0652))) (q (q (w 0x26c5d64ec5936a 0x24c2780c30f175b 0x234625f892d11a2 0x243a5b7c09b16dd) (w 0x3b12781c3ed077e 0x6c41cb82cb055e 0xb4a782c4a30986 0xc4c5c94f07961a)) (q (w 0x38441014b938a32 0xdb4172828903aa 0x2e4c708c8c506ae 0xabc08c82c9061e) (w 0x10dc26e89b5022e 0x2e4e25184c10986 0x3c263298d35133d 0x108469a851b0641)))) (q (q (q (w 0x1f343f9890f0bf2 0x98c75f87d90ef2 0xb3c1008205055a 0x12c0d780210596) (w 0x130c21b89b509ba 0x2e4a785c4a30982 0x3b1415782cb0356 0x3bb478483291e16)) (q (w 0x2e4e5b78dd9136a 0x2e4c0a682f1120d 0x6545044b939d1e 0x3341948af301e2) (w 0x230422c88209bb3 0x333c35c8aef0eb2 0x1f3c4d7890e9d1f 0x3bb63d087a30fde))) (q (q (w 0x1f6421087cd121d 0x5f42d94f098402 0x17e4653875f1e1b 0x3c32787c9af135a) (w 0x1fbc786cecb08a2 0x3c3c48787cb0fa6 0x4746428f09051a 0x31d464c851f1dda)) (q (w 0x8c4518201097e 0x376416b801f004a 0x13740258ccf0652 0xb4c4da80cd0946) (w 0x26b453842d79726 0xbcc3ae4c75935e 0x1ff41904c998e46 0x32642908ccf193a))))) (q (q (q (q (w 0x3bb41dc868e9ddb 0x3b1415782c91932 0x137419481af0356 0x3c1428f84c31556) (w 0x333c25184c10a42 0xabc7858ec48d1f 0x333c194868f0596 0x147c7868c9c8d1f)) (q (w 0x10c47654ec5999e 0x16c42d68ecb82fa 0x145048ec5097e 0xca434780f501da) (w 0x128c26e804b199e 0xb5e5c982d7136a 0x3c1a347cce31225 0x26d408b82d705e2))) (q (q (w 0x2614591892085af 0x248604d898f113a 0xe2c490866b17c9 0x1a242e58d249243) (w 0xb7c45d4b238c5a 0x315a16fc977131e 0x268c65987030556 0x24840d089aa9727)) (q (w 0x146c28c86c10556 0xefc70d81a509f2 0x6bc0d8877b1a32 0x144419484a30352) (w 0x1cec3344921886e 0x3c0c68c89251cda 0x1dfc3b988510f96 0x12c26084c3086e)))) (q (q (q (w 0xb3c4da84a309ba 0x338e17882cb0d7a 0x1fcc28d85190641 0x3afc13187791e12) (w 0x338c0108201040a 0x248416582cf055a 0x130c21b81170652 0x128c26e804b0982)) (q (w 0xe6a490c2f1136a 0x20dc3f688110772 0x14c621b8531106a 0x172440883bf0735) (w 0x1b0419087f30ff2 0x10dc25184f90a32 0x204641081a48ff3 0x172241ac3b9077e))) (q (q (w 0xe6c538880d078a 0x14c439c86c1106a 0xa3c1014531886e 0x28c0ce81e10176) (w 0x1ee43f187d3011a 0x88c411878b0f22 0xefc1f683e9034a 0x1b423f80be8f17)) (q (w 0x306446347918406 0x1bac2f689e50cee 0xa24708809b05be 0x28c046819d0f22) (w 0x1e1c3c687bb1062 0x203440a880f0f1e 0x1e2c40e839b0bee 0x1fe436082290b8a)))))) (q (q (q (q (q (w 0x14c420b84f90a32 0xe2c28883290946 0x211216fc30f086e 0x13e61dc88351042) (w 0xf1439281a50d81 0xe6c538880d1026 0x307428d831109f2 0x6a40d881ab05be)) (q (w 0xabc08c82cb0592 0x45c19489210006 0x12c26084c3086e 0xbc44da84a309ba) (w 0xb4c4da81171726 0x251a16fc2d70946 0x3202392c977142a 0x354c3948983107a))) (q (q (w 0xbba392c7251ab2 0x146456f47878e06 0xa34758478b8a52 0x268c5d488a08f1f) (w 0x152444e47918136 0xcac44f47f992ee 0x19ac5e285ed0b96 0x225240ec09b0dd6)) (q (w 0x17a2418c9450a92 0x227241bc66b0c7a 0x802422c09b1752 0x1f643c782631d1a) (w 0x3b8a490c3290eee 0x33740f049e58626 0x243a5c9c22905f2 0xfb476e4cdd9d1a)))) (q (q (q (w 0xc543a14ce3877e 0x75473a43158e3e 0x9ac13681869a4b 0x99c13281869c23) (w 0xa3a133ce1103fa 0x24840fe4e118176 0x7f2758c329152a 0x210c12086c10bee)) (q (w 0x1fdc75883190642 0x38422fbc3290eee 0x1f4c0f04ec583f6 0x3b761dc83bf0832) (w 0x222216fcdbb05bd 0x1d126ddc8c50a92 0x387425f8ee38872 0x2602776c7770f16))) (q (q (w 0x3c164c1890713da 0x22844c38da5133d 0x399c25f4da59346 0x13e43e482c89ccf) (w 0x128c41a8e1b055e 0xaac37f8c5689f3 0x1f264d18cb31322 0x327400284f90985)) (q (w 0xee425185130a3e 0x45c19487c91cce 0x26b44da84dd0096 0x399a3e4c4a305e2) (w 0x128c26e87c90a42 0x346457a8eba8f93 0x1b0463a81a49ccf 0x1ff419082f91966))))) (q (q (q (q (w 0xb2c40a88130356 0xc157839b0592 0x3c2452c89a285f3 0xaac15681d504c6) (w 0x6bc75f82cb0402 0xbe468c8af51cce 0x2aac08b8329097a 0x26d425184dd0096)) (q (w 0x147c28987c905e2 0x7f413381e085f3 0x99e15682c302aa 0x210c17f82fd030d) (w 0x2102133c2670d82 0x8140f082c30452 0x5f40cb8e8d0406 0x1eb40068a0904ce))) (q (q (w 0x3343b987cb0eee 0x116422d81a50652 0x3343bd82f1135e 0x99e19484dd0096) (w 0xab4161878f19b9 0xca43b987cb0eee 0x61c0cb828e8f5b 0xbfc17e82250452)) (q (w 0x28243d686c11086 0x1dec0d287770fc6 0x116c1338329019a 0x146d28c9d135e) (w 0x144c17c84c301ea 0x12c55583290a22 0xbc44da84a309ba 0x10c42d641878f92)))) (q (q (q (w 0x12fc06680f51a32 0x12c19481870982 0x1f244da84a309ba 0x109a0c3c2d705be) (w 0x3d400284510862 0x130425f8c8d0b5a 0x12c3e481870a42 0xca425189b509ba)) (q (w 0x244a0c3c2df05ae 0x99e48a89091aa6 0x375c17cc9ed0e55 0x144429085230d1e) (w 0xb4c07382df05ae 0x9411c42fd830e 0x128c4da84bf09ba 0xb6c48a42398652))) (q (q (w 0x13740258dd885ff 0x8e611c84a3136a 0xb7c0c382d305fa 0x1ddc3fb8320830f) (w 0xe5c12582af055a 0x249416582cf0a42 0xbc419484c10986 0x24c217ec1b11556)) (q (w 0x147c25e892d1dfa 0xbf4194800510a2 0x128c26e89b50096 0x7d4487442785e2) (w 0x2abc45441f5840a 0xaac52c845b8136 0x2a9412581d5058e 0x2ef405b8a331d12)))))))) (q (q (q (q (q (q (q (w 0x7d474681970b5e 0x6c408b82f11412 0x1dcc3e58851103e 0x2aac16b83290096) (w 0x3d40768329000a 0x13744da804b05fa 0x109c25f83951576 0x2de0c384a305be)) (q (w 0x3ac420c83130ec5 0x16b43328451177a 0x14844db88931576 0x14076881f016e) (w 0x137402582fd01ea 0xbc40d889b5196a 0x61c16f83290946 0x7d65aa82d0816f))) (q (q (w 0x69e2888523034d 0x8e217ec2ff1355 0x173416f82d7034e 0x61e05b82d3030e) (w 0xb4c0c385210471 0x1f7205bc2df016e 0x16fc442895108ee 0x13e20c3cdb7142a)) (q (w 0x22ea0d3c9510782 0xb4e6a982399962 0x1a243c3805903e1 0x1d9c3b486d90d22) (w 0x3b645f242d78e06 0xb7e3358a1b061e 0x1a4434e832b0e9d 0x1fe43818a930b7e)))) (q (q (q (w 0x109e04d8977113a 0x13e64bd85491141 0x16be1c683c11c35 0x287c54983031445) (w 0x20dc2f282570d9e 0x2f1433586eb0c7a 0x2072347c09b0e4e 0x171433d86910bf6)) (q (w 0x6a423b85ed0d5e 0x80c10083f90512 0x136c5048049007e 0x19ac37587270652) (w 0x171665888b289b7 0xedc2d78b231321 0x171426d84e1170a 0x157419484a30d1e))) (q (q (w 0x46c00244db8716 0xe342d7841909c2 0x15dc2b880ed0946 0xda416b81908e57) (w 0x11dc5ee42d78252 0x14446db85bf110a 0xb5c462872b097e 0x15742518da312a2)) (q (w 0x32c445c4787933e 0x257a2e2c5c51b46 0x46c27087ad8086 0x15dc2b88419000a) (w 0xe542e287c98946 0x6c42ae8329071e 0x6c465a84a311a2 0x32c438888bc8b8b))))) (q (q (q (q (w 0xe5475587770bbe 0x32d42ae84a311a2 0x17142b482f10362 0x3b407a82f10652) (w 0x12401f82008b8b 0x202a388c7ad09c2 0x61a3d6c419199a 0x267c4c08da3034e)) (q (w 0x263a0c3c32916de 0x23120d3c2df05a6 0x69c4d582df85ae 0xe2c21b81870ad2) (w 0x130426184fb0a22 0x318a0c3c55d0946 0x69e1a6845b0e06 0x1fe4418868f08b5))) (q (q (w 0x1cac538842f0e4a 0xca40d385770ae2 0x3cc3c880f50aba 0x1e1c4c041a78716) (w 0xca40d389ab0d1f 0x1a3c6a98426834f 0x128c0d384bf0a22 0x3cc22d855d0652)) (q (w 0x144426d84be834f 0x157425182d30472 0x69c2b4855f05be 0x3cc07a80ed08b6) (w 0x6420c3c55d030e 0x4a424e848900ae 0x260446285bf06ae 0x69e260851116de)))) (q (q (q (w 0x3cc5b78aaf114d 0x61c2b38579034e 0x61e04d855d0946 0xabc77f87771099) (w 0x130c1658ccd072e 0x23120d3c1b10982 0x1e1c4c082d70ad2 0x3cc2ae845b0b8a)) (q (w 0x61c0d88711034e 0x128c19482f1016e 0x15bc2ba87ac8473 0x1c440d380050472) (w 0x128c0c381b1196a 0x61e17880b70652 0x1c0c0d3c35918c5 0x2d6436c8c568473))) (q (q (w 0x229a169c7030252 0xb7e04d89ab1752 0xfe2213c845131d 0xc5c16744db80ce) (w 0xabc3bf43178356 0x24941658397144e 0x17160d884c10986 0x1a3e2bb8a0909c1)) (q (w 0x17141cb82af08ae 0xca425184c30596 0xab475845c58362 0x1e1e34488b08e4b) (w 0x1e442bc8349126d 0x1062115c22b0ca6 0x20141158e1b0d1e 0xab468c800d0efe)))))) (q (q (q (q (q (w 0x1a3e19484a3055e 0x7642bf8b610c01 0x1dfc11188390232 0x106456f87ef1442) (w 0x18040fb83f88f5b 0x1f7640a88230736 0x7de0fd81f704e5 0x20342e481d90c01)) (q (w 0xd2c0fb83f90736 0x15dc3ee88090fbe 0x114c22f845d0aea 0x14c436084e10f5a) (w 0xb240d583130e72 0x30743478cb30596 0x13ec26085290a42 0x128c19482f10986))) (q (q (w 0x80c145848283ef 0x19c41781d707f2 0x29c43f78a210782 0x120e39a8c8683f7) (w 0x213c347c6670e7d 0xfc1fc839b1026 0x7ec22b845309c2 0x1ae415682bf0906)) (q (w 0xbc438881ab0652 0xe6c40981a4857f 0xfc02483f90c02 0x1b04270845308ba) (w 0xc4c39c853103f6 0x6ac15f8cb30592 0x148460e81f70e22 0x130c27d84c10a52)))) (q (q (q (w 0x7de251832905e2 0x194c3c88c69126d 0x7ec7848c7083f7 0xc3c18c828904c6) (w 0x80410286bd055a 0x6bc01082cb059e 0x13ec29481f70002 0x307419484c10986)) (q (w 0x13820fbc4a305e2 0x1f2468c8a091e06 0x12f43a186510872 0x1dcc3e582c10d72) (w 0x3d425182c30e22 0x10120fdc32901da 0x1ddc3e4878b1412 0x3b407a84a30e22))) (q (q (w 0x8ac15fc5290652 0x3440281fb097e 0xca415682c30e22 0x3d425182f1183a) (w 0x1b020fdc1f701da 0x13842d78ea509fa 0x3d4194872b1412 0x8ae2518cb301da)) (q (w 0x1bfc2e586891d79 0x1c0c1ac87668907 0x1ce616287448a63 0x1384136817f017d) (w 0x243c1e581fd00da 0xc6452e8eb11242 0x15fc39c82c70626 0x1dbc3c1877b05e2))))) (q (q (q (q (w 0x1b619487730f96 0xb1418985f714d5 0x15a45048eed09c2 0x10c421c843b00da) (w 0x8ac1cd8413082a 0x205440f883f1876 0x3d460e8329000a 0xbc40fd8cb301da)) (q (w 0x1b60fb84bd0946 0x29c43f7872b1b41 0x199c3a2422b81ea 0xfe41cd8813109e) (w 0x115c22984e1007e 0x32cc07a83290456 0x1c4416281ab097a 0x27443b18ee30946))) (q (q (w 0x12f40368711058a 0x61c0fb84a303f6 0x33fa115c0b705e2 0x15942af87450872) (w 0x1c440d582c50456 0x7dc19484bd00da 0x2dc0c381fb1966 0x1382036c4a305e2)) (q (w 0x115c2bb822b823a 0x1400684190f46 0x3b407a83290946 0x9940cf8182801b) (w 0x1c7c51081550516 0x11c10182230d82 0x1384021804d0792 0x10643dd87af0236)))) (q (q (q (w 0x1a3a0aaccb30652 0x20e40aa857f0e36 0x1e2c41087ef109e 0x14842518cb30652) (w 0x5420aac52909ee 0x115c6ea41518696 0xb1400681550bef 0x13dc29482bf0356)) (q (w 0x7ec659806d097e 0x2dc0fb80e701da 0x128c1788187183a 0x1b04332872480db) (w 0x138453585c71466 0x282455d841709fa 0x3b43e482bf001a 0x32d438885c501ea))) (q (q (w 0x128c03681b10f02 0x61c17880b70652 0x2e141f6899c80db 0x1dfc069815589c2) (w 0x2ed453b41878736 0x17e467941f79cea 0x20843e8890f0402 0x7dc2bc822b0652)) (q (w 0xca43f787a10a22 0x1f6c460820103aa 0x7400180270042 0x1f143e8880d030e) (w 0xca441087ed0832 0x130c21b84fb0556 0x243a0c3c4a30982 0x1e8c01380210f9e))))))) (q (q (q (q (q (q (w 0x17ec069811d1412 0x115c22e857709c2 0x130c35e8329030e 0x1f144c441878946) (w 0x115c22984da83f7 0x7ec40988210736 0x61c00380010e22 0x130426184fb086e)) (q (w 0x99a0c3c3290946 0x159c2918a9b05f2 0x144403680b70ad2 0x99e096886883f7) (w 0x64405280ad00ad 0x15e409688b906ae 0x27b407e898310d2 0x7ec4c0890705b6))) (q (q (w 0x1b405b855d0a22 0x241c72084d7029a 0x2b60a6806d12ee 0x2b40fdc1fb09ad) (w 0xaac03680b7030e 0x1d4409488be830f 0x268c19d87490af2 0x15745858a1b0cd6)) (q (w 0x1304288809b0dde 0x24344c3899f0946 0x61e0c3806d016e 0x52e0a5811901a9) (w 0x27cc1cd88130f89 0x138401f804907f2 0xafe000845708a6 0x19c4f9804909c1)))) (q (q (q (w 0x208453887c50782 0x245217cc001057e 0x1b643698a2f034e 0x69c1598912834f) (w 0x8410081d503ee 0x52c3bf801d004e 0x69e2ae83290afe 0x4a453286cd05d1)) (q (w 0x22b4375874906ae 0xdda0fbc90913ba 0x1bbc198837117ce 0x69c2bc81f70136) (w 0x106432e87ef1072 0xca4659843705f2 0x130c27d84c10a22 0x1646be41f78946))) (q (q (w 0x6444d282ed0677 0x136e46283570252 0x69c2bc81f71226 0x1fbc20c865d1072) (w 0x10dc17c85110aba 0x32cc26184fb0982 0xca405b806d030e 0x349430041878946)) (q (w 0x2e3c54d8117129a 0x11742ba857709c2 0x1304288818708ae 0x61e03680b70946) (w 0x53405682b3120d 0x2b60fd806d030e 0x48c0c3c12d10c1 0x2fe45748c0d034f))))) (q (q (q (q (w 0x26344d586f30566 0x3a4a0fbc09b1226 0x7ee2b8857705f2 0x3343e287d102a9) (w 0x30fc17c8a7102ab 0x15c42bb802503f6 0x282467184e083f7 0x13ee01283290946)) (q (w 0x8e448a45c59a32 0x7dc347c2db0cbb 0x13ea0fbc0e70aba 0xe3417c882102aa) (w 0x29c419484a3004a 0x1c420aac0250652 0x3445d089350352 0xca41168cb3130e))) (q (q (w 0x3ac19e422d81ce 0xcf617088ac85f3 0x15e407382db01ce 0xb84462472583ee) (w 0x39c0fb85790e4a 0x260416d890683ef 0x1b40fb80b68e4b 0x18b42f240ad815a)) (q (w 0x942d78a6a83ef 0x1d2619b888e8e73 0x1d4604d8b4f06e1 0x7da33bc6770399) (w 0x1e0e37581f78b96 0x8ea3d0c09b1371 0x26c531423b8136 0xd4604d83508f47)))) (q (q (q (w 0x2b423d6c09b11c9 0x26c1b047c98136 0x1f3e04d8ab886c3 0x2b82195c09b0655) (w 0x26c19247db8136 0x1f7604d8ab4864b 0x2de23f1c09b16e5 0x26c5ab47f78136)) (q (w 0x201604d8a408ff3 0x306a405c09b1831 0x26c613481d8136 0x20fe04d8c50906f) (w 0xad2009c09b0025 0x26c5d942b58136 0x210e04d8c669083 0x6200bc09b002d))) (q (q (w 0x26c5b340198136 0x230604d8c12908b 0x2d3a468c09b1a19 0x26c50248e58136) (w 0x249604d8d269243 0x359a496c09b17bd 0x26c48c494d8136 0x257e04d8aae9233)) (q (w 0x36724c4c09b19ed 0x26c6cc49a58136 0x26e604d8be6935f 0x283a4f6c09b1751) (w 0x26c7014a058136 0x5c604d8170941f 0x2b0a50fc09b1971 0x26c74a4a238136)))))) (q (q (q (q (q (w 0x28be04d8e98944f 0x2a9a520c09b15a5 0x368c480409b8136 0x7cc39a80ac94b3) (w 0x29ae646899e94c7 0x88465d824518f5 0x207c3fa87d3063e 0x3aa427083cb102e)) (q (w 0x4a409f47f58652 0xdc2553ce5b103f 0xc3c2b38569069a 0x7cc05b84390e8a) (w 0x28c05e4aaf897a 0xc7c1108cbb0492 0x6e612381b8817b 0x199a124ccbb0ccd))) (q (q (w 0x9240ff81e10442 0x66c05e87450372 0xfa41f6871f0b6a 0x3ac06884e10d82) (w 0x1b4251877f019a 0x1e4c0128a710ad2 0x1eec3fe87d30f8e 0x213c75582230832)) (q (w 0x2b45358aaf1042 0x15942af8a63097a 0x2f60f98329016e 0x29c405e83c11ba9) (w 0x940568a6b155e 0x298c19484a3097a 0x2dc2af856501ce 0x330c67e40bd83e6)))) (q (q (q (w 0x26ac37f84bf0a46 0x389c4898997118a 0x128c2b48567017a 0x7cc05b855d00da) (w 0x48c13340bd94c6 0x39045748c010443 0x25e415986f30e0e 0x88e0a68977120e)) (q (w 0x172436082f50fad 0x1d8c0dc87bd0f86 0x32340aa84fd1de2 0x1c01284bd015a) (w 0x2dc03682bf0e22 0x35c20dcc4a303e6 0x34427086c107da 0x1b425184fb019a))) (q (q (w 0x1b02124c02503e6 0xe6c068880d0b92 0x55427e82491c3a 0xca403680b70946) (w 0x6e401281f3015a 0xca40668a088493 0x8b6116890c84cf 0x6e412482670809)) (q (w 0x1b4012822d016e 0x27ca0dcc4a303e6 0x13840248249807e 0x1c44722821105eb) (w 0x99c1e584e08737 0x20ec3df881b0736 0x10e4554857f1072 0x6e42098415071a))))) (q (q (q (q (w 0x2b403680b70946 0x6e601284bd03e6 0x59e0b381690305 0xc543bc82650e8a) (w 0x1f1411f879b01ee 0x1344f982030f7a 0x46c2708043008e 0x39c11180070e22)) (q (w 0x3a343c780be8737 0x3aa44ed8777062a 0xca4066817f0302 0x1c7c3fa8744817f) (w 0x34440b83810d82 0x138439c83cb01d6 0x10e421d839b017e 0x15c40fd8431071a))) (q (q (w 0x9411681b90aee 0x2dc19484a3097a 0x39c05e8223015a 0xbd205fc1f300da) (w 0x1e643f687c308ae 0x407b822d0f2a 0x37820c0c329000e 0x115c1ff88351b52)) (q (w 0x99c71c84e101a2 0x115c11541b98652 0x1f2c3e887ef0efa 0xc00f8023121e) (w 0x6e60c083290372 0x1bcc094870706c1 0x24344c388bf1322 0x6e607382230372)))) (q (q (q (w 0xacc65b8c151151 0x21c2115c4270de6 0x1ac11589071b6e 0x3aa44ce84e107fe) (w 0x1e4428880e70446 0x8c487422d8652 0x1f043e6822d003e 0x15e42bb87910f16)) (q (w 0x13dc29481810372 0x88c05f84bf0a5a 0xca403684a3015a 0x39c0f980b70aba) (w 0x9e43ed40bd817a 0x2fe3b4875106ea 0x1d0c15586f3153d 0x195c4868cb3130e))) (q (q (w 0x305445041818ca2 0x6e615586f30a5a 0x1cf43a0831d0ccd 0x2e144258cbd0d6a) (w 0x106453887ed0efe 0x16d40b487448447 0x3ac11184310872 0x2dc2af85650652)) (q (w 0x389c012852103e6 0xb5c48a42238946 0x88c115822d915a 0x128c05685210302) (w 0x2f4073855d00da 0x7cc05b85670ad2 0x6a414481fc8447 0x3042115c2d106da))))))))) (q (q (q (q (q (q (q (q (w 0x226c59489830442 0x28fc7208c15061e 0x25dc48386f30566 0x39c0f9806d029a) (w 0xc3c3b142218446 0x1712115c34d0456 0x2dc6f0822b03b6 0x39c0f9832900da)) (q (w 0x14b425f80f101d6 0x924270422b8946 0x1efc3b983c903b6 0x15fc20a822a8493) (w 0x3c41248839016e 0x7cc036832901d6 0x99c270422b8946 0x9262098457057e))) (q (q (w 0x924111822b0179 0x884078852d097e 0x128c0f980b700da 0x2dc2ae806d045a) (w 0x355c53b422b83e6 0x8b665b814312a6 0xe341168a59120d 0xca4036822b03f6)) (q (w 0x39c0f980b70aba 0x88429684bf0446 0x38940aa41fb8946 0x15e42b785750e36) (w 0x128c29684bf03f6 0x8840f9806d016e 0x22a41978a3e82ab 0x7ec47280be83f7)))) (q (q (q (w 0x131205fc4270de6 0xd6429883750db2 0x7ee05f89150e06 0x7ec2bc87f90679) (w 0x2dc2ae806d02aa 0x2f42f880e703e6 0x261c0dc8180817b 0x128c05e890d1966)) (q (w 0x2b407381f300da 0x3f45a440bd83e6 0x2fc46f81070216 0x24544f6888e817f) (w 0x13045978511017e 0x2dc2ae806d0946 0x233205fc0bd03e6 0x2fc05641558026))) (q (q (w 0xcec0c840bf83e6 0x4a41ab82e505d2 0x94c30241818566 0xc9411d88cd06da) (w 0x9f40ac815700b2 0xd5c172818f0322 0x1fe444788ad0252 0x1bcc60a41b98a22)) (q (w 0x135c59781b883f7 0x15e405e855d00da 0x2b40f980b7017e 0x46c75440ad83e6) (w 0xa2c65340bd8652 0x6a4168833c817f 0x374c270804303fe 0x28842da81d7017e))))) (q (q (q (q (w 0xca4187831d02d2 0xd341ba40bf81ce 0xd2c02282730512 0x216434184191012) (w 0x1160eb83291042 0xd340b4c7db06d9 0x6e429889148373 0x138402181ff0512)) (q (w 0x288413081d7008a 0x1d1438c85d90cca 0x324c19480bf0e82 0x157c75587770bbe) (w 0x157419485690aca 0x241c65b8982808b 0x99410840bf829a 0x177c08d816709c2))) (q (q (w 0x288440c8777013e 0x1b0204fcadf1bc2 0x17642e887111742 0x1d120b3c4fd1de2) (w 0x1c440d685d9013e 0x17dc6498adf0eee 0x1b402280bf02ce 0x7cc05b855d0652)) (q (w 0x1e0407880eb01ce 0x128c25f80ad1576 0xac463e40459926 0x11438d8c3b1552) (w 0x2dc25184bf1926 0x2b40f9832900da 0x368c564404581d6 0x59e736831e813f)))) (q (q (q (w 0x15741a68769154d 0x32fc33d81ff00c6 0x19942108a211806 0x1c7c0b387450bb2) (w 0x13841ff85c70d82 0x3dc00380cd01a2 0x3aac20c87970ffa 0x389c1cb838f072a)) (q (w 0x15a42b285670abe 0xca403684a309b2 0x39c05681f3016e 0x108467c41b9808a) (w 0x138422b83ff1442 0x176433287111d52 0x1d8c3a087450e3e 0x7cc194806d016e))) (q (q (w 0x12fc1cb8abb0f02 0x59a0ebc0ad0946 0x171c36081678e3e 0x3dc00380d107fe) (w 0x2f43cb87fd09c2 0xca46f08adf0832 0x1b040688e3883ff 0x3bc42ec85d10e22)) (q (w 0x1cf2108c32909fa 0x17542ec87fb02ce 0x99c07b87110f36 0x115c2bb84e1019a) (w 0x2fc0eb821103fe 0x7cc05b855d00da 0x2aec3c081b9008a 0x2b425184bf072e)))))) (q (q (q (q (q (w 0x3dc06886c0817f 0x30ec554879d0ba2 0x12fc1cb80bf0e36 0xca403680b70946) (w 0x135c02280ad03e6 0x2fe6ca8906808b 0x7f4136826b0305 0xa3c63d416799be)) (q (w 0x1ac0cf81670373 0x174c2e3890f07fe 0x1c06880cf0d82 0x1eec3f484e101ee) (w 0x106405e87970f9a 0x13dc1948de115be 0x173428880bf021e 0x2f6332873703e6))) (q (q (w 0x2340ce82291c21 0x1e243f287b50fd6 0x1e543cc87970ba6 0xfc07b87110406) (w 0x138406682670092 0x115c229845f0aee 0x144405f810f017a 0x2f633281f30b9a)) (q (w 0x1f5461f880302a1 0x1f2c3e887cd0f56 0x1af42e38263121e 0x8c0d981330856) (w 0x2f40018001003e 0x128c56e87370cca 0x14a405b84f70652 0x148429680bf021e)))) (q (q (q (w 0x1b405685cd0a22 0xe02284bd03e6 0x2860cf80a10305 0x80c05a80b90305) (w 0x2e4c0508bdd00d6 0x1eec18f822905e6 0x37843c987d30ffa 0x138422b87f107fe)) (q (w 0x128c00380cd019e 0x14a405b84f70652 0x6b42ed85c70d7a 0x43c25e873b0bc2) (w 0x1444290852d017e 0x7cc03685cd008a 0xfc10140a1815a 0x13841148ec50092))) (q (q (w 0x15dc046831f033a 0x1ed422b845308be 0x1fb43c487e50ff6 0x1e543cc879b0f2e) (w 0x6b405080f71c72 0xc39d8ca30bc2 0x2dc27b83290946 0x14b405f810f0a52)) (q (w 0x2b42e685110a42 0x11425e81f300da 0x9bc13589368007 0x1c6c64a81fd0143) (w 0x174c487806b0372 0x1d6a05acadd0cca 0xc7c11482f30d0a 0x2d439d85e1035a))))) (q (q (q (q (w 0x138436085c707fe 0x1c6c00380cd01a2 0x243a05ac82110b2 0x7c01181330b8e) (w 0x1fa405a80f70002 0x30ec3e9879d0ffa 0xca425180030aea 0x43c29480b709ee)) (q (w 0x1444290852d017e 0x7cc03680ad0b9a 0x31f2001c045097a 0x1de464440238e6e) (w 0x368c0198894816b 0xe3c2e680bf013e 0x7cc03680b70aba 0x128c00184c3015a))) (q (q (w 0x11428885210a5a 0xb440d48cb48007 0x3232019c107065e 0x243401988a10a5a) (w 0x2b40f9806d0006 0xce0ce80ba8007 0x318c32e8331175d 0x159c17e834d1536)) (q (w 0x39c39280458ad2 0x2dc2ae806d09ae 0xc05685cd03e6 0x157402240b9829a) (w 0x2f634782de808b 0x93423f8aa30409 0x28c0d68a33186e 0x1c8c60181d90842)))) (q (q (q (w 0x171c0ce86c10eae 0x1e143c987bb105a 0x2b7c20c87ed07fe 0x11405e85790ade) (w 0x34406684e108ae 0x2e426080e701d6 0xca403684a3000e 0x17340f980b70aba)) (q (w 0xe541c783970006 0xcc41684045815a 0x1ddc32e87110352 0x15a42b38eab1536) (w 0x2e3a051c55d0652 0x265a05eca9b05b6 0x2fe16d81f51666 0x2fc066c65d1225))) (q (q (w 0x1c442ef81a905fa 0x15dc2b88adf0eee 0x28c2ae8329017a 0x2e6c09488f48147) (w 0x1ddc2ef833d05b6 0x15e42b7857515be 0xe5402280a30eaa 0x1b405b84d9072e)) (q (w 0xc05681f30652 0x128c05c84c101ce 0x1972022c4a3097e 0x159c2918a9b18ee) (w 0x2e6288855d0ad2 0x48c3b58d5710c1 0x2f6656896f025a 0x39c07580f10145))))))) (q (q (q (q (q (q (w 0x31dc05e852b0986 0x128c782810f019a 0x11405c85110aba 0x1b405685cd0006) (w 0x136a051c1f3016e 0x20741b840b992de 0x4a41ab8bf7017b 0x2e448988ad017f)) (q (w 0x157403680a30af2 0x2b42e681f3016e 0x11602285110006 0xa1a051c2f90985) (w 0x2de0f682990d1a 0x219a05cc01910c1 0x3360098019002e 0x243405685cd0569))) (q (q (w 0x1144cf81f300da 0xcbc50940038006 0x3cc4d7888c808b 0x22ca036c8ab11c2) (w 0xa9c5188b191576 0xc251806d01ce 0x1b626b892d0aba 0x2b61538bc11015)) (q (w 0x39c58c8abb12a5 0x135c00188fb0946 0x1e82036c06d019f 0x3461ba8377065a) (w 0xa6c3ed87a106e1 0x2232068c0d10522 0x238460e813393da 0x54600184a311f2)))) (q (q (q (w 0xdd41bb83330f41 0x226c0c1c2a702cf 0x241c26b80f3033b 0x128c04f84be833f) (w 0x3cc55d8894813f 0x17342518a27013e 0xa9c1ba835d054e 0x135c0738b19033e)) (q (w 0x24b40a885690aba 0x38da036c0cf00da 0x55204fc0870c92 0x54600c80cf802e) (w 0xdc41bb829b0f41 0x6fc33785e6833f 0x1a842f241b38c7e 0x1a441928c830d3e))) (q (q (w 0x2fa43b486c30d9e 0x368c47341b986be 0x22ac2b4872b11da 0xe2c194855d0372) (w 0x24b447080f3111a 0x23ec47784c1097e 0x6e603680030946 0x19bc2f441d7976e)) (q (w 0x50a0fac63f037e 0x382c3ed41ff94ee 0x3cc22d42118386 0x18fc1bb8211122a) (w 0x1b40eb898f054e 0x38ca036c4d70372 0x23420dcc7030252 0x1ec10f41d78e06))))) (q (q (q (q (w 0x9640c842118762 0x4a41b489f51bca 0x1b2110c7031bfa 0xdd2111c55d0472) (w 0xcd419387a1140a 0x704431419f833e 0x50c16882b7024e 0x1bbc1988bc305aa)) (q (w 0x370a115c00311f6 0x396c1a68aa70bde 0x39c07988a9066e 0x24542b4800311f6) (w 0x135c26c8e5b0456 0x5cc1848a048457 0xcdc2a48a7906e2 0x39c17f80f31152))) (q (q (w 0x281462e422d9306 0x8e65098327103a 0x23ec115822d0981 0x1b400184a30446) (w 0x1b0c34e8a9280db 0x16fc393874d0e9e 0x77e65e81de8447 0x2e2115c6b9058d)) (q (w 0x1d0205cc013002e 0x21c61a422b8456 0x18fc33585e8845b 0x9361e084e08493) (w 0x396a129cb191129 0x1f4424425985c2 0x9962dd8141141e 0x676001819d11d9)))) (q (q (q (w 0x88a061c0a70185 0x1c9c3b383670656 0x4b451b42238e06 0x3ec082886884db) (w 0x1484296819c84e7 0x884462419d80da 0x8ea13cc91911f2 0x5dc0b9809302b2)) (q (w 0x28e443041738656 0x41448c88f9118a 0x229a13cc27901f6 0xc13c888d033e) (w 0x6742b4806d0a46 0x67c4c042798aba 0xc0ce827911da 0x67e08d824c833b))) (q (q (w 0x6742ae874700d9 0x60e0c18894833b 0x93637981c3159d 0xb444eb81bb1801) (w 0x4440838a7704f3 0x22a400188fb065e 0x2454159806d0a5a 0xc944d24287833a)) (q (w 0x63c0f1805702b2 0x4a46e1844f0322 0x15744638de1069a 0x29dc0a34299927a) (w 0xac64a98daf010e 0x2e141db8ddd1331 0x31043bb811909c2 0x67c1f3893d0722)))))) (q (q (q (q (q (w 0x3426142b58946 0x1e2c15882b5033e 0x13dc25182990aee 0x14a449e800311f6) (w 0x1b429688a90a42 0x254a036c287033a 0x8e447d419f8dc6 0x67403689ab0006)) (q (w 0x67607a826680db 0x23844da81171821 0x2c3426042398006 0x26e3d0809a84cf) (w 0x6a143c91911f1 0xa660098019002e 0xdd414d8c250135 0x8e611c82b186b2))) (q (q (w 0x8e215ac15702e1 0x1c7427f423980da 0x22cc55d88ba856f 0x126432486b0857f) (w 0xee42d780a285a3 0x265a051c51b0946 0x227a16ac76b1bba 0x2aec2138ddd13da)) (q (w 0xee41e087770f16 0xca425183b7077e 0x4cc58c818309ba 0x39c03680030946) (w 0x8e407980f501da 0xb5e15d8a988307 0x3cc0c1891905bd 0xac409941838472)))) (q (q (q (w 0x60c0368b2f0006 0xc15882868267 0x2542099c06d0266 0xd3c11d41838dc6) (w 0xa1e29188a88473 0x2a6436e86371679 0xedc1df89990563 0x128c26e800311f6)) (q (w 0x1b44da8117033e 0x1b6099800311f6 0x4ce5098bf71039 0x18e454c86dd1679) (w 0x4842bc88aa833f 0x35e408b8849136a 0x238407381431aae 0x1cc5ec42df8006))) (q (q (w 0x41c09f8c1500fa 0x23e444681170dde 0x159c72f8523136a 0xbd600184a30982) (w 0x15744da81171aa1 0xbd44768d570ec2 0xb7e00188e105be 0x6062bc81811155)) (q (w 0xbd6001855d00da 0x45c1df8c0511e1 0x1d744da84dd0686 0xb6c47c871b05ea) (w 0xc25188e701ce 0x15740c042f580da 0x22ac0a580a28303 0xd0c1ab888d15de))))) (q (q (q (q (w 0x238c1598c0503f6 0x130c1c788ef0982 0x12c1df88f10946 0x6044da84dd022e) (w 0x238416f88e705ea 0x28e03680030946 0x23320a5c1e90525 0x325c168418181ae)) (q (w 0x6920fdc2a70c92 0xbec01186c10bea 0x1c6c3ac8c991326 0x1b042fa83fe8047) (w 0xd2408c8e8f0b5e 0x208440382710096 0x13743ac845906f6 0x116441080230946))) (q (q (w 0x130c26e875906f6 0x135c4da85290a32 0x1b4251871b1366 0xb7e502821c834b) (w 0xafc29680451111 0x128c6de8b19015a 0x2ca4056888885eb 0x15e417a830f065e)) (q (w 0x2b45cd42f580da 0x1b43aa84d91c0a 0xbe607382f5015b 0x222217dc8350d81) (w 0x3f4085801b1472 0x15e459782f5020e 0x28c05682f900da 0xbd60388e0c815b)))) (q (q (q (w 0x83215ac1210569 0xdb409f81e303d2 0xbe61ab81291b86 0xc9419982911015) (w 0xbe41878b29111e 0x1b40518579115a 0xa6c1a842fd815a 0x202a17fc37106ee)) (q (w 0xbfc19a8327140a 0x3ec51c88cc85ff 0x39c597888f020a 0x22b417f891305fa) (w 0x28c0368579015a 0x8e61aa8238815b 0x218217ec0ad19dd 0x38144da81171bea))) (q (q (w 0x39c07e810b034a 0x3f605680a305fa 0x22b441281170265 0x39c0d2891305fe) (w 0x28c05680fd05fa 0xe4475940a380da 0x3f615a885c815b 0xf04270803f07ed)) (q (w 0x6961a88dc2807f 0x128c38d851905f5 0x18dc10d42fb86fa 0x377445d8ccd0352) (w 0x4fc09488bd03d2 0x2e141fd83b700c6 0x340ce843309c2 0x128c01f84c301ce)))))))) (q (q (q (q (q (w 0x1b42b785790146 0xbfe5b7898c85fb 0x12fa184cb6f1301 0x3f217ec4a305fa) (w 0x22cc094813f00f6 0x3cc6fe8b1904a6 0x128c26180fd81ce 0x14442bc855d0146)) (q (w 0x128c25f806d05fa 0xbf612382c684a7 0x342198b1507f5 0x56c13288e7007e) (w 0x144444682b502e2 0x130c25f80e701e6 0x94c47688ab0252 0x157405180030946))) (q (q (w 0x1b42b785790ace 0xd44562823a801b 0x56e1ab8a68807f 0x2e141db8ddd1179) (w 0x257c444417189c2 0x5c608b817084a7 0x135c18780e705f1 0x63a132c06d13a2)) (q (w 0x21840fa815706a2 0xe2c2df85490ed6 0xbe66fe81290dc6 0x7d412482090349) (w 0xe2c17c88a7113a 0x18c1fc847700f6 0x3b40798a870b5e 0xdec05184d701ce)))) (q (q (q (w 0x9942ae838f0252 0x1b42b7800d09e2 0x3cc41880fc834b 0x9940d2818309ae) (w 0x157405181290dc6 0x13c403685790ace 0x274418d825281fb 0xfe20d2c0a300da)) (q (w 0x16bc6dd80631ba2 0x135c07680f3150e 0x22cc0b8837b0146 0x135c0738b19057e) (w 0x128c27880fd034a 0x1b42b785790aba 0x28e413940fd801a 0x128c60e889b0286))) (q (q (w 0x3f445c81290146 0x5c603685670af2 0x5c403685670611 0xabc17d40fd81fa) (w 0x5c61c7837b0b5e 0x55c42480990475 0x6440c7805902b2 0x30241ab832505ca)) (q (w 0x29c204cc1290a22 0x3d436085d103ba 0x130470c82c10626 0x223404c89d11552) (w 0x128c38d8e25183a 0x15d42b7855d0146 0x15e4455800d06f6 0x3600180fd00da))))) (q (q (q (q (w 0x4a460483570179 0x3f4455800d11f2 0x1b4001855d0af2 0x3d43bb878a801b) (w 0x26626184bf01da 0x225407d815d01c9 0x8ec36886e310ba 0x741368a4905d2)) (q (w 0x464360877f0556 0x29741a485f5047a 0x206440080230796 0x1fbc410841902e2) (w 0x45c1a185190f16 0x9c460e871b1c4a 0x12c69a84590132 0x8e251832909ba))) (q (q (w 0x326407680f51cfd 0x8c4e884c11c32 0x137469a804b04e2 0x1c6c4d98329136a) (w 0x34051806d0946 0x2f609981828047 0x128c4da81171b89 0x4cc16a40fd801a)) (q (w 0xedc08b83e7077e 0x26d408b84dd017a 0x3f4011800d0946 0x2f6523819e8047) (w 0x389404c851902e1 0x2c5c2518ea30e36 0x12c47180a300da 0x8c4da84a309ba)))) (w 0x4cc00d0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,15089819494550180372486),(5,8560081978854747472005),(6,4464589504579193462869),(9,119860593524869),(10,954862087519248519),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,6235544490749836582997),(20,62871669684270893469147278),(25,5841571674518847198156731424276488),(31,8191138089630874968214),(34,12148088989),(43,113262449524879),(46,1368199),(54,4649124500410815144021),(76,36573917221511653336195145),(77,140199276650646),(78,67102983763327300746215558),(79,123708548612265),(80,69827377356839),(81,4464589504578656575540),(86,2150158272886700121074969509773318),(87,792726454291046533),(90,32038784983802034472189980),(91,127005338362001),(92,1135026966690889852),(94,1040442026183803012),(95,2072735),(97,6494042131301458346120),(102,1035947774888738918),(103,8043708269822869651508),(104,17114243241),(129,117108659953811),(135,15100870713),(136,846776247090651269),(137,14295302277),(165,127006345150633),(166,15099961385),(168,981897982156111924),(170,65894058146388948185825332),(173,1384607),(179,17114202269),(180,104465752785070),(185,76472675441731484377055377),(186,8117414171977157157004),(192,6641507992001781465140),(194,2040021),(195,1134990129024237692),(206,3136185199805092503558),(208,17114218646),(209,109411541114962),(211,138548599619708),(217,1099004218327802025),(219,16616688734915021052845882554951286790),(220,17114579103),(235,17114579116),(239,88859885128367218314510359),(240,1324114368627269638),(242,127005338443912),(250,125907236135081),(251,1099008066954502340),(252,119989023840511190087385094),(253,69521536626559029800894633),(255,139647909920894),(262,1035925232752582793),(264,574468258824028433212132106404),(265,128104447385748),(266,563017030140862524),(267,3837377677628765970468),(272,1148539962112860308),(273,9408979012007554154653),(275,4990047236500344315685011329433734),(277,4612100382582213353508),(278,123708548628649),(279,37480611392548597035008028),(282,14295416979),(284,1564844),(285,12483674284),(294,125906699329705),(300,1144031963029184607),(307,82469546795090),(313,1008892638194090080),(316,6936791021115222966420),(319,140204444205224),(323,9371648620262064889941),(329,127006345150630),(332,981897982155915292),(344,127006881947798),(346,8191345248066774139027),(347,4612109407376003186714),(360,1071980419862626473),(361,17114603679),(363,127004935635091),(365,16980025492),(367,1044937379474096264),(368,1302676),(369,127005539614855),(370,12752044182),(374,135252682383510),(378,92919404068999),(382,4021660454836207239213),(383,15301836900),(384,436895898468458528),(388,15033401440),(395,2066274051777483743252),(402,12685000861),(404,67),(405,139100905914525),(412,68725651431484),(422,12818825246),(424,12819202207),(425,1376296),(444,80273342496835),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(460,11953868503918762827780),(462,11953940565911115702276),(472,954875284611965060),(473,1026932878649892996),(474,125359158239381),(486,12027736550504854511622),(494,122060220784775),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(505,572025878662783005),(506,11141374102),(511,2150187984958800258232302042628102),(512,1071986468787191953),(524,15053020595190753755202),(526,112709740839044),(529,113809252466820),(532,120406322233476),(534,136901815607429),(547,139101979844796),(557,17046683676),(560,38387453479846891496267846),(561,1031445275377049801),(577,140203236565158),(603,981902380739747986),(610,9076834016644946075816),(615,120960574849172),(627,122608969900183),(629,122060220711062),(636,1139532208941039644),(651,572010485097168925),(663,2150173130585465956269840052797468),(664,17114808542),(670,1139531116677685405),(681,626471413061271037147977580700),(682,1135030266232471708),(685,1747456585514975276),(704,2555846082063747991168796903096350),(713,572025878461669447),(714,140202431144134),(751,4464575992130506661895),(753,604185166959516967586600624276),(756,1062977070777794724),(775,1071984270166769830),(777,140203236368585),(805,14429528199),(807,554003234286264358),(812,8191250672474398048391),(813,572025877991931983),(815,87421107708039),(819,1639370194458083372),(820,1639378441399271468),(827,76473302878739515617616004),(828,1135037413527748780),(834,1648378493358686254),(835,1648386740299874350),(842,9408884439714182586569),(844,1144045712428351662),(902,120960573808661),(904,31435281412775142526058503),(906,2040040),(907,12950091770787864870978),(920,74357940935341591244529842),(921,117112082825397),(932,1139514621653581852),(933,1204360),(935,139104060407996),(937,1098977826827378836),(945,68725584339004),(948,140203706269886),(949,9298185943824139460677),(951,1751936540138848260),(952,1121531005711491109),(954,13490167941),(955,1787965337157812228),(956,1751958533056086060),(957,1823994134176776196),(959,1842008532686258180),(961,1139540463600836804),(963,140204511649982),(965,119688268305299409180672066),(966,3350797),(974,3350805),(975,3186967),(976,17114325164),(977,123709018398917),(978,139104663568468),(979,3350807),(980,3186971),(982,127006345101462),(983,3350811),(988,3318049),(996,73752998410183409520664726),(998,3252519),(999,11812462749),(1001,3350823),(1002,1769972931565568044),(1004,1783483730447679532),(1005,12685058222),(1006,9298230997419579539660),(1007,1842030525603495980),(1009,1441949),(1010,3285297),(1012,3350833),(1014,14352044320389790793794),(1015,14499618272979467206722),(1019,1540255),(1020,181),(1022,3350845),(1023,3187007),(1026,105015844151461),(1031,3252549),(1032,262474119626695511910847709250),(1033,3318085),(1036,3252551),(1038,16980091054),(1039,10671521928),(1040,14942340130748496445506),(1041,224307217989731),(1043,1121517267924459668),(1044,1121518367436087446),(1045,544992186539229222),(1049,2990417),(1051,140199679328406),(1054,15101296847),(1055,140203236073608),(1056,1540241),(1057,12483698833),(1058,1148541615004549255),(1059,80273342496875),(1067,1026900988382969956),(1070,900800198816596040),(1071,954843394345042004),(1072,1134987379439861884),(1073,1143994578694602878),(1074,963850593599782998),(1075,1035908187637710950),(1076,1008886589873487968),(1081,657604719426961424),(1088,9076843046387410583687),(1093,572010485164728352),(1096,9371954918370355814558),(1097,4612172464368527310884),(1105,3837174995301750185989),(1111,17114120342),(1112,1148555359906750654),(1120,140204243271857),(1124,544996034964398118),(1125,1121527164670107874),(1126,810728206269186100),(1127,140203236540585),(1128,140204243140780),(1129,139103590383803),(1130,127008023060627),(1131,4685909891720273322016),(1132,118211795796103),(1133,118209446748295),(1134,1071984270167023791),(1147,17114800357),(1151,139102919499976),(1159,727940178934501597157513035782),(1165,1761415),(1166,1035946125889519784),(1167,116561924391109),(1168,1148557009711169726),(1170,1523889),(1172,567040920524285304744024907826),(1173,1139534415078768836),(1175,468430992672546863),(1176,31435797858561011640344617),(1177,127008694149255),(1178,125906229428372),(1179,69827377872958),(1180,125906229469332),(1181,1026930674324283433),(1183,17613609731753707957505723450309787652),(1190,17114652849),(1199,157),(1214,117108055801989),(1220,8043748802220925706372),(1232,628933389016735290321900470288),(1234,104466222629009),(1238,463922444504809545),(1239,140202632011933),(1240,549493036447842323),(1241,69827377741886),(1242,51682885672982),(1243,68726255427661),(1244,1098983325056802993),(1245,69825297276990),(1246,1031448024021803144),(1247,463922444504735766),(1248,1117012568181407864),(1249,113260906135695),(1250,1071984270166614182),(1251,125909182521477),(1252,8302039248048467902494),(1253,51682885394454),(1254,140202833797270),(1255,2039989),(1256,69827377725500),(1257,954846142989500446),(1258,1013428127551529110),(1260,9002970490153102114949),(1262,1067452076055625780),(1263,1067469668241670228),(1264,134702322122872),(1265,495453140528439366),(1266,562982392772861988),(1267,990909028157669508),(1268,463922444504834121),(1269,1148505326489878670),(1271,54407196473381263413510174),(1272,135254091743382),(1275,73753182891143743537709225),(1276,118210252128406),(1277,1040449725517078678),(1278,16980582646),(1279,572017632124526614),(1280,12752224425),(1281,9003024534998502449353),(1282,12483698857),(1283,8412724170455587283040),(1285,2040009),(1286,81919253839900),(1288,990909029768831124),(1289,1540265),(1290,15101296841),(1291,135254830145746),(1292,136905640345652),(1293,139103590645948),(1294,1143996227424780340),(1295,981897982156251301),(1296,262470492037476332793191841836),(1297,77078319204407881946759340),(1298,16712106199),(1300,2040052),(1301,1103491867922202676),(1302,135251876823103),(1303,71939646596761015184359593),(1304,17114202271),(1306,14430027942),(1308,11342700679),(1309,118211795378312),(1310,13221683332),(1311,134153036538004),(1312,1040433780048076967),(1313,1116972980930379896),(1314,16980222109),(1316,104465350074518),(1317,806175123181961236),(1318,9372008966515296960686),(1319,47834460618772),(1320,9076838540037124833391),(1321,69825498669118),(1322,14161330326),(1323,7010478902823754031246),(1325,3136252770294392332308),(1326,1819512527466643500),(1327,17114800372),(1328,1144045712428294318),(1330,139104060407987),(1331,1044930232648499336),(1332,1556649),(1333,16912310364),(1334,711649014467035166),(1335,118207634505758),(1336,2150183033198643116711202311913476),(1337,14899929301),(1338,13490266278),(1339,139648111247486),(1340,16979984541),(1341,563017030140600349),(1342,1212425),(1343,13490110609),(1344,71637415128354257066598598),(1345,121504424476732),(1346,12617900199),(1348,10537205893),(1349,9371954918370892693659),(1350,628941247698974383220349649038),(1351,373831758179115028),(1352,274854729019115366590001463342),(1354,2150190453584585897409895756611588),(1355,9002970490152766119957),(1356,127005539770518),(1358,572010484829143110),(1360,3837386693623106936873),(1362,31435797804513967284232230),(1364,69827377856604),(1365,436895898602479645),(1366,3726683702386955296809),(1368,8781695134059420057773),(1369,130857454665901),(1371,140204578291884),(1373,454914145604223049),(1374,130306959974522),(1375,9187541525778134745284),(1376,3394583746320766631956),(1379,103912238432348),(1380,8412616116498780954676),(1381,563017029805252677),(1382,136349576364152),(1383,134153036538020),(1386,105011884277870),(1387,1026930671908069381),(1388,9003056068993060470853),(1389,563009333223923732),(1391,14610298737421724516418),(1393,563003285440069692),(1394,3136252768095167610900),(1395,1098981675319574661),(1396,1098977826827509908),(1397,8117414155483744444549),(1398,108307600261140),(1399,69825297104947),(1400,436895898602676292),(1401,436900846605959197),(1403,74356280566222827522080855),(1404,572025878662602781),(1405,572010484829167686),(1406,2089209),(1407,8560320698775009263749),(1408,68725651243059),(1409,4612100382582213353492),(1410,936843839980814476),(1411,9224480056518695886995),(1412,436896998315434013),(1414,1228821),(1415,572010485164269597),(1416,1108007568553975958),(1417,134705611202728),(1418,10067542025),(1419,11275305000),(1420,13490266260),(1421,954875284611965093),(1422,436900847075696657),(1423,563003286043729937),(1424,1071984268556165296),(1425,140203236565190),(1426,1098996520874180756),(1427,136901949800607),(1429,563017029335293981),(1430,1044962122311188646),(1431,562997787881611284),(1432,562997787881807901),(1433,17114652847),(1434,113260906021007),(1435,121504558719036),(1436,4612235513113438691357),(1437,4058752127208035762198),(1438,1044962122311188649),(1439,562996688168656916),(1440,2150128559605231334346751075393563),(1441,1013420430366113928),(1442,16712122581),(1443,135256373444774),(1445,1071984270032773325),(1446,14430027923),(1448,1062976519612530855),(1449,140204511600855),(1453,33551602663459632861003820),(1454,9076834016644946051240),(1455,135253286338695),(1456,314470321470415540720478142508),(1457,3837386689776091471910),(1458,1130501373072236638),(1460,801732003204415590),(1461,1108011964117090454),(1462,563003286044188704),(1463,253),(1464,3800484189480675614761),(1466,15101255887),(1467,14429765791),(1469,564568361597418515463387291686),(1470,15101313231),(1471,123709488234655),(1472,15101173917),(1473,123709756727453),(1474,463918595878494230),(1475,463918596079820822),(1476,604183656060510382628976263300),(1477,680113368560476191),(1478,9076838540034976899143),(1480,2072825),(1482,105011884302430),(1483,122608365330557),(1484,1148555359571206322),(1486,1049456924771631272),(1487,135251875913751),(1489,2040039),(1490,1228933),(1491,1040453574142902404),(1493,1108007568553590934),(1494,188),(1496,7010550965365929853073),(1499,2089129),(1500,1114133),(1501,9076843046387409870919),(1503,1035937873579024425),(1506,139105000005820),(1507,140204511650014),(1508,572025877991768095),(1509,118211795779765),(1510,1148555360443285679),(1511,14429962406),(1512,69521056619354309393874973),(1513,950370032092782724),(1514,9261364533069014925476),(1515,10134519894),(1517,1013430327111630998),(1518,3837283095438514528273),(1520,1540159),(1521,69827377741916),(1524,9408947485158747136157),(1525,135251876823175),(1526,7822131125819338842196),(1527,463926291520102436),(1528,454914145604149268),(1529,4058752127208035786790),(1530,8191210148874180280465),(1531,1433750),(1532,1031423832416747653),(1533,1148555360443285615),(1534,135255970693295),(1535,47834460635158),(1536,135251877003414),(1538,127006345175190),(1539,74357940935336641697374386),(1540,122057536037014),(1541,136901815607460),(1543,463926292795432998),(1544,17114243222),(1547,792725353370058887),(1550,562996688168853533),(1551,1135011022027219100),(1552,563003286043746333),(1553,1013430870961266750),(1556,9002970490149545255045),(1557,1035950523265114246),(1558,1148553160883159206),(1559,9076870068535266418886),(1560,74961222798610191639552029),(1561,16577634437),(1564,8486403092793753395252),(1566,119989355976491107170304004),(1569,1044945624603099268),(1570,9371972920119112179817),(1571,8412616104406569263134),(1572,8412670170691841892436),(1573,15101296845),(1574,8412616116501197168692),(1575,9298185943824139755625),(1577,6198763614035793461288),(1578,98966181019700),(1580,68725181653069),(1581,140203236565161),(1583,40545916528959928319303275651009159238),(1584,16711868629),(1586,571993285661066193087746924678),(1588,12617908287),(1589,436899747496984607),(1590,1035953266741813289),(1591,135251876896918),(1593,9187577555123835412648),(1596,572010485097603104),(1599,8191210140077483237511),(1600,1144034165945630846),(1601,140200350449823),(1602,69825297080351),(1603,16912310332),(1605,1040455222471213252),(1606,8389484636),(1607,968387732626989206),(1608,68725651243067),(1609,68725651234845),(1610,69827176046639),(1611,72241878047169870420320452),(1612,69825297096763),(1613,11216192405648418635792),(1614,123314344747336099095494722),(1615,37480722203628425615786028),(1616,6087893949474475917320),(1618,262472305868950137102397882384),(1620,9076838537839242789065),(1621,1040453574143418569),(1623,25390246441303524251942918),(1625,7181320242),(1626,58830852235300),(1630,468430992672219143),(1632,486445941273698340),(1634,1148545463832150192),(1635,486445941273698372),(1636,980480551227314684194674253890),(1637,1148544912062988454),(1638,468429892825489444),(1639,8523702366),(1640,140203236507838),(1641,9076870067985376272585),(1642,8560194582591139094664),(1643,1035937876733272169),(1644,3837359659931050491912),(1645,108312969494662),(1648,17114767510),(1650,1026940575633997924),(1651,1040449725718405270),(1652,572025878662856735),(1653,118210252152982),(1654,1148544913002537129),(1656,572024229395554366),(1657,69826370846779),(1658,131404458352762),(1661,12752224429),(1663,269902968788186869195566759980),(1664,86321730224261),(1665,454914145738465353),(1666,1108013067185963183),(1667,981902380337037398),(1668,118211594494087),(1669,50583642480708),(1671,12752224401),(1672,116004651442244),(1673,1040449725382860936),(1674,1117012568382709880),(1675,73752887671172173986431108),(1677,38388006931716396070641746),(1678,9372080983420290474079),(1679,16712106153),(1680,122408425186410819356295234),(1681,119688342092277903713206338),(1684,851249055224471620),(1685,572025878663061566),(1686,8560226111637156855941),(1687,1044949476249747589),(1688,7674750867053080666247),(1689,995412079304810661),(1690,69827377872990),(1691,8117490733720443977873),(1692,936844940431990924),(1693,32946918275626545650696196),(1694,2211030262614319319231187575676989),(1695,468430992672694351),(1696,1107989973884592297),(1697,9408947490108965724358),(1698,17114800359),(1699,1076486768202145926),(1700,1035950524204638342),(1701,1121513419298078868),(1702,122601385640006),(1703,4058752127208774099017),(1706,604186074354943536044875022504),(1708,139105000005852),(1709,10671497351),(1710,4058752127208975425609),(1711,1761428),(1712,14429520007),(1713,54432000286740),(1714,123709353959581),(1716,2089136),(1717,1035941177416278153),(1718,121508719468666),(1719,609136020865038158979241525385),(1721,13355892871),(1722,127554691563655),(1723,118207433212039),(1724,1212551),(1725,1144032512986611838),(1727,76473782561666368001245357),(1728,436899747228942367),(1729,31435871762645741338148927),(1730,38388007003775089955758153),(1731,103912372674652),(1732,9003056068993060610221),(1733,9003074085041173471396),(1734,116004785676310),(1735,16712122597),(1736,86321730297989),(1737,1108003720128938134),(1739,9371702663459204046949),(1741,3837377684775725768740),(1743,1062977070509400240),(1745,15101313225),(1747,75566940623003906559590578),(1749,1098999269653364869),(1750,1121517267790217349),(1751,11342684293),(1752,923334691171475592),(1753,436899747228540957),(1754,67103500524395383366008980),(1756,74357719601440902302261449),(1759,13490266271),(1760,140202833731774),(1763,125908377215123),(1764,1040449725517054102),(1765,1067452079008948356),(1766,69218862391226615509000252),(1767,139104060407965),(1773,1031441426750709908),(1774,127008962560169),(1775,1108003719927685270),(1777,16980582615),(1779,1098995421161300116),(1780,11342610565),(1781,10537320581),(1782,1121499673456427156),(1783,1108007568553951367),(1784,1108003719927357575),(1785,2040037),(1787,127554691580039),(1788,1646727),(1789,17614238560735380151456110419145769004),(1791,8560329692229227577479),(1792,138003609215111),(1795,1031445275242733749),(1796,122060220211335),(1799,1098995421161226387),(1801,140201759989950),(1802,936859236700815493),(1803,2039977),(1804,563017029805056045),(1807,1031442526463713481),(1808,110510986133639),(1809,436900845800644625),(1810,563017029469773901),(1812,114358941221000),(1813,1761416),(1814,6161680925769783910408),(1815,968378385436033174),(1816,1108007568822427798),(1818,70126147096801536703266948),(1819,1044958822098567304),(1821,752158319288533062),(1822,14899929286),(1823,4612100380382988746797),(1825,135251877028009),(1827,135254360342726),(1828,64383048409795006278131837),(1829,831924723608170158329017245737),(1830,436899746758762513),(1831,563003284634443793),(1832,140200484135007),(1833,436900846605951005),(1834,1031442526463664276),(1835,4021858626415561875526),(1836,1067469673342738564),(1837,1144031963700273247),(1838,572025879535558743),(1839,563003285574426644),(1840,9371909846632638414880),(1841,604184865318429938479321612420),(1842,117111478722729),(1844,711654512695975969),(1845,134705677934742),(1846,468429893160902701),(1847,123709957972125),(1848,69826371084375),(1849,118208171507848),(1851,53332622811168),(1852,127555161366663),(1853,1116979029250982008),(1854,9371954918371362455710),(1856,9076870068535265902742),(1857,130857387729065),(1858,8412679160296561352741),(1859,9298059812248247607377),(1861,1071984268623061157),(1864,1008926177124515936),(1865,262470492037476332790507159556),(1867,14899929235),(1869,135254360178866),(1870,14430134462),(1871,67103316016415098771914884),(1872,76773430936396023015604244),(1873,572004986935435337),(1875,8560329705974398263431),(1878,1648378493358686257),(1879,4612068857384821760029),(1880,1182081070102033059742419758270957438919294980),(1882,120960574890117),(1883,8117526773515532419205),(1884,572010485164728400),(1888,68726725238869),(1889,122060220711071),(1891,135802303979684),(1892,1652879341253935148),(1893,555361926459572833109540019335185274494999),(1894,963883583378350217),(1895,14295728309),(1896,1035941177416278183),(1897,69827377856572),(1898,14295474326),(1899,13355778183),(1901,32947065759492297493610504),(1902,17614096576439003086086871210206224390),(1903,3726512549656854413353),(1904,1035941177416278159),(1905,563000536124137532),(1906,572024229798355023),(1907,563005484866117705),(1908,1643872141999194156),(1909,144297005627753958997277645950011090026500),(1911,2576170584953281332432423753203756),(1912,68726725271643),(1913,68726724976693),(1914,963883583378350231),(1915,1441951),(1916,1031448023216472260),(1917,990909025943101573),(1920,61)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144404c8a1511cd 0x45c13380030046 0x26600689b50946 0x2644768521162d) (w 0x67207ec0030046 0x16c42d680051d96 0x23b407e84bf0982 0x238c051806d0132)) (q (w 0x26d425184dd0096 0x3600680030046 0xdca011c43307e1 0xd0c0a5406d924a) (w 0x195c6a7875b1322 0xacc04cc6550ca6 0x28e001800d11e6 0x1d642bc8dbf117d))) (q (q (w 0xc47986530cae 0x3448680a31296 0x7a42fe89908147 0x3f632a865303aa) (w 0x37744c3838f0bb5 0x194c3288d4f1322 0xc00688f30caa 0x45c07e82ea8267)) (q (w 0xc00688f3136a 0xc06888f28297 0x3405189a3121a 0x30744af88a08147) (w 0x268c04c894a81a3 0x25ec27c82231632 0x88445f415d9142 0x3cc0ae82590ad2)))) (q (q (q (w 0x3444cf84d901ce 0x1b04155800311e6 0x128c05186550cae 0x2da2051c55d001a) (w 0x2646a781330346 0x1b0407e82ab0ca6 0x23cc32a84a30cae 0xb9a04cc00d0006)) (q (w 0x268c45f870306d2 0x25ea068c5670ad2 0x130c1c580d1013e 0xc47980fd0146) (w 0x195432b86c10556 0x3404c894b0946 0x52c38189a28007 0xaac32980030eb2))) (q (q (w 0x195425186570d82 0xa441924003801a 0xfda006ca130fc6 0xe8c204409995b2) (w 0x1ba43a940a3891e 0x92c05a40d18566 0x3152099c27101fb 0xba20a5c1431bd2)) (q (w 0x1fe40a5415d972a 0x390c3ed414b81ce 0x6c597886082e3 0xcbc0888acc8307) (w 0xacc13c419f8006 0x3b1c0dd82388347 0x290c0f382eb05ca 0x4440cf81a30202))))) (q (q (q (q (w 0x4061598003065e 0x346080810701a1 0x40616d8b3f134d 0x35c096810b1485) (w 0x128c00188a50202 0x1f6c11c8a48820f 0x2cfc4f0410b865a 0x36452141118946)) (q (w 0xb9411d81e7061a 0x300411c86cd1492 0x4445738acf0376 0x229408081070216) (w 0x36615980030946 0x2ba43ed82391a81 0x1ba437e82b31bda 0x41e15981708203))) (q (q (w 0x41c21689fd0305 0x1bf408080d7025a 0x6ec605410181b2 0x1bf408081071802) (w 0x52c15980d101b2 0x366766821c81a3 0x1aaa080c01d0ef5 0x2862083c36f19ea)) (q (w 0x347c488410b967e 0x2444251810b0006 0x344006888f0006 0x49c52140d18296) (w 0x159c4da410b8242 0x52e2c889c08223 0x21720b8c6930d5d 0x1c443141218242)))) (q (q (q (w 0x1ec03888608307 0x229c2918aba833f 0x69676b83e48347 0x17ac2f380391cb1) (w 0x77670b89108377 0x62110c25706ed 0x1962111c5370a8e 0x12643d1424980be)) (q (w 0x17a2116c09f045a 0x2702129c66d0742 0x33a132c5850b1e 0x542067c5370446) (w 0x362111c5350a8a 0xae44e2846d140a 0x3660f48a990562 0x1034208846507c9))) (q (q (w 0x9b633d860e84cf 0x17aa013c02714b5 0xe1213cc6c30d9e 0x146451042b196be) (w 0xc3c63442bf8a52 0xb6e774866685ab 0x128c4af8c1d1149 0xbee24886b285f3)) (q (w 0xc36091812d10b9 0xc561e483c51d25 0x22a2136c3b704d9 0x16c1f0431f81e6) (w 0xcb623e8bdc80b7 0x1c5219dca0b1201 0xdec056433d8c82 0xb9c5428b5c815b)))))) (q (q (q (q (q (w 0xd8603e8d008697 0x1bac2f286770bd5 0xda60398a4286cf 0xe061d481cb0bd5) (w 0x1aca1cac6c70c15 0x24941d08a1f090e 0xe5e2f385e50e52 0xa4a1cdc2f106a5)) (q (w 0x1b541cb43c98572 0x19ac3758bc511a6 0xf2e6cb898e872f 0x23821f4c6970c19) (w 0x1eb2202c9090c4e 0x3012209c2390246 0x39c57644218252 0x10ae0948bf6884f))) (q (q (w 0xe5a216c3571185 0xd5c45c43978c7a 0x4c00b885c8867 0x1a3440e443b8032) (w 0x234c492445f8d56 0x8ec52083e889af 0x6fc53343e98dfe 0x1a243458c8089b7)) (q (w 0x13de3838e8089e3 0x36e21b4c07d06d1 0x187466044f98d16 0xabc1568eea89f7) (w 0x8ea28dc6bd09fb 0xd440c8452b9a0a 0x15163168d8a8a6b 0x2c9a2a4c3510f59)))) (q (q (q (w 0x15961a8823b0572 0x2baa2b8c1ab058d 0x2bbc1644577820a 0x16be03382028aff) (w 0x334a106c2750419 0x18f412942758e0a 0x16fe30e8aa084a7 0x34121c0c6f30701)) (q (w 0x18d427c45c58e0e 0x17261b589b889f3 0x2eaa2e8c6e718e5 0xdec53845d38e12) (w 0xffe1be83fe8bab 0x2d9218ac37d0629 0xd7c5f445d98db2 0x36631b80d88bdf))) (q (q (w 0x35722fac3c11db9 0xc6c75745f78c36 0xad607d82b48bfb 0x52a2fac37d0be9) (w 0x11b477a414b8b0e 0x11b67418ddd01b2 0xd461a88bf5007d 0x102217bc2f702a5)) (q (w 0x24021dac149076a 0x2452302c89501e6 0x124c0a5461b863e 0x5520a5c5c30b7a) (w 0x163c2c288450032 0x187649d88e682ab 0x31b4477861911e1 0x187431288ee8c83))))) (q (q (q (q (w 0x18844cc461d9276 0x1b74174465991f6 0x18644cc465d8d9e 0x18644854677931e) (w 0x281c4bc46839212 0xbbc1a1875e8d1f 0x184430786dd0cf6 0x2a7426f83b7022e)) (q (w 0x299a348c5670e0e 0x136c04d4693810e 0x17cc26e44db98aa 0x189430c89488be7) (w 0x251c30f89848d2f 0x3b3451746978d2e 0x79611b868d03ca 0x8de36a86c70e99))) (q (q (w 0xa4c36e82b907d1 0x7821f4c1e90f42 0xdc26741e18082 0x1a7e14b83728d1b) (w 0x31a366c8d70b65 0x6bc48746e39086 0x1c7e05481908ddf 0x1c9629c854b1381)) (q (w 0x89a13bc2770475 0x2bfa113c1e90e0e 0x2bda393c5cb038a 0xd0c33d860f138a) (w 0x1a4435b89bb0eb2 0x2cf2348c7070ace 0xb22394c389070a 0x1c8427f472b855e)))) (q (q (q (w 0xeca39bc56f0952 0xab4164443f887e 0x185436e82928e73 0x26ec1db867b0686) (w 0x1c1c26f84e313fe 0xe0a3a1c1170c2b 0xebc1d580170032 0xdf41bf84dc8757)) (q (w 0x14e42a5815086fb 0x152e25484de86ff 0xca43b7879501f1 0x1ddc08d8c3c8e8f) (w 0x16cc28b8cc88e9b 0x2e3426e45179cee 0xb5e09182d68ea3 0x1d464dd87510ebd))) (q (q (w 0x1d4e07f810d10d1 0x24aa062c0a50189 0x4c00c83870706 0x20f447f8493002e) (w 0x1d5e2a08a150b86 0x1c36498870d059d 0x15123b0c2390f59 0xc3c76f47738dd6)) (q (w 0x1df61ac89208ef7 0x32ba2e8c5d10e29 0xf823c0c2cf055e 0x1b7c173478588d6) (w 0x2a2c0c847898da2 0x18a4102478f8316 0x24940b846298362 0x2f1a0b8c327103a))))))) (q (q (q (q (q (q (w 0x2e7c60743278b0a 0x16e23c8c3bf09c6 0xcc46aa4485890a 0x356450d86d5066a) (w 0x2ac01447938cd6 0x2ae19887488053 0x1332198c12907e9 0x7bc1494749874a)) (q (w 0x30f408c874c8f2f 0x3b7c3c089308e9b 0x8cc4d247818362 0x1e6e66789a28f33) (w 0x1eae3ac82710d09 0x137426f804b07fd 0x1ef608484ce8f77 0x1e661ab87990f59))) (q (q (w 0xefc35d81df09c5 0x26ec4d641df935a 0x1d7e1a3875e8f7f 0xddc1ba82811039) (w 0x190c20842818192 0xe723e0c3a5010e 0x1f0e1fc83f10042 0x1f164cc861f12a5)) (q (w 0x1f1e485861f1201 0xb7e16f834f0791 0xbba1a7c10d1c69 0x3fc0c14137826e) (w 0xf820c1cba5028e 0xf26305860d00c2 0x16ca09bc1ef026d 0x5ca3ebc47d0332)))) (q (q (q (w 0x33b44b640b7816e 0x23cc4d189911296 0x1fae09889fa82e7 0x8ea3f8c58b09d1) (w 0x1cbc2e2860b1562 0x253445886d50e5a 0x252a397c3590d12 0x316c13a88f30c56)) (q (w 0x2ccc0b442758d12 0x268c4c88359129a 0x1fd660889a282d3 0x18b44c381b11969) (w 0x268c4c887090e5e 0x1b2c52f47fb92da 0x268c4b681310342 0x25b409887f49007))) (q (q (w 0x1fec46788f28feb 0x172c13a87f5121a 0x2644401899b130e 0x1cba13ac96d1346) (w 0x25b44d187090c6e 0x1fd63fd88f31322 0x266c313862502e5 0x24320b9c2751006)) (q (w 0x5a60b987f502d2 0x268a0b9c07d12f9 0x12b427442758efa 0x268c67082748efb) (w 0x273213ac7090262 0x75430147f58262 0x194c27585d3076e 0x22822e9c1310caa))))) (q (q (q (q (w 0x37c461088471bd6 0x6841728e9d0576 0x15742cd88bf06b2 0x267c09887090ba6) (w 0x5a413a87f512f6 0x211a0b4c96d1346 0x2e940a380fb0c96 0x4c418d88a10286)) (q (w 0x243456a82ec84eb 0x194c32b8c8704ea 0x9d64cf81310e12 0x642176c9f109d9) (w 0x2dbc13a45d388de 0x17ee31085fa84eb 0x13a2301c68b185d 0x34bc1c146558d92))) (q (q (w 0x25b413a81688caf 0x9d654784c082d3 0x106c24886991d15 0x19bc0e647f58462) (w 0x1e2c28e87468ff7 0x1e2e194877715be 0xd3e267834f0999 0x258c4c689bd12a1)) (q (w 0x10e433348039302 0x114c35d84dc9013 0xc8c492480b9a7e 0x19cc19a874e8647) (w 0x19ce3618b46866b 0x13a23a7c5850a61 0x1624242480d879e 0x206e1c78cc6890b)))) (q (q (q (w 0x391a406c5891019 0x124c0a848258e12 0x195636186549063 0x16823f8c7010fe1) (w 0x142627584ef0a12 0x16861d286430bd1 0x20d609d81350705 0xbd46f481210285)) (q (w 0x1da2090c8b301ce 0x137217acb230f0a 0x2812136cd3504da 0x27e23c2c2eb0572) (w 0x184241483986ae 0x14fc266483b9646 0xc642b848458756 0x1b2c36f8de68ae3))) (q (q (w 0x22ae28a84189093 0x22c61c2838709d1 0x2e6245fc12d17d5 0x94411d8ab7060a) (w 0xd64599837506e2 0x1eb414184f6919f 0x225a3d6c23103da 0xc6c76f48d387e6)) (q (w 0x235c35f84e491af 0x225c31d88e912b2 0x257c38a8e17021e 0x282c4a083bf022e) (w 0x1fe44818ba312b6 0x22d409889550af2 0x30844ab44e58252 0x4c44aa857909ca)))))) (q (q (q (q (q (w 0x257c44b8129116a 0x235e15c892489cb 0x2edc5ae88df86ea 0x25941ac8bad183e) (w 0x1fe437e873509ca 0x258a272c95f1746 0x139627288e396de 0x1594472c2a306e9)) (q (w 0x2daa2b2c42b06ae 0x1bf470b8a290d96 0x13965d184e511d3 0x23be254856f1359) (w 0x86c6ba807b0e51 0x195a394c2d703d2 0x1c1446a84071be2 0x372c55f465787aa))) (q (q (w 0x23c631d86e50bd6 0xeca3b9c66b0ee5 0x10dc01148f58756 0x15f638b857c8047) (w 0x4c45398c2b09dd 0x288238bc4ad0e12 0x3b40fc490f88ae 0x3b425384c083f3)) (q (w 0x248630f83f89233 0x1302495c46507c5 0x162c2e043398672 0x25be2a184ce925b) (w 0x160c4bec5330b79 0x4e41ab82ee9327 0x4e41a8499b8e12 0x22c62ae88b086a3)))) (q (q (q (w 0x26762548ef109b9 0x37ba4d2c5891bdd 0x1adc27049b98b06 0x26f608684d289c3) (w 0x273603b806f10c9 0x3b7a166cb010599 0x125464049d79602 0x32f45c249db8916)) (q (w 0x16840db89530f8a 0x26640f9893d0b9a 0x1bc43308544836f 0xefc6e689528b43) (w 0x266432c8a950bfe 0x23ec0d8898f0b42 0x1d0435a893d1346 0x16863a282470352))) (q (q (w 0x198c18a825909b9 0x268c4cc81b7131e 0x1adc35a86b909b2 0x91c0d487410e3a) (w 0x3a42d087450cc2 0xaf475080e701de 0x324c2fe89650456 0x1ca20dbc5270636)) (q (w 0x16840db81a90c6e 0x3a8407380ef01d2 0xc6c64989650456 0x3a615e85270bfa) (w 0x12fa077c5211355 0x39941d941b7842e 0x1c4c36887331bce 0x70c0e082130dce))))) (q (q (q (q (w 0x24544b28a1d0ba2 0x11ec29285b48383 0x85e1ed86028427 0x8c4127825b1499) (w 0x16862f184d284b3 0x1a320e0c1c11351 0x19b42f245d18076 0x1a3614a83248bc7)) (q (w 0x4340e6824f0441 0x1c5419e86d10b42 0xcf615e86e7168a 0x7422d0c02d0291) (w 0x168219ec2bd067a 0x38c219ec33d021a 0xcf44d447138b2e 0xcf470b89a8867b))) (q (q (w 0x1c762568d4a867b 0x7064b2833d0381 0xcf660082b90475 0x6a42e885110455) (w 0x218c6b988d893c3 0x259401b80ff1af6 0xec6bd814291b3 0x1bc446c84ad09a6)) (q (w 0x11ac1d5403b92ca 0x12b45d384ef0a02 0x2fbc4cc48d98e0a 0x2f2c68b838b13f6) (w 0x74415e86f5143a 0x23ec4c784ad0352 0xee4b2803b0262 0xec01b802d0281)))) (q (q (q (w 0x14cc6da403b8262 0x312a0a0c4ad0b06 0x264c64046f58a7e 0x50a4f6cb750dea) (w 0xec09881838306 0x172c596403b92ca 0x39c1678a1c93e3 0xdc6f449f38352)) (q (w 0xdc53b8182806f 0x1a43a3403792ca 0xbc407488a88307 0x2dbc4d58a1d0212) (w 0x7044b2803b12ea 0x29da01dc03711f6 0x260c01d81430b42 0x3a62938db28077))) (q (q (w 0x32044ed82950051 0x371c29f85330112 0xb443189e7039e 0x35e412b87db065e) (w 0x245450e8ecf0292 0xa601d8965006e 0x150c454831b13c1 0x2dbc4d581ff0ba2)) (q (w 0xc6c4f941c1821e 0xa40e081091152 0x26ac01b803b021e 0x13f2014c96516de) (w 0x254c5b48659077e 0x22fc6fc805d0e0e 0x6bc15586bd14ee 0x268c16782c9062e)))))))) (q (q (q (q (q (q (q (w 0xc6c08788fb127a 0x3fc08488631152 0x2dbc4d580e7143a 0x10c41ce403792ca) (w 0xde01b81fe8077 0x259401b89ed12e9 0x1762c18e30806f 0x25ba0e0c3a71379)) (q (w 0x8fc16741cf8212 0x19d417d41ff8482 0x19b431f86b28483 0xcbe09284ee85f7) (w 0x10c64c483cf0025 0x1404233844102a1 0x16863688b4489fb 0x2ca2e8c53302a1))) (q (q (w 0x2c4c5124285850a 0x1b465d18e170cb3 0x1bf445fcb451205 0x37cc48489051a06) (w 0x191448085110da2 0x312c0a846458e2a 0x19142d08dac927b 0x242c4f489008b43)) (q (w 0x168448187150c66 0x24f22d0ca0b0aba 0x241449ec5890b06 0x19142de86450b42) (w 0x31545d188e88b43 0x49446645a18b42 0xa0c11d4645825e 0x23a65b789128507)))) (q (q (q (w 0x22b24b7c4971a71 0x122441849898ada 0x151e2a381509063 0x2dd473780cf0b79) (w 0x24f649e85bc819f 0x33c49e85830a8d 0x1ac49040cf96ea 0x12744808c3910e2)) (q (w 0x151e48584770932 0x244c69a855d0b81 0x2486354867b16de 0x198455485110b85) (w 0x244c47085471242 0x151e2d0891116de 0x244c41885331845 0x97c141492196de))) (q (q (w 0xa0e18186b30d62 0x1f1c06889211205 0xddc1a182830932 0x168448882a706ea) (w 0x1bd42e840d18a8e 0x174649e8b750a8f 0x2f72358c3c307ed 0x127442588711012)) (q (w 0x19fc354877908ee 0x2486330890d0cf6 0x18844908be1126d 0xa5c34c492191c2) (w 0x240424c8d9f0d52 0xc3c18e86611242 0x223c3a0873d1926 0x24f45ba80cf0a22))))) (q (q (q (q (w 0x24142e687550e36 0x1684488890b01a2 0x5c426b86b2819f 0x1bac3c982230912) (w 0x1734067891313ba 0x14bc1a282be819f 0x307c22b857d02c6 0x24dc69a89e304c2)) (q (w 0x20c433d869909ea 0x199435986ab0912 0x1d0439f86610cc6 0x1d5448688fd061e) (w 0x242c489871b0b4a 0x198440d890082e3 0x19ec2ae86ab1b46 0xdcc1a189371366))) (q (q (w 0x174448142238c42 0x244c48481710446 0x33c068890516de 0x244448588e10c42) (w 0xae45ae40cf8b42 0xa8c49287090472 0x34448280cf052e 0x5c66948376819f)) (q (w 0x148468186591209 0x35144848b451206 0x168448388e911ee 0x397448242238dee) (w 0xc7647486e5144a 0x5c21b9ce5d11d1 0x1c542908ac90d42 0xdcc4828c611206)))) (q (q (q (w 0x24541f3867b063a 0x23a42d089070446 0x1c3c36388ca82e3 0x1bec32c831d8c66) (w 0x1be418e437382e2 0x159c4f488be863b 0xdcc4828223122a 0x241c0b8831d1216)) (q (w 0x24440ee86fd0b42 0x17020b8c9110676 0x235c1b741dd9c26 0xd5c09c82ec8447) (w 0x15742b688ad05db 0x1fdc14b8324863b 0x19ec69a433b8f9e 0x1f8c346884086e7))) (q (q (w 0x34d45dd84dc8a5f 0x2eb46b68a148afb 0x22b41548ef68b43 0x222c0cc819510e2) (w 0x241c290895f111e 0x1cbc48a871b0b42 0x2dbc48986170e0e 0x1884485862b1202)) (q (w 0x241a2d0c1710006 0x237c17445d1925a 0x245438083590262 0x135a2d0c5a1120a) (w 0x54214bc297103a 0x1b8226bc6f1108a 0x35c06d84ed0a16 0x236407086e08cb3)))))) (q (q (q (q (q (w 0x196426884d30a0a 0x172c38286f1095a 0x85e382821681c3 0x5441d5866d03ed) (w 0x1c9c46680e1042e 0x18ac2e588e11d4e 0x1bc430b89010f8e 0xf5427e84068cb3)) (q (w 0x604275468d9956 0x103427e807f00ea 0x4342144075880e 0x387c24881511b8e) (w 0x3954231807507ae 0x188447087c1074a 0xe94231868d1216 0x344a03ac6170cb2))) (q (q (w 0x3ad43224181810e 0x27ec0c084fd08c7 0x313434184051956 0x38203ac4ad00ea) (w 0x361c48940118022 0x60611a88cc81c3 0x196609c870909e5 0xeca142c4750509)) (q (w 0x1c2450b43b38de2 0x126c726887088eb 0x63a346c51108ee 0x316c47046c78272) (w 0x24043e38c4d0c56 0x1014043883e8def 0x185c39746838d06 0xea413346f98e06)))) (q (q (q (w 0x238404384db001e 0x1a0c37c890b0c42 0x185c27e86f708ea 0x3ae423a890489b7) (w 0x144423b84db122a 0x1544281890709fa 0xf8226dcb6f0882 0x3134341cb231076)) (q (w 0x7d41a046f78f8e 0xddc48f83750606 0x14dc37cc8e1054e 0x2404626862b1062) (w 0x126426d8b6f0882 0x14cc41844db89b6 0x3a0a393c4db0e1f 0x2384220815108d2))) (q (q (w 0x31343e389010c56 0x1bdc75c891488d3 0x144423b8469084a 0x1d44828727120e) (w 0x1a34483446989b6 0x14ec44784690e4e 0x121c0a844db89b6 0x11a6220846909b6)) (q (w 0xfc403586f91591 0x1c1427483b707f2 0x140c4818003120a 0x240443885330a6e) (w 0x11dc24c849d1062 0x11a45b7844109fa 0x14de5e3891489b7 0x5bc07d81050851))))) (q (q (q (q (w 0x13cc0c683df0182 0x16b42b688ad0256 0x141c38289d1061e 0x13f448989070a06) (w 0x109424f84770a22 0x2dbc2aa84410aa2 0x1544282853709b6 0x13f45b7844109b6)) (q (w 0x13f42a885031952 0x1c145b784db0882 0x30427e8a728183 0x5be2828bc68183) (w 0x1bfc0b785ef0aad 0x22b42d68567122a 0x11dc06089051b02 0x241c22084fd0a22))) (q (q (w 0x1912060cb6f09b6 0x65c2da416f8226 0x1264438890709b7 0x4ac45684770936) (w 0x140e28184748a0b 0x14de22084fd0862 0x13f429b850509d5 0x2940c645058a22)) (q (w 0x4ac275892b00be 0x30427e8537915a 0x245229dc5070a0a 0x54429d856d02ce) (w 0x14ee1548441091a 0x13f444781950a6d 0x141c29d85050182 0x16b4220848d02a2)))) (q (q (q (w 0x30628884770b6a 0x119429bcec31159 0x304438849f032e 0x144423b85a50b6a) (w 0x306282844109fa 0x241c27e85031061 0x1a8c1ba40c18182 0x3604456835f0ed2)) (q (w 0x144423b870f120e 0x2414001890309fa 0x241a1afc4690182 0xd7c48a8eb90e1e) (w 0x30448280031206 0x5c4288847708d2 0x133c1d984d08183 0x15742b6853686bf))) (q (q (w 0x165c2cc81508767 0x127e01285d488d3 0xb7636f82dd09e5 0x13aa27ec07d17a5) (w 0x2242281c12b08d2 0xe3457845058836 0x85e31682168a6f 0xfc229dc7ab0eb9)) (q (w 0x15ac23c875908b2 0x31603780c48aab 0xfc41fd80430799 0x15ac23c85ac8b2f) (w 0x1cf40998d348bdf 0x1c6c4d989d105e6 0x170406085bc8267 0xb945ca89148d1b))))))) (q (q (q (q (q (q (w 0x1be61ef8dc88def 0x1c2415d813505d5 0x100615484008e1f 0x2c44072850d0861) (w 0x133c1cf8463065e 0x12b426886cb0d86 0x24042568d08865f 0x14360868c2888c7)) (q (w 0x1c9e322813d1df5 0x6043c9c10d1df5 0x160c0a8853f0e4e 0x33a3d5c68d0b12) (w 0x2f6c2c484d70c9a 0x1c402a8e090df2 0x1c2c25687ab025e 0x24542c5868c89af))) (q (q (w 0x11f426d44d789ae 0x22b428888711202 0x4ac393807700fa 0x38240c044db8c8a) (w 0x1bb41bf850d0b32 0xdfe26d88ad095a 0x14341c58e0f1199 0x13b41db86c307ee)) (q (w 0x12b423485031c12 0x624371450380c6 0x3fc42480e502be 0x1bc03b8e9f119a) (w 0x11344478e4f10e2 0xf9c281841b0a9a 0x22b40608075095a 0x3061bf891309b6)))) (q (q (q (w 0x27ec46682bb1239 0x2404231808700fa 0x157471140e5895a 0x3940378e0910e2) (w 0x13b42ae85b282bf 0x21c4361847d032e 0x57c0c080770a1a 0x10c20afc4ad01ca)) (q (w 0xcbc0a08b4d0a7e 0x1cc03e88cd01fe 0x57c483814189ae 0x13bc1db83f682bf) (w 0x134426786c30716 0xecc3eb4181895a 0x23346ad805510e2 0x1e4c0c08a0d01fe))) (q (q (w 0x50448380e50182 0x1d40af88ad13de 0x1d603184b909b2 0x379c28083fd11e9) (w 0x233407f88270e3a 0x14342778ddf00aa 0x244437386fb1052 0x244202ac4ad00ea)) (q (w 0xbc483871d09ae 0x191409e84db00fa 0x1d60b7805580aa 0x15603a8055028d) (w 0xd2203ac2450bc1 0x1d7469a82711932 0x30641088070e36 0x3962c1858902a1))))) (q (q (q (q (w 0x28e40f485d307c5 0xdb20a0c3f506ae 0xc940ba415f864a 0xec20b7c2951086) (w 0xb9a01ac0350892 0x5d6381876d0db2 0x1b320c0c4511015 0x48c42f41898ace)) (q (w 0x94413b4245825a 0x100c6b542518606 0xbba13bcddf09de 0x7a44e2860f09ce) (w 0x3b2214ac7070c6e 0x26cc29d8c9904e2 0xcbe38d856f1ce2 0x2202010c0210731))) (q (q (w 0x36221bfc70707b2 0x398c31786f30b96 0xe6637985cb038e 0x30121d8c303147d) (w 0x1bcc06e83b101c6 0x28fc06b8c0481c7 0x38c37083070616 0x1bcc15985cb0e0e)) (q (w 0x7b46c4823a81c7 0xc1e07186f30b96 0xc1c15980d705d5 0x97c16c40d78e0e) (w 0xec637981c70bce 0x35c1d88bfd0475 0x1c1c07183070c1a 0x2fe206bc2b30b96)))) (q (q (q (w 0x1bcc0e583810376 0x8ec25b8c0681c7 0x6ec337842505b2 0x72c1c085e707c2) (w 0x254a16cc6f3001e 0x1e5a183c8fb0c56 0x35c1cc88610472 0xe662e582b301c6)) (q (w 0x29b40e38b8b0f91 0x217c432838710c6 0x18443ed81ef159e 0x1bcc38382b10b8a) (w 0x172c15980e301ae 0x38c1ab842081c7 0x7bc16c838481c7 0x1c1c306860b11ba))) (q (q (w 0x1a2406b82b30b96 0x6ec1bf83828563 0x71c1d885eb0072 0x35c37982b30b96) (w 0x38e15880e28073 0x5a0ddc6f31b11 0x1b8425783ab0bc6 0xf8402f82ef0616)) (q (w 0x8ec37982b30c12 0x38c2e585c50376 0xe0a02fc68b0e0e 0x21820ddc5eb15fe) (w 0xa466d866b1c92 0x72c1c386890972 0x17c30881ef0376 0x172c37982b301ae)))))) (q (q (q (q (q (w 0x336c2f2870701c6 0x17c30881ef0376 0x38c06b86f30b96 0x72c0dd405f8e0e) (w 0x183430581ef070a 0x38c06b86f30b96 0x1a7420341c78e0e 0xe041d283850bca)) (q (w 0x38c0e3805f06fe 0x17e06b86f30b96 0x35c0dd8cdb1795 0x38e37985cb00be) (w 0x6ee38383df1101 0xe0c1d6868b0025 0x1c644588758838f 0x10741c386e109e2))) (q (q (w 0x1cc40e385eb0396 0x7b433d80390476 0xacc38386110c16 0x6ec07180d70de6) (w 0x14aa0e3c5cb00be 0x17ac1d680130e62 0x1c1c01c83850396 0x38c06b86f30566)) (q (w 0x71c1ed85cb0376 0x138201cc62d00be 0x1c1c09b405f822e 0x38e1ac836c81af) (w 0x241209bc3ab0bc9 0x71e48189110006 0xada09bc6f1026d 0x108a0e5c4a50a32)))) (q (q (q (w 0x2012158c0ff021a 0xb9410e82b38572 0x18e439480871532 0x6344f5859c85b3) (w 0xe0c05881611916 0xac404183850852 0x51c5d280ff0212 0x8c46fc8ce70286)) (q (w 0xb620b0c5490466 0xbcc07e418d83d2 0x7dc699877281fb 0x1bc46d342d98cd6) (w 0x16cc28a8dfa85df 0x13ba185ce770b62 0x236c3848a9907c6 0x2aa421a8e568703))) (q (q (w 0x9c469a40238046 0x27021d9c9b30763 0x29221ecc5330a7e 0x1bc43a443e186aa) (w 0xff6396874e87eb 0x180a201c1391071 0x12cc4dc44218c5a 0x1136381872e8893)) (q (w 0x1b1a128c2510505 0x194407e428386ae 0x11463298b5a81fb 0x6da231c1290f31) (w 0x8c40f241b7871e 0xdf61be874c83cb 0xbd21a7c6f1069d 0x333c06042f59076))))) (q (q (q (q (w 0x254430f89968183 0x265c30c898c8967 0x135e116810e896f 0x79411d82570e51) (w 0xddc12883030912 0x135c34b82a706ea 0x7d20f2c10f0c2e 0x124c11c81bf0422)) (q (w 0xa9c1ba837704a2 0x8b40f2810f0c2e 0xc25c84d9021e 0x9461c58ef883cb) (w 0x12fc2608c8d093d 0x9e43fd81f68607 0x1e6c3dd449f8d86 0x3b0469e8d0a89af))) (q (q (w 0x128c20a85190ec6 0x4c1c28b22882b 0x136e6408019002e 0xc9a270c61b0981) (w 0x140450a43278e5a 0x257c44644f19b46 0x24e421385e88a07 0x198476944278386)) (q (w 0x934213852b861e 0x109e2f98d34849b 0x137425f83b704a1 0x368c50a855d0a22) (w 0x8b432042518946 0x342a2a6c2510006 0x146476084150bae 0x346c181459d8006)))) (q (q (q (w 0x15742dd85110ba7 0x1c6c32d8e2509ae 0xf9c25180030b3a 0x1d542a685f10932) (w 0x263431388f88b77 0xedc6a685b88bc3 0x1f743548a810896 0x17842dd83cb0d12)) (q (w 0x128c5b784b9045a 0x94424c80030c2e 0x253466242518a9a 0x136c3128ce48797) (w 0x2acc24484930876 0x1d5430b8689064e 0x1acc2498210864f 0xa7c33781f5037e))) (q (q (w 0x185c1938cd70d2e 0x124c15382fa83eb 0x335c34b80cd0423 0xa5417a861c819b) (w 0x84421d42958d12 0x335c34b80cd0c3e 0x1e842c78585052a 0x9440fa84d903ae)) (q (w 0x227a066c4b90006 0x1b020ebc8950c3e 0x37da0faccb31022 0x846001861703d6) (w 0xa564a8862b11f1 0xa7e47388f30159 0x238217ac0391201 0xe617a862b0072))))))))) (q (q (q (q (q (q (q (q (w 0x15e4459835701ad 0x127c14f857d0c56 0x14640fa82ab055e 0x293c260838b06f6) (w 0xf400785f10c2e 0x1c6c71285cb0b9a 0x128c5b782950cb6 0x35e0018039057a)) (q (w 0x15bc1608c870831 0x216c411853b0d82 0xe406b8329000a 0x128c38d8e250cb6) (w 0xa542e6803d0be2 0xc5b782510422 0x9440018211060e 0x56c30e40d7819a))) (q (q (w 0x128c1368579188e 0x7ac5b78c4f0c2e 0xc0668c450c3a 0x2ffa06bc0d704a2) (w 0x2b7c1ff877701a6 0x84608b80d883d7 0xca136c61d09b2 0x15dc0bb88750116)) (q (w 0x10c15a885d020a 0x7ac1368bff008e 0x173c76986c1061e 0x17c45278ad70bae) (w 0x22543d98511128e 0x11fc62385d30a5a 0x16744a587ef105e 0x196c38d8e25122e)))) (q (q (q (w 0x128c5b78003189e 0xcc090861c8067 0x17c426b855d0af2 0x196c2ce871b1c4a) (w 0x31142518b6f189e 0x94406680d70006 0x386433340338b4a 0x143c588511552)) (q (w 0x22e38d80f501da 0x1d043b7824b0ab5 0x14b407880eb1552 0x11444e40eb8e36) (w 0x18740458c4d01d6 0x311432d871b1c4a 0x9445b78c4f019a 0x189449389870946))) (q (q (w 0x2b2022c0030066 0x14645ff81f501a6 0x128c52784c107d6 0x22e00186251c4a) (w 0x216c20c856f0a75 0x249c022808a81a7 0x196c0198625130e 0x2dbc627871b0946)) (q (w 0x3342f88003188a 0x8445ff404584a2 0x187401980450782 0xce128800309b2) (w 0xc30b84d9044d 0xcc2e580d704a2 0xe45958502808b 0xcc128871b008a))))) (q (q (q (q (w 0x23ea022c0030c56 0x13643158045044e 0x33412880030c2e 0x11601985cb01ae) (w 0x4a42e2823d007d 0x22cc1608ed30cce 0x293c425889501ee 0x1e74296855d0af2)) (q (w 0x135c2ea81f50fda 0x196c71280d30606 0x252c4a984150e36 0xc30b84a3008a) (w 0x17342f88251019a 0x1c00480330b96 0xad442e40078002 0x7ac44a88b3003a))) (q (q (w 0x1444296855d0af2 0x38942e987bb03ea 0x254c20a871b0cb6 0x1c19480451296) (w 0x94406684a30006 0xcc2e680d70be2 0x13641138294800f 0xc30b80330b96)) (q (w 0x9445b7800701ae 0x264af889e800f 0x335c12687c70bfa 0x79425186170d2e) (w 0x9443e28b6f0966 0x1c001861f019a 0x22cc0ad8cd68067 0x1f144a484270af2)))) (q (q (q (w 0x2dbc25984a3019a 0xcc1288003000e 0xe141c38824800f 0xfe23d83008067) (w 0x2d84138845508a1 0x1164d98d350b5a 0x22e31783a90bd5 0x1bac3358bd51789)) (q (w 0x34e1d681f6819b 0x34d206bc4570b25 0x8ea075c45508a6 0x3c636e82b90366) (w 0x180207bc56716d9 0xfda090c26b04e2 0x25f201dc3f90076 0x385c47c41b38b0e))) (q (q (w 0x7ae319899683cb 0x28a4372876b0985 0x6144b189730946 0x3745ce82119416) (w 0x7cc0a180e701b6 0x218206dc71503ca 0x9dc27783df174a 0x1c5437d8a250d92)) (q (w 0x2c3410840db81b6 0x2e8c4cb40db81b6 0x6144b18973170e 0x36c08b8a0b12a2) (w 0x1dac5f781ea81b7 0x28943728771131a 0x6144b181e501b6 0x2e7206dca0b0e2a)))))) (q (q (q (q (q (w 0x7cc51286c90d96 0x8420f2c71503ca 0x36e06d81e51772 0x2a0f2c7a31c6d) (w 0x1c4d3400b80fe 0x148c6d940db81b6 0x394c77b88c483d7 0x846153800d114e)) (q (w 0x244c555895f114d 0x178431089970732 0x128c25c821111f2 0x26ac2b380030c2e) (w 0x84606d8981134e 0x35d473c824f0135 0x682113c861030e 0x12ca126c1230576))) (q (q (w 0x93e30b87290d26 0x6fc11382d7096d 0x93e30b824f037a 0xa9c128c1c5043d) (w 0x48c25b819f044e 0x185c127809b07d2 0x89e60f8a84833f 0x269c001819f0421)) (q (w 0x18842268996833f 0x185c108819f11f2 0x2c9a0cfc9a70006 0x68c4a8421186ae) (w 0x26042518a0b12be 0x1bf46c7898d01b6 0x18d41f240db833e 0x1dc0378860833f)))) (q (q (q (w 0xe8424884068347 0x4bc0928860849f 0x159c6c187be84db 0x129c0564295877e) (w 0xa7e26384c1094a 0x3292160c619198d 0xed217ac5190a52 0x7a416f42fb8c7a)) (q (w 0x5841068a3085bf 0x240c0948147115e 0x18d41e541619202 0xc0e08481488603) (w 0x2d8405a814f0395 0x321421786650cfe 0x39455487411a6a 0x24f434685110aba))) (q (q (w 0x243402a871b1206 0xf3c2a340b591fa 0x162c481877d0b72 0x2d448a85a10e02) (w 0x2dbc4898b7f115a 0x126447086351216 0x2d0439b40b58c92 0xecc59c866316c2)) (q (w 0x245438d8aa91a6a 0x2724649844f0b1e 0x223c28885470aba 0x359450a868d0dea) (w 0x243405a8905038e 0x2dbc489870b11fa 0x18d448581710c2e 0x16c40ca8132816b))))) (q (q (q (q (w 0x19947368ed281cb 0x27440b28132829f 0x159c28a87370b62 0xc9e2b383b2860f) (w 0x16b462f85271419 0x21646c2868686f7 0xdec0c0847b1042 0x1aec2548d4f04de)) (q (w 0x23f448689ad16c6 0x1bda1bdc3bf1206 0x45c5b78913115e 0x1bd40aa868c8733) (w 0x5c6385817082ab 0x2d721d4c3b919b1 0x1fc69643ad97fa 0x23342488d2c876b))) (q (q (w 0x12d427e83d70862 0xee627684eb1c62 0xf0620d84250aa1 0x3b021e5c4a10a19) (w 0xfa642884190cce 0x2c121f5c6f10a89 0x162471e43ff8126 0x1b24069441587b6)) (q (w 0x19b40988475174e 0x34d433d8b4a81a7 0x245431680d30aba 0x4c402e841502a2) (w 0x15740ae40d38e0e 0x2e944668ba70576 0x4c448a87071236 0x2dbc069891282a3)))) (q (q (q (w 0x7bc46640d3920e 0xb845d282e501fe 0xb920aec12906ae 0x3fc46681ef172a) (w 0xb8648a8c550286 0x2e9426981171b19 0x15e4170810d075e 0x240c378815d115a)) (q (w 0x244c0698905000e 0x5c4488890716de 0x1e4c08940d3922a 0x1d043b0851118aa) (w 0x2eb41ba830f0546 0x245438d8bc90686 0x22b2170c055120a 0x2dbc48982e102ba))) (q (q (w 0x5740a881c682bb 0x2dbc48980d3080a 0x34e0f981711222 0x214c23189890a75) (w 0x17bc19687ef10e2 0x24344808ac91dce 0x26dc38d85f111fa 0x14844e8830f1212)) (q (w 0x34c4818b6f1226 0x5c44888405122a 0x2c74099415183e6 0x54453f831d10e2) (w 0x71c48981310a42 0x1c1c486840516de 0x240c069891503e6 0x1422099c1711222))))))) (q (q (q (q (q (q (w 0xf541dc824f08d2 0x18bc06985a50262 0x1c1c09985cb09f2 0x3de0cb80f682a3) (w 0x22b409483570f1d 0x169443880b101ee 0x118a058c905122a 0x2cc094854904ba)) (q (w 0xaa40418e290192 0x17140a880b10936 0x240c069870709f2 0x4cc31785cb06fe) (w 0x35fa058cb6f1226 0x148c48980ab0dd6 0x17642d685110a42 0x72412f85e681ef))) (q (q (w 0x3194458860708c6 0x1b2c15d865903de 0x100c74e82e50322 0x15742b688ad06ae) (w 0x8c42e589150e0e 0x244a0a8c1310ec2 0xa8c5b786ad06e6 0x3dc23b862d0cde)) (q (w 0x71c098876102a2 0x240c09980b10072 0x5c448880d303e6 0x19bc2f64039922a) (w 0x7bc46683af0392 0x17641a18b0705ca 0x24142b387071366 0x2dbc489891501a6)))) (q (q (q (w 0xe437885cb00aa 0x274464c84508163 0xe2c2aa40f78bde 0x144429284d51522) (w 0x5cc086890101ee 0x1b7c15d81ef119a 0xb9472e83270d96 0xc1c4d9834305d2)) (q (w 0x1d8411e80b1080a 0x1c1c2f888fd121a 0x34c482856703e6 0x1545b789130e36) (w 0x24540b889110072 0x39741e384508163 0x12ac3ec877709c6 0x26cc26f8345068e))) (q (q (w 0x3de2b388fd121a 0x128426a851101c9 0xebc2b3890d09be 0x2dbc48989050de2) (w 0x1772072c10d00aa 0x19940d681338d76 0x242420280f709be 0x4a400e88ad01ca)) (q (w 0x17c4058811718aa 0x34c482856703e6 0x1545b78913122a 0xe60b889110072) (w 0x233403d80af0289 0x4c451a878507be 0x23840f482d70e0e 0x63406c40af8072))))) (q (q (q (q (w 0x2c6057803911c2 0x2c462a807b0225 0x23840b880af038e 0x1ec16f40af8072) (w 0x2384057861718aa 0x3c462640b18072 0x6347358a990f5a 0x238405786170162)) (q (w 0xe60b889110072 0xe601c844d119e 0x732057c7550b41 0xe844e387f5013e) (w 0x47204fc63d04a6 0x26b43d380490956 0x11ec2d5841916c6 0x2c60c084188093))) (q (q (w 0x14942d684350e79 0x3ad462a8ed481a7 0x45c670891481b3 0x1f1c4df8d8506f6) (w 0x240c44780d91202 0x242c28885210a4e 0x24445b789130072 0x14bc44740d982e2)) (q (w 0x16c40cb819510e2 0x3c62b480d901cb 0xd6407bce9d08e9 0x24142ae856d122a) (w 0x1484072411d81e2 0x3c448280551206 0x1b2072c8e9023a 0x56429089130156)))) (q (q (q (w 0xd5c02a82831206 0x1b644780e5115a 0x15742b389af1229 0x394456890501b2) (w 0x3c652289128157 0x1b448184690a42 0x22b444780ab00aa 0x149c474406d81ca)) (q (w 0x6e448a406d80da 0x1962055c55d0ace 0x2a405283e31d3a 0x2ac48281390322) (w 0x16d42ae847d10e2 0xd5c01c806d0b62 0x2961f380e5115a 0x13cc02c814103e1))) (q (q (w 0x1c2474e82e51812 0xe409c83570322 0x3c6078888e823b 0xaa45b780e106d9) (w 0x16b448a847d10e2 0xd5c08e855d0b36 0x3861f380e5115a 0x26fc0c084a90091)) (q (w 0x23f448685ad135a 0xe4485861f01ca 0x24440708905014a 0x38448280ab02e2) (w 0x3c2024c0e5115a 0x240c23485230a42 0x2412055c055023a 0x1242d480ab01b2)))))) (q (q (q (q (q (w 0x39445683e7014a 0x1c645638c828093 0x1c0c46885310546 0x22b42ae8567122a) (w 0x1b45b7891301ca 0x1d0418380c0814b 0x2434075871b01a6 0x2dbc48980e511fa)) (q (w 0x2bc0b040ab8b5a 0x2ac48a8bb711c2 0x394456806d014a 0x166c0dc40498092) (w 0x59425282b680db 0x1d0433f80c101fa 0x1c6c69a89b31552 0x3164036891501d6))) (q (q (w 0x242c47e85b10b5a 0x148407288ad0072 0x12448280551206 0x3da036cb6f1226) (w 0x124482806d0aba 0x12607288ad06ae 0x1f1a036c07f04a1 0x242c31088e1045a)) (q (w 0x2960b889110072 0x26fc35d8e3b0731 0x294055c579135a 0x242c61c8703122a) (w 0x1c2448289010072 0xb92057c049120e 0x4a40a38375041a 0x2bc45680c186ae)))) (q (q (q (w 0x1c0c48a80d10c7a 0x241c38489050072 0x2d432640d98092 0x1c0c48a80d102e2) (w 0x241c38489050072 0x36606c89090092 0x56c32480af1159 0x241448a80d101b2)) (q (w 0x241c01c87090e06 0xd6461640af8092 0x13640aa81c681b3 0x5c40248907014a) (w 0x39601c80c081c3 0x2d605a863d1211 0x30e407280ab1159 0x245406880b51202))) (q (q (w 0x29401c890b01c2 0x9da052c049120e 0x51c5d288cd01ba 0xe4098891b0286) (w 0x2ae0528905015e 0x1cf41878661020d 0x34447852d0e82 0x1c6c01c80cf054e)) (q (w 0x1244838b6f1226 0x29448280551206 0x20c42e840398156 0x241401c891507fa) (w 0xe60248907014a 0x3b82024c56d1c45 0xc8c1ba405588de 0x1a8464b40a586e2))))) (q (q (q (q (w 0xd6438183751182 0xdd446b84c48157 0x14cc2c285bc815f 0x33e3ed8038816b) (w 0x7ea068c4990601 0x10dc56540dd8932 0x16142c78d0681c3 0x14cc2448d0681cb)) (q (w 0x3c637a85bd0b82 0x5a07bc9cd027d 0x258a07ec449134a 0x5bc06141078a46) (w 0x2ec419240c3864a 0xd6c192411d82d6 0x54629085b48283 0x22ca0aaca0b12a5))) (q (q (w 0xd6413f415b9416 0x25140a682ce82bb 0x8440d8815b15f2 0x25443658a2b0636) (w 0x273c0aa88950c0a 0x5744af8b911452 0x239c385818509ca 0x1c5431d89470c8e)) (q (w 0x36c4b141559416 0xc4c648415b92e6 0x58621c8d3a82bb 0x62a0b2c53f1421) (w 0x26c20b7c18f08e6 0x2c33c4171855e 0x19246cf806d076a 0x2e24c8b6f054e)))) (q (q (q (w 0x33ac17282270679 0xd2a036c2390e12 0xf54697418d8446 0x1df42ac418f8c6a) (w 0x106c2128589090a 0x97c357869914c2 0x2dbc11c835506d6 0x2bc0d6c7090932)) (q (w 0xeb20e3c95f0e12 0x162c5a987690db2 0x6320fdc70906b2 0x63c0fd8709038e) (w 0x2eb20e3c00b0932 0x257c0fd81c7035a 0x2e24c818f0016 0x9020d6c31b1da5))) (q (q (w 0x67c05141c78546 0x106c007807d1c6e 0x67e00580a38746 0xf9401586351c6d) (w 0x4c2998eb7099e 0x8361d3800f0932 0x368a108c3d11915 0x834108800f1a92)) (q (w 0x12641d38e15074e 0x170c4af8558841b 0x8465b7849909e2 0x89e4ba800712c9) (w 0x2c0cf820d0421 0x226400388968017 0xe0c06e80ae833f 0x370400b801901a2)))))))) (q (q (q (q (q (q (q (w 0x346381835907fa 0x322c6d180c10b45 0x5c00c8383070a 0x14417240c181a2) (w 0xac40a1405180a6 0x15745f181a71bf2 0xdc50a85c10a22 0x8b425c849916de)) (q (w 0x13c410880d10182 0xe1420340378016 0x14e09d8135106a 0x4d45a6805d0861) (w 0x275400b40c18e12 0x346384813b0892 0xdc06880c10065 0x14c03640378016))) (q (q (w 0x2dbc324800d038e 0x7ec34c400d8932 0x90433a86350d5e 0x257c03682310546) (w 0x3420d849916de 0x4ec09a841c801b 0x1c4ad400d801a 0x48c20e405392d6)) (q (w 0x26c34c40c1825a 0x2f41f082d1038e 0x26e20d82a70c92 0x168c22286130155) (w 0x106c24c8da3142a 0x104c0f840ab883e 0xdd4172841d0546 0xd5c04d8df90856)))) (q (q (q (w 0xdc00680c10156 0x2f244a9400b8016 0xd0c1ab83591166 0xff46e0843a801b) (w 0x30cc6aa8b88806f 0x254204dc6c30d9e 0x36aa006cb6f001a 0xcf418684e7072a)) (q (w 0x1a94257809b015e 0x16f421d86a30d4e 0x2eb460f883d0b86 0x29a43fc8b6f12be) (w 0x1c6c54183750546 0xc3c006803712a6 0x25444a186f5175a 0x10ea006cb6f0016))) (q (q (w 0x345ba86f51326 0x129467f400d8016 0x6c426084c701c2 0x2b6c3a08ac10496) (w 0x2d446b740378e36 0x97c25a870f0926 0x1b4019843b0546 0x2eb45d2814700ba)) (q (w 0x257c098891b16ea 0x250400389430e12 0x2e5b7800b001a 0xce2036cb6f12a1) (w 0x5ec0e540ab8636 0x32642d880d3008a 0x92c38d856d1366 0x100a022c5211552))))) (q (q (q (q (w 0x152205ec3570446 0x3061ab812919f6 0x34d206ec8cf0899 0xb3a0d3c56b0d02) (w 0x71e18c8ed3048e 0x10d424088330ccd 0x26cc16a89d083f7 0x225a108c2a9041b)) (q (w 0x108a111c5210a4e 0x20041a4402b8056 0x6c4386422d8faa 0x90428889d68483) (w 0x2ab435d84c2848f 0x94607982ce849f 0x792129c1b10636 0x128c25f41e58932))) (q (q (w 0xe3c12742778a42 0x12e025819c849f 0x6765b78e5f01b5 0x152a13fc25f0cf1) (w 0x4ac64742838abe 0x5c0098386856f 0xc6417e873e85a3 0x2dbc59780da85ab)) (q (w 0x99e1d3826685af 0xf9216fc43f0999 0x1144e842498492 0xf3c15b40458a42) (w 0x3ac0e58a20856f 0x34c125834702f6 0x26cc3a085b10b5a 0x3214290871b1552)))) (q (q (q (w 0x214c29d41cb8ada 0xb8623c85a70fde 0xb5217ec3a5069d 0x2dbc4cf42d58d7e) (w 0x45615e81148603 0xe2183c6e90071 0xaf41a0430d8de6 0x70e0e18038863b)) (q (w 0x7420e6c2bd0399 0xaf40e941d1857a 0xc8e4e7803883a7 0xe21a0c7330071) (w 0xaf460f434b9796 0xd6e7038038869f 0xe21b5c5c90071 0xaf400a4373926a))) (q (q (w 0xdee3fc8038802b 0x18121b3c2bd06cd 0xaf4478437f857a 0xe6615e84e0872b) (w 0xe204fc2bd013d 0xaf404d4039814a 0x29615e82fc8137 0x126450a82fb081d)) (q (w 0x22e2e5808a857b 0xc3c29680f30671 0x25544af8bad033e 0x2aa0cfcb6f02b6) (w 0x67c1bd40ab8a5a 0x3ac06b83f8833f 0x3d401382ce85f7 0x13141778968804f)))))) (q (q (q (q (q (w 0x23ac04d83050482 0x29a415189250d4e 0x142c4d9834306ea 0xf9c5d680f10aba) (w 0x19840cf8533095e 0xff44ba831b1da6 0x2dbc4b984891a0e 0xdd45cb80f08137)) (q (w 0x25d404d810f054e 0x67c2448d0707fa 0x25d204dcb6f12e6 0x170c072851113a2) (w 0xc6c04d819f01e2 0x1bd45b789731132 0x26e0cf800d12be 0x25ac475846d12d1))) (q (q (w 0xf9c30f862b0c4a 0xdec0cf800d0136 0x163c1ac81dc801b 0x3600689668137) (w 0x43c4af82531131 0x1b944b4864711d6 0x614514832309ca 0x25cc00689710e2a)) (q (w 0x1694006c96716de 0xf5c6988d9281cb 0x3ad407f838481e3 0x3ad407f841c821f) (w 0x59450186c301e2 0x3c6256848f073e 0xe0c6c9813d1685 0x3c425680fd021e)))) (q (q (q (w 0xe0a087c0ff1d6a 0x43c36184cd01a2 0x3c42568eb501fe 0x133c1d3838281a3) (w 0x34426886c301fa 0x143a07ec0f1095a 0x642c18e3101be 0x1b0c362880d01fa)) (q (w 0x12b407880d109a2 0x6409289d481a3 0x37e068853f0a66 0x132c2048e090055) (w 0xac4ec84228057 0xf741e78655095a 0x126406f80d10b12 0x1d0418d834a8057))) (q (q (w 0xe0c3f88c810e36 0x4c05c8299070a 0x150c06f802b002e 0x14442a085330a7e) (w 0x8aa015c4ad01a2 0x3b4a05cc31b05e2 0x6ac18c81fd0486 0x2dbc06d40d185e2)) (q (w 0x48c0408c5281b7 0x37e0a181491af2 0x65c4398daf10dd 0x35e406f81230b62) (w 0x227206fc5690286 0x37c0eb888d08da 0x67407381eb09b2 0x18ac1f380db0a42))))) (q (q (q (q (w 0x25e206fc0030c4a 0x37c476897708da 0x18ac00384d907ce 0x37e001861f0c4a) (w 0x37c1bd82f901b5 0x125404b86e281bf 0x2cc1c089c10112 0x12d402e81471bbe)) (q (w 0xaec60082330462 0x2ce09887091486 0x50c73d8e531149 0x5e4059897f0ada) (w 0x290c15d81a11352 0x269a059c3e70262 0x246c05940f196de 0x2cc0988ba48167))) (q (q (w 0x3b6a059c0df12e2 0x156441e40df8356 0x179207ec41b084a 0x43e1d0866d0c7a) (w 0x49608280fb0839 0x199a09ec77517ad 0x34841854165887a 0x14840cf896682f3)) (q (w 0x385c4b841dd8972 0x5460cc815083d7 0xc1c1b8836b06ed 0xd5401c423192e2) (w 0x255201cc231019e 0x3a12067c971030a 0x148c18d82cd1be6 0x2dbc4b9423181e6)))) (q (q (q (w 0xe406782310467 0x25c40f580e512ce 0xe44af88988073 0x3bcc0d881648073) (w 0x632067c22513ca 0x2edc05741659402 0x2be1ac870301ba 0x5220c6c1091bb5)) (q (w 0x13f420483d30562 0x18bc0d283a51b8e 0x12b41d284110812 0x2920d2cdc709fa) (w 0x13f40a440a58c7a 0x2c0a0f5cdc70992 0x292118c31b0a4e 0x119416840a583d6))) (q (q (w 0x190c4fb840d0886 0x12bc36d83a50de2 0x2940d28dc709fa 0x110424382d0814b) (w 0x12bc0d280a506b6 0x18bc6ff40a59b8e 0x101c0398384834b 0x21c1ca41eb8822)) (q (w 0xe145218389081a 0x7041d283411b8e 0x90631e86f1014a 0x9040398ed70819) (w 0x29d2120c3a50c7a 0x1cc31e840d00c2 0x9247344061874a 0xc6c58142438b6a))))))) (q (q (q (w 0xe6c12188031136 0x141c29c83d700c2 0x5c0d2840d0a02 0x12e41f385cd00e6) (w 0x14446ed80e7031a 0x12641fa844108ee 0x18f40f584870936 0x9046e386f10382)) (q (w 0x1861d280a50682 0x10342ab808706cd 0x1841c284290712 0x18f40f584410932) (w 0xd040c683f50382 0xe943788dc7014a 0x12c425782d080c3 0x1cb40878e9080e7))) (q (q (w 0x1e843b240a58daa 0x10e021877e821f 0x1de469083b114a5 0x17bc425884f19fe) (w 0x32120c6c73b0cce 0x92c0c641a58ada 0x148455480d305e6 0x63638d89b3042a)) (w 0x35da120c30f0181 0x11ec1f8406f80de 0x243871a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,15089819494550180372486),(3,123703179010133),(4,15435874332),(5,15100485704),(6,14362083414),(8,8523427206779434082451),(9,119860593524869),(10,954848892909838389),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,11953868503918762827785),(17,4686036001855420047430),(19,382838957433856005),(20,139649050722388),(21,123709488275657),(25,118207298977924),(26,116561655931021),(27,172884213733434103396765653624379148673044),(28,14362280022),(29,802216581217963555740656402436),(31,436895898267099168),(33,15089756444153048276996),(34,4686035998007666163743),(36,572010483889201169),(37,3136266277243238670357),(40,12751806599),(41,8486515701484524347494),(42,126457260597391),(43,113262449524879),(45,963883583378350223),(46,1108009218089869462),(47,83021383000134),(48,15369674953),(54,13422788680),(55,118207433285767),(57,117112150016204),(58,3984965149812410785837),(69,9003051565391755378821),(76,4949482416688577839797037869613064),(77,17114603727),(78,67102983763327300746215558),(79,76775276079250882472517685),(80,69827377356839),(81,1013427577661497477),(82,631425289133767313623323582560),(85,562996686222499860),(86,262470492295739760873408970758),(87,255),(88,8275485593014081778220100504617026),(89,1116958683990401055),(90,140202833830101),(91,76473081477266688846233745),(92,37783396389383304949039133),(94,14429946015),(95,2072735),(96,15503687839),(97,66497893664223128965972104),(98,936836143399403655),(102,1139536612960993444),(103,110016861689816886983172137),(104,314474553374930016325123514406),(105,563017030140936269),(107,69827377619015),(108,140204243271846),(109,8322211925),(110,2089191),(111,32947065759496695808598024),(112,68727664648261),(113,17114300592),(114,15101247574),(116,563003285573984285),(117,69827377635407),(119,9372080965826292457557),(120,16644014200),(123,7895882084865453203542),(126,1135030815384264860),(128,1824030971037630470),(129,117108659953811),(131,9298113844446847803421),(133,1116980128896811128),(135,1148555360443678892),(136,572010484829167638),(137,14295302277),(138,7822122130718134927413),(142,57430950017113410491261069),(144,468430990793498671),(146,112710479159430),(153,486445941139333156),(155,71335183677961896652873934),(158,110511455920214),(160,105016045330589),(165,1117016417411260536),(166,15099961385),(167,4686036001857030864941),(168,4612122914325855969297),(170,2039880),(173,138552828133500),(174,68725651234869),(175,104465417224349),(176,4021840607618468773892),(178,135255366811836),(179,17114202269),(180,876630),(183,932349587141902486),(184,549493036447866899),(185,117111478468741),(186,1148548761762906278),(188,4516073786916184632641059841157147779404234784),(192,468430991934496847),(193,207995991008910979545320988678),(194,2040021),(195,1134990129024237692),(196,572010484829118496),(198,2576175536713807494413287340712002),(199,1040449725382860933),(206,53332153114644),(207,1013427578130604118),(208,17114218646),(209,1134987380178100348),(210,69825498406943),(211,572025878662996015),(214,572025879400980509),(217,123709756711071),(219,3837377681477190885412),(220,17114579103),(221,1044962122311327879),(224,1098995421161267333),(225,125905424130100),(227,4686035975465530138644),(229,38388006936217796204838943),(230,774711505958502453),(231,123709353918621),(232,1026913085091250229),(233,1026915284114505781),(235,8486403079601895841820),(238,7895769480027804713045),(239,88859885128365020432375848),(240,1324114368627269641),(242,1044958822098591880),(245,8560226109437798137988),(250,2474706541639984282934696663859250),(251,1099008066954502340),(252,14647097636781151133702),(253,32946918298147842523758608),(255,252230719479586836),(262,792703361794949212),(264,653091773346463836),(265,563003284903239712),(266,563017030140862524),(267,127008962699471),(272,11812577445),(273,954848891298914397),(275,9371959417022582866041),(277,4612100382582213353508),(278,3910993502291873857566),(279,37480611392548597035008028),(280,4612122898381125427220),(281,14362312790),(282,14295416979),(283,139103456428220),(284,1564844),(285,12483674284),(288,15503450173),(289,3837359663229853835334),(290,116558367064148),(291,527400239504812618151795007529),(294,2089107),(295,3726625148993387438100),(296,3136216739298148646941),(300,1144041864137384101),(306,9408956494009484279928),(307,574473699359210129509103747205),(310,1135025313731870844),(313,1008892638194090080),(314,3394583748519991353364),(315,563003285574426692),(316,1112516666678870180),(319,1135037413527748797),(320,1139525066746372232),(321,53332421566486),(322,131402243891334),(323,9371648620262064889941),(329,127006345150630),(330,4685941425714831745097),(331,16980418737),(335,32039928803546089866297350),(345,105015374389413),(346,999920074226901139),(347,118211393167519),(350,123708548628616),(351,2535563671855448907461402672087084),(352,544994935452770372),(358,4612100382582011887636),(361,17114603679),(362,4612235503215418187821),(363,47834460299284),(364,76473561142190688398115016),(365,32947139744644019507281964),(366,9076798001593164652711),(367,604183656060510382629311807620),(368,172883715272960446481429991568464832700482),(369,127005539614855),(370,12752044182),(374,135254830145695),(378,2535563672762438451610998977085456),(379,10404369015075768598555),(381,4686036001855554265096),(383,15301836900),(384,1015915),(385,14295474312),(388,15033401440),(389,20771337609746077662833545067477958688),(390,16443547700),(394,262474421489161483201370275844),(395,2066274051777483743252),(398,9298010295745312423989),(399,9371648620261259255829),(402,12685000861),(403,572025878663061551),(404,67),(405,139100905914525),(406,3837359656632179826705),(407,2576175536713881254364135654137900),(408,1360031),(410,16980345005),(413,1302685),(414,135251608567958),(416,117112082825268),(422,12818825246),(423,1135011021691519029),(424,8191322737215597158545),(425,1376296),(431,66498779337648090234650756),(432,110511455912069),(436,1117003218305491064),(441,125905088446516),(444,80273342496835),(445,52),(446,14647138180724011819012),(447,7379400237759766896661),(449,108311694327940),(450,109411205955716),(451,116008275722372),(452,124804368744580),(459,139103590490300),(460,76772545497184086262431797),(462,11953940565911115702276),(468,3837359664329499680776),(469,1031444175731146949),(473,69827377741871),(480,1135030266232471759),(484,609138438975003871660595593416),(485,1098995416261763155),(486,12027736550504854511622),(492,9150598491986426708088),(497,1035941177416278150),(500,8275532635339926829490472726577196),(501,1062976521022120100),(505,572025878662783005),(511,936843840786145422),(512,130857723240593),(513,14429864095),(524,15053020595190753755202),(528,1108012517295775942),(529,113809252466820),(531,38388006931717495716503634),(532,120406322233476),(534,136352260620318),(537,123158120890398),(547,139101979844796),(550,17114661095),(552,4095636594410358423596),(557,17046683676),(559,9335115478367945072816),(560,38387453479846891496267846),(561,127006210777233),(577,140203236565158),(601,9298194951023394496617),(626,16711843924),(632,15101288649),(635,1071984270166507670),(636,1108012517094449353),(637,486445391383175204),(638,116011966808201),(642,1144037465621373086),(644,628947897159989211547749826710),(651,8032148671856153285989410246230045),(653,17614380569785721819540063253036343300),(661,130304812507261),(666,999893685947777166),(667,436895898602676297),(669,13503588686185123004494),(670,1139531116677685405),(674,1099008066954502308),(676,127005137035414),(681,626471413061271037147977580700),(682,38387896246746154290192452),(690,2039967),(696,4611938249146934599721),(699,990895282651799685),(703,38386863039906499696959508),(704,2555846082063747991168796903096350),(714,140202431144134),(715,807168341448901064183173947460),(727,31434764786843090300485639),(735,463926291520200745),(738,127558852821167),(748,137998776655966),(751,4464575992130506661895),(756,1062977070777794724),(759,572010485164662857),(762,262470492369517729969126883367),(763,495452590638293065),(765,4464607518428148318249),(766,562996686424023069),(778,8523143429417253658646),(788,30528070422134867668312072),(805,14429528199),(807,554003234286264358),(811,70126220901799928511668391),(812,999917328870719647),(814,15235268758),(815,87421107708039),(819,1639370194458083372),(820,1639378441399271468),(825,16443228326),(827,9371981942711529709673),(833,9408879935014238273736),(834,1648378493358686254),(839,8486529217774857560160),(840,8560329672983143260247),(842,9408884439714182586569),(847,12752224431),(856,3837386678229943779335),(872,2040023),(887,5963285945831437137960291096641541),(890,15101239501),(892,1040449725516660871),(903,14429765779),(904,31435281412775142526058503),(905,1108005919286091926),(906,2040040),(907,1035946126091026566),(911,8191286718314182787217),(914,9335169515514951745656),(917,270246767524741139),(924,270248416993779732),(929,8523143442613607841879),(931,3099179116718851145732),(933,1204360),(936,609136323133165828765366542398),(937,1008923424519667808),(939,16980386005),(943,572017632124198943),(944,15503556758),(948,140203706269886),(949,9298185943824139460677),(951,1751936540138848260),(953,139103724937380),(954,13490167941),(956,1751958533056086060),(957,6973324154214457688105),(959,1842008532686258180),(960,17282012676570774013580267975096999942),(961,1139540463600836804),(963,140204511649982),(964,14161526950),(966,3350797),(968,74355505411116228110114889),(969,120960574365829),(973,17046528094),(975,3186967),(976,17114325164),(978,139104663568468),(979,3350807),(980,3186971),(983,3350811),(988,3318049),(990,120960574849181),(993,802216581217963559589350285382),(994,9371981927318366920809),(998,3252519),(1001,3350823),(1002,1769972931565568044),(1003,436900845800628241),(1004,1783483730447679532),(1007,1842030525603495980),(1010,3285297),(1012,3350833),(1013,127008023134409),(1014,14352044320389790793794),(1015,14499618272979467206722),(1022,3350845),(1023,3187007),(1028,1639370194458026028),(1031,3252549),(1033,3318085),(1036,3252551),(1037,3984965150914137202761),(1038,16980091054),(1039,10671521928),(1040,14942340130748496445506),(1045,544992186539229222),(1051,140199679328406),(1054,15101296847),(1056,1540241),(1059,80273342496875),(1067,1026900988382969956),(1070,900800198816596040),(1071,954843394345042004),(1072,1134987379439861884),(1073,1143994578694602878),(1074,963850593599782998),(1075,1035908187637710950),(1076,1008886589873487968),(1081,657604719426961424),(1097,4612172464368527310884),(1105,3837174995301750185989),(1109,1010196854899879905402200621122),(1111,17114120342),(1120,140204243271857),(1124,544996034964398118),(1129,64078824395752222302568501),(1130,127008023060627),(1137,14228095060),(1138,1556653),(1143,572013783632502857),(1151,139102919499976),(1159,2150170653798176453410861072367660),(1164,50583239565331),(1165,1761415),(1170,1523889),(1172,567040920524285304744024907826),(1174,140202833797328),(1175,468430992672546863),(1176,31435797858561011640344617),(1177,127008694149255),(1179,69827377872958),(1181,1026930674324283433),(1183,17613609731753707957505723450309787652),(1190,17114652849),(1199,157),(1207,923334141549879436),(1225,123709756727509),(1229,118209446723743),(1230,563009333156831302),(1232,628933389016735290321900470288),(1238,463922444504809545),(1241,69827377741886),(1242,51682885672982),(1245,69825297276990),(1247,463922444504735766),(1248,1117012568181407864),(1249,113260906135695),(1250,1071984270166614182),(1253,51682885394454),(1256,69827377725500),(1257,954846142989500446),(1259,37782658519624205864443945),(1263,1067469668241670228),(1265,495453140528439366),(1266,562982392772861988),(1272,1044962122512515238),(1277,1040449725517078678),(1285,2040009),(1293,139103590645948),(1296,262470492037476332793191841836),(1297,77078319204407881946759340),(1300,2040052),(1302,135251876823103),(1304,17114202271),(1309,118211795378312),(1310,13221683332),(1313,1116972980930379896),(1317,806175123181961236),(1320,9076838540037124833391),(1321,69825498669118),(1322,14161330326),(1323,7010478902823754031246),(1326,1819512527466643500),(1330,139104060407987),(1332,1556649),(1333,16912310364),(1334,711649014467035166),(1335,118207634505758),(1337,14899929301),(1340,16979984541),(1341,563017030140600349),(1342,1212425),(1343,13490110609),(1348,10537205893),(1350,628941247698974383220349649038),(1352,274854729019115366590001463342),(1355,9002970490152766119957),(1358,572010484829143110),(1362,31435797804513967284232230),(1364,69827377856604),(1365,436895898602479645),(1371,140204578291884),(1374,130306959974522),(1376,3394583746320766631956),(1382,136349576364152),(1391,14610298737421724516418),(1393,563003285440069692),(1394,3136252768095167610900),(1399,69825297104947),(1401,436900846605959197),(1404,572025878662602781),(1405,572010484829167686),(1406,2089209),(1411,9224480056518695886995),(1412,436896998315434013),(1415,572010485164269597),(1418,10067542025),(1421,954875284611965093),(1423,563003286043729937),(1424,1071984268556165296),(1425,140203236565190),(1426,1098996520874180756),(1432,562997787881807901),(1434,113260906021007),(1435,121504558719036),(1437,4058752127208035762198),(1446,14430027923),(1456,314470321470415540720478142508),(1457,3837386689776091471910),(1463,253),(1464,3800484189480675614761),(1466,15101255887),(1467,14429765791),(1469,564568361597418515463387291686),(1470,15101313231),(1472,15101173917),(1473,123709756727453),(1482,105011884302430),(1489,2040039),(1490,1228933),(1494,188),(1503,1035937873579024425),(1508,572025877991768095),(1510,1148555360443285679),(1511,14429962406),(1512,69521056619354309393874973),(1515,10134519894),(1526,7822131125819338842196),(1528,454914145604149268),(1529,4058752127208035786790),(1533,1148555360443285615),(1536,135251877003414),(1543,463926292795432998),(1547,792725353370058887),(1560,74961222798610191639552029),(1561,16577634437),(1569,1044945624603099268),(1570,9371972920119112179817),(1571,8412616104406569263134),(1572,8412670170691841892436),(1589,436899747496984607),(1590,1035953266741813289),(1591,135251876896918),(1596,572010485097603104),(1599,8191210140077483237511),(1602,69825297080351),(1603,16912310332),(1610,69827176046639),(1612,69825297096763),(1613,11216192405648418635792),(1614,123314344747336099095494722),(1615,37480722203628425615786028),(1616,6087893949474475917320),(1618,262472305868950137102397882384),(1637,1148544912062988454),(1638,468429892825489444),(1640,140203236507838),(1642,8560194582591139094664),(1652,572025878662856735),(1656,572024229395554366),(1657,69826370846779),(1663,269902968788186869195566759980),(1664,86321730224261),(1668,118211594494087),(1671,12752224401),(1672,116004651442244),(1673,1040449725382860936),(1674,1117012568382709880),(1678,9372080983420290474079),(1680,122408425186410819356295234),(1681,119688342092277903713206338),(1685,572025878663061566),(1690,69827377872990),(1691,8117490733720443977873),(1697,9408947490108965724358),(1699,1076486768202145926),(1711,1761428),(1712,14429520007),(1713,54432000286740),(1716,2089136),(1724,1212551),(1725,1144032512986611838),(1735,16712122597),(1736,86321730297989),(1741,3837377684775725768740),(1745,15101313225),(1749,1098999269653364869),(1752,923334691171475592),(1767,139104060407965),(1775,1108003719927685270),(1777,16980582615),(1788,1646727),(1792,138003609215111),(1803,2039977),(1804,563017029805056045),(1808,110510986133639),(1809,436900845800644625),(1812,114358941221000),(1813,1761416),(1814,6161680925769783910408),(1815,968378385436033174),(1823,4612100380382988746797),(1829,831924723608170158329017245737),(1831,563003284634443793),(1832,140200484135007),(1833,436900846605951005),(1837,1144031963700273247),(1838,572025879535558743),(1840,9371909846632638414880),(1844,711654512695975969),(1849,118208171507848),(1854,9371954918371362455710),(1859,9298059812248247607377),(1867,14899929235),(1869,135254360178866),(1870,14430134462),(1873,572004986935435337),(1878,1648378493358686257),(1880,1182081070102033059742419758270957438919294980),(1884,572010485164728400),(1894,963883583378350217),(1896,1035941177416278183),(1897,69827377856572),(1898,14295474326),(1903,3726512549656854413353),(1905,563000536124137532),(1906,572024229798355023),(1911,2576170584953281332432423753203756),(1913,68726724976693),(1916,1031448023216472260),(1920,61)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9262b9857b0831 0x94e64a82630c9d 0x13ca131cb3101b5 0xa6638484b5026a) (w 0xa7a158c6b91c7d 0x92c03a42d183f2 0x92e35a855480eb 0x205c35a82e10b2d)) (q (w 0x327c3f7881b0bb6 0x7e442642e18a3e 0xfc42ed83bd0cd2 0xb842aa84790d6a) (w 0x18ac2d742e18a3e 0x253c4df897085df 0x329440787c285f3 0x15d423042fd95be))) (q (q (w 0x10a182c0eb0cfa 0x7e1fd83f1003e 0x10e1118107114d 0x41e0b78b350315) (w 0xd4a0b7c0af12e9 0xa9c1a9421f843e 0x70e0e183528447 0x254a108c21110ed)) (q (w 0x4fa153c8b3008a 0xa9c4a043078262 0x25042918894854f 0xfc2c085b08647) (w 0x9de13b80da8673 0x2292093c1271c41 0x64c43d434b95f2 0x64e73488b91136)))) (q (q (q (w 0xa1aac0611289 0xd4a1adc9a90f8a 0x2cc41bd407180e2 0x15e43c8889c86cf) (w 0x28a444486cb0dca 0x225445485650dfa 0x2bf44af8ba3113e 0xe21b3c3671416)) (q (w 0xd9e38583670da2 0x1dac1a985bf1319 0x5541f38e171b1e 0xe437d8de3132e) (w 0x2e8c1bd836701b6 0xe60c284e50e16 0x1d120aac91b0e2d 0xca0c2c31b0a4e))) (q (q (w 0xd4a1b3ca3b1ac2 0x29a41a9421b8436 0x1a0c4a68b2086d7 0xdc63168b230d12) (w 0x1bfc3b286d91d35 0x2921c0c3590d12 0xe0431683710d2a 0xd643b286d50d8a)) (q (w 0xdba052c6890dfe 0x106c23386af04fe 0xd646688b6f129a 0x167a052c0a50d12) (w 0x33444a680a51462 0x1bfc1ac87650e5a 0x33ca052c3810d12 0x117422842f385e6))))) (q (q (q (q (w 0x28f40e7824486df 0x1c091812d0036 0x384160438197ae 0xcc43242c18cc6) (w 0xe6e5b78860872b 0xb721cfc64906a5 0xd7434f42dd8da6 0xd761ae8bcc8743)) (q (w 0x43a16cc6eb05b1 0x194416d43a38e06 0xe963298a9085b7 0x4721d3c65119fd) (w 0x9a4129411d8282 0x94e29082f48283 0xcba134c3c50609 0xa6c1a942f5882e))) (q (q (w 0xa7614e83528537 0xd4a0dec1bd06a5 0xa941a942918522 0xc1631f8352854b) (w 0xd4a197c63106a5 0x18dc1a943ad8c86 0x81e10383528763 0xd4a040c08106a5)) (q (w 0x21c1a94085810a 0x1ee03d8352810f 0xd4a03cc07906a5 0x78c1a9420f841e) (w 0x7a60f4835283c7 0xd4a0dfc1bf06a5 0x1fc1a941c5838a 0x826104835280ff)))) (q (q (q (w 0xd4a105c20b06a5 0x8641a941e783ce 0x87610e83528433 0x7320f8c1f303e1) (w 0x7cc0e841cd83e6 0x2260f9808883a3 0x37e18c80df1da5 0x17aa0f9c51518d5)) (q (w 0x1842186c30d0386 0x96c0e6435383d2 0x8720e6c5eb0bca 0x21c20643b58446) (w 0xe7c0428cd48773 0xee61cf83b8810b 0xf1633f892f0eb5 0xf1e18286f10bd5))) (q (q (w 0x78c1e7c23902bd 0x21cc0df81510036 0x87c10e847710d2 0x21c2058ef9010a) (w 0x186430f885710ba 0xe141c1839b0c2e 0x81c110408590be 0x5440e9837a82a3)) (q (w 0xe8a110c1bf02a3 0xa41e8c67b156e 0x6c18d8ed30c02 0xc341df8661079e) (w 0x54430f8865026e 0x7a40f188670e2e 0x10a41c4839b0442 0x81c0ea84b90846)))))) (q (q (q (q (q (w 0x824105840d10ba 0x290a0a8c383070a 0x54610581510e2a 0xee2103c6ff1a85) (w 0x746030834103a2 0xc31082230109 0x74442f803310ca 0x219c1c18387070a)) (q (w 0x7461c48385040e 0x1b14337869d021d 0x17ac2f482790816 0x18643108857010e) (w 0x81c43383830c2e 0x43e0e88389070a 0x43c0e8c0030729 0x1c0c1ac8164821f))) (q (q (w 0xbc4123820b861e 0x215c1a083b90c32 0x219c087885f00c2 0xe6c1c48383040e) (w 0x362087c385070e 0x303c33d81d50e06 0x17c438b88650bee 0xb9206cc10f10ba)) (q (w 0x19843d0873f00be 0xf1c09b8151037e 0xe6c1c48383060a 0x8ac54b82ce80bf) (w 0x1cfc38c83a282a3 0x17b4330869b0cde 0xbc40e681510352 0x1bc443283bf00be)))) (q (q (q (w 0x82c42b885d0e2e 0xe241c180d9021e 0x10a41c385f10736 0xe0c3de405f8846) (w 0x21cc035802081b3 0xdb414482a9040a 0x297452988130686 0x6c42df83c51442)) (q (w 0x211c1bc85c70582 0x1c6c31082f11dca 0xa5443240218736 0x215c030803310ba) (w 0x386418783130042 0x6c06c85110e82 0x1c6c25c862107e6 0x861cd805f10c6))) (q (q (w 0xe6c1ac8bc910c5 0xd5c536405f8686 0x88c1ba839500be 0x215c030885c80bf) (w 0xe6a06cc6270c56 0x844334151848e 0xe0c37881cd0c5a 0x146a105c05f0712)) (q (w 0xb3c1648317035e 0x6c269831b01ce 0xefc1058869039e 0x7343168867070e) (w 0xde403086f110ba 0xe6c1c48383108e 0xe5402f80d905e2 0x36417882468417))))) (q (q (q (q (w 0xc6c105885700be 0xe6c1c181cf0036 0x88401088688443 0x11dc75c402180be) (w 0x18d408781eb10c6 0x7ae1c187bd0a22 0x8ae431894d01c5 0x224c33185ef0749)) (q (w 0x1cec0998ea284f3 0x397417a827908a2 0x7ac42e822b064e 0xc6400d802110ce) (w 0x5444f2830f0636 0x211c1bc822110d2 0xe5406c82f10736 0x17c10588570362))) (q (q (w 0x43c431401b86f6 0xc3c0608a6c8043 0x217401089d10396 0xde4310862b10ce) (w 0x6c42f8521108e 0x6c42f81d10736 0x21a400383948043 0x8600d885f0042)) (q (w 0x6dc57182c517e1 0xd4a02fc38f0a42 0x88c04288670e0e 0xcc43280030c2e) (w 0xe1400d885f0712 0xe4521401b8042 0x78c192401b8036 0xd5c010c2e506da)))) (q (q (q (w 0x18a411140858272 0x1bc42f640d98512 0x1e0435f8710821f 0x71c1164133858e) (w 0x746387801a82a3 0x1ec0e8402d805a 0x7ae04383b483a3 0x24414e80790195)) (q (w 0x2460f3801a80f3 0x82e14d82910475 0x31a110c00f04cd 0x25d2027c0cb009e) (w 0x44a115c9731da6 0x1c40a3426780f6 0x6a13cc01b025a 0xa763a58147025a))) (q (q (w 0x6a11ac1230469 0x14400d42c18576 0xbc1c04051853a 0x73c0848ed50292) (w 0xd0c36e8750805f 0x185408b82e505d6 0x9e20e7c70703d2 0x1bba133c267046a)) (q (w 0x1f341be800100d2 0x246c07d801a8003 0x9e60988d5f174a 0x4ee0f3813b05c9) (w 0x22ba173c1f105cd 0x2c9217ac12d03ce 0x1d4c0a2430d875e 0x8841da8c4303ce))))))) (q (q (q (q (q (q (w 0x7a452a4341873e 0xa721a9c1310fd6 0x11ac768429d8226 0xe060f481d086f3) (w 0x1c3c174827b03e1 0x87213dc2bb026a 0xace17282eb0566 0xae417281e30475)) (q (w 0x2621c1c8370f42 0x1bc4031820f0412 0x20ac3a98977027e 0x197417281d503ce) (w 0x15e445c83570252 0x8c20c87d303be 0x25ec49183bf11de 0x2604134800312ae))) (q (q (w 0x26601c897f16de 0x2644a280870681 0x136400189570be2 0x6a04cc03912fe) (w 0x3ac400e8df9046a 0x6c40a7817113ca 0x1844bb85c70bbe 0x255c38d897b128a)) (q (w 0xbc45b789810006 0xdec01c897f0132 0x5c62bc837c829f 0x18c0ea882b0075) (w 0xd5c094813f05ca 0x203c00181711172 0xefc01188ef15be 0x2dbc4c08269029e)))) (q (q (q (w 0x25ec491803912fe 0x7647258a208077 0x279410083f9040a 0x1fb441681af00d2) (w 0x1caa034c92312f6 0xf444d877f0636 0xec07387530212 0x23bc011841900d2)) (q (w 0x25ec491814f077e 0x2604134800312ae 0x25fc04c82f116de 0xdca01dc37b0072) (w 0xb5c07380f30386 0x187c4a2806112ae 0xec31085f10d1e 0xed2034c03912fe))) (q (q (w 0x6a04cc27303ce 0x87c0f38123038a 0x26411183b5027e 0x251404380691136) (w 0x185c30f868f0c42 0xe44bf85f10076 0x22e42bc81ce8077 0xec4bc812900d3)) (q (w 0xb941ab80688133 0xec4bc81e90132 0xd0c5e4843280d3 0x2665b7898105ca) (w 0x7bc10087531629 0x22e4094809903aa 0x6c4178803b12f2 0x189c001895706f6))))) (q (q (q (q (w 0x53e01c897f00d2 0x7bc100875314f9 0xdec17881b103aa 0x1a4313800312ae) (w 0xe44bf803b12f2 0x70e3a1809882e3 0x25e40a7857902e2 0x70c4bc414f8076)) (q (w 0x15c422c845082e3 0xdec17889cb09c6 0x15e464283b31a6a 0x2dbc4c0803b00d2) (w 0x21a20e1c03912fe 0x8f415d8a5d0202 0x46c08c876105d2 0x5c40f781c3022e))) (q (q (w 0x2f241d98c850686 0x1c1c4bd89230af2 0x2dbc4c0803b12f2 0x43c55e84d48203) (w 0xc4ab8753075e 0x72404589450c56 0x1b2c36f82bb10d2 0x172c5b789810e36)) (q (w 0x7bc2a4814f12ee 0x40445c81290132 0x25e401c897f00d2 0x22e40948c6f0076) (w 0xec4bc87070202 0x7a41d8821c8077 0x22e3138aa480d3 0x26601d80a51305)))) (q (q (q (w 0x23245f9835512ed 0xe44bf800312ae 0x25fc4648976814b 0x2fca080c9790072) (w 0x25fc03089450c3e 0x40608089790072 0xc6c079852d0599 0x4661ac836a821f)) (q (w 0x5141cf82211885 0x46e17a8753010e 0x2920a7c3130e71 0x22bc36c81d517f6) (w 0x260c38183590342 0x2644bc86210076 0x45c0b8c03912fe 0x19ec46083748387))) (q (q (w 0xd643818621014a 0x2644bc803b1306 0x5d2052c03912fe 0x138c59d855d0cf6) (w 0x7040bac945077e 0x2940ea87890ce6 0x5c4096812310d2 0xc4ab81c306b2)) (q (w 0x260c01c897f0c42 0x29604c89790076 0x22bc08d811702e9 0xec4c184d906b2) (w 0x255c052809912f2 0x75401c897f0006 0x187c0f58944825b 0x25fc0ea812d0c2e)))))) (q (q (q (q (q (w 0x29404c89790072 0x226c0d4810e825b 0x88c4ab8167043e 0x260430b868f00c2) (w 0x260c01c897f16de 0x21c04c837b0076 0x46c4ab410f814a 0x13644a2810f0006)) (q (w 0xec4c1803912fe 0xf42087c0a50132 0x5940f1810104ae 0x87410f870306b2) (w 0x187c0018957025a 0x29404c8979021e 0xe44bf803b1306 0x4b41828b7a8203))) (q (q (w 0x2644bc810f0c3e 0x26601c897f014a 0x1c403d824d0035 0xec4c180990202) (w 0xee0528223014a 0x18b40ea8ca10bd5 0x27c204cc4830b96 0x86a052c1e9065e)) (q (w 0x24bc48741018566 0x2d843ad89e31a6a 0x1772087c71b0b8e 0x259a08dc665036a) (w 0x88c53c412d8076 0x5c6178827482cb 0xbc407985231581 0x1844c641758362)))) (q (q (q (w 0x1a240f841b592a2 0x68436c835d0eca 0x1c041ac8bcf0262 0x70e1a783a08383) (w 0x117c50d839705b1 0x1c41c041c58cd6 0x82611181c980d2 0x83e5a683791d2d)) (q (w 0x71614b862d0389 0x6a42a984470199 0x1bac0b88ac1061e 0x148c079898f0cd6) (w 0x5c617884b902ea 0x4c00b80190035 0x5e37a80b50027 0x4a00cc6f50025))) (q (q (w 0x1bd42de84890a66 0xae417340b58b82 0x88c492800f1866 0x3e11a837500a2) (w 0x665ba89930031 0xa5e0d985910025 0xae40318e2d0525 0x14414489250226)) (q (w 0x44e11a814d06ea 0x2dd45c18b810025 0x1c403d801a8513 0x95412d821e85af) (w 0xacc0de809084ab 0x96e15d82d68123 0x7e07684bd003d 0x1b5c7008d4709d1))))) (q (q (q (q (w 0x3b638087670ed2 0x4c400d82d71a01 0x2ae07980aa8567 0x2461c18091043d) (w 0x24216cc2a506d9 0x1c0c043824d0262 0x21c0f282bc8123 0xe0408041e5873e)) (q (w 0x172c0dd81e90262 0x82c03442bd865e 0xa4c091836305ae 0xec40f489c509ee) (w 0x76c177420b8d12 0x9f613e81f08527 0xc52173c1f9127d 0x7435b84ab01a6))) (q (q (w 0x91414184df09c6 0x14200ec95d022e 0x16413e4245974a 0x274c63f801a80b3) (w 0x9ac0f0427d916a 0x7860d88aa5040a 0xfbc035819b0b69 0xbbe03380ac8507)) (q (w 0x3422099c1b10265 0xbd61ac81c11d3a 0xc1611283a71de5 0x3b2186c6f10619) (w 0x6a076c35919a2 0xaa46b44315821a 0x2aa470c83a68683 0xa1e143896486ab)))) (q (q (q (w 0x218a1aec1e916ed 0xa621b1c0fb020a 0x18c16b83f9076e 0xdce1ab813a8533) (w 0x14841bcc1651355 0x4fa1bec0af0b6a 0x2b7c168803d06c6 0x4a1b1c9a30ac6)) (q (w 0x231c19c80a909ea 0x3240478d7b06c6 0x2041528db10196 0x11f423c85a7110e) (w 0x268c26c837d08ee 0xde219cc03f015e 0x16c423e847904a6 0x268c4b283390b66))) (q (q (w 0xca19cc329015e 0x21468e4033820a 0x416057822302ca 0x4121b1c5b50a42) (w 0x2fc426086b706aa 0x38a2082c56b0652 0x4fc4368a6f011e 0xf0404e43799ce6)) (q (w 0x21b453782b502ae 0xde4040807b05ae 0xf40b2810501ce 0xca42d28d2305a2) (w 0x15ac2ae803f18f2 0xd8c23e85a708ee 0x594535409d8ada 0xce41b185a7013a)))))))) (q (q (q (q (q (q (q (w 0x4fc0b68376813b 0x204714808f04da 0x11dc1118165110a 0x11f423c82530b66) (w 0x2743cd85b30b62 0x212047c329015e 0x15b445a80858446 0xb640b6813e813b)) (q (w 0x258c4d983430262 0x20415280cb02ca 0x16cc23b847d10ee 0x23e19c808f013a) (w 0x254204ec3371a1d 0x22ca082c52102ca 0x2bc4a9856d010a 0x21408285b0810b))) (q (q (w 0x26aa042c08f1282 0x2bc45480ab16de 0x4165b78042811f 0xf8c32c416d8b6a) (w 0x23141f9888884db 0xf8c16e8bce85b3 0xd741ab84030152 0x32644280810192)) (q (w 0x15ac38d805f06a9 0x88c064405f8ac2 0x15b42ae8b6f05b2 0x169c168803d00be) (w 0x348c0b6847708fa 0x23c2b5803f0652 0xf626c8169010a 0xfe04082a50501)))) (q (q (q (w 0x11e4129886b114e 0x2bcc2d8847708fa 0xca401e879b0b66 0x22d201ec085015e) (w 0xfcc4b1856d017e 0x23e44b80af12ca 0x11dc23e803f10ed 0xfcc4b1808f0b66)) (q (w 0xf444b80af12ca 0x2fc459403d810a 0x2ac57989510ada 0xf44a08953112a) (w 0xaca01ec0af010a 0x1c2409d82e90576 0xce07d8032807f 0x87a042c299060d))) (q (q (w 0x78c40e408f837e 0xa94064cbcf06da 0x6644d58887069a 0x2bc45480ab032a) (w 0x5b65b782d88277 0xd5c43f871f07c5 0x19402085ff06ba 0x128432c83b707f2)) (q (w 0x546b184c1053e 0x5b409c808501ce 0x16ac2b6856b0aba 0x5a401e813b0b52) (w 0x9b200ac95f09b2 0xdcc43a84a10e3e 0x2aac095835d06ae 0x5444a88b30332))))) (q (q (q (q (w 0x257c09d855d0ada 0xaec5164015807a 0xc426081151376 0x20418380cb01ce) (w 0x39a415287090262 0x3a1a018c5ad08ee 0x1e4106836d103a 0x78c00d823b0536)) (q (w 0xdcc5e782bb0572 0xc423b83570806 0x4ec00a81050b5a 0x32200ac03d12be) (w 0x2fc4b1403186ae 0x225c0ca88b507e6 0xf44af801512ca 0x1c1415e4015815e))) (q (q (w 0x2bc3e28c45007b 0x311c01e88bc8083 0xc1c0f38032807b 0xf2019c7090202) (w 0x12ca01ec8b30c3e 0xe042b689b302ca 0xd0c1ab8071007a 0x185c098803f0066)) (q (w 0xb410c4033802a 0x540198040805b 0x100c12d821e8067 0xc6c166803d0352) (w 0x3cc5b784b315f2 0x88c30b81d70a46 0xcc02082230392 0x5640834033802a)))) (q (q (q (w 0x88c01683b4807b 0x256c2e581e90376 0xcc4a08c490c3e 0x4a00ac0150c2e) (w 0x62c2cc816b12de 0xcfc1b280a706a2 0xb629e81390656 0x2a41ff85990a69)) (q (w 0x116a019c139091a 0xfe201fc0af02c6 0x3442020c3f105de 0x3140924065815a) (w 0x153c04a84971a6e 0xcc016853d0026 0xb64cb88bd10fe 0xd4195812502ed))) (q (q (w 0x18b40fb85c50376 0xd633886eb0b96 0x6c41c7824b1b35 0x1e60d881b680e3) (w 0x22ec1c5866b0f05 0x7c40b824f0b2e 0x147c2898c9d0fde 0xd458d81f6810b)) (q (w 0xd63b9866b0dd6 0x1c604280711175 0x49404a84970189 0xcc29e80b70026) (w 0x144426c803500e2 0xd65b788848067 0x17ea038c1ab0641 0x3b9433e83bb0d6a)))))) (q (q (q (q (q (w 0x2d843af8a20810b 0x7c5258c00812b 0x76c10040a7993a 0xfbc10240a980ce) (w 0x2a400281ff15ca 0x25411e81ab014e 0x147c289856d034a 0xbdc16440a7993a)) (q (w 0x1dfc08f82af01aa 0xfe41c884bb0786 0x1ebc289806b065a 0x2de23e801f0f4e) (w 0xa3c013829305cd 0xbc411282291932 0x4740d180c2804f 0xd5c201836d0576))) (q (q (w 0xd45b788c50552 0x148464e80a7016e 0x13640b483290a22 0x214098870902c6) (w 0x29e00a82f1007e 0x25416881ab0151 0x5ec27f409595be 0x254252872114a6)) (q (w 0x6942d685b108f6 0x19427940958ada 0xa3a032c3b70786 0xa4c054823f0282) (w 0x348c23e87e705a2 0x19412180411a42 0x2464042855d0ac2 0x4841a440a985e2)))) (q (q (q (w 0xb4452980270786 0x1ed43f787ff0fca 0x66c3d987b10f6e 0x16b42d8847d08f6) (w 0x21405380950152 0x5a400a82f10652 0x1c2401f816309b2 0x6ac04640278262)) (q (w 0x13402382010176 0x11e03583f9079a 0x1714046c3250181 0x172c31688c5012b) (w 0xd40168033014f 0x93c1c882ff008e 0x169c2d4801f0b2e 0x1e3429081630ada))) (q (q (w 0x147c3f78817193a 0xce26c81690a26 0x11e16480710595 0x80410181ab1935) (w 0x19c1fb804d065a 0x1c8c02384bd000a 0x2164019853b0d72 0x327441087fd0fd2)) (q (w 0x14840b184d902d2 0x5da002c51f0a26 0x3644049839b01f6 0x18b43b081bb0666) (w 0x4c45b789970b96 0xb8403a89308067 0x144c290838f049e 0x47c0a980d480e3))))) (q (q (q (q (w 0x1fcc3cf87a90ede 0x1d6435c8723008e 0x12f425d8459077a 0xcb40cb83f90722) (w 0xbfc019803500d6 0x15ac23c85b300e2 0x14442908513000a 0x5a400a82f10652)) (q (w 0x9c01f816309b2 0xa2c77781f4800b 0x80410181ab0586 0xfb43d8804d0336) (w 0x12fc26087ed015a 0xedc27984a10a6e 0x1e42f785b50082 0xce2b685610aba))) (q (q (w 0xbfc0168b6f014d 0xcc23e847b00be 0x13640b483290ada 0x4c4384803f02c6) (w 0x1403c8919004e 0x1ab2016c01505e2 0x19bc1ff8463050a 0x18b43b081bb0666)) (q (w 0x2dbc4cb82a90b96 0x11dc23e803505fe 0x1e4016818d0b5a 0xca40988027000a) (w 0xfc26c8169002a 0x9e290806c800b 0x2744153830f0179 0x254c1948b6f12a2)))) (q (q (q (w 0x160028027015e 0x299438481311801 0x1c444e866b066a 0x144414380430a46) (w 0x541788329015e 0x9e00284d902d2 0x22a405581711355 0xc3c066402d8b4a)) (q (w 0x265a019c38b0352 0xc440608a21078a 0x1294462838d061e 0x131c13a8d630d6e) (w 0x3cc18b8aab161e 0xd617885ef114e 0xc3c05480c1113d 0x1144e8818d1112))) (q (q (w 0x4c45b7803507e6 0x1e438484d902d2 0x140168329004e 0x2542013c0af002a) (w 0x2b0413a89470066 0xdfc0ba80ab098e 0x1401388950646 0xb6a002c01505e2)) (q (w 0xbca013c5711dbe 0xa341db822f14a2 0xfe416381d50516 0x256c35e8201040a) (w 0x13ec2ee806b08fa 0x8dc04e81b110ee 0xcdc11c866113be 0xbc439a83351b9e))))))) (q (q (q (q (q (q (w 0x1f0a016c16312ba 0x214711828f03c2 0x1f2c3f0847901ae 0x288411688131a42) (w 0x53c0e38a5d0faa 0x15dc13e403385e2 0x1ac2ae8877056a 0xc9445a82030eb2)) (q (w 0xd1c1358c9504e2 0xbc41a1803304c2 0x232019c71b12ba 0x2d84510895b04c2) (w 0x33a449b8cf1116a 0xbc40e3814f0066 0x149438d851112ba 0x1bc16040338a2a))) (q (q (w 0x21dc09882e91b22 0xd6384856d1c46 0xe9c409839d0aa9 0x279476f884f035e) (w 0xab47798313019e 0x1454292871b044a 0xaac0ea899a807f 0x106178857101a2)) (q (w 0x7f41d382c50e7d 0x69c1358c950116 0xd445a8041045a 0x5417883290686) (w 0x259438d894112ba 0xd607380af000a 0x165c04588a30739 0x20645b08ead04de)))) (q (q (q (w 0x10442c8a5d101e 0x22d42d38d211a46 0x33a44d9893719e2 0x1454019803f006a) (w 0xb44b1871b0a4a 0x54178832909b2 0x2bc4b2894112ba 0xb628880050e12)) (q (w 0xce24584950025 0x6a01ac0ef12c9 0x13446d580ff1236 0x14444b087a5095a) (w 0x10e4af88a48083 0x25fc4d380410a46 0x149c13c88a48083 0x2582020c97f0082))) (q (q (w 0x2dbc4d3852d0032 0xa2445240478082 0x10601c8041008e 0x3b2023c07f043d) (w 0x1361f989a90b36 0x6f4026839f008d 0xae40f1801b0476 0xd5c20182e50576)) (q (w 0x11e111813906e6 0x196436f80591c5d 0x1634176404d80aa 0xa1420040558e12) (w 0x97412f804f018e 0x21041ba83570472 0xa4419e404f893a 0x2cc46180310536))))) (q (q (q (q (w 0x642018c7090262 0x434186404d809a 0x17e1d6808e80b3 0x269a036c3f3134d) (w 0x230c4528031008e 0x97460b40318166 0xd3c18e888303e2 0x269c2ae836d163e)) (q (w 0xc45b7804d124a 0xd5c2018bcf0572 0x5544b080b31186 0xc6098894f114a) (w 0x2bba023c7250669 0x26a2026c2ab145a 0x7044bf806f87e6 0x246c6ef8047134e))) (q (q (w 0x82438488a5095a 0x4c44bf80310ec2 0x262c0d882cc808f 0x97c12b86cb0a8a) (w 0x30420189a7061e 0x3cc05988c316de 0x8243b0804712c2 0x1044bf81310062)) (q (w 0x230a018c94f114a 0x258402a80418166 0xc64a780310032 0x1c240f182590679) (w 0x88c10e821f0262 0x2440188087073e 0x11e018839f0446 0x1b202ac1b104a1)))) (q (q (q (w 0x25fc45289a916de 0x11e018804705ea 0x27ec68a84fd1a25 0x2354382812b0e26) (w 0x142436d84f880db 0xf5438281310fd6 0x1b6018804700da 0x165436d8d150cad)) (q (w 0xf5403682071996 0x11e01880470c6a 0x53418d80551315 0x27040f289a7013e) (w 0x25842788b6f16ea 0x229401880470056 0xc40238499125a 0x24cc0c78a428057))) (q (q (w 0x11c24c802b11aa 0x1044b0402b8062 0x50c07d82d68063 0x36445214041828e) (w 0x9e401540478cbe 0x172c31680948057 0x7640a0820280ab 0xae01c802a80db)) (q (w 0x1832038c4391441 0x1d62e581e9065e 0x16a03cc66f0471 0x42a02dca8d08de) (w 0x1fe0a38149021a 0x1bc45281290081 0x2652042c2231462 0x1a44ca408d85f2)))))) (q (q (q (q (q (w 0x230c2b4822305f2 0x15a4711406992e2 0x220c0408068811f 0x253c04288c3011e) (w 0x2582034c02b12e2 0x159c4da807f80fe 0x26a2040ca311352 0x26d44b040858696)) (q (w 0x15a404283030123 0x1a404380811186 0x21601589710446 0x1a2451182550d55) (w 0x95c07140958446 0x18404a822103a6 0x88c043821f0056 0x15a40428091073e))) (q (q (w 0x1a404380811186 0x1cd401589710446 0x4444d4406981e2 0x258476a88a48103) (w 0x2042b38b1f010b 0x24601589711352 0x15742b381b91351 0x207a04ac02b12e2)) (q (w 0x20445289610212 0x276015897100de 0xaa44528b1f1105 0x27404fca310676) (w 0x1bc021409d812a 0x25c42b482f8814f 0x3a445240a98056 0x2a44ca894d02ce)))) (q (q (q (w 0x25c404e88c3014e 0xac17c409d8056 0x2b63118b62814f 0x24940af81ed132a) (w 0x11c0ea810702b2 0x4a41ab810305ca 0x20445289610212 0xac4b8809500de)) (q (w 0x25344ca4047929e 0x2540238a31014e 0x24c59b8176808f 0x2b3404687610666) (w 0x2584441810900ee 0x1bc040808f114a 0x25c42b4894f1352 0x3744ca406f8056))) (q (q (w 0x11c461806f0152 0x6e44614047813a 0x159c4d4855d0ad2 0x242037c02b12e2) (w 0x20c03e88830216 0xac4b8808100fe 0x1de0378047013e 0x22943ba8acd1da9)) (q (w 0x26a40408af912c2 0x10a03fc02b12e2 0x220c0cb85b10a4e 0x1dc461807f0682) (w 0x2582023c06f008e 0x1be0e18359001e 0x11e078804700d1 0x1d0429085270109))))) (q (q (q (q (w 0x45c4d480f10e36 0x2c240374069808e 0x1e1c4928167114a 0x6841ac86d90572) (w 0x45c03480f10e6a 0x11e0158971008e 0xdb4154803d1249 0xf61ab812905ca)) (q (w 0x11c078831b0085 0x8d41b4829c8087 0xbac12d8100808f 0x1a638383b103d2) (w 0x2a22037c0ff0629 0x48c16b407780f6 0xdac059842c80ff 0x7944a7826712c2))) (q (q (w 0x2d2040c04312fe 0x3a041c6f504ca 0x2eb42ae834f172a 0x25843ab89a7016a) (w 0x2294015897104c6 0x3e4d4804312fe 0xb7a027c2a9009d 0x95c12f86cb07d6)) (q (w 0x2b34044876105c6 0x20f42e1879300e6 0xc45d6829d0dea 0x25fc4a780810296) (w 0x36435740738086 0x11ac210898b04fe 0x1bd41ec85b708e2 0x253c040814d016a)))) (q (q (q (w 0x10c4bf8bad0e0e 0x2dbc4d380731862 0x220c035802b12e2 0x3c027894f0102) (w 0x3e452804312fe 0x253c04182d30061 0x257c007804312fe 0x15c52b8244801f)) (q (w 0xc609483570286 0x25fc0078da30b22 0x11c07e40578086 0x368c5b784f10b46) (w 0x10c4bf800f00ae 0x25fc027895f0056 0xd6402840478086 0x9940518051849a))) (q (q (w 0x3c023802b1b46 0x3e01c804312fe 0x4a015c0611309 0x1bd40d9829716fa) (w 0x254c030898e8073 0x11e38380748087 0x229a02bcb6f132d 0xdbc49b407396de)) (q (w 0x26ca03ac22d1366 0x25d2040c17d02fe 0x2bc4b28983000a 0x2bc4cc4083801e) (w 0x23605789aa810b 0x23e007800512c5 0x24618c86651da5 0x1c6c64a80a10405))))))))) (q (q (q (q (q (q (q (w 0x19fc1a389368127 0x4d415d8c00812b 0x171c08d409d8e12 0x149477183f0813f) (w 0xb5454e40a388f6 0x24c3bc40a78e36 0x1d1c07c80670f2a 0xb3c49882af004a)) (q (w 0xbc40d889e5058e 0x22a012c00f0c56 0x3c1788c950142 0xfc0ae408b8e36) (w 0xfe007862b05e2 0x138c03580810335 0x1f5406b83a90f66 0x397401f830b08a2))) (q (q (w 0xca419383f30ace 0x206007862b0006 0xe2c06b80eb07e1 0x10f428e81f7074e) (w 0xc6c0d689d10cc2 0xc9c01f8a5c8143 0x2a6007862b0006 0xc14035806d1441)) (q (w 0x18ac01182f105fa 0x2794087406d801e 0x2084054806d0362 0xbc447782690046) (w 0xefc007862b0006 0x1f0c4ce80b080db 0xefc007800305b6 0xa0a054c7df102a)))) (q (q (q (w 0xfe42d6831b0ad2 0x11ec29280a307e2 0xca452e87b90152 0x28e1df800f0c56) (w 0x2a65f98e510159 0x37c053806b05f9 0x9a4011806d013e 0x18ac00182f111de)) (q (w 0x542036c3bf001e 0x2bc4a9409f829e 0x2c605788a8815b 0x3862059c5251155) (w 0x2c4a240b78562 0x13ec52980708177 0x1d41168ee50b7e 0x6c4045809113ca))) (q (q (w 0x333409940718e36 0x3c31381b113ae 0x4b4133819e80eb 0x2fe10480bd801e) (w 0x227c00c831b17a1 0x2145b78289132e 0x25e200cc0bd017e 0x6605e80190412)) (q (w 0x106020807717ad 0x7a4034807f0769 0xb5c10d40778762 0x82c03480290246) (w 0x14a03fc3b103d2 0x136401d807704ce 0x1fa00cc00f0032 0x159c0e7403b8972))))) (q (q (q (q (w 0xec2f8801900a7 0xed403d8bd68077 0x7a401d83b100d2 0xed43458ecc8077) (w 0x7a462280a5008e 0x7a430b81eb0c2e 0x2bc4b289750006 0x64029800f0076)) (q (w 0x12c4da40478be2 0x159c19481cb033a 0x10472988988097 0x7a419888b71cb6) (w 0x17c400c804712aa 0x52020c03b015e 0x6401d804106a6 0x259200ac00f0be2))) (q (q (w 0x109c001403b86b6 0xc6c16640418946 0xf3c0d4831f1152 0x88c0f1805f043e) (w 0x185c33b8035076a 0xc06d812d010e 0x25945b782270076 0x5413381190e16)) (q (w 0x187c14a4035801e 0x11e0258afa8077 0x544c8801912b6 0x225a00cc03504ce) (w 0xd0c1f9801d0042 0x159c11182671a56 0x159c0208019006a 0x7600c8035001e)))) (q (q (q (w 0xdd40ef835717d9 0x23bc41082230fa2 0x187c1df802304d2 0x257400c80350652) (w 0x3c00e812d000e 0x74096800b04ce 0x2dbc0ad4019801e 0x661338019003b)) (q (w 0x22dc44c830f0079 0xca402280ab13a2 0x3c0ee812d12ea 0x3c08c819f0043) (w 0x7400c826712aa 0x21c715401984ce 0xf67158018806b 0x192c16b820f03a1))) (q (q (w 0x6400a8035007a 0x6603386b0802b 0x24c3ef82fb07d1 0x54178832900d6) (w 0x235413d4035801e 0x1c2400a807d0036 0x1be40158bbe807b 0x3c3108627095a)) (q (w 0x258a015c12f002a 0x260468e88a715e6 0xca402288d28083 0x255c2fe889a808b) (w 0x541788041008a 0xf41b34041801e 0xf6098891b02e6 0x2dbc02082d91171)))))) (q (q (q (q (q (w 0x4c453f82790326 0x3a020c0af007a 0x12e1f380458016 0x3cc1188b6f0119) (w 0x1044c189650162 0x3c057801505e2 0xf6025803d04f2 0x4ac15b8a7f0061)) (q (w 0x1e4c0a24031807a 0x141473e806f06be 0x12b4539891b1bbe 0x23a01ec1310e12) (w 0x2bc2d2803d16de 0x222020c3090062 0x2e940a3891b009e 0x4c401880150082))) (q (q (w 0x100c15d82448083 0x1041ab81310097 0x388c01682108083 0x22d453d856d112e) (w 0x20c15380050e36 0x136419485a5007a 0x104018800f015e 0xdc00c81f8800b)) (q (w 0xd415f87d901c2 0xbec5b8871b0652 0x54178806b01be 0x14a41d34019801e) (w 0x32140ae8ef30ae6 0x1ac17d80df0032 0x2dc417880950652 0xafa00cc015001e)))) (q (q (q (w 0x3214106867d0ae2 0x2541948d35009a 0xb6007801505e2 0x2884124801f038d) (w 0xca42948253060a 0x15ec007801505e2 0x8c510401f8ae6 0x246405b815d00ca)) (q (w 0x15742bd8573003e 0x6443d82a9005a 0xbc4194809516e2 0x5a40988709002a) (w 0xc44a2804109b2 0x6600780af1306 0x11441d2852902b9 0x6ec139401f8652))) (q (q (w 0x25dc09f85cb0c5a 0x7c049808b00c6 0x26cc49b857b0ae6 0xa8c199836d0686) (w 0x644bc8761047a 0x226c098801505e2 0x2bc4c180410156 0xf445c8957001e)) (q (w 0x160028031015e 0x270c0098097018d 0x27438783db0542 0x6c0198b4d04f6) (w 0x2e940a3891b0112 0xc400a800500ba 0x12a002c1310e12 0x16098800506ae))))) (q (q (q (q (w 0x19ac0e288ff026d 0xeaa009c2170b96 0x1bc400d81cd0022 0x172c30b802b00b2) (w 0x145df893b042e 0x460188015001e 0x72c10a82411165 0x1c6c00889410176)) (q (w 0x2b44a5801312a2 0x185c3158bbf1276 0x541948031000a 0x2dbc4624005801e) (w 0xe4c38887468023 0x24c416786bf055e 0x5417881b11dbe 0x10d41fd4013801e))) (q (q (w 0x2cc55486671012 0x5e200cc32905f6 0x64035819b0426 0x1de43ef87b91096) (w 0x54194803f14ba 0x18445d401987e6 0x14542fa401f9166 0x20405380d11c32)) (q (w 0x54178832900da 0x8e00783270e36 0x1a142b886bf1d45 0x1b400088550fb2) (w 0xd1469a83b30652 0x3c00a82f11366 0xb600282328057 0x37c04980490031)))) (q (q (q (w 0x5bc016896d00d6 0x3c00a82f1000a 0xabc03381828033 0xb6c01381c701be) (w 0xd1c1b6830f0456 0x15b467480d30686 0xbc4057871b0e6a 0xb40b7803f001e)) (q (w 0x21e41548329002a 0x3da013c0050032 0x9c45b81290206 0x1844a1801910f2) (w 0x226408484b90b9a 0x4f40a14019800a 0x343c43c40278212 0x33a41878e230686))) (q (q (w 0x250c03880250ada 0x644b48091004e 0xb44b683290972 0xbc4002889902de) (w 0x255200cc00f002a 0xb405780190042 0x140728005025a 0xb41f9816e8033)) (q (w 0x36002800d0032 0xe9405385f901a1 0x6940f981891442 0x39741938329032e) (w 0x54178856701a6 0x66007800d0e36 0x1c6c2b380d30045 0xefc0044021801a))))))) (q (q (q (q (q (q (w 0x1ac1c583f90132 0x54178832d08fa 0x6a004c00f001a 0x42411a8d790eea) (w 0x37e403e801a8047 0x2254012c235053a 0x24454402792be 0x22a2004c8a10042)) (q (w 0x228401082a91ad2 0x1cc378800910d6 0x257c002812d004e 0x227478080128013) (w 0xc4af80270012 0x3a004c00f001a 0x5a009c009005e 0xac45480178136))) (q (q (w 0xe405a88890aba 0x22544508073001a 0x260098009004a 0x4e5b7802512a1) (w 0x16b443f818103f5 0x1d9c3c3855d163e 0x1c6438183590682 0x29ec03a80b70086)) (q (w 0xc6c293818507e6 0x5417880030026 0x4b4007800d0012 0x7642ff4013800a) (w 0x42010c3bf0146 0x159c2b489ab0372 0x4b40068b6f0aba 0x428b4025800a)))) (q (q (q (w 0x541788329032a 0x68a000c00f001a 0x4a42ec813f160e 0x7bc03780010022) (w 0x1c1c31685cb0d22 0x2214180803b00ae 0x2400980250fae 0x345b78005025a)) (q (w 0x26aa013c6f1001e 0x1343bd402d8682 0x1c1c00881290182 0x9c02b8001131a) (w 0x1f5c442802d0076 0x2dbc00a82f1004a 0x4c006812d0012 0x600780050602))) (q (q (w 0x21fc05481d90145 0x221c378854506b2 0x4c72783f310fa 0xc6c4eb8b6f190e) (w 0x614330815d016e 0x149c05c81a905e2 0x540008005025a 0x46007800d0012)) (q (w 0x8600a80210019 0x964c783eb1331 0x19841f980110682 0x8405c81a9030a) (w 0x2dc0ae8a7b0d6a 0xc6c643852713ae 0x2dbc00a82f10012 0x4b40098001001e))))) (q (q (q (q (w 0x460228001800a 0x91407383430afd 0x3c00a82f10286 0x61c1e584de8027) (w 0x1444d54021822e 0x8d45b78ba50026 0x1bc476f898c8027 0x4c08b80211396)) (q (w 0x8d45d6855d061e 0x5417880b5053a 0x34007800116de 0x342bc802a8027) (w 0x28411e82388043 0x4419488bd0226 0x2418d8001048e 0x1bc4007801505e2))) (q (q (w 0xca403680210072 0xc6c64380010022 0x2dbc00a80090026 0xe2c4944027801a) (w 0xefc4d683f70d7e 0x3c008801505e2 0xae004831b001a 0x266401280790225)) (q (w 0x2d4031855d0056 0xc0138029053a 0x4c18d8001048e 0x54178800d0012) (w 0x8445d4025801e 0x44012898f0072 0xc6c6438001048e 0x5417880090026)))) (q (q (q (w 0x400b800f16de 0x3c00188e30003 0x14ac3564009801a 0x2594154849b06da) (w 0x40068003015e 0x6a008c009001e 0x39c1b08157024e 0x27c0948331020e)) (q (w 0x4443b8019116a 0x397444b83430cf6 0x4b419383f31a56 0xbc44a0800b0c7a) (w 0x25740578965002a 0xc0008009000a 0x1d82008c00f001a 0x256c094835711ca))) (q (q (w 0xca4010806d116a 0x25740578965002a 0x3400180010012 0x343c43b4013801e) (w 0x1d41a18019061e 0x4b44ac8d2b00e2 0xca4009800b0022 0x2bc4b2801505e2)) (q (w 0x4006800312ba 0x6004800f000a 0x144a1806112d1 0x3c00086270c56) (w 0x29c2284003802a 0x182c1e483b7089e 0x185c0028c850e0e 0x1845df85cb0c42)))))) (q (q (q (q (w 0x397433d83270ace 0x2dbc0da82f10006 0x3c00086270c56 0x16c3054009802a) (w 0x2400f87070252 0x39744d9867b0686 0x185c00287550ace 0x2dbc0da80030b4a)) (q (w 0x2efc2e586270c56 0x400a800f00c2 0xc1b880428007 0x18ac0028061177e) (w 0x5400780010c4e 0xfcc011889c8007 0x189c3158b6f036a 0x5400780031276))) (q (q (w 0x113402140098002 0x185c0018c6d0012 0x3c00086270c56 0x2c0964003802a) (w 0x18ac00280030013 0xe00a800f0002 0x2e00180050039 0x17f445b80551131)) (q (w 0x25ac4aa89750396 0x4310832912da 0x2bc00a82f10016 0x36002800f0006) (w 0x6240be80551169 0x2a7427184a9074a 0x34c33d860b076e 0x172c38388971366)))) (q (q (q (w 0xfcc2b383271cba 0xca44b2895b0e36 0x2c00086210c2e 0x3c00180af002a) (w 0xedc4d04011801a 0x396c730819709ba 0x26641cc8055118e 0x3d41c581611552)) (q (w 0x14840ce8277016e 0xbc400680110946 0x431086270c56 0x1400780af002a) (w 0x431580090016 0x26002800f002a 0x56c00380470259 0x261c5b78969131e))) (q (w 0xc057800912b2 0x5400280010c4e 0x37b001e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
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
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3608,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1013 u148 148),Z1851,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u76 Z184 76),Z3913,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),(R Z2034 u56 56),Z2826⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R u121 Z3037 121)⟩,⟨⟨Z742,Z4139,Z742,Z742⟩,(R u37 (R u1 Z1678 1) 37),Z2408,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z2656⟩,⟨⟨(R Z323 u5 5),Z3955,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1222 96),Z2064,(R u120 Z2892 120)⟩,⟨⟨(R u76 Z539 76),Z4084,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1524 u32 32),Z2341,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1750,Z2432,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2687⟩,⟨⟨Z383,Z3976,Z383,Z383⟩,Z1294,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4103,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1551,Z2367,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z923,Z1774,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1974 37),Z2753⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1386 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R Z669 u69 69),Z4121,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1591 91),Z2385,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z962 u27 27),Z1813,(R (R Z2567 u58 58) u178 178),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3612,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1018,(R Z1866 u108 108),Z2639⟩,⟨⟨Z190,Z3940,Z190,Z190⟩,Z1182,(R u120 Z2045 120),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z498 76),Z4042,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1487 85),(R u101 Z2313 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z765,Z4143,Z765,Z765⟩,(R u101 (R u65 Z1704 65) 101),Z2413,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u101 Z1898 101),Z2663⟩,⟨⟨Z335,Z3960,Z335,Z335⟩,(R u120 (R u96 Z1228 96) 120),(R u57 Z2076 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u91 (R u76 Z544 76) 91),Z4088,(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,Z1532,Z2346,(R u121 Z3137 121)⟩,⟨⟨Z883,Z4166,Z883,Z883⟩,Z1754,Z2439,Z3441⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1084 21),(R u101 Z1938 101),(R u120 Z2692 120)⟩,⟨⟨(R Z404 u80 80),Z3981,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1311 u58 58) u154 154),Z2150,(R u121 Z2933 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4107,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R (R Z1574 u27 27) u32 32),Z2371,(R Z3205 u128 128)⟩,⟨Z928,Z1785,Z2511,Z3498⟩⟩,⟨⟨⟨Z157,Z3872,Z157,Z157⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R Z2777 u56 56)⟩,⟨⟨Z465,Z4023,Z465,Z465⟩,(R (R u91 Z1390 91) u92 92),(R Z2217 u108 108),(R u121 Z2976 121)⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,(R u91 Z1598 91),Z2389,(R Z3261 u128 128)⟩,⟨(R u91 Z971 91),Z1819,Z2590,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,(R Z1870 u108 108),Z2644⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,(R u96 Z1213 96),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨Z502,Z4047,Z502,Z502⟩,Z1506,Z2329,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z775 u80 80),Z4148,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1727,Z2417,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2677⟩,⟨⟨(R Z349 u69 69),Z3968,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1256 u27 27),(R u121 Z2100 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4093,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,(R u96 Z1539 96),Z2353,(R u121 Z3150 121)⟩,⟨Z898,Z1760,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z414 1),Z3995,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1335 u92 92),(R Z2166 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R Z640 u5 5),Z4112,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1582 96),Z2376,Z3209⟩,⟨(R Z933 u81 81),Z1797,Z2547,Z3505⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3901,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u120 Z2793 120)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,Z1409,(R Z2221 u108 108),(R u121 Z2980 121)⟩,⟨⟨(R Z719 u80 80),Z4130,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2395,Z3318⟩,⟨(R Z985 u81 81),(R (R Z1839 u44 44) u164 164),Z2594,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),Z2649⟩,⟨⟨Z290,Z3951,Z290,Z290⟩,(R u120 Z1218 120),(R u120 Z2054 120),Z2858⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1518,Z2335,Z3105⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1734,Z2426,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u37 Z1911 37),Z2683⟩,⟨⟨Z373,Z3972,Z373,Z373⟩,(R u121 (R u91 Z1274 91) 121),Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z557 91),Z4099,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1543,Z2361,Z3168⟩,⟨Z908,Z1770,(R (R Z2482 u108 108) u128 128),Z3473⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,Z2170,(R u121 Z2941 121)⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,(R u96 (R u91 Z1586 91) 96),Z2380,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z943,Z1801,Z2560,Z3521⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,(R u85 Z1159 85),Z2016,Z2804⟩,⟨⟨(R Z481 u12 12),Z4032,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1456 21),(R u37 Z2284 37),(R u121 Z3027 121)⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1659,Z2401,Z3323⟩,⟨Z997,(R (R Z1843 u44 44) u164 164),Z2613,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1014 u148 148),Z1854,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z185 76),Z3915,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1170 85),(R Z2035 u56 56),(R Z2827 u56 56)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z745 u143 143),Z4140,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u101 (R u65 Z1692 65) 101),Z2409,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1045 21),(R u101 Z1894 101),Z2657⟩,⟨⟨(R Z326 u5 5),Z3956,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 (R u96 Z1223 96) 120),(R u57 Z2067 57),(R u120 Z2895 120)⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4085,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,(R u96 Z1527 96),Z2342,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4160,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1751,Z2434,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2689⟩,⟨⟨(R Z400 u80 80),Z3978,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1296,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4104,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1553,Z2368,(R (R Z3183 u58 58) u190 190)⟩,⟨Z924,Z1775,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3493⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u21 Z1130 21),(R Z1983 u167 167),Z2770⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1387 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2973 121)⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,(R u91 Z1592 91),Z2386,(R Z3258 u128 128)⟩,⟨(R u91 Z967 91),Z1814,Z2583,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1867,Z2641⟩,⟨⟨Z247,Z3941,Z247,Z247⟩,Z1188,Z2046,(R u120 Z2838 120)⟩,⟨⟨(R u76 Z499 76),Z4043,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1488 85),(R u101 Z2316 101),Z3052⟩,⟨⟨(R Z771 u80 80),Z4145,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1712,Z2414,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1052 21),(R u101 Z1901 101),Z2667⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,Z1235,(R u57 Z2080 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u76 Z545 76),Z4089,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1536,Z2347,(R u121 Z3138 121)⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,Z1755,Z2444,Z3443⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2693⟩,⟨⟨(R Z405 u80 80),Z3983,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1312 u58 58) u154 154),Z2161,(R u121 Z2934 121)⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,(R (R Z1576 u27 27) u32 32),Z2372,(R Z3206 u128 128)⟩,⟨Z929,Z1788,(R u121 Z2516 121),Z3500⟩⟩,⟨⟨⟨Z160,Z3896,Z160,Z160⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u120 Z2790 120)⟩,⟨⟨Z466,Z4024,Z466,Z466⟩,(R (R u91 Z1391 91) u92 92),(R Z2218 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,(R u96 Z1634 96),Z2390,(R Z3262 u128 128)⟩,⟨Z972,Z1821,Z2591,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R u37 Z1873 37),Z2645⟩,⟨⟨Z287,Z3948,Z287,Z287⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R u120 Z2842 120)⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,Z1507,Z2330,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1728,Z2418,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u120 Z2678 120)⟩,⟨⟨(R Z352 u69 69),Z3969,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2102 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u91 Z550 91),Z4094,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u96 Z1540 96),Z2356,Z3155⟩,⟨Z899,Z1761,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z420 1),Z3997,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1336 u92 92),(R Z2167 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R Z642 u5 5),Z4113,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1583 96),Z2377,(R Z3210 u128 128)⟩,⟨(R Z934 u81 81),Z1798,Z2548,Z3506⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3905,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1154 u151 151),(R u101 Z1999 101),(R u120 Z2794 120)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u21 Z1449 21),Z2222,(R u121 Z2981 121)⟩,⟨⟨(R Z720 u80 80),Z4131,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2398,Z3319⟩,⟨Z989,(R (R Z1840 u44 44) u164 164),Z2600,Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3647,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1039 u92 92),(R u101 Z1889 101),Z2650⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1219 96),(R u120 Z2056 120),(R u120 Z2886 120)⟩,⟨⟨Z530,Z4081,Z530,Z530⟩,Z1519,Z2336,(R u57 Z3106 57)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4156,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1735,Z2427,Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1912 37),(R u120 Z2684 120)⟩,⟨⟨(R Z375 u136 136),Z3973,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 (R u91 Z1277 91) 121),Z2122,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z558 91),Z4100,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1544,Z2362,Z3178⟩,⟨Z920,Z1771,(R (R Z2483 u80 80) u108 108),Z3475⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z440 65),Z4011,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1340 u92 92),Z2188,(R u121 Z2942 121)⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,(R u96 Z1587 96),Z2381,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z946,Z1808,(R (R Z2562 u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3909,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1166 85),Z2022,Z2806⟩,⟨⟨(R u76 Z486 76),Z4033,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1458 21),(R u37 Z2287 37),(R u121 Z3028 121)⟩,⟨⟨Z727,Z4135,Z727,Z727⟩,(R u37 (R u1 Z1666 1) 37),Z2402,Z3325⟩,⟨Z1001,(R (R Z1844 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1015 u148 148),Z1857,Z2627⟩,⟨⟨Z186,Z3916,Z186,Z186⟩,(R u85 Z1171 85),Z2042,(R Z2829 u56 56)⟩,⟨⟨(R u76 Z496 76),Z4040,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1478 85),(R u101 Z2310 101),(R u121 Z3039 121)⟩,⟨⟨(R Z747 u143 143),Z4141,(R Z747 u143 143),(R Z747 u143 143)⟩,(R u101 (R u65 Z1698 65) 101),Z2411,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u101 Z1895 101),Z2661⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,(R u96 Z1225 96),(R u57 Z2070 57),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z542 76),Z4086,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1529 96),Z2343,Z3129⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4161,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1752,Z2435,Z3428⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u120 Z2690 120)⟩,⟨⟨(R Z401 u80 80),Z3979,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1305,(R (R Z2142 u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4105,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1569,Z2369,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z925,Z1782,Z2488,Z3495⟩⟩,⟨⟨⟨Z148,Z3870,Z148,Z148⟩,(R u21 Z1131 21),(R u101 Z1985 101),Z2771⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R (R u91 Z1388 91) u92 92),(R (R Z2196 u59 59) u171 171),(R u121 Z2974 121)⟩,⟨⟨Z674,Z4123,Z674,Z674⟩,(R u91 Z1596 91),Z2387,(R Z3259 u128 128)⟩,⟨Z969,Z1817,Z2588,Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R Z1868 u108 108),Z2642⟩,⟨⟨(R Z272 u5 5),Z3943,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,(R u120 Z2047 120),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z500 76),Z4044,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1496,(R u101 Z2317 101),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z772 u80 80),Z4146,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1723,Z2415,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2674 120)⟩,⟨⟨Z344,Z3964,Z344,Z344⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u120 Z2908 120)⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4090,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,(R u96 Z1537 96),Z2348,(R u121 Z3143 121)⟩,⟨Z896,Z1757,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1086 21),(R u101 Z1940 101),Z2697⟩,⟨⟨(R u1 Z408 1),Z3990,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1313 u58 58) u154 154),(R Z2164 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,(R (R Z1578 u27 27) u32 32),Z2373,(R Z3207 u128 128)⟩,⟨(R Z930 u81 81),Z1791,Z2541,Z3501⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3897,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u120 Z2791 120)⟩,⟨⟨Z469,Z4025,Z469,Z469⟩,(R (R u91 Z1392 91) u92 92),(R Z2219 u108 108),(R u121 Z2978 121)⟩,⟨⟨Z714,Z4127,Z714,Z714⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2392,Z3263⟩,⟨(R u91 Z980 91),Z1822,Z2592,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u37 Z1875 37),Z2646⟩,⟨⟨Z288,Z3949,Z288,Z288⟩,(R u96 Z1216 96),Z2052,Z2849⟩,⟨⟨Z510,Z4049,Z510,Z510⟩,Z1510,Z2332,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z781,Z4151,Z781,Z781⟩,Z1729,Z2420,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u120 Z2679 120)⟩,⟨⟨Z363,Z3970,Z363,Z363⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u91 Z554 91),Z4097,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u96 Z1541 96),Z2358,Z3158⟩,⟨Z901,Z1763,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z429 u137 137),Z4001,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1337 u92 92),Z2168,(R u121 Z2939 121)⟩,⟨⟨(R Z643 u5 5),Z4114,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 (R u91 Z1584 91) 96),Z2378,Z3211⟩,⟨Z936,Z1799,Z2551,Z3517⟩⟩,⟨⟨⟨Z177,Z3906,Z177,Z177⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u120 Z2795 120)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,(R u21 Z1452 21),Z2276,(R u121 Z2982 121)⟩,⟨⟨(R Z721 u80 80),Z4132,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2399,Z3321⟩,⟨Z990,(R Z1841 u164 164),Z2606,Z3599⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1890 101),Z2651⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u120 Z2057 120),(R u120 Z2888 120)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4082,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1520,Z2339,(R u57 Z3111 57)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4157,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1737,Z2429,Z3420⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z1076,(R u37 Z1913 37),(R u120 Z2685 120)⟩,⟨⟨(R Z376 u136 136),Z3974,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1288,Z2135,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z593 76),Z4101,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1545,Z2365,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z921,Z1772,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1381 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,(R u96 Z1588 96),Z2382,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z955,Z1809,(R (R Z2563 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3910,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1167 85),Z2029,Z2823⟩,⟨⟨(R u76 Z488 76),Z4036,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1462 21),(R u37 Z2290 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z730,Z4136,Z730,Z730⟩,(R u37 (R u1 Z1672 1) 37),Z2404,Z3326⟩,⟨(R Z1011 u148 148),Z1848,(R (R Z2616 u59 59) u179 179),Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R Z1865 u108 108),Z2630⟩,⟨⟨(R u76 Z187 76),Z3917,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1180,(R u120 Z2043 120),(R Z2830 u56 56)⟩,⟨⟨(R u76 Z497 76),Z4041,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1482 85),(R u101 Z2311 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z748 u143 143),Z4142,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u101 (R u65 Z1703 65) 101),Z2412,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1049 21),(R u101 Z1896 101),Z2662⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,(R u120 (R u96 Z1226 96) 120),(R u57 Z2074 57),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z543 76),Z4087,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1530 96),Z2345,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4165,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1753,Z2437,Z3430⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u120 Z2691 120)⟩,⟨⟨(R Z403 u80 80),Z3980,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1310 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4106,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1573,Z2370,Z3203⟩,⟨Z927,Z1783,(R u57 Z2490 57),Z3496⟩⟩,⟨⟨⟨Z151,Z3871,Z151,Z151⟩,(R u21 Z1132 21),(R u101 Z1986 101),(R Z2776 u56 56)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,(R (R u91 Z1389 91) u92 92),Z2214,(R u121 Z2975 121)⟩,⟨⟨Z677,Z4124,Z677,Z677⟩,(R u91 Z1597 91),Z2388,(R Z3260 u128 128)⟩,⟨(R u91 Z970 91),Z1818,Z2589,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R Z1869 u108 108),Z2643⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,(R (R Z1206 u32 32) u56 56),Z2048,(R u120 Z2840 120)⟩,⟨⟨(R u76 Z501 76),Z4045,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1500,Z2325,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z773 u80 80),Z4147,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1726,Z2416,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2676⟩,⟨⟨(R Z348 u69 69),Z3967,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z547 76),Z4092,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1538 96),Z2351,(R u121 Z3144 121)⟩,⟨Z897,Z1758,(R (R Z2457 u44 44) u176 176),Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z1958,Z2700⟩,⟨⟨(R u1 Z411 1),Z3993,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1314 u58 58) u154 154),(R Z2165 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R u96 (R u91 Z1580 91) 96),Z2375,(R Z3208 u128 128)⟩,⟨(R Z932 u81 81),Z1796,Z2544,Z3503⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3900,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u120 Z2792 120)⟩,⟨⟨Z476,Z4026,Z476,Z476⟩,(R u91 Z1393 91),(R Z2220 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R Z718 u80 80),Z4128,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2394,Z3317⟩,⟨(R u91 Z982 91),Z1831,Z2593,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u37 Z1879 37),Z2647⟩,⟨⟨Z289,Z3950,Z289,Z289⟩,(R u120 (R u96 Z1217 96) 120),(R u120 Z2053 120),Z2850⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,Z1517,Z2333,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1732,Z2421,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u120 Z2680 120)⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,(R u121 Z1271 121),Z2112,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z555 91),Z4098,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u96 Z1542 96),Z2359,Z3166⟩,⟨Z906,Z1765,Z2463,Z3472⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4003,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u92 92),(R Z2169 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z645,Z4115,Z645,Z645⟩,(R u96 (R u91 Z1585 91) 96),Z2379,Z3225⟩,⟨Z942,Z1800,Z2553,Z3519⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3907,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),Z2011,Z2797⟩,⟨⟨(R Z480 u12 12),Z4031,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1455 21),(R u37 Z2278 37),(R u121 Z3026 121)⟩,⟨⟨(R Z723 u80 80),Z4133,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2400,Z3322⟩,⟨Z992,(R (R Z1842 u44 44) u164 164),Z2610,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z2655⟩,⟨⟨Z317,Z3954,Z317,Z317⟩,(R u120 Z1221 120),Z2059,(R u120 Z2889 120)⟩,⟨⟨(R (R Z537 u12 12) u27 27),Z4083,(R (R Z537 u12 12) u27 27),(R (R Z537 u12 12) u27 27)⟩,(R Z1521 u32 32),Z2340,(R u57 Z3112 57)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4158,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1749,Z2430,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u120 Z2686 120)⟩,⟨⟨(R Z377 u136 136),Z3975,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1293,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4102,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1546,Z2366,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z922,Z1773,(R (R Z2485 u80 80) u128 128),Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3865,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u37 Z1973 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1384 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨Z656,Z4119,Z656,Z656⟩,(R u96 Z1589 96),Z2383,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z957 u27 27),Z1811,(R (R Z2565 u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,(R u85 Z1168 85),(R Z2032 u56 56),Z2824⟩,⟨⟨(R u76 Z489 76),Z4037,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1467 21),(R Z2299 u173 173),(R u121 Z3036 121)⟩,⟨⟨Z731,Z4138,Z731,Z731⟩,(R u37 (R u1 Z1677 1) 37),Z2406,Z3327⟩,⟨(R Z1012 u148 148),Z1850,(R (R Z2618 u59 59) u179 179),Z3606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
