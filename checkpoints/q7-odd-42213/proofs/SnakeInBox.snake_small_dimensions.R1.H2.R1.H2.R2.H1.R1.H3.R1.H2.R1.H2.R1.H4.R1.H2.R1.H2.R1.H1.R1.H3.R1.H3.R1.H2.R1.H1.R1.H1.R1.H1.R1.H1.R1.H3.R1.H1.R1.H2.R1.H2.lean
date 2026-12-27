import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (lf 1008894837687255184) (lf 869299194305118368) (lf 53332690034775)) (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 1679437) (lf 1108012517094375590)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 132505178579089) (lf 508967238012370992)) (node (lf 119859250946194) (lf 35738222026781) (lf 16711950537) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 954875284611965060) (lf 123710025195735)) (node (node (lf 918828891648401540) (lf 1277980) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 15906611405) (lf 62129722466349)) (node (node (lf 117108525703317) (lf 136353669906516) (lf 117108525703317) (lf 117108525703317)) (lf 29140413874196) (lf 12470404365078758055954) (lf 67076786634802)) (node (lf 8117414155484147122316) (lf 95509714830349899919622172) (lf 8255135771) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (lf 26940786647049) (lf 127008023109831) (lf 53332622835744)) (node (node (lf 44533509398537) (lf 123156577386536) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 14027448463) (lf 69826572574823)) (node (node (lf 47830433718279) (lf 139653412798566) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280873) (lf 14832804037) (lf 16577781975)) (node (lf 1318945) (lf 139100905971869) (lf 68725718605853) (lf 3326235))) (node (node (node (lf 13745036271621) (lf 3277179) (lf 13745036271621) (lf 13745036271621)) (lf 828759099802157192) (lf 468418346611146760) (lf 129757540286628)) (node (node (lf 5570224147) (lf 139650057355316) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 132507191861423)) (node (lf 12416393367) (lf 8254906427) (lf 15101255893) (lf 16846119099)) (node (lf 53330676293661) (lf 105565935583406) (lf 139103053766869) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 1613893) (lf 69825498701911)) (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 6241755205) (lf 62129454243913)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (lf 1378133375302656018) (lf 132506252353681) (lf 132507124990160)) (node (lf 33537319477269) (lf 68723570860061) (lf 1117015867253227720) (lf 69826371108926))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (lf 1324083581899038726) (lf 43435608825863) (lf 140202833862863)) (node (node (lf 9961593105863934074886) (lf 117658213859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4058562945784431820814) (lf 5436465223) (lf 16980517101)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447589) (lf 14698602707) (lf 2023603)) (node (lf 6375612443) (lf 139101174472891) (lf 14832853147) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (lf 468400752277356552) (lf 963883583378350214) (lf 15101305041)) (node (node (lf 2951695242168969052172) (lf 138549740404776) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622097) (lf 16040845519) (lf 69826572574767)) (node (node (lf 118207768879239) (lf 139654620758136) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184537) (lf 1761367) (lf 8523849851)) (node (lf 6509830173) (lf 9298023808194401632412) (lf 68725987057741) (lf 3195173))) (node (node (node (lf 40134925950981) (lf 85771570872336) (lf 40134925950981) (lf 40134925950981)) (lf 163831125229612) (lf 14027399365) (lf 61029808365639)) (node (node (lf 10403111059) (lf 1753174) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 101553901350691461298487368) (lf 140203773255855)) (node (lf 12416458905) (lf 12819341499) (lf 15101255881) (lf 68726792364093)) (node (lf 53330676293649) (lf 35738356260897) (lf 123709890928797) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (lf 11611218085) (lf 1459212463857246212) (lf 8523620447)) (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 6241755149) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 131954818023496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102266662445202) (lf 8855446076609906933904) (lf 132507124760752)) (node (lf 51131384569877) (lf 35738221912093) (lf 1117015867253129368) (lf 1148555360443547838))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 56630687948871) (lf 1843297)) (node (node (lf 113261375774854) (lf 136349911810076) (lf 113261375774854) (lf 113261375774854)) (lf 16040468655) (lf 7449731143) (lf 139104396091565)) (node (node (lf 7822230220957885309074) (lf 139652339056726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 846777897163571348) (lf 1744981) (lf 1859763)) (node (lf 6375858209) (lf 106115557138605) (lf 16846119067) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (lf 101716705222821) (lf 57729259987013) (lf 23757373539)) (node (node (lf 7674638256168252850316) (lf 109963242962996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 53331750412361) (lf 13503521126143398363182)) (node (lf 18143619768341) (lf 1116998273120665752) (lf 47834259308566) (lf 8523833403)) (node (lf 4362346513) (lf 4362592303) (lf 51132995575837) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 109960827043856) (lf 40134926082057) (lf 40134926082057)) (lf 12483674284) (lf 647245) (lf 495453140528414758)) (node (node (lf 1220629) (lf 2031736) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 123709085573321) (lf 1144045712428351662)) (node (lf 3959660571) (lf 12819325107) (lf 14430052505) (lf 563017030879117372)) (node (lf 123705863938201) (lf 35738289143840) (lf 139103053717709) (lf 3309875)))) (node (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 14295867589) (lf 69825364418639)) (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 14027432077) (lf 66527500509225)) (node (node (lf 99516339626131) (lf 117661971955796) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 6107603027) (lf 1007667)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 6241869907) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3342685) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 12027736550504854511622) (lf 53332555735073)) (node (node (lf 44533509398543) (lf 1376296) (lf 44533509398543) (lf 44533509398543)) (lf 12819226767) (lf 4058707078566841466894) (lf 15906480301)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 106115288703145) (lf 50583239802900) (lf 16712130791)) (node (lf 6375858199) (lf 139101174472877) (lf 68725987057755) (lf 3178773))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 22541129293831) (lf 22541129293831)) (lf 828759099802173604) (lf 44535120437257) (lf 15906414757)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 53331750395977) (lf 132507192058063)) (node (lf 17593863946260) (lf 4094124059) (lf 14967038151) (lf 16980599003)) (node (lf 35736342732825) (lf 8523341871) (lf 105181121531399715726917660) (lf 3309863))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 1695949) (lf 131407143297191)) (node (node (lf 46731190509587) (lf 116561118134336) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833297) (lf 132505178579145) (lf 62129856716849)) (node (lf 102814874558611) (lf 16845856923) (lf 15101239449) (lf 139105000063164)) (node (lf 106113677861009) (lf 106115691421881) (lf 8265136760400524181660) (lf 3309885))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (lf 1351717) (lf 869299194305052832) (lf 69825498701915)) (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 3984766962290204639244) (lf 5436448837) (lf 1108016365720617126)) (node (node (lf 29138736029701) (lf 136352327729216) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 132506252353737) (lf 508966138500743216)) (node (lf 1286173) (lf 68723839311931) (lf 15101141145) (lf 69827176546398))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 1630279) (lf 140202833862875)) (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 15906480269) (lf 1639378441600868428)) (node (node (lf 99516071190661) (lf 138552693194836) (lf 99516071190661) (lf 99516071190661)) (lf 270245118056103956) (lf 14430150867) (lf 2056439)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 4501428942933745877018) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (lf 468400752277372964) (lf 118211393151111) (lf 53332488618016)) (node (node (lf 44533509529617) (lf 126455112319016) (lf 44533509529617) (lf 44533509529617)) (lf 35737416622121) (lf 14966972615) (lf 62129856897103)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 136901614280857) (lf 14295802005) (lf 2039929)) (node (lf 2214830105) (lf 139100905906333) (lf 53332555767885) (lf 3244321))) (node (node (node (lf 40133315338245) (lf 3309947) (lf 40133315338245) (lf 40133315338245)) (lf 385069) (lf 114912455614661) (lf 15839297700)) (node (node (lf 3025491222364862709779) (lf 1572928) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494649641645491191824) (lf 53331750363153) (lf 140203773452495)) (node (lf 10805780629) (lf 3959840795) (lf 14430150857) (lf 1144052860663316666)) (node (lf 35736342700049) (lf 139650796044462) (lf 121510733455517) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 1315075283132653572) (lf 46734412161093) (lf 6510338135)) (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 7315497029) (lf 62129454243881)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 8855446076609906966728) (lf 132507124990128)) (node (lf 51129505521685) (lf 35738221977645) (lf 1008923978503880856) (lf 140203773386943))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (lf 1324114368627269638) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 96216999387271) (lf 123155772080156) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 6376005711) (lf 16175177933)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 14430134419) (lf 2056419)) (node (lf 2214780943) (lf 103916399665309) (lf 14967070931) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (lf 101716168335525) (lf 1035941177416278150) (lf 15101206689)) (node (node (lf 2951695242168969035784) (lf 139649252048936) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62126769446959) (lf 16040714383) (lf 62129856700463)) (node (node (lf 83573018345606) (lf 139654889193596) (lf 83573018345606) (lf 83573018345606)) (lf 136901614182553) (lf 52232641372183) (lf 8389615707)) (node (lf 2214797329) (lf 1564735) (lf 53332555702301) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 98965710602256) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 13490495625) (lf 56631493189671)) (node (node (lf 12013756563) (lf 1835104) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 101553310987325458780586000) (lf 1144046262788341966)) (node (lf 12416393353) (lf 12685107379) (lf 16711950551) (lf 68727664902236)) (node (lf 87046201075363972785569808) (lf 35738221944865) (lf 139103322218701) (lf 3211569)))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 13758963909) (lf 69825364451415)) (node (node (lf 7379454317793297612932) (lf 126454038577176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218125) (lf 14027432133) (lf 66528037642313)) (node (node (lf 83418980840616371454885892) (lf 136352864600136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482805) (lf 8855446076609772716176) (lf 132506990543024)) (node (lf 2213753419977885646860) (lf 68723839311917) (lf 1117015867118911640) (lf 1148555359906676926))) (node (node (node (lf 1543577607) (lf 3244381) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 56630687883271) (lf 53332690051153)) (node (node (lf 9346855575561) (lf 138548935098396) (lf 9346855575561) (lf 9346855575561)) (lf 12819226791) (lf 5302181903) (lf 132507057627309)) (node (node (lf 7822230218758660702340) (lf 126458870415456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 828761849185206420) (lf 51132995624981) (lf 1728691)) (node (lf 1812127759) (lf 106115557138589) (lf 9224371956933029675162) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 40136939708425) (lf 1892579)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 62127843434569) (lf 13503584177088541343790)) (node (lf 13745439023113) (lf 1531963) (lf 51682885550102) (lf 8255135803)) (node (lf 6509830161) (lf 69823350956079) (lf 68725718556701) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 116557896908816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 745549) (lf 468430992672604198)) (node (node (lf 15944596496403) (lf 2064508) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833321) (lf 132505178595529) (lf 1974385)) (node (lf 6107144219) (lf 12819325083) (lf 16711868569) (lf 68726725247036)) (node (lf 106113677893777) (lf 292768064666468384) (lf 121510330736797) (lf 3178813)))) (node (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 117111747289221) (lf 6376054863)) (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 14832738501) (lf 1941613)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 5704933395) (lf 811091)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 8255152219) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 18143082815497) (lf 105564391079976) (lf 18143082815497) (lf 18143082815497)) (lf 16040583343) (lf 14027448519) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703129) (lf 46734747664404) (lf 16712130775)) (node (lf 279240770828025870) (lf 139101174472861) (lf 53332555816989) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 22541666164743) (lf 22541666164743)) (lf 792726454291169416) (lf 468418346611163204) (lf 15839543492)) (node (node (lf 3422724115) (lf 131953475846196) (lf 3422724115) (lf 3422724115)) (lf 62125695639569) (lf 62127843418185) (lf 132507192058031)) (node (lf 13745371906056) (lf 8254890043) (lf 16577650887) (lf 16980598971)) (node (lf 53328528777241) (lf 11732696719620923932718) (lf 105181121517887267174711324) (lf 3326247))) (node (node (node (lf 92918464454791) (lf 131951059927056) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 1794253) (lf 1108016365720846534)) (node (node (lf 46732801122323) (lf 117660629778496) (lf 46732801122323) (lf 46732801122323)) (lf 106114751733905) (lf 114912724066449) (lf 508967238281003088)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 16711852233) (lf 139104999932092)) (node (lf 123705863905425) (lf 106115557171361) (lf 9298167940976811344028) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (lf 29140078370853) (lf 869299194036617376) (lf 6510338139)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 6241787981) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 138551351017536) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 123709085524113) (lf 132507192107185)) (node (lf 33537051025429) (lf 33539064504349) (lf 16711950489) (lf 69827176546366))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 1171471) (lf 109961632350236) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 8707854109071898083468) (lf 1639371844329504812)) (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 32988905898004) (lf 14698586323) (lf 2023651)) (node (lf 2214813719) (lf 106115557187765) (lf 14967087323) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 468396903785332744) (lf 127007486173319) (lf 15101321437)) (node (node (lf 2951623176328392572936) (lf 131952670539816) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941189333009) (lf 16040714439) (lf 62129856897071)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 106115288604825) (lf 121510330671253) (lf 16712122552)) (node (lf 2214830097) (lf 7084401006900703232156) (lf 68725987057749) (lf 3326241))) (node (node (node (lf 22541666164741) (lf 3342715) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 13490512069) (lf 1892455)) (node (node (lf 10134659219) (lf 1638472) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 62127843385361) (lf 140203773452463)) (node (lf 12416393365) (lf 8254873627) (lf 16711868629) (lf 2072701)) (node (lf 53328528744465) (lf 1581121) (lf 139103053766813) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (lf 1315079681447600132) (lf 46734143692805) (lf 69825498701903)) (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 5167947789) (lf 66527500755017)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 8265082710607389065360) (lf 1085498367919390896)) (node (lf 51131384602653) (lf 35738221977629) (lf 1117015867253227672) (lf 1148555360443678942))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 47833655336967) (lf 140202699579599)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 7449747535) (lf 16175177901)) (node (node (lf 117110136283269) (lf 136353804124246) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 14698569875) (lf 2056403)) (node (lf 4228128791) (lf 139100906021045) (lf 14967070875) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 1646665) (lf 1013431976714698912)) (node (node (lf 6493974569610265067656) (lf 1474612) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 8781650092566125265038) (lf 69826438291535)) (node (lf 117657878806662) (lf 864792845361676440) (lf 51682885648454) (lf 8389615675)) (node (lf 4362346521) (lf 4362592315) (lf 68725987057693) (lf 3260709))) (node (node (node (lf 40133852274697) (lf 1179664) (lf 40133852274697) (lf 40133852274697)) (lf 1532077) (lf 14027399305) (lf 61029808136231)) (node (node (lf 14161240211) (lf 1884262) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 101553901283135817486237712) (lf 1080995317645164718)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 15101255833) (lf 68727664902204)) (node (lf 88521223381137) (lf 292768064666468384) (lf 123709890863261) (lf 3244337)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (lf 12148088997) (lf 14295834821) (lf 6376087639)) (node (node (lf 9887797121271134789636) (lf 131951596797976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488437388) (lf 14832771277) (lf 66528037642281)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 1728595) (lf 1007715)) (node (lf 3394471143134332141580) (lf 68723839311901) (lf 1794139) (lf 1148553160883421374))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (lf 95668787273862) (lf 12027664488512367419398) (lf 53332690051105)) (node (node (lf 26939175854089) (lf 139648446742556) (lf 26939175854089) (lf 26939175854089)) (lf 11745419407) (lf 7449862223) (lf 16980484301)) (node (node (lf 7822230220957885309060) (lf 131956428636256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846776247694688404) (lf 51132995510293) (lf 1126035161941164210)) (node (lf 4228079639) (lf 139101174472885) (lf 1810525) (lf 3293455))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 57729796874311) (lf 15906660549)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 62128917192783) (lf 13503584176538181550126)) (node (lf 18143619751945) (lf 4228358203) (lf 14967038163) (lf 13946306041455445753914)) (node (lf 6510092321) (lf 8523358271) (lf 68725718491165) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 117657408552976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 745551) (lf 495453140528185382)) (node (node (lf 29138736029715) (lf 2080894) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 132506252353743) (lf 62129856946257)) (node (lf 6107389979) (lf 16845889723) (lf 15101239497) (lf 139104127525053)) (node (lf 123705863938193) (lf 35738289045536) (lf 139103053717661) (lf 3244349)))) (node (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 13758931077) (lf 8523604055)) (node (node (lf 112710479093893) (lf 92369446043676) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 15906480325) (lf 68727060930637)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 32988906012708) (lf 6107619411) (lf 811059)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 6241869851) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 127008023060679) (lf 436900847076114464)) (node (node (lf 26940249612297) (lf 109962437656616) (lf 26940249612297) (lf 26940249612297)) (lf 16040452239) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 1677910023) (lf 131956831289446) (lf 1677910023) (lf 1677910023)) (lf 136902151184565) (lf 50583239688212) (lf 17114783975)) (node (lf 423372451980984334) (lf 103915996946589) (lf 68725718605909) (lf 3326229))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (lf 828755251310133384) (lf 468414498119122952) (lf 15839543460)) (node (node (lf 1812127763) (lf 136351522422836) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 62128917192781) (lf 140203907735759)) (node (lf 17593863946248) (lf 4228341811) (lf 14430036119) (lf 17114816731)) (node (lf 35736342732817) (lf 140200686117051) (lf 139103322218715) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 1794255) (lf 1108016365720846502)) (node (node (lf 15944596496389) (lf 123158187999296) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 132506252353741) (lf 508967238281003056)) (node (lf 120409073885339) (lf 1548349) (lf 14295834777) (lf 1139548160517701820)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 9298167940976408625308) (lf 3244351))))) (node (node (node (node (node (lf 141838207991812) (lf 3260741) (lf 141838207991812) (lf 141838207991812)) (lf 29139809902597) (lf 869298094524989600) (lf 53332690001999)) (node (node (lf 110512261111941) (lf 1245208) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 7315529805) (lf 66528037642343)) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 132505178546321) (lf 132507191877809)) (node (lf 51129237069845) (lf 68723570860085) (lf 16711753881) (lf 69827176415294))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 3154255887) (lf 116558702215196) (lf 3154255887) (lf 3154255887)) (lf 7449600047) (lf 1695823) (lf 1639378441399271468)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (lf 101716973740197) (lf 14295916691) (lf 2023635)) (node (lf 4228128795) (lf 106115557187741) (lf 14832853203) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (lf 468400752277372936) (lf 127008023044231) (lf 15101321425)) (node (node (lf 2951695233922430500872) (lf 136350717116456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688745) (lf 13893165199) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184553) (lf 990909030104334484) (lf 2056315)) (node (lf 4362346525) (lf 9298023808194401697964) (lf 53332555767837) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 83572547584016) (lf 40133852209157) (lf 40133852209157)) (lf 483375) (lf 14027399367) (lf 61029942616135)) (node (node (lf 10403094675) (lf 1736788) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 62128917192721) (lf 131407143362735)) (node (lf 10805780617) (lf 4501284810151336230938) (lf 14430150809) (lf 68727731888189)) (node (lf 53330676293657) (lf 35738356260913) (lf 139103322218709) (lf 3326251)))) (node (node (node (node (lf 9798992004) (lf 3211591) (lf 9798992004) (lf 9798992004)) (lf 99517413531813) (lf 1459208065542299652) (lf 6510338127)) (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 7315628109) (lf 66527500754985)) (node (node (lf 83417800140907063963435012) (lf 126457259802696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 8855378520966094717072) (lf 1085498367919390896)) (node (lf 51129237020685) (lf 68723839311925) (lf 1117010369560772760) (lf 1148555360443678910))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 56629748359175) (lf 1008928926708973774)) (node (node (lf 113811198713999) (lf 131951865233436) (lf 113811198713999) (lf 113811198713999)) (lf 11879702671) (lf 6375989319) (lf 139104396091597)) (node (node (lf 7822122132367603810436) (lf 138552827412566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163571364) (lf 981902380739747986) (lf 2056371)) (node (lf 6375612439) (lf 139100906021021) (lf 14698569883) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 101716168335497) (lf 44535120453701) (lf 1859683)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 1712209) (lf 69826438291503)) (node (lf 1253401) (lf 1116994424494424216) (lf 51682885648406) (lf 8523833435)) (node (lf 6509830169) (lf 69823350956091) (lf 68725718556749) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 105562780467216) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 936859236700815496) (lf 495453140528414790)) (node (node (lf 7748434236364146507923) (lf 1966192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 1144046262788145326)) (node (lf 1946378259) (lf 16845873339) (lf 16711868617) (lf 68727664771132)) (node (lf 106113677893785) (lf 35738289143856) (lf 139103322218653) (lf 3227955)))) (node (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (lf 11342749829) (lf 13490495621) (lf 8523604059)) (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 15906513101) (lf 62129453998121)) (node (node (lf 99516071190675) (lf 139651399532616) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 5839167571) (lf 1007699)) (node (lf 103914386137229) (lf 33538661785629) (lf 6376104027) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3293533) (lf 4764803079) (lf 4764803079)) (lf 126455515504774) (lf 12027736546106405347334) (lf 53332689952801)) (node (node (lf 44531361898505) (lf 98967321215016) (lf 44531361898505) (lf 44531361898505)) (lf 16040452263) (lf 7449731087) (lf 16980484269)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 50583239802948) (lf 17114800375)) (node (lf 4228046863) (lf 106115557073053) (lf 53332555817045) (lf 3326223))) (node (node (node (lf 13745036271623) (lf 3309935) (lf 13745036271623) (lf 13745036271623)) (lf 6789194545579406164104) (lf 44535120453641) (lf 15906660517)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 53331750412305) (lf 140203907735783)) (node (lf 144128933447761928) (lf 4094124083) (lf 14430134471) (lf 17114833147)) (node (lf 18143888220177) (lf 8523341883) (lf 105180088500219139439820828) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 123154966773776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 181425459019852) (lf 127008828350631)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 132505178595473) (lf 62129856946225)) (node (lf 10404369013426366930962) (lf 12550824091) (lf 16711950549) (lf 139105000063196)) (node (lf 123708011454621) (lf 35738154827808) (lf 139103053652125) (lf 3277117)))) (node (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 810742502202318980) (lf 14295801989) (lf 8523604047)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 13758931085) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 131955623329876) (lf 99516339658901) (lf 99516339658901)) (lf 32988906012692) (lf 5839151123) (lf 679987)) (node (lf 8117414157133615939724) (lf 95507501207548606221221916) (lf 6376087635) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 127007083520135) (lf 53332622934048)) (node (node (lf 44532435656713) (lf 117659019165736) (lf 44532435656713) (lf 44532435656713)) (lf 8781505959783715618958) (lf 16040730831) (lf 1957999)) (node (node (lf 5838675991) (lf 138553901154406) (lf 5838675991) (lf 5838675991)) (lf 101716973658265) (lf 117112149942421) (lf 17114783959)) (node (lf 423372451980951566) (lf 139100905971885) (lf 51133398294557) (lf 3244315))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 828759099802173576) (lf 468418346611163144) (lf 15168209060)) (node (node (lf 3422740499) (lf 138550545711156) (lf 3422740499) (lf 3422740499)) (lf 91880723694654925561987088) (lf 53331750395921) (lf 140203907735727)) (node (lf 17593863929864) (lf 4228341787) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 53328528777233) (lf 140200686117039) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 139647641436176) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 14631420108) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 123709085556881) (lf 4169459615997977296944)) (node (lf 102265051635858) (lf 35738222026805) (lf 16711852185) (lf 139104060407996)) (node (lf 123708011454609) (lf 869299194305118384) (lf 1826911) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15324a6c42b0a99 0x23ba4a7c4310c0e 0x1e1a4a8c8ed0d0e 0x145c2a749538e92) (w 0x1dac38b853692ab 0xf741ef827092af 0x256e38b878692b3 0xc7a4aec60b0aa5)) (q (w 0xcec198495f820e 0x19f24b1c3b312c3 0x1e124b2c7290e62 0x85419a49678d82) (w 0x1e3229fc7330a7e 0x1dda4b4c7270e5a 0x25b63ac896b8d52 0x66c0d1836d0301))) (q (q (w 0x25c638f854e92df 0x14e24b9c7570eed 0x48c00749758a2e 0x1d243b74977822e) (w 0x25ee07f831e92f3 0x8da4aec13f12b9 0xd2c45d497d8566 0x1aa446f497f9206)) (q (w 0x1c8c3bb498191b6 0xcfc19d88ba9307 0x15fc2c38908930b 0x244c2be8920930f) (w 0x15ec4464987930e 0x26264c388971116 0x262e2c385851219 0x262c49b85831225)))) (q (q (q (w 0x222c2c08890926f 0x1dea49bc937112e 0xd244bf498b8eae 0x263e3548972931b) (w 0x232646288cb1192 0x231a4c8c85f1031 0x231e4bf898d068a 0x262a425c8551095)) (q (w 0x1a1c380497f876a 0x23dc2be88f8931b 0x26561a288b89327 0x2666443899791c6) (w 0x220c4448347112d 0x1c5c3c148c7918e 0x22224cec54d1337 0x267e4c288830672))) (q (q (w 0x268647b858311f9 0x268e48b85831275 0x239a4d2c7570ef1 0x26a647289a78afa) (w 0x26ae44f8125114d 0x9c24d6c7290661 0xd1444e49af85de 0x160c45549b19146)) (q (w 0x49447349b3914a 0x1aa43bf49b5919a 0x26e63978778936f 0x26144678345116d) (w 0x23840928924930b 0x1f9441d881e9377 0x9c24dec26908ee 0xc3419849bf8dbe))))) (q (q (q (q (w 0x26724e1c11b1383 0x1c2a25bc4b3096e 0xed43bd499d8dbe 0x9a43d487e6938b) (w 0x271e4ac83fe8fcf 0x9c24e4c3c10ef5 0x48446949cb8eb6 0x11fa4d5c9ab023e)) (q (w 0x22e22f1c5e30be6 0x9c24e6c8cd067e 0x1abc3bf49cf850a 0x161c49649d18bee) (w 0x15cc48549d38ae2 0x1d124e9c9d31226 0xd043a249d58e6e 0x235c0fe88ce93af))) (q (q (w 0x276e17e826093b3 0x27760f881ef11f9 0x1e1a4efc5170a75 0x1aa438449e18e9e) (w 0x27963ac85b293c7 0x11fa4f3c6a90e15 0x1c7c29d49e98bca 0x1f963f2826893d7)) (q (w 0x27224f6c23104bd 0x5ec2d949ef8bde 0x51c007417b8a5a 0x184432049f18292) (w 0x27d617e825e93e7 0x27de0f783bb080d 0x27e6220843b1215 0xcf411a826f0621)))) (q (q (q (w 0xe6c3b749fb868e 0x106423f49fd8b9a 0x28060e083f693ff 0x280e24984970cb5) (w 0xd0c4664a058a16 0x197a504c887140f 0x1d8439a4a0b882a 0x283638f831e8ec3)) (q (w 0x2142507c1d50c7d 0x264636884771322 0x754508c3d507e9 0x28563ab878c9427) (w 0x1e7a50bc06f10cd 0x1c3f08a1990b6 0x2876204865a9437 0x104250fc2390469))) (q (q (w 0x11dc40b879b1006 0x197c14786bc9443 0xefc1384a238cb6 0x286440d4a25875a) (w 0x1db250cc477000e 0x18242a64a2786fa 0x28ae35a865a9453 0x1cd2516c6b50cb9)) (q (w 0xcba517c30f0eb6 0xf0c1384a318436 0x17dc4f443c3875e 0x28ce15a80b093d3) (w 0x14f23d3c7a90f4d 0x14411a47a981e2 0x28de0ea83f4946b 0x103a51cca1d0a6d)))))) (q (q (q (q (q (w 0x205c51dc79b1006 0xc9c1a64a3d88ee 0x270608c89c0947f 0x29061e587470f0d) (w 0x1daa521c5170a99 0x1c6c29d4a458e92 0x29263ac8734948f 0x292e2e3810b0a71)) (q (w 0x1d6c23f86bb04e1 0xf0c3bf877b0eb2 0x1ad423f46bb93d2 0x293e0f3863e949b) (w 0x2946083871f0641 0x171432f82030a72 0xdf42014a53820e 0xcf452188d494ab))) (q (q (w 0x293c52188fa91ab 0x162c2328a5311aa 0x108c2ff87450ab2 0x221c33b86310e72) (w 0x1dba46ac5c50a62 0x13843214a53871e 0x233452988e294af 0x1acc23f4a598b8a)) (q (w 0x296e388870b0976 0x8d41a0834714b1 0x1e543a382b30e8a 0x14439c88d50f1a) (w 0xa2438448d58cf2 0xd1c1f04a598e22 0x1e543af82b3046a 0x15ec22484c30f1a)))) (q (q (q (w 0x297602889190e8a 0x1e3252fc5590f29 0xd1c1f083750ab2 0x1d1452f82b3046a) (w 0xfc252ec05114ba 0x298e4668a61871e 0x1e3c261875d0c5d 0x16ac3174a658f2a)) (q (w 0xdc43c687350986 0x8d41a383e106ea 0x15243a28a650566 0x144318873914ba) (w 0x247a2d5c6770cf2 0x119e2bd84670e22 0x2976155824d0469 0x9c22d5c8d50b55))) (q (q (w 0xe3c1fb48d58ebe 0x299e34b845e94cb 0x108c534c4e100e2 0x29b62bd88e494d7) (w 0x29ae45c8a6b11ce 0x112425d871111dd 0x29ae535846788ce 0x29be02882350556)) (q (w 0x572538c69f0ed9 0x29ba539c1cf027e 0x1a5c1234a758cf2 0x190253cc2d914ef) (w 0x79c4728a7b89c2 0x239a53fc60914fb 0x238c53f8a818af6 0xd1c126846711ea))))) (q (q (q (q (w 0x19e402888e914ea 0x29fe2b288e694eb 0x29d62d5888714ea 0x1902541c13702b9) (w 0x1ce43a24a8589ce 0x227a53aca75150f 0x133c3214a898202 0x2a3634d876a9517)) (q (w 0x23d43a48a8f8cba 0x171433b87450496 0x1e7c0034a918e72 0x80c547479f8f42) (w 0x2a4e2d588f48f43 0x171454ac71f0a71 0x2a661018662952f 0x1e841904a9b8d36))) (q (q (w 0x17143a48677152e 0x29d444381071526 0x2a4e54a83208f43 0x2a5e15982ab0805) (w 0x3c3b185b101dd 0xc9c195821d0e6a 0x8d44668a9d84de 0x1a6c32e87450eca)) (q (w 0x255a54fc7490ed6 0x197432f869b0812 0x238411a8a9d1543 0x2a762e28765153e) (w 0x2a7254fc6110c7d 0x14c42c585570aba 0x2a443d0844d0c62 0x14433b85ab14ea)))) (q (q (q (w 0x157639c87450e72 0x5723d0c37d0edd 0x2a3432d4a9180d6 0x14c4318858b08ca) (w 0x239254ec7490b8a 0x157447a8a9d087a 0x157633b85ab14ea 0x87a2d5c4930841)) (q (w 0x1f9c42c4a75805a 0x2a8e1a088cc953b 0x1a92552c48b0ed5 0x11dc40b879b108a) (w 0x2aa608388cc954f 0x9c2555c30d001d 0xf2c3c24aad845e 0x299e2708a66955f))) (q (q (w 0x2aaa50dca1b04d1 0x1082555c331043a 0x138c3214ab1893a 0x2ad60838a929567) (w 0xe3c0838719063d 0x102429e4ab794a6 0x1cd255dc65f1573 0x138422d4abd861e)) (q (w 0x1f863f08268957f 0x2b0629c87170ed5 0x11da561c07108b9 0xe94138481b9036) (w 0xef41d58270958b 0x2b26271887e958f 0x14dc565c7170edd 0x2b3e0388a78959b))))))) (q (q (q (q (q (q (w 0x9c4568c6b90cb9 0x1d743af824b08fe 0x1564159878d046a 0x2b4e028874514be) (w 0xca456ac28b043d 0xb4210849b0efe 0x92c51f4ad78cb6 0x92c2988ad6947f)) (q (w 0x87c00589fa95af 0x1d6439a8327147e 0x2b5c14786b508fe 0x155c3a2824b00a2) (w 0x110421e86770e72 0x155e4f58320864f 0x1d124fdc1070641 0x41c5444a3f868e))) (q (q (w 0x3ae07583109513 0x21c256bc0990529 0x2aea56cc4e109ce 0x1aec54488a10b8e) (w 0x19dc39c822f13ae 0xc9e19388870882 0x27ca35dc0970345 0x29a445c4abb839e)) (q (w 0x2b6e19388870846 0x239256ec6b70cb9 0x228a56dc43d15b6 0x23ba56fc1e703b6) (w 0x8d4155867913ce 0xc9e1938adb00a2 0x14da56dc7190f0d 0x1e640034ae18b86)))) (q (q (q (w 0x73c0af479b8f36 0x157419388f295c7 0x1c51d8798864f 0x28ee211895c8f33) (w 0x290a572c5c70c7d 0x171431f4ae78c12 0xc9c51d88e895d3 0x1d5c3c74327910e)) (q (w 0x2bae2e388a09477 0x704576c13f02b1 0x23e42b28a6e95df 0x24642bd844895e3) (w 0x22fc567892a95e7 0x12ec22089f90e22 0x27e453f8af293f3 0xc9c33c80510442))) (q (q (w 0x152453749f9910e 0xaac1178af113f2 0x27e619388870cf2 0xa9c36883cf1539) (w 0x57a537c7830f0e 0x27e411a4acf80ce 0x152423349f980a2 0x182453e88e288cf)) (q (w 0x11242618a1511ea 0x9342338a810a92 0x221c33c805113f2 0x119e39c8745064e) (w 0x23a24fcc32711cd 0x119e23389f90aca 0x2974473856514d5 0x1ce43a28467147e))))) (q (q (q (q (w 0xc9c443867900a2 0x119e1ea83f0864f 0x24c24fcca7b11dd 0x178423f4a6b8c16) (w 0x2bc610e800e94fb 0x57a579c41f0cbd 0x2640684af58206 0x2be6305864095ef)) (q (w 0xc7c57dc7190edd 0x2bfe17c80d095fb 0xc9e193855d11e5 0x157608585c712e9) (w 0x23ec43a806f14f1 0x21d645f89d31256 0x142a45fca750cb5 0x274e06980cd0932))) (q (q (w 0x18fa53cc10b063d 0x2a743684b018392 0x2c162c384489607 0x2c1e1bc83770e69) (w 0x1db2584c3d50f0d 0xfc2585c69f0732 0x2c3e1ea8b0d83aa 0x182c5074b11871e)) (q (w 0xdb61b683c69627 0x1d12562c3b11589 0x1ce458ac2350696 0x1e0a58bc32700a2) (w 0x15fc4734b198d92 0x1e542618b049637 0x2b9c43a4b0594be 0xd240b4816b01a6)))) (q (q (q (w 0x1c443a285730e86 0x15cc2c384490976 0xad411084230e72 0xaac11780511636) (w 0x23d433c8327162e 0xc9c58b82b3160a 0x5a633c80510e72 0x2c520b5c5851275)) (q (w 0x1440b58b050566 0xad62c088ea82d7 0x297c3ca84c30892 0xc9e02882350566) (w 0x34c2da8a5310d5 0x298c0e081e30c9a 0x1e541e588e3110e 0x112426184bb098e))) (q (q (w 0x1d5c47988eb0b02 0x1122263c0510e8e 0x131c3c684c30b02 0xc9c4eb8347049e) (w 0x19e439c816914ba 0x93e0b488eb00a2 0x1ce4127844115a5 0x1ce43a286790cee)) (q (w 0x19e40b4816b11ea 0x1c5c29d416b8e72 0xc9e0e6815c849f 0x131e1ca81d907ed) (w 0x25d233bc61d1611 0x125c38548758ba6 0x1c453b4a538e22 0x110421d858a94bf)))))) (q (q (q (q (q (w 0x10ac30e855294c7 0x2b4e38d866e94ef 0xba45624b058aa2 0x2282584c4050802) (w 0x40443a4b158202 0x101c17a8958962f 0x1cc43304b1b8802 0x1cbc142832e963b)) (q (w 0x14e258fc2890ef2 0x1b043c14b218ba6 0x5c40b989bc9647 0x2c96329868082e7) (w 0x2640d14b278e72 0x2cae37282709653 0x2cb62038285066d 0x2cbe038806b10e1))) (q (q (w 0x2cc61d383b704e1 0x1bba599c1f7080d 0x1b3c4de4b35898a 0x1c6c3394b378d9a) (w 0x2cee17584049673 0x1e0a59ec7150cdd 0x108c3424b3f8e92 0x2d0e08f83369683)) (q (w 0xcc25a2c2ab0809 0x16d4078877b0e5e 0x154a5a3c5370a76 0x174c4bc4b498856) (w 0x2d3628187109697 0x2d3e00f8021066d 0x2d4634c868f121d 0x1de25a9c69b0cc1)))) (q (q (q (w 0x1b0448e4b558d52 0x18744a94b57923e 0x24ac215891096b3 0x273e15689ce96b7) (w 0x273a5aec0470d01 0x101c19883370616 0x2d863608b3e96bf 0x1cf4342872b0f1d)) (q (w 0x2d96398832e96c7 0x11825b3c73d0d01 0x1cc41994b6989ca 0x2db6158878e96d7) (w 0x1a023d3c7a7000d 0x11825b7c6530e82 0x2d6447a4b7180de 0x2dd61e5895916e7))) (q (q (w 0xf225bbc42b0ce9 0x108c2a64b7984de 0x1aac387405380a6 0x2df636086fc96f7) (w 0x68a5bfc6bf0f2d 0x1d1c3be4b81804a 0x1d2433b4b838d36 0x2e1e46a878e970b)) (q (w 0x4be0068009025d 0x2e261dc83a904e1 0x19ea5c5c10b1641 0x1d243c24b8d8ca6) (w 0x23cc1ca88a0971f 0x1e4436f88d49723 0x1a7451e4b938f2a 0x1a6434a8910972b))))) (q (q (q (q (w 0xec417b8406972f 0x2e6e39586609733 0x2d7c2004b9d8eee 0x1c8c3ca4b5f876a) (w 0x12c51947938f26 0x3ae1bb80ea8097 0x27b21bbc11f12c5 0x4fc53b479580fe)) (q (w 0x27b61df8b1e92c7 0x2c0225bc619096d 0x1e940034a338b9a 0x1e763ce80068f4b) (w 0x9a2003c7a3000d 0x1f7c13447a38fba 0x9a63f182688fbb 0xc223efc7ef0611))) (q (q (w 0x205c23b43098fe2 0x1fbe40c84768fc7 0x11da3f8c81d08ed 0x208423b4817903e) (w 0x1486416852088ef 0x194240cc83f0ca1 0x2104328481d9086 0x194641e8650903f)) (q (w 0x1d52410c8610ea9 0x218c3aa482d90ca 0x1f4e42e87d28eab 0x1e8a406c85d1019) (w 0x21743f147a390ba 0x194642e86508fc7 0x20c23e4c85f0f91 0x217c423483190be)))) (q (q (q (w 0x1e7642f879c907b 0x1fba3eec85f0fb9 0x216c3e547ef90be 0x1f5e42d87d68f97) (w 0x2042402c85b1009 0x216c3ef481190b6 0x206642d88188fbf 0x201a3e6c8550f99)) (q (w 0x2154003480790aa 0x9a642a8268800f 0x1ed23f8c8550fe1 0x20ec40447b59076) (w 0x204e41d88129013 0x20da414c83b1051 0x20ec3d248379076 0x205e41d88168f4b))) (q (q (w 0x1f423dbc8010f6d 0x20043e047d19002 0x1f6e40087da8f83 0x1ef23d7c8010f5d) (w 0x20043fd47bd9002 0x1f1640087c48ff7 0x11fa400c71d0641 0x18a423f483b8dba)) (q (w 0xe341c788b2907f 0xc1c1828a1a9083 0xc9418f82071087 0x21561c683f6908f) (w 0x1c4c3ad82f30789 0x216e354877f0eee 0x197418586ad0791 0x8545b583370666)))))))) (q (q (q (q (q (q (q (w 0x1aac27e870890bb 0x20fe311883e90bf 0xcca430c2910ef5 0x14ea431c215061a) (w 0xe3423348658216 0x2c0636b870a94ef 0x28543c882bb07c1 0x10b43cf4b1f8eae)) (q (w 0x153c2a9851f173f 0x186c30a88169743 0x2e961ea88f49747 0x23525d3c2dd07e9) (w 0x1e3c33e86ad045e 0x194c39e86d71602 0x2eae1ef84049753 0x295a5d6c4090a8d))) (q (q (w 0xae40664baf83ce 0x146450c4bb1855a 0x13842304bb38a36 0x171c080853c976b) (w 0x2ee62ff855e976f 0x272a4f5c9eb063d 0x272e3bf877b0512 0x2eee11282271435)) (q (w 0x9c25dec7570f21 0xff25dfc2f505d2 0x10f42af4bc18796 0x278630189e09787) (w 0x2f1626a84dd08ed 0x18fa5e3c0fd02bd 0x17fc3c64bc98c0a 0xb641fb4bcb8d7e)))) (q (q (q (w 0x2f3e5df886c979b 0x2f4643681f31141 0x2f4e40b884d0d4d 0x18fa5eac5b70a6d) (w 0x2f662db8bd78c06 0x2f225edc73f1779 0x4e40ac4bdd8b6e 0x18ac23f4bdf81ee)) (q (w 0x2f8e3ad877a97c3 0xe8c5f2c2690fed 0x2f9e00387ba8747 0x1dea5ebc5bb17ad) (w 0x3cc3d24be98942 0x2e0e5c1878297d7 0x16d429c4bed8df6 0x2fc626e864297df))) (q (q (w 0x5725f9c3d70f0d 0x5725fac05b027a 0x1b0437d4bf780e2 0x2fee2e2864297f3) (w 0x2ff63d187f3073d 0x2ffe3b9876b06b6 0x1dba600c3cb0805 0x30161c48c038e9a)) (q (w 0x1e12603c73f0f2d 0x1e22604c29b053e 0x1fa2605c29b053e 0x303e1718c0d8f46) (w 0x13b4608c7e31045 0x305613b87729827 0x44a60bc3831805 0xf4339411397ce))))) (q (q (q (q (w 0x194082815e97cf 0x12bc25a866e9833 0xed41d988b29837 0x2f9e01d8be6983b) (w 0x1c4260fc79f0fd9 0x5dc0de4c218dae 0x3096268881a9847 0x20d407b80f30bb5)) (q (w 0x309e40d87f10f3e 0x30a619a872f0ef5 0x30ae1e787510f0d 0x19ea616c6d70f25) (w 0x30c636b8c2f887a 0x64a619c5230a8d 0xdf41f84c358702 0x30e6038845e986f))) (q (q (w 0x183432084ad0f05 0x30f61e783f09877 0xfc261fc0d90225 0x308a620c383079a) (w 0x138c2304c23853a 0x311600c82449887 0x151a60ac2791829 0x21b2623c5230256)) (q (w 0x1b42624c8ef0602 0xf441fa4c4b90a6 0x313e3a88784989b 0x255a628c6dd1429) (w 0x2a9a629c483090e 0xe0c61e4c558502 0xb0c16687e4987b 0x31661be897898af)))) (q (q (q (w 0x157a62dc72b0f2d 0x30ac4de4c5d8a46 0x318628c853698bf 0x2e4a631c75b0ef9) (w 0x25645c34c6592b2 0x1b425c3c2f705d6 0x1b5c5294c6790ae 0x1e0a634c6d7170e)) (q (w 0x340584c6b8d7e 0x31be3ad877898db 0x9c451286b10ef1 0x2f7c60c879e98e3) (w 0x180c40b4bf597ea 0x180c40d4c738c1a 0x14645ea4c758c1a 0x31de0dc815c97ab))) (q (q (w 0x18fa63cc4df0c85 0xbac1384c7b8b9a 0x1cbc1994c7d85ee 0x3206407843898ff) (w 0x320e09b84230abd 0x8d2642c5c511e5 0x8d6340867b056e 0x2854643c2bb0dd9)) (q (w 0x2fa44d24c8997b6 0x322e04d81a297d3 0x25ca646c6df0f1d 0xcd2647c6af0be2) (w 0x169c39a4c918a8a 0x325625f86ee9927 0x572621c06d1885 0x1d1c3d04c9780ba)))))) (q (q (q (q (q (w 0x31361648c4c8f43 0x10d260dcc1b0c81 0x20244264c99807e 0x32763528c9b881e) (w 0x327e29c82810036 0x96a650c05504b5 0x12a43374ca3846e 0x306e60d8ca5895a)) (q (w 0x30c2653c60f0c81 0x1afc3384c318e7e 0x1dbc3a387150f2e 0x19ec0b5867c9953) (w 0x32ae39b878102d7 0x18ea656c38f0ed9 0x11ec2fd4caf89c2 0x138c32045fb8bfa))) (q (q (w 0x2b92658c1e50bfb 0xec45964cb383c2 0x1b5c5c34b2d92b2 0x1a6c3314cb58e7a) (w 0x2d760228b5c996f 0x28ca65cc6ab0e25 0x109440d4cbb8c22 0x32fe2048b52997b)) (q (w 0x330636184270cdd 0x1844661c6c10f11 0x1002663c3d5198b 0x332e5cc8cc992b2) (w 0x333645e868d1185 0x197a667cb6b0cbd 0x2ce44a64cd18e4a 0x1ab410d865c9673)))) (q (q (q (w 0x335634988c499a7 0x19f266bc6590a8d 0x2be20b4c67b02d2 0x194c32e4cd983aa) (w 0x3376329865a99b7 0x1c3a66fc119001d 0x17d44c54ce1899e 0x194c0b44ce38776)) (q (w 0x5043d34ce58e72 0x11dc5d08ce78276 0x12dc25c4ce99036 0x12e63638425096f) (w 0x260e35489830e89 0x2ef2675c7cb1035 0xec45184ced8e6e 0x33be0368b689463))) (q (q (w 0x1c4a678c5e70efd 0x49c66f4cf38a06 0x16e4300863e99bf 0x33de2e48a5699eb) (w 0x33e61c98c1507ed 0x33ee2cb859f0a71 0x101c2008373139d 0x33fe329873499fb)) (q (w 0x562680c1db0c85 0x1afc6724d0381fe 0x32ce3048cb29a0b 0x2a12683c6df0f25) (w 0x2c7419a4d0983a6 0x342e284864c963b 0x1b8c21dc43b0cf5 0x85419b4d0d8e7a))))) (q (q (q (q (w 0x1e32688c33f1a1f 0x25ba689c73d0dae 0x1d04617409d813a 0x345e31487929a2b) (w 0x182c31f4d198dba 0x34761dd877e9a37 0x1dea68fc2fd13ed 0x33f419b4d218776)) (q (w 0x85419c833699fb 0x34962fa877c9a47 0x1adc3ab83b90ef1 0x34a635a877e9a4f) (w 0x18fa695c33d0661 0x1afc3374d2d839e 0xde41b987909a5f 0x34c60e683f486f3))) (q (q (w 0x602699c1f70c99 0x197269ac3790a52 0x8541994d378d52 0x34ee194865c9a73) (w 0x1e4269ec06d02b9 0x348a643c78d190e 0x8c45b34d3f876a 0xfc26a0c43f0ca6)) (q (w 0x1b045c74d4383b2 0x351e0e683f09a8b 0x1c226a4c2fd0e25 0x1140474d4b8562) (w 0x31be3548c6e9a9b 0x1af26a7c2ad0e1d 0x194c32f4d518526 0x188631089e49aa7)))) (q (q (q (w 0x16ca6aac2fb080d 0x1e4a2d9c6230eba 0x29c26abc4bd097e 0x13943804a718726) (w 0xa4435e4d5985ba 0x357616c87009ab7 0x1d126afc09b01a9 0xf044db4d61867a)) (q (w 0x1d5c1e08b549ac7 0x359e27987109acb 0xfc26b4c6e10e15 0x1b743884d6b83c2) (w 0x7bc08f819c9adb 0x35c62f389729adf 0x29da6b9c1250665 0x16d43be4a77838e))) (q (q (w 0x35de16b83ec9aeb 0x35e610a81170665 0x8aa628c62918a1 0x20a43ec4d7b8fae) (w 0x150c32f4d7d89de 0x36063298c309aff 0xcba6c1c2b10ddd 0x26ba6c2c2150616)) (q (w 0xb9c38549af85ca 0x361e3bf83c30db6 0x19ea6c4c5170aa1 0x1cf43414d8b8e7a) (w 0xa2c53a4d8d8dae 0x364632e8d8f8cb6 0x1aa44db87770e56 0x36561e088a29b27))))))) (q (q (q (q (q (q (w 0x19bc33982a50451 0x1dac244845a9b2f 0x33026ccc69d09b6 0xf0c6314cc18d12) (w 0x4343d34c6384e2 0x17145664d9b81f6 0x177429486209b3b 0x1a34349893c8c43)) (q (w 0xa441b482709b3f 0x340a6d0c77b0eee 0x210c18f4da38386 0x27f63a489fc9087) (w 0x19026d2c3990edd 0x153a6d3c4e303a6 0x36ae28b8da9827e 0x1982592c43d1649))) (q (q (w 0x9fc3b94dad8d72 0xf1a6d7c399063a 0x10da1e3c26b04de 0x256c2a74db18952) (w 0x29ca6d9c61d07aa 0x10243314a7380e2 0x36de1e583f49b6b 0x153a6dcc13f1b65)) (q (w 0x1ac0af499b9336 0x36f610e84209b77 0x28ea6dfc21b15b9 0x370e36b8dc18e7a) (w 0x1df26e2c1251a45 0xfdc2da869b06fa 0x139c0f486430e06 0x194c6174dc785ba)))) (q (q (q (w 0x3726245845a985f 0x372e35f85ff0f25 0x1d246e6c6090f05 0x37462e289749b9f) (w 0x36126e9c6a50ed9 0x57a6eac339074a 0x113c31d4dd783ae 0x2b144ac8b3a9bb3)) (q (w 0x112259dcccb1732 0x5b2665c67d098a 0x10542a34ddb80fa 0x377e0e78d1a9bbb) (w 0x1a026b3c6dd1acd 0x1b5c6554de1887e 0x5b404685889bc7 0x379e2e18bf09bcb))) (q (q (w 0xe8420788070fed 0x37ae2f7877a9bd3 0x151a6f6c54119b9 0x1b7c5c44def8e5a) (w 0x37ce2fa89b69be3 0x293a6fac4850bb5 0x1c5c5144df78c12 0x2bf26fccc3b0952)) (q (w 0xb42104dfb8b8a 0x1abc27e87129bfb 0x27461dd89d09bff 0x35826a8c4a31aa1) (w 0x1ce40b44e018e6e 0x35be1d98d6e82d3 0x25b26bcc33f1af1 0x1d5c5f44e038bc2))))) (q (q (q (q (w 0x31360e88c4c97d3 0x3222634c73d18d1 0x1c9c69a4c898e7e 0x12e630c84b89a6b) (w 0x1442702c73d0f21 0x4d2288c51308f2 0x1a0a098c1310016 0x35e209ac67f0e4a)) (q (w 0x3b469a4513861a 0x1a0e2e78c528cff 0x67a25cc4d30971 0x11da629c49b093e) (w 0x2faa69ac5b70b86 0x17bc6b140fd81fa 0x30a43968cd697d7 0x17d466bc77b0efe))) (q (q (w 0x33326b1c12b0782 0x285c4454ccd96a2 0x16c1224a17965e 0x17944e44b2f844e) (w 0x11a438449c98eb2 0x381e24e877e9af3 0x1974704c49b1bf9 0x1aa44c1865b1c17)) (q (w 0x147c09d85509c1b 0x140c2c74e0f8856 0x307c1704e118c9a 0x384e215866e983f) (w 0x153422d85151759 0x32561588c94975b 0xefe35883bf0efd 0x153a70ac71b0a71)))) (q (q (q (w 0x6dc1b34e178276 0x28620bac75302ea 0x10ac2a84e198862 0x1cfc294855e9c37) (w 0x11dc2de85369c3b 0x38863d387991c3f 0x388e2e78aa50a6d 0x38963cd87b9021d)) (q (w 0x2bca713c2750419 0x4941098e2996d6 0x18445354e2b8676 0x38b6372813494d7) (w 0x38be43485cd10f9 0x3a718c21504ad 0x38d603e8e338a26 0x38ca718c33b1c61))) (q (q (w 0x38ac71a8e31045a 0x37141d289af158a 0x7240e988689b8b 0x1cf459586849c57) (w 0x139c27189109657 0x38ce2e2863a9c63 0x38de39f86270abd 0x38e627e85ed0c99)) (q (w 0x38ee14c82a50e01 0x1bec380827917a5 0x14862cf85209c7b 0x1e0a2cfc3930edd) (w 0x266a71fc74f0c26 0x153a720c13f0c3a 0x10da721c13f0c2a 0xc144af4e45902a)))))) (q (q (q (q (q (w 0x391e35b877692bf 0x18fa193c13f064d 0x26f2724c641090a 0xf546a34e4b89a2) (w 0x225c2b3892c9a8f 0x15942bf888e925b 0x1ce4476492d925a 0x1b1c366893c9c9b)) (q (w 0x39463f888349c9f 0x1f641144e539bea 0x395e21786729cab 0x10b4368879f10a5) (w 0x39664a68a290962 0x396e60982d31379 0x6f272ec6411c92 0x366c23b4e5f8152))) (q (q (w 0x398e3cd87aa9cc3 0x1e943e74e6580ee 0x1efc6114e678416 0x308e3d2879f0fca) (w 0x1d14734c73711e9 0x1f843eb82289cd7 0x39be39b8a149cdb 0x1c02738c6190f11)) (q (w 0x16dc31f4e7389c2 0x18243c44e758c02 0x250273bc7211042 0x1c2273cc7370e72) (w 0x31ea73dc6af09f2 0x2cc45994e7d83c2 0x39fe2d2847e9667 0x2562740c1f30805)))) (q (q (q (w 0x1aa43894e839a4e 0x381a743c5031d0b 0x1d642fc4e078936 0x28ea744c7790efe) (w 0x1cc45a94df19be2 0x41c07f88a696a7 0xa4c14881a29d17 0x1f8c41785d68523)) (q (w 0xc7c00c8e668527 0x10942a64e8d863a 0x366c40e4e8f8c32 0x2bb2748c42b085a) (w 0x4f43cf4e93839a 0x3a5e22386809d2b 0x206a74cc0d91c49 0x2bf274dc6070c02))) (q (q (w 0x29e274ec5d30216 0x102c50c4a79871a 0x3a862e28a0e9d3f 0x36a25a0c2211681) (w 0x11c2244ea38c3a 0x19f4028867a9d4b 0x206c40884369d4f 0x3aae40c881a9d53)) (q (w 0x3ab603681cb02bd 0x77c757c5c70c85 0x3ace0e5815c9d63 0x198a75ac10702b5) (w 0x1a7c4de4ab99572 0x3ae638e8e129d6f 0x116a75dc3870fc9 0x1cf43c74ebd8856))))) (q (q (q (q (w 0x36d61018db49d7f 0x1972722c7a71c89 0x71c50848bf917e 0x3b0e1ea83ee9d83) (w 0x2842762c37d07ed 0x17a43264ec7839a 0x3b2e186832e9d93 0x1f9a766c1071d25)) (q (w 0x2eea767c37f0716 0x2ada768c305060e 0x1e9c40a4ed38b8a 0x3b5e1c989bc9dab) (w 0x2ce276cc2070491 0x398c03a4b398856 0x3b6e13d83f69cc7 0x1daa76ec1e707e9))) (q (q (w 0xc9a76fc74b0b7a 0x1c41244ee180e2 0x3b965dd82429dc7 0x26f2773c0510895) (w 0x1d243b64ee98d8a 0x3bb63d287d89dd7 0x80c1924eef9b2e 0x253438d8e129de3)) (q (w 0x1384304863a9de7 0x3bde08389ea9deb 0x286277cc4db0e05 0xc1418e4efb81ea) (w 0x183436687829dfb 0x3c062de8c609dff 0x912781c7a31089 0x30442774f058cda)))) (q (q (q (w 0x118424486429823 0xf3c6274f0789b2 0x3c2e5fa87e09e13 0xd3a786cbf51035) (w 0x1c42304f0f8626 0x3c4e15082469e23 0xfba617c741185d 0xf2c6984f1585b2)) (q (w 0x1d2c2cb876a9a63 0x19042dc8bc49e2f 0x81c1224f198c7e 0x1d341c3876c9e37) (w 0x3c7e36487e09e3b 0x3902790c2d507dd 0x9e437d4f238d82 0x10244ef4f258e02))) (q (q (w 0x29860f38a609e4f 0xd9a794c48f0df5 0x170c3214f2b860a 0x3cbe24287029e5b) (w 0x1a743b584850df5 0xf4c1e787e49e63 0x2cf659e89669e67 0x11da79ac5171c45)) (q (w 0x17bc68e4f378962 0x8a63ed82289e73 0x2c8c79dc7150ce1 0x12b44de4f3d8d82) (w 0x3d06037845e9e7f 0x34427a1ce2b0c81 0x172463c4f4586fa 0xa84153867098f3))))))))) (q (q (q (q (q (q (q (q (w 0x3d260e48ae49e8f 0x3d2e62684d71379 0x292a7a6c2810e05 0x1e7a7a7ca790e3e) (w 0x12c43804f51821a 0x16c0a0815a9ea7 0x3d5e01f82469eab 0x1c027acc437006e)) (q (w 0x2e9a7adc4b50956 0xe447994ba783c6 0xf474c4f5d87ee 0x145c4aa854d1ebf) (w 0x3d646d88f529ec3 0x153401e87a7102a 0x36c27a9c51712aa 0x9ec3f24f639daa))) (q (q (w 0x55476d820c9ecb 0x39c276dc2470486 0x28f44048e719e66 0xd5c1f74f67881e) (w 0x387a7b4c30906ba 0x1c8270fc80b081e 0x12c459f4f6b8b36 0x3dbe30c854d1edb)) (q (w 0x3dc63f888350bb1 0x163623785030b19 0x15327b9c4750bb1 0x16c7ab4f759b62) (w 0x3d5e67387a70aa2 0x3dde2de874b0edd 0x206a7bcc597184d 0x392431f84a90b6e)))) (q (q (q (w 0x3dee28b86410a9a 0xc226cac3b51b29 0xa64115435d86ba 0x11fa7bec2450492) (w 0x9227bfc5df0bda 0xf2c5c74f8180d6 0x3e1601f82449f07 0x3e1e0a0805b0aa2)) (q (w 0xc227c4c82f0bb1 0x1e0a7c5c20d04ca 0x251a7c6c77d0e8e 0x23d27c7c93b17d6) (w 0x3e4645088ef1aca 0x21147c9c74d1ba5 0x3e562de87e3137a 0x8aa7cbc74d0ed9))) (q (q (w 0x389c106824704c6 0x1f6c7be4f999efa 0x19b425884771f37 0x30e425584769f3b) (w 0x152c09d8ce70f32 0x1f8c7ca8f889f3f 0x1c40328a3c9f13 0x4fc2a8815b095e)) (q (w 0x14e429d8cfb0912 0x3e4a7d0cdab0a2e 0x17bc4824f938706 0x1e9c7138f869f47) (w 0x262a7abc7d11eae 0x24144838fa58782 0x1d5c45a4fa79146 0x3ea64db896b0782))))) (q (q (q (q (w 0xf341f883590375 0x3eae1618c570152 0x19ac3aac7550e41 0xfd476d8f6906aa) (w 0x39143e78fab07ee 0x16c03587b30f4a 0x3e9c0e6832717ea 0x11dc2e784851e22)) (q (w 0x3dc7ab85510202 0x16d428b8313020a 0x12bc2cb861d0a6a 0x3e8409f8dab0aa2) (w 0x1f3c7cc4fad8a2e 0x3ebe3ce87a50faa 0xe7c13d82770491 0xe7e71187730e9a))) (q (q (w 0x10cc7c38e271eb1 0x1fcc3fb879b0f9a 0x3e9a3fbcf57102a 0x3e1e47e88a31f46) (w 0x145c29b848b073d 0x21bc282846e873f 0x3e1c1cf805500d6 0x11dc20588f70fee)) (q (w 0x3d5c2a8842311fa 0x390c29b84090626 0x3e3c45a439f8a2e 0x33e441645059296) (w 0xd543358bbb0e42 0xfdc1fa8edb1ed2 0x1ecc0358e431f56 0x1f3c7ab81cd17ea)))) (q (q (q (w 0x154402d8e450f4a 0xc4c07b81050a2e 0x18741cf832700e2 0x4140808fad0c16) (w 0x15442578fa101ee 0xe7e6d58517027e 0x1fde479897f11e9 0xc4c7ab84770b9e)) (q (w 0x4142da85171c86 0x17bc4794edb81ee 0x3da63fb88a111d6 0x3e1e1228e27048d) (w 0x1c0c1638c1517fd 0x3e3e6b3847e97ff 0x1540ae81cb1892 0x7dc708858d0bbe))) (q (q (w 0x23ac47288f511de 0x1d0c7b48bff1142 0xc4c0a785490a62 0x10241f285510846) (w 0x120c24585170a6e 0x3d5c405840f0902 0x163628b85370626 0x16345ffc40b08ed)) (q (w 0x18747218edb0a6e 0x154425781010bfe 0xc4c08280f71eae 0x4fc1cf860b0a2e) (w 0x1e621cfcdab1f42 0x28f22c6c01508a6 0x56c257801508a6 0x540af4c498aa2)))))) (q (q (q (q (q (w 0x255467d8c489c23 0x145c29c853b0912 0x2c8c7224edb827e 0x3da616e87029eaf) (w 0x22e27d0c037064d 0x3d741fa439f873e 0xe827aecc2b18ae 0x19b43c44be597ca)) (q (w 0x3e9e3368f7c9f47 0x3eae59f84b11379 0x31227d6c4311379 0x122467d8f551f3e) (w 0x36ac28b85390a76 0x163c278847e9893 0x1dec32686b50eb2 0x7dc2f78f390776))) (q (q (w 0xe7c5548c4889e3 0x1f543378f7c9893 0xa644de87dd096a 0x56a7cfc2450492) (w 0x4140328c19035e 0x3e9a624cdab1892 0x91423b8e3d0fb6 0x3e9e0f386429c7b)) (q (w 0x1e1c3c4859b1e6d 0x3eaa79bc7a51e66 0x3eae59f8953054e 0x22dc76dc1071db5) (w 0x1c821cfc39f1892 0x38fc21b8fb18cd2 0x1d27d9c4750b36 0x10c47ae8f9903ba)))) (q (q (q (w 0x20cc7d98a3d0bb2 0x1f4c40687d10f5e 0x200c4058809100a 0x12243cc840f01be) (w 0x3e623d7c54d007a 0x1f8c40d87c70fae 0x90c336822a901b 0x3ede0a187989f6b)) (q (w 0x20327dcc7db1f31 0x3eee21284530856 0x28f4229842b1f31 0x3ef623b87db0fa2) (w 0x5400e8f051d51 0x2cfc2588fbd081a 0x1f1c7dc4f058b7a 0x1eba7dcc651103a))) (q (q (w 0x122433b859b1f76 0x2554471854d007a 0x3ecc7d647af8a2e 0x1f543f087df0456) (w 0xb3462b88130fba 0x91414c88e31856 0x103400a801d0492 0xf424487af0006)) (q (w 0x3c144aa85170a9a 0x145c2a6803d0912 0x12247db47af92aa 0x166c40647df807a) (w 0x3ebc06f8fb90e42 0x1094229842b101b 0x122428b87df8fbe 0x3e444794f05807a))))) (q (q (q (q (w 0x23844c788da9f5b 0x16fc7d64fb391be 0x5cc1e681bc9f5b 0x1edc2ec80a9038e) (w 0x1f8c23b89bd105e 0x19ac7cd881c8f6f 0x5c40de481d848a 0x1f742ec81c7079a)) (q (w 0x10c47be87d51062 0xf47d687b70966 0xb3416b82450532 0x24d23dbc24905b2) (w 0x3e6e49d89331b1a 0x238c16c87b71f65 0x3c1400a801d0492 0x153424485b512aa))) (q (q (w 0x3e223d7c7af0a2e 0x1ede2de89bd0706 0x1f72782c3831f2d 0x3df43ea883d1f26) (w 0xb3416c87b70862 0x7412482450532 0x238c3ef8489002a 0x1f7e01e84890a2e)) (q (w 0x3e2620684251431 0x14ec3d788750fbd 0x255428b854d0a72 0x19ac7c347af873e) (w 0x166c40587210fa2 0x1e6451e840f01be 0x23ca3efc03d0912 0xcec0fe8407076a)))) (q (q (q (w 0x24d41da89b69f27 0x13aa7c9cf931272 0x92471e8fad85b6 0x3ee62c188d09c7b) (w 0x38f47c9cf9311ae 0x19b471f87e31046 0x7412482450582 0xf424485b50fbe)) (q (w 0x1534218842b12aa 0x19a471f47df8a2e 0x28f406f859b0e42 0x10c43ef80150b1a) (w 0x153401e84890856 0x3e623efc9550a2e 0x200c40587d30fa2 0x1a9c37d47d3881e))) (q (q (w 0x36c42588f9305a2 0x1f6441e8813086e 0x9247be82c10faa 0x20323e9c7d3003a) (w 0x145c3e9840d084a 0x1f4e01e84890b6a 0x1f7c3e981430b19 0x145c2a6803d0912)) (q (w 0x1fdc46647d392aa 0x101a41ec5b50fbf 0x1f4c41e4e3d876a 0x35bc1d98cfc8fa7) (w 0xcec45089dd023e 0x2d9a41ec8cd07ca 0x16d441e4b678ca6 0x221c3d787d310ea))))))) (q (q (q (q (q (q (w 0x145c29c853b073e 0x1f4e3d38f368f5f 0x3cde21882251379 0x1c826bdcd7b0fc1) (w 0x114c4064f9386b6 0x145c4a6840d084a 0x13b2406c03d0912 0x336412482d705b2)) (q (w 0x28f44118015003a 0x208e2db84890fc6 0x208c7ddc4a919b1 0x2d9e5b3893c9f7b) (w 0x15344068fbd11c5 0x3eda7dec9550a2e 0x22827dbc54d007a 0x3f061fe8fbf83de))) (q (q (w 0x1e24258866d1d51 0x9141608fc10796 0x3edc00a801d0492 0xf44438c1d0676) (w 0x1fda7dbc8cd0a9a 0x34827e0c5c50b6a 0x238444f8fc38eae 0x20347db8fc111be)) (q (w 0x15344aa839f1f7a 0x16dc24485b50a2e 0x14ec3d785c70b8a 0x3e323d7c5170a72) (w 0x2904200480d8962 0x174450c4a418ef6 0x31127dbc1090b7e 0x641244c458022)))) (q (q (q (w 0xf547d14fbd8022 0xb343f087d71efa 0x647de82450586 0x119a7d1c03d0022) (w 0x3e8c74c818b0322 0x1ebc1cf88e31856 0x255428b854d007a 0x23ac4f788a09f83)) (q (w 0x3f1e47a8fc58eae 0x23942128c1108c1 0x173c2de88eb0b06 0xb647e3888711e6) (w 0x3d840088fbd05ae 0x3f2628b854d0a6a 0x315c12380c900e9 0x6f41e883cd0456))) (q (q (w 0x12a425984250862 0x1e943d687d51f6e 0x62c0c781870f3a 0xf406c8fc90212) (w 0x61e4aa85170a9a 0x1ebc1cf8fc111c6 0x23cc16c8f90831f 0x228419d89f69f83)) (q (w 0x3e7459f4fc9910e 0xf447985cf0b7a 0x3d840088019048a 0x145c2a683130f5e) (w 0xb047e4839f12aa 0x1ebc1cf8f611f7a 0x2d1a7cec313031e 0x14d41da88870676))))) (q (q (q (q (w 0x160c48a4b478a2e 0x24e444c8fb7084a 0xf47ce85d3168e 0x25540c780d90a9a) (w 0xc4c3d7839f0a2e 0x2d1e0e38f5c831f 0x153401e87a511c6 0x14dc22989a09ebb)) (q (w 0x103a4d0c5170a9a 0x3e763d3880b1f12 0x153401e8f5d1d31 0x3640c785370036) (w 0xe7c18987af12aa 0xa9c3f04f5d8a2e 0x254c602839d1f93 0x2d7a7e5cb4b167e))) (q (q (w 0x23ac7e6c33b03fa 0xb143f04fcf910e 0x3c41cf8fce9fa3 0x3f4e7ae83130f5e) (w 0x24527eacfcb1131 0x3df4215866d167e 0x160c02a8f870476 0xf409b81fd02da)) (q (w 0x3f5e4aa85170a9a 0x254c6028c151f91 0x30167eb8939167e 0xcdc1be8b4b11e5) (w 0x5b402a82490406 0x3f2619d813703fa 0x30147e48fcb1271 0x1f3c3ce87d50626)))) (q (q (q (w 0x1e7c7ea833b0f4a 0x255428b854d007a 0xf474c8f5d1fa6 0x36429b854d0036) (w 0x3c41cf851712aa 0x63e0c783130f5e 0x3016102838b0649 0x2b6a7aec1430fa5)) (q (w 0xc84192824907ce 0x3d747e4c015003a 0xf429d8489180a 0x22144aa85170a9a) (w 0x90c15287e09ebb 0xfbc3c4831b0716 0x1e7c3d28c5707aa 0x14e27e5c10d01f6))) (q (q (w 0x153401e8fcb1eba 0x30ac44289550a2e 0x12247e487d29ebb 0x22223e9c53b180a) (w 0x3d760c7839f1eba 0x3e8c74c87a5168d 0x233c61580d9007a 0x15340c7839f0f5e)) (q (w 0xc925a3c9550a2e 0x2fca7d1c20504ee 0x302c3f04bf38ea2 0x1d3c23b4fc99f46) (w 0x3f4e3c487870962 0x1f84102858d0491 0x2fcc7e48fd307b2 0x3f5613c82489f93)))))) (q (q (q (q (q (w 0x14e429d84891f91 0x153401e87a70f3e 0x28f27e4c9550a2e 0x10ac21886c11c7e) (w 0xf9c3f38fd29faf 0x12c47b84fd98586 0x3f6e3c387890e9e 0x114c215822b048d)) (q (w 0x1f8440487d7081e 0x3f647ed83d31e66 0x3f227eccc2b14f2 0x3df27eec9550286) (w 0x1f8448087d71646 0xdf413b8299136e 0x9241228719060a 0x543e98321064a))) (q (q (w 0x16d47ee8003040e 0x153401e85390a76 0x24027efc9550a2e 0xf0c3c489b70d92) (w 0x8143f0829707b2 0xf6456d4fe18bde 0x1fd41d087e1063a 0x3f96354870e9fc7)) (q (w 0xb4443789010a12 0x1afc7da82c1059e 0x26dc4804fb584c6 0x121418e86fb06fa) (w 0x1e0c2ec8719091e 0x3f847f18fb51c7e 0x145c2a6803d17e6 0x228c2f7876512aa)))) (q (q (q (w 0x160c47b4fb58216 0x2fcc7f08f7d0856 0xf44518fb51342 0x42c4aa85170a9a) (w 0x3ed66158fca9343 0x366c41c879f1342 0xf407d879d0faa 0x4344aa85170a9a)) (q (w 0x1d3c39049a19fbe 0x145c2058f891d22 0x3ed447e4fcb81f6 0x3d745a38fdf1342) (w 0x255428b854d007a 0x2d1e00d8fae9343 0x221a0c7c18f1199 0x26dc4774f5d873e))) (q (q (w 0x20641aa87e09f5f 0x1d1c3908b190f0e 0xdf47d78fd70ef6 0xc1c190831f040a) (w 0x12242da854d1f92 0x2c6628b85390a76 0x3ebc3ea8b230455 0xdf413b82990fba)) (q (w 0x9241228719060a 0x81c00a8321064a 0x25542a6803d1632 0x145c29c85b50a76) (w 0x3ed62c188a49633 0x3ed41dd85ef1f5d 0x122c7228bf91f6b 0x3f2c20784710906))))) (q (q (q (q (w 0x202c07d810d0216 0xeec4504bf99b36 0x1b243c44faf9f5e 0x3ebc5f987e107b2) (w 0xc645fc85370b6a 0x4343cf810b040a 0x145c2a6803d01f6 0x10ac7be4fd792aa)) (q (w 0x11c47ab4fdf88a6 0x1c647ef840f1f6a 0x1f54405810b17f2 0x366c07d810d0f3a) (w 0x255428b854d007a 0x38fc24785d897f3 0x90c115866d16fa 0x2fcc7f1826305a2))) (q (q (w 0x2fe429b85b51f5e 0x42c1f287651fae 0x1f546cd88390f3e 0x153401e810d0f3a) (w 0x2c6407d89550a2e 0x2fe60648e629633 0x63c4d08b191eb9 0x3f6448249a191d6)) (q (w 0x12244aa854d007a 0xc7c28b85390a76 0x16f41c38faa9633 0x3f24183831f1632) (w 0x12242a68207040a 0x2c6628b85390a76 0x24142de83991f55 0xc9418383050fa6)))) (q (q (q (w 0x153401e8b190642 0x14e429d848912aa 0x16fc1d04b198a2e 0x3df43368f37167e) (w 0x1f843d187d70fe6 0x92418282991f46 0x541908325048a 0x25542a6803d040e)) (q (w 0x145c29c853b0912 0x2c641f28fdd1eaf 0x206c2de85a29633 0x2cfc71181b50962) (w 0x1e7c479874912a6 0xf458c810d01f6 0x63c4aa85170a9a 0x12c440b418f9342))) (q (q (w 0x1c6456d878306ba 0x3cdc3eb8f7c86bb 0x19024d0c2450fc2 0x304c3c48b19835a) (w 0x3cde4a7894d0cda 0x2c667e984a91631 0x3df43ea87db0fde 0x268416882cf1e6e)) (q (w 0x2f5460585c317e6 0x647de82450a6e 0x3d247b080110036 0x255428b854d007a) (w 0x3cde0c7839f0f5e 0x3eae4a7894d1479 0x3ebe3a883550f0d 0x91c79982a50f11)))))))) (q (q (q (q (q (q (q (w 0x1fec2298c0b0742 0x34d47548817137a 0x3ebc2e285c30b6e 0x10947b38de89f6b) (w 0x3eac7d78fb50962 0x8147e48307063e 0x25542a6803d040e 0x170c2db853b1496)) (q (w 0x37a628b85390b8a 0xc1c3e98f571f91 0xf429c8de90642 0x1f4e4aa85170a9a) (w 0x2c662e18b191a69 0x18ec0d684831fa5 0x366c58c85370c7e 0x145c2a6803d0fa6))) (q (q (w 0x63e0c78f3712aa 0x23d43e9c98f11dd 0x37a61e1898a9633 0x2e743548947115e) (w 0xa9437f4f378812 0x362a37fc2c7048e 0x1e627abc6d70ca6 0xf441f74f679fbe)) (q (w 0xc1418a87e118ae 0x3e2440f859b0e42 0x1e7c3d287990856 0xf42448517040e) (w 0x3f7c73182489f6b 0x1f843ea8c57189a 0xf43cf879d0f4a 0x11d42ce8e5e9f93)))) (q (q (q (w 0xf9c1f589a10f6a 0x92414c8c5705ae 0xc147e48015048a 0x30147da8321064a) (w 0x23ca3dac03d0912 0x1f8414b86ff1e6e 0x16f439086a7060a 0x113c40f859b0b7e)) (q (w 0x1e64427842b1f12 0x1e9c3cf87a50b1a 0x145c1018207040a 0x3d9a79bc4890b6a) (w 0x14ec244879d0faa 0x145c2a6803d0a72 0x16f41d04f6792aa 0x1e8c4d087f30b7e))) (q (q (w 0x9141248fa30532 0xc941828f67002a 0x12243da8f370642 0x153401e85390a76) (w 0x103a3f9c9550a2e 0x20d43f18807084a 0x3cde24485d9105e 0x3d9e212842b1d55)) (q (w 0x28f440184310ca1 0x1d9c3908f67081e 0x32279bc4891e6e 0x91c37e807509d2) (w 0x3d9c40b87549f6b 0x50c3f94755884a 0x63c1cf87af12aa 0x398c0e883ec8fe7))))) (q (q (q (q (w 0x315c3f0824707a2 0xd9a7ebc7a50f3e 0x207c3358fd7079a 0x166c2ce87211d22) (w 0x43407d87a50a2e 0x3f6618d8319040a 0x20b27ebcbbb1fad 0xc74390837f0b36)) (q (w 0x22841dd88e29fbb 0xb4416387e09fc3 0x3f9e24786a69fc7 0x3fa62e785bd1035) (w 0x198a167c2cf1fa1 0x17bc4574fd18d52 0xa0c7eb4feb926a 0x1e94182831718ae))) (q (q (w 0x3fbe0f58e5e9fdb 0xb3c14c8e630489 0x3bf27f8c79f0fc2 0x398c7be4efd870e) (w 0xf341e887e09fe7 0xa8c73182469feb 0x6143f081bd014e 0x3fd40e383ed0702)) (q (w 0x160c47241858f3e 0x10ac2298b4687db 0x20f641e8886968f 0x6541ce83890fc1) (w 0x8940e280c90366 0x1e7c12482431cc6 0x121412084608713 0x3f647fa85d907de)))) (q (q (q (w 0x20e408582050636 0x8aa7fbc5351b36 0x315c12183ef07a2 0x3f747fcc305062e) (w 0x10ac6cd85171fee 0x3cec1b34fdd9d22 0x6947228ff78da6 0x11c411d82c318ae)) (q (w 0x3fd42ec83ef07e2 0x81418c831b1fb2 0x36408687a50f3e 0xf46cd883910b2) (w 0x11c47b94fd98216 0x1c8418b83f69ee7 0x90c731866b03a2 0xdfc7954ffb8492))) (q (q (w 0x3fec1668c571fea 0x1e943cf859b0b3a 0xdfc62b8ee49ff7 0x123c7f6831d0716) (w 0x1e947fd85d90922 0x3c52772cf731c8a 0x81418d8fd91fea 0x42c28b8fdd1dca)) (q (w 0x366c41c87a50f3e 0xf4086879d0faa 0x3e5c62b4ee581b2 0x3e5e7fa86a507de) (w 0x3e5c1028ff90639 0x12a425884311aba 0xe3c7bb85cf08ee 0x213c3d2879f1dca)))))) (q (q (q (q (q (w 0x4343ce87d51b36 0xfba772c0d9007a 0x3e247fa875318ae 0x81418c831b0e42) (w 0x145c748840b1fbe 0x1e743ea87a50f3e 0x6947fb4f97821a 0xfc4133823b05b2)) (q (w 0xc6c7fa8fd707de 0x3643cf82050632 0xe2c1bf8fc89faf 0x39147eb8fed063a) (w 0x1e64238848b091a 0x216406c810d1f2e 0x3b9429b803d1b36 0x1bc7f74ee58a2e))) (q (q (w 0x99c1b0848508c2 0x166c41683650bb2 0xa8c0de4f979072 0xa6c0de4fc98542) (w 0x3f5e7e48243053a 0x397e7eb83db1cbd 0x7ac72f859d02ed 0xc1418c8f7d00de)) (q (w 0x3a447f48f970e42 0x145c2a684250856 0x1efc3d987fd1b36 0x1e743ea879f0f86) (w 0x3e5e29a810b021a 0x29c7da81ad0551 0x1e743d682471cc6 0xa6c0f581bc9fb3)))) (q (q (q (w 0x3f6414ec2cf053a 0x1ec404a87c30fc2 0x3141714fd98f3e 0x3eb437d44e989d2) (w 0x6b47da824109d2 0x3f64133817506ce 0x1674390866b0cd2 0x176435380950b36)) (q (w 0x1eb43cf87ed0f62 0xf47b98e450f3a 0xaa40d680c882eb 0x29e1238e63014e) (w 0x5dc3908669053a 0x1efc4168bbb0fc2 0xaa601e879f0f86 0x6cc0d28bf9048d))) (q (q (w 0xf439083670cd6 0x7ac0d580c689d3 0x6f406580a8818f 0xd94338823d018e) (w 0x1f0c3d984e90e2a 0x99c01e8e450f3e 0x398c33582468153 0x6dc1b080c90e42)) (q (w 0x1c0c36980a9035a 0x2a6133803d1c8a 0xd8436982db1fdd 0x99c390867106ca) (w 0x6b40d283668197 0x6dc0d983668357 0x1bec17181ab018a 0x90406587150cd2))))) (q (q (q (q (w 0xaa413380a90476 0x124424784850153 0xc6418d817508e6 0x2164427882b040a) (w 0x1e7c3f687c30f66 0xf441c8f731c8a 0x3fc412140c581b2 0x1a8c14140cb9776)) (q (w 0x2fc05d81758e02 0x2cc05b81748177 0x398c33680bb037a 0x397a059c2490486) (w 0x2cc05bc2cf03d6 0xc5c065826307b6 0x1f0c3d987fd060a 0x6f2059ce450f3e))) (q (q (w 0x2f405a82cf06aa 0x20743358e630486 0x1674059831d0e42 0x39143cf85d90b36) (w 0x2dc14140b39ee6 0xc1418b81770196 0x1f0c3df87b30ffa 0x19ac12140b78f3e)) (q (w 0xe8441682770e42 0x2f405a81bc8177 0x20743358e630486 0xd6c1aa83590e42) (w 0x2dc18e80bb017b 0x2cc2398491091e 0x20e47b98e45018a 0x3643cf87f5109e)))) (q (q (q (w 0x31c7e440b3807a 0x1f0c053823d017f 0x7ac61140a78f3e 0x1f8405382cf0536) (w 0x254390874d02ee 0x1efc3d882050632 0x29e06c879f0f86 0x23942c18d8d1125)) (q (w 0x3d4c1108f9b16ce 0x1e7c21182cf0486 0x1f547be8e6311ea 0x145c2a6803d0f3a) (w 0x207c0538efd12aa 0x3fa425484b10862 0x3e5c05985cf0b7a 0x4343d2879f1b36))) (q (q (w 0x1534772803d01b2 0x29e08589550a2e 0x1f8414e80bf048d 0x25439085a10ea6) (w 0x3f7c7c482050632 0x114c2278e910816 0x1f0c3d8810b0a2e 0x4343ce87d50f3e)) (q (w 0x2a204ac0d9007a 0x81418c831b0ee6 0x1fb43e187b310b2 0x36401e8e450f3e) (w 0x32c1cc80ba8153 0xc7405e879f0fea 0x123472280a9016e 0x11c423984830916))))))) (q (q (q (q (q (q (w 0x29c29b80950f32 0x36401e810d1b36 0x255428b854d1dca 0x1fcc0c7839f0216) (w 0xb642428d7c812b 0x3ef42308f7d05ae 0x3edc7b080110032 0x10942158b470a6e)) (q (w 0xe041f840a78a2e 0x6147fa8c570153 0x2ce0e387a50f3e 0x2de166839107ed) (w 0x3647b081c70166 0x255428b854d007a 0x235c7dc88848167 0x2cc00d8537030e))) (q (q (w 0x3640c7839f014e 0x145c2a6803d0fe6 0x14da053c09512aa 0x145c2128b471f6e) (w 0x2ee37d82e28167 0x16d447185d30fbd 0x6cc0ca40bd9ec2 0x91c73181c50192)) (q (w 0x391441687210cd6 0x11cc24183090ee6 0x9ec13f827d08e2 0x1e9c106879904ca) (w 0x145c01e87a50f9e 0xdf44c089a4817f 0x6cc47981951f9e 0x391438180c90712)))) (q (q (q (w 0x11c4241848b091a 0x92473181c50f32 0x2fc47a88e3007a 0x1e943e78e26817f) (w 0x20b440e8720818b 0x3fc41678c151cc6 0x1e943cf87a70612 0x3e1c33686fa818f)) (q (w 0x1e7c3f68e6305c6 0x20720bac7a50f9e 0xd6c0de8721016a 0x7140ca835506ae) (w 0x994133817102ea 0x122c2468e45018e 0x1e6423884730906 0x2f429b80bf018a))) (q (q (w 0x3640788f610166 0x255428b854d007a 0x11dc3ed822a8167 0x238a05ac4250856) (w 0x6c29b85b5107a 0x63c1cf80b30212 0x29c04a85170fe6 0x14ec2448798812b)) (q (w 0x2ffc29b40a78a72 0x2f624587728167 0xc7a05fcdd90a6d 0x3e2418387551f26) (w 0x14ec062c5171ece 0x16dc2e18d351b36 0x2fc063c4250a2e 0x145c4aa854d007a))))) (q (q (q (q (w 0x5c42e280be82e3 0x39da05fc5170a9a 0x201c1bf83e90ca2 0x103c18f86411006) (w 0xc1c4a784a90962 0x15343da88230006 0x170c2db89550a2e 0x3b620b8c0bf0a6a)) (q (w 0x207a0bac7990b1a 0xe841ad87211f56 0x202c40482050ff6 0xc1c207831f0642) (w 0xa644d041858006 0x3e8c1908245060a 0x1e642c68175040e 0x292c29a8171030a))) (q (q (w 0x255428b854d007a 0x5c62e185b7017e 0x4343cf81d51ef5 0x145c2a6803d01b2) (w 0x5c429d895502eb 0x3f5c11541858a2e 0xc1418c81770486 0xd941b081bc830f)) (q (w 0x61e0c38721105a 0x8ac18c82671ced 0x74c73182470492 0x1efc0038187035a) (w 0x3643ce87d50f3e 0x253c25884b3103e 0x153401e80d90f4a 0xc641678ff2830f)))) (q (q (q (w 0x1e743ea879f060a 0x3f9c0e980ba832b 0xd841328267037a 0x654390882d06ca) (w 0x207c3cf87ed109e 0x12cc0c380d90f4a 0x34d44a784a90962 0x14ec0868d9b030a)) (q (w 0xf452585b702e2 0x2fc4aa85170a9a 0x1e64241863a8177 0x14e429b80d9021a) (w 0x145c2a6803d0176 0x63c04a80bf12aa 0x120c70f40bb873e 0x18ec0868d9b0952))) (q (q (w 0x2ec2e285390a6e 0x25542a6803d017e 0x2ee04a818f0a2e 0x92416c8fc11f65) (w 0xe7c7b080110032 0x171c2e285b5031e 0x2fe05d87af012a 0x2ec0b8c7df11c5)) (q (w 0x2542e285b5017e 0x120c31e40bf831e 0x3645a387990392 0x6c7b0803d0036) (w 0x145c4aa85370a9a 0x2ec3d78095073e 0x6c7af4095817e 0x145c4aa85370a9a)))))) (q (q (q (q (q (w 0xed45aa88ee8177 0x61619d8336817f 0x3d020c3c5b50fa5 0x193443e8915099e) (w 0x35da0c7cd0b0b06 0x7ec420887d0372 0x25140c781c103e2 0x152c0c389391132)) (q (w 0x3120cac5b50bfe 0x6ae48a80c5885a 0x61c49c88990b06 0x122467d81950aa2) (w 0x182c28b853b0a72 0xdf47788b9c832b 0x103a0d9c6a9136e 0x6cc4a341b788be))) (q (q (w 0x16d420481951296 0x65628b85390a76 0x3e2211dc2031fa1 0x26fa13ec40b085a) (w 0x1c945c98a1506d2 0x1aa47e8865b0516 0x17fc141c75716aa 0x42c3e98feb0812)) (q (w 0x145c0c385370c16 0x15440a28d9a830f 0x145c205827d08ee 0x186c30a829d81f6) (w 0x21f42678b708553 0x14dc2da8d0b0c9a 0x7c42c189150552 0x42c45985ff0a2e)))) (q (q (q (w 0xb3c3058938859f 0x6540c38899128a 0x11fa0c3c39f012a 0x19343bb84f50eb2) (w 0xd662f781f11c72 0x1aa41ac8a6b1275 0x226c4a58947116a 0x15240ca810b030e)) (q (w 0x61e04a85ff073e 0x5142a880371f09 0x185423b8d9b032b 0x2521acc5170c36) (w 0x63a0c3c1870c3a 0x24e40fe85830356 0x10240d989051132 0x25143e98946831f))) (q (q (w 0x6ac305818e8357 0x14ec67d85b50912 0x63e2ff85170a72 0x10242ff828311e9) (w 0x226416789388357 0xb3a0d5c1ab059f 0x6ac29b85b50fa6 0x182c47a851711de)) (q (w 0x1aa468e418f831e 0x61c30e818e8357 0xfba0c3c095073e 0x3dc41c688550362) (w 0x12245e987030c66 0x14e429d8cfb180a 0x1c0a0c7c2d91eb6 0xd6e24182cf8916))))) (q (q (q (q (w 0x4347ad82a9147a 0x123c79743618c2a 0xd8429b83659ee2 0x42c7ad85170c2a) (w 0x3d6c2cb836486c3 0x2f14167847686cb 0x1c0c2458bd2859f 0x81418d83f70c6e)) (q (w 0x3d6c1678d9b032a 0x180428b818f05b2 0xfdc18d8194859f 0x14dc69a86351b36) (w 0x63c16c8f5b059e 0xb640c783610a2e 0x63e0c380950a2e 0x314167c1450aa1))) (q (q (w 0x81c1838a3d0f4e 0x11dc28b8325063e 0x90c18a8720818b 0x1bf436282a5103e) (w 0x1f9c4108bd3058e 0x3dc43f88385072e 0x186c5d180c508ee 0x14ec67d84890a2e)) (q (w 0x23aa062c5170a72 0x3f84450898b0bde 0x31408588f311ea 0x63c0c380950c16) (w 0x61e02f845e818b 0x63e10283970649 0x31604a861d0189 0x3afa1b0c3070f4d)))) (q (q (q (w 0x186c23b43898dae 0x12ce18387a70923 0x186c23b81430f4d 0x12cc18f8f370aa2) (w 0x14e42e785c51716 0x12ce28b853b19f6 0x91c16382c509dd 0x17c412822308be)) (q (w 0x28f43f789bd085a 0x21347f18dd28447 0x91c2078809100a 0x1544019803b08be) (w 0xc5411184af0956 0x6541028719060a 0x103c404881e862b 0xcc01d845f0cea))) (q (w 0x1c842a884ab096a 0xe1c3b38f370446 0x6541028315063e 0x173c2e28b8b0966) (w 0x145c29d8cfb0a72 0x447 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(37,13825794191),(41,411041433000469680566739591250),(74,50779349004306307181355049),(78,544759511306622050728527675525),(83,25692699257109127823933444),(84,292768064599228445),(89,123313828206972439588618313),(90,222855504012178968678792224774),(91,292758717542432797),(93,232760535889618931535023636501),(94,563000536124137532),(95,1139548157631701104),(98,415985334364876313903940149289),(99,20937856192591756162153659048044961798),(101,141574579910033237399801658761354114285572),(117,12081062043),(126,1823973793681547270),(137,25389360799403214108672004),(151,954848893111279751),(152,954862087519273109),(154,130857387475110),(180,1121527164602957921),(181,9187586565073077551230),(184,990861195576082484),(185,2878034374362090676251),(186,240188780588241027647509028885),(189,9224371956933029240979),(194,7121289988698641997972),(195,3837283095438648745991),(199,238715522013962260),(202,3837314625581896466439),(213,1139543211641413789),(217,9335137989766662234132),(219,802216580480057762345920823300),(273,2535558720699828494241961926098948),(276,1841997539046645766),(282,9076838540037124849798),(285,139104395755557),(295,67625669918740),(308,220455974060076),(318,27204041057644087159070738),(321,1148557009375445188),(328,8744747577974843482260),(329,29017651170518961356374044),(334,222855504344242881104756252693),(340,28715198332162373493104661),(346,16711753824),(359,47834259308551),(388,1819486138784964626),(403,47833118089224),(428,2109605833684510811756171631034389),(429,508963937665458224),(430,314465183056003779485535461394),(432,1842001388075270148),(434,307043285734533586578026397724),(438,9298023808193998979227),(443,869294245831483545),(444,1148553159809392795),(452,1148555360108077246),(463,6198651001501764984857),(465,37478951172067865758367772),(479,1139543211641315501),(481,139100905914525),(483,1135012671898681519),(502,15100747848),(541,9076870067985174880457),(563,69823350931488),(571,224306412503116),(584,1837520880809992268),(603,38387453479846891496267846),(604,572019280922140745),(611,562985690770677785),(632,5132063715993626837453504102244504),(642,76773467834405365738111004),(648,1080987069898621072),(649,99517144965267),(656,14757823148216879308818),(671,7859263343236157448361),(683,382843355278901268),(686,436896998315434013),(710,2804224892711754342406),(719,563017029805154349),(725,954878033391034500),(729,9408852908469007302810),(753,121510330744989),(765,1135030266232471708),(766,436900845800652817),(784,1139534415481462938),(808,26106183779),(827,69827176357953),(831,1148539965200294043),(833,68725181653069),(861,66497856775238581375606917),(895,34156139369251540314693640),(944,9076816018191502762162),(969,140203706269886),(970,8523301086745796616327),(972,2804229396311381688324),(973,213856219611140),(974,216055242866692),(975,218254266122244),(976,138001393885276),(977,213858904293420),(978,222652312633348),(979,224851335888900),(980,81919790981188),(987,170159794599751825044327099640472939102236),(990,3350805),(992,3350811),(994,3350817),(996,3219749),(997,3252517),(998,3285285),(1000,3350821),(1001,140204712886384),(1003,3252519),(1006,216057927548972),(1008,217707194990636),(1009,213861052039244),(1010,222105241501740),(1011,224854020571180),(1015,216060075294796),(1016,220458121805900),(1019,990898033041326204),(1021,3350845),(1024,54429382639636),(1026,3252549),(1028,3318085),(1030,626468994619173821207710130247),(1032,3252551),(1033,3318087),(1035,222657145061452),(1036,26643054691),(1037,217709342736460),(1039,27112816739),(1044,3318097),(1048,3219805),(1051,3318109),(1053,1148550412171428044),(1054,8117436639940333240344),(1055,140202833862860),(1057,18135842856281024290144260),(1059,18135842856281025699545094),(1061,3285357),(1069,626470505776538447226625925276),(1070,623994624664841926109983637652),(1071,132507124900045),(1072,1139548160584810669),(1073,828761848581095571),(1074,382851052867067933),(1082,562997787881611284),(1119,1062973768954380456),(1123,833231906056503320),(1124,8117324066447155920936),(1130,140204578291884),(1174,117106042126360),(1179,65977140707352),(1190,463922444504809545),(1191,463924093772251215),(1192,131956831363177),(1193,69827377741886),(1194,51682885672982),(1195,563009333223923780),(1196,140200686117036),(1197,69825297276990),(1198,53332152991769),(1199,382838957635182617),(1200,7121289988699581522068),(1201,572013783363952665),(1202,130857387319462),(1203,572024230469492798),(1204,140203706269907),(1205,139105000104156),(1206,139104395952347),(1207,66498963579883003948712076),(1208,51682885394454),(1209,140204713017564),(1210,50583374045204),(1211,99516071190662),(1212,69827377725500),(1213,270245118056046617),(1214,126456656355462),(1215,1148557007965921461),(1216,1067452076055724084),(1217,1139547611097432248),(1218,833250047998459944),(1219,84120693276744),(1220,65976335400984),(1221,140204712886460),(1222,4464621033075656753200),(1223,140204713058524),(1224,33854018585810625662386222),(1225,864775246732394560),(1226,106115288473640),(1227,101715093749800),(1228,101709120864280),(1229,572017632124526614),(1230,1148550411969757359),(1231,833265441161150488),(1232,1159761266432580034302558510024558872509874182),(1233,1143998426448134216),(1234,140204713017532),(1235,13490135124),(1236,10268344392),(1237,689132662241525788),(1238,1112492474403037332),(1239,106115355779241),(1240,6825997952931338715164),(1241,702645660952363036),(1242,84122639433780),(1243,139104395952316),(1244,139104060145843),(1245,9371635122109512581172),(1246,3320765255823988736044),(1248,846777897163399315),(1249,959370087072440467),(1250,1139548159443738805),(1251,9408708775686396313772),(1252,139102919237789),(1253,1139531664621707438),(1254,101715093651496),(1255,105015844151461),(1256,1139543210634780829),(1257,4868332964281059952614886513688712),(1258,17114800312),(1259,136905707921577),(1260,6641553030194527731764),(1261,8892199939422498881672),(1262,725165861937872960),(1263,47834460618772),(1264,69825498669118),(1265,139104396099792),(1266,9335052421375286984858),(1267,139104396099760),(1268,139103053660317),(1269,382843355748802580),(1270,1139511872942645421),(1271,1139548159779184797),(1272,118207768879236),(1273,69825498578976),(1274,8892199939422498898056),(1275,9334921797191997825177),(1276,1080917243191697440),(1277,382835108740366361),(1278,572025878662783005),(1279,119861063303365),(1280,88515048603696),(1281,15168315597),(1282,8855455092055700259016),(1283,136901614051380),(1284,136901613223960),(1285,124259109773476),(1286,45633759518740),(1287,53332622934081),(1288,69823350833184),(1289,69825498456112),(1290,1148557009711120606),(1291,900803498021822473),(1292,3320765255821304053764),(1293,2140029502323630850052),(1294,15839543365),(1295,95668719894569),(1296,3320792278522472734724),(1297,1135039062660972740),(1298,139100905971886),(1299,103912238432364),(1300,572010484829143110),(1301,139103389196484),(1302,139103389196452),(1303,9335160511064274591891),(1304,869295895300423853),(1305,68725987065885),(1306,109413085282471),(1307,53330676531248),(1308,1062973763048087634),(1309,1148557009711120574),(1310,3320765255824928448516),(1311,136905708019881),(1312,626464157919771214051206488158),(1313,51682885673030),(1314,69827377856604),(1315,54431530385428),(1316,9335160511064878760114),(1317,436895898602479645),(1318,139104127500494),(1319,436900847075991577),(1320,382851601616109593),(1321,132507124736176),(1322,869299193499615293),(1323,508960090381426720),(1324,132507124760749),(1325,8892402620099441590445),(1326,101716705206406),(1327,4169292949822187552793),(1328,4612122903329531928601),(1329,8523404684932469547160),(1330,562985691106377760),(1331,4169401049959085973512),(1332,4169401049959085973529),(1333,139652338819167),(1334,16711852104),(1335,314473646348514927369418973228),(1336,563017031214440493),(1337,436896997510029337),(1338,887308094182588581),(1339,69823350874141),(1340,382841706011574301),(1341,508960090515644448),(1342,1139532216055480524),(1343,16711868500),(1344,16711753812),(1345,83015275585544),(1346,508960090515308561),(1347,16711999672),(1348,810733700538114069),(1349,114905475416096),(1350,130300517498972),(1351,1017903684128817244),(1352,184665178586136593),(1353,414377898519330836),(1354,50583239548948),(1355,869298093920936096),(1356,15839297573),(1357,13154230309),(1358,201764276387884),(1359,69825498677280),(1360,1017903684128571477),(1361,136901614182452),(1362,563017029805252677),(1363,4132561614353581309996),(1364,98961750958101),(1365,6936804533563104067718),(1366,1040433780048076967),(1367,105011884277870),(1368,1067469673342738564),(1369,436899746289025041),(1370,414377898519330841),(1371,4612100396326712680473),(1372,1062939678187626516),(1373,69825498578969),(1374,9224480046622017282195),(1375,4169432588350818664516),(1376,563009333223923732),(1377,3837251568591855493145),(1378,106115557138606),(1379,103915996954781),(1380,9371594577066536345673),(1381,68725651431484),(1382,563000536661000252),(1383,328780366661976069),(1384,124258572673188),(1385,495453140528291910),(1386,851279296895164548),(1387,71333560125763489279221905),(1388,900799097895395409),(1389,69825297104947),(1390,139103388934308),(1391,864776896871931929),(1392,436895898602676292),(1393,53327991832584),(1394,436900846605959197),(1395,572010484829167686),(1396,563003286044188704),(1397,85768417288277),(1398,47830903496724),(1399,88516524711956),(1400,99516876472454),(1401,124259109470341),(1402,238708374114467845),(1403,62870636653085369849487502),(1404,53332153073696),(1405,68725651243059),(1406,563000534983155732),(1407,72845455256526777146785932),(1408,1148550411970207920),(1409,33854018585804027250196524),(1410,4058752127208035762198),(1411,1108009767241474203),(1412,7121298997548305088657),(1413,563017031214342189),(1414,53330676531260),(1415,69825498456124),(1416,572025878662881333),(1417,53332488675393),(1418,85767611424789),(1419,562997787881611289),(1420,139102985896048),(1421,9408708775686396182673),(1422,8707746011684114038932),(1423,9408979023552426016954),(1424,562996688168656916),(1425,572024230469492830),(1426,1108012516356202662),(1427,136904701427878),(1428,66497856833787026402869393),(1429,77077544414117043620905126),(1430,77076142303933757819977876),(1431,3837386660635610390535),(1432,106115557081245),(1433,8301904129064263073949),(1434,1144046262788087982),(1435,38387490413869084560539692),(1436,3837386689776091471910),(1437,9408924951217289207968),(1438,38387564232378275183771710),(1439,69827377872990),(1440,9076870067985173766183),(1441,6936804533563037032601),(1442,7121298997547902492832),(1444,463922444504735766),(1445,572025877857533981),(1446,1085498367181136048),(1447,846777897163235461),(1448,1035937873579024425),(1449,107764153352301),(1450,139105000104124),(1451,8855473099851636269140),(1452,69827377684542),(1453,8855401035659521876039),(1454,1108012517093875847),(1455,9334921797192333394068),(1456,572025879736934494),(1457,9408911461310067622054),(1458,1022420481855627428),(1460,4169432575156343152648),(1461,1022418282630906004),(1462,9408965512751396298927),(1463,127008023036070),(1464,3837283095438514528273),(1465,139646366048318),(1466,869299742986707031),(1467,4058752127208035786790),(1468,9298023808193663434908),(1469,1085498366040318128),(1470,4685981960860727042096),(1471,9408965512753543889007),(1472,66497856797758229383905413),(1473,76472675504764283819761758),(1474,69827377684545),(1475,9408947495607329104049),(1476,139101174472878),(1477,562996688168853533),(1478,135255904018630),(1479,69827377872958),(1480,138548934615101),(1481,9408947495606255337644),(1482,309519165997544756919897989124),(1483,1080973869852729385),(1484,8892199939423304261792),(1485,138004548583588),(1486,1139540462862368932),(1487,14647106647829904506884),(1488,14647138180724011745284),(1489,222657480679500),(1490,17046183999),(1491,508942496181723153),(1492,9408924972108412747945),(1493,9408708773486836179104),(1494,4462657519994195737160312458649670),(1495,4169401060404647960601),(1496,7047444454062500708488),(1497,3136320334185749331972),(1498,4169432588350818648072),(1499,436895897662758937),(1500,9076766473646993752159),(1501,31131979875570177766735876),(1502,1148557009710989502),(1503,106115355779217),(1504,7121289990348714803263),(1505,74357461301979076928020630),(1506,1837530776884428881),(1507,144131132672245765),(1508,53332488708128),(1509,1148555360442638431),(1510,508942496047636512),(1511,106115355779088),(1512,106113676836880),(1513,4575283472122610548780),(1514,53332421550148),(1515,572010485097168925),(1516,572010485097603104),(1517,1148557008100319422),(1518,53332421550112),(1519,46731391868947),(1520,1148540514956067020),(1521,139102986404027),(1522,37479061866046405432672284),(1523,468430992672219143),(1524,140204712763580),(1525,1139543211976859805),(1526,5131994380165357688429141639807056),(1527,121501739794452),(1528,508960090381459488),(1529,8523595835),(1530,1787975784061992985),(1531,328785314934104086),(1533,563003285440167968),(1534,19345063877848428137775132),(1536,869298093987987519),(1537,68725651243067),(1538,292763115857453076),(1539,9408965508355497582782),(1540,69827176046639),(1541,69825296998447),(1542,167679415926828),(1543,33852284393686771224117264),(1544,33853465129440271045066768),(1545,33853243727977340482420752),(1546,68725651152941),(1547,68725651284027),(1548,382828510462550021),(1549,3837386691975785865248),(1550,869298644079050780),(1551,2271751207637107473949635981131780),(1552,1148550411634475184),(1554,14610258205025279508553),(1555,2515249074903823188992562502352900),(1556,9335043396581295685780),(1557,69825297129531),(1558,1148550411634589886),(1559,130857387614409),(1560,9408924972110828986569),(1561,990910129817288852),(1562,19647221428669554555518988),(1563,103908211408928),(1564,3837283095438648746009),(1565,572024229395554336),(1566,572025876515348512),(1567,25389360799404313821626372),(1568,68723839295520),(1569,3837359656632179695633),(1570,468396903785209861),(1571,8117535783463230546077),(1572,50779349004302458756079641),(1573,14610325770565971460142),(1574,4362461201),(1575,69826370846779),(1576,9408979023553701355727),(1577,7564052382712339865754),(1578,4132561614353581310013),(1579,1819489987478298665),(1580,103912372674652),(1581,9408947493957323702462),(1582,9076798001594171441302),(1583,314465183056012789434441646124),(1584,50583642480708),(1585,9335115471767049961629),(1586,9408947495606255362220),(1587,14905473675745324285998),(1588,1148550411634450625),(1589,131400163344478),(1590,113261375807631),(1591,139104395690171),(1592,9335178533707510620334),(1593,1824027674583752780),(1594,1783495277937418316),(1595,427876601364160520),(1596,563003284902903825),(1597,563003286043754525),(1598,132504104681649),(1599,1130504673687797908),(1600,14462706768234515324934),(1601,9076798001593969074199),(1602,138544975421525),(1603,77078245480486929828659406),(1604,77078356133924276226678990),(1605,66498484090639526938181777),(1606,9408965512754818957487),(1607,1148557009375371469),(1608,66801010733996155004666020),(1609,9224480046622755741874),(1610,1144046262788169905),(1611,328780366661992455),(1612,12027664488512367419431),(1613,1643855650264489988),(1614,33853944681730844303654916),(1615,2271899774345981467347977513771069),(1616,792726454291169289),(1617,69519728665474378209755270),(1618,468430992672694351),(1619,53331683303456),(1620,42374132388109497791028127430919815206),(1621,1148554810150936802),(1622,563017030878896181),(1623,508960090515800137),(1624,436900845800595473),(1625,4685909891720541642781),(1626,1148550411634352305),(1627,13154680941),(1628,132505111470256),(1629,69827377766429),(1630,14610226678178284904519),(1631,124255820685381),(1632,508963389319012425),(1633,572019281996005438),(1634,572019281996030014),(1635,572019281996030017),(1636,9408708775686396280992),(1637,609136323133382041686701817990),(1638,1035937876733272169),(1639,882806694182420628),(1640,16577495204),(1641,132506319233197),(1642,8855193826645483528232),(1643,9335043410325660934292),(1644,53332153073729),(1645,15839584420),(1646,15839584452),(1647,99516339626118),(1648,1085498367919128657),(1649,1148557007496159389),(1650,136905171460193),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1653,161084493905996),(1654,1148557009912316094),(1655,4169432575156343218193),(1656,1139540463198052540),(1657,1085497267669508272),(1658,563003285842878496),(1659,4612194978516762697760),(1660,563000535318634528),(1661,52232909922324),(1662,58337607600939420448153748),(1663,1126035162276708530),(1664,436899746758762521),(1665,238708374383042582),(1666,136904700715105),(1667,1148550411030347951),(1668,62128917299217),(1670,1148544913740783817),(1671,846777897163497620),(1672,846776247090618516),(1673,1148555360108077278),(1674,1071983720075550921),(1675,1148548761964372158),(1676,1148550411231813822),(1677,53332488675360),(1678,1139540462862344349),(1679,76473450290564717798989977),(1680,1139548159443738781),(1681,869298094323605652),(1682,9335178530960543547549),(1683,140204712665261),(1684,139102986543292),(1685,9187347846801680384148),(1686,53332622934041),(1687,1076417492459208774),(1688,105007722922009),(1689,8302034753246813757597),(1690,1837521980522930254),(1691,139104396001444),(1692,828761849185247380),(1693,1062973769558466741),(1694,328780366661992465),(1695,1139516820744904852),(1696,1148544912062750855),(1697,292768064666312729),(1698,572025879736934462),(1699,69823350931481),(1700,1085497266528592041),(1701,1085497266528460975),(1702,7379449814194140029060),(1703,8892402629995650343087),(1704,138554573168781),(1705,15503753380),(1706,7121289990348245041297),(1707,140201759989950),(1708,4169459613796873543697),(1709,1135039063399170237),(1710,4169459613797343305769),(1711,62871706577752443885592712),(1712,136905708019893),(1713,139102516584605),(1714,1148557009375109277),(1715,1148550410023805104),(1716,1085497266461343919),(1717,436884902144081949),(1718,1148550410090963120),(1719,8117436686676624883865),(1720,1148557009039925461),(1721,7859141737249454194841),(1722,1139548160517439581),(1724,1085498367919333573),(1725,3763397025106856566790),(1727,124259109470357),(1728,1148550411634532553),(1729,1144046262788145329),(1730,846779546632364201),(1731,76473450484245343721824413),(1732,47834460635158),(1733,1148548762367180998),(1735,8707881120222623891621),(1736,1062973769558425768),(1737,1139543211641307304),(1738,1139514621720789020),(1739,88859885128367218314510342),(1740,37783433377475084505653318),(1741,1842018980395655174),(1742,563003285440069692),(1743,1080990362527146057),(1744,1139548159443722414),(1745,29139004497942),(1746,563017029805056045),(1747,53332622778385),(1748,51682885648409),(1749,51682885672985),(1750,1017926228882333860),(1751,563000534513369133),(1752,12027736547755672788998),(1753,69824827367446),(1754,15838257189),(1755,105007722922016),(1756,69824827367449),(1757,184665178586120209),(1758,7822338331541218173093),(1759,139103388999853),(1760,1148557009174192318),(1761,1148557009375518910),(1762,959372835650085017),(1763,76473781971626089083576337),(1764,4021858626415561875526),(1765,140200484135007),(1766,572024230268117079),(1767,572025879535558743),(1768,563003285574426644),(1770,106115422920873),(1771,130618134431408136),(1773,55616823422429918951276679),(1774,990909030104375444),(1775,53332488675353),(1776,9076838540037326160007),(1777,1148554810352263394),(1778,41210611658986026705938331489403060372),(1779,508960089911697440),(1780,1148557007965765789),(1781,1139548159779242141),(1782,129757876035797),(1783,1130524467044843668),(1784,77078356160951919358492861),(1785,1139543211171610781),(1786,105181121517887267174752284),(1787,4685909894469454929945),(1788,4685909891720273322016),(1789,4612122914324513988628),(1790,954875284611965093),(1791,1139543211977056432),(1792,140204444229813),(1793,139104395944149),(1794,1148555359436914878),(1795,139101979844796),(1796,995412079304810661),(1797,8707881137816957681861),(1798,76473745654665771895816376),(1799,463918595274121235),(1800,310765968152494085),(1801,4058752127208774099017),(1802,54432000286740),(1803,423386199231766547),(1804,255042852133805447216663412740),(1805,463918595878494230),(1806,9408839397120100843670),(1808,2535511675048994654128691340165124),(1809,563017029335531597),(1810,15717068780756244143063044),(1811,1315079681783144452),(1812,7859141737248514539653),(1813,85771571437601),(1814,1148544911861473446),(1815,9297861653862831333392),(1816,1080973868241920017),(1817,563003286044188752),(1818,815244451555385476),(1819,9408852905719624155286),(1820,8892344075503711551645),(1821,508963937866604583),(1822,9334921797192333525152),(1823,69826371084375),(1824,69826371051545),(1825,50033618206745),(1826,30830486416546749686530052),(1827,139104999932077),(1828,53332622811168),(1829,240187571441019956135555612716),(1830,16712130662),(1831,1080990362929848399),(1832,191870819483724),(1833,307037240588872628475169177628),(1834,1819479540909793286),(1835,3837386691974174916615),(1836,172882053839365383047538598453573272616964),(1837,18611017558423014092934938014148599854),(1838,152462619176798679263589277488309508358176),(1840,27203967239144242988359686),(1842,21762140573662811898560516),(1843,1623493642813708484612),(1844,16712130686),(1845,16711614590),(1846,2140029502325107515398),(1847,1148557009912447198),(1848,122106193749516061940129836),(1849,4169459613798484222000),(1850,436899197473169440),(1852,136905774579814),(1853,1139543212849471689),(1854,563003286044024861),(1855,122610379243724),(1856,7121298999746992775313),(1857,140204712665279),(1858,139104395854000),(1859,1139543211977023664),(1860,76473265962750964663812252),(1861,954848886466486293),(1862,18135842874295424141901830),(1863,572004986935435337),(1865,47833118089236),(1866,1787942797505085444),(1867,9076838540038265684103),(1868,15717068780757343856017412),(1869,1783478785128718412),(1870,562996686692458525),(1871,222854899623056136557652131844),(1872,563003286044188737),(1873,69824827506713),(1874,963883583378350217),(1875,1108016365720846471),(1876,30830929165428868883472390),(1877,459421593857802316),(1878,40133852299281),(1879,436895898468089885),(1880,436895898468065297),(1881,13745371881480),(1882,382835107062530056),(1883,309519165997544756920166334510),(1884,4058752127208035786803),(1885,14905532195049400811564),(1886,3837386685927331012676),(1887,1148555359906750654),(1888,69823350833181),(1889,69823350931504),(1890,103908211294240),(1891,69823350833177),(1892,8302034749398522790045),(1893,846777897163456659),(1894,391859901187923993),(1895,1842007985816510510),(1896,31131795439656287464644612),(1897,4612122914324849532953),(1898,179771359150084),(1899,309512213530320782689804173358),(1901,47834460495897),(1902,436884902143983641),(1903,68726725238869),(1904,391853304118059033),(1905,3837251556495415607321),(1907,1035941177416278183),(1908,279808000370424894123485380652),(1909,69827377856572),(1910,162179173105668),(1911,257522661627091286292695138308),(1912,90713736257556),(1913,4058752127208505663561),(1914,4685981954812607651913),(1915,382843355748802585),(1916,4169450606597887303728),(1917,222852783928994738480156295172),(1918,68723436593188),(1919,572024229798355023),(1920,68725584339012),(1921,200664764760108),(1922,68726725025851),(1923,3837359658831538552840),(1924,69826370871355),(1925,25691813696313195137073177),(1926,27203967239144242183143449),(1927,1116994423688986677),(1928,3837283095438514528281),(1929,3837206520499544596488),(1930,508942496182009897),(1931,68726725271643),(1932,15053106176229332729888),(1933,3837161480654375944197),(1934,68726724976693),(1935,14610393325660497461292),(1936,508942496182009901),(1937,572019281995948057),(1938,508967238012370989),(1939,108307734503444),(1940,4169459613798215843917),(1941,4501284810151336255514),(1942,436895898468458528),(1944,4612235519711716900941),(1945,1819524072808636460),(1946,563017029469773901),(1947,130683882998723660298043400874237402251268),(1948,1139540463197888669),(1949,554003234286264358),(1950,4685981958661636603942),(1951,33551012273072582468943916),(1953,702640713217327184),(1954,815244451555475517),(1955,468430992672546863),(1956,53332622876701),(1957,240187571441019951737509085201),(1958,4169432579004164341805),(1959,436895897461628957),(1960,14647097629632178044934),(1962,391835709247488007),(1963,140203907670214),(1964,807168341448865030987638505513),(1965,508963938873499696),(1966,6198790622437203173461),(1969,30830597097011191943839748),(1970,1819487788455018533),(1971,3652860698394811244615),(1972,4169450606598088564753),(1973,441403896880578610),(1974,572025878461669447),(1975,572025877991931983),(1976,37480242601799905253621788),(1977,12839492374438441771036),(1978,807167736690847856388574085126),(1979,68725584339004),(1980,2515254027570674695224633979879428),(1981,14610258207224705490976),(1982,88859885123832280323784710),(1983,123709890871453),(1984,3837138962656105013265),(1985,105011884302446),(1987,88255421988844984502124548),(1989,122112280913831813676417028),(1990,76473265944723366846775390),(1991,9408924964962526896304),(1992,1139510219983683612),(1994,2535578527135920332030199153934380),(1996,5963751411892368446702149406081028),(1998,1825632291587963886026666780180484),(1999,1159772156797833466235783947336243416435589126),(2000,391852204606300167),(2002,1148557007965823133),(2003,436899746759057433),(2004,9335137989765656199196),(2007,69825297096763),(2008,4501505510174121058354),(2009,8117378109642684366900),(2011,28110661603829374198628358),(2013,436896997912928321),(2014,468400752277233669),(2015,106113677860892),(2017,1148557007965921437),(2018,1148557005347880988),(2019,1139510219983552540),(2020,423364206113587226),(2021,21103259213192929372145870189560504326),(2022,9335065917328211517588),(2023,9334921795540850835480),(2024,139104395755684),(2025,15053115172981817532478),(2026,4021858607171692167176),(2029,2576173057811192995662985037332508),(2032,139100905013276),(2033,1783487578738401321),(2034,1139543212849496240),(2035,1639378441399410732),(2036,1783494178157273166),(2040,141569428867573553478963633728785825710084),(2042,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6414c89a11f3d 0x914124871d060a 0x81c00a8321064a 0x33ec2e782230002) (w 0x88e28b85390a76 0x14d43b8848b06b1 0xc5618c83170e32 0x14dc18bc5cf06b1)) (q (w 0x88c28b8319062a 0x194c36b867c862b 0xc6c3b943598e7a 0xa8c0d780c88967) (w 0x10dc12180750aa2 0x1f940658ff11efa 0x12cc18e83870732 0x1f543cd87ab0f4a))) (q (q (w 0x120c245848d0f3a 0x2054154840f08e2 0x3ec0868d9b1016 0x88c29a8517062a) (w 0x4341548a3c80eb 0x3f8c35287728193 0x194442687210e9a 0x103c4018809100a)) (q (w 0xec22f82470cea 0x12ac25a85510066 0x14d408680c9095e 0x145c0ca831b040a) (w 0x65418d8f77017a 0x145c18a853500ea 0xe7c04a80c50446 0x3266cd849080eb)))) (q (q (q (w 0x32e216805f08b9 0x173c16182d91f29 0xfbc0d883f68547 0x186c151c2a308e3) (w 0xa6c0f581ba891b 0x1d344de8177058a 0xe412388190e42 0x154401b803f0866)) (q (w 0x11dc3e287c1028a 0x165c2e285171fd2 0x324246861b0b9e 0x173c18b82050636) (w 0xc5403a85370b2e 0x2541cf822301f6 0xe628b80c51716 0x154470d84531f31))) (q (q (w 0x103c3d380df00eb 0x5c630e8170818b 0x16d42ec8193038e 0xd5c30587f1106a) (w 0xc00b830906c6 0x1f3c3ec8803018a 0x33ec40b87e308ee 0x145c29c853b0912)) (q (w 0x1f3c7c541938c36 0x12bc25581868377 0x6ec4048817081e 0x64c0028001032a) (w 0x14e429d8cfb0912 0x61e01c80950a2e 0x38e0b7814301c5 0xb3462b81731869))))) (q (q (q (q (w 0x3df41228249044a 0x1e9c00e8015002e 0x3dc43ec81c701c6 0x186c244881708ee) (w 0x14ec04a8cfb030e 0xb3a00bc5170a72 0x451e80e3885a 0x5ce40487ce82df)) (q (w 0xec22f8f87081e 0x12bc25585510066 0xec2a841878002 0x1f3c216805f1f0e) (w 0x40c38817147a 0x5c2da8170830f 0x33ec29c8489030e 0x145c04a80390a76))) (q (q (w 0x3d6200bc0950c16 0x51471385510866 0x4247db81950196 0x3dc43e7880f01f2) (w 0x14d428b88170fde 0x5c63e985048197 0x16d40b885d10195 0xd920b8c61b0b2e)) (q (w 0x5c416c80cb0ba2 0x32e46685970c36 0x185430d81871431 0x64e4d1889a82e3) (w 0x3643e787d900e9 0x5c45d18187147a 0x1d630a861b0036 0x102c0c9828311dd)))) (q (q (q (w 0x23cc2ff851700ea 0xd6c03a41938812 0x32c29b819305b2 0x238a065c51711e6) (w 0x23cc06588cd1f9e 0x1cac32d40cb81e2 0x65607c8fb68327 0x2541cf861d0195)) (q (w 0x25430580170072 0x1cf43728a14802f 0x6ee00884608197 0x226c49d8fcd120d) (w 0x7f4596840083d7 0x1adc10f42238676 0xb3e16c8702858b 0x62e0c8818b07e1))) (q (q (w 0x6ea0c8c1eb11c1 0x182c04a41bb890a 0xcc7c341eb8472 0x221a184c5510076) (w 0x12bc18443158676 0x1ee43dd87e30f9a 0x160028001021e 0x1bec36a82c70e05)) (q (w 0xc2614086a4821f 0x88c20282b11589 0x23aa111c33b03fa 0xd5e443831787da) (w 0x312401c80750816 0x14dc0f58239012a 0xd6e28b85d300eb 0xd8e0f781fd1155)))))) (q (q (q (q (q (w 0xd8c59682230f25 0xc5447a88eb110e 0xd6c30e88cd11c6 0x2542ff80391892) (w 0x5c0f580f10472 0x47c450439f8472 0x21d42da883c88a7 0xe462485170a72)) (q (w 0xe7c6e888e30472 0x1d21cfc239002e 0xb3423840758a2e 0x19ac40f42a38546) (w 0x315c10687210486 0xa8c1c183930ece 0x12bc7f488170f96 0x389474c80db0aa2))) (q (q (w 0xe7c62480390a2e 0x173c11c80950b2e 0xb6430d87b681b7 0x3ef4106c2c3059a) (w 0x165c2e7800501b6 0xe404a851700ea 0x7ac1cf82391892 0x3cdc2a8400586b6)) (q (w 0x1f640a18805018a 0x5c440d84770f9e 0x1d60c3861b1746 0xe403a861b0545) (w 0x374404a8cfb0a76 0x1429c85cf10ea 0xe611c839f0a2e 0x7400a820d0491)))) (q (q (q (w 0x173c29d88751ba2 0x2541cf80050a72 0x5c01c85170472 0x65429d40058472) (w 0xe62f5847e802f 0x41c29c40758bba 0x3161d88958812b 0x332206dc405080e)) (q (w 0x36c17282ef158a 0xccc5a9877281b7 0x348c10a817186fa 0x333a0f5c339030f) (w 0x40460e420d842a 0x7aa151c8991a46 0x3d7428b85370812 0x3d7407882a301e2))) (q (q (w 0x1ab44ac41eb92ea 0x101c17789588547 0x2aa4443435b8802 0x19720f5c1eb073f) (w 0x25d2238c2110d5a 0x1445c41eb83d6 0x1cbc4ac8790891b 0x348c19983b10e52)) (q (w 0x3c41a285ff042a 0x244415485368923 0x236c30589350b06 0x42c1b144b38a2e) (w 0x1f411b436393b2 0x1ab413082591602 0xbf41a289590422 0x182c1b1840507be))))) (q (q (q (q (w 0x12441a284b305fa 0xd6a259c1eb091a 0xa745ca877306fa 0x186c08685170a6e) (w 0xa7429b44e98c2a 0x13a449c8583122a 0xd1428b861b0c2a 0x12cc3058363119a)) (q (w 0xa760f5848d0922 0x124610886ad0cc5 0x2382259c54914d5 0x160c48b81870552) (w 0x14dc204860b1276 0x145c078829d1296 0x25d40f5848d068a 0x5c60b88336830f))) (q (q (w 0x5c20c3c18711c5 0x13c45444171842a 0x34fc083853111ae 0x182c29c80f1110e) (w 0x17fc3a185170a92 0x10120f5cf5d030e 0xea414ec959135e 0x25d2274c35b0772)) (q (w 0x17bc4c544f181e2 0x42c44e83bb0a0b 0x14e40788223116e 0x230469389590f26) (w 0x271a111c0050a2e 0xed46ea8d27135e 0xd8c274454b868a 0x88c2a58539068a)))) (q (q (q (w 0x61c2ff85170c16 0xdcc4d7422383d6 0x17bc4fb8401033a 0x64408588b50776) (w 0x7f41a2814f01e2 0x37544d741919276 0x64429c43639c7a 0x7ac11188cb0966)) (q (w 0x238c0c380050a2e 0x1ca41858b1e830f 0x41c44341919a72 0x88e5f38d9683d7) (w 0x23cc1b9c38f0ee5 0xdc2a844b3919a 0x339c0ae859d8f4e 0x168628b81e701ee))) (q (q (w 0xc720b8c17111e5 0x120c23b46378e32 0x14dc00d8fa70b42 0xc9a2d0c9750a2e) (w 0x145c07b813f0b3a 0x194623b88870b3b 0x3c400281711171 0x145c29b840912ea)) (q (w 0x1a8e044887082e3 0x339c0a9880b036d 0x194425784ab0aa2 0x145c29b801b030e) (w 0x2c720dbc975110e 0x3ddc34d837d042a 0x25d407881b71e2e 0x3d7428b85370812))))))) (q (q (q (q (q (q (w 0x5c41898005139a 0xcd4398865e82e3 0x1dcc45c821506fa 0x3c400281710916) (w 0x145c29b840912ea 0x2a6418e417191e6 0x6de34d876f0e32 0x102446684b3071e)) (q (w 0x145c0c381710a6e 0xdfc1c587e482e3 0x5c60b888f28967 0x235a2cec59d08ed) (w 0x1dba328c891020e 0xe46d047538c6e 0x28545de86e50dc6 0x168201cc7570e7a))) (q (q (w 0x3f1a2d0c6070c02 0x221c2d085390202 0x5c60b881870a2e 0xcfc0c3c4090419) (w 0x25d40788537091a 0x14e20b8c1710a2e 0x41c46d420d873e 0x42c44245a1912a)) (q (w 0x8323aaca891102 0x2392106c51702e2 0x233447585830552 0x145c0b885390a6e) (w 0x219a0b8c60b041a 0x2f4a106c64309ce 0x4142ce42a98906 0x186c0b885971d26)))) (q (q (q (w 0xce40fb80da8b3b 0x221c475859d11c6 0x22840b885cf1eba 0x70c0ac477191e6) (w 0x1dc42e988f28f57 0x17442ce477182e2 0x25fc4438fc511c6 0x182c0b885b50ee2)) (q (w 0x1dc630588ea8b3b 0xef45638aad1c59 0x108c08f8d110756 0x4dc2a88e1b11da) (w 0x22e42c188e50a2e 0x21471a47af800a 0x47c0f887af02da 0x1445c89cd1142))) (q (q (w 0x1ec610a8d528f5f 0x16740b885d30f5d 0xab46ab47af8ee2 0x8b424b825708fe) (w 0x64445c44978b66 0x125a0c8c5ff000a 0x3c0bf864d00fa 0x45c091832d02c6)) (q (w 0x289458f87270322 0x262c0c18777075a 0x23cc3fb87571f8a 0x17fc00288b9139a) (w 0x167430581710b6a 0xa720b1c7af0ee2 0x5fe1ad83a7076e 0x9c20b1c1631199))))) (q (q (q (q (w 0x368a0c8c2e705e6 0xf444de429d827e 0xfdc1f8830504ea 0xe340858a79064a) (w 0x3b6c0b14497838e 0x4fc3d5459d910e 0x22840bf88e28e4f 0x18c445089dd1172)) (q (w 0x1dc40bfc005132e 0x7c445047ab8b3a 0x154421683ec8f5f 0x1ece28b80c9028a) (w 0xc1c00e816f0f4d 0x1ecc29d831f064a 0x173c1c7861b08ee 0x16743d585970a2e))) (q (q (w 0x5be0b881630ee2 0xb544258fe70df5 0x3dc41b28835096a 0x16d42448b190bb2) (w 0x23b21b2c8f30b2e 0x116c2158de90196 0x160c26788e506ca 0x17fc0b788f30c9a)) (q (w 0x1eac3d786310b6a 0x5be0b887710b3a 0x14ec18f840d06c1 0x11dc28b80e30192) (w 0x5bc45040c98c36 0xd860fe88e282df 0x125a1b2c59d0ee2 0x32451e44978c36)))) (q (q (q (w 0x2194192801d0c36 0x165c28b8365071a 0x5bc2e881630216 0x13a447940c982e2) (w 0x265c45c836591c6 0x5bc2e9859d000a 0x174424b80c902e2 0x58c0b8859702de)) (q (w 0xf0468740c991ea 0x5be6d5888682c7 0x7046f241718192 0x25d4078863f092f) (w 0x18c43a185490a62 0x28ec264862e8b3b 0x167424647ab977a 0x144cc8955026e))) (q (q (w 0x3efc27447af829e 0x22e40a7899911e6 0x17142e388e3000a 0x1ebe06481710f5e) (w 0x16764aa81370b39 0x28923d9c01d014d 0x39ec3bc87130562 0x31a3dac6af09f2)) (q (w 0x113c3cc40c78b8a 0x14dc06c801b0906 0x153401e89750c76 0x23323dbc9550a2e) (w 0x16d447988a11f4a 0x3243db85c70b8a 0x32464287b68f77 0x3f2436286708f7f)))))) (q (q (q (q (q (w 0xc141c589bd02ee 0x741908801064a 0x3aa43e08d9b0a76 0x3dec2548bc50f3e) (w 0x23140ea8cd90286 0x145c2a6803d131e 0x170c2db85b512aa 0x31c00287b70b8e)) (q (w 0x145c2a68955007a 0x3243d787b70f76 0x133c23747bf8f7e 0x10242a684230c82) (w 0x239404685170a76 0xf4063817503aa 0x1eec28b854d12aa 0x1ebc3df81710f6e))) (q (q (w 0x2c5444340c78192 0x23340fe80da8f5f 0x261424688eb11c6 0x1eee0638171000a) (w 0x3e723dfc74b0b45 0x1dcc3b7848b0e96 0x36405d8109072a 0xf40a785390a6e)) (q (w 0x2ee4aa85170a9a 0x2b1c39e86e50cf5 0x85468888ed16d6 0x160c47288a10856) (w 0x114c00288b90846 0x23ac2e98005139a 0x233405d85170a9a 0x145c0c385368177)))) (q (q (q (w 0x12342788005139a 0x5a229c8cd02e2 0x5142a68425030e 0x160c4798fc511ca) (w 0x23ac4aa848d0a2e 0x31c3dd80bb08a6 0x140b889cd0192 0x95c1578052830f)) (q (w 0x2894007807d045a 0x48c479898b065a 0x255409b8187022e 0x1428b89cd091a) (w 0x5c405d84530b6a 0x14e06480c70f76 0x145c212827d002d 0x14c46640178b7e))) (q (q (w 0x7413e80a680a7 0xc7c192853b060e 0x23aa05dcf770a2e 0x42c0bf40c7818e) (w 0x61e063817100a6 0x5c4063887502fd 0xd841b2417f830e 0x5fc00289971172)) (q (w 0x14da0bfc171018e 0x109413e81879fd2 0xb4c7fa42af8a2e 0xb4e0e883f707e2) (w 0x7ee0f881fb10d1 0x4343cf82af07d9 0xe3c7bb80bb01f6 0x12cc16940bb807a))))) (q (q (q (q (w 0x8bc1e142af989a 0x17bc329898b0d02 0x10ac169c8ed0e7a 0x108c47988a111ca) (w 0x1445c85830216 0x255428b854d0176 0x31c0b8817f0192 0x1ecc192436180a6)) (q (w 0x23cc16988a086cb 0xb4e21183ed0856 0x16fc183827d07d9 0x2ec24682d314f2) (w 0x5c406489550a9a 0xd8429d8539018e 0x14e029817f0a2e 0x23d205dc5c71169))) (q (q (w 0x1b14380405380a6 0x3263548d86818f 0x1c820b8c61d00a5 0x11da0bfc5bd1ece) (w 0x2f647248ce70952 0x18240a881050c82 0xd8609f888a85a7 0x9f439086691d51)) (q (w 0x12c401e814306ba 0x14ec28b854d0f06 0x25d44aa85cf0b7a 0xd7602985170e92) (w 0x2ca229c17102dd 0x982059c1950f4e 0x65610a8dd5135e 0x2ce08480f90165)))) (q (q (q (w 0x23ac0f78aeb0b39 0x144c2848d03fa 0x65207cc17108a6 0x45c091800f00fa) (w 0x255409b8de509e3 0x1d0c2a485310c62 0xcdc12983fc8cd3 0x205c5b48c668f67)) (q (w 0x21a42de85350856 0xecc5a589791366 0x12c415387b306fa 0x153459f80550112) (w 0xf2c09b8f3502da 0x1d244a9835d12aa 0x3e433480530a2e 0x114c002898502e2))) (q (q (w 0xd8c479435d891a 0x144c280f906ba 0x1234278848d08a6 0x238c0028453130a) (w 0x260438540f9919a 0x103474f435d91b6 0x3dc08287a686c7 0x13c6364878488a7)) (q (w 0x1182334cb8500a5 0x6ec7ed47b3890a 0xd8c05985371d32 0xf433b83d50e9e) (w 0x255406c86690a9a 0x53c02985171d1e 0x1622059c0f902e2 0x152429880b30c62)))))))) (q (q (q (q (q (q (q (w 0x5fa059c44d0e86 0x3f6a0bfc5170e92 0x2e141ea8143002e 0x125c32041bb807a) (w 0x122422781bb0c62 0x14c405989750a76 0x145c2a687430a92 0x3e40b88955026e)) (q (w 0x2ce246833f00a6 0x12244aa81bb0a99 0x3c44ba85170a76 0x14ec2278cd900a6) (w 0x5c42a680b301e2 0xc5c059c0f90a2e 0x125e7a283f28377 0x5dc27681bd0172))) (q (q (w 0x1f044128cc707aa 0x12a469a87ef1d52 0x16dc6f281c10c82 0x18c465987b70b86) (w 0x152429880d90376 0xf409b8c2b0e86 0x5c44aa85170a9a 0x123419f805301f2)) (q (w 0x397424b40b98166 0x331c1ea87890d9e 0x70432084a91d52 0xc5c31885b71bca) (w 0x2e44ba853b0912 0x30ac3a185490a62 0x145c2a6803d026e 0x14c07c817112aa)))) (q (q (q (w 0x2e6059848d067e 0x160c479896b16b5 0x12c47548cc311d6 0xf543a3874f0f12) (w 0xf42a48b850cee 0x14c4aa85170a9a 0x22820ddc4890b6a 0x25d429d81bb1966)) (q (w 0x2cc05c80f1023e 0x14c07c851702e2 0x14c6dc88868167 0x1eba059c0b301f2) (w 0x2cc46640b982c6 0x3e613f831c8167 0x19320b1c39f0a75 0xc1c0bf41bb89ea))) (q (q (w 0x1b2437e417f84fa 0x4343cf8fe884fb 0x123629d853701f6 0x17140bf813f06ad) (w 0x12343a48f350b7a 0x153401e8b3f0962 0x43450d417f8a2e 0x14e46d28faf01f6)) (q (w 0xf4153817f12f2 0x254c4aa854d167e 0x2cc02985170e92 0x1184351417f82e2) (w 0x1cc0fd848502da 0x53c1ea82af1fa6 0xa4405041fb8b06 0x3f8479c81a30946))))) (q (q (q (q (w 0x7ec042808911c6 0x22840f885b502da 0x3f4c03987b283e3 0x7c44cb83d5055e) (w 0x1e9c3d6858311ca 0xf43ce87a50f3e 0x3c407d810b021a 0x255409b853b0a9a)) (q (w 0x2cc02980050a2e 0x5fc479814f02e2 0x238c0f78de480e7 0x14ec0ba80f11332) (w 0x171c4aa88a1026e 0x14c40a7807311d6 0x143a185170a92 0x145c0b181710166))) (q (q (w 0x3f6a039c0b30626 0x58e2448a7707aa 0x5d64b586a90325 0x145c2a6816300a5) (w 0x22520b1c0b302e2 0x58a0f8c89902ea 0x145c2a6844f19b2 0x2cdc3c4416382e2)) (q (w 0x2c3a1abcf3303f7 0x3dc440b83570716 0x22921abc4310912 0x23dc48a89111a3e) (w 0xd5c7dd8ea8891b 0x51400b8fe086af 0x7f42a68a410286 0x25540b1899711c6)))) (q (q (q (w 0x5c402980050a2e 0x5fc47980730b6a 0x1524298844d0b12 0x58e1f680178e86) (w 0x16dc2448c2b06ad 0x23ba1abc03d0b8e 0x125e47188f31a3e 0x8c42538d830269)) (q (w 0x23944768ea90f2a 0xa8411446698846 0x10c46618f3d1a6a 0x3c24b86f30cd2) (w 0x7bc6f2811d022a 0xf41ab899711c6 0x255445081370a9a 0x58c47585b70b8e))) (q (q (w 0x145c2a48531002e 0x14c3c080050e86 0x12240bf81710166 0x5e0b8816f00e6) (w 0x3f4c38c81b50b45 0x102c7478fcb06c6 0xf46cd80fb0a6e 0x1ce28b85390a9a)) (q (w 0x21dc3cf87a5055d 0x15340f689dd007a 0x42c0868de51156 0x167409b80f101f6) (w 0x1524298895512ea 0x58e28b80b30e86 0x265a0b7c4f30de1 0x160c4758163141e)))))) (q (q (q (q (q (w 0x144aa807311ca 0x254443817100a6 0x22e428b80b3002e 0x9ec1054005800a) (w 0x121422d4017863e 0x1ce665868080a7 0xbe3318d51005d 0x25645581011121)) (q (w 0x145c4aa82d30a99 0x58e0e48a9e8167 0xa9c0b8c28117f9 0x6d62448f7082ff) (w 0x14e2114c5ff16fd 0x84456e42af8b8a 0xd5e36d867c85a7 0x1c3a0f4c1e91565))) (q (q (w 0x1f400744978dc2 0x19a61e08b428b3b 0x9c2351c6b704e1 0x14478479595ba) (w 0x36145b287948f6f 0x97413082ab144a 0x1eee10a808d0f2b 0x16723e1c1f307f9)) (q (w 0x1ca43a2459d810a 0x19723e2c2150666 0x2b1c19b47cd9562 0x8543ca47d3823e) (w 0x144e289859d0f2b 0x2ac22cec6c11b9d 0x1f6632f865d0056 0x1f6e39287290666)))) (q (q (q (w 0x14c43efc21513ae 0x1cdc4eb47ed8f6e 0x1fde34e8eb68fe7 0x1ff628b82af11e5) (w 0x16043e288eb01e2 0x3a3e2c7b70fda 0x464450480190c6 0x32cc47a4119801e)) (q (w 0xed476541198232 0x200408c88e3001e 0x1fc043858111d6 0x8543e287950fe6) (w 0x46646687b70fda 0x1e5638184ad0df9 0x1408c834111e1 0x1f162108a228233))) (q (q (w 0x23323f6c2bb0785 0x104c33141198232 0x194c69b47f38d56 0x144e19f85129003) (w 0x1f62403c5a50bf1 0x1f7a40ecd2316ca 0x2ab41ab47df8682 0x207e395875b04e2)) (q (w 0xf0c0c886df06b9 0xd763798765075e 0x208638984690cb5 0x208e10b84170cc5) (w 0x3342412c01d13d5 0x19ca415c217082e 0x8da416c45d006a 0x2c4447a483d8556))))) (q (q (q (q (w 0x215630e89549083 0x26f2432cd510345 0x21524d0c5cf0b7a 0xdf45e049b3827e) (w 0x271e78186a4937f 0x190a4ecc6091299 0x37424eec1e509ce 0x13f42104a0f820e)) (q (w 0x1b74356870e9433 0x2a663cf8ff494f3 0xfda554cf750c75 0x1c4a558c1e305ba) (w 0x2e144714add89f2 0x16144434b1991ea 0x2cb60838aec963b 0x2d0e44385850f6d))) (q (q (w 0x2d0c4718ecd0231 0x2d1e1a589d49687 0x1edc47588871082 0x3b4c47548418232) (w 0x238c5a181191082 0x2cc41ad484191e6 0x7bc598840686b7 0xd6e0f7835a9687)) (q (w 0xd6c1ef82e50809 0x1ce39c807286b7 0x23aa5a5c2030645 0x25344764b53963a) (w 0x2d9e3048b5b8a2e 0x23945b4c587110d 0xd1c5438b6716ff 0x2f061a38e6a972b)))) (q (q (q (w 0x2d4c5ca87b71082 0x2e564d987b71082 0x23ac5fcc58111c9 0x21045ca8bc097fb) (w 0x7bc1ad48418f6e 0x2e562198e1886b7 0x82a5ffc60912a9 0x307618f83210716)) (q (w 0x176436388371ce1 0x79c0ac4c23836a 0x30d62f78de89857 0x11fa624c3d51985) (w 0x1d64633c4f509fa 0x27aa659c96b10b6 0x4c192436586ca 0xd5413d8be4998f))) (q (q (w 0x333e54388ec9997 0x25341cf8cd18696 0x4643db83130a2e 0x161c4724d0b8c3a) (w 0x221c68587b71a1f 0x162a685c119020e 0x347e3188549089a 0x14ea69cc5171c35)) (q (w 0x33444434d3f86c6 0x197c1c68ef09aef 0x14ec29c8409036a 0x1d9428b88ed0ca6) (w 0x210468586130c32 0x50469f41b58232 0x2d4c0da8d390276 0x1edc28b86190c26))))))) (q (q (q (q (q (q (w 0x3a4c6bb41b59a16 0x1edc28b81b5129a 0x334468f41b59a16 0x6d44ec87b70a62) (w 0x342c74941b58a2e 0x6d63db81b516fe 0x34e2420cb7f0f6d 0x3b345a94cd1827e)) (q (w 0x221a685c7b70232 0x162a5a3c8f5168e 0x342c3188b47029e 0x1edc2a48531089a) (w 0x1dea0dac841036a 0x3b340da48418786 0x17746d041198232 0x1d5c5de80390196))) (q (q (w 0x32e08588b48073 0x2d9a0dac58511d5 0x8e44638e6b150e 0x231e5bf8b530e86) (w 0x39ac5a9c6091b55 0x2dfe635816896cf 0x2d9c635c34711c5 0x290e2158a4296cf)) (q (w 0x231c5b38bfd0c3a 0x231e6358ccf1cd6 0x101c20082ad1395 0x130c25d864c96cf) (w 0x136026844898d7 0x342e4438349199d 0x23ac4508fe11bd5 0x27646874d1f8e46)))) (q (q (q (w 0x6d468588870a2e 0x1e42685c8e3110e 0xd243a24d399d06 0x342e68588871cd2) (w 0x1d5c3c784c91779 0x1e441b887348993 0x11fc13885a50b4e 0x26945f4877b0d6e)) (q (w 0x238a1b8c7370eae 0x26b446645a79a16 0x34fe1da88cc935b 0x2a424ecc9d911d5) (w 0x73c0ac4a9183ca 0x1c4a6bec13f1aef 0x19742348a7505ee 0x361635486530cb6))) (q (q (w 0x169c6c6c1071af9 0x36ae0f28dba9b2f 0x365c6e9cd611199 0x36161898d849bb3) (w 0x337432e85eb1bf9 0x194c6f2c6a91b26 0x15242988d850b16 0x2c9a6c2c313029e)) (q (w 0x3f8a6f4c4230442 0xc147be82490fae 0x25540a0866513f6 0x102429d4deb80e2) (w 0x37ac101865f1c33 0x23ac2c088e511de 0x361408385170ca6 0x23926c2c8b90c3a))))) (q (q (q (q (w 0x184c1b14deb9486 0x4ec22e8deb0c32 0x10ac0388e1b0282 0x145c15a88ed11ca) (w 0x37646e988b91b0a 0x29d215ac5a7118e 0x2d5432d865d0772 0x3c46be48c78d52)) (q (w 0x23346c2c3b51a56 0x365c15a85a70e52 0x37ae08087269bb3 0x376415a85a71a3e) (w 0x347e0c78846856b 0x39fa6ecc4c908fd 0x349c4ac8bbd0992 0x238470fcbe91316))) (q (q (w 0x365c15a8d3f1ac2 0x36346c288e09b2f 0x169c6cb87290e6e 0x4fc70d4d85856a) (w 0x25642ee8dd89b2f 0x37665f4898b11d6 0x349c6ec87271fc1 0xad42d3810711ea)) (q (w 0xcf446645a79b0a 0x39a42d38dd28e4f 0x1ad43bb42b5856a 0x1b941e183708b4f) (w 0xdc63298ce50dc6 0x309a15ac2b511c5 0xa244ac4d2789aa 0x7bc4fb89a50802)))) (q (q (q (w 0xd244434d858776 0x238c6e98d8d0e8a 0x1a5c6f288ee9bb3 0x23b42c0865311ca) (w 0x358445c853111d6 0xad46ec8745068e 0x22e43488bfc9bcb 0x37643a283471bca)) (q (w 0x22f26ecc8e3056a 0x20826f2c8830b0e 0x23d2410c6a905fa 0x23ba5a9c73716a6) (w 0x1c9439188c7918e 0x39343458347067a 0x231a713c3471172 0x2332463c2390626))) (q (q (w 0x1c8c34588c7017e 0x383205fce4d0e4a 0x2d4c5fe48219042 0x22e441088ef0d12) (w 0x389c72687250a62 0xad46ec8d0b017e 0x1b6438840bf91c6 0x208636c8708856b)) (q (w 0x29d421083b91c0d 0x1aa432d865d005a 0x2fc3db48c78ca6 0x2fe05f88f094eb) (w 0xb1632d82c50cbd 0x2d4e20b821d0cbd 0x874685ce070841 0x389e52689a49bb3)))))) (q (q (q (q (q (w 0x14e45548d9b1029 0x1d1c3bd4aa98a2e 0x16dc75484b10f06 0xf455485b50b86) (w 0x145c3048a2912aa 0x11fc27987129c5b 0x196c3ac8c7d0826 0x38b42c188ea9c6b)) (q (w 0x14c418988c7110e 0x279e36d89e69c7b 0x31bc63e4e4d9712 0x2e2463e89e69cbb) (w 0x38f472fc3a913cf 0x398e5cb88bc9c7b 0x39a647786951171 0x38f653a80bf1c7a))) (q (q (w 0x39c644e8695115d 0x39de2048ef10cbd 0xc5e4438e2d062d 0x2392716c9af04bd) (w 0xea45568e2d011a 0x38f41a283170772 0x1cac71a4317910e 0x38d63548b5518de)) (q (w 0x231a18bc31711d9 0x1a544a34e3d9c6a 0x1cf470f4e7b9196 0x38f671e8e7b1c3f) (w 0x3a0c5c486e51b81 0x38f472f8e7b1cff 0x2ef42d287aa9c7b 0x1eae39e8e831316)))) (q (q (q (w 0x397e2a4863111ea 0xd1427481fd0f55 0x1eae2a48e5f1346 0x1cf44d1c6e50cf9) (w 0x97c0468653122e 0xea45c489af155a 0x38f41a287ab0772 0x26723d5c3130a62)) (q (w 0x2d541d48b8918fa 0x1d5c34a893d0d52 0x7f45258932933b 0xd141ad84e9115a) (w 0x1eac4a0899d1186 0x29d428b8887062e 0x37644684317817e 0x1aa471a865d0cb6))) (q (q (w 0x13a618b85310ca6 0x1eae46d8695116d 0x2fc53a84e91cd1 0xed44f387aa89d3) (w 0x2fc53a84e90752 0x85440044e9862e 0x26bc55682588f57 0x194c6ea821505a6)) (q (w 0x8e4466899f133b 0x24f2274c4e9062e 0x230a4f3c6951c6a 0xcec1da89e70f76) (w 0x13a4449890f11b2 0xc5e18b80bf14ea 0x197432d83b51bb1 0x13a632986a9118e))))) (q (q (q (q (w 0x196a463cccd118a 0x34dc35482171a16 0x23bc29889e78ca6 0x125425f850c9a17) (w 0x1c4c38581fd03f2 0xd1435489b7080e 0x342c6cf889305fa 0x113434c8693118e)) (q (w 0xbf47264d0b8a62 0x342c47688ef1bb3 0x113434c8693118e 0x2fc53a8531062e) (w 0x42401e8f62862f 0x28a44aa863b01b2 0x171c30485170a72 0x230c34a893c8213))) (q (q (w 0x105c10b8d5294eb 0x222c71a88949a17 0x22f471a88c49c7b 0x3a2424a87129c9b) (w 0x101c0fe86a9136e 0xd1429882fd13ee 0x1a1c71e8e4d11de 0xc5c05f80050d1e)) (q (w 0x38b415b870a9c9b 0x2e2472fc6a91c5b 0x22bc24689af011a 0xeec1d48765113a) (w 0x22f474388c0891b 0x23940468e5e9d1f 0x254463e855d1d1e 0x123400283a91712)))) (q (q (q (w 0x39343328999110e 0x2fc00286870d1e 0x26bc716448d862e 0x236c4c0808d1712) (w 0x234444288b7130a 0xed41d48765091a 0x14343868f1c9a 0x28e2246c317017e)) (q (w 0x26dc5aa85b50e56 0x1a3400249858d52 0xc5e18b848d017e 0x8d2246c2391e1d) (w 0xc1c0534a39801a 0x239471a88ee9c5b 0x277c70887989c9b 0x38442e885389c23))) (q (q (w 0x387c4a84e118a2e 0x4ec7084e1f91ea 0x387a708c1590282 0x26cc0028e4d0de6) (w 0x39da70fc317017e 0x5d2726c9df0ca6 0x145c4ef840917de 0x254272fca8917df)) (q (w 0x397c46680051c9a 0xed41dd8a8906fa 0x2a2618b80bf1c3e 0x2e2270fc2971a3d) (w 0x279c726c70b0db6 0x236c46c898105fa 0x2fbc47749e78eca 0x279c08380050d26))))))))) (q (q (q (q (q (q (q (q (w 0x1a64349868d118e 0xc5c29880bf000a 0x29ea18bca89089a 0x85440e49e7839e) (w 0x113429888c70672 0x143498699076a 0x2fe5448317017e 0x238a18bc6d908fd)) (q (w 0x2ab44d140bf817e 0x28aa40ec73d04e2 0x268e23f88c78826 0x14da15ac4f30569) (w 0xd3454344f38b6a 0x1ac635882709457 0x5143d28c571425 0x4345878bff06fe))) (q (q (w 0x1b6421d4a8981f6 0x2fbe155870a8877 0x2fba5ffc6e10e11 0xa143894bef856e) (w 0x22fc32e84691cbf 0x3374705865319ba 0x36445aa44698ca6 0x364635487230e4a)) (q (w 0xd32705c1d91155 0x1d1405f83e51a1e 0x397c32e4e8f9b22 0xa1432e4e5f917e) (w 0x3a3c4784285917e 0x1d642f2877c9d1f 0x1e0c1e78b369d23 0x285c22e4e998f0e)))) (q (q (q (w 0x19747038dfc9d3f 0x1aa45aa872b0cb6 0x11fc25e87089d6f 0x17dc2f28b1f0dbe) (w 0x23d445083c3075e 0x2fc1f28ecb8d52 0x2fc4ba8b0f0216 0x113475b837d0b6a)) (q (w 0x6d41a64ed98a62 0x364c05f83e51db2 0x3a3c4668d910e8a 0x1d1c33b4e8f91e2) (w 0x1cac3a38b7e8cef 0x3b663d284b296ff 0x161c49a8d7d1129 0x1dea76dc9110b02))) (q (q (w 0x1d6c3514ec59d8a 0x18fc2da8ec48d47 0x23d4762c75703aa 0x182c76d80bf05b2) (w 0x16044ea893a9db7 0x53c05f83e5069a 0x3a3c76d893711ca 0x23942c3839e9db7)) (q (w 0x1ad42fb87769dcb 0x3b6e7728eda9de3 0x41c772ce93017d 0x24f26f2cedb1bca) (w 0x1dec3a38b7f1d32 0x39d41b2837d0716 0x145c52785c30b6a 0x79c0ac813b0282))))) (q (q (q (q (w 0x3cca1b2c609017e 0x1e0c3c38e4f102e 0xe2c3bd874716fe 0x170c16c83f706fa) (w 0x293c1b28e750b6a 0xd9605f860903ce 0x293e3bb872b117d 0xd9645c836516d1)) (q (w 0x23925b4c4d517a5 0x3b9449b436586ca 0xd967478de506ca 0x24dc45c8a89017d) (w 0xd966f28365020e 0x2fc509c2d91425 0x379645c8a8991de 0x23b2727c48717a5))) (q (q (w 0x39d635f86c119ca 0x2ca74cc05b02b9 0xd9446640b38c12 0x3b6e038815e86cb) (w 0x1a5c67286bf1ab9 0x3c3e05f8f0389c2 0xdf41e581d507e5 0x39e44a089a51476)) (q (w 0x1c0434d86bf1486 0x138416c8f0f0e06 0x182c05f88ef0d2e 0x15741b8889c87e7) (w 0xdc44a688c286e3 0xfcc465860b0a2e 0x1c40ec815e86e3 0xf942c28a2a87e7)))) (q (q (q (w 0xdc449d8a2b817e 0x19142d3847e9e1f 0x1b8c47580390c46 0x1d5c39c86531956) (w 0x1dfa2d3cf0f06e2 0x19161e1877b0d46 0x145c749894d1125 0xaec61a46a3817e)) (q (w 0x1a8c2ff8a1519da 0x1a8e39b88eb0b0a 0xf12787c5b512e9 0x262c72383c586d2) (w 0x17fc6768f0f0eae 0x2fc1f286a316b6 0x23ac2c2839e8d47 0xdc42d388f50d46))) (q (q (w 0x169e50988ee86e3 0x23aa351c61d1299 0xb12544c3711512 0x28ac54442c58842) (w 0x28ac35188ec9457 0x23aa1b8c3710a2e 0xdc445c45a78b4e 0x1a8e02f8a6686e3)) (q (w 0x1e22515c60b1485 0x17c1b14a4387aa 0x2d6e16584b29513 0xd9474783711199) (w 0xdc62f7864486cb 0x3ba2676c36511e1 0x26c2524e478d86 0x1ad420985f709f6)))))) (q (q (q (q (q (w 0x13ee102831c894b 0x60208ec11d0d75 0x16bc29745ad8b5a 0x17c123452f81da) (w 0x17de3158e1c8b5f 0x2df235dc51d1c85 0xce40ca4b7d8d0e 0x36e19c80da832b)) (q (w 0xd6a3ddc33f0f75 0x1844684435b868a 0x2d621680b49c3b 0x2702216cbb31c41) (w 0xdc2c64e218782 0x390e1cd8e9c8b1b 0xd724cec3391339 0x324c23f435d8782))) (q (q (w 0x9c45f4877b0616 0x1b943ab8739144a 0x36fc47a8cab0dc6 0x3832649c3650ca6) (w 0x221a6dfc7450e4a 0x2752706cd0f1dca 0xc4c4768cd11412 0xd946498e0d11ea)) (q (w 0x3a3e14086fc9927 0x36fa74ec2b104e1 0x3c3e1a18ee98a62 0x3ba2797c4bb0cf5) (w 0x282405f85a7089a 0x3b9458e8ee50626 0xd946498e0d1172 0x1dfc3ad86b08b4f)))) (q (q (q (w 0x324e1e186b18ef6 0x263a774c2151a6d 0x31466288f3780ea 0x3b3605f8ecd1199) (w 0x2d1a79ec34b110d 0x57a5a3c5a71d9a 0x3d060f18ecd80da 0x2b9a7a2cdbf11dd)) (q (w 0x145c475853b08a2 0x2fc08c8ee5163a 0x1f7c2d38e0d168e 0x14c42d38e0d089a) (w 0x16d4395877c8233 0x46608c88f08b4f 0x16d420481930ef9 0x1c2436d8a248327))) (q (q (w 0x87421084fd1c0e 0x1aa43298cdb0cb6 0x2d1e3d28f6495cf 0x1b52703c1d902b1) (w 0x81c19046d5953a 0x7840f388809c1b 0x221c05988f49dcb 0x161c7a9c11911d6)) (q (w 0x23d47878de49eb3 0x3d4c7ac836511d6 0x120c3cc4de591e2 0x162c36f8d788f33) (w 0xeb41948c710cc6 0x14c43548b5513aa 0x36dc2644c718eae 0x1cdc477847f05b2))))) (q (q (q (q (w 0x79c3ab8ef11392 0x2fc08c87af110e 0x33b42a48c7119da 0xd0c3a249c99bca) (w 0x379439b8ced1392 0xacc1ac49c99172 0xab42d2879298e3 0x1aa43da870b0bf2)) (q (w 0x289436f8d6512d6 0x23c22d2c75716aa 0x1b8c65547b59392 0x1ed447549c98ca6) (w 0xb6434b82488f6b 0x239445c88ef00e2 0xcc410185811412 0x2fac1e08c290e5e))) (q (q (w 0x1ebc18985ef13de 0x1ed408c80bf01e2 0xd963da858506ca 0x23823dac10b1141) (w 0xd9447840cb8196 0x259e79d896686cb 0x39aa614c39f0231 0x32ae1b28c290696)) (q (w 0x343c28b89d9199d 0x32ac61483650696 0x2e21a5cc290b0a 0xd2c1a0811901e2) (w 0x1eec3ef40b986ca 0x2e41a583650a62 0xb2c3f340b991e2 0x3bc441f411985aa)))) (q (q (q (w 0x277c0c985388697 0x1a3c49941938a2e 0x1a3c46243659182 0x1a3c4a047bb8d0e) (w 0x335473147df9196 0x3eec514483f972e 0x16dc75448c58a2e 0x153c01e8aa90b86)) (q (w 0x28a446289d98a2e 0x277a462c5170c12 0x231c23f8e910196 0x232c34c89170876) (w 0x22fc145865b0812 0x336c32980b9000a 0x12c453740cb8d52 0x145c3048a291f1a))) (q (q (w 0x2aa63be8747017e 0x268e329843b1345 0x1c8c3ac843b08fd 0x1aa4279877c8877) (w 0x118e23185aa89e7 0x140c51286df0e11 0x1aa43ab85a516aa 0xe3473b89de8b4b)) (q (w 0x2c0406545ab8216 0x32e32986a9050a 0x32c145872309e5 0x102466d8517117e) (w 0x32e35486530cb6 0x25ac614c72306ad 0x14dc51285b517de 0x194c32d8409130a))))))) (q (q (q (q (q (q (w 0x1a644864cab8d52 0x145c65580ca999f 0x36401e879899ab 0x17fc2a7854d0c76) (w 0x14dc00d84090506 0x11344c785b50a72 0x335466683650fbe 0xa0e05c80050a2e)) (q (w 0x1d6446089a3199d 0xa2c2798aa90e46 0x336c33286f304e6 0x196c20485370b6a) (w 0x145c00286a90ca6 0x2032145c0b90506 0xf44508ea90782 0x4245ea85c30a9e))) (q (q (w 0x16d433286091452 0x23ac084c5170a6e 0xa0c32d8409089a 0x1aa4329828b117e) (w 0x203634c88b88f33 0x194c32d84090212 0x42605c80050d52 0x1e640848ccf1181)) (q (w 0x14329828b117e 0x42614186a90172 0x12c433389d911b1 0x1a3c45c4283800a) (w 0x2e4002810911da 0x17742f5883a8213 0x1f7c281898f0e12 0xc5a145c6a9199a)))) (q (q (q (w 0x10ec38487770bba 0x196c57384130a06 0x14c414586530196 0x42435480b9000a) (w 0x194c6c78cda8197 0x3a1c1608ec28517 0xdf4354828b199a 0x140c6a58e86862f)) (q (w 0xc5c6558a25199a 0x1aa408480cb130a 0x2e400280bf0a2e 0x32e05c80051cd2) (w 0x4260c88a5b1039 0xc5e33288c511d5 0x14dc2da898f11e9 0x196c204843b8a2e))) (q (q (w 0x33623ccc6a90ca6 0xc5c4758a2908aa 0x1e6446680050a2e 0x361a18bc0b9017e) (w 0x20823ccc6a90bde 0x17ac210847f0a06 0xc5c3cc8cb30bba 0x194c66d865b042e)) (q (w 0x32c05f83e50a62 0x3b2c4d243178d52 0x196c39288f5131e 0xf942ae843b0812) (w 0x2c4a21dc0bf0d52 0x10ec47547998b6a 0x22143aa8e108877 0x2a2c38947df913e))))) (q (q (q (q (w 0x784410c3f70582 0xd742da837d113e 0x23847d988d7134a 0x1aa405f87650876) (w 0xa0a1aec0cb0de6 0xf5466c878908aa 0x1428b86091452 0xc92141c0b9017e)) (q (w 0x14ec1be84090476 0x64e35485170326 0x1e2411dc6670a99 0xa0c49983d50c3a) (w 0x2e405f80050a2e 0xfb2141c35d062e 0x41c47688870d1a 0xc5c05c80050326))) (q (q (w 0x160c3ef41938506 0x21ac1b8889f03ba 0x234474382ff05ce 0xa0c0c988d90d1a) (w 0x2e405f8005062e 0x163451441938196 0x18fc09d85c302be 0x145c0f389df02b2)) (q (w 0x1ebc4ef41dd8c12 0x1cac20484f30782 0x144c10a8d371fa2 0x64e0c980cb0a2e) (w 0xa0e5128be304e1 0x2af218bc72b0ef5 0x350423f800f0a5a 0x1d5c39e8d0d103a)))) (q (q (q (w 0x231468588c711ea 0x2fc477869311ca 0x194c16986650326 0x23ac05c80050196) (w 0x2e40028951119a 0x204c21b435d8326 0x153456d803d1e66 0x308c23a861312aa)) (q (w 0xdf41c5898b11ea 0x1a4c10183250642 0x23bc2da84891aa6 0x1d944ef85390812) (w 0x18c40c980050a2e 0x194c2d5866506ba 0x23ba05fc0b9017e 0x7ac05f44378326))) (q (q (w 0x10dc349835d07da 0x254446680b9000a 0x2fe05c8193000a 0x32c05f8f270f61) (w 0x3c5568de086bb 0x342c394830b061a 0x1a4c1e088e5066a 0xb4c10a88ef0f5e)) (q (w 0x2e400280f10ca6 0x32c05f835d0326 0x254405f80cb0a26 0x2e605c8193000a) (w 0x2fe4888687121d 0x2432065c4570c81 0x64e48989090aee 0x3cca1aec3070641)))))) (q (q (q (q (q (w 0xd7476e87a5180a 0xfd21f6c06500b6 0x4ec0ac44379e66 0x8143d284368877) (w 0xb6402d806507da 0x5621f6c1e70876 0x16642a644378282 0x11d640988171b62)) (q (w 0x11d42cc81410a9d 0x13ce26a8475902e 0x16ae3bd85f51149 0x1f7e49085811235) (w 0x57a115c0350455 0x2e454043ed87da 0x364c6f6858a9027 0x37a452f483b8d52))) (q (q (w 0xfb2435c2d914d2 0xe342d543ed83ce 0x245c3ab83f706fa 0xb64435890907da) (w 0x79c409883b11de 0xfb605c85490c62 0x11a22d5c57b0fbd 0x1aa46c9883b0aee)) (q (w 0x64c0e68eda88d3 0x23c405c83ed0b56 0xfb62f8847e8327 0x64c45c45ab8bc2) (w 0x235c43588da8327 0x15ec2bb88d108d2 0x64c46e88d3116e 0x22520c9c0b90a92)))) (q (q (q (w 0x222c23488911e06 0x220c446857b0aee 0x2e42a48193112e 0x1f7e2da8a568327) (w 0x239c409c57711d5 0x13840e78af89077 0x1b9c3ac8a4c90d7 0x17d4322877b0efe)) (q (w 0x2be40ed88a11fc2 0x11a447788e509c2 0x239c41d857b19ca 0x64e0c980b90a92) (w 0x262a44bc5f51a39 0x64c443489f9cfe 0x22de36d87108327 0x272a0c9c19311e1))) (q (q (w 0x25ca460c40305d2 0x28a2430c75710c2 0x134422b8ce90a3a 0x387c5c448c580ce) (w 0x1902469c37d1fc2 0x4c5a348d79bf2 0x72444048db86aa 0x26166be888691bb)) (q (w 0x23f44d1c57511ed 0xfc45ad83f49397 0x3df252dcf3313b3 0x3a4c47c4a8b840e) (w 0x4a40d14aa98172 0x3a4c4e54ae7812e 0x56c03889851552 0x3a4c45d49cb827e))))) (q (q (q (q (w 0x194c50549cb9396 0x9fc13a87029553 0x234e1f288d2968f 0x179c4698aef16cd) (w 0x239c1a788eb1eaa 0x2e44e588b9119a 0x221c4c281930e86 0xab615682708327)) (q (w 0x3282469c347150d 0x26161fb815f0582 0x377a4e5c2d51e65 0x85c5794aef8b6a) (w 0x17bc4534b5b8ca6 0x1c1c64a4be38bce 0x108c12d864d026a 0x25c42a880550bfe))) (q (q (w 0x1f92383c71f02b6 0xfda611c3810722 0x1f924e5c3f11396 0x12ca64ac385072e) (w 0x296e52d89cb04c6 0x3a4c4714ca18f4a 0x2ab410187069957 0xdf41d4831f064a)) (q (w 0x1e1a383c1590382 0x1dec1e587470c3a 0x194c16987070806 0x23d4036886d05f6) (w 0x2e447385e7113e 0x23940ac81c102b6 0x4fc05c88e70aea 0xc8415388da8e0f)))) (q (q (q (w 0x147c4ad8037063e 0x153c2a989711336 0x228467188f50c12 0x239c0ac815b03b6) (w 0x1c1c475813f0172 0x64e0c988cd1956 0x221a383c305063d 0x9d41fb41938326)) (q (w 0x227a46dc38b064a 0x17d44204cab8bce 0x32ce34986fa9083 0x1a0433e84c508fd) (w 0x1d642a38aad0832 0x194c391872d0eb6 0x238a66ac5e7199f 0x13cc52d4ced9b72))) (q (q (w 0x138430481e71c92 0x79c304863f0c82 0x34760f383f089e7 0x40c0a081511941) (w 0x12c46254ca181ea 0x312e2a9899b1742 0x38fc4f083d31cb1 0x18242688ce90a3a)) (q (w 0x1dec35b8cd49a97 0x23ac7f085f51e72 0x2d9a66ac3e51142 0xd3c2fa8d7983ee) (w 0x335445088eb1fc2 0xf940c980ff01e2 0xeec6f94cd599da 0x1afc232867a9afb)))))))) (q (q (q (q (q (q (q (w 0x1d1c2a387830b22 0xc5c3bd87230e5a 0x15244508fe10bea 0x3354304863107ca) (w 0x64c07880ff19da 0x118266ac0b911ce 0x14542a74d8782aa 0x36c6241845c9b1f)) (q (w 0x325a6f0c1411d31 0x14746094c978282 0x2a442a7899b0962 0x256a548c6090aa6) (w 0x312c4cd854f054e 0x335666a88cc9897 0x20ea6bcc3bb1af1 0x39d4477483b8172))) (q (q (w 0x4fc41d86091336 0x17d4450483b99aa 0x20ec06488a09bcb 0x239c0c980ff1bca) (w 0x32840c940c98172 0x15dc49a88fd1b66 0x15ec234483b99aa 0x33542a4883b08d3)) (q (w 0x34144cd483b8192 0x182453d499b8c12 0x352c3204ca182a2 0x29b2682c6091e0e) (w 0x64c477899b1942 0x1524234883b19aa 0x1dea064c0c919aa 0x22847f085f516fe)))) (q (q (q (w 0x3fc409860907ca 0x239c0c98cd50192 0x78c69e40c98172 0x20ee34b8f1088d3) (w 0xfc2064c0c91199 0x1b9475f81cd0796 0x1d5c2828c3506fa 0x32445088f511d6)) (q (w 0x1416471819301fe 0x266e45a8cab1155 0x14144cd8ce311e9 0x163c0c980ff0192) (w 0x2392282c549089a 0x12cc1fb499b8aea 0x1e9473282dd189a 0x30d60bd847e96ff))) (q (q (w 0x239c282899b11d5 0x11342c845058172 0x2dfa650c6310a92 0x2dfe193895d006e) (w 0x57401b84d51d51 0x1aec4ae86411c92 0x15240e78a6b027e 0x3912655c9470cca)) (q (w 0x32846554cd589aa 0x3b62655c5050192 0x924121805b0542 0xb6476e83f70636) (w 0x3d4081889d1ce2 0x2b7c07f88a3115e 0x227411c8b7e913b 0x227c4518adf1942))))) (q (q (q (q (w 0x22c445780f50206 0x141244ecaef01fe 0x17d46ee4aef9942 0x190401b8cd496ff) (w 0x73c305895d02ba 0x182c6c74ca18cca 0x4fc650891116fe 0x2bbc07a810301e2)) (q (w 0x32ac0c98505113a 0x392401b8d26913b 0x1aec6ef815d0c82 0x4fc0e7860b12ba) (w 0x2e43b2889d123e 0x227628281930206 0x392401b84a9184d 0x1aec6ef815d0c82))) (q (q (w 0x29ac09f81cf12ba 0x30dc4714aef8a92 0x17d467181cf0ef6 0x1d5c6e183cb1142) (w 0x40c07f876515de 0x239c44e85050326 0x32447a45058172 0x339437288408193)) (q (w 0x32445088eb0eae 0x14140c980ff0aee 0x32646680b911ce 0x153a0c9c4c31ead) (w 0x442282c6130a3a 0x3c7a3dcc79b0f72 0x136c38187010d42 0x2e82350c81b1fc6)))) (q (q (q (w 0x221a0a2c79f028a 0x2f5c61248418192 0xc7244ece490c82 0x15e44204aef8e3e) (w 0xe341f84b7f91d6 0x132674184c8984b 0x30de443829d1141 0x338431e4ca199c6)) (q (w 0x1b7c4c785b50eea 0x2d541d48b8918fa 0x1d5c450860b0392 0x32ae471863d99c6) (w 0x1532145c6a90515 0x50468f4cd58e36 0x13dc3874ce181fe 0x33840ac4d1f90fe))) (q (q (w 0x83c1974ce181fe 0x32443304d278672 0x9ac13683e29923 0xee44ac8df09a97) (w 0x149629287349b1f 0xf826d9c71f1299 0x2d526f2c26b04da 0x17d46904de98e56)) (q (w 0x260c2a0865a9a43 0x1d644ff4ded8d52 0x27fa0bac96b02ea 0x337436c854112da) (w 0x6ca2a0c6a919ca 0x125a4b6c54701e2 0xea61d48b8918fa 0x258224bc6231a25)))))) (q (q (q (q (q (w 0x2e243584961824a 0x6446b482708d63 0x1aa4395875b05a6 0xbf46b48b8899cb) (w 0x37c61ef8d169ad3 0x5d269ec1d71a79 0x37e62f3896b19ca 0x25fc2bc8ca11199)) (q (w 0x1ba46f84ca18bce 0x1ba62f3898b1712 0x1b9c11984450d09 0xc7c35f8eb8888b) (w 0x256407f88ed0f26 0x233447288a1113e 0x1a164bf8ce310c2 0x227c05fcd9f017d))) (q (q (w 0x188c2ba88870d0a 0x262c1be8579149a 0xcba342c5e71ae2 0xce44e282150e5e) (w 0x1cac69d4861876a 0x25ac4c189b71b26 0x3c40ad49838d52 0xefe1df82829a77)) (q (w 0x224a6b8c2eb1711 0x23726c9c8ad03b6 0x228246ec63f1bbe 0x172c3214d9f83b6) (w 0xfd26f8c4d90b97 0x1843d34e118586 0x10ec21b84771826 0x39245eb80ff02be)))) (q (q (q (w 0x384221bc6090c82 0xed4527443b87a6 0xee635489b70772 0x23d2708c1c91169) (w 0x13dc7a14cab9956 0x238c44b83a9099e 0x1cb4354896d13fe 0x18244b589b70eb2)) (q (w 0x13dc4ff4e1f9956 0x49417685470e1e 0x2b7c0ef888910de 0x190426787089cb3) (w 0x358c1df8d951cb2 0x1afc70f83b9119e 0x1cb43a387590f06 0x1824354896b136e))) (q (q (w 0xea423f43b99956 0x1c3a1d4c5f10bc2 0x1d1c3c186bf1cba 0xea635483a916aa) (w 0x133c1d481c91145 0x16d42fa863f0c76 0xea665586090772 0x2ce44a6823d15dd)) (q (w 0x245c215845d14d6 0x22e458785491282 0x25b42048415199a 0x1cb44c783130516) (w 0xee64db837d12d6 0xcb65ce832d0a8d 0xfdc16082d71a3d 0x78419689ff0dc2))))) (q (q (q (q (w 0x232447083bf1f52 0x263c35486f30eca 0xdf44b587590e5a 0x19dc4b543bf936e) (w 0xea43cc83b9077e 0xbb413843a991d6 0x8ae115824285db 0xc521dcc1f91181)) (q (w 0x10542c8431595da 0x77c43343bf8a8e 0xea447745f19102 0x33842be88868cef) (w 0x238c4728b89052e 0x2392384ca7b06fa 0x3c457648c98afa 0x3f8438488cc919f))) (q (q (w 0x1c241da88e28e13 0x1c2645c86770c16 0x1c24470c1c91fc1 0x2bbe0e488a08e13) (w 0x346c3ab877b0bea 0x1c243ab877b0b6a 0x15f4576889a973b 0x1dec396854701e2)) (q (w 0x18fc48b85b5082a 0x23d22a3c60b14f6 0x1c5c4a64aed973a 0x15f47184b9d9646) (w 0x1e1c1e583b910f6 0x19042da877b0e8e 0x1d0c2c84cab8c7e 0x113409f8a908b23)))) (q (q (q (w 0x15243208e490b22 0x182465588950c12 0xea457687091172 0x15f41dc88708b23) (w 0x243c4678ddc8773 0xee43bd872d1126 0xffc5df8200919f 0xefc07883151482)) (q (w 0xee446788411ac6 0x1d6c59187870796 0x16d43bd872d0e8e 0x164453d863f150a) (w 0x2bb430487430a92 0xb0460043158e12 0x1a6c3a387030f0e 0x3bd42da877f0ef6))) (q (q (w 0x26a21dcc60909c2 0x22e434a83b90172 0x230443c43b98382 0x1e1c44983cb03ca) (w 0x7043bd87471646 0x16d42fa88dc8b23 0x233e30488410b22 0x2906007844508fd)) (q (w 0xa0c1df811b025a 0x1ad4391872d0eb2 0x1dec18b85910d6e 0x18243a185490efe) (w 0xea447783b9119e 0xefe18a8aed0e12 0x358c1df85b511b9 0xea447783b9119e))))))) (w 0xc543848aed0c12 0x31591c6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,220453289377796),(11,88253540411941717050294276),(23,76171181955672715442585733),(28,9408979023553030267102),(37,13825794191),(38,963883583378350223),(41,3837341644433029382212),(57,75264155684703896891342982),(58,139103322218702),(74,8264843990133075779605),(78,544759511306622050728527675525),(83,25692699257109127823933444),(84,292768064599228445),(89,4685909891720541315093),(90,27204041017111690512547879),(91,292758717542432797),(92,16979255381),(93,9371648620262064889941),(94,563000536124137532),(95,1080990367828877417),(98,1148524020670898357),(99,4169432591649823129647),(100,9335092931777203462169),(101,3579091728801565245449),(109,1148524019999645856),(113,47834259333127),(117,12081062043),(124,490925348289396781),(126,1823973793681547270),(132,5172611207969721192164916073021609),(135,7423673909982550660257605707481129),(137,25389360799403214108672004),(140,1842034374364053553),(142,66497856775238581711151237),(151,954848893111279751),(152,954862087519273109),(154,130857387475110),(162,14647138180724011712516),(177,69825498677277),(180,1121527164602957921),(181,9187586565073077551230),(183,76775681952659249403863214),(184,32945590042491546430193692),(185,2662693),(186,1139543211641577678),(189,9224371956933029240979),(191,274855634311405921422960656412),(194,7121289988698641997972),(195,14610384303066133938244),(197,418870503634346005),(199,238715522013962260),(200,132503634845865),(201,1148550411634598095),(202,106115020169352),(213,1139543211641413789),(217,9335137989766662234132),(218,16711360608),(219,7231686686777123766325),(221,8892344075504718569632),(238,38386973832974677137629204),(244,436899746289295377),(245,83568588398613),(248,8117450181530373455896),(253,314467903286734918135088365612),(262,45944494316609227370790936),(273,88859885128367218314510359),(276,9408965512751395758175),(277,727940178934465571109608914953),(282,9076838540037124849798),(285,4095650118955552137298),(295,67625669918740),(308,220455974060076),(318,4685981960860726591535),(321,1139531664151920812),(322,1062973768954421416),(325,9335137995813507465384),(328,8744747577974843482260),(329,29017651170518961356374044),(334,47832312815641),(337,1148550412037005503),(340,37480722203630075017469996),(342,105015844151468),(343,563003285440184340),(346,1085494517682479280),(354,626465972009548977187404972164),(359,4169450606598088564777),(361,139103388934313),(374,1085469776657350801),(388,1639371844329504829),(394,626465367583370484997371387968),(395,139103456428220),(403,47833118089224),(406,626468994619286456834972950709),(421,9408979025751650853021),(427,9076883578784056729766),(428,140203907670182),(429,1148524019194241177),(430,29139474219027),(432,900803494196871191),(433,27203967239142594794635270),(434,8486511172590022500448),(438,9298023808193998979227),(440,139103321833629),(441,563009333223759925),(443,869294245831483545),(444,1148553159809392795),(452,1148555360108077246),(463,98966247743509),(465,37478951172067865758367772),(468,76473450430192249098674263),(481,139100905914525),(482,7084410015749225414812),(483,1135012671898681519),(502,1139532216391082190),(505,2693517391279308349460),(534,309510702373046268248740380676),(539,21103766303147813105392174500141047833),(541,571992889958408224),(546,9076838540037728886919),(553,1842018978516606982),(561,954878033323925636),(563,69823350931488),(564,328798508603850769),(568,132506319167657),(570,67294236325151776657194310137004228633),(571,224306412503116),(582,1116994422614433833),(584,132504305901737),(587,9408965510005369086171),(594,1139523419156750481),(601,1819489987679658030),(603,38387453479846891496267846),(604,572019280922140745),(611,562985690770677785),(612,1148557009710866625),(628,76473450461716898882527400),(632,572024230469156911),(633,314470925896463391132284788761),(637,270245118056177705),(642,69825095983126),(648,1080987069898621072),(649,139100369002649),(656,14757823148216879308818),(658,9224480046622621474994),(663,117661972979867),(671,7859263343236157448361),(672,9335174030110903410785),(675,5152358501369639127868101093941280),(677,9408978994412616229017),(683,382843355278901268),(686,436896998315434013),(710,342312608973602825),(718,4686036006804967399511),(719,563017029805154349),(720,8855247886883912065045),(722,9408979020802975932597),(723,1139540463332065373),(725,139103053717710),(726,122608030015634),(727,3837251556495415623687),(729,9408852908469007302810),(741,436893149487693853),(753,121510330744989),(760,5756068777312087449624),(763,1148538315932745878),(765,1135030266232471708),(766,436900845800652817),(784,1139534415481462938),(795,67623992074276),(798,77078356138418528058089559),(802,139102986289309),(808,8264952076524132671509),(820,9334881263145278742681),(827,76472823191329404907028567),(831,1148539965200294043),(833,68725181653069),(834,5172640919134905531616551095967831),(848,8032148673972031706720393975250985),(849,4169401049959085973511),(856,1139543211641413806),(861,6107619353),(874,38085258954455229361668140),(884,9408979012006950068417),(895,34156139369251540314693640),(899,32989308690452),(915,136902151184436),(937,563000534983155748),(938,810733705034899477),(944,9076816018191502762162),(952,15033163863),(969,140203706269886),(970,508966138500735024),(972,121502545141825),(973,213856219611140),(974,216055242866692),(975,218254266122244),(976,138001393885276),(977,213858904293420),(978,222652312633348),(979,224851335888900),(980,81919790981188),(981,1139543212379513001),(983,85772108210197),(984,127006747828393),(985,3837341644433029365768),(986,85767611654165),(987,136346421878869),(988,25388475337673277540712452),(989,1080956277666685031),(990,3350805),(991,4612109407376003186714),(992,3350811),(993,58337681405931764137042065),(994,76171182090807096301387908),(996,3219749),(997,3252517),(998,8338883194402104443012),(1000,3350821),(1001,6789217066326187810969),(1003,3252519),(1004,1017930077441392789),(1005,9113646445497033334948),(1006,216057927548972),(1007,995357646566006816),(1008,217707194990636),(1009,213861052039244),(1010,222105241501740),(1011,224854020571180),(1014,1139542110183596189),(1015,216060075294796),(1016,220458121805900),(1017,132504910110884),(1019,37783101318059662709833774),(1021,3350845),(1022,1134960438250479636),(1024,139104396042404),(1026,3252549),(1027,8265145769249046364316),(1028,3318085),(1030,92367097765961),(1032,3252551),(1033,16711852128),(1035,222657145061452),(1036,26643054691),(1037,217709342736460),(1038,9408879933363091505321),(1039,76473819464168312482922665),(1040,72846487931883944436793376),(1041,129755862343813),(1042,3136216737647807332357),(1044,3318097),(1045,135803176296581),(1046,31435871780652443064893447),(1048,3219805),(1051,3318109),(1053,4169324488765286457369),(1054,126455716831366),(1055,1080973873006977129),(1056,1139537711398584407),(1057,18135842856281024290144260),(1059,18135842856281025699545094),(1061,3285357),(1066,69824827531286),(1069,626470505776538447226625925276),(1070,623994624664841926109983637652),(1071,132507124900045),(1072,1139531664957284521),(1073,828761848581095571),(1074,623994324093756122520821670036),(1077,508960090045882393),(1082,562997787881611284),(1099,1139540462392582301),(1102,119688342051743856322674717),(1103,1148557008704340161),(1115,1085494517749383343),(1119,1062973768954380456),(1120,76472675527316921807798417),(1122,2576106208444350366860598569017353),(1123,139103389196489),(1124,14295441480),(1129,136904701386921),(1130,140204578291884),(1131,4685909895568966672416),(1133,292763115857379348),(1136,1139514616083644449),(1174,117106042126360),(1179,65977140707352),(1190,463922444504809545),(1191,463924093772251215),(1192,131956831363177),(1193,69827377741886),(1194,51682885672982),(1195,563009333223923780),(1196,140200686117036),(1197,69825297276990),(1198,53332152991769),(1199,382838957635182617),(1200,7859182273494592667801),(1201,572013783363952665),(1202,130857387319462),(1203,38387564232378275183706150),(1204,140203706269907),(1205,139105000104156),(1206,76473450412177853408378933),(1207,66498963579883003948712076),(1208,51682885394454),(1209,140204713017564),(1210,50583374045204),(1211,99516071190662),(1212,69827377725500),(1213,270245118056046617),(1214,126456656355462),(1215,1148557007965921461),(1216,1067452076055724084),(1217,1139547611097432232),(1218,418473909750797363166662828052),(1219,84120693276744),(1220,65976335400984),(1221,140204712886460),(1222,4464621033075656753200),(1223,140204713058524),(1224,33854018585810625662386222),(1225,864775246732394560),(1226,106115288473640),(1227,101715093749800),(1228,101709120864280),(1229,15101239368),(1230,1139537712271237289),(1231,833265441161150488),(1232,37782363340203724858834988),(1233,1013427027032211520),(1234,140204713017532),(1235,13490135124),(1236,10268344392),(1237,689132662241525788),(1238,1112492474402766900),(1239,106115355779241),(1240,6825997952931338715164),(1241,69824827531289),(1242,84122639433780),(1243,139104395952316),(1244,139104060145843),(1245,9371635122109512581172),(1246,3320765255823988736044),(1247,7121271971551084273725),(1248,846777897163399315),(1249,959370087072440467),(1250,1139548159443738805),(1251,4132561606655657492524),(1252,140204444541135),(1253,14905541230836763295776),(1254,101715093651496),(1255,105015844151461),(1256,1139543210634780829),(1257,4868332964281059952614886513688712),(1258,17114800312),(1259,136905707921577),(1260,14905478154053499658272),(1261,8892199939422498881672),(1262,508960090381033489),(1263,47834460618772),(1264,69825498669118),(1265,139104396099792),(1266,9335052421375286984858),(1267,508960090515644441),(1268,139103053660317),(1269,382843355748802580),(1270,1139511872942645421),(1271,1139548159779184797),(1272,118207768879236),(1273,69825498578976),(1274,8892199939422498898056),(1275,9334921797191997825177),(1276,1080917243191697440),(1277,382835108740366361),(1278,572025878662783005),(1279,119861063303365),(1280,88515048603696),(1281,15168315597),(1282,8855455092055700259016),(1283,136901614051380),(1284,136901613223960),(1285,124259109773476),(1286,45633759518740),(1287,4612122915425703338009),(1288,69823350833184),(1289,572019281593114665),(1290,1148557009711120606),(1291,900803498021822473),(1292,72846082621492610465308804),(1293,2140029502323630850052),(1294,15839543365),(1295,95668719894569),(1296,3320792278522472734724),(1297,1135039062660972740),(1298,139100905971886),(1299,103912238432364),(1300,572010484829143110),(1301,463924093772275785),(1302,139103389196452),(1303,9335160511064274591891),(1304,869295895300423853),(1305,68725987065885),(1306,109413085282471),(1307,53330676531248),(1308,9076838540037124849811),(1309,1148557009711120574),(1310,3320765255824928448516),(1311,136905708019881),(1312,609136323133400058282623778948),(1313,69826371108929),(1314,69827377856604),(1315,54431530385428),(1316,9335160511064878760114),(1317,436895898602479645),(1318,139104127500494),(1319,9335115471767452614824),(1320,382851601616109593),(1321,132507124736176),(1322,869299193499615293),(1323,508960090381426720),(1324,132507124760749),(1325,14905541230836763238432),(1326,101716705206406),(1327,4169292949822187552793),(1328,4612122903329531928601),(1329,8523404684932469547160),(1330,562985691106377760),(1331,4169401049959085973512),(1332,4169401049959085973529),(1333,139652338819167),(1334,16711852104),(1335,314473646348514927369418973228),(1336,563017031214440493),(1337,436896997510029337),(1338,8855473075661977755750),(1339,69823350874141),(1340,9408924959465169879213),(1341,508960090515644448),(1342,1139532216055480524),(1343,16711868500),(1344,16711753812),(1345,83015275585544),(1347,16711999672),(1348,222854899623056136559195734025),(1349,727940178934488086356751859717),(1350,130300517498972),(1351,1017903684128817244),(1353,414377898519330836),(1354,50583239548948),(1355,869298093920936096),(1356,2398360480549229871108),(1357,13154230309),(1358,201764276387884),(1359,69825498677280),(1360,1017903684128571477),(1361,136901614182452),(1362,563017029805252677),(1363,4132561614353581309996),(1364,127007888842916),(1365,6936804533563104067718),(1366,1040433780048076967),(1367,105011884277870),(1368,508942496047505425),(1369,436899746289025041),(1370,414377898519330841),(1371,4612100396326712680473),(1372,1062939678187626516),(1373,69825498578969),(1374,9224480046622017282195),(1375,4169432588350818664516),(1376,563009333223923732),(1377,3837251568591855493145),(1378,106115557138606),(1379,103915996954781),(1380,9371594577066536345673),(1381,68725651431484),(1382,563000536661000252),(1383,328780366661976069),(1384,124258572673188),(1385,495453140528291910),(1386,851279296895164548),(1387,71333560125763489279221905),(1388,900799097895395409),(1389,69825297104947),(1390,1085497266327330992),(1391,864776896871931929),(1392,436895898602676292),(1393,53327991832584),(1394,436900846605959197),(1395,66498779238544706290983045),(1396,563003286044188704),(1397,85768417288277),(1399,10469777441),(1400,99516876472454),(1401,124259109470341),(1402,238708374114467845),(1403,62870636653085369849487502),(1404,53332153073696),(1405,68725651243059),(1406,563000534983155732),(1407,72845455256526777146785932),(1408,1148550411970207920),(1409,33854018585804027250196524),(1410,4058752127208035762198),(1411,1108009767241474203),(1412,7121298997548305088657),(1413,563017031214342189),(1414,53330676531260),(1415,69825498456124),(1416,572025878662881333),(1417,53332488675393),(1418,85767611424789),(1419,562997787881611289),(1420,139650862653527),(1421,9408708775686396182673),(1422,16711950360),(1423,9408979023552426016954),(1424,562996688168656916),(1425,572024230469492830),(1426,1108012516356202662),(1427,136904701427878),(1428,66497856833787026402869393),(1429,77077544414117043620905126),(1430,391859900382445593),(1431,3837386660635610390535),(1432,106115557081245),(1433,8301904129064263073949),(1434,1144046262788087982),(1435,38387490413869084560539692),(1436,3837386689776091471910),(1437,9408924951217289207968),(1438,38387564232378275183771710),(1439,69827377872990),(1440,9076870067985173766183),(1441,7121271971552024567961),(1442,7121298997547902492832),(1443,508963937866588197),(1444,463922444504735766),(1445,743126927422144532),(1446,1085498367181136048),(1447,846777897163235461),(1448,1035937873579024425),(1449,124258304303237),(1450,139105000104124),(1451,8855473099851636269140),(1452,69827377684542),(1453,127007888580741),(1454,1108012517093875847),(1455,9334921797192333394068),(1456,572025879736934494),(1457,9408911461310067622054),(1458,1022420481855627428),(1459,9335043399330544681120),(1460,307043285919005528165165137964),(1461,1022418282630906004),(1462,9408965512751396298927),(1463,127008023036070),(1464,3837283095438514528273),(1465,139646366048318),(1466,869299742986707031),(1467,4058752127208035786790),(1468,9298023808193663434908),(1469,1085498366040318128),(1470,4686017992406793510960),(1471,9335092949921024442455),(1472,66497856797758229383905413),(1473,76472675504764283819761758),(1474,69827377684545),(1475,9408947495607329104049),(1476,139101174472878),(1477,562996688168853533),(1478,135255904018630),(1479,69827377872958),(1480,138548934615101),(1481,9408947495606255337644),(1482,31133160660864922755940356),(1483,1080973869852729385),(1484,8892199939423304261792),(1485,138004548583588),(1486,4685981958111276752969),(1487,14647106647829904506884),(1488,14647138180724011745284),(1489,222657480679500),(1490,17046183999),(1491,508942496181723153),(1492,9408924972108412747945),(1493,9408708773486836179104),(1494,4462657519994195737160312458649670),(1495,4169401060404647960601),(1496,7047444454062500708488),(1497,3136320334185749331972),(1498,4169432588350818648072),(1499,436895897662758937),(1500,9076766473646993752159),(1501,31131979875570177766735876),(1502,1148557009710989502),(1503,106115355779217),(1504,136902151053438),(1505,74357461301979076928020630),(1506,1837530776884428881),(1507,144131132672245765),(1508,53332488708128),(1509,1148555360442638431),(1510,508942496047636512),(1511,106115355779088),(1512,106113676836880),(1513,4575283472122610548780),(1514,53332421550148),(1515,572010485097168925),(1516,572010485097603104),(1517,1148557008100319422),(1518,53332421550112),(1519,46731391868947),(1520,1148540514956067020),(1521,1139534415614607388),(1522,37479061866046405432672284),(1523,468430992672219143),(1524,140204712763580),(1525,1139543211976859805),(1526,5131994380165357688429141639807056),(1527,132506990272679),(1528,508960090381459488),(1529,8523595835),(1530,1787975784061992985),(1531,328785314934104086),(1532,16711950408),(1533,563003285440167968),(1534,16710893640),(1535,1085497266528706735),(1537,68725651243067),(1538,292763115857453076),(1539,9408965508355497582782),(1540,69827176046639),(1541,69825296998447),(1542,167679415926828),(1543,33852284393686771224117264),(1544,33853465129440271045066768),(1545,33853243727977340482420752),(1546,68725651152941),(1547,68725651284027),(1548,382828510462550021),(1549,3837386691975785865248),(1550,88253983147315782721110020),(1551,2271751207637107473949635981131780),(1552,1148550411634475184),(1553,1819489987679600669),(1554,292768064196575261),(1555,2515249074903823188992562502352900),(1556,9261351019521152245926),(1557,436884899660742676),(1558,1148550411634589886),(1559,130857387614409),(1560,9408924972110828986569),(1561,990910129817288852),(1562,75566055071188231870718099),(1563,85772108226613),(1564,3837283095438648746009),(1565,572024229395554336),(1566,572025876515348512),(1567,25389360799404313821626372),(1568,68723839295520),(1569,3837359656632179695633),(1570,468396903785209861),(1571,8117535783463230546077),(1572,572019281996005441),(1573,314470623664994976676645617668),(1574,4362461201),(1575,69826370846779),(1576,1148557009711145185),(1577,7564052382712339865754),(1578,4132561614353581310013),(1579,1819489987478298665),(1580,103912372674652),(1581,9408947493957323702462),(1582,9076798001594171441302),(1583,314465183056012789434441646124),(1584,50583642480708),(1585,9335115471767049961629),(1586,9408947495606255362220),(1587,132506252427473),(1588,1148550411634450625),(1589,1013430876330582176),(1590,113261375807631),(1591,139104395690171),(1592,1148550411634335919),(1593,1824027674583752780),(1594,1783495277937418316),(1595,427876601364160520),(1596,563003284902903825),(1597,563003286043754525),(1598,132504104681649),(1599,1130504673687797908),(1600,14462706768234515324934),(1601,9076798001593969074199),(1602,138544975421525),(1603,77078245480486929828659406),(1604,77078356133924276226678990),(1605,66498484090639526938181777),(1606,9408965512754818957487),(1607,1148557009375371469),(1608,584376011005927966967250436260),(1609,1139543211641258141),(1610,1819487788119474205),(1611,391853301903335431),(1612,12027664488512367419431),(1613,1643855650264489988),(1614,33853944681730844303654916),(1615,2271899774345981467347977513771069),(1616,9408979012006949953623),(1617,69519728665474378209755270),(1618,468430992672694351),(1619,53331683303456),(1620,42374132388109497791028127430919815206),(1622,563017030878896181),(1623,508960090515800137),(1624,436900845800595473),(1625,4464621033075992297545),(1626,1148550411634352305),(1627,13154680941),(1628,132505111470256),(1629,69827377766429),(1630,14610226678178284904519),(1631,124255820685381),(1632,508963389319012425),(1633,572019281996005438),(1634,572019281996030014),(1635,270245116042616837),(1636,9408708775686396280992),(1637,37479061875055253954797596),(1638,1035937876733272169),(1639,626473528496969908161036492948),(1640,463918596079820825),(1641,132506319233197),(1642,54432134520902),(1643,9335043410325660934292),(1644,53332153073729),(1645,15839584420),(1646,15839584452),(1647,99516339626118),(1649,1148557007496159389),(1650,1139548710608953513),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1653,161084493905996),(1654,105561639804953),(1655,4169432575156343218193),(1656,1139540463198052540),(1657,1085497267669508272),(1658,563003285842878496),(1659,4612194978516762697760),(1660,563000535318634528),(1661,52232909922324),(1662,58337607600939420448153748),(1663,1126035162276708530),(1664,436899746758762521),(1665,238708374383042582),(1666,1416249783889006704278242392002908385114652676),(1667,1148550411030347951),(1668,62128917299217),(1669,127007083274373),(1670,1148544913740783817),(1671,16711360584),(1672,846776247090618516),(1673,1148555360108077278),(1674,1071983720075550921),(1675,1148548761964372158),(1676,1148550411231813822),(1677,53332488675360),(1678,436884902144081945),(1680,1139548158973976733),(1681,869298094323605652),(1682,9335178530960543547549),(1683,7121289988699581685929),(1684,139102986543292),(1685,9187347846801680384148),(1686,53332622934041),(1687,1076417492459208774),(1688,105007722922009),(1689,8302034753246813757597),(1690,1837521980522930254),(1691,139104396001444),(1692,9408979025753060131009),(1693,81915294171144),(1694,328778717394550801),(1695,139101174472756),(1696,1148544912062750855),(1697,292768064666312729),(1698,572025879736934462),(1699,69823350931481),(1700,1085497266528592041),(1701,17047216301),(1702,7379449814194140029060),(1703,8892402629995650343087),(1704,138554573168781),(1705,15503753380),(1706,7121289990348245041297),(1707,140201759989950),(1708,4169459613796873543697),(1709,1135039063399170237),(1710,4169459613797343305769),(1711,62871706577752443885592712),(1712,136905708019893),(1713,139102516584605),(1714,1148557009375109277),(1715,1148550410023805104),(1716,76473450484232147770515625),(1717,436884902144081949),(1718,1148550410090963120),(1719,8117436686676624883865),(1720,1139543209829441713),(1721,7859141737249454194841),(1722,1139548160517439581),(1723,53327991848980),(1724,9335065932172424052893),(1725,3763397025106856566790),(1726,1139543211171651741),(1727,124259109470357),(1728,1148550411634532553),(1729,1144046262788145329),(1730,9408978994412817457305),(1731,31435023117832310478807061),(1732,47834460635158),(1733,1148548762367180998),(1734,436896998315434009),(1735,9408979023553701093565),(1736,1139546511585476776),(1737,8486204919017993150497),(1738,1139514621720789020),(1739,463918595878494233),(1740,37783433377475084505653318),(1741,1842018980395655174),(1742,563003285440069692),(1743,85768416796697),(1744,1139548159443722414),(1745,29139004497942),(1746,563017029805056045),(1747,53332622778385),(1748,51682885648409),(1749,436871705521192977),(1750,1017926228882333860),(1751,563000534513369133),(1752,3837287601237500936200),(1753,463922444504735795),(1754,15838257189),(1755,105007722922016),(1756,69824827367449),(1757,184665178586120209),(1758,7822338331541218173093),(1759,9335174030109628235960),(1760,1148557009174192318),(1761,1148557009375518910),(1762,959372835650085017),(1763,76473781971626089083576337),(1764,4021858626415561875526),(1765,140200484135007),(1766,572024230268117079),(1767,572025879535558743),(1768,563003285574426644),(1769,136905708019764),(1770,106115422920873),(1771,130618134431408136),(1772,9335137995813775974569),(1773,55616823422429918951276679),(1775,53332488675353),(1776,391835709717291015),(1777,1148554810352263394),(1778,12886466733),(1779,508960089911697440),(1780,139104396009660),(1781,47834460299289),(1782,9335174030110567866552),(1783,1130524467044843668),(1784,436891499951816733),(1785,1139543211171610781),(1786,105181121517887267174752284),(1787,4685909894469454929945),(1788,1139543211977121961),(1789,4612122914324513988628),(1790,954875284611965093),(1791,1139543211977056432),(1792,140204444229813),(1793,139104395944149),(1794,1148555359436914878),(1795,292749920375586836),(1796,995412079304810661),(1797,8264843959344669401113),(1798,238718270792957957),(1799,463918595274121235),(1800,1144000075715584033),(1801,4058752127208774099017),(1802,54432000286740),(1803,423386199231766547),(1804,108307600261140),(1805,463918595878494230),(1806,69826572460049),(1808,1139511872942481555),(1809,563017029335531597),(1810,15717068780756244143063044),(1811,1148557007831810236),(1812,7859141737248514539653),(1813,85771571437601),(1814,210474592314386612064247398404),(1815,9297861653862831333392),(1816,1080973868241920017),(1817,563003286044188752),(1818,1139543210366345404),(1819,9408852905719624155286),(1820,8892344075503711551645),(1821,508963937866604583),(1822,76471679380598047533236248),(1823,69826371084375),(1824,69826371051545),(1825,68725181423645),(1826,30830486416546749686530052),(1827,34156250045217882449068076),(1828,53332622811168),(1829,240187571441019956135555612716),(1830,76473450484245341910048944),(1831,4575283472122811891756),(1832,191870819483724),(1833,307037240588872628475169177628),(1834,1819479540909793286),(1835,3837386691974174916615),(1837,18611017558423014092934938014148599854),(1838,1139543209829433521),(1839,8892393617298837373096),(1840,27203967239144242988359686),(1842,21762140573662811898560516),(1843,1623493642813708484612),(1844,131952670613609),(1845,16711614590),(1846,2140029502325107515398),(1847,1148557009912447198),(1849,4169459613798484222000),(1852,136905774579814),(1853,9372026945722454581353),(1854,563003286044024861),(1855,1148557008704118973),(1856,7121298999746992775313),(1857,140204712665279),(1858,139104395854000),(1859,1139543211977023664),(1860,76473265962750964663812252),(1861,954848886466486293),(1862,18135842874295424141901830),(1863,4169459613796068098093),(1865,47833118089236),(1866,1787942797505085444),(1867,9076838540038265684103),(1869,1783478785128718412),(1870,131404123218092),(1871,495221960208428173594758512681),(1872,563003286044188737),(1873,69824827506713),(1874,963883583378350217),(1875,1108016365720846471),(1876,30830929165428868883472390),(1877,459421593857802316),(1878,40133852299281),(1879,436895898468089885),(1880,436895898468065297),(1881,13745371881480),(1882,382835107062530056),(1883,1139543211104600252),(1885,14905532195049400811564),(1886,3837386685927331012676),(1887,1148555359906750654),(1888,69823350833181),(1890,9408978941630218772528),(1891,69823350833177),(1892,8302034749398522790045),(1894,328780366661976081),(1895,1842007985816510510),(1896,31131795439656287464644612),(1897,4612122914324849532953),(1898,179771359150084),(1899,309512213530320782689804173358),(1901,328785314934104084),(1902,436884902143983641),(1903,68726725238869),(1904,391853304118059033),(1905,3837251556495415607321),(1906,702645111263600673),(1907,1035941177416278183),(1908,1139543212043968681),(1909,69827377856572),(1910,162179173105668),(1911,257522661627091286292695138308),(1912,139104999809181),(1913,4058752127208505663561),(1915,382843355748802585),(1916,4169450606597887303728),(1917,222852783928994738480156295172),(1918,68723436593188),(1919,572024229798355023),(1920,68725584339012),(1921,75264155175732809044598825),(1922,68726725025851),(1924,69826370871355),(1925,25691813696313195137073177),(1926,27203967239144242183143449),(1928,3837283095438514528281),(1929,3837206520499544596488),(1930,508942496182009897),(1931,68726725271643),(1932,15053106176229332729888),(1933,3837161480654375944197),(1934,68726724976693),(1936,508942496182009901),(1937,572019281995948057),(1938,508967238012370989),(1940,4169459613798215843917),(1941,4501284810151336255514),(1942,436895898468458528),(1943,9076870067985174896847),(1944,4612235519711716900941),(1945,1819524072808636460),(1946,563017029469773901),(1947,1148557009375469774),(1949,554003234286264358),(1950,136901614182424),(1951,33551012273072582468943916),(1952,328798508603834385),(1954,9335174014165904195696),(1955,468430992672546863),(1956,53332622876701),(1957,240187571441019951737509085201),(1958,4169432579004164341805),(1959,436895897461628957),(1960,14647097629632178044934),(1963,140203907670214),(1965,508963938873499696),(1972,4169450606598088564753),(1973,441403896880578610),(1974,572025878461669447),(1975,572025877991931983),(1977,12839492374438441771036),(1979,68725584339004),(1980,2515254027570674695224633979879428),(1983,123709890871453),(1984,3837138962656105013265),(1985,105011884302446),(1987,88255421988844984502124548),(1990,76473265944723366846775390),(1991,9408924964962526896304),(1992,1139510219983683612),(2000,391852204606300167),(2003,436899746759057433),(2007,69825297096763),(2008,4501505510174121058354),(2017,1148557007965921437),(2018,1148557005347880988),(2024,139104395755684),(2026,4021858607171692167176),(2032,139100905013276),(2034,1139543212849496240),(2035,1639378441399410732),(2036,1783494178157273166),(2042,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf418a8bcd1171 0xee618a81d50cee 0x232c3ab87990ef5 0x1bf46e5863e877f) (w 0x26943bd869b0b6a 0x9a43ff45918eae 0xf2c2c8854684d3 0xefc0ea82d907ea)) (q (w 0xefe33b83b9062a 0x1dec3298d0d0b55 0x1eec41f875714ea 0xee41d483bf1cf6) (w 0xea450988b88753 0xc5647583150cee 0xea65be869b149d 0x394a1dcc4dd0b95))) (q (q (w 0x50c0a243bf8d76 0x39442ed41439742 0x151e0328ce6828b 0x2bd22c8c065178d) (w 0x182446b467780ca 0x1e0c15386d08e13 0x1eee38b895b0f33 0x15342a7803d1d51)) (q (w 0x232e27088ee8fff 0x924467c4091535 0xb6c0378b710e06 0x205c42b87ba91bb) (w 0x200e3cd88028f77 0xc524adc1cf110d 0x88c2a943158c62 0x284e4a6842b0e36)))) (q (q (q (w 0x1ac2527c69911c9 0x133c2da87110db6 0x18fc2dd8bc494eb 0xf643c44a858c82) (w 0xae615c8b889523 0x38aa470c3e511c1 0x7041a288e11aaa 0x1eee28e87ba91c3)) (q (w 0x37d254dc1431035 0x284c28e87d51062 0x352442d4831929a 0x190431f84cf0b6a) (w 0x72428986a90306 0x7244fc485b862a 0xb041fb485b90b6 0x29bc35f838b0e1a))) (q (q (w 0x166c47188f51c7e 0x3524466898f028a 0x133c26888310b6a 0x1d94320863f1c92) (w 0x144c35482390172 0x27dc470459b8de6 0x20c64cb88e305fa 0xc5442d859b0472)) (q (w 0x216c18a859b03aa 0x532470c8ef0b37 0x5b40a6c23101d2 0x21b44768089026a) (w 0x2fb435f81c103a6 0x338c1dd819d11ea 0x2eb4211842b11c6 0x18ec2da88a10242))))) (q (q (q (q (w 0x15244cb88e109c2 0x166c4fc81c10472 0x27e40ea831510b6 0x15f4488459b8b36) (w 0x166e2cd88c890b7 0x117c22d80150821 0x23844028e9a91c3 0x166e305859a932f)) (q (w 0x1e9a509c0190415 0x2bb60818a6f81ea 0x3a6c32084570aa5 0x16ec6134b719be2) (w 0x18fc72485530952 0x137c2e545bb8c82 0x2dc403b85bb1d36 0x3cc3cf879d0f5a))) (q (q (w 0x166c44340778022 0x25742188e5281e7 0x18fc724829d0d76 0x3cc05c87650c82) (w 0xa7445644df919a 0x16ee07988ff19c6 0x235c1dfc29d077d 0x18fc72485bb1282)) (q (w 0x1d9426f88d90c82 0x166c42080f30172 0x1dc28f81128b77 0x153c2a98011006e) (w 0xefa03bc15d02b2 0x1d944c7893d09aa 0x16d43208e490172 0x137c46c80f30c7e)))) (q (q (q (w 0x34121dfc59b1082 0x23140af8af501ea 0x1b422a7ce490c82 0x394c4f08e3f07a6) (w 0x153c23a843710ae 0xefc4a0870909e6 0x18fc72484df11b2 0x2e43b285bb0c82)) (q (w 0x182c2cd884101e6 0x1d9409f8076877f 0xefc18982390172 0x65203bc0f3062a) (w 0x182c03b43bf80fe 0x26a203bc0f3039e 0x2fbc4fa40f38d1a 0x1dc05c80f288eb))) (q (q (w 0x7c427c8a7c89bf 0x1aa420a8d491ad2 0x1d9426f888b1c7a 0xc5403b868d0d0e) (w 0x1a1c42d889483e3 0x264c44444f38d1a 0x1a3405c84f303e2 0x210444941f180ee)) (q (w 0x380c67283ec8a9f 0x23b46ec8b55136e 0xfb60f888ef062a 0x1dc1f686931191) (w 0x23da0f8c1f10a9e 0x238a1f6c6930afa 0x18f44a841f183e2 0x7c40a780c900ee)))))) (q (q (q (q (q (w 0x13e453e81748b37 0x234471a8d491ad2 0x1a3434387651302 0x1c4435f8e3e82eb) (w 0x392421b84cf028a 0x182446b86410c7e 0x1d9417e88f502ea 0x1a3434383150172)) (q (w 0x32403b895100ee 0x23b42cd81f1029e 0x238c0f8814f0192 0x16d41be882082eb) (w 0x1d5c354898f16aa 0x13cc2cdc17503e3 0x1a4c47244f380ee 0x1dc2be85bb91de))) (q (q (w 0x13cc2a7859b0b97 0x137e26f888689e7 0x392422a87bb0a99 0x239430487090c82) (w 0x13cc03b857d11ea 0x172c37984df0a9e 0x28a222ac4df0a9e 0x51428e8e3f0cce)) (q (w 0x1c246fb8e49086e 0x2e43b288f50c12 0x1a34379845502ea 0x23bc466859b00ee) (w 0x53c06488ed0d0e 0x2d920bac07708aa 0x8547748889076a 0x10de11c899f0a26)))) (q (q (q (w 0x239410a84151fa1 0x5d403b83150d1a 0x11543d588ec88ab 0x282a22ac175062a) (w 0x8541da833916ca 0x1a1c05f890109bf 0xfb448044f38cca 0x23fc26f80be87db)) (q (w 0x267448044df89e6 0x1a4c4ce88f689e7 0x137c10a8aa909e6 0xc2c29f873489bf) (w 0x1d5c39e881d075a 0x1a4c20a88e489e7 0x11544a888ef0f62 0x5d603b831502ea))) (q (q (w 0x1aa444388971b3d 0x2e447188ed01e6 0x2102079c17500ee 0xc5411c84371062) (w 0x32220ac0f302ea 0x3cc20a814f0f56 0x3260ba81d5062a 0x3ce064895100ed)) (q (w 0x10564528693115d 0xbec0b6814d04bd 0x349435a80a10112 0xeec66781a3033a) (w 0x72420a85f50242 0xb4c2be83ed068a 0x137c3298b5b1082 0x1dc18a854901e6))))) (q (q (q (q (w 0x75406481750382 0x1a3447b407782ea 0x1a3444540a191fe 0x50473340c99126) (w 0x56446d8325060e 0x3ce1c680ff063e 0x3cc0a6ccc702bd 0x23aa079c38d01fe)) (q (w 0x1024561417580ee 0x10ac2bc896d110e 0x22e447688e5119a 0x1ddc3968575199a) (w 0xc560ba85e70d52 0x221c1f6c42b1585 0x102445c88ed11ca 0x333418a8579065a))) (q (q (w 0x33c43bb872d0aea 0xc5635481750bce 0x2d22196c61d1739 0xfdc1f781ad0362) (w 0x147430a894c882b 0xb3c37e84db1c8e 0xdfc1c5877d0d36 0xb3e16c841506fa)) (q (w 0x23d220ac1c707ed 0x32842bc8895065a 0x11562bc888a886f 0x3c8c4774437886e) (w 0x328421b88f509bf 0x5d418a88ed11c6 0x144e2bc8882886f 0x357471f82731c9d)))) (q (q (q (w 0x1b0425c83a916fa 0x226c3ab82ce8753 0x225444282d90752 0x179c3b285130af2) (w 0x22e2167c83f08aa 0x10dc16783a99dc2 0xb3e472831502ea 0x226c4c5837d0829)) (q (w 0x358c2f385791102 0xa04500441585b2 0x121c2678bd30c9a 0x2df46ae8e3f0bfe) (w 0x105436084b9173a 0x1d9428988ef05b2 0x339c40544158bce 0xea61d4841488ab))) (q (q (w 0x1a6c20acb7d122d 0xfdc1be8cf11316 0xb642bc888b03b2 0xea445e8911114a) (w 0xc5441f82cf1ac6 0xb3e21b81750bce 0x15e41fb81cd1125 0xb642f3898b06fa)) (q (w 0xb3c2bc88928753 0xea44a08db902ea 0x10dc16788c3127a 0x5d42ba831502ea) (w 0xc562ba8174859f 0x30921d4c9bb1135 0x6c22e443783b2 0x50421985528a27))))))) (q (q (q (q (q (q (w 0x166e28f8e168a7f 0x172e2158e0f1ddd 0x2c12079c1d901e5 0x1a1231ec1410866) (w 0x15e444346678dd2 0xcb449a468582ea 0x37e433388e28da3 0x258c0ba88f50ccf)) (q (w 0x199c2ba89168dd3 0x5d46fc86e909be 0x172a26fc2cf0d0a 0x386c02e80670e36) (w 0x266c11c813f064e 0x1a1426f82cf02ea 0x137c2ba80be89bf 0xb3e16781751bf2))) (q (q (w 0x70c0ae44df91da 0xb6c7c04667827e 0x2a61e780a88d0b 0xf3e07e8acf0f49) (w 0x229448881d91799 0x308c09d83ce8dd3 0xf3c3f247099c0e 0x4ec1c882cb11ca)) (q (w 0x2a41f883f50282 0x1ee2054c1d91c0e 0x196419a439181b2 0x70c76d47ab8efa) (w 0x137c03b8b7e8f5b 0x199e038866680ef 0x335c1da88bb1112 0x5d403b85790bce)))) (q (q (q (w 0x1eec6ca8cd68f77 0x1eee0ba80770bce 0x9c2410c13f02b5 0x1d6435a86b71482) (w 0x27143bf87230eb6 0x228a3adc653076a 0x22e43ad88890cce 0x20c63d688a28eb7)) (q (w 0x46c096812b0eb5 0x1dc2bc85e70f76 0xa0a3adc4df02ea 0x1adc007847f088a) (w 0x1d6408d812d0d6a 0x271466b877f0e46 0x1dc3ad88f7076a 0x5d42f384df0ca6))) (q (q (w 0x1aa45f78c288507 0x221a222c65312d6 0xa0c2bc88b91dc2 0x1114374475b82ea) (w 0xf0445e837d144a 0x1ba66dc8916888b 0x1d6c44584451316 0x137c14180770af2)) (q (w 0x96a141c1750bce 0x2d744b284458562 0x238a3adcaad04e2 0xa0c03b85e710c2) (w 0x325c07e47bb82ea 0x23d40ec89851396 0x2ab444388a111de 0xb4c1be83ad0782))))) (q (q (q (q (w 0x3a07ec2150ca6 0x1ca4186830b0eb6 0x333c07e87aa8eb7 0x13cc3dd85790bce) (w 0x1ec43ad81751bf2 0x2d6c1698077042a 0x3f626f86530506 0x2a41e987091309)) (q (w 0x228447788f503b2 0x3c0188231110e 0x3f4078811b0256 0xb4c5ad8df909e6) (w 0x15e432982150f62 0x137c0ba828300ee 0x13cc37440a98f76 0x15e4054888b1346))) (q (q (w 0xb4c03b87b110c2 0x194c0ba85e70506 0x193203bc31509be 0x73c76d40a983ea) (w 0x5d636c8b8c81fb 0xa0e0d881b902b1 0x283429c4315820e 0x137e2da837d07a7)) (q (w 0x32b2279c10702b1 0x17043dc45e78d36 0x1ba63cf881b1fd2 0x1a92384c6971ce5) (w 0x12ac66a475b8916 0x28d433d47ab994a 0xacc5a247b98cfa 0x20fe64a88428f77)))) (q (q (q (w 0x117a42dc13f1a05 0x1e9a430c15d1906 0x220e23b8139027a 0x21ba442c15d15ea) (w 0x1e1244bc1cd0396 0x131438748bd9e76 0x23161ec84f09187 0xc7c3e583970415)) (q (w 0x102c38f85191036 0x2a4c29e8539081a 0x3aca46bc4a711a3 0x1cfc50a406b80d6) (w 0x25b6004814a91b3 0x260630686c70f11 0x362a4c2c6891d79 0x5624c9c6e30882))) (q (q (w 0x2ef24cec15d0022 0x96a4cfc73f0c4e 0x268e10b865f0046 0xd624d4c7391719) (w 0x13ea4ddcf5700a2 0x87471444fb8732 0xcc00a8bb29397 0x5640af853d0a72)) (q (w 0xb241658c1293eb 0x23a405c88e68593 0x282e00288fa9403 0x1a9a46ec4e511b9) (w 0x2e72506c7e7109e 0xe345874a358c12 0x1d343a587f69483 0x2b0e1c783ee9553)))))) (q (q (q (q (q (w 0x154a567ce470df5 0x10025a2cb051796 0x25325aec1f71662 0x198a5b8c51d0c26) (w 0xc7c10187190bce 0x381a2f3c38f064a 0x1dc48d4b7f81fe 0xe3c18e4b8d8172)) (q (w 0x2f1e3168be09743 0x2362029c48900a5 0x75453d4bcb8c4e 0x2fbe3ab8b5497db) (w 0x14e2600c0fb1ea1 0x30a607d8c258a36 0x320e31d81b10c85 0x1e0a650c60f0c75))) (q (q (w 0x32ae33884af0e2a 0x255a606cc0d05bd 0x157a663c40b0d3a 0x32643374ccf8296) (w 0x1d9c18f4c998ce2 0x124c06a47678e32 0x2c8266ac421093e 0x1122590c5d31596)) (q (w 0xd40ad4c6b98d6 0x331e2e78cc699af 0x338607b81050f49 0x339640d88111931) (w 0x101a678c0711d69 0x279a682c401139e 0x3c5c2a64d1f8c22 0x180431d4d258a3a)))) (q (q (q (w 0x182c31d4d4989c2 0x1d7c0848d8a9aab 0x344c36b872b0eba 0x154638b85508213) (w 0x2cfa6b4c5170a6d 0x1db26c5cf5b0d8e 0x36563f387f7073a 0xc8a6cfc0f50f39)) (q (w 0x17144a54323952a 0x1742e54a958172 0x172432145cb80ce 0x5d26ecc4d91b97) (w 0x130406641758882 0xb6456144c181aa 0x37d630385529bbb 0xfda6fbc07110c1))) (q (q (w 0x6626fcc28104f2 0x602072c0e501d2 0x3b8a0c0c1a30b52 0x12ac27645a98d32) (w 0x2aca276c6430c7e 0xdb40d14ab38b9a 0x77c559436d8336 0x380e24184109567)) (q (w 0x277c2f3c4090bcd 0x385e07a87a49c0f 0x387e19c82fd04b1 0xc92714c3b51ab5) (w 0x5aa71ec27704ea 0x1a920b5c6531cf2 0x206c3a5876b0b3e 0x171426c84e109a2))))) (q (q (q (q (w 0x3fd41fa459f9092 0x17142cf86429c9f 0x190a2cfc1e717ea 0x2b72728c5c50d06) (w 0x182431f4add8d66 0x11ec2f6809c9cb3 0x398e15e80b0813b 0x399e3a285730699)) (q (w 0x31d4738c74f1645 0x204640788110fde 0x306e6f38c1b19c9 0x36543fb85d70ed5) (w 0x1fc441a83d907ae 0x187c30b874908ee 0x31d62e28dde8fe3 0x2c1a672cb310805))) (q (q (w 0x2eac5a14e758a5e 0xb443814bab83de 0x1afc59f4e778d2e 0x19f40288c6a9cf3) (w 0x1ce42c086531352 0x19f40288a5c9353 0x16c43b140518cf6 0x32e252ecb070e6a)) (q (w 0x74c32144f989f2 0x2e3c0dc8b3e98d7 0xbac5c48e5c9973 0x3be18780ee9713) (w 0x33720bac74102e9 0x76c76d4e5d8d56 0x3a463088a7a9cf7 0x1e7a265c4cb1cc5)))) (q (q (q (w 0x3a660338e6380ba 0x190a754c1c90c85 0x26ec2244eb983c2 0x7543214ebd9eae) (w 0x32de65b87729d87 0x2cf2765c80511c1 0x138475c4b3d8d82 0x3b663088a429d73)) (q (w 0x28f2774c61115c9 0x1cfc2644eef8036 0x34e639f8d388993 0x3bbe29b8eef0a71) (w 0x1a0277ac0eb0e69 0x1d0421e8653056e 0x322221ec6eb0dde 0x2f6460d46eb8c4e))) (q (q (w 0x3a061808e809837 0x236636e862d11b1 0x1e1a570c40b15c1 0x12c422d47998f32) (w 0x12c630684d10f06 0x116c23080370871 0x1834268863a9e0f 0x1dac0bf8b3e9e1f)) (q (w 0x1d244a9897906aa 0x3c5e39f8c6482ff 0x26f278fc79f1139 0xc0406a4f238c0a) (w 0x76c0bf4f2783f2 0x34b63088d2c82ff 0x5fe31f81e702fd 0xfd2731ce631035)))))))) (q (q (q (q (q (q (q (w 0x380c22e4f3984ee 0x18ac5264e0388be 0x3d0e3ae8c86949b 0x57220fc41f1865) (w 0xf4476b4f519d32 0x79c6208edd07ee 0x368415d8a149daf 0x329a6d0c7570f22)) (q (w 0x1e7c40d8f5389a2 0x206a7aac139027a 0x156c3cb4f599d32 0x194c169455b8ab2) (w 0x9c24f84209eb7 0x367e0818d9e9ebb 0xab23d5c4a90f55 0x13ea156c369050e))) (q (q (w 0x2a72538ca710e32 0x254c3cc8faf054e 0x2a763a486131c7e 0x154c2a6871b0445) (w 0x4e409e8a988447 0xfdc0ae82cd1533 0x3a5271fc1cd07e2 0xf343d14e958272)) (q (w 0x14b43b04f5f87a2 0x2bc4579800e8a5b 0x1c434c845c8ec3 0x29262948a4895e3) (w 0x223a6d6c21b1b59 0x28ca7b0c88d0172 0x27fc32d4a338c16 0x128c24f8cdc9ec7)))) (q (q (q (w 0x14642de87be893f 0x12d42cb89908947 0x1e1c3c2829f0dee 0x1d24656848f07de) (w 0x26f23dfc38f12f2 0xfc43b9829b090e 0x3d9667c8c1707ee 0x375a0b8c35502e1)) (q (w 0x38244004dd781fe 0x2b1a704c6a919ba 0x344442e867d045e 0x194c10a87d90fb6) (w 0x2aac19b485d867e 0x240408488ba9557 0x2a628480a88213 0x18fc32085b91c95))) (q (q (w 0x17bc6d048bb9c92 0x1c5469787969a23 0x9e43b64d2f8e8e 0x3722725c39307de) (w 0x37260298a45090e 0x254c7b3c2a7167d 0xb3e33282ce9ee3 0x4720b5c66502d5)) (q (w 0xec4693411d83da 0x272e09689ca9a4f 0x207a6bcc5ef1af1 0x2c04e481f8e46) (w 0xfb634883ec813b 0x37d27bac149001d 0x12147294df5884a 0x172e03885ca9ca7))))) (q (q (q (q (w 0x38fa164c2c91cb5 0x1a5c3504e3f80e2 0x2454346893e8d43 0x3dee2818c209cb7) (w 0x3df6472868d11d9 0x6527c0ce690009 0xefc0074f85811a 0x9641178950877f)) (q (w 0x375469389af04e2 0x141df830d042a 0x21c0ca43bf8672 0x16346c44195877e) (w 0x145c29c848902b6 0x2e447943bf93be 0xc2578a3c9a4f 0x4fc6c483bf12aa))) (q (q (w 0x14ec244844d0007 0x145c29c8d270b7a 0x237a1dfc583110e 0xefa46fc899020e) (w 0x3e040ca8583073e 0x14d40db8372832b 0xdb20dbc38f0812 0x12148cd510522)) (q (w 0x390c45043bf92a2 0x16f400188889f13 0x277c29c8e070912 0x349c22681eb0a2e) (w 0x10b2001c1950b06 0x41407b85cf1f42 0x12bc28b89df0a6e 0x23327c5cd8912aa)))) (q (q (q (w 0x3e2c2048f938f62 0x3e04693844d11c6 0x4fc1df81950006 0x6562c188868007) (w 0x2ab470f40038006 0x194c66982151baa 0x387e3568cf2877f 0x1ffa72ec4131cb9)) (q (w 0x199422687ff8c3a 0x145c7b787491e6a 0x3b7c1408a9c9f03 0x349c7b78f811eee) (w 0x199400186f30a2e 0x3b7c64f8c60953b 0x145c23985bd1eee 0x11fc68688f498c3))) (q (q (w 0x1ee264fca9d0ca6 0x3e06386867d0556 0x327e0018e5d193d 0x23d424bc75d092d) (w 0x2a760018a9d193e 0x327e79a8f6f1ddd 0x3bbe47a89b30329 0x61a7c5c5df1a65)) (q (w 0x11bc5ef84090f3e 0x225c0ae805500c2 0x177c69980a910da 0x140c28b8b171142) (w 0x108c05c88f30006 0x10c421986231b12 0x2a744768eef1b12 0x2cfa0c3c195027e)))))) (q (q (q (q (q (w 0x381c47141958476 0x85417e839f119a 0x3e3c47a423b8fe6 0x11be00184f9030e) (w 0x18a40f18db70f25 0x238c23f886d0dba 0x78e001818711ea 0x1e4c1e581d107e9)) (q (w 0x222443386dd0c52 0x8ec0f1889b08fe 0x11bc16082fd05fe 0x22e469381870006) (w 0x187473c8b4c830f 0xc45c8ced05fa 0xe0c388871a4e 0xc0c3c68f11d9))) (q (q (w 0xe2c18a9d000a 0x1cac46a82ab0cf9 0x319c52c41d18e7a 0x328a0f1c6d7092e) (w 0x13f421080090046 0x1ab424882110e26 0x9ac0f18ccd05e6 0x8ee7be800483c7)) (q (w 0x15243148ebd0006 0x31c446a446f8006 0x124636b8d130f26 0x13e6452868d1159) (w 0x78c23784911ef9 0x16ec00180050a62 0x120f1c003000a 0x3aac390446f8b76)))) (q (q (q (w 0x1ec410a87cc8923 0x203447247cd8ca6 0x29146d286a48fe7 0x3ec6cd86e9109e) (w 0xd8a374c749021a 0x16f46c4849101be 0x145c4ef853908a2 0x1e6206fc0051e6a)) (q (w 0x114642c84770c26 0x1ffa071c51701c5 0x31843a48f6f1e6a 0x145c0718613922e) (w 0xc0f1846f0de6 0x145c30940e38cca 0x19940f1846f0de6 0x1d2406f47ff8006))) (q (q (w 0x114206fc5171ede 0x3dbc33280df08a6 0x1bcc3a48f350a2e 0x1ffc00180e308de) (w 0x982228c1e311ea 0x217432e80230e0a 0x194c3d882150f9a 0x1f360f188f48f63)) (q (w 0x221c46689cd0f61 0x14c406f86e90fe6 0x1a6433286f30172 0x3cd428b8f6f000a) (w 0xefc46647ff8e92 0x1bcc06f86e90fe6 0x145c7b780050cca 0x1f343ff87491e6a))))) (q (q (q (q (w 0xc237845101c6 0x11bc37985170c26 0x37e332800303c6 0x38e19f83bf0f61) (w 0x3df405c80df11e5 0x2912001c003000a 0x1d243fb8d950bae 0x37e3f1882f08ee)) (q (w 0x2de20f1c5c50edd 0x165c3b7433f84d6 0x136479643bf8e96 0x23e400188fa88a3) (w 0x12b458146139206 0x18ec59b82a70dea 0x25ea374c953167e 0x105c32f474b8736))) (q (q (w 0x1f363a08b248f63 0x2d523f9c1230309 0x67a3ffc6a91736 0x118c7c0480d8132) (w 0x1d0433d821d042a 0x118e66e8cdb0ca6 0x20be05c80771239 0x2cfa42ec4af1ed9)) (q (w 0x2be2481c4ad0956 0x11da4bdc4e703a6 0xb3c45947fb8ff6 0xa9c33a42cf914e) (w 0x1b9446a49df8542 0x2c9616c8ec6953b 0x340a401c8031c05 0xa8c5d44b7983b6)))) (q (q (q (w 0x8d2151c2fd1602 0x28d448a4b018892 0x8441b64ba9927e 0xa4466e865d1eba) (w 0x3a6c54242918ca6 0x31c6307881698cf 0xd8a651c4e11d51 0x14f429c85190a36)) (q (w 0x3626307881a999b 0x30426cac5f5188d 0x114a6dbc5bd0b9e 0x79c23b85391bc2) (w 0x381e30086070a2e 0x151e0ac854702bd 0x11dc6e5cbc51b95 0x180678c86070c02))) (q (q (w 0x31aa73cc6091ee1 0x8a43804c6b89ce 0x36c422f42298c76 0x214442987ef1d32) (w 0x79c5fd46d38da6 0x214e5fa8e4e90a3 0x19c21a7c34f1635 0xbb26d8c6c5044a)) (q (w 0x26843b542ed85f2 0x2a7e0ea8a9e85f3 0x190a21dc43b1e15 0x35a2727c1e10b9a) (w 0x14bc77a4d698b8a 0x3a6e26886408a5f 0x3aae37688d50f2d 0x213c23b86a51dbd))))))) (q (q (q (q (q (q (w 0x3bd63048ae89ddf 0x1d2452281710edd 0x3c2e34c8c3882e3 0x268257fc09915fd) (w 0x34c44cf4f19858e 0xafe37282be9a63 0x11fa680c5cd1a01 0x217e36b849710be)) (q (w 0x1e5a796c6b91ec5 0x114a33cc55f0cf2 0x3a640af815d027a 0x3cd65ef84771036) (w 0xa6414f8f3b0ed5 0x26f41e883f50d4a 0x205c4268c4119f2 0x11447a98f349edb))) (q (q (w 0x1eac23b4f3597ba 0x3d967b286429edf 0x3e066d088d90b55 0x3e3e14c829f0ce9) (w 0x34ba7cac9df07ea 0x4fc2a94d2f8796 0x2e564ce8b949f2f 0x172431d84870ed5)) (q (w 0x4fc2cd8b949f33 0x2e5630581cf12ba 0x265a79ac1cf1e69 0xb042d446338c66) (w 0x6c430f8f0c932f 0x741244f9b8c2e 0x1a7c73b4f9d802a 0x3e7e2e48d549cef)))) (q (q (q (w 0x26da7d0c6030fed 0x11411b428b8516 0x3e960e588609f47 0x3aca7c1c6bf1f05) (w 0x9dc37e4eb380da 0x11f47a14fa98eda 0x1c0413c8c0c9e87 0x2ecc29d4c0d8df6)) (q (w 0x34c24c80a29f57 0x28e13582e91762 0x392432082771e7d 0x3b6460589e117e6) (w 0xf540ea83f508ce 0x3b6619d8b3a85d3 0x1c3a79fcb891d0d 0x1b7427a8793055a))) (q (q (w 0x17742f5847f0c52 0x1d5c4b586a916aa 0x3b6676c88cc9f5b 0x1ee20ddc6290375) (w 0x3ece39e86d70ca6 0x24a2562cac51199 0x37544664dc39b86 0x2a962448aa49bab)) (q (w 0x23ca7dac4f508fd 0x194c6694fb780ee 0xec417a84029f73 0x1cf43ae879085eb) (w 0x2d946bf83369f77 0x3ef62e389229aff 0x2a9a7dfc1e707ed 0x1d127e0c9bd0596))))) (q (q (q (q (w 0x2e242034fc78e76 0x31d447343b5876a 0xed447988eb11d2 0x15bc2bd8887067a) (w 0x233447788e50b02 0x18ac7a14fc99a1e 0x3f2e50088f29e87 0x37ea7e6cd8d11cd)) (q (w 0x3f344744dfb820e 0x3f262b78fc90af6 0x5aa382c7050509 0x3f24472416b8dae) (w 0x3f265fe8d0f110e 0x364471a83fb0e89 0x283c47343fb8626 0x23a42c088eb0af6))) (q (q (w 0x23941fd856f11e6 0x3bd447343fb9f92 0x283e0e088e917fa 0x5be389816f0e15) (w 0x283e2b7857b141d 0x1c4c0b7846d08e9 0x23cc46986a905fa 0xd1c7e48781141e)) (q (w 0xfec5e088e507f6 0x23ca0b7cd0f110e 0x3d8449b889b1dea 0x15ec700888f111a) (w 0xfee3a1888b0ade 0x70419880f102b1 0xecc58b88aa88db 0xfec77a813f08da)))) (q (q (q (w 0x358439485810382 0x15ec473833d11e6 0x15ec5008e0111ea 0x3f244728549119a) (w 0x242a1fdc16f1a1e 0x23a219ec33d1f8e 0x23341fd833d0ade 0x247a0b7c8ef02de)) (q (w 0x34e219ec0770172 0xe1c60143fb8c4e 0x11d62458c9c88db 0x1d2c1cd85cd15f5) (w 0xdc5ca8e448e97 0x25743208e490952 0x26740ae860b19ea 0x183c4fa48d3839e))) (q (q (w 0x41c2e28ae91ca2 0xe6c7754937839e 0x226c75a8924941f 0x2b7617b8adc95f7) (w 0x2c5e4548003114d 0x2e5649480031239 0x3e6437481a70945 0x18444a98faf0c7e)) (q (w 0x171452282810e92 0x6060c08198834f 0x3bac374c27f0649 0xf644de4bc18732) (w 0x8643f94c0387ae 0x254c4df89788433 0x17142e688a68fe7 0x20be4178928937f)))))) (q (q (q (q (q (w 0x373264ecb8d124d 0x36463a481690d7e 0xd1c471838f0649 0xcac014821f119a) (w 0x33746a9828f0406 0x1ca6e6c0f10a86 0xa41258133001a 0x3b4c47585810fb2)) (q (w 0x221c329834711c6 0x23346e688e702ca 0x1314232844880e7 0x343dc865b046a) (w 0x87c099826b051e 0x391632987390052 0xac2328a390265 0x1cc7228d530fb2))) (q (q (w 0x37340b286530e72 0xcac70c8d528057 0x3c42a485170056 0x314a015cdcd11ce) (w 0x196c210815f0382 0x87c56a8071051e 0x39c47183471172 0x233409881331da6)) (q (w 0x1f64475832b0052 0x23a42b7856b11ca 0x221c6e688e70056 0xa632980f102ca) (w 0x354c32e84190d79 0x23d2015c21f0ca6 0x3cb423f40739b9e 0x59619481a28263)))) (q (q (q (w 0xca61a08f031171 0x275447a86091485 0x23bc0b486bf0652 0x159447488410a82) (w 0x238a194c6530afe 0x23a442083291ac2 0xca639c857f0aca 0x11fc13783111491)) (q (w 0x2411a8a63166a 0x280432982c50016 0x1bbc13588be846b 0x194c11a84790d6a) (w 0x11fc2f28806846b 0x227c73f8bbd17d2 0x9be39c89c91d06 0x9bc11a8e090515))) (q (q (w 0x18c439c8a3f1ac2 0x28042b9865302d2 0x25aa11ac8e50652 0x9be7ad881f1c12) (w 0x22846a98409176d 0x1b9c34086450496 0x194c0b487390882 0x28042b9888711ce)) (q (w 0x1564593424b950e 0xdac0758aad13ca 0x1ad423f8a490a52 0x194c39c877b0eee) (w 0x2ac4436428b9eb6 0x9543bf80cf06fa 0xaf424f8a2d0d6a 0x1d643778d8308fe))))) (q (q (q (q (w 0x92c502828b0eae 0x238c32981690c62 0x23bc5438573110e 0x280439c8e6704de) (w 0x33e4728329046a 0x33a125c4a708fd 0x399c13788ef0fbe 0x8d447181e70e72)) (q (w 0xca45008573110e 0x287429e40cf91ca 0x238c78188ee84ab 0x9bc704898284df) (w 0x8d406789d71172 0x33e39c88e50652 0x15ec11ac56f1401 0x15dc2b58a008517))) (q (q (w 0x33e14580cf11d6 0x23cc3298de31631 0x23ac2b588e9019e 0x14602887108517) (w 0x2e2c23f85df1141 0x397c02884a10db2 0x67215ec6530c92 0x22841d3817d03ee)) (q (w 0x1aac5c5827108fe 0xb450c42c58d5a 0xb1432d865d0e26 0x160436c86db0e0a) (w 0x358439382bd0052 0x23a428b8a870ca6 0x23cc2bb88e70ad6 0x142162c739019e)))) (q (q (q (w 0xaf416289a90c96 0x2a1c1458d610e4e 0x33c47986530e72 0x239c2b588e90a2e) (w 0x22fa028c8eb0aee 0x1af4210865d043a 0x8cc22484791446 0x1ee433e867b04d6)) (q (w 0x3d740b242338ca6 0x21b432d865d03ea 0x1bf46ac88a10d36 0x358447182d9098e) (w 0x1a5c2c288870ca6 0x1afc5fe88b911de 0x16042b580510466 0xa439c88eb0aee))) (q (q (w 0x59606788f3150e 0xa2e28b8e190cb5 0xe9c2d886e50ec5 0x66c0d1852f1662) (w 0x35445c588a103ee 0x23341cf834d0516 0x23a428b865302ca 0x144119858511ce)) (q (w 0x23ac2bb85810ad6 0x23cc54380290e72 0xe7c4ba4165819e 0x19720cdc5b511ce) (w 0x1a6c2f6865b1b7a 0xb6426386fd1142 0x5940cd8d6111c6 0x161444388f30ca6))))))))) (q (q (q (q (q (q (q (q (w 0x22e4477869711d2 0x14411986bf17fa 0x23ac2bb85810ad6 0xa42028c739019e) (w 0x21b42da88a103ea 0xe3c5588afd1c86 0xa4466839f11c6 0x23bc54389d7147e)) (q (w 0x160406788f30e72 0x1614443857711ce 0x2c620b2c05111d6 0x1440b28de3147e) (w 0x1ce4475856b11d2 0x14606788f30ca6 0x3cf44668ed311c5 0x1ce454389d7147e))) (q (q (w 0x59602880cf11e6 0x239a0cdced3110d 0x40c77d416582ca 0xa2e43588ee8467) (w 0x23cc1458de300e5 0x159444388e511d2 0x33c0b2857f0af6 0x194c02881690d7e)) (q (w 0xd343848d0e82cb 0x5a435f83e505b2 0x23bc0b288b90ca6 0x1d74098428b80a2) (w 0xc44292429191aa 0x24015826d0262 0x15ec1488b01001a 0x5ac0b280cf0e72)))) (q (q (q (w 0x5a437289c90f02 0x3742006c65300a2 0xd2400688e7073e 0x5ac474828b11c6) (w 0x33c47980510f02 0x155458381a0801b 0x1d7c45f87910942 0x952015c26d07ba)) (q (w 0x127c01582710d72 0x194c0b486e50e72 0x288c204883a8057 0x37ec450837d0056) (w 0x13842e2839f1c86 0x399c44388e511ce 0x342b9856f0aca 0x22e432987390052))) (q (q (w 0x5ac47788cd02ca 0x33c47980510f02 0x194c6c8400d950e 0x23cc00688f500a2) (w 0x1c4c3774029819e 0x9ac21084790926 0x196c14288bf005a 0x239c2e28a8f151a)) (q (w 0xa4474856f0aca 0x23cc00688f50e92 0x194c0288169019e 0x1ce46b0400d82ca) (w 0x167c4714029801a 0x221c47288e70052 0x23cc2b9856f0aca 0x59445c8051019e))))) (q (q (q (q (w 0x162c1a18a868053 0xa400680510c62 0x145c20485368057 0x1204703863e8263) (w 0x22e432981311446 0x33c473802911d2 0x161c44381e702ca 0x23d2098c0510056)) (q (w 0x79c0988de31dea 0x239c0158587110e 0x194c02880cf11e6 0x23d2015c02911d2) (w 0x79c1378de31cb2 0x15fc2bd888711ca 0x194c02888e30056 0xa447481651172))) (q (q (w 0xac70080728057 0x1afc006802911d2 0x23cc028865302d2 0x5ac1374029819e) (w 0x22e402887811c02 0x15ec472800d02ca 0x239c2b288e900e6 0x33c47980290b8a)) (q (w 0x194c02881690d7e 0xa61bf895e801b 0x2b32015c52d08fd 0x107423f4051836e) (w 0x33e38c8cac80e7 0x2282098c6231f75 0xe4c3f341659666 0x5ae067831e82d3)))) (q (q (q (w 0xfdc16682c31175 0x6de30581d51882 0x228212ac7a70c01 0x1f9c69a426f9cfa) (w 0x2e463a88f2850b 0xa4634189bc8517 0xcd215ec0b90ff9 0x2bf2162c30d0236)) (q (w 0x1462e2838f00a2 0x19f2188c79d1901 0xca65568271088a 0x2c22195c6e31a2d) (w 0x512062cb1b018a 0x3d821a0c6410b2e 0x23ea1a1c5870ade 0x23ea1a4c8f90172))) (q (q (w 0x28521b5c8fd0ad6 0x21ea1cfc6e30c5a 0x16ac44f43dd9c62 0xae187802a888b) (w 0x1db2187c16f11ed 0x391a07cc39901f2 0x112637e8703090a 0x23ca232c00d11d9)) (q (w 0x2332242c0b910ea 0x1ab478b43b38766 0x1c3c3a38a8c893f 0x398466645258f1a) (w 0x7cc1808d5e8a5b 0x4a6094841e8a5f 0x107e2cd813f11a5 0x1506033810302b5)))))) (q (q (q (q (q (w 0x25e22aac13f1d65 0x10020d3c5c5034e 0x1ffa2acc4051ae2 0x166e204820306fa) (w 0x16c63648c0b0e01 0x37240f18c551489 0x183430187490b8a 0xba630882e88c8b)) (q (w 0x23646d08c8f17c1 0x182c20f46498e7e 0x4ae09588cc883f 0x192e36f8d4f0f1d) (w 0x2bd235cc2731725 0x181c74d46d99d32 0x47e08f88cc8dcf 0x2332377c69d0ee5))) (q (q (w 0x16e431f430d861a 0x1ce638f80f88e0b 0x1d8e3648c090e01 0x2df219dc33b1199) (w 0x3fc46d479d84fe 0x9d431b47b983b2 0xe2c6fc83f7195a 0x2a9426d84608c6f)) (q (w 0xef61de88cc8ffb 0x2332107c20f1199 0xccc466432f865e 0xcc619888cc8667) (w 0x23321d2c3a51199 0x49446643b18762 0xcd619a88cc824b 0x4ca19bc3371199)))) (q (q (q (w 0x49c46641338626 0x45e08b88cc824f 0x233208dc11b1199 0x4b446641238246) (w 0xce619c88cc825b 0x2332109c2131199 0xeac466430b8616 0xeb61d688cc8757)) (q (w 0x233210ac2151199 0x874466421b8436 0xd36189834c843b 0x233210fc313043d) (w 0x2b1c46643c18782 0x3ae18980ea8fff 0x233240fcb991199 0x27b4466483b969e))) (q (q (w 0x21ee51288cc90eb 0x233245fcb091199 0x2dac46648d396ca 0x260e5af88cc92eb) (w 0x2332431c8631199 0x25fc46649a9988e 0x27264f788cc92ff 0x23324ebcb3b1199)) (q (w 0x348c46649e599be 0x27be69588cc93db 0x2332502ccfd1199 0x25dc46649c5938a) (w 0x28666b288cc92ef 0xf1a50ecd731199 0x35bc46643c78626 0x28965f588cc9447))))) (q (q (q (q (w 0x233251ccdc51199 0x38044664a439ac6 0x2a1e7c888cc94c7 0x1942558cfc51199) (w 0xddc46646518626 0x1d56189875486ef 0x23322d0c3130b41 0x152c46640db81b6)) (q (w 0x1f4e3e988cc8a97 0x23323edc7db1199 0x270446646698cd2 0x2b1e71088cc9383) (w 0x233256acb531199 0x1694466496192c2 0x2c0664888cc8b4b 0x153a1e2c3130789))) (q (q (w 0x272c466454f8626 0x210618988409397 0xdb20c2c1851199 0x38a4466436d8626) (w 0x270e4e188cc9613 0x233246fc31311bd 0x36b446647618ec2 0x38e07188cc9633)) (q (w 0x2332593ccd31199 0x118c4664aab9556 0x2cd663f88cc88c7 0xd3a59dcd951199) (w 0xed446643138626 0xbd617a88cc869f 0x23321dacd7f1199 0x86446642c5858a)))) (q (q (q (w 0x2d3e7c288cc8433 0x23325a9cfb91199 0x28c446640c5818a 0x28c6528853a919b) (w 0x2472528c0150026 0x9225afc921001a 0x1ec216dc69505b6 0x185c60147b18ca6)) (q (w 0x37544d74b658c3e 0x1246299849096d7 0x14ce481885d08bd 0x209608688250649) (w 0x2df60d681af12a5 0x117a5c5c69311b9 0xc925a0c2471682 0x1b46eb4b99840a))) (q (q (w 0x1c4c2498662976f 0x40c70644938d56 0x1fc679887f0977b 0x24a25f5ca5308fd) (w 0x1cd2601cb5f0172 0xcd239ac75f0616 0x197a623c30b0756 0x1cfc62e4c5392ea)) (q (w 0x5a61c1816898ab 0x2a2377c5c90ddd 0x3b62311c6230bbe 0x18ac3c64c5d83f2) (w 0x3baa63ac73f0eba 0x8141cc824304f2 0x1e7c724881a98ff 0x3f520a8c10302a2))))))) (q (q (q (q (q (q (w 0x1aac32d4c81840a 0x123c3524c918826 0xe3c3b78cad19a7 0x33f602d824899bf) (w 0x3e8268bc2eb07fd 0x2914787863b0ec6 0x13843498979070e 0x8543344d238e92)) (q (w 0xc8e10183229a57 0xab651d82ad0e15 0x28ee1e0811f0661 0x334e1328cd31e39) (w 0x23a26a7c75d08fd 0x1c643b64d5180ee 0x22841cd88f29ab3 0x1c746d888429ac3))) (q (q (w 0xc9418f8205040e 0x31e16380c69ac7 0x22826b2c13f11d1 0x15d44754d6f8b9a) (w 0x1d74648847e9ae3 0x113420f4d738e56 0x316e3928c5a9aff 0x360e03b841f11e5)) (q (w 0x23cc2be8d7f110d 0x35c42b188e900ee 0x21ea6b8c57b11e2 0x37845764bff97fe) (w 0x180630085478a8e 0x1b0c2188ad30a99 0x267412a454d8c0e 0x33ac10542558a7e)))) (q (q (q (w 0x8f476883208a7f 0x1fc63f88b60847b 0xcd2569c0370f4d 0x3a540ae4d7f8436) (w 0x31cc7b389e09b23 0x21144268aa70f46 0x36563b486a51e1e 0x36526d6c61117e5)) (q (w 0x17cc6454d958502 0x37c45eb8f549917 0x36f639b8da09b63 0x1c1a6e2c03f1cd9) (w 0xa041f74dcd86fe 0x36526e8c2d50dfa 0x17145228f9906aa 0x36563a4895303c6))) (q (q (w 0x29326f0c5150a75 0x179c77b4a4d8c5a 0x378e1c781070bcf 0x380604b81270345) (w 0x38ca703c17510bd 0x13846594e0d89c2 0x386626986fa9967 0x197420482031461)) (q (w 0x5b2518c1070cb6 0x3cea710c0790292 0x38a636087631c76 0x38c620584d908b5) (w 0x3892722cf3907e1 0x440aa87a51d76 0x1144230851b0312 0x2a9c20584d91c46))))) (q (q (q (q (w 0x29142178281199a 0x18342e281e30c8a 0x5563a4868d0c06 0x62630b861f08ed) (w 0x1f7438a880f1931 0x3cea322cc4f0f0a 0x19ca64ccc090532 0x15c01a8c130d0e)) (q (w 0x14dc0ae871b006e 0x4142298a3d1d2a 0x114e23b881b13ea 0x33aa712c1d51ed9) (w 0x7410585190816 0x41c55a85390a7a 0x397e38c8dae99d7 0x3986302860f1c49))) (q (q (w 0x146c01b810d1da9 0x38c429e8bb51e0e 0x146e270840b15c2 0x28f2718cc011999) (w 0x14dc29c8483020a 0x14f424189f49ccf 0x1ea63d4833493eb 0x1dfa60dc6c11835)) (q (w 0x17bc5e5899f0fda 0x17741258ccc8fdb 0x16ba125c5b50bd6 0x2c4b645af8d32) (w 0xfee3ab83fa8017 0x3ae31080eb1491 0xcda2eec4bf1e5d 0x13322f5c3390426)))) (q (q (q (w 0xaec1f146218d7e 0x5860b0855e92db 0x12842fc86571491 0x304476545fb8bf6) (w 0x186425b46579036 0x259a25bc9030d9a 0x28d444a49678d82 0xbe678282f89493)) (q (w 0x3a6e45d8f531e45 0x81c6b18bbb1cad 0xc9438e8305060e 0x2b4a6b1c691063e) (w 0x46230845b0022 0x2b02114c8d50451 0x107435e4ad38b8a 0x85c3298d530cba))) (q (q (w 0x34e46c28806883b 0x321664288e69b0b 0x23ca1a2c34513b5 0x276e10b86531a6e) (w 0x34dc5ad8ad501c5 0x239a071c2170ca6 0xd145ad88e300a2 0x38c4ed8217010a)) (q (w 0x26fc7de88b281c7 0x2b565ad8c8493b7 0xb4c394830b0651 0x85c6a980230ca6) (w 0x3ad63a08a009caf 0x395c19a83ad0652 0x194c68587d905a6 0x85c6a9802316b6)))))) (q (q (q (q (q (w 0x3aee5ad8eb49caf 0xebc575caeb11cd 0xb4c5ad8ebb0652 0x2b546a980230ca6) (w 0x264c23f4ebb842e 0x5f60d0817d1cea 0x5f40e08e9111e9 0x2bac47788e50346)) (q (w 0x34dc16985b50652 0x194c68587d9145a 0x354c013802316b6 0x3ad475d8ad5042e) (w 0x24c20becb5b15aa 0x239a0d0c9250172 0x3447488f108de 0x20ae415874116b6))) (q (q (w 0x6442388aad1345 0x23d20c8c6531056 0x1a6c39e8471948a 0x194c69b88f30cba) (w 0x1072415c17d042e 0x644136882b1402 0x6620c8cb5b0e82 0x1ed428a8b07075e)) (q (w 0x190c0e0853d0a6e 0x239c47788e509c2 0x102401180270652 0x34dc6858d530fb2) (w 0x85c5ad865305a6 0x23ba013c19102fa 0x23cc47288f51a46 0x23ca0c8c17d004e)))) (q (q (q (w 0x208c34d819988e2 0x646013817d0322 0x2914169c69b1571 0x23cc47388f503d6) (w 0x85c5ad819101c6 0x2b02071c02702fa 0x64610b810705a6 0x22840c8835b110d)) (q (w 0x239c071817d1c86 0x238c01388f316b6 0x23cc5ad88e700a2 0x9e00688f1004e) (w 0x23ca071cb5b11cd 0x102472b817d12ae 0x3e4c10b8cdb0d36 0x23a2013c0e3004e))) (q (q (w 0x5f647380e38006 0x85445c419191d6 0x11e423e85f885a7 0xd6e2728f688653) (w 0x23aa130c2611171 0x107647483af8ada 0xcc2238c3b3066d 0x12844d244e59a7e)) (q (w 0xcc2250cd3f12fe 0x14ac5dc48238e62 0x3c31d8423028e 0x612415c4e114ce) (w 0xcca4abc11f0766 0xcc24d1c117061a 0xc3447a897906fa 0x3c6428c5d022e))))) (q (q (q (q (w 0x1d9419d85670122 0x21b455988a08123 0x86010808112ae 0x25e447a873f1055) (w 0x45c4778aab06fa 0x159c0078091190a 0x1d9419d88e50042 0x2ee2010c8b900aa)) (q (w 0xddc31d89ad0e66 0xcec55988a1023e 0xecc450408189c6 0x321443680811566) (w 0x159c03c804711ca 0x15c43b280210292 0x862010c41d11d2 0x15c447440818762))) (q (q (w 0xc42688ccc8123 0x866007891d121e 0x228466684d11d51 0x4944df80f10062) (w 0x25dc472841d023e 0x3b640b183a89057 0x2acc43981f9029e 0x4944df89ab1212)) (q (w 0x328c48f43a9823e 0x47c4df83a91212 0x107441581251356 0x159c47343a98122) (w 0x25de10e89569057 0xcda1eecad907b9 0x17fc78b83b10436 0xcec76c81c10c7e)))) (q (q (q (w 0x232e46588e49357 0x3c0e489771141 0x7040b681470292 0xcec4d588cb0c86) (w 0x23d24bbc82b0b8a 0x69c48b49ab834e 0x20ac4bb89aa945b 0x23a401080910752)) (q (w 0x3ac44384021883a 0x7bc4c14091914a 0x22ba1d4c33b023e 0x18ec2e388691716) (w 0x5b4023855f0bfe 0xc3410e800f0292 0xcdc4d680910e66 0xea469f833b09ca))) (q (q (w 0x1bc16d421d87ba 0x21fa4bbc869115e 0x190c66681df1e1e 0x80c04889770b8e) (w 0x234c3ec41df87ba 0x45c007803103be 0x22e419d80f10246 0x23cc1d485311a7e)) (q (w 0x25da0efc41d0042 0x24410181c11d5e 0xf740ef8337043a 0xea469f88b90676) (w 0x23a420e802111e6 0x12544b68b7a8123 0x31bc4db8e8907fe 0xea40488b890d52)))))))) (q (q (q (q (q (q (q (w 0x34fc20e86310676 0x246298802111e6 0x1c0c27084150431 0x1a6c2fd874111de) (w 0xc2c1ba832f0ef2 0x2efc0788123022e 0x101c4c185b50582 0x34fc3188b67117e)) (q (w 0xcec0fc834f0a62 0x107401088f30122 0xc3427241df91d2 0x28a10cc33b022e) (w 0x2403c83e30156 0x2ec4138400983f2 0x20ec040802507fa 0x3884185800f177e))) (q (q (w 0x77c08f8a3b0cd2 0x23a419d809103f2 0x8447982191a7e 0x1e641588e8804b) (w 0x2d42040c5c702c5 0x15c40128b9709d2 0x23cc2b388b900f2 0x3612012c8e90042)) (q (w 0x944bf87570942 0xcec01088f30ace 0x8620e863111d2 0xdec0b680e91ee9) (w 0x26bc129830b0ebe 0x17ac107895907fa 0x47c1d981ef12ae 0xf7432140258676)))) (q (q (q (w 0x7e45a781c100f3 0x23cc01289bf01b6 0xd12012ca390a96 0x844748025042a) (w 0x59c76c4091883a 0x8420e80250122 0xd14010402591d2 0x218a048c021042a)) (q (w 0x1f419d800f022e 0x2460108091010a 0x288a051ca2d1211 0x47c1d981ef140a) (w 0x2ae2da833b13b6 0x17ac00781491bb5 0x36e10c8d3f0676 0x3a648485c71149))) (q (q (w 0x2ac19d8d2b15d5 0x7e403c40ab9472 0x15c405581178382 0x47c71580788293) (w 0xff46ea800880f3 0x34fc19d807905f6 0x864091800f023e 0x2ac2b8814901b6)) (q (w 0xcec08b84068013 0x28c7088e9a80f3 0x251c3a6869d0d3e 0xa5c4bc876f0ee6) (w 0x255c03c837d158a 0x2ac51c8b6b042a 0x2445a7800911e6 0x10744748021004a))))) (q (q (q (q (w 0xc2c4e7400991e2 0xddc010c4070802 0x9619d81ef12ae 0x2647485730011) (w 0x254a03ccd691a4d 0x1cbc19840918c12 0x2ae19d83308147 0x25641388b6d07fd)) (q (w 0x26b4055830b0436 0x2ae0c2833b0146 0x36e49a8a33115d 0x246c037857d1219) (w 0x80c34a800505b6 0x38ac31f41178012 0x5263b2891b13b6 0x29ec2be8d0910e1))) (q (q (w 0x1a5400281491c56 0x45e08b887682cf 0x77e4758c6b10d9 0x2410ac07711cd) (w 0x246c51a89868433 0x23c210ec00916be 0x86410e82538afe 0x2469380ab11ea)) (q (w 0x15fc48f421d91e6 0x349c10c821d1286 0x23c210cc00911e6 0x2451a821d88ca) (w 0x7242e68e5885b7 0x23c40048587114a 0x23bc47a88eb05b6 0x59a16dc2190156)))) (q (q (q (w 0x7e447a81170c12 0xcc445c830b1a0a 0x86416d88ef13da 0x2ac0c2833b0012) (w 0x15240c84025804a 0x161400488f10c62 0x9601281178af2 0xff41e5809111d5)) (q (w 0x258447a830b18fa 0x844f741678b12 0xff41e580908043 0x23cc01081668123) (w 0xcec0048549069e 0x8601280ab030a 0x23ac5358d6f0c7d 0x840f781c10a92))) (q (q (w 0x23ca010c0090156 0x28c010816796aa 0x2ba2010c0250676 0xddc71542198382) (w 0xb6e63e83010616 0xb6c1fe83cb0f0d 0xcec00482191dea 0x23ac53589a70e92)) (q (w 0x152405580250042 0x59c05588f50012 0x86012833b0146 0x7f4682830b0661) (w 0x8619d81850042 0x17fc47583dd1c65 0xbac5df82b10f26 0xec44ac8ac5074a)))))) (q (q (q (q (q (w 0x23ac4df8d1a804b 0x14c469f88f30766 0x9420281c10012 0x45c69f88f30676) (w 0x9601083b112b2 0x22e43db869511e1 0x242c388ef169e 0x2ae2c388f08147)) (q (w 0x3afc1b289bf0ee5 0x18bc5a7869b0eba 0x2b1436f8d070e16 0x34fc47983b306fa) (w 0x25646b380090a92 0x2ac0028c7d0762 0x2429880250146 0x9608b8021074a))) (q (q (w 0x355c2868d710291 0x341c52987110bfe 0x2b144ac8c5d0dbe 0x34fc47983b10766) (w 0x31f401281170042 0x38ba012c021074a 0x28e475863f12f6 0x23cc1d980db0ee2)) (q (w 0x10140e081f91a7e 0x9419d83b112b2 0x2ae00481170042 0x38ac45581c510ed) (w 0x52405180da8293 0x34fc47983b30012 0xe945df8025022e 0x2ac15887930bfe)))) (q (q (q (w 0x841d88959158a 0x28e34a8004804b 0x254c45a8e1118f5 0x22fc47583cb14d6) (w 0xecc00485490676 0x45c0108d3f11e6 0x3962055c1f9004a 0x34fc47983b31ade)) (q (w 0x9447588f50012 0xecc08b80ab0292 0x240c5d640218042 0x26d401040258c32) (w 0x36e34380048157 0x3c415e84851155 0x45c00480ab023e 0x1f445c40098042))) (q (q (w 0x1f639b8a3e8043 0x2ae6878a2b08c9 0x6d203ec07d1171 0xcb449940ab8156) (w 0x23a20a4c00d022f 0x23b2055c0ab0ae6 0x59e47788eb146a 0x2ae2bf80ab11cd)) (q (w 0x23920c2cc8f11e5 0x97445c41b59b4e 0x7f625d8710838b 0x3d5c36b8ebd196a) (w 0x9760ba8bea8433 0x18b44c9872b1a25 0x1b5c63a825c8563 0x3eca16dccb504bb))))) (q (q (q (q (w 0x35ca151c3df0546 0x1cac16d82191a1a 0x1b5c39e82a30f1e 0xb6e1aa8c4e8547) (w 0x922175c2f70529 0xa6c421422b8456 0xfdc01983f10f72 0x3fc1c6815f02b2)) (q (w 0xcee0808b208663 0x60200cc0190721 0x9b41de809901ca 0x71c0e6888081cb) (w 0x7540e688908303 0x3b947058890838f 0x962128024868b 0x3a1a7c50313c5))) (q (q (w 0x343440e802b8056 0x194c7ad8d41118e 0x9c4a88e690e7a 0x9e4a88e690b76) (w 0xd9647480771401 0x1e5a1bac37d1349 0x1ad437e86bf178e 0x9c1b2873f0eae)) (q (w 0xf2c5d288ef07ce 0x2f1465340278d36 0xe2c7678377937a 0x9c1ba437b83aa) (w 0xf2c1b2899f11d6 0x1f9c1bb4027974a 0x170c2db83f705aa 0x239c01383cd07a2)))) (q (q (q (w 0x267c47581d511de 0xdd61e58ba506ca 0x13741e68bdd1379 0x75432183f109aa) (w 0x23b21bbc2d50596 0x239c28b800d1b2e 0x2ff42bb888711d2 0xe4631885850ad6)) (q (w 0x16ec7be821916e5 0xd9447988e90796 0x383c3628a1a874b 0x1a6c47686fb1e3a) (w 0x9cc10882951aa6 0x3b2401888ef099e 0x150c2d6800f0152 0x2b9c0cf81a301ce))) (q (q (w 0x17a41db80990626 0x22844368bd1179e 0xa746a58eb30a82 0x2dd413688e5027e) (w 0xe941b288f311d2 0x6442bc88870aea 0x39e318839111e2 0x221a0cfcf3511cd)) (q (w 0xefc38243139f4e 0x1aec4ce8ce88723 0xe960e7813f0c16 0x221a1d4ca3f1171) (w 0x15ec1a143e38012 0xf9e4178c028687 0x3d0a167cd27059d 0x1cf41cf44018e7e))))))) (q (q (q (q (q (q (w 0x1056280852e873f 0x323220ec3df1a2d 0x2ba469344e587be 0x14be6b885a489d3) (w 0x31a2a1c7571a71 0x318469340c78d16 0x161e14f8c988a97 0x19e20b5c38f02d5)) (q (w 0x17146db45898e7a 0x16b63ba8bfe8b4b 0x3f02218c431096d 0x414528427984f2) (w 0xbbe17788b8896f 0x22e2178c2f11171 0x83c45c42f385e6 0xb9617288b8841f))) (q (q (w 0x22e217dc2fb1171 0xd1c45c42fd85fa 0xce619c88b8868f 0x22e217fc2ff1171) (w 0x93445c42e785ce 0x22604488b8849b 0x22e2045c08b1171 0x21445c408d811a)) (q (w 0x20e04188b8810b 0x22e203dc07b1171 0x84c45c407f80fe 0x8b611688b88427) (w 0x22e2117c22f1171 0x84445c42318462 0x85e10b88b88423 0x22e2043c0871171)))) (q (q (q (w 0x2a8c45c425184a2 0x96612c88b88bd7 0x22e212bc2571171 0x96c45c425f84be) (w 0x87e11c821e84b7 0x24a1a8c23906a1 0x8e41a640938472 0xe646408eea8473)) (q (w 0x17ee2dc8bc8869b 0x87a30cc2d30cbd 0x87e32f865b051e 0x1e12317c1391d31) (w 0x2e8233cc6cf1e8e 0x26545d540cf819e 0x1dc61598a1e8d3f 0x107c1d281cf1ea5))) (q (q (w 0xefc7b247758b92 0xc821dfc6430956 0x4e081815b0026 0x103a3c7c71f1c59) (w 0x53419847b78912 0x7640a6c0ff071a 0x338461287a48663 0x207619c83fe8f73)) (q (w 0x224a3b1c7631379 0x9c2415c00d0156 0xdca417c2f305ce 0x105c01743738b8a) (w 0x1064331402f842e 0x1b0c70c44178d56 0x35402080d090c7 0x1e4c54e87908083))))) (q (q (q (q (w 0x14745de8a9a90e3 0x23b45a488e490ef 0x4ac238487f91d2 0x22e600f809288e3) (w 0x175c16f869d1df1 0x1f9c3d188390fd2 0x22fe16984709073 0x1f824abc4d31035)) (q (w 0x50c47249619616 0x1f8409f89710026 0x2fcc3a48b0b1ee2 0x22324b6c8870c3a) (w 0xf9a4bbc89900ee 0x21062a4884100ee 0x3904360897b91e6 0x1bcc237896d12ee))) (q (q (w 0x18e031883892db 0x50c00080691515 0x1d3c4b048398fae 0x258630e88390d42) (w 0x29ec4bbc57911d5 0x141630e8505035a 0x283c7cc80630ff9 0x14143fb88170ed6)) (q (w 0x2c2c3f287e10286 0x3dc44b08749170a 0x239c1b288f316b2 0x1a4c25c861d17e6) (w 0x1bcc237896d0a92 0x1dc484406391ca 0x2cfc5ce891508df 0x18c30e80db0d82)))) (q (q (q (w 0x3bf4509831e80c7 0x1f243ee8387060a 0x1efe1ea87be8a0b 0x1d2436087f11a89) (w 0x1fc61c58f208f93 0x56a1aec0f506b9 0x23f201bc037007a 0x5e407749618546)) (q (w 0x41c2b1891a81df 0x10fc118813482f3 0x194c10b8af2887f 0x25fe6b8890c92db) (w 0x48e0918213066d 0x260e18682d30665 0x20f6130883d0389 0x24ca4c3c4831821))) (q (q (w 0xe1c38346d18da2 0x39dc36a86fa8e0f 0x26767078e988dab 0x25fe499868d12fd) (w 0xe7c2a18be917c1 0x11fa4d2cc9d1cfe 0x128664e84a10992 0x27da25dc4bb1185)) (q (w 0x363a461c2fd132a 0x125432549a78e7e 0x1abc5f4877710f6 0xda4637464b8eae) (w 0x11fc3158b1f17b6 0x17946d043698c96 0x238a2f2c73f0c56 0x25623bbcbef134e)))))) (q (q (q (q (w 0x18ac24f49ab841e 0x1b5c21f449f88fe 0x9c41078260887f 0x11fa116c22d008a) (w 0x35c472d49ad98ea 0x20744d58336935f 0x38d470449b58672 0x2e243548e4d136e)) (q (w 0x3fc6be88b4937f 0x27b66b8891693c7 0xd5a4f7c72b1a6d 0xe7c22249f7845e) (w 0x281646c8f36888b 0x196c69b8dff1bf9 0x25ac1b7872b105e 0x2f9a1b7c6a9136e))) (q (q (w 0x33346788a0f8e36 0xf4c1cb8ceb0a72 0xdf42048ef69427 0x221c08389b70366) (w 0x4043468a128367 0x286e6f48d369427 0x283e29c8a0f1999 0x288e346807102b6)) (q (w 0xbce35682f30e25 0x33aa515c2d30cc5 0x228c7bf84a71446 0x41c1e9839b0732) (w 0x1aac5154a238b6a 0x29640e84a2d93fe 0x28e636b8c2103a3 0x233251fc01f011d)))) (q (q (q (w 0xbbc13848cd8672 0x1e4c201875f0dca 0x7fc0624a518f22 0x9c41088ad0818b) (w 0x1e4c3af847f0dca 0x296632987911f76 0x96217ac1ff05e9 0x4c423f4a8b8462)) (q (w 0x7dc71c41318656 0x27ac1be82ea9537 0x1ab433184091eba 0x2a7647381eb0422) (w 0x2a8e68c8d4f0f21 0x14a443684cf1f49 0x1cfc31386231f16 0x29e627a8a78955b))) (q (w 0x3392559c9691c6d 0x3acc43c4ab983ee 0x96243cc90f1126 0x294c7da422d845a) (w 0x1b5c24b82fd1842 0x14a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,220453289377796),(4,12953264180),(5,10201784453),(6,2040039),(8,123616502338691271628070930),(9,238718269719232517),(11,88253540411941717050294276),(12,25388807397082652425232390),(16,84121834545192),(18,4462657519995044427008637865156681),(19,9335133431732418109501),(20,382841706414252057),(21,74357276762474696936571012),(23,76171181978181916681084968),(27,39034340671495),(28,9408979023553030267102),(32,7674638256168252833927),(37,13825794191),(38,963883583378350223),(40,563003285440045109),(41,468425493705203782),(49,7379269653164534194229),(53,22541666271249),(57,119860593467525),(58,139103322218702),(59,139102516093015),(60,53332153114692),(61,79723788034088),(62,140204444229672),(63,110510113611816),(64,69825498619933),(65,79723788017704),(66,84121834528808),(67,110510113595432),(68,84122371432488),(69,110510650499112),(70,110511187370024),(72,3914970574576625371637837124608087),(73,7379382251952721133609),(74,8264843990133075779605),(78,8301958159064376705157),(80,8486403099393105141824),(81,544997683157966889),(83,25692699257109127823933444),(84,8892344075504718160017),(85,2039961),(89,4685909891720541315093),(90,27204041017111690512547879),(91,292758717542432797),(92,16979255381),(93,9371648620262064889941),(94,563000536124137532),(95,1080990367828877417),(98,9408852893623250985012),(99,508963388110790697),(100,8486403077402872586264),(101,3579091728801565245449),(103,563009331411722276),(109,544997684231725141),(111,21104030014089462360109902238228889646),(113,123709420413013),(114,52291945363584463420923956),(115,1013427576856109109),(116,7822320292946741272648),(117,76473634906646785942020149),(119,7748474770410060284051),(121,3210026231940983791641),(124,563017027187785773),(126,436889298781020180),(132,77077544396099341609599016),(135,7423673909982550660257605707481129),(137,25389360799403214108672004),(139,69521499341205480950915145),(140,1842034374364053553),(141,117107988783156),(142,8117414155484079988869),(143,86321931657268),(145,6936804518167793008680),(146,117108257234996),(147,86321663090740),(148,990910129816969349),(149,117108525670452),(150,117107988668468),(151,954848893111279751),(152,1148544913673650366),(153,7822104116319625445429),(154,130857387475110),(161,1787980734951661572),(162,37480131907821365579317276),(164,75263896984374969530769481),(166,292763114984939545),(168,16118796218247631296296920847959080966),(170,21104030033901339171628347211370799150),(176,74357129229057803179991193),(177,69825498677277),(178,8301904129064263073820),(179,8855473106448705839177),(180,1842040971433844782),(181,563009331411722260),(183,136902150586440),(184,314474552304838721562902642716),(185,2662693),(186,132506655056079),(188,67707778903647234107318293),(189,9224371956933029240979),(190,123709421158521),(191,38388006895683750760710169),(192,85772108046369),(194,1148550410426491004),(195,126451958226985),(196,224308895670348),(197,418870503634346005),(199,238715522013962260),(200,117661972242528),(201,1148550411634598095),(202,38388006931717495716503634),(204,139654889046108),(205,5608373201693143736373),(207,116554742702105),(208,1144053407936053374),(211,69827377766485),(213,1139543211641413789),(217,9335137989763709706293),(218,109957673107473),(219,37782510923160765480796201),(221,9408924968811891384480),(226,828753601908244520),(227,123155503390753),(232,77078282351455979666276529),(238,38386973832974677137629204),(239,123154966913116),(241,563017030140862524),(244,436899746289295377),(245,83568588398613),(248,9408979020795257298976),(253,314467903286734918135088365612),(254,1085498365973160112),(262,45944494316609227370790936),(263,95118829191208),(264,11611185192),(265,90718635196456),(266,139096341798996),(267,11074052136),(268,9408924972110023557313),(269,11611185204),(270,983142),(271,1017921276784058409),(273,88859885128365020432351272),(276,347128891874316298711202260550556442034224),(277,88859885123836129285840932),(278,56221839806623085169639464),(279,127005338427432),(280,127004801294376),(281,27203708975707365537128454),(282,139104932757705),(284,864792843481686057),(285,1035937873578877013),(286,255031667983396377978766172164),(293,76472860120800716390563846),(294,101716705206312),(295,67625669918740),(296,101716705189928),(297,14295441528),(298,20771479601469491165173599361822801938),(299,6789194543930004275240),(300,828759099600830504),(301,792724804889280552),(302,1148550411634532528),(303,828759099600601128),(304,828759099466383400),(308,175375997321260),(311,702630267856863297),(316,32946549349754469469339697),(318,4685981960860726591535),(321,52231030382612),(322,29319882602901320635891756),(325,53332153114649),(328,309512213788597724866498904108),(329,29017651170518961356374044),(334,47832312815641),(337,140203907670209),(340,37480722203630075017469996),(342,77078356160951922378768573),(343,563003285440184340),(344,1148550411634532559),(346,1085494517682479280),(348,1139516821416157327),(350,53332153114644),(351,77077544251975361669415054),(354,959370085729984564),(356,2271852729299684337516471925555249),(359,5755942663878540451868),(361,11073388584),(365,69826370838587),(370,106114751782952),(371,132503030849576),(372,8523620417),(373,72846488364282292471103628),(374,132503634845841),(375,106114751766568),(376,97318390079528),(377,132505111207976),(378,8301904132362596393012),(380,309521886043722883689515171884),(381,106114751537192),(382,132504104607784),(383,132503030603816),(388,1639371844329504829),(389,12550823988),(390,12013690932),(391,1121506265894813760),(392,30830781591473526803578884),(393,684600475848933441),(394,427888698072670233),(395,139103456428220),(401,6087839922223141265428),(403,47833118089224),(404,1008927826794635420),(405,1148544913673674942),(406,572019281995948105),(407,846777896962129972),(408,35737684910105),(409,828760198978109492),(410,846774597487591476),(411,846777896022474804),(412,106115287646248),(413,562996686692261913),(414,1139542655241158743),(415,1135012671898640540),(416,2515258979331053215718157349814300),(417,139104932667416),(418,1008892088639037473),(419,136902151184424),(420,1139528367697559616),(421,9408979025751650853021),(422,38388006927186405009727496),(423,1139543212849635529),(424,1116998273120534569),(427,9076883578784056729766),(428,140203907670182),(429,4169450606597618802705),(430,29139474259987),(432,900803494196871191),(433,27203967239142594794635270),(434,16980295801),(436,631425893670518135480475189300),(437,1121501866774675520),(438,5111711971772292256281481385705525),(439,76473450434699699970179112),(440,139103321833629),(441,4612172460519162650677),(442,76473413482610323582623807),(443,34155733486841473163296817),(444,1148553159809392795),(445,2292152472783895260875244884631598),(452,1148555360108077246),(456,563003285842657312),(463,1148557008704299215),(465,37478951172067865758367772),(466,3579060206353288601625),(468,136905708019752),(469,103916399468596),(470,139100906020916),(471,14429659232),(472,106115557072948),(473,106115556941876),(474,959370087072301108),(476,508960089374457885),(478,103915459944500),(479,37782510959200007860224032),(480,139100905775156),(481,139100905914525),(482,7084410015748688412725),(483,1135012671898640437),(487,122406432604747098205863942),(489,414377898989232148),(494,1080973871396167761),(497,12952436760),(499,1139537163924963430),(502,3800421132488487018521),(505,2693517391279308349460),(509,1148557008301646017),(512,1148549861811642583),(522,8892253987565024190600),(523,132505447014564),(526,9408924951217557668015),(527,563003285574320153),(534,309510702373046268248740380676),(536,572025879065714767),(539,292768064196550681),(541,314462462050491363246976794649),(542,9372026984761090752713),(543,9408924972109150609448),(546,9408979015305619218625),(548,2292179711696996158189207577559084),(552,436895898267099168),(553,164713781266384485543824384638874003177497),(554,1463717709329129476),(561,72846562344937013605204020),(562,2039910),(563,69823350931488),(564,328798508603850769),(566,68725651234869),(567,9334953287748799856712),(568,7859182271294428389428),(570,4132561604457372418052),(571,224306412503116),(578,47834460299284),(582,1116994422614433833),(584,2474706539524364112119894490103829),(585,132504909906084),(587,1148550411634614491),(591,77077913398547460904288449),(592,631425892858757801345492451380),(593,563001636575420442),(594,1139523419156750481),(600,38387896246746154290192452),(601,1819489987679658030),(603,382835107062423557),(604,572019280922140745),(605,1085497266461532336),(608,7637744768020833730696),(611,562985690770677785),(612,1148557007630491841),(613,16040190086),(623,995399427202392084),(626,9408965512754818982063),(628,436900846740611104),(630,831929559901807477600748306448),(632,572024230469156911),(633,382835107532316694),(636,8486403079601895841820),(637,562979093835259945),(642,14499703821029274386472),(648,1080987069898621072),(649,3837251568588701106181),(653,153824911881255357140351893032896446406709),(656,14757823148216879308818),(658,5172623588277066647075771267391580),(662,227808171195749114825769656326),(663,1148557009375273012),(665,4686036001855554265096),(671,27203708975702418741567492),(672,328791911534084101),(673,1148557008100319425),(675,15089828494601804316697),(677,504453191883726920),(678,4169432591650964299855),(679,9334737104521325355032),(680,67625804152854),(682,47833654960145),(683,382843355278901268),(684,9335137974922853679264),(685,9408965508355027689662),(686,436896998315434013),(707,572014334193311791),(708,5172633488774476053746941877870742),(710,342312608973602825),(712,184665178854596613),(717,1139543201506893861),(718,4686036006804967399511),(719,37782510914153566225899545),(720,8855121764102300934165),(722,37783064352511172675223568),(723,1139540463332065373),(724,4464440855001540362265),(725,139103053717710),(726,76473450416678704055296052),(727,4464440855001540378631),(728,4685981958661032509487),(729,9408852908469007302810),(733,131954818097257),(741,31435871780660139847262217),(750,1108012517094465743),(753,121510330744989),(754,1148557007898992797),(755,37782068102216657018232852),(757,136901613223976),(760,5756068777312087449624),(763,1148538315932745878),(765,68725987041312),(766,436900845800652817),(768,309519165554809374606010613785),(777,9150598488138068787264),(780,124257967702056),(784,8191291231262276173935),(785,9408924968811823866001),(791,1787969185918410761),(793,2109610787862814789968349610188870),(795,562985691106353184),(798,4058752127208035393543),(802,21103725755664602350500046195415957548),(804,9408979020803512918229),(805,9408979023553701191732),(808,8264825944947502260245),(811,18611301549299293467516058235602255888),(819,391853302507347993),(820,9334881253798960111668),(827,238713322386694149),(828,4686022491058282971183),(831,1148539965200294043),(833,68725181653069),(834,4169432557562009690129),(847,9408708769087514419240),(848,980486898678163469707078221865),(849,4169401049959085973511),(856,1139543211641413806),(860,9408947495606255337517),(861,6107619353),(872,72544035688027798838632521),(873,171520924371698959144977193805692927156242),(874,1405117107468425925369971755242266612084359209),(876,119988581060095081298673669),(883,436896997912944672),(884,490925348289355796),(885,77078356133924276428005582),(887,563012082338471996),(895,34156139369251540314693640),(898,563003286044237856),(899,68723436593172),(900,4169459609948582707241),(915,136902151184436),(922,9408947487359112798260),(924,563017029201076269),(933,563003283292266521),(937,563000534983155748),(938,702645110458195989),(941,1639371844329447468),(944,1017930623573082164),(945,21103969166863069256719845256314961964),(947,563017579627978772),(952,105014568730665),(954,563003285977096217),(955,1148557009375387712),(967,25692330236676303277309956),(969,140203706269886),(970,508966138500735024),(972,110621398517234025747955790),(973,213856219611140),(974,38387859393793699971702821),(975,218254266122244),(976,138001393885276),(977,213858904293420),(978,222652312633348),(979,224851335888900),(980,56826081301418733940015156),(981,468430991934496847),(982,328785314732777492),(983,85772108210197),(984,127007083233413),(985,3837341644433029365768),(986,85767611654165),(987,1459217411391135748),(988,14942277077601376845828),(989,869295894897680544),(990,3350805),(991,572025878998425653),(992,3350811),(993,58337681405931764137042065),(994,76171182090807096301387908),(996,38388006967746843095334996),(997,3252517),(998,127008023060646),(1000,3350821),(1001,6789185535630768283700),(1003,3252519),(1004,1017930077441392789),(1005,9113646445497033195572),(1006,216057927548972),(1007,995357646566006816),(1008,217707194990636),(1009,213861052039244),(1010,222105241501740),(1011,224854020571180),(1014,9408979018055069393053),(1015,216060075294796),(1016,508942496181952557),(1017,477900472245833618766617624668),(1019,37783101318059662709833774),(1021,174278633439308),(1022,37783433377475084505653256),(1023,103915527053364),(1024,139104396042404),(1025,257516918307110901023338708996),(1026,3252549),(1027,8265145769249046364316),(1028,3318085),(1030,66497856833787026402918545),(1032,98834371735454046510235724),(1033,16711852128),(1035,222657145061452),(1036,26643054691),(1037,217709342736460),(1038,7121298999746991915048),(1039,8892199939422767284276),(1040,47830433693704),(1041,1022420481855356980),(1042,46733271146501),(1044,3318097),(1045,16710942744),(1046,31435871780652443064893447),(1047,132503634845736),(1048,58034195054451157687803924),(1051,3318109),(1052,982955827027461095863823540265),(1053,846777894210412596),(1054,8486331026406911295528),(1055,1000271571706995785064201109508),(1056,9334737114967692730421),(1057,18135842856281024290144260),(1059,18135842856281025699545094),(1061,3285357),(1064,4612122914325856264217),(1065,25692071959737426325536793),(1066,69824827531286),(1069,391842306787090457),(1070,69827377619015),(1071,1148550411634614478),(1072,40878264097695863098152565067800059912),(1073,4169450606599632183369),(1074,623994324093756122520821670036),(1077,508960090045882393),(1080,9408947490108697198764),(1082,1139511872674177076),(1083,15620193725629902581036118388381130777),(1084,8486403077404416065558),(1085,139100905914420),(1087,1035945575461928982),(1089,3320765255821773955076),(1090,27203708975707366006923272),(1099,105562780213273),(1102,119688342051743856322674717),(1103,1148557008704340161),(1115,1085494517749383343),(1116,7379382258549992243241),(1117,309514329740787404001386004512),(1118,4685968447862754230310),(1119,7859182271293957767208),(1120,76472675527316921807798417),(1121,9335137974920638832680),(1122,69827176570927),(1123,139103389196489),(1124,14295441480),(1125,131954817900625),(1126,869292596227637288),(1127,7315431461),(1128,227806659780197648862632189972),(1129,1022420481855488052),(1130,140204578291884),(1131,512534984694273854722420219924),(1132,1148557009375387855),(1133,292763115857379348),(1134,508963937396793361),(1135,9297843628468399939605),(1136,97926828689898649003040838),(1153,69827377635407),(1174,117106042126360),(1179,563003285439946777),(1190,463922444504809545),(1191,463924093772251215),(1192,131956831363177),(1193,69827377741886),(1194,51682885672982),(1195,14610330262619317436489),(1196,140200686117036),(1197,10201341985),(1198,53332152991769),(1199,382838957635182617),(1200,9408924972110693793856),(1201,572013783363952665),(1202,130857387319462),(1203,4685981958661636341798),(1204,140203706269907),(1205,139105000104156),(1206,127007888285736),(1207,66498963579883003948712076),(1208,51682885394454),(1209,140204713017564),(1210,1022418281489924148),(1211,14295441504),(1212,69827377725500),(1213,5608368711288796930101),(1214,126456656355462),(1215,8486511197329034125408),(1216,572019281593229374),(1217,828743705162055720),(1218,4169428079254102941764),(1219,33853465129440271045009424),(1220,65976335400984),(1221,140204712886460),(1222,4464621033075656753200),(1223,140204713058524),(1224,33854018585810625662386222),(1225,1148544913740849359),(1226,106115288473640),(1227,6530692377783019274265),(1228,101709120864280),(1229,15101239368),(1230,14647178713120658104329),(1231,1148557008301646014),(1232,37782363340203724858834988),(1233,828752501658509364),(1234,77078356093388579098533984),(1235,9408979020803177193661),(1236,8117535783463230349364),(1237,9408708777334387671080),(1238,1148548761293275340),(1239,9298194958170220077161),(1240,6825997952931338715164),(1241,69824827531289),(1242,77076142290418558675877928),(1243,139104395952316),(1244,139104060145843),(1245,140203907670151),(1246,3320765255823988736044),(1247,1139543212379766977),(1248,846777895552704564),(1249,959370087072161844),(1250,1139548159443738676),(1251,4132561606655657492524),(1252,1139548159778988084),(1253,117110337478708),(1254,101715093651496),(1255,105015844151461),(1256,1139543210634780829),(1257,4868332964281059952614886513688712),(1258,17114800312),(1259,9408924951217289035828),(1260,14905478154053499658272),(1261,1135023664799686749),(1262,508960090381033489),(1263,468430990793498671),(1264,69825498669118),(1265,5152358509833042504122509700571157),(1266,86321663098932),(1267,508960090515644441),(1268,139103053660317),(1269,382843355748802580),(1270,139652271947848),(1271,139105067212964),(1272,118207768879236),(1273,69825498578976),(1274,27808430162463454560198676),(1275,9076883578784056729640),(1276,1080917243191697440),(1277,382835108740366361),(1278,572025878662783005),(1279,119861063303365),(1280,16980295892),(1281,15168315597),(1282,1148557009375469783),(1283,136901614051380),(1284,136901613223960),(1285,7896071221203576725568),(1286,4575283464424686731308),(1287,257522661405797932297003130900),(1288,69823350833184),(1289,2454426605498375058584154933534745),(1290,1148557009711120606),(1291,900803498021822473),(1292,1148557009374912564),(1293,139104395690148),(1294,7859141735599247138868),(1295,95668719894569),(1296,3320792278522472734724),(1297,306290854046760340902774636293050161602585),(1298,1139543211976663092),(1299,103912238432364),(1300,572010484829143110),(1301,129755525840936),(1302,72845824371577529225871400),(1303,9335160511064274591891),(1304,1062973762578063385),(1305,68725987008541),(1306,4685981958111478079561),(1307,53330676531248),(1308,1148555909863891152),(1309,9334881261495541506100),(1310,3320765255824928448516),(1311,7379382258550462029958),(1312,572010483352510493),(1313,139102516387892),(1314,69827377856604),(1315,54431530385428),(1316,594257162724064806676216750104),(1317,436895898602479645),(1318,1148557009107017943),(1319,109959283810345),(1320,5172623585254161671614555632173096),(1321,9408924972110761697320),(1322,869299193499615293),(1323,508960090381426720),(1324,77078097838970448526164008),(1325,14905541230836763238432),(1326,76776087812551869449257115),(1327,4169292949822187552793),(1328,4612122903329531928601),(1329,140204444229684),(1330,562985691106377760),(1331,4169401049959085973512),(1332,4169401049959085973529),(1333,139652338819167),(1334,16711852104),(1335,15089675356819968540676),(1336,4612194960922965811241),(1337,436896997510029337),(1338,76473450461706451910631505),(1339,69823350874141),(1340,9408924968811018715309),(1341,508960090515644448),(1342,1139532216055480524),(1343,16711868500),(1344,16711753812),(1345,83015275585544),(1346,15053052124237509427229),(1347,1139479982473904156),(1348,222854899623056136559195734025),(1349,8523224521153279221800),(1350,130300517498972),(1351,1017903684128817244),(1352,69826371108911),(1353,414377898519330836),(1354,9371513496330056687701),(1355,869298093920936096),(1356,2398360480549699772420),(1357,8892344075503711821981),(1358,596751179383559787177497239592),(1359,69825498677313),(1360,1017903684128571477),(1361,77078097884008095141167294),(1362,68727664648261),(1363,4132561614353581309996),(1364,4612240023311276949550),(1365,846777894948618292),(1366,347128061816814696869030123337722905174024),(1367,105011884277870),(1368,1148556999643267100),(1369,77077802664043672013160598),(1370,414377898519330841),(1371,4612100396326712680473),(1372,8301904132362797957277),(1373,69825498578969),(1374,9224480046622017282195),(1375,4169432588350818664516),(1376,563009333223923732),(1377,562985691710398512),(1378,106115557081140),(1379,1139511871331786804),(1380,9371594577066536345673),(1381,68725651431484),(1382,563000536661000252),(1383,2292179711696996144672912345350188),(1385,563009333559468052),(1387,71333560125763489279221905),(1389,69825297104947),(1390,1085480223628599469),(1391,864776896871931929),(1392,436895898602676297),(1393,53327991832584),(1394,436900846605959197),(1396,563003286044188704),(1397,116558702321757),(1398,1842001386330562566),(1399,10469777441),(1400,4464440867097980248089),(1402,238708374114467845),(1403,62870636653085369849487502),(1404,53332153073696),(1405,76774611649632621593542664),(1406,563000534983155732),(1407,72845455256526777952116878),(1408,584376011005927966967048994868),(1409,33854018585804027250196524),(1410,4058752127208035762198),(1412,8855504620655411175476),(1413,563017031214342189),(1414,53330676531260),(1415,69825498456124),(1416,572025878662881333),(1417,53332488675393),(1418,85767611424789),(1419,8301998720048258031644),(1420,1017926228882333748),(1421,9408708775686396182673),(1422,16711950360),(1424,562996686692261908),(1425,572024230469492830),(1426,572019279445434393),(1427,132506319167540),(1428,66497856833787026402869393),(1429,77077544414117043620905126),(1430,391859900382445593),(1431,3837386660635610390535),(1432,106115557081245),(1433,8301904129064263073949),(1434,1130504672546816052),(1435,38387490413869084560539692),(1436,3837386689776091471910),(1437,9335020892328060756020),(1438,4685981958661636407358),(1439,69827377872990),(1440,40878588655868438485289975538365308936),(1441,7121271971552024567961),(1442,631424986975536369779006291990),(1443,508963937866588197),(1444,463922444504735766),(1445,743126927422144532),(1446,1085498367181136048),(1448,1035937873579024425),(1449,132506654711860),(1450,139105000104124),(1451,8855473099851636269140),(1452,69827377684542),(1454,8301904132363334828189),(1456,572025879736934494),(1457,9408911461310067622054),(1458,572009384579162156),(1460,307043285919005528165165137964),(1463,127008023036070),(1464,572013783632502857),(1467,4058752127208035786790),(1468,436878302859436054),(1470,69827377242135),(1471,292763114783580182),(1472,66497856797758229383905413),(1473,76472675504764283819761758),(1475,9408947495607329104049),(1476,139104395731121),(1477,544997682218082321),(1478,1139533859148005463),(1479,69827377872958),(1480,138548934615101),(1481,9408947495606255337644),(1482,8486515701484524347494),(1483,1080973869852729385),(1484,270245117720600596),(1485,138004548583588),(1487,14647106647829904506884),(1489,222657480679500),(1491,508942496181723153),(1492,623991300413729154540505931863),(1493,9408708773486836031641),(1494,4462657519994195737160312458649670),(1495,4169401060404647960601),(1497,3136320334185749331972),(1498,4169432588350818648072),(1499,328791911802544145),(1501,31131979875570177766735876),(1502,238718270792998917),(1503,106115355779217),(1504,572025875709927444),(1505,74357461301979076928020630),(1506,1837530776884428881),(1507,140202699579596),(1509,1148557009174143191),(1510,508942496047636512),(1513,4575283472122610548780),(1514,53332421550148),(1515,572010485097168925),(1516,572010485097603104),(1517,1148557008100319422),(1518,53332421550112),(1519,46731391868947),(1520,1148540514956067020),(1521,1139534415614607388),(1522,37479061866046405432672284),(1523,468430992672219143),(1524,140204712763580),(1526,508960090515644481),(1527,140204713058492),(1528,508960090381459488),(1529,8523595835),(1530,1787975784061992985),(1531,328785314934104086),(1532,16711950408),(1533,563003285440167968),(1534,16710893640),(1536,1787975784867209222),(1538,292763115857453076),(1539,9408965508355497582782),(1540,69827176046639),(1541,69825296998447),(1542,2292184663456304618860934349520912),(1543,33852284393686771224117264),(1544,33853465129440271045066768),(1545,33853243727977340482420752),(1546,68725651152941),(1547,68725651284027),(1548,382828510462550021),(1549,21103786602893413748318751897244205088),(1550,88253983147315782721110020),(1551,2271751207637107473949635981131780),(1553,1819489987679600669),(1555,2515249074903823188992562502352900),(1556,50583239565331),(1557,436884899660742676),(1558,1148550411634589886),(1559,130857387614409),(1560,9408924972110828986569),(1561,990910129817288852),(1562,75566055071188231870718099),(1563,85772108226613),(1564,3837283095438648746009),(1565,572024229395554336),(1566,572025876515348512),(1567,25389360799404313821626372),(1568,68723839295520),(1569,3837359656632179695633),(1570,468396903785209861),(1571,842263300809064500),(1572,572019281996005441),(1573,314470623664994976676645617668),(1574,4362461201),(1575,69826370846779),(1576,1148557009711145185),(1577,882806693041438772),(1578,9408839394920943370390),(1579,1819489987478298665),(1580,103912372674652),(1581,1148548762098712766),(1583,314465183056012789434441646124),(1585,9335115471767049961629),(1586,9408947495606255362220),(1587,1010278759882413210262051225629),(1588,1148550411634450625),(1590,113261375807631),(1591,139104395690171),(1592,1824011181775077452),(1593,1824027674583752780),(1594,140203706245335),(1595,427876601364160520),(1596,563003284902903825),(1597,563003286043754525),(1599,38388006927186405009727526),(1600,4021858611570007154696),(1601,53332488618047),(1602,138552692973661),(1603,77078245480486929828659406),(1604,77078356133924276226678990),(1605,64382863906313925882445969),(1607,1148557009375371469),(1608,132506319429833),(1609,1139543211641258141),(1610,1819487788119474205),(1611,391853301903335431),(1613,1643855650264489988),(1614,1139533865389334624),(1615,2576175541549215593437579004493896),(1616,53332488618063),(1617,508960090381426717),(1618,468430992672694351),(1619,53331683303456),(1620,42374132388109497791028127430919815206),(1621,38387453524891683795820582),(1622,563017030878896181),(1623,508960090515800137),(1624,436900845800595473),(1625,4464621033075992436809),(1626,1148550411634352305),(1627,882795695307456572),(1628,69827377872919),(1629,69827377766429),(1630,14610226678178284904519),(1631,124255820685381),(1632,508963389319012425),(1633,572019281996005438),(1634,572019281996030014),(1635,563012081533165641),(1636,9408708775686396280992),(1637,37479061875055253954797596),(1638,3394583758416736583686),(1639,609133602644441523648273203334),(1640,463918596079820825),(1641,13429792697192867651637),(1642,524947030216791854562606645380),(1643,175654130839355399),(1644,53332153073729),(1645,15839584420),(1646,15839584452),(1647,110016861820450413839032364),(1648,1824004580007124998),(1649,1148557007496159389),(1651,1842020078028251140),(1652,232759931426677612220204130308),(1653,227806659780197648862900715545),(1654,105561639804953),(1655,4169432575156343218193),(1656,3136275284443231625238),(1657,1085497267669508272),(1658,563003285842878496),(1659,4612194978516762697760),(1660,563000535318634528),(1661,52232909922324),(1662,3837138962656105013255),(1663,1126035162276708530),(1664,563003285104205849),(1665,238708374383042582),(1670,1148544913740783817),(1672,9408979023552627589277),(1673,1148555360108077278),(1674,1071983720075550921),(1676,1148550411231813822),(1677,53332488675360),(1678,436884902144081945),(1679,572019281593180185),(1680,1139548158973976733),(1682,563009333156831302),(1683,8322211925),(1684,139102986543292),(1686,69825498677273),(1687,631423777164358608555522703423),(1688,77078356066362024941453337),(1689,8302034753246813757597),(1690,1837521980522930254),(1691,139104396001444),(1693,81915294171144),(1694,328778717394550801),(1695,139101174472756),(1697,292768064666312729),(1698,572025879736934462),(1699,69823350931481),(1700,4169401060405856100425),(1702,7379449814194140029060),(1703,140204578554060),(1704,139102583955577),(1705,15503753380),(1706,53332488675408),(1708,68726724984883),(1709,1135039063399170237),(1710,4169459613797343305769),(1711,62871706577752443885592712),(1712,138548934582325),(1713,279805581411845898707698786324),(1714,14361501719),(1715,1148550410023805104),(1717,436884902144081949),(1718,1148550410090963120),(1720,1745097),(1721,1148555909863686345),(1722,1139548160517439581),(1723,53327991848980),(1724,1139534413736378525),(1725,3763397025106856566790),(1727,846774598091571252),(1728,1148550411634532553),(1729,7858857964287333826585),(1731,31435023117832310478807061),(1732,1783478785128742988),(1733,4686036006805034360880),(1734,436896998315434009),(1736,1787946645929918468),(1737,8486204919017993150497),(1738,38388006963239394573197385),(1740,37783433377475084505653318),(1741,1842018980395655174),(1742,563003285440069692),(1743,1769943792292634630),(1744,1148557009710989532),(1745,29139004497942),(1746,563017029805056045),(1747,53332622778385),(1748,51682885648409),(1749,436871705521192977),(1750,8523620411),(1751,563000534513369133),(1752,314466089122981010476131082244),(1753,463922444504735795),(1754,15838257189),(1756,69824827367449),(1757,184665178586120209),(1758,1148557009912316124),(1759,9335174030109628235960),(1760,1148557009174192318),(1761,77078356138419077612617814),(1762,2619698892536864374823),(1763,76473781971626089083576337),(1764,4686036001855420047430),(1765,123315045795670693455175712),(1766,35738087759892),(1767,572025879535558743),(1768,4169459613796336648237),(1769,136905708019764),(1771,238706724847099912),(1772,563003284903239712),(1774,4612194960923569856553),(1775,53332488675353),(1776,116004181540884),(1777,562996687028002841),(1778,12886466733),(1779,508960089911697440),(1781,47834460299289),(1782,9335174030110567866552),(1783,1130524467044843668),(1784,436891499951816733),(1785,1139543211171610781),(1786,436896997912944662),(1787,40878264097695863098152565068404097049),(1788,59927746158624),(1789,4612122914324513988633),(1792,66497856775238581174181940),(1793,97926828689894800309157892),(1794,1148555359436914878),(1795,1148550411634614487),(1796,9335137995815655211208),(1798,4612194978517903646793),(1799,463918595274121235),(1800,1144000075715584033),(1801,4058752127208774099017),(1802,54432000286740),(1803,14942101404230292127748),(1805,463918595878494230),(1806,69826572460049),(1807,1085491218744737965),(1809,563017029335531597),(1810,20771459321537581091506372237920403521),(1811,1148557007831810236),(1812,4685981958661636489263),(1816,119989282180510362326441990),(1818,1139543210366345404),(1819,9408852905719624155286),(1820,8892344075503711551645),(1821,508963937866604583),(1822,29140346839060),(1823,2693517401725474119684),(1825,68725181423645),(1826,35738289020960),(1827,34156250045217882449068076),(1828,53332622811168),(1829,563017027993190445),(1831,563003285104500765),(1832,563003285440143392),(1833,37480131907821365780660252),(1834,1819479540909793286),(1838,132506654974153),(1839,563017579560869933),(1840,2535578530461130504335923356467265),(1841,222852783929084810472502403076),(1842,21762140573662811898560516),(1843,227808171195767131973393907737),(1845,16711614590),(1846,2140029502325107515398),(1847,1148557009912447198),(1848,572019281996005467),(1849,4169459613798484222000),(1852,572025878663061551),(1853,3578997135614385790996),(1854,563003286044024861),(1855,1148557008704118973),(1856,8892199942722308776081),(1857,140204712665279),(1858,139104395854000),(1859,1139543211977023664),(1861,954848886466486293),(1862,18135842874295424141901830),(1863,4169459613796068098093),(1864,572019281593180192),(1865,47833118089236),(1866,218254736023556),(1867,9076838540038265684103),(1868,1787969185918369801),(1869,309514329076704617347842146336),(1870,131404123218092),(1871,495221960208428173594758512681),(1872,563003286044188737),(1873,69824827506713),(1874,963883583378350217),(1875,1108016365720846471),(1876,53332488618013),(1877,5172623587974540044265836049186988),(1878,40133852299281),(1883,1139543211104600252),(1884,4169401060404647960605),(1886,9408924972110023606472),(1888,69823350833181),(1889,53332488618049),(1890,9408978941630218772528),(1891,69823350833177),(1892,8302034749398522790045),(1894,328780366661976081),(1899,309514329593235979306726195225),(1901,328785314934104084),(1902,436884902143983641),(1903,68726725238869),(1904,391853304118059033),(1905,3837251556495415607321),(1907,1035941177416278183),(1908,572010484694515741),(1909,69827377856572),(1910,162179173105668),(1911,123315045791160495952724012),(1912,139104999809181),(1913,4058752127208505663561),(1915,382843355748802585),(1918,68723436593188),(1919,572024229798355023),(1920,68725584339012),(1922,68726725025851),(1923,807168341448901064183173947460),(1924,69826370871355),(1925,4464472393944773500953),(1926,27203967239144242183143449),(1927,572010485164662857),(1928,3837283095438514528281),(1929,3837206520499544596488),(1930,508942496182009897),(1931,9408924967162288283820),(1932,2535581003015998902780852609318953),(1933,3837161480654375944197),(1934,68726724976693),(1935,2576106208443833637324310746021892),(1938,508967238012370989),(1939,72845455346594921403482248),(1940,4169459613798215843917),(1941,4501284810151336255514),(1944,4612235519711716900941),(1945,1819524072808636460),(1946,53332018798617),(1949,554003234286264358),(1951,1139543211977023681),(1952,328798508603834385),(1954,9335174014165904195696),(1955,468430992672546863),(1956,53332622876701),(1957,240187571441019951737509085201),(1958,4169432579004164341805),(1959,436895897461628957),(1960,14647043574892045975570),(1961,53331616145440),(1963,140203907670214),(1964,27203708975718360653381641),(1966,116561655931021),(1967,213859374194732),(1969,1062973771504853198),(1973,441403896880578610),(1974,20771459321537580907029917704366071840),(1975,123314270987379752888311884),(1977,12839492374438441771036),(1979,68725584339004),(1980,2515254027570674695224633979879428),(1981,9408924972110761762992),(1982,126457259958377),(1983,123709890871453),(1984,77078356160951921304854741),(1985,131404458352765),(1987,88255421988844984502124548),(1988,85770296270901),(1990,76473265944723366846775390),(1991,468430990793383983),(1994,3837386676580475330592),(1995,51682885550105),(1996,563017030140936269),(1997,38386900036986235108270105),(1998,468412297619251205),(1999,563003285574385741),(2001,126455515504777),(2004,37783433377478385121165357),(2005,25692551701197325070286852),(2006,140204713058529),(2007,69825297096763),(2008,4501505510174121058354),(2011,117106310848599),(2015,436884902009765913),(2017,1148557007965921437),(2021,14363033724),(2032,139100905013276),(2034,1139543212849496240),(2035,1639378441399410732),(2042,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a568c6b30e1d 0x22043aa85d30736 0x21da3aac899111a 0x336a43bc94d0e3e) (w 0x127a56ac2110d5a 0x33cc3138f1715ba 0x21b224fc2fd1ace 0x221c47387af1b76)) (q (w 0x264178829495b3 0x3ae44504add8422 0x238c47288ef15d6 0x84432e4ae791d6) (w 0x2140074af38d6e 0xa241478260960f 0x130402580cc851f 0xbc4130825f051a))) (q (q (w 0xb4c334428d8112 0x221a178c9cd15ce 0x130647588e5033e 0x2a6458fc7a513b1) (w 0x22240e784f2969f 0x108c0294b5b91f2 0x242c79a891896bf 0x2f6c1e589d896cf)) (q (w 0x11445ee85ff102e 0x23bc0ea8f5314f6 0x23ac47188e511ce 0x1444794b6b86ca) (w 0x23ac5b588e311ce 0x282e50588f896d7 0x3b0a178cb6b05e1 0x23944778c8509c2)))) (q (q (q (w 0xbc647582f111c6 0x2dae473800511d1 0x3b5c08cc11908ed 0xbc617884c096db) (w 0x4607d85350021 0x95a07dc2771e99 0x23641b44b7385a6 0x22413043698e7e)) (q (w 0x2dd643682d305fe 0x22845bdc9e9131d 0x2e167a7836511b2 0xe3c2e283bf0c7d) (w 0x2e165c288f3173b 0x2dd21b4c36906c9 0x7a62e281e9139a 0x18fc0f48e61121d))) (q (q (w 0xda447985c51ca2 0x75417886f3170a 0x102451541e99efa 0x7540f843698d36) (w 0x3cd444c41f185e2 0x71c5ce8915173a 0x3b7a5bac1f103d2 0x23b47128f0106d2)) (q (w 0x18fc2558e510de6 0x221a1b4c5c50c86 0x23cc1b48b8583ce 0x3b7c082847486d3) (w 0x2dd41b44b9d9e02 0x3df40f482f103e2 0x7c62cc8f6a83d3 0xb9c1168b0704c1))))) (q (q (q (q (w 0x268c08f87d3188e 0x239a178c2d3139a 0x134465041e983d2 0x7a60f488e286d3) (w 0x2ad456988cf0a79 0x7a60f488ea8b33 0xd2e3ab834b1a21 0x7a4318856d0321)) (q (w 0x10dc1a588a0919f 0x23cc443899f0796 0x12fc32644378e7e 0x189c3758bcb0bde) (w 0x233c21b81e8960f 0x233c3a1858f16eb 0x213c6608cde8b1f 0x82c3e387d10fc6))) (q (q (w 0xc942e7827f0e3a 0x2adc0b58767063e 0x3ddc4128887020e 0x1b2c3804ba1871e) (w 0x1f8c3d184d30596 0xc9413f820b0f8e 0x331c083802902d6 0xe3c7bb893d1126)) (q (w 0x163c1c788251742 0xd2a2c7c0bf119e 0x16d46d0434b8e7e 0x129c1a588a31426) (w 0x23fc39f86270dd6 0x2c2c660853e8d97 0xc7c19287190e3a 0x14fe66388251eee)))) (q (q (q (w 0x3852134c26907b5 0xf6e66088630ed2 0x3e3c2278a470ce1 0x391c22486fb0532) (w 0x33ac2de87691342 0x1c1c29f839907b6 0x41c3658905198e 0x184c47f89011112)) (q (w 0x7a43a188cf0b1e 0x2ac2227c8e5017e 0x18c44cf83cb1a86 0x1bea2c7c88711e6) (w 0x1ebc34d81d913ea 0x1afc3bc85b51562 0x2f2c4c589c9094e 0x23cc31887570dd6))) (q (q (w 0x15b42c7837d110e 0x2fc5b588ef017e 0x7a2227c44f03d2 0x2b423f458f8ada) (w 0x2b602080d30136 0x14a42258c35199d 0x1cfc23e847b0eba 0xb540338a9888f7)) (q (w 0xfc41fb815f02b2 0x3d443f046cb839a 0xf4416a86eb9532 0xfc41fb8c41020a) (w 0x23bc0e68bdf0d96 0x4f467048cf910e 0x2f7c74c815f02ba 0xf447fa87e51317)))))) (q (q (q (q (q (w 0x262c3f04a13839a 0x284c1fa82cb0fca 0x23bc1c18393039a 0x113c2c78887119e) (w 0x33321c1c1e901c6 0xe0c471444f87b6 0x40c375438391ca 0xf341e8863701ea)) (q (w 0x239a365c1cd0d96 0x1abc23f43838706 0x23a22f2c5e50d5f 0x1bae0f4800316ea) (w 0x15b444381eb0bcd 0x644375838f03d2 0x23ca2f3c1e90c62 0x284a375c73f18a2))) (q (q (w 0x1bac0f448cf879a 0x2e44590498b8706 0x1ae44674a139142 0x189c0e683f10796) (w 0x27c14a46b98e7e 0x83c3ae847f0d66 0x189c68c8b930f22 0xde41f0409f8e7e)) (q (w 0x177c63a85b30dbe 0xa5639f86270a52 0x124c23f84f51ad9 0x27c14a837985a6) (w 0x73446783f50582 0xe4c3b28b9106fa 0x179c1c188870d72 0x23942c781e91316)))) (q (q (q (w 0xe0e36e8524813f 0x239c0f4809f02f9 0x7a61528e6c813f 0x2c147ca861b0da5) (w 0x4fc0e68f970d76 0x124e707842b0d1a 0x3b3204fc09f11c5 0x228c054886f112e)) (q (w 0x163e72181071446 0x7bc2d9c2ef1991 0x177e4ca869f0776 0x13845758ea91141) (w 0x23cc2ef88eb11de 0x1f9a2efc8e5013e 0x1b143b78daf070e 0x19cc33a871d0e2a))) (q (q (w 0x38c4217845f006a 0xda4302881b08ee 0x17142708e0d198e 0x23b400488eb11de) (w 0x8a201ac0bf11ca 0xff416082ef05ca 0x27c01a85de8453 0x2f7422940358982)) (q (w 0xffc74188f288a7 0x177c4d388f28bbf 0x27c01a82fd132a 0x2eac7c480088bbf) (w 0x27c01a82fd132a 0x3cd444340358bbe 0x179e49b88868bbf 0xd601a87430b25))))) (q (q (q (q (w 0x1bea2c9c3fb11e5 0x1da46998e47099e 0xf6c67585b50b7a 0x2284663853f0732) (w 0x41c3838e4311de 0x164c44388ed0c4e 0x101a29fc56d017e 0xce40fb83b30b66)) (q (w 0x55c1ed8a0e8b67 0x1b419d85d303ae 0x23bc43688a10f5e 0x164c2d988ed110e) (w 0x2fc29f8339018a 0x268467541578ada 0x27c0ab803483af 0x2a7478b415791ca))) (q (q (w 0xd42b681570c4e 0x28fc12b453f813e 0xffc4da812f12fa 0x16cc1d8820f018a) (w 0x27c17e80090672 0x189c0ab8f170a7e 0xd6473809f006a 0x16e42e48769159d)) (q (w 0xd411d88e8813f 0x9c1fa403591ce 0x55e2b88034825f 0x241211dcf4f1141) (w 0x1354653453f8eee 0xdec08c83f68b67 0x205c4ec83d1079a 0xdee5ee8de70b66)))) (q (q (q (w 0x1e947328c4d0fc9 0x57c46d813d096e 0x1ae601484f317be 0x71c1bd88950b42) (w 0x12dc74a45a1889a 0x16cc6f3815f1036 0x41c5ad81cf17ba 0x168448086c59112)) (q (w 0x39922d0c157006a 0x12dc0198a99174e 0x57c0ac88db17be 0x24d43288891038e) (w 0xd422685a111fa 0x41c35c45a182ae 0x11340e388870ca3 0x222449b853e8d73))) (q (q (w 0xd42d088eb0d72 0x73432845a182ae 0xd42b485a08ca3 0x103c0b9820a8b43) (w 0xc944f585cf04fe 0xe3c55b816b104a 0x16844734173820e 0x1c1c4e3816a84ff)) (q (w 0x1f2c10580ce8b43 0x18dc6208ff5138e 0xb8463c85a10206 0xfc414d85050fd6) (w 0xe3c0f386371f7e 0x16860ea837a819f 0x1ae600289271256 0x24d449580511a4d))))))) (q (q (q (q (q (q (w 0xf9c028893e919f 0x1ae446786871266 0xe3c5f788f287cf 0x17141df46b986fa) (w 0x7544748d2709d2 0x9fc1f388eb0d72 0x160c0b9888e87cf 0x1a1c4958fad11e6)) (q (w 0xf9c5ca800316d6 0xf9e13f8035089a 0x6c51e86831aa9 0x152c03c82bd129e) (w 0x23cc2e28517089a 0xd2447d88fd0d0e 0xf9c47f86131416 0x1e613f80350e86))) (q (q (w 0xb8213fc6b715b9 0x1e447342bd8fd2 0xfdc1ba837680f3 0x301a1a4c6f307e2) (w 0x9c415982b7178e 0xb4c12d84a504fe 0xd4c450808b0eae 0xb0416581191846)) (q (w 0xd241be80271dba 0x2f742d9886d102e 0x221c4758dc71bce 0x15c40e387570de6) (w 0x9e4798079006a 0xbc19a830d001d 0x41421682d30062 0xdf404580f101ee)))) (q (q (q (w 0x12ac1df886d13ea 0x2fec5748de713ba 0x221c4758c8503ce 0x15c43b286f3089a) (w 0x9e03c8035004e 0xd4477852f11e5 0x3892017c02700f2 0x1a0c67c89f5173a)) (q (w 0xc4c0f38ae90956 0x23ac6428571110e 0xd40178765089a 0x2dac47188ed004e) (w 0xbe2b48034804f 0xd413fc571110d 0x16f43b484488567 0x1e5414887028627))) (q (q (w 0x1cc43d442919dbe 0xd26331865d0812 0xd221bac7af1425 0xbc01343778d36) (w 0x238c1ba86ea804f 0x11ac14786bc86eb 0xb4c30c865d0826 0x104e3ab89c887cf)) (q (w 0x27d2013c02716d5 0x12ac22944498956 0x79c728885115d2 0x113447588ed190a) (w 0x254429788f3006a 0xacc01a8079004e 0x171456582ae88a7 0xbc22988e2894b))))) (q (q (q (q (w 0x2b342048cb6805f 0x9a2c1c39508a7 0xbc4443402792a2 0x2ba42558e668c27) (w 0x79c42885170a96 0x1ade47588e90b8a 0x184e379844d0c26 0x23ca35cc2e704c1)) (q (w 0x1e401a8a190c26 0x114a309c027005e 0x20bc185832f06fa 0x23ac4e6826113b6) (w 0x114e16988f3011a 0x113422986b7110d 0x184c29788f30de6 0xbc03c8035004e))) (q (q (w 0x239c017817d11c6 0x2b942ff8542804f 0x23ac72181c911e6 0x55c5b5402f9142) (w 0x1e647688ef0d0e 0x55e4798c850b31 0x55c26489e91f85 0x2262229c1eb110e)) (q (w 0x1e4229452f839e 0x389a03cc8eb004e 0x9a264c4c90802 0x220a017c079005e) (w 0x73c27985b317ba 0x16664a88b6a80f3 0x15a4474402f805e 0xbe01a802f0006)))) (q (q (q (w 0x1e2309c2fb0f85 0x379c0af86b7896e 0x1ea669f84c88ed3 0xce41d988d307cd) (w 0x22c13047c385a6 0x17c4106408b85f6 0x8344ee886c841b 0xdf41bb420d93b6)) (q (w 0x24e42e9833b1582 0x8344558891012a 0xb4c3d487c30116 0xce4004803511de) (w 0xd42b48027005e 0xb945ae402f8b32 0x239a106c1f7080a 0x76c1dc402f805e))) (q (q (w 0x1ed46b0832286ef 0x3214046869f04c2 0xf9444388eb1332 0xd415988e90172) (w 0xace013802f05fa 0x18fa191c14f08a5 0x2bac0ed86430892 0x41c47583231142)) (q (w 0x96403f82368647 0x8de17e841d04c2 0xc8e1598323004d 0xc8c4748d8d0321) (w 0x127c07142b38566 0x9c01780350566 0x26ac11b42b391ce 0x8de19c82fd103a)))))) (q (q (q (q (q (w 0x1c445a685070401 0x244eb8ac50dbe 0xbf419c82370766 0xd4013802f0566) (w 0x23bc2d088ea804f 0x132a01ac8e3005f 0x12c33e8681088e 0x8de2dd8b6a8097)) (q (w 0xd4159c56d110d 0x53c6f184368647 0x8dc47180350646 0x3c10b87b0806b) (w 0x11fc1388529145e 0x8c432988c715e6 0x23ca10bc7cd045e 0x343413f821702e6))) (q (q (w 0x5ce226873d0ca6 0x24dc68682171209 0x15c4444873d0ca6 0x9c01a817311fa) (w 0x23ac2d088ce82e7 0x5f20b9c8e302e6 0xd601a81730ad2 0x23aa0b9ce09131d)) (q (w 0x5cc479805180a2 0x9fe4718027006a 0x9fa0cdc19b11d5 0x9fe01380351b02) (w 0x23a2191c17311e5 0x9fc02884059a4e 0x381c071405191c6 0xd6013803500a2)))) (q (q (q (w 0xffc35f82c10e01 0x26547418e7f1b82 0x16ec26088f309c2 0xd401388ef11ca) (w 0x1444d2893880a3 0x156a028c035004e 0x26541fe82ef11aa 0x256414681de84ff)) (q (w 0x77e0f789950b8a 0x19ec1178b3104fd 0x9fe0f7873d0cfa 0x9fc3728b310451) (w 0x22840f7865303be 0x13042708e43132a 0x1cf447788e50b76 0x1442e28035004e))) (q (q (w 0x27a42fc405191d6 0x150c44f8be90c56 0x23cc0efc39f1cfe 0x9fe01380350453) (w 0xd472184531141 0x23ac028827f0ae2 0x18fa13fc40500a3 0xbec436839f83a6)) (q (w 0xe7a1ffc60b04be 0xa344ac439f8c16 0x2cc41cf886d0c26 0x7bc4ca83ff045e) (w 0x3584252428d811a 0x8dc2e2828d0f6a 0xd401388eb11d2 0x14613f876500a2))))) (q (q (q (q (w 0x1d940f58157110d 0x14613f805111d6 0x1b5c63a82b108fd 0x9c151805084ff) (w 0x5ec0994051806a 0x11fc0d180830eba 0x3dfc27f8099019a 0x4ce756886c819b)) (q (w 0xbbc1db804b019a 0x3dfc52c8d3312b2 0x15a447286531326 0x23cc72188a103ee) (w 0x1cf40f5888707f6 0x144071856d0c4e 0x3a9a01ac027006a 0x83c00782710dca))) (q (q (w 0x19a409188230616 0xf0408f8a3b158e 0x23cc57389cd0e7a 0x12e2608035004e) (w 0x1cf43298d0d042d 0x12e47980270096 0x14632982d31541 0x1d94066c8eb190a)) (q (w 0x12e01a80270096 0x47e46c864b1359 0x1f64138830b0665 0x194c5a982d313ee) (w 0x47c06688f28247 0x9c39e804b0dae 0xc2c197404b806a 0x1fc043800e819b)))) (q (q (q (w 0x47e2e28050810f 0xb9c0bdc22f04bd 0x97e1b288f2842f 0xd4013811f0096) (w 0xac138404b91d6 0x39743d889f71a1a 0x1cf43298b5305a6 0x2c2419b402b887e)) (q (w 0x197432f87d9093a 0x47e19c865305a6 0xa3601380350096 0x8a60258229004d) (w 0x8a43b2865307cd 0xbf412e4229851a 0x12c19c822904bb 0x21a114c027006a))) (q (q (w 0x1af4466828f061a 0xb4c32e865f093a 0x97c3b283390ca6 0x9c01a804b051a) (w 0x9c02582a30452 0x189c39e80388097 0xf8400585888073 0x1d74294825b139a)) (q (w 0x9ac1368289051e 0x1af4210802300e6 0x197432f8993093a 0x15a4313865305a6) (w 0x9c01a804b0072 0x8c0be804a8047 0xac12681228047 0x125c39e835906f2)))))))) (q (q (q (q (q (q (q (w 0x12c01a80270046 0x294c2b4811e8047 0xd4025802301c6 0x462011c8e7004e) (w 0xf342cb860f0b92 0x2c3453d864307ee 0xfc2015c1d509c2 0xd61c781cd0d96)) (q (w 0x16ba025c49d1ab5 0x71c4294073844e 0x238c7f084c8810f 0xc846da853c81c7) (w 0x8a621786a28247 0x936017854311c5 0x9342ff8f4901c5 0x306403c402f805e))) (q (q (w 0xbc4744079839e 0x1814296402f8172 0x3834663822906d2 0x239401188f30b8a) (w 0x23ca05cc571005e 0x379c03c40e38bce 0x38a03cc52f1132 0x23b42cc802f0172)) (q (w 0x3c64189402f91de 0x1d9c5858d6307b6 0x2bf205cc7070d1e 0x33c409e80b9089e) (w 0xbc47540b98d1e 0x602126c56d005f 0x1bf41fa869b0fda 0x28544cf86bf0796)))) (q (q (q (w 0x214a0c0c6270e7e 0x226446f81cd180a 0x8c34782d90302 0x23dc1a588308303) (w 0x24144448569020e 0x93401780230302 0x134c2b4888a8303 0x1a743fb8e471aba)) (q (w 0xf341e881cd0522 0x37747bb8bcd05b2 0x23da146c38f14e2 0x222408380b90ad2) (w 0x8c3478181051a 0xba0c0c24d005e 0x15a4472428d8b26 0x7ac44380b90547))) (q (q (w 0x8c1268181051a 0x166447688ef005e 0x23ac2d088e2805f 0x3caa05cc02f03be) (w 0xb1c3fb8aa9070e 0x17c533803f048e 0x206c42b8e31021e 0x320c30281a9102e)) (q (w 0x190c7068cc706d2 0x1e04472869509c2 0xbc4758c850cca 0x15c401180b911e6) (w 0x43e60088428173 0x134c02f842908bd 0x17dc223800e80bf 0x11fc3ae847f186a))))) (q (q (q (q (w 0xe1c3a681e28303 0x1e40ef86c483c7 0x2e4011802f0b42 0xd8a03cc0b90bce) (w 0x1a5461c8af109a6 0x23bc03c88ea8173 0xba126c56d00f3 0xa3647980790072)) (q (w 0x1fdc2b4805f1115 0x3fd40e68291021e 0x2f347bb83d1079a 0x1a5453888251586) (w 0x8c03c838f05b2 0x2caa02fc28d049a 0x2cc41d384230f76 0x128c58d80b9076e))) (q (q (w 0x4f40d281af10da 0x3b6c67881cb0272 0x22840fb82a30ca6 0x221c24681eb11c6) (w 0xbc0118e430e86 0x17c146824d00f2 0x8c05188e911de 0x4bc5e6402f91de)) (q (w 0x23cc47582d903aa 0x24471405f8046 0x17e017805f00f3 0xe8a087c73504e1) (w 0x1afc37e828107a2 0xfd41e58355180e 0x1a5416c81c7179a 0x1d5c017802300be)))) (q (q (q (w 0x1bb414b8a0c825f 0x1bf434d877d0652 0xe041e58c070d7e 0x2f3405b83f506fa) (w 0x4bc0c181e10772 0x1d5c011869505b2 0x76405b8086849b 0x17c1268891025e)) (q (w 0x34a205bc02305b2 0x2f341be863f0b6a 0x16a43ca84ea825f 0x9ec14088270d0a) (w 0x22440438bf501f6 0x1a540e38bcd05b2 0x71c240812f010f 0x17c05b85ff178e))) (q (q (w 0x326c5ea40b78046 0x13541408bd30d4e 0x4be4c68e730dfa 0x1b0c126cbdd1e19) (w 0x3efc60c8de7025e 0x24e444c893f03ce 0x8c34a82d9016e 0x16cc12640b780be)) (q (w 0x73c011824d9bce 0x128213dc05f110e 0x932146c8fd0802 0x9ec1464291839e) (w 0x24e205bc02f016e 0x17c44380b7049a 0x24e402f852f0046 0x14545e140b7816e)))))) (q (q (q (q (q (w 0x3b6c29c8137121a 0x16d44f4809502b2 0x1b8c37e869b0efa 0x1d5c39f87930d7e) (w 0xfd41e58bcd06fa 0x25634a889105b2 0x21e5e38481010d 0x8c04381c70129)) (q (w 0x21e13d80b700be 0x9ec04381df11f9 0x14bc1264087816e 0x17c04389391132) (w 0xf443fb405f8046 0x1e443a3876b17ba 0x190c1e585ff0956 0xb6439f83f50c7e))) (q (q (w 0x8c0ea85c5182e 0xbc03c405f80be 0x934443405f80be 0x17e011805f12b6) (w 0x21e7808cbf1dbd 0x2560938b810669 0x15b402fc05f11d5 0xfd41c98ff4816f)) (q (w 0xb640e68bf5179a 0x23cc0efc887024f 0x38dc1b18de0849b 0x128c05c8423084e) (w 0xc40d281af0272 0x3c44f28d3b1db6 0xef46bf40b980e2 0x93612688e284f7)))) (q (q (q (w 0x17c5838023016e 0x321c23c87c4851b 0x100a158c72f0e62 0xcd44ac8203132e) (w 0x38da13dc3b304f6 0x1ccc643878d098a 0x239405c827b0e5e 0x1cfc146888711da)) (q (w 0x2dc2b488f30c4e 0xbc02f8b070046 0x34ec158827a8173 0x221c472800b00e2) (w 0x15a405c8137051a 0x189c011873f005e 0x2e02f8b07016e 0x14e44ac85b51019))) (q (q (w 0x1cb428a867f0f22 0x111c0e58e3710da 0x1cfc07889e51db6 0x68a05cc3b30c4e) (w 0x3dfc69981810932 0x110455941818c4e 0x143a146c6270dc6 0x604699809d1c02)) (q (w 0x239405c828d1efe 0x21c204ec3b30c4e 0x34ec07240b992b2 0x4dc472886d00e2) (w 0x27409b806b0172 0x23cc0ef88e3110e 0x2dc31380230e7e 0xbc02f800b0072))))) (q (q (q (q (w 0x23ca005c05f0ad2 0x1eb201cc2d91a62 0x1ae45188f70202 0x17c01188870072) (w 0x49c0354039816e 0x8c05b8039110e 0x22843d787ac8073 0x221c04ec8e500d7)) (q (w 0x15a400580b70046 0x2794555400b80be 0xe4209824c8173 0x8c017805f016e) (w 0xf8c58a815e8073 0xe40fb81ff142e 0x2dc011805f005e 0x23ca005c00b0382))) (q (q (w 0x2a017c3cb133e 0x2e477805f0ad2 0x23a201cc3b30171 0x23bc01180a30016) (w 0x17e6ec8e9a8017 0x1e7c3d38dcb1035 0x5740ac805b01ea 0x16e2fd85b30cee)) (q (w 0x16a05bc5c917e1 0x19dc2d985fb1106 0x239a02dc1cf016e 0x1bfc36a400b8016) (w 0x4347ce85568173 0x370c47940e5840e 0x4365ed83648203 0x4342ff8ec511d5)))) (q (q (q (w 0x23a2086c3cb11e6 0x2282093cd270a7e 0x3d2423f812713a2 0x2f6c46c85ff0c56) (w 0x23cc693800b11d2 0x1ddc005412791d6 0x349c474818191e6 0xf2c086812683bf)) (q (w 0x3a842fd8c70821b 0xfdc1c987e51ca2 0x3604476412783aa 0x1a3c34c824d91ca) (w 0xf341e88126851b 0x9a2093c8eb021a 0x1d4c38a82051e8e 0x16421642b18ede))) (q (q (w 0x21b412384e309ae 0xdf41cc8e811776 0x78c64186830562 0x238c1e588ed01ca) (w 0x17146148e431142 0xe243d0840280b3 0x7bc02c82b1996a 0x1d941e5878101c6)) (q (w 0x8c72188a10b8a 0x8c146800b11c6 0xda455340598016 0x1d4c245820508ea) (w 0x20946ce8f770ee6 0x17ec6c4428d8b8a 0x73c5fa8ae91ca2 0xca61f188e28627))))))) (q (q (q (q (q (q (w 0xd2e01183138626 0x166086812700b2 0x182c4aa81ad09d1 0x166475805911d2) (w 0x2f6c46c864b17c1 0x122c4e3410d8e7e 0x36743ad8772824f 0x11d429e43698b8a)) (q (w 0x271a1bcc5c515a6 0xe063b7876d0b9e 0xc474802f00b1 0x102474f402f80b2) (w 0x220458c84270152 0x2fd417c88931116 0xfa42da85690ada 0xe043b58cad072a))) (q (q (w 0xf341e88ff5138e 0xbc01184810de6 0x1b5c3a3872b1726 0x1e443ae847f0f26) (w 0xf2c68c86270e7e 0x3dea017c00b00b2 0x140c36b838903a2 0xc01788e883a3)) (q (w 0x2a6c440402f80b2 0x15b40e08bf51112 0x174c352864d1092 0x1bcc3b7876d0b6a) (w 0xbaa17cc4fd0902 0x238c6488b9b1eba 0x1d521c0c6b30e56 0x2c44483e31536)))) (q (q (q (w 0x90c10183808727 0xdf41aa82690542 0x11fc3a3878105f2 0x23cc68c87910eba) (w 0x267c39f86271726 0xc00588e90796 0xbe0118059005e 0x381c3c88d7316a1)) (q (w 0x3464011873f0c4e 0x74448542698016 0x1a3c34c8269172a 0x2e4a0e8c00b0046) (w 0x23a4134c73f0c4e 0xc0e8802f04e6 0xbe00583cb00b2 0xbc02cca3711d5))) (q (q (w 0x2a942c6867284e7 0x14e429e87170e36 0x90c1238ca90636 0x30a407281e31776) (w 0x30b401188ed0b8a 0x1cfc475834b0016 0xde2150c2730302 0xa3418d853d08b2)) (q (w 0x78c5dd8243048e 0xbe62e28c2901ca 0x23b21aac27311c5 0x17fc2e2863b05f2) (w 0xac4011800b0de6 0x2c2ff863f0382 0xd54475834b0b8a 0xa8613981810542))))) (q (q (q (q (w 0xbaa158c2730301 0x80c43686ad0132 0x2eec321824303a6 0x23b407281e305f2) (w 0xedc2e28c290de6 0x2d02072ce431142 0x183c302845b1512 0x30c431d842311ca)) (q (w 0x25a439584cf02c2 0x39436b8d130a4a 0x228417b80e31686 0x30a44718f1707be) (w 0x1cfc00580231c86 0x8c18985c50eca 0x25645c38ad081cb 0x2c31d84cf11c6))) (q (q (w 0x11fc3c585ff0e7e 0x1714072862b0c5a 0xbc158805911d6 0x26ec3b840598542) (w 0x16447440e586b2 0xe643a94059800a 0x8c10281df0b8a 0x9cc47581df0696)) (q (w 0xa043b5405980b2 0x1bac00541df8ede 0x1447480590487 0x189c39f8aa28503) (w 0xd444e7832e8543 0x15b4397875f0a4a 0x1b740dd878d0b6a 0xa8414a847f09ea)))) (q (q (q (w 0x7041be8b911c72 0x2c3a183f507de 0x1cfc3b283e50046 0x1641408ac30c4e) (w 0x1643188191005e 0x15a42c788f6805f 0x1e4c36b88ff0503 0x2a6c45042958c4e)) (q (w 0x390c2b68393052a 0x189c1508243140a 0xbc47142958016 0x100c0e08ad88563) (w 0xbdc54d83b105ea 0x8c14a80790562 0x23a431382a104d2 0x2c02c8005005e))) (q (q (w 0x23fc140888884d3 0x12340b242818c4e 0xa044ac83df05ee 0x8c00587430ada) (w 0x2c7218e070486 0x2ab423f41658486 0x2a6c4728a7900e2 0xa0617b86270ad2)) (q (w 0xf8c14085690139 0x59403c82b112b2 0x2c47482690046 0xbe02c802f000a) (w 0x1666c081731229 0x1a64347824d0015 0x9366428b1282e7 0x9a63b288eb11d2)))))) (q (q (q (q (q (w 0x8a0b9c1730045 0x130c6a74187830e 0x30b46348f570712 0x2c01180e511c6) (w 0xbc13982a1830e 0x9fe355827e84e7 0x8c0728187005d 0xbc00181d10016)) (q (w 0x23645bd402f84e6 0xdcc0938d9c83a3 0x744479838f03c6 0x1bcc4758f4f1142) (w 0xbc16682c30016 0x43447941278046 0x35aa086c00b024e 0x23cc5f78a8706fa))) (q (q (w 0x4341e586f30f02 0x436093800b11d6 0x190c27684d11ddd 0x21141b483eb1ca2) (w 0x1f943d187e71052 0x23ac093c5c5182e 0xb5c16182cd021a 0xbc00586f30046)) (q (w 0xa340f78a54821b 0x1bcc45088e301c6 0x1d9401782c10016 0x163412240e38046) (w 0xabc71185370636 0x19c479d8f8f0e36 0xa7c14c85c51852 0x2f7426b881683a3)))) (q (q (q (w 0x303c0e98e510c86 0x23b414681d10fca 0xbc60a800b0de6 0xd2c2e2802308da) (w 0x2dac475810d0302 0x3604191410d830e 0x6065b5810d0016 0x49a080c0e50201)) (q (w 0x49e16b82c3059a 0x49c72180e501c5 0x1bcc011802f0302 0x118a071c00b021a) (w 0x43436b80e304fe 0x23ac002800b11d2 0x164332810081c7 0x1a64086800b1a4e))) (q (q (w 0x38a02cc02301c6 0x9a402c410182e6 0x16607182a10202 0x16400188e90486) (w 0x16d41c1847e81c7 0xdd405486230bda 0x1d94436856d0a12 0x8c16b86270e7e)) (q (w 0xb0402c80e307ca 0x1640be800b005e 0x4060b2829481c7 0x238c78b82810139) (w 0x404226832900f2 0xc47486270046 0x1e600580e300b2 0xc080c2a311d1))))) (q (q (q (q (w 0x3c5a03cc07900b2 0x381c474410d9c3e 0x49e02c80030016 0x1a3c5a8810d11fd) (w 0x23a4313812700f2 0xb0402c800301c6 0x239c0058023005e 0x3d4c6ec88828047)) (q (w 0xbe0e785fb17ee 0x1660e7807115ea 0x2c7a03cc5670045 0x301c0ac83cb01ea) (w 0x1bec62a86bf026e 0x174029848f0846 0x8c291886100ce 0x212c7f340e38e7e))) (q (q (w 0x176c43188351bf2 0x17fc2cb80e3028a 0x2ebc0f3814d14f6 0x238c472888709c2) (w 0x14c447788eb11da 0x1d5c3b280bf0046 0x1afc79440e380f2 0xf2c1418797184e)) (q (w 0x17fc2cb87570eca 0x157c5af881a821b 0x3152093c1371d2a 0x19543b0825b009e) (w 0x14c32c80d70846 0x62c6138c330226 0x1dfc093815901e2 0x347476e837d0582)))) (q (q (q (w 0x1d942988f53021a 0x17402a85970b6a 0x29ec2ff886100ce 0x238c39f80230a46) (w 0x2ebc47588ef09c2 0x238c4728887170a 0x2fc03c88ef11d6 0x2a0c62a40d781c6)) (q (w 0x3a071c42308ae 0x221a0a6c07b0106 0x3ec04f416580f2 0x35c479802b1882) (w 0x79c2708baf11da 0x27e4778165017e 0x239206bc9ff1351 0x27e47188eb013e))) (q (q (w 0x27c0b9c5630045 0x276470b8158813f 0x174033810d024e 0x295c270859710c2) (w 0x8c291873f14f6 0x210a086c1e70b66 0x4e403387a50966 0x236c0ac815f027a)) (q (w 0x56409c8b4e82fb 0x57c09e806711b6 0x1cfc7c0418182b2 0x39f42e683be830f) (w 0x159c443418b872a 0x1bcc06788f283a3 0x27c011818711d6 0x61c01140cf82ca))))))))) (q (q (q (q (q (q (q (q (w 0x157a0f1c09f11e6 0x96a121cee7009e 0x11ec03d824305a6 0x26a4291873f13fe) (w 0x1db42118d2e84d3 0x3a6c0b484cd1c8a 0x1ab41388297015e 0x9a436e84f70e1a)) (q (w 0x21b413c82d3188e 0x16d44d484091886 0x11dc76b8f6d0582 0x3d4c2fd8c410256) (w 0x3df447288a11bb2 0x53c379873f11da 0x9a60f3818b0046 0x218461f80e30a25))) (q (q (w 0x1cfc298815d02be 0x78a139c0230a46 0x33c0b2809f04d2 0x158401141e391d6) (w 0x2564755409f813e 0x2dca13cc2ef05ca 0x11e2258ee7008e 0x157c121804316e5)) (q (w 0x1444310427f808e 0x2dcc16082fb1ce6 0x157c02780490086 0x8c291873f0886) (w 0x238a021c339017e 0x1264798035806a 0x35da027cc8911e5 0x17ec093847714de)))) (q (q (q (w 0x117c00a8a57016e 0x138455f81cf0b66 0x8c291873f11d6 0xc421180bf0503) (w 0x1d2c45040318896 0x3d4731428391d6 0x17ec2d9815d016e 0xa362a081cf1aee)) (q (w 0x157c14ac13711d6 0x8c291804f0062 0x23bc47281650e7e 0x22840e487de8063) (w 0x23ac4798ce31b42 0x8c04f804f8e7e 0x218403381268533 0x73c14685fb14ae))) (q (q (w 0x138401185230e7e 0x59401884a711d6 0x23944778299017e 0x260a018c0230ac2) (w 0x9fc66740bf8236 0x148c39f8279008e 0x301a023c3390046 0x2cd426283b112b2)) (q (w 0x4b4109855f066e 0x11c021800f0296 0x53c291873f017e 0xc419c856102ca) (w 0x15844758023013e 0x158c47288ef0046 0x43447140318046 0x23bc011856311ca))))) (q (q (q (q (w 0x23ac0118567110e 0x11e0f0818a8087 0x221c477804911c9 0x10c03c80230ac6) (w 0x10e01185630b76 0x108c22f805d0501 0x23cc27082950abe 0x1cfc47788e5110e)) (q (w 0x10c22285630a46 0x10e03c80230062 0x23aa024c41b1bdd 0x8c2b185bb0086) (w 0x1172021c0230ac2 0x18dc02f409f9d32 0x2fe1a0864280bf 0x3a5a086c339117d))) (q (q (w 0x33fc186800f0462 0x264c32f89ff0eba 0x10c4b682d30ca6 0x8c291873f0062) (w 0x35c40f188e28063 0x133c17940438046 0x49e011853111c2 0x3a640a5c0f502b1)) (q (w 0x38c2af8861026e 0x206c40281270846 0x73c7a985fb1bb2 0x148c39f88e5110e) (w 0x31942b380310046 0xc40c388f30e7e 0x10c4758d710046 0xf4402f40e38046)))) (q (q (q (w 0x17e0ea8b0d079a 0x49e47288e3071e 0xc412e818711e6 0x23ac09bc0230ac6) (w 0x90c12b40e381c6 0x3c3c6807b0dba 0xcbc100812d0e5e 0x207c4e189b508e2)) (q (w 0x319419c83b1041e 0x148c39f804305fa 0x38c0188d710ace 0x27dc46a40438046) (w 0x1ee36b8e0518b6 0x2354138830b19fd 0xf2c1f88169052e 0x1ee291873f00f6))) (q (q (w 0xef419a872f1c09 0x11dc03d820f1bca 0x3d4c2fd8dd90256 0x238c5c280471142) (w 0x61c12e88f311ca 0x158c01880e30ace 0x10e47580230086 0x35c402180cf0141)) (q (w 0x2cc456b407b8046 0x1434064874b09f2 0x1c2c20b86dd0ace 0x26bc356821105e6) (w 0xbf4011897f030e 0xc439f8c6504d6 0x10c011807b1ae2 0xec44698b2680f7)))))) (q (q (q (q (q (w 0x9a40508c650672 0x35c42b380c905a6 0x61c4d7873f00f6 0x8c021897f0062) (w 0x1ee0c388f28087 0x28647581370085 0x194c5a9822f021d 0x1cfc02180a106b2)) (q (w 0xc601180310a46 0x10e1328aa71e39 0xc601185610061 0x138447181e71bed) (w 0x23bc4728887009e 0x2e5c027c5230e7e 0x1e401880230ac6 0x16c44340a191d6))) (q (q (w 0xc403c80a111de 0x4f4401405b91d6 0x3b6c33b815d01ea 0x1ec02d40a180e2) (w 0x164018405b8046 0x35c402d816511ca 0x13a02dc8eb0046 0xc434c802300f2)) (q (w 0x158c472802300f6 0x1ef4405404f8046 0x42c8827280f7 0x1a6403881cf005e) (w 0x13c02d81650062 0xf440b4403191ca 0x205c62b83f707ea 0x17ec6208f5308ee)))) (q (q (q (w 0x158c018404f9bb2 0x8c2b088eb0046 0x16e0e789f88063 0x8c47588f3191e) (w 0x18ac23f86270bfe 0x3260b280310c5a 0x22444448bed1129 0x38e4ff8c32819f)) (q (w 0xc4313812711d5 0x23aa087c0c9089a 0xc431385ff00b6 0x2212093c16500b7) (w 0x10547a985fb00aa 0x21b40b28283039e 0x189c2ff88eb036a 0x18b4315847f0902))) (q (q (w 0x49c064844d0062 0x4f40a840c9821e 0x73c0af815d01ea 0x17fc02d80ce821f) (w 0x8c01885670c4e 0x18b4315847f145a 0x16e01180c90062 0x29ec0e4810d1101)) (q (w 0xc42b385ff112a 0x16e02d80230192 0x73c01885ff13f1 0x11fc516805b019f) (w 0x8c018862d0c56 0x189c475805b8192 0xecc64540c98062 0x43643388810256))))) (q (q (q (q (w 0x18fc07885b501c5 0x33c0b240e39db6 0x18ac0c2847e819f 0x33c01180310c5a) (w 0xe3c62b83f6824f 0x4b403c8888825b 0x1f8c40b884519a6 0x11fc06786f30902)) (q (w 0x1904268862d0c56 0x17fc064863f0b72 0x1392096c1270062 0x2c404988b90092) (w 0x26c024c0d10082 0x219c180841503e6 0x16d409680791102 0x18fc63d84cf09c6))) (q (q (w 0x17fc39f80230c82 0xc4316862b08fe 0x49c06480cf089a 0x9ac6368afe8127) (w 0x17cc090836d12de 0x21bc45185010136 0x11fc6d381c903aa 0x2222068c5ff0382)) (q (w 0x122068c0d1038e 0xc0420a809b0be6 0x72443388810a02 0x70406880791b4e) (w 0x189c2ff873f0126 0x33c64780c9089a 0xc4316862b08fe 0x35c44040498046)))) (q (q (q (w 0x17fc31f85b50b9a 0x323c02488f30ace 0x18b4315847f019e 0x222203cc0230062) (w 0x71c0e981c9021a 0x1242b380790382 0x18ac23f86270046 0x38a024c0310c5a)) (q (w 0x17fc0118049039e 0x324018862b0c5a 0x2394018862711d6 0x1844483403182e6) (w 0x18441bd89248093 0x29ec024803114f6 0xba44a340498062 0x12601880491202))) (q (q (w 0x2a9a03cc6111249 0x23d2049ca451b4a 0x33e74880c98062 0x6fc0de80dd02ed) (w 0x274c052c3cb014a 0x1f0404482fb0c26 0x1144320847707ba 0xeec3088dad1ea6)) (q (w 0x33c48f8945128e 0x165423e86310062 0x1240f789950306 0xc45fd89248093) (w 0x251a068c4e11d22 0x124068891f034e 0x2ec49240498062 0x251c04088ae8177))))))) (q (q (q (q (q (q (w 0xc405d86428103 0x34647784e11d22 0x3a4444a40498092 0x12601880491136) (w 0x251a06bc6110191 0x3ba06ec0310c22 0x38e2958147022a 0x2641388097001e)) (q (w 0x2b406980d5015e 0x7b4174890105f6 0x190426783dd0112 0x3be018894701ba) (w 0x26400780e304e1 0x34c06a811d015e 0x2b617d83bb015a 0x34406780ef1129))) (q (q (w 0x245a024c04908fe 0x245a057c03113e6 0x34a071c0310c22 0xeec17d8613014a) (w 0x36b42d088f7132a 0x38c31f85c5122a 0x2f1404481ed0f82 0x18c428580af07ba)) (q (w 0xc448b8bd91222 0x2b447b40a58306 0x16d42e2891514b6 0x2240f680e30c7e) (w 0x205c05784cf07ba 0x379c052847d094e 0xc448b8bd91222 0x22940748162814b)))) (q (q (q (w 0x245c44580a5015b 0x12601880491212 0x2960188f351249 0x292057c20b06b9) (w 0x3eaa074c0491a3e 0x190426880ef88b2 0x45679a891e821b 0x1da2074c04901d2)) (q (w 0x49e4848911020e 0x2402024c04901d2 0x7b406a82fb05d2 0x133c1ee80890136) (w 0x22544a380dd0c82 0x33e0248031019e 0x4540678d1f014a 0x296c47b40a5819e))) (q (q (w 0x7b440b80d505f6 0xf7426a80890136 0x2f640718641099e 0x245c48881271116) (w 0x120401880a51212 0x29606880498092 0x242448b8ee91149 0xc402480a5019f)) (q (w 0x3ccc60583f48093 0x20b2052c81718be 0x1c6438e8799085e 0x366c29a8275063a) (w 0x2941c588db07ee 0x205c42b84770c7e 0x11445ec864109a2 0x5b40cb8406814b))))) (q (q (q (q (w 0x224793809713e2 0xbf40f788c310fa 0x133c47180d1932a 0x6ac44c40dd8c82) (w 0x169405280dd1112 0x18fc27184d10b6a 0x12437980d70c82 0x65c0b640dd8192)) (q (w 0x254c1e589f10c26 0x23e44ca88c31246 0xbfc06a809705d2 0x138c439808903da) (w 0x22343088641099e 0x25e02480c901ba 0x25a06ac6110219 0x24a04bc8e5033e))) (q (q (w 0x24e301860d0e92 0x34c2ac82b9080d 0x22417f80d383f2 0x21a445189b11166) (w 0x138c26885a51102 0x2b9431f80a5099e 0x1bcc06480d70c82 0x190a052c0970092)) (q (w 0x35405d8ccd09a2 0x57c033805d08a2 0x25c01880a51d16 0x1e60188078814b) (w 0xc44928a41114d 0x23e44ca80d281ab 0x21cc04482ff01aa 0x1e432084cf09c6)))) (q (q (q (w 0xc449289fd1246 0x19c6d84079914e 0x22347458b7902be 0x29449288a700f2) (w 0x33c04b80490062 0x754024c031012e 0x197c07d8b4a80f3 0x34d432989bd0022)) (q (w 0x330c4c086c911da 0x33541e58adb0f12 0x22417d811d0c26 0x23bc70e8dad10da) (w 0x60c47188f31fc2 0x170c2db85c50b6a 0x12431a86390382 0x25e06480791332))) (q (q (w 0x1e447188c31909 0x1fcc0684097812e 0x138c46588e305fa 0x2664308863b099e) (w 0x12404b80c90382 0x1e6472888700f2 0x1e204bcfaf12bd 0x2bbc4738049039e)) (q (w 0xba406440498092 0xf2c308895280f3 0x23cc4fb8b3107fa 0x230c3a0865303de) (w 0x16ec7be88e305fa 0x1e44cc88870092 0x27dc63140798192 0x3824052c6a915e6)))))) (q (q (q (q (q (w 0x3df447987410ca6 0x1d940ab40cf8b76 0x1e40838049019e 0x238c4df88f280f3) (w 0x3df445089fd019f 0x1e411d80c90b76 0x14ea024c8e70092 0x2ecc23b85370022)) (q (w 0x1184240842700d2 0x10242108bd508b6 0x4632e865b005a 0xd7c30185b70b45) (w 0x2f4c5d98751189e 0x1184205840d141a 0x193c6608671047e 0x32cc792869b0022))) (q (q (w 0x8a436080c70e12 0x23bc02488ed09c2 0x3240d388e50192 0xb616d8be48023) (w 0x32ca034c2e911c5 0x81411540799706 0x1a844de87d705a2 0x16dc2e180790d8e)) (q (w 0x36b431d85b10b6a 0x1a41dd84e10c22 0x32400886650092 0x31e0d388f280f3) (w 0x239447780c900f2 0x2ec708864280f3 0x146c1c287628177 0x3c3c1e987170a32)))) (q (q (q (w 0x171c085818f1496 0x2ec33288a109c2 0x1524008807909c2 0xc404080310092) (w 0x2b448b401180f2 0x4601880790022 0x12ec38984bd02c1 0x101c4f487230e5a)) (q (w 0x2e2435489b70ef2 0x238c0f788f30776 0x2b8438d867880f3 0x17146ca809302aa) (w 0x1bcc47680790e92 0x69c067407985d2 0x32400882e900f2 0x8141d040798bbe))) (q (q (w 0x2cdc54889bc8103 0xc7c04083208127 0x1e603c88e48103 0x166c47940ad95d6) (w 0x390c29e8a9307a6 0x1e405688a10f6a 0x332c19040118022 0x10442584079863e)) (q (w 0x21341038aa71012 0x99478e8cd31dfa 0x2b62dc85c90e92 0x2f1a05dc573110d) (w 0x23d46de87571de2 0x171447985b511e2 0xfc41c581fa819f 0x23b2068c1e71b9a))))) (q (q (q (q (w 0xf54478800d198a 0x2392067c8ef019e 0x25ca069c8f10ade 0x34206ac8d90bca) (w 0x7ac47a83d50c22 0x15cc06a88ed110e 0x170c06788f1001a 0x11fa067c5b50b6e)) (q (w 0x1c2c39586e11406 0x367c40740d18e26 0x33c53f40d58872 0x29346de40cf91e2) (w 0x29044a440d792e6 0x190206ec8b10c92 0x6e46b540e383c2 0x7841c680e302b2))) (q (q (w 0x152449680ff09c2 0x250c2b189131162 0x22c42e3892101ba 0x1aba06ec0cf0b6a) (w 0x23644b98dbd0c56 0x15940678aea81c7 0xf345b640cf81ba 0x37653d8a610c1e)) (q (w 0x23c406785651909 0x3a611c89d4819f 0x42e32986a91461 0x23aa086c56b11d5) (w 0x33e478856b019e 0x3464b586a901a1 0x239208ac9e711ed 0x239c2b7810701fa)))) (q (q (q (w 0x238c39d83a90aca 0x33e4758887019e 0x228208ec3991731 0x8ca093c8f51f86) (w 0x342096c427085e 0x7420840d18eb2 0x33e06788f0826f 0x33c0a3c56b11e1)) (q (w 0x5462b988f0819f 0x33c0aac0ab11e1 0x55e6078246819f 0x1dac28c840b154d) (w 0x91a0b0c5390a7a 0x295a0b1c2250b0e 0x221c0e788ef019e 0x34e478810d01a6))) (q (q (w 0x239a0b2cf091b89 0x2adc4834169820e 0x544069416d924a 0x1cec1d488e281a7) (w 0x3e8c130415191e2 0x7ac07e417384b2 0x1bcc0b7888711ce 0x23c406981510aca)) (q (w 0x2b8a0bbc8f1021a 0x15941b588f9020e 0x23dc44480710a92 0x546478815102ee) (w 0x23d20bbca9f1295 0x159475b837d161e 0x5dc588816c830b 0x23ac2b283e5030a)))))))) (q (q (q (q (q (q (w 0x23ca0b6c8870ad6 0x5b20bbc8e70336 0x54406988f1019e 0x5b66f283c4819f) (w 0x126c74282510cc5 0x5b45ed8807092a 0x1aa415686df0786 0xf9439d80e31d6e)) (q (w 0x5dc4ea85650c62 0x3a2071c5650c62 0x54406780e307ca 0x23c408688f101a6) (w 0x34e0b788e2819f 0x15cc478856f019d 0x1b9459840cf91e2 0x1cf40fb8a510f26))) (q (q (w 0x11dc576815881c7 0x4fc074cc971bea 0x206c74c8326821b 0x185430d815901ea) (w 0xb547fa83f082a3 0x5b622f8e9907ee 0x22720c2c8b71571 0x79c304815f1d32)) (q (w 0x61e5bf813b01fe 0x62e172822f057d 0xbec309817b1661 0x65e17e869e82f7) (w 0x66e4ac83f91651 0x2c20cfc6911671 0xa1c04c8af70082 0x1060d1836d078e)))) (q (q (q (w 0x22b445a8a351149 0x27f44544099915e 0x28d447b40b19262 0x24f20d1c90111fe) (w 0x2d220d3c00d10d6 0x45c49d41ab827e 0x26208bc935121a 0x3406780b118f6)) (q (w 0x2c449741b591e2 0x6d45d489448163 0x2c4478800d0c12 0x153a0dac8f5019e) (w 0x33c4748a35034e 0x216c44a41a791e2 0x69e06788e9034e 0x69c0ed8a491b25))) (q (q (w 0x3406788e90132 0x6aa0d3c8e511e2 0x25040dcc91714d6 0x23a400681a71136) (w 0x23a408b88f1019e 0x45e478800d019e 0x28d444d41a7836a 0x76c6c988951116)) (q (w 0x33c0588099034e 0x26608b88f1001a 0x243449d8149124d 0x23c40678099126a) (w 0x2c60d189068133 0x2be204cc1550131 0x33c47488ef09c2 0x1cdc5a241178392))))) (q (q (q (q (w 0x526344842b0eae 0x22b444088af027e 0x23c406788e9001a 0x2664728099022e) (w 0x23c4067857f1401 0x23a204cc8eb0132 0x13846804117819e 0x69e05588868347)) (q (w 0x23c447788f30346 0x346a0d1c8a10132 0x33c485888b03b6 0x245445281550b9a) (w 0x26647580990346 0x221a0aac0ab1135 0x113447381a39192 0x26408b885b1a4e))) (q (q (w 0x6d40ed81a6836b 0x1e7c63341b591e2 0xee40a0813b19ce 0xe6c6fd8a808277) (w 0x15ec055888c8283 0x26447881410aba 0x23ac4508117036a 0x15dc6f588e68133)) (q (w 0x26604c811711e2 0x2640a0c1a711e1 0x6d62bb88e68133 0x22820decb1d11e1) (w 0x2aec4a040998132 0x20ac47f84e119c6 0x34499890f127e 0x72619688e8837f)))) (q (q (q (w 0x17d43bd87471645 0x243448a86090776 0x5520e4c8e90392 0x23a40e4893b0372) (w 0x2c447e4155837e 0x2c6474800d02aa 0x264058807d11c5 0x23c42bd80cf11e2)) (q (w 0x33c4748d2711ce 0x243c539882a8163 0x33c474800d1266 0x49a058c8f10162) (w 0x17d447288eb146a 0x23a404c88f30306 0x26647180b1019e 0x264058c57b11e1))) (q (q (w 0x26450089228133 0x23bc06788e91a4e 0x23ac51a88e48133 0x5220aac465024f) (w 0x55423288f51aca 0x239406788f111d2 0x2fb2058c0b111e6 0x23a469389890c16)) (q (w 0x26406780b111d6 0x2640678fca8133 0x239c478857711de 0x26606788e91a4e) (w 0x344998d1f121d 0x15ec08b812711e2 0x182c08b40b191e2 0x245a0a4c9e7024f)))))) (q (q (w 0x23c4058814900fa 0x23c42bd8127022a 0x23f403e893a822b 0x1f647880b1022a) (w 0x242c67b860501b9 0x1f40f38099019e 0x2c438280dc8163 0x79c04c890b19ee)) (q (w 0x182c058c0cf00fa 0x34086890e81bb 0x1c1437780b111e2 0x1f41c781e701ba) (w 0x10d8132 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,220453289377796),(4,12953264180),(5,140203840405625),(6,2040039),(8,532378297340395715772730220597),(9,238718269719232517),(11,88253540411941717050294276),(12,25388807397082652425232390),(16,84121834545192),(17,17114497145),(18,4462657519995044427008637865156681),(19,1148544363044741160),(20,382841706414252057),(21,4612194978516494196796),(22,314474250737466603459238527004),(23,4612122907726168924164),(24,17114521721),(26,7084112736385195483161),(27,39034340671495),(28,869295893689450548),(32,343041183845441343247662490591969305264181),(33,37783064338996525166714933),(35,68725986828317),(36,64987585124560023427915816),(37,1135039063399112893),(38,963883583378350223),(39,4612122907727779668000),(40,8522958762590473715752),(41,468425493705203782),(44,4612122907726974361625),(45,9408807818038719619112),(47,4612122907727779823669),(49,7379269653164534194229),(52,12885942369),(53,5756068744874883883033),(57,4464575976734726627335),(58,139103322218702),(59,139102516093015),(60,307028474880416613800310177812),(61,2662677),(62,554661517327472361794475196441),(63,110510113611816),(64,6409548463228623803140394285498388),(65,79723788017704),(66,84121834528808),(67,1017903684128563285),(68,84122371432488),(69,7416460413525399052328),(70,110511187370024),(72,3914970574576625371637837124608087),(73,314467903286734919235539517484),(74,66497856856305024539598900),(75,4685896379820402974745),(76,131949717815349),(78,7379400274594278744089),(79,119989724848320537444950034),(80,257516918307110920267007000601),(81,544997683157966889),(82,626472017708679818094706925608),(83,25692699257109127823933444),(84,8892344075504718160017),(85,2039961),(86,172884213855158275206949467534898590294057),(87,88253540384920118480756740),(88,326708294948631360434744871638889518137369),(89,4685909891720541315093),(90,27204041017111690512547879),(91,563012082338471968),(92,1405117107468425925369971755242266612084318216),(93,16711868440),(94,563000536124137532),(95,307038449293313298171917762588),(98,9408852893623250985012),(99,138546988720213),(100,14429438073),(101,3579091728801565245449),(102,846779546632224820),(103,14429388853),(104,9335183037309419651247),(105,136896714440768),(106,252565762797351150817646911494),(107,1148557009912299735),(109,544997684231725141),(110,326708294948631360434744871643837320462361),(111,21104030014089462360109902238228889646),(113,631419243803661423435591163944),(114,1148550411634335785),(115,1013427576856109109),(116,1967616587058224210081665622679574),(117,76473634906646785942020149),(119,1724205386173613933998291294404612),(121,3210026231940983791641),(124,563017027187785773),(125,508963937866719277),(126,436889298781020180),(128,15100198984),(132,77077544396099341609599016),(133,9335137995806527103001),(134,326708294948631360434744894162934968942617),(135,29319919518907465856131080),(137,25389360799403214108672004),(139,8053768245),(140,34155475169369098644045873),(141,117107988783156),(142,562979093499682836),(143,72544072527512889412976680),(145,8707277580689427808276),(146,117108257234996),(147,65977208004661),(148,990910129816969349),(149,117108525670452),(150,255042851727963566798520131605),(151,1382810917752065132032530784992476247068377092),(152,1148544913673650366),(153,79169736351764),(154,130857387475110),(155,1459212463857246245),(157,279803768539499196842823049220),(160,983064),(161,1787980734951661572),(162,37480131907821365579317276),(163,15101255800),(165,238708374114582547),(166,80274080735272),(168,1927044336886028436518652218646550),(171,18611301470061458144589112375601397768),(176,2535603291679361968748515425615892),(177,4685941425711475925000),(178,314470018058256409860937941031),(179,8855473106448705839177),(180,116551789518869),(181,563009331411722260),(182,18777455009153188243196113489504706578),(183,136902150586440),(184,314474552304838721562902642716),(185,8486331033006531444776),(186,132506655056079),(187,9298167936024578629685),(188,67707778903647234107318293),(189,571986635831233589523535429672),(190,22065294523412635845861396),(191,38388006895683750760710169),(192,34154847921511150764892180),(194,596756922703607725343632654493),(195,314466089639674511917809115161),(196,224308895670348),(197,77077544265493857132724264),(199,238715522013962260),(200,117661972242528),(201,1148550411634598095),(202,38388006931717495716503634),(203,9408924951215477039144),(204,139654889046108),(205,5172559200886179811323421951950993),(207,3800452665382795550758),(208,1144053407936053374),(209,14294777880),(211,2039832),(213,463922444504735769),(217,9335137989763709706293),(218,16711950420),(219,37782510923160765480796201),(221,9408924968811891384480),(222,15100477464),(226,828753601908244520),(227,123155503390753),(232,14430150680),(235,20770911632096332070896339322220642329),(238,38386973832974677137629204),(239,68727664771117),(244,4095438417333848432646),(248,53882311630898),(254,1085498365973160112),(262,8301904132363334688808),(266,139096341798996),(267,8892371076208741384232),(268,9408924972110023557313),(269,11611185204),(270,983142),(271,1017921276784058409),(273,88859885128365020432351272),(277,88859885123836129285840932),(278,56221839806623085169639464),(279,127005338427432),(280,127004801294376),(281,27203708975707365537128454),(282,139104932757705),(283,1080981572541808761),(284,864792843481686057),(286,255031667983396377978766172164),(293,76472860120800716390563846),(294,1135023660840181825),(295,67625669918740),(297,14295441528),(298,20771479601469491165173599361822801938),(300,828759099600830504),(301,792724804889280552),(303,14362312825),(304,828759099466383400),(311,702630267856863297),(317,347120085495420641546443762172014998396953),(318,4685981960860726591535),(322,29319882602901320635891756),(325,53332153114649),(326,37783101264007119654559766),(327,1067454278367510568),(328,508960089911402521),(329,29017651170518961356374044),(334,47832312815641),(340,37480722203630075017469996),(345,15101255704),(346,1085494517682479280),(350,117269936793993214347771920),(354,959370085729984564),(356,2271852729299684337516471925555249),(359,5755942663878540451868),(361,11073388584),(370,106114751782952),(371,132503030849576),(372,8523620417),(374,132503634845841),(375,106114751766568),(376,1085453832127152168),(381,106114751537192),(382,132504104607784),(383,132503030603816),(388,1639371844329504829),(389,12550823988),(390,12013690932),(391,1121506265894813760),(392,30830781591473526803578884),(394,427888698072670233),(395,139103456428220),(403,47833118089224),(404,4295393304),(405,1148544913673674942),(407,846777896962129972),(408,35737684910105),(409,828760198978109492),(410,846774597487591476),(411,846777896022474804),(412,106115287646248),(413,562996686692261913),(414,1139542655241158743),(415,1135012671898640540),(417,139104932667416),(418,1008892088639037473),(419,136902151184424),(420,8707709969686982205492),(422,38388006927186405009727496),(423,1139543212849635529),(424,1116998273120534569),(427,9076883578784056729766),(429,4169450606597618802705),(430,29139474259987),(432,900803494196871191),(433,27203967239142594794635270),(434,16980295801),(439,76473450434699699970179112),(440,139103321833629),(443,508960089374433305),(456,563003285842657312),(465,37478951172067865758367772),(466,3579060206353288601625),(468,136905708019752),(469,103916399468596),(470,139100906020916),(471,14429659232),(473,106115556941876),(474,959370087072301108),(476,508960089374457885),(480,139100905775156),(487,122406432604747098205863942),(489,414377898989232148),(502,3800421132488487018521),(505,2693517391279308349460),(514,14362312789),(527,563003285574320153),(536,572025879065714767),(541,314462462050491363246976794649),(542,9372026984761090752713),(554,1463717709329129476),(562,2039910),(563,69823350931488),(564,328798508603850769),(566,68725651234869),(567,9334953287748799856712),(568,7859182271294428389428),(571,224306412503116),(578,47834460299284),(584,2474706539524364112119894490103829),(585,311997464038493762913328177177),(587,1148550411634614491),(593,563001636575420442),(594,563003285440004116),(601,1819489987679658030),(603,382835107062423557),(604,572019280922140745),(608,123159531028632),(611,562985690770677785),(623,995399427202392084),(628,436900846740611104),(632,572024230469156911),(633,382835107532316694),(637,562979093835259945),(642,14499703821029274386472),(656,14757823148216879308818),(665,4686036001855554265096),(672,328791911534084101),(675,15089828494601804316697),(677,504453191883726920),(678,4169432591650964299855),(680,67625804152854),(682,47833654960145),(683,382843355278901268),(705,6051095056713393905693),(707,572014334193311791),(712,184665178854596613),(718,4686036006804967399511),(719,37782510914153566225899545),(723,1139540463332065373),(724,4464440855001540362265),(725,139103053717710),(726,76473450416678704055296052),(728,4685981958661032509487),(729,62128917176352),(733,131954818097257),(741,31435871780660139847262217),(750,1108012517094465743),(753,121510330744989),(757,136901613223976),(765,68725987041312),(766,436900845800652817),(768,309519165554809374606010613785),(780,124257967702056),(785,9408924968811823866001),(791,1787969185918410761),(793,2109610787862814789968349610188870),(795,562985691106353184),(798,4058752127208035393543),(802,21103725755664602350500046195415957548),(808,3136270787441479450649),(811,18611301549299293467516058235602255888),(819,391853302507347993),(827,238713322386694149),(848,980486898678163469707078221865),(856,1139543211641413806),(859,34155733455311327163785225),(860,8892159402077714448424),(861,6107619353),(872,72544035688027798838632521),(873,171520924371698959144977193805692927156242),(876,119988581060095081298673669),(883,436896997912944672),(884,490925348289355796),(898,563003286044237856),(899,68723436593172),(915,136902151184436),(924,563017029201076269),(937,563000534983155748),(944,1017930623573082164),(954,563003285977096217),(967,25692330236676303277309956),(972,110621398517234025747955790),(973,213856219611140),(974,38387859393793699971702821),(975,218254266122244),(977,213858904293420),(978,222652312633348),(979,224851335888900),(981,468430991934496847),(982,328785314732777492),(983,85772108210197),(985,3837341644433029365768),(987,1459217411391135748),(988,14942277077601376845828),(991,572025878998425653),(996,38388006967746843095334996),(997,3252517),(998,127008023060646),(1000,3350821),(1001,6789185535630768283700),(1004,1017930077441392789),(1005,9113646445497033195572),(1006,216057927548972),(1008,217707194990636),(1010,222105241501740),(1011,224854020571180),(1015,216060075294796),(1016,508942496181952557),(1019,37783101318059662709833774),(1021,174278633439308),(1022,37783433377475084505653256),(1023,103915527053364),(1024,139104396042404),(1026,3252549),(1028,3318085),(1032,98834371735454046510235724),(1033,16711852128),(1035,222657145061452),(1036,26643054691),(1037,217709342736460),(1040,47830433693704),(1042,46733271146501),(1044,3318097),(1051,3318109),(1052,982955827027461095863823540265),(1053,846777894210412596),(1054,8486331026406911295528),(1055,1000271571706995785064201109508),(1056,9334737114967692730421),(1057,18135842856281024290144260),(1059,18135842856281025699545094),(1064,4612122914325856264217),(1066,69824827531286),(1070,69827377619015),(1071,1148550411634614478),(1072,40878264097695863098152565067800059912),(1074,623994324093756122520821670036),(1082,1139511872674177076),(1083,2089320948200522316165638569402393),(1084,8486403077404416065558),(1085,139100905914420),(1087,1035945575461928982),(1099,105562780213273),(1117,309514329740787404001386004512),(1118,4685968447862754230310),(1120,76472675527316921807798417),(1122,69827176570927),(1124,14295441480),(1128,227806659780197648862632189972),(1129,1022420481855488052),(1130,140204578291884),(1131,512534984694273854722420219924),(1133,292763115857379348),(1134,508963937396793361),(1136,97926828689898649003040838),(1153,69827377635407),(1190,463922444504809545),(1192,131956831363177),(1193,69827377741886),(1195,14610330262619317436489),(1196,140200686117036),(1198,53332152991769),(1200,9408924972110693793856),(1201,572013783363952665),(1202,130857387319462),(1203,4685981958661636341798),(1205,139105000104156),(1206,127007888285736),(1208,51682885394454),(1210,1022418281489924148),(1211,14295441504),(1212,69827377725500),(1213,5608368711288796930101),(1215,8486511197329034125408),(1216,572019281593229374),(1218,4169428079254102941764),(1219,33853465129440271045009424),(1224,33854018585810625662386222),(1228,101709120864280),(1229,15101239368),(1230,14647178713120658104329),(1232,37782363340203724858834988),(1233,828752501658509364),(1241,69824827531289),(1243,139104395952316),(1244,139104060145843),(1245,140203907670151),(1246,3320765255823988736044),(1247,1139543212379766977),(1248,846777895552704564),(1250,1139548159443738676),(1251,4132561606655657492524),(1252,1139548159778988084),(1253,117110337478708),(1254,101715093651496),(1258,17114800312),(1261,1135023664799686749),(1263,468430990793498671),(1264,69825498669118),(1265,5152358509833042504122509700571157),(1266,86321663098932),(1268,139103053660317),(1269,382843355748802580),(1270,139652271947848),(1271,139105067212964),(1275,9076883578784056729640),(1277,382835108740366361),(1279,119861063303365),(1280,16980295892),(1281,15168315597),(1283,136901614051380),(1284,136901613223960),(1286,4575283464424686731308),(1288,69823350833184),(1293,139104395690148),(1294,7859141735599247138868),(1295,95668719894569),(1296,3320792278522472734724),(1298,1139543211976663092),(1299,103912238432364),(1300,572010484829143110),(1301,129755525840936),(1304,1062973762578063385),(1305,68725987008541),(1306,4685981958111478079561),(1308,1148555909863891152),(1310,3320765255824928448516),(1313,139102516387892),(1314,69827377856604),(1319,109959283810345),(1321,9408924972110761697320),(1323,508960090381426720),(1326,76776087812551869449257115),(1327,4169292949822187552793),(1329,140204444229684),(1330,562985691106377760),(1332,4169401049959085973529),(1334,16711852104),(1337,436896997510029337),(1338,76473450461706451910631505),(1339,69823350874141),(1341,508960090515644448),(1342,1139532216055480524),(1344,16711753812),(1346,15053052124237509427229),(1349,8523224521153279221800),(1350,130300517498972),(1351,1017903684128817244),(1352,69826371108911),(1354,9371513496330056687701),(1355,869298093920936096),(1359,69825498677313),(1362,68727664648261),(1363,4132561614353581309996),(1367,105011884277870),(1370,414377898519330841),(1372,8301904132362797957277),(1373,69825498578969),(1374,9224480046622017282195),(1375,4169432588350818664516),(1380,9371594577066536345673),(1381,68725651431484),(1386,132506654711848),(1389,69825297104947),(1391,864776896871931929),(1397,116558702321757),(1398,1842001386330562566),(1400,4464440867097980248089),(1401,139103388934184),(1402,238708374114467845),(1405,76774611649632621593542664),(1406,563000534983155732),(1408,584376011005927966967048994868),(1409,33854018585804027250196524),(1410,4058752127208035762198),(1413,563017031214342189),(1419,8301998720048258031644),(1421,9408708775686396182673),(1425,572024230469492830),(1426,572019279445434393),(1427,132506319167540),(1430,391859900382445593),(1431,3837386660635610390535),(1432,106115557081245),(1433,8301904129064263073949),(1435,38387490413869084560539692),(1436,3837386689776091471910),(1437,9335020892328060756020),(1438,4685981958661636407358),(1439,69827377872990),(1440,40878588655868438485289975538365308936),(1442,631424986975536369779006291990),(1443,508963937866588197),(1444,463922444504735766),(1449,132506654711860),(1450,139105000104124),(1451,8855473099851636269140),(1452,69827377684542),(1456,572025879736934494),(1457,9408911461310067622054),(1458,572009384579162156),(1459,7896161336626363678745),(1460,307043285919005528165165137964),(1461,117661972242536),(1463,127008023036070),(1464,572013783632502857),(1467,4058752127208035786790),(1468,436878302859436054),(1470,69827377242135),(1476,139104395731121),(1477,544997682218082321),(1478,1139533859148005463),(1479,69827377872958),(1480,138548934615101),(1487,14647106647829904506884),(1489,222657480679500),(1494,4462657519994195737160312458649670),(1498,4169432588350818648072),(1499,328791911802544145),(1501,31131979875570177766735876),(1502,238718270792998917),(1503,106115355779217),(1504,572025875709927444),(1515,572010485097168925),(1519,46731391868947),(1521,1139534415614607388),(1522,37479061866046405432672284),(1523,468430992672219143),(1529,8523595835),(1530,1787975784061992985),(1531,328785314934104086),(1532,16711950408),(1534,16710893640),(1538,292763115857453076),(1540,69827176046639),(1542,2292184663456304618860934349520912),(1543,33852284393686771224117264),(1544,33853465129440271045066768),(1545,33853243727977340482420752),(1546,68725651152941),(1549,21103786602893413748318751897244205088),(1550,88253983147315782721110020),(1551,2271751207637107473949635981131780),(1556,50583239565331),(1557,436884899660742676),(1559,130857387614409),(1561,990910129817288852),(1563,85772108226613),(1564,3837283095438648746009),(1565,572024229395554336),(1566,572025876515348512),(1568,68723839295520),(1570,468396903785209861),(1571,842263300809064500),(1572,572019281996005441),(1573,314470623664994976676645617668),(1575,69826370846779),(1577,882806693041438772),(1580,103912372674652),(1591,139104395690171),(1593,1824027674583752780),(1595,427876601364160520),(1599,38388006927186405009727526),(1600,4021858611570007154696),(1602,138552692973661),(1607,1148557009375371469),(1609,1139543211641258141),(1610,1819487788119474205),(1611,391853301903335431),(1614,1139533865389334624),(1615,2576175541549215593437579004493896),(1617,508960090381426717),(1618,468430992672694351),(1621,38387453524891683795820582),(1623,508960090515800137),(1624,436900845800595473),(1628,69827377872919),(1629,69827377766429),(1630,14610226678178284904519),(1635,563012081533165641),(1640,463918596079820825),(1643,175654130839355399),(1644,53332153073729),(1645,15839584420),(1646,15839584452),(1652,232759931426677612220204130308),(1654,105561639804953),(1655,4169432575156343218193),(1656,3136275284443231625238),(1658,563003285842878496),(1661,52232909922324),(1662,3837138962656105013255),(1664,563003285104205849),(1665,238708374383042582),(1673,1148555360108077278),(1674,1071983720075550921),(1679,572019281593180185),(1680,1139548158973976733),(1682,563009333156831302),(1683,8322211925),(1686,69825498677273),(1691,139104396001444),(1694,328778717394550801),(1695,139101174472756),(1698,572025879736934462),(1699,69823350931481),(1700,4169401060405856100425),(1702,7379449814194140029060),(1704,139102583955577),(1705,15503753380),(1708,68726724984883),(1709,1135039063399170237),(1711,62871706577752443885592712),(1714,14361501719),(1720,1745097),(1722,1139548160517439581),(1724,1139534413736378525),(1725,3763397025106856566790),(1729,7858857964287333826585),(1731,31435023117832310478807061),(1733,4686036006805034360880),(1736,1787946645929918468),(1740,37783433377475084505653318),(1743,1769943792292634630),(1744,1148557009710989532),(1745,29139004497942),(1746,563017029805056045),(1747,53332622778385),(1748,51682885648409),(1749,436871705521192977),(1750,8523620411),(1753,463922444504735795),(1756,69824827367449),(1759,9335174030109628235960),(1762,2619698892536864374823),(1764,4686036001855420047430),(1766,35738087759892),(1767,572025879535558743),(1768,4169459613796336648237),(1769,136905708019764),(1771,238706724847099912),(1772,563003284903239712),(1775,53332488675353),(1779,508960089911697440),(1782,9335174030110567866552),(1784,436891499951816733),(1785,1139543211171610781),(1786,436896997912944662),(1788,59927746158624),(1792,66497856775238581174181940),(1793,97926828689894800309157892),(1796,9335137995815655211208),(1799,463918595274121235),(1801,4058752127208774099017),(1802,54432000286740),(1805,463918595878494230),(1812,4685981958661636489263),(1818,1139543210366345404),(1821,508963937866604583),(1822,29140346839060),(1823,2693517401725474119684),(1825,68725181423645),(1828,53332622811168),(1829,563017027993190445),(1831,563003285104500765),(1833,37480131907821365780660252),(1834,1819479540909793286),(1839,563017579560869933),(1845,16711614590),(1846,2140029502325107515398),(1847,1148557009912447198),(1848,572019281996005467),(1852,572025878663061551),(1853,3578997135614385790996),(1854,563003286044024861),(1859,1139543211977023664),(1862,18135842874295424141901830),(1863,4169459613796068098093),(1865,47833118089236),(1866,218254736023556),(1868,1787969185918369801),(1870,131404123218092),(1873,69824827506713),(1874,963883583378350217),(1875,1108016365720846471),(1883,1139543211104600252),(1886,9408924972110023606472),(1888,69823350833181),(1891,69823350833177),(1892,8302034749398522790045),(1901,328785314934104084),(1903,68726725238869),(1904,391853304118059033),(1905,3837251556495415607321),(1909,69827377856572),(1910,162179173105668),(1913,4058752127208505663561),(1915,382843355748802585),(1918,68723436593188),(1919,572024229798355023),(1922,68726725025851),(1923,807168341448901064183173947460),(1924,69826370871355),(1925,4464472393944773500953),(1928,3837283095438514528281),(1929,3837206520499544596488),(1930,508942496182009897),(1933,3837161480654375944197),(1934,68726724976693),(1935,2576106208443833637324310746021892),(1944,4612235519711716900941),(1946,53332018798617),(1951,1139543211977023681),(1952,328798508603834385),(1954,9335174014165904195696),(1957,240187571441019951737509085201),(1961,53331616145440),(1964,27203708975718360653381641),(1967,213859374194732),(1969,1062973771504853198),(1975,123314270987379752888311884),(1977,12839492374438441771036),(1979,68725584339004),(1980,2515254027570674695224633979879428),(1982,126457259958377),(1983,123709890871453),(1985,131404458352765),(1987,88255421988844984502124548),(1990,76473265944723366846775390),(1991,468430990793383983),(1995,51682885550105),(1996,563017030140936269),(1997,38386900036986235108270105),(1998,468412297619251205),(1999,563003285574385741),(2004,37783433377478385121165357),(2007,69825297096763),(2008,4501505510174121058354),(2011,117106310848599),(2032,139100905013276),(2034,1139543212849496240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598599 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8461580f504a9 0x2c406e810d14f6 0x1f40f38099029e 0x542058c8f10af6) (w 0x1f40678927027e 0x52c0b640dd8162 0xe3c06e84db027e 0x249c215809900fa)) (q (w 0x2c44998689019e 0x53c0e388f1001a 0x1f6058890d00fa 0x23c400681ab1265) (w 0x243403e80cf124e 0x23bc478857b0162 0x45c0e7860080fb 0x23bc475809900fa))) (q (q (w 0x1f647880ab110e 0x23c204cc3470419 0x239c03ec07d0aee 0x1f414588e68163) (w 0x1f60a088eb022e 0x25641ef82ef1665 0x239466880b081bb 0x69c478811708ca)) (q (w 0x1f4478858111e2 0xd1c06e809880fb 0x76c6b281588133 0xea43918d211142) (w 0x33c47988eb11c6 0x1c8c69040b191e2 0x23cc47188a10752 0x2c647880b101fe)))) (q (q (q (w 0x162a06ec3471cd5 0x33c0a7844d0162 0x23dc6b888f88163 0x1bcc058810d82de) (w 0x23c40da88f100fa 0x33d42e482328163 0x34b464b8df502b2 0x45c475813f039e)) (q (w 0x23c403e86f3021a 0x37447840b18162 0x23c2058c0b111c6 0x45a058c0b1036a) (w 0x41c24240dd9366 0x23d404c88a0821b 0x11342c580dd021a 0x53c37980cf02de))) (q (q (w 0x45c29888f100fa 0x25aa04cc0b111c6 0x3444b540b193de 0x17d464982e701a3) (w 0x26403e81871142 0x239206ec11711d6 0x37606e810d9ae2 0x39bc6d086dd14f9)) (q (w 0x3e5a08acc8f0e6e 0x239421581150bfe 0x23cc06e88f51502 0x3447688e700fa) (w 0x3a206ec11711e2 0x49c31f85c91aca 0x3742bd88e519ea 0x33c47588e703ce))))) (q (q (q (q (w 0x6d447881170132 0x73408b8b2d11e2 0x45c53980998132 0x1bcc47880d301bb) (w 0x26cc47340d380fa 0x23c408b88eb0aee 0x3b8408b40d381a6 0x239a074c09901a6)) (q (w 0x182427488e51ae2 0x34c074811703ce 0x34e47880e917fa 0x8744098cd111cd) (w 0x37608b88f101ba 0x8e406989d5120d 0x1f437980dd02de 0x3a60a7809911e2))) (q (q (w 0x34c08ac9d513d9 0x1bcc06e816f0472 0x53c04c88f100fa 0x33c500817680fb) (w 0x2fe403e80e9029e 0x19ca03ec8f101ba 0x1c946f64099854a 0x15fc44340cf8e8a)) (q (w 0x2ac03e888681a7 0xfc701407d91e2 0x37613b8e8e8157 0x3a6363860d0f05) (w 0x218208bcd1f11dd 0x23d2093ccb10bfe 0x17422f4141822e 0x4e47ac4149885e)))) (q (q (q (w 0x76c5bc8bd702be 0x3a646c8414b81fe 0xb2c08180f50fc2 0x28440c087f106fe) (w 0x1f220a8c3d508ce 0x5044754155862a 0xf406a4141910e 0x5be07f8e7a82db)) (q (w 0x1d3c5de8e950d41 0x1e1c56d8bf30d8e 0x5de0d681af0f12 0x3fc3d6418199e2) (w 0x4f436380d4830f 0x912050ccb90142 0xc6c40487a50156 0x1a64236876f0fca))) (q (q (w 0x3c4c27840ab80fa 0xc41b240d5858e 0x4ea0d3c8f300fa 0x3fc5bc815f00ce) (w 0x69e0d381408277 0xc40d38d650519 0xe920d3c07d0282 0xc44958dd90dce)) (q (w 0x73c03e89450282 0xc40d3892b1082 0x23a20d3c07d0282 0x2fa0d5c07d0062) (w 0x10ac2a6813b00a6 0x1f452b84e10d1a 0x50400585310356 0x2fe0e7807d034e)))))) (q (q (q (q (q (w 0x2fc49580771289 0x1f40a080310016 0x206c36c87a6817f 0xa342d9813908ee) (w 0x52452b85b91bb2 0x73c03e868d09c2 0x10ac4ae413b9256 0x50401880bf0276)) (q (w 0x2fe475807d034e 0x4ee21284d31e15 0x352205fc0bf110d 0x5451041418b72) (w 0xc420a4c45f002b 0x5640ae80f500ba 0x1d0447641a78a82 0x69c0b6815e836b))) (q (q (w 0x2fa0b6c4d308ae 0x2d1c19241a78ac2 0x16c43f040fb81f6 0x3ee08380fb012e) (w 0x187c30b83631e0d 0x3a543d3881501f6 0x1a4c0ac88f517be 0x41c0af806700ba)) (q (w 0x136c07740fb80fa 0x17403380fb09a6 0x69c473810702be 0x280c2ee847e81df) (w 0x228207dc65301d6 0x19342da85ef11a2 0x1ad423f84a70c4a 0x194c07d8a3101d6)))) (q (q (q (w 0x704473810711da 0x3bc05f88f3036a 0x23d2075c8e9034e 0x41c6788edb02ee) (w 0x23a405f856111ce 0x1f82075c0eb01df 0x1c1c0af81590c5e 0x6e62b088e881f7)) (q (w 0x6e4462816901f5 0x3ac3a48b0b017e 0x362c0eb40fb91ea 0x1c1c28287eb05be) (w 0x1d245858693020e 0x72c46288e700fa 0x1d2405f80fb0372 0x23d407d81cd01d6))) (q (q (w 0x1584050892481f7 0x1a4c76d815d020e 0x7c2050c07100fa 0xfc2eb82450632) (w 0x20643cf88371c06 0x1a4c3f087e5100a 0xfe07a807100fa 0x2fcc1eb81a906cd)) (q (w 0x6a63a48387060a 0x1ff4585803f0155 0x3d403e869300e2 0x15040ad81a9007f) (w 0x354055c18102ee 0x2fc3188749030e 0x5de038807d0d26 0x1f846bd8f1b1d29))))) (q (q (q (q (w 0x3a544ab4181827a 0x16a452f82071c76 0x6942518181058e 0x331c08e8707035e) (w 0x5dc4928afb020e 0x1a4c05f80a1034e 0x3ec038807d01d6 0x2bc40b68f108143)) (q (w 0x80c34d86610812 0xfc3298efd1e3a 0x1a4c33b8edb020e 0x354055892900fa) (w 0x2844988749030e 0x2fc31880fb00e2 0xfe075807d0d26 0x4f403383cf107d))) (q (q (w 0x3fc6d1815f0272 0x17403388428143 0x1e7419240ab82be 0x57a075c07d1c7a) (w 0x1d3c3378457025a 0x38a446284db0e2a 0x3ee360807d0d26 0x239c01681070155)) (q (w 0x54436085610142 0x5a407540a181f6 0x1a4c05080dd0ac2 0x2fc47486c100fa) (w 0x371433840a1807e 0x10bc70140ab8cde 0x2aa08ec7a501f7 0xb418f871d060a)))) (q (q (q (w 0x205c3fc83a08157 0x136c38c874f063e 0x99c71488c509a6 0x1f436086930156) (w 0x37606e80ea8273 0x1b0403e86930272 0x41c2b088e681d7 0x70c47480eb0273)) (q (w 0xfc05f80a1039a 0x5546a240a191ea 0x23d403e869316c2 0xfc05f86310142) (w 0x28636080dc807f 0xfe0d580ef007d 0x1f4226806311e9 0x3ae38d85ca81bb))) (q (q (w 0x117206ec0dd007d 0x3be510881b173e 0x1f434980050ffa 0x136c34e80b882a3) (w 0x140a880ef0e9a 0x1f409d80710d26 0x172c0a840b98d76 0x386c2a8861b0e36)) (q (w 0x10ac349813f1f2e 0x1154701415180fa 0x3747db800a82ab 0x386a005c07d007e) (w 0x3ae09f832701d6 0x20820b6cc37007d 0x357a0bbc86d00da 0x38c09880550c8e))))))) (q (q (q (q (q (q (w 0xbec09f80e702b6 0x5b40fb88ed02ee 0xfc06e8549017e 0x38e66d88ec80ab) (w 0x5ac192869b0406 0xc7a098c8e3071e 0x154098416b9ab2 0x155443640558016)) (q (w 0x62c0268b628263 0xcac55c822f0dca 0xbec47688a101ce 0xd42a4844d0262) (w 0x37405f805501fe 0x208201ac00b007e 0x1e0405c404d80e2 0xd402680f50206))) (q (q (w 0xd606e803f0016 0x542026c15302a9 0x383c35d813f0a82 0x23bc01a800b007e) (w 0x103410385568017 0x57c5be815a806b 0x1562c3817c807f 0x2cdc4de89df171d)) (q (w 0x10c45b88dc91782 0x1f4383842b0d1a 0x40c4ce80ee8173 0x2dc46e480b91036) (w 0x383c215868d0862 0x2c44340b980fa 0x79427181268017 0x246c0248918817f)))) (q (q (q (w 0x7940af40dd80fa 0x29d469640e780da 0x21b403482ff1576 0x32447440e781ce) (w 0x250401889288193 0x39e07388ea81df 0x3fc7f08df31141 0x292073c8ed01ce)) (q (w 0xcc445086530bea 0x2c476874101ce 0x24e2052c8e911e6 0x42c49740e78216) (w 0x29406e80e70092 0x2c476807d089a 0x376704836e814b 0x2940dc88f3089a))) (q (q (w 0x3af2052c00b11da 0xc43ab8d130326 0x16c49740e791ea 0x113407389391296) (w 0xc4497405b80fa 0x6e406e40e79296 0x1f4077805b01ce 0x25ec00580a5089a)) (q (w 0x108c5b7405b80fa 0x10241228af10442 0x1aa44008cdd0406 0x2c052c0710d32) (w 0x23a4052807c81bb 0x49e02d800b11da 0x4c603e80111245 0x12a426c81451a59))))) (q (q (q (q (w 0x27fc5788f110b2a 0x178c094821f0812 0x24fc00581750ca6 0x4c4298816f1166) (w 0x1a64093892f1272 0x4a6226807d00b6 0x202098c561125d 0x6bc3fa809715b6)) (q (w 0xd40e18e95035a 0x33c4038810702be 0x41c0af81cd1246 0x4a403881311246) (w 0x3ba01ac05b024e 0x16c01a80e701ba 0x312a01ac8e900fa 0x25ec01a405b8a82))) (q (q (w 0xa9c4c8403580fa 0x2cfc4a985b91206 0x18446968abb1f32 0x23ac37980818e92) (w 0x239a04bc0350016 0x3e0c0c240118022 0x142409940dd8e22 0x41c72188a101ba)) (q (w 0x37617e856111ce 0x23b406e87bf11c5 0x25c01a800b11d2 0x23a409c803e81bb) (w 0x3740388097006a 0x4fc30e805a812f 0x16e00586f3012e 0x25e483803111f5)))) (q (q (q (w 0x1f2036c06d017d 0x37602d80bf8192 0x3be49987751bbd 0x182c0e780cb02b9) (w 0x3ba065c13f12ba 0x120467440ef92c2 0x18a42a9847f084a 0x125c52981090bfe)) (q (w 0x23d406580ef11da 0x1bcc35d813f0a82 0x37402d80350016 0x3d41e88c1e8213) (w 0x1741f883f70c6e 0x734749854108d2 0x4241c7813f064e 0x37401a800b0de6))) (q (q (w 0x3e5c2408cbc8213 0x6ec2ff847f0286 0x21e42f486230152 0x2504499891d115a) (w 0x2a609f86bb089a 0x6ec23f809b0081 0x228c44b85e90a12 0x86403e80230382)) (q (w 0x2a447a80ef092e 0x5740ad81c101e2 0xa7409f80cb0a82 0x16c01a87650016) (w 0x14038844d0a92 0x37403e81090d32 0xd606e81091dc2 0x12fc2d580d10de1)))))) (q (q (q (q (q (w 0x1994354870b0e26 0x2c01a82fd0f02 0x1f40248b668083 0x16c02088f280b7) (w 0x3d4c0a54041889a 0x26e0e786111c92 0x1d3c3c186bf1fc9 0x21bc17f809b1ca6)) (q (w 0x16c2988041120a 0x2aec7a98cb1099e 0x11340e786111a5a 0x2282020c8eb0016) (w 0x16d42f7807511ae 0x158447381070366 0x10447488f30016 0x24a020c07d0192))) (q (q (w 0x73c30885fb1bb2 0x1c1c02dc7491dfe 0x26e02080351782 0x13646ec8aa51b0d) (w 0x11b42dc80428153 0x206c510809e81a3 0x3bfc6d285b9025a 0x2a407a8103020e)) (q (w 0x16c03e868d0e92 0x1d240548eff01a2 0x10404d807d0d1a 0x16e00586f3006a) (w 0x1f843d287cb015d 0x1745e087070fca 0x2e3a04dc03f00ce 0x26e04d86cf07b2)))) (q (q (q (w 0x26a02dc05b11d5 0xd402d88e90272 0x3b1a020c0bf0082 0x1f434681cd00aa) (w 0x3ea02ac0350082 0x1f8440487a51d32 0x26e404811c80b7 0x16e346805b0fc9)) (q (w 0x16c2c383d907e9 0x351c1bf807d0d1a 0x3d40818107039a 0x27c1c58d46813f) (w 0x2fc01a804100aa 0x1565c689388083 0x27e03e8fb711cd 0x1e6c404805d1c05))) (q (q (w 0x7a202ec7c70f9e 0x384c3398e1b0076 0x82c190871d0e3e 0xee03e842b0d1a) (w 0x1f43468005013d 0x384c0f48672813f 0xc9419083990e3a 0x4033845d003a)) (q (w 0x1f4383842b0d1a 0xe64374816a803b 0x1c1c00e805d0076 0x383c34680050856) (w 0x1b4a00ec09f00fa 0x1c6c28e84b50132 0x1a345a48e1b160a 0xee03e8e0f0856))))) (q (q (q (q (w 0x258c00e8103009a 0x1a34002842b0de6 0xd4005804100fa 0x10671e8be4803b) (w 0x1361028e3d1dc5 0x1765f281af1f5d 0x211c0ad8edb0f5a 0x1c40b1804d085e)) (q (w 0x3b6c0e6807d0d1a 0xc7c38e8be680cf 0x1ee409b4099908e 0x20242d480731f3a) (w 0xe1464a818d181e 0x13404c8edb176e 0x120c346807102b6 0x17403e8af11e16))) (q (q (w 0x1340b180991db6 0x19c346807102b6 0x3dcc614405d80fa 0x3e743cf8e0309de) (w 0x2024414883700e6 0x373425983eb0fc2 0x120c02e83311e82 0x3b6c0338f0b15e2)) (q (w 0x1340b1809901fa 0x1f4346807102b6 0x1bcc0648071007e 0x7401a800b00fa) (w 0x58c6d6805a809b 0x17603e868d00e2 0x1c82033cbbb02ad 0x19b433587830a42)))) (q (q (q (w 0x1c3f582e3048e 0xc14083842f1b3e 0x3d40b180670ea2 0x1f434680710206) (w 0x40c083805c80cf 0x14847d8405d81ea 0x1c1eb8bf3189e 0x1e3a88305085e)) (q (w 0x4f45f98aed0311 0x1c7858af10906 0x40c083815d00b6 0x1a34038816301ea) (w 0x26c3f2400780fa 0x41c038807d0d1a 0x2bc202dc0f50206 0x185c30f8f0b130e))) (q (q (w 0x1c0e58bf300ce 0x58c02d86f300ba 0x1e03e868d00e2 0x1e143c181b118ed) (w 0x202c38c8e030cda 0x91413b8aed063a 0x1c1028ee3165e 0x1a340388103020e)) (q (w 0xdfc6a3400780fa 0x8141668ee280bb 0x58c003805d00b6 0x1e038807d0d1a) (w 0x249404b89e301cd 0x41c03e88e90062 0x158449d805900bb 0x41c4748031124a)))))))) (q (q (q (q (q (q (q (w 0x91a02cc07d000e 0x1a3402d8bbb0586 0x3d4081807100fa 0x16c1bf8e3e80b7) (w 0xc7202cc10300b2 0xb3413b805d1ab2 0x1641028c811dc6 0x1a34005804d000e)) (q (w 0x74038807d006a 0x239c76482ce800f 0x151c02a8dd70382 0x182423b80b91822) (w 0x1403886f316e2 0x120c43b85ff099e 0x1a3478587ab07da 0xea026c07d0856))) (q (q (w 0x1c379804d027e 0x221c0058035003a 0x3d8c2f086b0800f 0x5d432986a913ee) (w 0x18ca005c9bf0e82 0x2d2470d8acb00a6 0x1f434680050856 0xd63198db2803b)) (q (w 0x142158afd063e 0x1d4a01dc07d0d1a 0x10ac00c8e8d006a 0x36403e868d000a) (w 0x116a026c01d0076 0x14e26c85c9017a 0x1563a487391451 0x1f434c80ad08d9)))) (q (q (q (w 0x21745be855280b3 0x373c02c88bb1606 0x1a640028e790c12 0x394195405b80fa) (w 0x1643f2405d9d7a 0x1f434c80051cf2 0x1bc0b189bc80b3 0x1a646e486570086)) (q (w 0x372440b805900fa 0x1a640028b710862 0x3dba021c42b00fa 0x144e388e11a4a) (w 0x1f9c405842b00fa 0x16426c8f9e80b3 0x2ce202cc07d0d32 0x17343198019044e))) (q (q (w 0x1c1c2368efd0b92 0x10ac03e8699000a 0x154037865680cf 0x10c46e48043069a) (w 0x1f434c800516e2 0x30bc47440058856 0x3642021c8e511da 0xb7c06180c115ea)) (q (w 0x1f8450686fb0dfa 0x2a42037c7dd0fd6 0xe1418f40738c22 0x31cc5424097860a) (w 0xddc04b87e70fca 0x57a04cc0ff03b6 0xc7a04dc1590066 0x205c38c87f90742))))) (q (q (q (q (w 0x99c4c084f113c2 0x24ac0188946813f 0x24442b1891e8153 0x34b40398284815b) (w 0x239c253827106a6 0x10f4579822f0d7e 0x158c32987cd185e 0x1f4379803111ca)) (q (w 0x2c48a40af91e6 0x42c47c40b991ee 0x1c6403c400b8016 0x1afc3c1878900e6) (w 0x27a418b8d150c22 0xbf44508fe1056a 0x158c005407991de 0x23bc05c88f311de))) (q (q (w 0xba44768007015e 0x2be2b488ea8017 0x42c47340b991ca 0x1c00580b8817b) (w 0x2e474807d0192 0x2c05cc54904bd 0x1c472400b80fa 0x27ac2048d528183)) (q (w 0xe5c192820311ce 0x239c35b80788187 0x73c724815f11c6 0x2bc47680c30c22) (w 0x2014419407982d2 0x12242078cfb0bb2 0xf4c4f586bf0f06 0x239c02187190412)))) (q (q (q (w 0x236c18f832503ce 0x5a41c585490662 0x2c060856300f2 0x1f42a480c9000e) (w 0x80c6a9400b91e6 0x2c12f40438812 0x2da4380400b80fa 0x2f5c16386c904fa)) (q (w 0x1a540ed80990772 0x10c29e407980fa 0x1f82021c107156a 0x2fd460984ad00e6) (w 0x73c6d68abb0522 0x36ac02185c30b6e 0x10e00388e7020e 0x16dc1d080e90ff5))) (q (q (w 0x158c02180ae80e7 0x10e47680c10016 0x10ea061c5691235 0x10c06440d1839a) (w 0x3bb2021c54900fa 0x9241158cfd00ca 0x98c03e82d10d2a 0x2f447740dd840a)) (q (w 0x8141ae856301ba 0x10c00588ed0182 0x3014068400b91e6 0x122403940298052) (w 0x155c1928719060a 0x10e0838321156a 0x2e03e800b04bd 0x38a42c38b6904f9)))))) (q (q (q (q (q (w 0xee45eb80a10132 0x1f434380ff03b6 0x2662b188e480e7 0x2aa05ec0070219) (w 0x1b0403e86870142 0x277c01b84348157 0x137426a809f1022 0x1a1c05080ab1c52)) (q (w 0x394a04fc07300fa 0x184455d85b31ce2 0x41c060c1cf1a5a 0x2c0038073013e) (w 0x48c1be8d7480e7 0x28c43958107063e 0x1df41be8824813f 0x12242da85b7147a))) (q (q (w 0x1c7c77f853b0a72 0x28c4395809f0e32 0x37608388ef0d52 0x48c518837d0b4d) (w 0xcc3c786a9063e 0x73c279815f096e 0x1cc47788e7020e 0x1f406480bd000e)) (q (w 0x1e2039c07d0172 0x30403cc0ff031e 0xc7a05cc00b00e6 0x57c38e8241025e) (w 0x1f43478c1b1bce 0x30610381070d82 0xb1c71484dd025d 0xb6360868f005a)))) (q (q (q (w 0xf4c38c86351645 0x81c060802d063e 0x2e408380a10086 0x152403e868f00f2) (w 0xb6003800b00e6 0x2f401680dd11cd 0x152406480070016 0xba403e825f00fa)) (q (w 0xb603e85490192 0x10e4858d271211 0x682039c25f00f9 0xb403940798046) (w 0x1e3c00b89fa805b 0x2f7c3d287cf020e 0x41c0af809b096e 0x1bc2418c0c802f))) (q (q (w 0x1be08386c10142 0x1c543a78ca50551 0x161c4628e2904fa 0x1be08380a100de) (w 0x26447381c3002d 0x2d5426f896a80e7 0x23bc3548a310e56 0x1f408386870143)) (q (w 0x28608380a08173 0x99c462806f049d 0x2e408380a10156 0x239c03980170396) (w 0xc10a40178132 0x5c037cc9d11d2 0x32ac33a401780fa 0x16fc2e88b37147a))))) (q (q (q (q (w 0x1ce0708c290a76 0x1c6c3f286cf0ce1 0x8f403980a70f4a 0x340c0af809b0cee) (w 0x1a3c0838097031e 0x26447381c300fa 0x1ce03e801700de 0x58c12483050081)) (q (w 0x1941038bbd104a 0x10603e81070d1e 0xf4c77b88090f6d 0x1960838be50fca) (w 0x1a3c597878f13f5 0x22f204bc07d020e 0x1a3c367822507b2 0x23bc354809e8137))) (q (q (w 0x1d441eb87850d82 0x25c1028065060a 0x239c03980410136 0x5c03e806f0132) (w 0x1f403785490192 0x3b1c4b382e0802f 0x7340af806107aa 0x1f743f580011cda)) (q (w 0x335c33940419b9a 0xc1c3d2803717ce 0x1f1c0208c1d0e3a 0x1066e687e50f46) (w 0x1060208e3d1d8d 0x5e44864061802e 0x187c1c5864480cb 0x26dc48f8b571892)))) (q (q (q (w 0x15841ea8d4706fa 0x1994030806517c6 0xb400b854914ee 0x3b1a030c0070016) (w 0x41c02040658b0e 0xb400b806500c2 0x2462030c00b000e 0x1f464e890b0aea)) (q (w 0x102037c0171b72 0x184037810700ca 0x1c005802d002e 0xb419880168083) (w 0x246a030c00b000e 0xb9c1b8406592fe 0x2424453806f9d0e 0x19405680610ac2))) (q (q (w 0x1a1c003802d0cca 0x1944005807d0082 0x2c003802d002e 0x10c0378b1680c3) (w 0x23a403b80f3067a 0x1043438061193a 0x2c016801700fa 0x158c0614041800e)) (q (w 0x41c014404391ca 0x242a00bc0170086 0x5c12f402988de 0x2c016804100fa) (w 0x158c492400b800e 0xa200bc031122e 0x5c03c8c9d0aea 0x15a449d401780fa))))))) (q (q (q (q (q (q (w 0x14c401181a1122e 0x1c016800b002e 0x26f2005c8f300fa 0x231458580b70bf6) (w 0x2040e78dad0b66 0x22a200bc00b0e92 0x322014c8b50062 0x249200bc07d002e)) (q (w 0x1c20f402d8046 0x2bb200bc0170016 0x11dc6098bc100ae 0x17245b08093021e) (w 0x184455d8dad0bf6 0x1d2477f81cf1a5a 0x324003800b002e 0x1eac320401780fa))) (q (q (w 0x25c400940418c0e 0x10e72f8da48027 0x1c005841f002d 0x5c08088ea802f) (w 0xbf43884057800e 0x23ac2ba819080c3 0x1e94219879900c6 0x1f9c3f2885d10b2)) (q (w 0xf647cb801301f2 0x187438f851f07ae 0x15243a48ea316b2 0xb2009c07d027e) (w 0x2394001807d0aea 0x15c009807d11d6 0xe00b800b000e 0x1e5c78f9b167d)))) (q (q (q (w 0x15e4001c003110d 0x4e51c8d128017 0x4a00bc56d0005 0x23a2009c4f50c52) (w 0x23ba00bc8eb002e 0x2c475402d80c6 0xb6016807c80af 0x1f2009c01310bd)) (q (w 0x5c2a480570322 0x5c17480be802f 0x239401588ee80c7 0x1f400b825f071e) (w 0x2af2015c0630a92 0x3c13888d50a4e 0xac4dd89f715aa 0x194c4b688f50e7a))) (q (q (w 0xaf2015c01705d2 0xfc47a5829b1ebe 0x392453283910c6e 0x7543058cd91882) (w 0xc2be802a80c7 0xc7400c831e8057 0x238a00cc003029e 0x2c6c43640658056)) (q (w 0xc0f788e51b4e 0x266447a80170c16 0x194001814f0056 0x21b4044817a80df) (w 0xf7c472860b1b4e 0x5c0a7802b1332 0x1bc59888f50006 0x86447a406f80ca))))) (q (q (q (q (w 0x328c47740738a92 0x1cc00b85cd11ca 0x15f4032806f1142 0x1f403b88f30006) (w 0x244037c07d0192 0x53c0158999002e 0x19400181ef05fa 0x4d40fe8ea480e7)) (q (w 0x2cc410b86db045e 0x26642a488a100e6 0xbf4001814f0056 0x32ec037802d00ca) (w 0xc2be801700de 0x23a403e807711e6 0x122015c0030ace 0x8c47a402d8ae2))) (q (q (w 0x239a032c07d0056 0x5c037ca01018e 0xac01680650056 0xae001807d002e) (w 0xac00b805f121d 0x1ec088402d871e 0x36400080331c06 0x6401a80428003)) (q (w 0x14c01d8001009a 0xc0a7842b003a 0x10408c82c88003 0x3104724870514ca) (w 0x430581d519b2 0x6023838f0a62 0x1f4000868700c5 0x15c471802d071e)))) (q (q (q (w 0xc2be807d04be 0x65c51988a08003 0x2f9c73640198006 0x1c542a88f8f0ce6) (w 0x366478e8703182a 0x2afc0a4848b0b92 0x23bc0a084e10a9a 0xac476842b0032)) (q (w 0x3df447a88e512ee 0x403e85310056 0x603e825f0006 0x200cca3311d5) (w 0x647480030afa 0x88c3ea8b710fdd 0x2cfc21586cd1b92 0x18244768f7d11ca))) (q (q (w 0x400b802b00fa 0x15f403e807711e6 0x23d2000c8e90006 0x1f40158001004e) (w 0x7601588ec802f 0x239c5b585170329 0x403e8609003a 0x403e8191002e)) (q (w 0x6474807d04be 0xa00bc2e90191 0x9e000801d8ae2 0xc01385670091) (w 0xc1d7807d0002 0x4403e40018002 0x15b44758567003a 0x400e8a4f0006)))))) (q (q (q (q (q (w 0x1f412f801180fa 0x6dc4648002803b 0x4447488e3071e 0xc4bb801d0002) (w 0x36942dc80b4804f 0x1402d805518fe 0x232473c87490002 0xc47586091f32)) (q (w 0x743a4801111d2 0x162002c0030af2 0xa94033871f09f6 0x3bcc43f894d033e) (w 0x23a400e8001029e 0x86447688c911d6 0x15f400288f50022 0x182c47780270006))) (q (q (w 0x15e400888eb11d2 0x20e440d40058006 0x17245d6842b084a 0x13840a08caf0b6a) (w 0x182c00280011192 0x64450812111d6 0xc00888e9003a 0x1f40088b6b0016)) (q (w 0x1434c88c8800b 0x6001807d0002 0x8c47a801100de 0x440c8807d0002) (w 0x23ca000c07d0002 0xe12985671aa2 0x151419a4005910e 0x9c2005c0010efa)))) (q (q (q (w 0x1a4475401185ca 0x1cc40058d3f0192 0x1aa469b8a2b0e56 0x416980770ac2) (w 0x662b088ea8017 0x3242b08d1f11d5 0x158c00588e511de 0x97c00288f300ee)) (q (w 0x3e343368c448017 0x40c183c10226 0x228c2c88f1e803b 0x30cc2048af1003a) (w 0x16d407880d9027a 0x18446968edb17ee 0x23fc34c8531039e 0x21b200ec0a50d52))) (q (q (w 0x9c4370870f09ee 0x16ac0368b010436 0x26e43bf87230e56 0x2e2469f8c6f16aa) (w 0x9e00086a90a46 0x1401382e90039 0x23cc04c800b0d32 0x3de200ec03111ea)) (q (w 0x29ec52b803d095e 0x16446f88edb17ee 0x102459d802903b6 0x45c0548a69176a) (w 0x1c44798077003a 0x2c04c8699000a 0x23c412f80190002 0x2c200cc5650017))))) (q (q (q (q (w 0x33a00ec00105a6 0x2392013c0010bd6 0x34013857b02ce 0x2c2bb801911d2) (w 0xeb4637402791e6 0xbb438940298002 0x17f4320886d099e 0x239401488eb0c12)) (q (w 0x290c39388e3068a 0x15dc3548d71019e 0x29cc368402b8002 0xc013802b14da) (w 0x644748005001a 0xe479800b0aee 0x29cc00085eb1cd5 0x23a4002800314da))) (q (q (w 0x1d12001c00b0032 0xc47540058bd6 0x12001c00b0aee 0x2c9c1e440058002) (w 0x1972005c00105e2 0x12c32f401991a6 0xb4c001876519b6 0x46c19940278002)) (q (w 0xce4238402b861a 0x9c432402d8002 0xc3b2865319b6 0xc6000812b05a6) (w 0x8b40a6833910dd 0x9b4144823104b6 0x102435e876119de 0x9c30c849d058a)))) (q (q (q (w 0xc3b2865319b6 0xce00086f305a6 0x2a9a015c0010055 0x2f5c52281df090e) (w 0x1d2461d85cd1a02 0x17a40cd8402806b 0x3140ff812b0766 0x2a943d9403b8002)) (q (w 0x1060b8803d8526 0x2a9c2438aa51e21 0x1a643a48a4503be 0x1a742ea8a448087) (w 0x9ec1858bbe808f 0x4062403b8076 0x261402980148093 0x15340a0842b08be))) (q (q (w 0x23bc2dd88ed09c2 0xc2c1be800b004e 0x287419b897511d6 0x49400489cd0af2) (w 0xb4c00187650a62 0x68c4438001089a 0x13a004c1d111d2 0x2419488eb03aa)) (q (w 0x15e400080030346 0xb40344009910e 0x406482d311d6 0x76c52b80348017) (w 0x239400588a10b9a 0xc06488e90ac6 0x2392005c8eb0012 0x240058d710196))))))))) (q (q (q (q (q (q (q (w 0x158c474400b91d6 0x6c3368af0802b 0x1a6465c802f188a 0x10a00dcbf71db6) (w 0x1c4299817f0c06 0x1e62013c0010d32 0x205c308801b10ae 0x1c429987491bb2)) (q (w 0x239401385b90d32 0x6e00180c9002a 0x102400d86391e21 0x23a401385b51866) (w 0x239434c80030192 0x347c000812b002a 0x2c064801511ca 0x9a00dc00911d6))) (q (q (w 0x22842e68d0109c2 0x32400a88e50036 0x2c47580090006 0x2c0658d828017) (w 0x271a005c00911d6 0x25e477585d51bf2 0x6e40054015987a 0xdf44b283348037)) (q (w 0x9c4775822f0db6 0x23b40718ad50d36 0xb4c0958c470006 0xb467640278002) (w 0x23b2017c00105a6 0x239447780130926 0xb4c01688e30aea 0x21b201ac00111ea)))) (q (q (q (w 0xc434d81f506b6 0x1bcc07588ed01c6 0x2394471802f006a 0xb4c2f48575005a) (w 0x302400a402d8002 0x1d9426381d91722 0x3a00ac7491142 0x98412c89cb008a)) (q (w 0xce4017c2fd0056 0xc379801511c6 0x37a00ac00105a6 0xb2c61e89790b82) (w 0x1d9426381d91722 0x2dda018c8a1008e 0x205c4ef863d1caa 0x2dc42158d450d82))) (q (q (w 0x11c018803311da 0x14c400a88ef0972 0x23b200ac8a10006 0x5447a801301d6) (w 0x18c42ba88e5005a 0x9644e58d4c8063 0xce417e804904c2 0xb4c0a7803111c6)) (q (w 0x2394016801511ea 0xc600086310aea 0x1c5c2ea8ba31b51 0x3c143b687730fca) (w 0xb2c07580e30d36 0x1d942638b9105aa 0x34f443640339142 0x238c19c8049027e))))) (q (q (q (q (w 0x23d401888ef0066 0x18c401688a1002a 0x15d4472800305a6 0xbf454540158002) (w 0xb14471800f0672 0x3bac013837d1722 0x25b4009869b11ea 0x1a342dd8f7d01c6)) (q (w 0x6c2ba88e5002a 0x24001876505a6 0x10a009c0010016 0x563a48071007a) (w 0x15d4013cee111c9 0x9435d8014805b 0x60c00186310a62 0x15d447285e90256))) (q (q (w 0x2d1200ac0010de6 0x3594394872f0856 0x23d402e827b11da 0xb447181f7002a) (w 0x15d4472812b0a92 0x3b8400940158002 0x15d4472801b0012 0x1aec02040258016)) (q (w 0x1d2406a802516b2 0x1c40c186310a62 0x4c00a88ef0276 0x24005857511ca) (w 0xb600080030036 0x23d4012803b11c5 0x237443681f5005a 0x15d4472801511de)))) (q (q (q (w 0x24009800b0256 0x266a00ac0010036 0x2c00a88a10cce 0x2600d80090026) (w 0x4c00486990219 0x4169802e8013 0x2600488f08017 0x22009c0010651)) (q (w 0x356c32e40158aca 0x1d9462989750832 0x23a200dc0010006 0x34c0044015802a) (w 0xeac173822c804b 0x393a016c0010ffe 0xcfc0b982ff1592 0x45449d802d116a))) (q (q (w 0x34001876513aa 0x3c1f28577076a 0x17ac4e582d30056 0x2282017c0010012) (w 0x18244778e7d005a 0x3404450402d946a 0x6c477812b09c2 0x2394475802d005e)) (q (w 0x15dc007802511da 0x15ec01583b51396 0x5400182d30bd6 0xe0008009001a) (w 0xc00a8d71004d 0x29cc1874003804a 0x1c9c3798d710016 0xca400a800911c6)))))) (q (q (q (q (q (w 0xea2005c0010006 0x28d447a873714d2 0x23bc6b888e50856 0x3447680150016) (w 0x2400188e30652 0xe00488130002 0x2600089cd110d 0x2e00780851079)) (q (w 0x23c200ac5831169 0x6e0008329002e 0x234c01086b910f5 0x268c4008d370016) (w 0x9ba005c00105a6 0x5449240218c12 0x2c47989db0042 0x8c169800905e2))) (q (q (w 0x26000801b0006 0x1d2434c854b193d 0xd945b58c850a2e 0x152400188e704be) (w 0x8c00488f50de6 0x239a004c01b0006 0x712005c0031a4e 0x2344a887d3045e)) (q (w 0x2c11b8b6b0042 0x273416985490006 0x1444a0400b8002 0x251c54a88f301b6) (w 0x15240058079124a 0x2e00080030046 0x2c47380a311dd 0x221c001801b0012)))) (q (q (q (w 0xa1c14780188013 0x2e00082d304c2 0x4194800911e1 0x23d405981dc8013) (w 0x2400b802311ce 0x20ec00740158006 0x5e00083b31382 0x239c01180c711e9)) (q (w 0x3cd447240198006 0x238c00c8d3f1c6a 0x54001800911ce 0x2c00840198002) (w 0xcbc03f830b04c2 0xce416983b30072 0x2bac32140118002 0x21b40f284e70022))) (q (q (w 0x23bc16983390116 0x64004814f0982 0xc00a88e30c62 0x6447782910002) (w 0x26004800311ce 0x460008a8d0691 0x98400b807f0fb1 0xbf419c833711a6)) (q (w 0x416980030766 0x1dac184876e802b 0x2600488f0802f 0x3d1200cc34311e5) (w 0xc47980191412 0x239a00cc0010012 0x2a7c47a401b8006 0x281c4ea83290043))))) (q (q (q (q (w 0x2400c801b0b8a 0x23ca00cc8870002 0x6e0048003046a 0x9600083ab0199) (w 0x17ac3d78adf1db5 0x3adc6df83c11a7e 0x6c47388e511e6 0x2400c814f0006)) (q (w 0x15bc004401b8002 0x9c14588e8804f 0x9e00c800311ce 0x46e9873b0b15) (w 0x17ac4ea80208057 0xac4718765190a 0x400186310012 0x239c47288e30b3e))) (q (q (w 0xc00d80270056 0x640a780090c62 0x16d4321401991de 0x2794629401b81ae) (w 0x4169807f08d6 0x9e05d80088043 0x9c4748a010499 0x9e00080030652)) (q (w 0x2c0e282ab04e1 0xb4c012802104c2 0x2e00085eb0002 0x2c3d78b910949) (w 0x53c2b78a01080a 0x24013800311ce 0x9c00188e70522 0x6c202400b8032)))) (q (q (q (w 0xc47381e711e6 0x2400588e509c2 0xba447a8019004e 0x2c47284e110a2) (w 0x9c00c800311ce 0x23a42ce84048017 0x239200dc00d11da 0x239c00d856f1a3e)) (q (w 0x6400480270006 0x6453188f48033 0x4004800b11c6 0x2e000832e8013) (w 0xc2a00cc0010669 0x469f401b8002 0x9600087fe8043 0x234a013c00110e9))) (q (q (w 0x44ba402b8002 0xbe00083a2805b 0x2712018c0011391 0x451240338002) (w 0xe60008a62806b 0x1f6a01dc0011f0d 0x40b8403d8002 0x11e0008b528083)) (q (w 0x3802024c0010765 0x4623404b8002 0x13e00085ac809b 0x17aa028c0010c31) (w 0x416940538002 0x15e000833880ab 0x25202cc001023d 0x3b452e40018002))))))) (q (q (q (q (q (q (w 0x6c000819d001e 0xd5c2238271004a 0x1d04023865316de 0x3a9c54b8a1e8003) (w 0x77c0b0400f8cfa 0x13d402740258ba6 0x15400e8a1b00ea 0x1a6c5138018803b)) (q (w 0x1c94394865d0fb2 0x3164008404f8006 0x9c74e405b8e92 0x9e014834f1d0e) (w 0xc029803d0009 0xadc12c400580aa 0x15c17e806102e6 0x3ddc1be80108053))) (q (q (w 0x160400240118b7a 0x2415988ea800b 0x14e00480ae807b 0x392c5c78c41166d) (w 0x443a483d5039a 0xf402d85cf0e92 0x23bc00e88f300aa 0xc473800911d6)) (q (w 0x1f6402682708023 0x23b4329804713ee 0x2284029804f0022 0x23cc3a4805b0ba6) (w 0xc4738055003a 0x4600488eb11de 0x22843d783f311c9 0xc4738035004e)))) (q (q (q (w 0x53c00488eb11de 0x392c62080d0804f 0x11e3a483d5039a 0x10e23985cf0085) (w 0xd44013804711e5 0xf9401e814f0022 0x239c00488eb0ad6 0x142404740118006)) (q (w 0xb4014801f0a06 0x1142e98a8f0ca6 0x98412c88a10e92 0x15c17e801511e6) (w 0x53c4718055003a 0x23ac47780110026 0x5600188e70012 0x23cc01a8f3f0139))) (q (q (w 0x4c0a7800311ce 0x2447588ef11c6 0x1e9c113803a803b 0x16f400b401f8fa2) (w 0x7a00bc84f08ee 0x200fc10501ee 0x23b411081751efe 0x3c4082801f0076)) (q (w 0x1d9447181f7007e 0x14cc02180170fa2 0x14c472869900e2 0x543c0801d0e92) (w 0x15ac47880110026 0x239c00488eb11de 0x1ebc01240018006 0x1a6429980011142))))) (q (q (q (q (w 0x1d2402988e500e2 0x4c0a78015003a 0x239c2b588f10022 0x600488eb0006) (w 0x16144438d6510a9 0x4474819111e2 0x24475800311ce 0x238c77088e88003)) (q (w 0x1401c888717fa 0x8c478856b0b0a 0xc475800111ea 0xdf401540018012) (w 0x3ea2002cf77010e 0xda008c9a10fee 0x3c4461c83630a6a 0x1bdc37c8edf0ed6))) (q (q (w 0x4e34b87490d8e 0xba00ac69711b9 0x351478a8dd10136 0x1a5416c83d51d82) (w 0x5e3608f090d82 0x1b0459e816512cd 0x7d42da804a803b 0x9c45798b910332)) (q (w 0x6c041825b045e 0x1a6c24e80190842 0x194c028865d0fb2 0xdf4436801d11da) (w 0xb0416e82d50596 0x23ac76383d51a8e 0x1bcc2dd80550012 0x6e00180230002)))) (q (q (q (w 0xf5c30f80110081 0x35145b08005118a 0x60c6bc88f30e92 0x24475800311ce) (w 0x1600086c111c6 0x3cc419d839d16c9 0x1b043a48d4516c2 0x3854217866e8023)) (q (w 0x1cbc01985b50496 0x4447980210016 0x1b0400288a10f5e 0x238c02b805911da) (w 0x53c00488eb0036 0x437985bb00aa 0x14c472800311ce 0x23ac2b588f10192))) (q (q (w 0x1601e85490012 0x35145b08f311f35 0x2e360868b0e92 0xc44608747155d) (w 0x1ac01081ff0bde 0x23cc00b886d11c6 0x140a7800b002a 0x14c472800911d6)) (q (w 0x1b0401e800311ce 0x2447581470002 0x2c06481468017 0x2e00488eb0a92) (w 0x3a008c14f00d5 0x17bc1b888c10576 0x238c0ff86530042 0x21b42a480c9164a)))))) (q (q (q (w 0x2447581b51716 0x3447880110002 0x14c472800b11da 0xc473803d000a) (w 0x6641818490801f 0x80c37a80870032 0x1afc00982491682 0x1240118653036a)) (q (w 0x1d2459288e30022 0x3dc0788cc70a66 0x1c400788f3007e 0x402988e50d2e) (w 0x3447885490192 0x239c002800b11da 0x331c003803d0006 0x2394000800f11e6))) (q (q (w 0xf42a480c900a6 0x34478800311ce 0x6002800b11da 0xc00081910379) (w 0x2392002c00911d6 0x146b285811c36 0x23b447388e90a2e 0x40c888f1001a)) (w 0x488eb0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h108 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z825 u79 79),(R Z1655 u128 128),Z2383⟩,⟨⟨Z178,Z3918,Z178,Z178⟩,(R u21 Z1085 21),Z1905,(R Z2644 u116 116)⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,Z1228,Z2053,(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z670 u69 69) u79 79),Z1503,(R u108 Z2266 108),Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R Z1760 u97 97),Z2409⟩,⟨⟨(R Z296 u69 69),(R (R Z3945 u27 27) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z2769⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2086 u33 33),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z722,Z1524,(R u37 Z2296 37),Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1001,Z1808,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z372,Z4025,Z372,Z372⟩,Z1182,(R u101 Z1988 101),Z2811⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,Z1435,(R u108 Z2154 108),(R u121 Z3039 121)⟩,⟨Z777,Z1545,Z2339,Z3449⟩⟩,⟨⟨⟨Z152,Z3870,Z152,Z152⟩,(R Z1041 u116 116),(R (R Z1844 u44 44) u164 164),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u1 Z421 1),Z4049,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,Z2028,Z2842⟩,⟨(R u108 Z601 108),(R u21 Z1462 21),(R u108 Z2250 108),(R u121 Z3150 121)⟩,⟨Z793,(R (R Z1600 u79 79) u91 91),Z2361,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,Z900,Z1712,Z2388⟩,⟨⟨Z184,Z3925,Z184,Z184⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2653⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R (R Z1256 u17 17) u27 27),Z2057,(R (R Z2906 u116 116) u128 128)⟩,⟨Z683,Z1510,(R u108 Z2270 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z957 u17 17) u27 27),Z1772,Z2416⟩,⟨⟨(R Z323 u5 5),Z3951,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u114 Z2790 114)⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,Z1325,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨(R u15 Z728 15),Z1530,(R u101 Z2311 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1015 u28 28) u148 148),(R Z1813 u97 97),(R u108 Z2472 108)⟩,⟨⟨(R Z377 u136 136),Z4032,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1190,(R u101 Z1998 101),Z2815⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,Z1439,Z2170,(R u57 Z3106 57)⟩,⟨(R u15 Z781 15),Z1550,Z2343,Z3489⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z1855 108),Z2606⟩,⟨⟨(R u65 Z443 65),(R (R Z4055 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2032,Z2852⟩,⟨(R u108 Z610 108),(R u85 Z1475 85),(R u108 Z2254 108),Z3178⟩,⟨Z797,Z1609,Z2368,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z922 114),(R (R Z1737 u33 33) u50 50),(R u15 Z2392 15)⟩,⟨⟨Z190,Z3931,Z190,Z190⟩,(R u85 Z1111 85),(R u37 Z1914 37),Z2657⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,(R (R Z1282 u81 81) u91 91),Z2062,(R (R Z2910 u116 116) u128 128)⟩,⟨Z690,Z1514,(R u108 Z2274 108),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,Z972,Z1782,Z2435⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3958,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z2794⟩,⟨⟨Z508,Z4132,Z508,Z508⟩,(R Z1337 u122 122),Z2117,(R u121 Z2943 121)⟩,⟨(R u15 Z734 15),Z1537,(R u101 Z2322 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1026,Z1821,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1195,Z2016,(R Z2829 u53 53)⟩,⟨Z566,(R Z1445 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u15 Z785 15),(R u15 Z1561 15),Z2347,Z3496⟩⟩,⟨⟨⟨Z161,Z3906,Z161,Z161⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z459,(R (R Z4062 u27 27) u91 91),Z459,Z459⟩,Z1220,Z2042,(R Z2858 u117 117)⟩,⟨(R u15 Z621 15),(R u85 Z1484 85),(R u108 Z2258 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z816,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2372,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u114 Z1755 114),Z2399⟩,⟨⟨Z287,Z3938,Z287,Z287⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2667⟩,⟨⟨Z491,Z4114,Z491,Z491⟩,Z1296,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨Z718,Z1518,(R u37 Z2281 37),Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R u1 Z101 1),(R u1 Z101 1)⟩,Z989,(R Z1791 u33 33),Z2450⟩,⟨⟨Z363,(R (R Z4018 u27 27) u91 91),Z363,Z363⟩,(R u85 Z1169 85),(R Z1983 u167 167),(R u114 Z2798 114)⟩,⟨⟨(R u15 Z513 15),Z4139,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1431,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨(R u15 Z743 15),Z1541,Z2332,Z3412⟩⟩,⟨⟨⟨Z147,Z3825,Z147,Z147⟩,(R Z1037 u116 116),Z1831,(R u114 Z2586 114)⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,Z2022,Z2838⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1455 21),(R u108 Z2201 108),(R u121 Z3137 121)⟩,⟨Z789,(R u15 Z1573 15),Z2353,Z3505⟩⟩,⟨⟨⟨Z172,Z3911,Z172,Z172⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2639⟩,⟨⟨Z466,Z4068,Z466,Z466⟩,Z1224,Z2049,Z2869⟩,⟨Z650,(R u85 Z1493 85),(R u108 Z2262 108),(R (R Z3206 u122 122) u128 128)⟩,⟨Z820,Z1633,Z2377,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,(R Z1656 u128 128),Z2385⟩,⟨⟨Z179,Z3922,Z179,Z179⟩,(R Z1102 u150 150),(R u37 Z1906 37),(R Z2645 u116 116)⟩,⟨⟨Z473,Z4076,Z473,Z473⟩,Z1235,Z2054,(R (R Z2885 u64 64) u184 184)⟩,⟨Z671,Z1504,(R u108 Z2267 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,Z1765,Z2411⟩,⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1941 101),(R (R Z2774 u50 50) u53 53)⟩,⟨⟨Z499,Z4122,Z499,Z499⟩,(R (R Z1313 u58 58) u154 154),(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨Z723,Z1525,(R Z2299 u173 173),Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1011 u28 28) u148 148),Z1809,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z373,Z4027,Z373,Z373⟩,Z1187,(R u101 Z1995 101),Z2812⟩,⟨⟨(R u15 Z525 15),Z4162,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1436,(R u108 Z2158 108),Z3052⟩,⟨(R u15 Z778 15),Z1546,Z2340,Z3471⟩⟩,⟨⟨⟨Z154,Z3871,Z154,Z154⟩,(R u21 Z1044 21),Z1845,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R Z429 u137 137),(R (R Z4050 u27 27) u91 91),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1206,Z2029,Z2849⟩,⟨(R u108 Z604 108),(R u21 Z1464 21),(R u108 Z2251 108),(R Z3155 u117 117)⟩,⟨Z794,(R (R Z1605 u79 79) u91 91),Z2362,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z906 u17 17) u50 50),Z1723,(R u15 Z2389 15)⟩,⟨⟨Z186,Z3928,Z186,Z186⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2654⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u121 Z1268 121),Z2058,(R (R Z2907 u116 116) u128 128)⟩,⟨Z684,Z1511,(R u108 Z2271 108),Z3257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z962 u17 17) u27 27),Z1773,Z2420⟩,⟨⟨Z332,Z3952,Z332,Z332⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u114 Z2791 114)⟩,⟨⟨Z504,Z4129,Z504,Z504⟩,Z1328,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨(R u15 Z729 15),Z1532,(R u101 Z2313 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1017,(R Z1814 u97 97),(R u108 Z2479 108)⟩,⟨⟨(R Z379 u136 136),Z4033,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1191,(R u101 Z2000 101),Z2816⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4167,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1440,Z2188,(R u57 Z3111 57)⟩,⟨(R u15 Z782 15),Z1553,Z2344,Z3491⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,(R u85 Z1060 85),(R u108 Z1859 108),Z2610⟩,⟨⟨(R u65 Z449 65),(R (R Z4056 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,Z2033,(R Z2853 u117 117)⟩,⟨(R u108 Z611 108),(R u85 Z1478 85),(R u108 Z2255 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z803,Z1620,Z2369,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,(R u114 Z1750 114),Z2394⟩,⟨⟨Z191,Z3933,Z191,Z191⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2664⟩,⟨⟨Z484,Z4111,Z484,Z484⟩,Z1288,Z2063,(R (R Z2911 u116 116) u128 128)⟩,⟨(R Z692 u142 142),Z1515,(R u108 Z2275 108),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3745,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,Z1785,Z2437⟩,⟨⟨Z354,Z3959,Z354,Z354⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2795⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,(R Z1338 u122 122),Z2124,(R u121 Z2944 121)⟩,⟨(R u15 Z735 15),Z1538,Z2325,Z3385⟩⟩,⟨⟨⟨Z139,Z3821,Z139,Z139⟩,Z1027,Z1822,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,Z1196,Z2017,(R Z2830 u53 53)⟩,⟨Z567,Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u15 Z786 15),Z1562,Z2348,Z3498⟩⟩,⟨⟨⟨Z162,Z3907,Z162,Z162⟩,Z1076,(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z460,(R (R Z4063 u27 27) u91 91),Z460,Z460⟩,Z1221,Z2043,Z2859⟩,⟨(R u15 Z622 15),(R u85 Z1487 85),(R u108 Z2259 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z817,(R (R Z1630 u64 64) u160 160),Z2373,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z927 114),Z1756,(R u15 Z2400 15)⟩,⟨⟨Z288,Z3939,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2753⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,Z1305,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z719,Z1519,(R u37 Z2284 37),Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z364,Z4019,Z364,Z364⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2799⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,Z1432,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1542,Z2333,Z3417⟩⟩,⟨⟨⟨Z149,Z3854,Z149,Z149⟩,(R Z1038 u116 116),(R (R Z1839 u44 44) u164 164),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1201,Z2023,Z2839⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u108 Z2204 108),(R u121 Z3138 121)⟩,⟨Z790,(R Z1575 u27 27),Z2354,Z3506⟩⟩,⟨⟨⟨Z173,Z3914,Z173,Z173⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R Z2641 u116 116)⟩,⟨⟨Z469,Z4069,Z469,Z469⟩,Z1225,Z2050,(R (R Z2880 u64 64) u184 184)⟩,⟨Z651,Z1496,(R u108 Z2263 108),(R (R Z3207 u122 122) u128 128)⟩,⟨Z821,Z1644,Z2378,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,Z894,(R Z1657 u128 128),(R u15 Z2386 15)⟩,⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1103 85),(R u37 Z1907 37),Z2646⟩,⟨⟨Z474,Z4077,Z474,Z474⟩,(R u57 Z1242 57),Z2055,Z2889⟩,⟨Z677,Z1506,(R u108 Z2268 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,Z1770,Z2413⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,(R u21 Z1142 21),Z1957,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z501,Z4123,Z501,Z501⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨(R u15 Z725 15),Z1527,(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1013 u28 28) u148 148),Z1810,(R u108 Z2462 108)⟩,⟨⟨(R Z375 u136 136),Z4030,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1188,(R u101 Z1996 101),Z2813⟩,⟨⟨(R u15 Z530 15),Z4163,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1437,Z2161,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨(R u15 Z779 15),Z1547,Z2341,Z3475⟩⟩,⟨⟨⟨Z155,Z3872,Z155,Z155⟩,(R u21 Z1046 21),(R u108 Z1846 108),Z2594⟩,⟨⟨(R u65 Z434 65),(R (R Z4053 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,Z2030,Z2850⟩,⟨(R u108 Z607 108),(R u21 Z1467 21),(R u108 Z2252 108),Z3158⟩,⟨Z795,Z1606,Z2365,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z908 u17 17) u50 50),Z1727,Z2390⟩,⟨⟨Z187,Z3929,Z187,Z187⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2655⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,(R u121 Z1271 121),Z2059,(R Z2908 u116 116)⟩,⟨Z687,Z1512,(R u108 Z2272 108),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1774,Z2425⟩,⟨⟨Z333,Z3954,Z333,Z333⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u114 Z2792 114)⟩,⟨⟨Z505,Z4130,Z505,Z505⟩,Z1331,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨(R u15 Z730 15),Z1533,(R u101 Z2317 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,Z1818,(R Z2485 u128 128)⟩,⟨⟨Z400,(R (R Z4034 u27 27) u91 91),Z400,Z400⟩,Z1193,Z2009,Z2823⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1441 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u15 Z783 15),(R u15 Z1556 15),Z2345,Z3493⟩⟩,⟨⟨⟨Z159,(R (R Z3902 u27 27) u91 91),Z159,Z159⟩,(R u85 Z1062 85),(R u108 Z1862 108),Z2613⟩,⟨⟨(R u65 Z450 65),(R (R Z4058 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2034,(R Z2855 u117 117)⟩,⟨Z612,(R u85 Z1481 85),(R u108 Z2256 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z814,(R (R Z1627 u28 28) u160 160),Z2370,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z924 114),(R u114 Z1752 114),(R u15 Z2395 15)⟩,⟨⟨(R Z272 u5 5),Z3936,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1128,(R u101 Z1933 101),Z2665⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,Z1293,Z2064,(R u57 Z2923 57)⟩,⟨(R Z695 u142 142),Z1516,Z2276,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z983 u81 81) u91 91),(R Z1787 u33 33),Z2439⟩,⟨⟨Z359,Z3960,Z359,Z359⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u114 Z2796 114)⟩,⟨⟨Z511,Z4137,Z511,Z511⟩,(R Z1339 u122 122),Z2135,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u15 Z736 15),Z1539,Z2329,Z3388⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z1029,Z1824,(R u114 Z2573 114)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,Z1197,Z2019,(R Z2832 u53 53)⟩,⟨Z576,(R u21 Z1449 21),(R u108 Z2197 108),(R Z3129 u53 53)⟩,⟨(R u15 Z787 15),(R u15 Z1563 15),Z2349,Z3500⟩⟩,⟨⟨⟨Z163,Z3908,Z163,Z163⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z462,(R (R Z4064 u27 27) u91 91),Z462,Z462⟩,Z1222,Z2045,Z2862⟩,⟨(R u15 Z634 15),(R u85 Z1488 85),(R u108 Z2260 108),Z3204⟩,⟨Z818,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2374,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z929 114),(R u114 Z1757 114),(R u15 Z2401 15)⟩,⟨⟨Z291,Z3943,Z291,Z291⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z2767⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z720,Z1520,(R u37 Z2285 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,Z1799,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z370,Z4022,Z370,Z370⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R Z2803 u117 117)⟩,⟨⟨(R u15 Z517 15),Z4150,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1433,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R (R u15 Z748 15) u143 143),Z1543,Z2335,Z3420⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,(R Z1039 u116 116),(R (R Z1842 u44 44) u164 164),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z417 1),Z4047,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2025,Z2840⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R u108 Z2205 108),(R u121 Z3143 121)⟩,⟨Z791,Z1583,Z2358,Z3517⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u21 Z1082 21),(R u101 Z1895 101),(R Z2642 u116 116)⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1226,Z2051,(R (R Z2881 u64 64) u184 184)⟩,⟨Z654,Z1500,(R u108 Z2264 108),(R Z3209 u122 122)⟩,⟨Z822,Z1653,Z2381,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3637,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z897,(R Z1658 u128 128),Z2387⟩,⟨⟨Z183,(R (R Z3924 u27 27) u91 91),Z183,Z183⟩,(R u85 Z1104 85),(R u37 Z1908 37),Z2652⟩,⟨⟨Z475,Z4078,Z475,Z475⟩,(R u57 Z1245 57),Z2056,Z2895⟩,⟨Z678,Z1507,(R u108 Z2269 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1771,Z2414⟩,⟨⟨(R u15 Z308 15),Z3950,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1144 21),Z1958,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z502,Z4124,Z502,Z502⟩,Z1316,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨(R u15 Z727 15),Z1529,(R u101 Z2307 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1014 u28 28) u148 148),Z1811,(R u108 Z2466 108)⟩,⟨⟨(R Z376 u136 136),Z4031,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1189,(R u101 Z1997 101),Z2814⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1438,(R Z2168 u122 122),Z3105⟩,⟨(R u15 Z780 15),Z1548,Z2342,Z3488⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,(R u21 Z1050 21),(R u108 Z1849 108),Z2600⟩,⟨⟨(R u65 Z437 65),(R (R Z4054 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2031,Z2851⟩,⟨(R u108 Z609 108),(R Z1470 u157 157),(R u108 Z2253 108),Z3168⟩,⟨Z796,Z1608,Z2367,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3644,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z920,(R (R Z1735 u33 33) u50 50),(R u15 Z2391 15)⟩,⟨⟨Z189,Z3930,Z189,Z189⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2656⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,(R u121 Z1280 121),Z2060,(R Z2909 u128 128)⟩,⟨Z689,Z1513,(R u108 Z2273 108),(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,Z969,Z1775,(R Z2430 u79 79)⟩,⟨⟨Z336,Z3957,Z336,Z336⟩,(R u85 Z1158 85),(R u37 Z1969 37),Z2793⟩,⟨⟨Z507,Z4131,Z507,Z507⟩,(R Z1336 u122 122),(R Z2112 u97 97),(R u121 Z2941 121)⟩,⟨(R u15 Z731 15),Z1536,(R u101 Z2320 101),Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1819,Z2488⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,Z1194,Z2011,Z2824⟩,⟨Z565,(R Z1444 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u15 Z784 15),Z1557,Z2346,Z3495⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R u85 Z1066 85),(R Z1867 u116 116),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z455,(R (R Z4061 u27 27) u91 91),Z455,Z455⟩,Z1219,Z2035,(R Z2856 u117 117)⟩,⟨(R u15 Z619 15),(R u85 Z1482 85),(R u108 Z2257 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z815,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2371,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z925 114),(R u114 Z1754 114),(R u15 Z2398 15)⟩,⟨⟨Z284,Z3937,Z284,Z284⟩,Z1129,(R u101 Z1934 101),Z2666⟩,⟨⟨Z488,Z4113,Z488,Z488⟩,Z1294,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨Z714,Z1517,(R u37 Z2278 37),Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z988 u81 81) u91 91),(R Z1788 u33 33),Z2444⟩,⟨⟨Z360,Z4017,Z360,Z360⟩,(R u85 Z1168 85),(R u37 Z1974 37),(R u114 Z2797 114)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R Z1340 u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨(R u15 Z741 15),Z1540,Z2330,Z3390⟩⟩,⟨⟨⟨Z146,Z3824,Z146,Z146⟩,Z1036,Z1825,(R u114 Z2574 114)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,Z1199,Z2020,Z2837⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1452 21),(R u108 Z2198 108),(R u121 Z3132 121)⟩,⟨Z788,(R u15 Z1569 15),Z2351,Z3501⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2636⟩,⟨⟨Z463,Z4067,Z463,Z463⟩,Z1223,Z2047,Z2863⟩,⟨(R Z643 u5 5),(R u85 Z1490 85),(R u108 Z2261 108),(R (R Z3205 u122 122) u128 128)⟩,⟨Z819,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2375,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z930 u81 81),(R u114 Z1758 114),(R u15 Z2402 15)⟩,⟨⟨Z293,Z3944,Z293,Z293⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2768⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨Z721,Z1521,(R u37 Z2287 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,Z1801,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z371,Z4024,Z371,Z371⟩,Z1180,(R u101 Z1987 101),Z2806⟩,⟨⟨(R u15 Z519 15),Z4152,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1434,Z2152,(R u121 Z3037 121)⟩,⟨(R (R u15 Z749 15) u143 143),Z1544,Z2336,Z3445⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,(R Z1040 u116 116),(R (R Z1843 u44 44) u164 164),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1203,Z2026,Z2841⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2222,(R u121 Z3144 121)⟩,⟨Z792,Z1588,Z2359,Z3519⟩⟩,⟨⟨⟨Z177,Z3917,Z177,Z177⟩,(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2643 u116 116)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,Z1227,Z2052,(R Z2882 u184 184)⟩,⟨(R (R Z665 u69 69) u79 79),Z1501,(R u108 Z2265 108),(R (R Z3210 u122 122) u128 128)⟩,⟨Z823,(R Z1654 u128 128),Z2382,Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
