import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2599041 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723570860085) (lf 69825364451359) (lf 3473729)) (node (lf 95667176464518) (lf 118211393167559) (lf 132506789388457) (lf 3457393)) (node (lf 51129237069845) (lf 14966989007) (lf 141303419363537) (lf 12215287860)) (node (lf 15906218125) (lf 123709622509781) (lf 9482770506747171700928) (lf 17047683198))) (node (node (lf 2483134469) (lf 69823350956079) (lf 1585320401457348688) (lf 3260747)) (node (lf 10403094675) (lf 12101532526851584983048) (lf 68727060930637) (lf 3383707)) (node (lf 105563922071696) (lf 62128917192781) (lf 2040037) (lf 15436529766)) (node (lf 12819226767) (lf 6376087635) (lf 3547567) (lf 12819226767))) (node (node (lf 4765048839) (lf 565315) (lf 13134568226422340206628) (lf 3178845)) (node (lf 117108525670547) (lf 1794253) (lf 69826572574823) (lf 1490974)) (node (lf 100617059377319) (lf 132505178579089) (lf 1711436586065690716) (lf 139650862661696)) (node (lf 3959857203) (lf 68725718556749) (lf 3244315) (lf 3959857203))) (node (node (lf 110510650499205) (lf 112713432342661) (lf 1071984270166769830) (lf 3506533)) (node (lf 117659959222406) (lf 15906513101) (lf 140203773452495) (lf 1491112)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 1153061708313116862) (lf 131956428636256)) (node (lf 16711606453) (lf 123709890863261) (lf 3260715) (lf 16711606453)))) (node (node (node (lf 1335429) (lf 68723839311917) (lf 123710025195735) (lf 3178821)) (node (lf 10035389073414974177288) (lf 118210990497927) (lf 132506789159081) (lf 3252619)) (node (lf 103914654638235) (lf 16040714439) (lf 9445818464107210014896) (lf 125356405981236)) (node (lf 7449485359) (lf 136904298930391) (lf 3187075) (lf 7449485359))) (node (node (lf 10000343173) (lf 11732696719070832476190) (lf 141302345474209) (lf 3375445)) (node (lf 3556941843) (lf 114912455614601) (lf 110016824881924623630434348) (lf 3506559)) (node (lf 1351843) (lf 62128917192721) (lf 2072789) (lf 2031798)) (node (lf 35737416622097) (lf 1810525) (lf 3244301) (lf 35737416622097))) (node (node (lf 13355901063) (lf 1630403) (lf 13208364209916567371846) (lf 3342685)) (node (lf 954862087049461892) (lf 1794243) (lf 69826572574767) (lf 15301640222)) (node (lf 127004935774343) (lf 8855378520966094717072) (lf 1711436585126035516) (lf 16107044931)) (node (lf 29140480991253) (lf 105180088500219139439820828) (lf 3490077) (lf 29140480991253))) (node (node (lf 9887797121270329483268) (lf 8412634141899923931268) (lf 62129454243913) (lf 3424615)) (node (lf 153933104447496) (lf 15906611405) (lf 9372022478413690945710) (lf 13423149128)) (node (lf 1532079) (lf 1761367) (lf 141304358969585) (lf 126459138850916)) (node (lf 16711688373) (lf 9298154428528259072156) (lf 3211569) (lf 16711688373)))) (node (node (node (lf 1597575) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3293511)) (node (lf 7674638247921714299016) (lf 7896134315035445444742) (lf 909419) (lf 3375485)) (node (lf 8117414157133615890572) (lf 8781650092566125265038) (lf 1007715) (lf 12886392896)) (node (lf 7449600047) (lf 136903762026697) (lf 3260675) (lf 7449600047))) (node (node (lf 7231862348606289805445) (lf 864796144299327662) (lf 9445746397716005126304) (lf 3490133)) (node (lf 3557007381) (lf 8560262138234951729288) (lf 139104396091597) (lf 16644177936)) (node (lf 55528894341157) (lf 132505178595529) (lf 2040025) (lf 109964048269376)) (node (lf 62126769446929) (lf 51133398294557) (lf 3358995) (lf 62126769446929))) (node (node (lf 4899020807) (lf 46734143692805) (lf 13208364209366475784230) (lf 3440993)) (node (lf 5838659603) (lf 6241787981) (lf 110620845065368920025317422) (lf 16912449566)) (node (lf 11879653543) (lf 6107619411) (lf 1720444884832075870) (lf 139651399532616)) (node (lf 1387137825643986964) (lf 139103322218715) (lf 3178789) (lf 1387137825643986964))) (node (node (lf 112710479126669) (lf 56630151028807) (lf 128108608659657) (lf 3178861)) (node (lf 10404369013426366930962) (lf 5436465223) (lf 62129454063665) (lf 15302197348)) (node (lf 3288703013) (lf 1540282755446259734) (lf 141304358772929) (lf 15435915366)) (node (lf 136352328237236) (lf 53332690034719) (lf 3506485) (lf 136352328237236)))) (node (node (node (lf 872488965) (lf 1564735) (lf 1843297) (lf 3539273)) (node (lf 1204243) (lf 44535120453641) (lf 1941613) (lf 3473789)) (node (lf 10551960982613777399830) (lf 62128917192783) (lf 811059) (lf 14228570196)) (node (lf 16040468655) (lf 6376104027) (lf 3416479) (lf 16040468655))) (node (node (lf 1543626759) (lf 1441187619047702576) (lf 1876069) (lf 3424599)) (node (lf 5704687637) (lf 745551) (lf 9298240007368016167084) (lf 105563585773596)) (node (lf 125905692598437) (lf 123709085556937) (lf 8523833435) (lf 125357211287616)) (node (lf 97318390276241) (lf 53332555767837) (lf 3424537) (lf 97318390276241))) (node (node (lf 92918464454791) (lf 97926681079912863791333380) (lf 130857454854342) (lf 3539297)) (node (lf 10256777031044682629126) (lf 5167947789) (lf 132507192058063) (lf 1491107)) (node (lf 15637749897) (lf 1531274456545771588) (lf 141304358887615) (lf 125358687682646)) (node (lf 12819292311) (lf 123709890928845) (lf 3227943) (lf 12819292311))) (node (node (lf 918828892453732493) (lf 56630687883271) (lf 132506789404841) (lf 3309935)) (node (lf 120409073885339) (lf 6375989319) (lf 13577312605488242360368) (lf 16107503728)) (node (lf 7315234829) (lf 999917878962077846) (lf 141303956250849) (lf 2031851)) (node (lf 12819325083) (lf 69825498701903) (lf 3350935) (lf 12819325083))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738221977645) (lf 52232641437727) (lf 3506497)) (node (lf 113261375774854) (lf 127007486189767) (lf 128108474212521) (lf 3482023)) (node (lf 10478164998020038606868) (lf 16040730831) (lf 132507057856721) (lf 105565196386356)) (node (lf 3288719399) (lf 119311441764553) (lf 9482770506746634698944) (lf 3288719399))) (node (node (lf 4630618117) (lf 69823350956063) (lf 193520556818512) (lf 3293515)) (node (lf 10403111059) (lf 12101532530700077023240) (lf 68727060930605) (lf 3408255)) (node (lf 123158188531856) (lf 53331750395921) (lf 2040021) (lf 1491051)) (node (lf 16040583343) (lf 8255135771) (lf 3383707) (lf 16040583343))) (node (node (lf 9597689991) (lf 581699) (lf 13134550210374361710628) (lf 3244381)) (node (lf 117108525670533) (lf 1695939) (lf 62129856897103) (lf 12885426206)) (node (lf 127005338443943) (lf 132506252353737) (lf 1711436586065690684) (lf 14227767363)) (node (lf 3557187603) (lf 51132995575837) (lf 3293467) (lf 3557187603))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 1908841) (lf 3539301)) (node (lf 153933104447496) (lf 14832738501) (lf 9372026984762366017742) (lf 12886278208)) (node (lf 1433773) (lf 14564368581) (lf 140203706269886) (lf 16644833376)) (node (lf 12953510057) (lf 139103322218653) (lf 3309867) (lf 12953510057)))) (node (node (node (lf 1597573) (lf 68723839311901) (lf 140202833862875) (lf 3227973)) (node (lf 97317584773257) (lf 127007083520135) (lf 136904835670185) (lf 3449251)) (node (lf 103914386186381) (lf 13893165199) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 4228243495) (lf 136903762043081) (lf 3195139) (lf 4228243495))) (node (node (lf 13221568645) (lf 140200686117047) (lf 9445746397716005191888) (lf 3391829)) (node (lf 5704425491) (lf 128107132035269) (lf 139104396091621) (lf 3539327)) (node (lf 1368227) (lf 101553901350691461298487368) (lf 1876181) (lf 16912924796)) (node (lf 62126769446959) (lf 53332555817045) (lf 3293453) (lf 62126769446959))) (node (node (lf 13356032135) (lf 1613893) (lf 13208364209916567371814) (lf 3318163)) (node (lf 954862087519248516) (lf 1053962173398220994) (lf 69826438291535) (lf 15435874334)) (node (lf 127005875364007) (lf 5839167571) (lf 16980484285) (lf 2031683)) (node (lf 11363464594523139899412) (lf 105181121531399715726917660) (lf 3522845) (lf 11363464594523139899412))) (node (node (lf 9887797121271134789636) (lf 8412670172895966150788) (lf 62129454227529) (lf 3457383)) (node (lf 18790662152) (lf 15906480269) (lf 1974385) (lf 14228455508)) (node (lf 1925307) (lf 1540282755446358086) (lf 141304358969569) (lf 131956697071716)) (node (lf 16711590057) (lf 1826911) (lf 3375413) (lf 16711590057)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 140202699612375) (lf 3408201)) (node (lf 7674638256168252850316) (lf 8486430125394151096454) (lf 1007723) (lf 3391869)) (node (lf 34636696870935) (lf 1712209) (lf 1007699) (lf 1491011)) (node (lf 11879702695) (lf 136904298930377) (lf 3293443) (lf 11879702695))) (node (node (lf 1543577607) (lf 1581121) (lf 9445746397715736690848) (lf 3539285)) (node (lf 5704491029) (lf 8560262142083443769480) (lf 139104396091565) (lf 11275567132)) (node (lf 55528894275589) (lf 114912858284177) (lf 8523849851) (lf 116561118134336)) (node (lf 11216124826914795126800) (lf 68725718605853) (lf 3277079) (lf 11216124826914795126800))) (node (node (lf 4899020805) (lf 55531042086981) (lf 131407277777095) (lf 3473761)) (node (lf 2080563207) (lf 7315529805) (lf 110621361578709332567638062) (lf 1376291)) (node (lf 11342766217) (lf 5839151123) (lf 1720444884832075838) (lf 117661971955796)) (node (lf 11363464594523139899412) (lf 123709890977949) (lf 3227941) (lf 11363464594523139899412))) (node (node (lf 95118293049477) (lf 56630687899719) (lf 128108608659625) (lf 3309933)) (node (lf 10404369013426501148690) (lf 6376005711) (lf 13577312605488510992464) (lf 15436415078)) (node (lf 4094042157) (lf 122610110881943) (lf 141304224751841) (lf 131956831289446)) (node (lf 4228341787) (lf 53332690001999) (lf 3522869) (lf 4228341787)))) (node (node (node (lf 1409359877) (lf 35738356244511) (lf 53332690051153) (lf 3162443)) (node (lf 1812127763) (lf 57729796874249) (lf 68727060930661) (lf 3506557)) (node (lf 10551960982613777399822) (lf 53331750412305) (lf 679987) (lf 14362787926)) (node (lf 12819226791) (lf 6241869907) (lf 3449251) (lf 12819226791))) (node (node (lf 4764852231) (lf 175926223028284) (lf 57731139018789) (lf 3473751)) (node (lf 29139004465157) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 16644276252)) (node (lf 125905424130181) (lf 132505178579145) (lf 8523833403) (lf 131954281152576)) (node (lf 132503030833321) (lf 68725987057741) (lf 3473689) (lf 132503030833321))) (node (node (lf 110510650499207) (lf 97926681115943859833552900) (lf 130857454854310) (lf 3391845)) (node (lf 118209782145171) (lf 7315628109) (lf 132507192058031) (lf 2031651)) (node (lf 8560081976655523119240) (lf 1531274456545771540) (lf 140754603065566) (lf 131955757547606)) (node (lf 12282290327) (lf 139103322218709) (lf 3162411) (lf 12282290327))) (node (node (lf 918828892453707908) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3375473)) (node (lf 102265051635858) (lf 7449731143) (lf 13577312604388730732592) (lf 2031784)) (node (lf 11879686285) (lf 122060287959190) (lf 141303956250817) (lf 16644964464)) (node (lf 1548349) (lf 53332689936415) (lf 3375425) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 69825364418591) (lf 3522881)) (node (lf 1187857) (lf 113812943986823) (lf 136905372803273) (lf 3539313)) (node (lf 10478164998020038557708) (lf 14027448463) (lf 141303419314353) (lf 109963242962996)) (node (lf 4228259887) (lf 136903762043093) (lf 9482761497348356702400) (lf 4228259887))) (node (node (lf 4630683653) (lf 69823216705567) (lf 193520556802128) (lf 3342667)) (node (lf 84672462880915) (lf 12101532530700077006856) (lf 68726792429645) (lf 3441023)) (node (lf 303139) (lf 62128917192777) (lf 2039989) (lf 1925302)) (node (lf 16040452239) (lf 14967087323) (lf 3178761) (lf 16040452239))) (node (node (lf 10134560903) (lf 680003) (lf 1062977070777794724) (lf 3277149)) (node (lf 810733704834072708) (lf 1794255) (lf 62129856897071) (lf 14227767326)) (node (lf 100616656707719) (lf 123709085524113) (lf 1711436586065559612) (lf 15033172035)) (node (lf 1482805) (lf 68725718556701) (lf 3326235) (lf 1482805))) (node (node (lf 110512261177481) (lf 125907571875973) (lf 62129454243941) (lf 3359079)) (node (lf 153933104447496) (lf 15906480325) (lf 8855513644349823500462) (lf 1376323)) (node (lf 1532077) (lf 14564368533) (lf 141304359002353) (lf 138553498501216)) (node (lf 16711688375) (lf 121510330736797) (lf 3326251) (lf 16711688375)))) (node (node (node (lf 1204359) (lf 68723570810925) (lf 123710025162959) (lf 3211591)) (node (lf 6493974569610265067656) (lf 127008023109831) (lf 9150666052579048063144) (lf 3187075)) (node (lf 121506840682645) (lf 16040845519) (lf 9445818464106941382832) (lf 16644472884)) (node (lf 7449468967) (lf 123709622493385) (lf 3227907) (lf 7449468967))) (node (node (lf 10000375941) (lf 140200551866551) (lf 8302034753247350751392) (lf 3424597)) (node (lf 29139004465171) (lf 8560262142083443769540) (lf 132507057823949) (lf 11275468816)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 1745077) (lf 17047142526)) (node (lf 35737416605713) (lf 68725987057755) (lf 3211535) (lf 35737416605713))) (node (node (lf 1122313) (lf 55530505183301) (lf 13208337187768711561254) (lf 3375457)) (node (lf 1237015) (lf 1679437) (lf 69826438291503) (lf 16107044894)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 1153060608667254972) (lf 2031811)) (node (lf 1387141674136125476) (lf 105181121517887267174711324) (lf 3359007) (lf 1387141674136125476))) (node (node (lf 86321394720901) (lf 1630279) (lf 1621357445551800392) (lf 3539303)) (node (lf 18790645768) (lf 8707854109071898083468) (lf 62129722695729) (lf 14362673238)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 141304358969537) (lf 16644866148)) (node (lf 16711688361) (lf 53332690034775) (lf 3391797) (lf 16711688361)))) (node (node (node (lf 1597587) (lf 139100905906333) (lf 140202699579599) (lf 3424585)) (node (lf 7674638256168252850312) (lf 8486466157489704943750) (lf 1941739) (lf 3416479)) (node (lf 52231030431767) (lf 53331750412361) (lf 1007667) (lf 1597622)) (node (lf 12819243183) (lf 1117012018962530504) (lf 3326211) (lf 12819243183))) (node (node (lf 2617319431) (lf 35738356260913) (lf 9445746396616225063072) (lf 3359063)) (node (lf 3556941829) (lf 8560262142083443753096) (lf 132507057627309) (lf 98966515908636)) (node (lf 10773348923200854310916) (lf 132506252353743) (lf 8389615707) (lf 117660629778496)) (node (lf 97318524493969) (lf 53332555767885) (lf 3375385) (lf 97318524493969))) (node (node (lf 4899086345) (lf 55531042021381) (lf 128108608413863) (lf 3490145)) (node (lf 5838725143) (lf 5436448781) (lf 110621361574202983892762670) (lf 1376419)) (node (lf 11879653513) (lf 1744981) (lf 1720444884831944766) (lf 16644735060)) (node (lf 1387141674136010772) (lf 121510733455517) (lf 3309861) (lf 1387141674136010772))) (node (node (lf 112710479093893) (lf 47833655336967) (lf 136905372803303) (lf 3211631)) (node (lf 102814874558611) (lf 7449747535) (lf 13577312605488510992432) (lf 1376363)) (node (lf 7315267629) (lf 122609976533143) (lf 141304224751809) (lf 16644882534)) (node (lf 8254873627) (lf 69825498701911) (lf 3326269) (lf 8254873627)))) (node (node (node (lf 2483101701) (lf 69823350956091) (lf 1585320401457348688) (lf 3195211)) (node (lf 82814444134824463330082835) (lf 12101532530700077023300) (lf 62129722662989) (lf 3539325)) (node (lf 10551960982613777367054) (lf 53331750395977) (lf 1666398938913718322) (lf 15033876576)) (node (lf 11745419407) (lf 8255152219) (lf 3482023) (lf 11745419407))) (node (node (lf 2617434119) (lf 175926223028272) (lf 59930162274341) (lf 3490135)) (node (lf 46732801187861) (lf 1695949) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 132506252353741) (lf 2072701) (lf 16644571200)) (node (lf 132504104607913) (lf 53332555702301) (lf 3490073) (lf 132504104607913))) (node (node (lf 110512261111943) (lf 117111747322053) (lf 1071984270166769830) (lf 3424613)) (node (lf 118209782145159) (lf 7315496973) (lf 140203907735759) (lf 2031779)) (node (lf 385069) (lf 1531270608053633044) (lf 140754603065534) (lf 16644751446)) (node (lf 104465886920854) (lf 123709890928797) (lf 3195179) (lf 104465886920854))) (node (node (lf 9961593105863934074886) (lf 98531217785703672605851654) (lf 128108608430249) (lf 3408241)) (node (lf 119859250946194) (lf 7449862223) (lf 141303419363565) (lf 16912810108)) (node (lf 15906250925) (lf 118761685827734) (lf 141303956119745) (lf 139654083887216)) (node (lf 35738222026805) (lf 69825498701855) (lf 3408193) (lf 35738222026805))))) (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 69825364353055) (lf 3547567)) (node (lf 44533509398537) (lf 127008023060679) (lf 136905372803241) (lf 3391859)) (node (lf 88521223397525) (lf 14966972615) (lf 9445818464107210014928) (lf 117659824472116)) (node (lf 3288719375) (lf 123709622509769) (lf 3162371) (lf 3288719375))) (node (node (lf 4630814725) (lf 69823216607263) (lf 141302345490649) (lf 3178833)) (node (lf 1220629) (lf 114912455614661) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 319523) (lf 62127843385361) (lf 2072805) (lf 16107618416)) (node (lf 1450033) (lf 122060556427418) (lf 3178765) (lf 1450033))) (node (node (lf 11208417415) (lf 1614019) (lf 1892455) (lf 3293533)) (node (lf 954862087519248530) (lf 1925327) (lf 69826572574799) (lf 15033171998)) (node (lf 127005875314855) (lf 132506252353681) (lf 14020088513050138345532) (lf 15435874371)) (node (lf 33538661834773) (lf 68725718491165) (lf 3440925) (lf 33538661834773))) (node (node (lf 756683911430455428) (lf 117111747289221) (lf 57731273498697) (lf 3408231)) (node (lf 18790662164) (lf 13758931085) (lf 9372026984762365821102) (lf 1597608)) (node (lf 1925293) (lf 990910679573102740) (lf 141304359002337) (lf 139653010145376)) (node (lf 16711606441) (lf 139103053652125) (lf 3178801) (lf 16711606441)))) (node (node (node (lf 1335431) (lf 68723570810909) (lf 140202833862871) (lf 3227975)) (node (lf 7674566190327676371080) (lf 127008023044231) (lf 893035) (lf 3219847)) (node (lf 8117288054694580748428) (lf 16040714383) (lf 9445818463007429755056) (lf 139650057355316)) (node (lf 4228243471) (lf 136904298930389) (lf 3252619) (lf 4228243471))) (node (node (lf 13221601413) (lf 140200551833775) (lf 9445746397716005191840) (lf 3473749)) (node (lf 46732801122323) (lf 7969930299079227113608) (lf 132507057823917) (lf 12214992912)) (node (lf 29140078338053) (lf 123709085573321) (lf 2105593) (lf 12885450816)) (node (lf 62126769446957) (lf 68725718605909) (lf 3457297) (lf 62126769446957))) (node (node (lf 1140924423) (lf 55531042054213) (lf 13208364209916567142438) (lf 3408225)) (node (lf 2080563219) (lf 5436448837) (lf 69826438094895) (lf 2031646)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 2089087) (lf 16644636744)) (node (lf 1387141674136125460) (lf 123709890978005) (lf 3522847) (lf 1387141674136125460))) (node (node (lf 112709673787525) (lf 47834058006599) (lf 136904835916005) (lf 3342697)) (node (lf 17044376608787) (lf 1695823) (lf 62129722499121) (lf 15033761888)) (node (lf 1417261) (lf 1540278906820018198) (lf 141304358904033) (lf 139653278580836)) (node (lf 105565331554472) (lf 69825498701915) (lf 3424565) (lf 105565331554472)))) (node (node (node (lf 873787397950718084) (lf 9298023808194401697964) (lf 1144036915530088654) (lf 3457353)) (node (lf 7674638256168252833928) (lf 1646665) (lf 1958123) (lf 3441021)) (node (lf 10551960965571011592206) (lf 62127843434569) (lf 811091) (lf 13423263816)) (node (lf 11879702671) (lf 1794139) (lf 3350935) (lf 11879702671))) (node (node (lf 4764803079) (lf 1441187619047702576) (lf 6913040483) (lf 3408215)) (node (lf 5704425477) (lf 647245) (lf 139104127590605) (lf 12215091228)) (node (lf 95119098552453) (lf 123709085573265) (lf 8389615675) (lf 123158187999296)) (node (lf 132503030849705) (lf 68725987057749) (lf 3408153) (lf 132503030849705))) (node (node (lf 9740205138888510980100) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3514795)) (node (lf 5838659591) (lf 6241755205) (lf 140203907735783) (lf 1490979)) (node (lf 15637815465) (lf 51132995510293) (lf 1720444884026638398) (lf 139652204838996)) (node (lf 12819292327) (lf 139103053766813) (lf 3211559) (lf 12819292327))) (node (node (lf 112711552966797) (lf 56630687948871) (lf 132506789404873) (lf 3285391)) (node (lf 120407060603027) (lf 5436465167) (lf 13577312605488510795824) (lf 1925288)) (node (lf 7315234853) (lf 122060287959238) (lf 141304224686305) (lf 2031723)) (node (lf 12685107355) (lf 53332690001951) (lf 3326271) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 35738356146207) (lf 193520556818524) (lf 3244363)) (node (lf 10134659219) (lf 12101424440460528091144) (lf 62129722662957) (lf 3359103)) (node (lf 123705863938193) (lf 62127843418185) (lf 2072825) (lf 15302312036)) (node (lf 16040452263) (lf 6241869851) (lf 3514795) (lf 16040452263))) (node (node (lf 4764917767) (lf 175926223011888) (lf 13134568226422340206660) (lf 3539287)) (node (lf 46732801122309) (lf 1679555) (lf 1957999) (lf 1376286)) (node (lf 1324083581831888902) (lf 123709085556881) (lf 68726792364093) (lf 138551351017536)) (node (lf 132503030800529) (lf 68725987057693) (lf 3522841) (lf 132503030800529))) (node (node (lf 92918464454789) (lf 125907840344261) (lf 127558852591782) (lf 3457381)) (node (lf 100065692762246) (lf 14027432133) (lf 140203907735727) (lf 12080971828)) (node (lf 876591) (lf 12544200348022960848916) (lf 140754602934462) (lf 139652339056726)) (node (lf 12282405033) (lf 139103322218701) (lf 3244331) (lf 12282405033))) (node (node (lf 113809185431687) (lf 98531217821735768159698950) (lf 132506789388489) (lf 3441009)) (node (lf 1286173) (lf 14027448519) (lf 132507192107217) (lf 17047027838)) (node (lf 15906218149) (lf 122060220711062) (lf 141303419248833) (lf 16913465468)) (node (lf 68723839311931) (lf 52232909938719) (lf 3440961) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e2dc868b0ca1 0xdb23c2c5330aa9 0x144c2aa47878696 0x1e2e34a865a8f13) (w 0x16d42d1863506e1 0xfdc3c7c0eb0f1b 0x1e4e1fb83708f23 0xdda3cac0b9039d)) (q (w 0x1a8431a4797882a 0x1e6e34a86928f33 0x1e7e2a0879d8c9e 0x13042a947a1883e) (w 0x41c05080fa8f47 0x4440fb80fc8143 0x1e642da40fd821e 0xdb2087c36d020f))) (q (q (w 0x102c16547a58a36 0xd2c1ad47a78822 0x1eae350869e8f53 0xa041bc47ad8d22) (w 0x2cc07147af881a 0x15043cd867c8f63 0x2c40e747b389e6 0x1ede28d82050f6b)) (q (w 0x53a3c9c0d50f25 0x1cda0a7c19b03ae 0x1cfa2bac5750ae6 0x15d62ba87650afa) (w 0x18a23dcc4370891 0x171a3ddc6350d42 0x4143dec5ef0d16 0x1a542fe41cb8396)))) (q (q (q (w 0x1f06350864c8f7f 0x17ba3e1c4230d3e 0x193c21047c58d16 0x167c32a84228f8f) (w 0x135c2ae47c98c06 0x1f3634a862a8f97 0x1f0431a47cf8c9e 0x166432784248f83)) (q (w 0x1a7c2ab47d18c56 0x19523e9c64d0b46 0x1efc2f646558cae 0xe8c0fa80f28fab) (w 0x7d6143837c81e7 0x18b21d1c5330aa1 0xd7c2e387d78d16 0x17c40e845c7820a))) (q (q (w 0x154a3ecc6310b3e 0x1f2411f47db8a66 0x1f7635085fa8f93 0x1a7c2d185fb0479) (w 0xd9a3f0c5530fbf 0x167c2e447e384ba 0x1f9629487548b93 0x6f428447e78a3e)) (q (w 0x178c3258622837b 0x5b23f4c1610576 0x1b7a3f5c49709be 0xa2400b47ed8a4a) (w 0x5842cb85e48fdf 0x1fc626085568bcb 0x5a3f9c6950bd9 0x15323a6c6dd0e9a))))) (q (q (q (q (w 0x1fde1f387f58962 0x18c43fcc6570be1 0x1f663ec835c8ff7 0x1ff632f86830c5d) (w 0xd9a3ffc44306ba 0x200612e83e50182 0x1a7a116c22d02d9 0x1f7c2ab469f8fba)) (q (w 0x1f463e883608fbb 0x1fba401c6570c61 0x12642a647ef8492 0x19963508664900b) (w 0x10aa29cc5390aa9 0x146c1ae480787be 0x178e2f181609013 0x141a405c30909d1))) (q (q (w 0x3dc1d3480d85ca 0x1f7e3ef87a2901f 0x1a5a408c3bf0209 0x1a2c34b47c58f8a) (w 0x20563e285449027 0xf943f1481783aa 0x206e0d3823e9033 0x8ec40ec7bf0d25)) (q (w 0x20860a386ea903f 0x18e2411c51b039d 0x8f231cc6a50d16 0x1a2c30a48258446) (w 0xa8c414c651104f 0x1a242c6482b8846 0x20be00185df105b 0xaec001882d0c3d)))) (q (q (q (w 0x10763cf841c905b 0x187a3cfc79d0a89 0x144422048318d12 0x20d61fa836a9067) (w 0xa7431586950c25 0x84c10a816c906f 0x16562cb85949073 0xd642cbc517087d)) (q (w 0x196e2cc862b0cb6 0x18f241dc7990d21 0x193420f463d8cae 0xd6a41ec6350b46) (w 0x151241fc3b9017a 0x1e7421248418a66 0x211629287009087 0x211e39c824f0e61))) (q (q (w 0x93c1b087cf083d 0xa1c1db871f0e2e 0x1f3e42280b907d6 0x18d438d87930d81) (w 0x1c6a2d1c6290b46 0x9b42d1835b0696 0x1f3a2d1c0b9076e 0x168e42285a30a42)) (q (w 0x1c44314c1ed0dc1 0x1c7c24d87268c6b 0x73c3ea823a8f9f 0x211619284248fab) (w 0x142417f84b50595 0x1c02424c2490a1a 0x168c2ad484b8172 0x1e7c20f45a388ae)))))) (q (q (q (q (q (w 0x21360eb855c8f3f 0x5f6286817d0a0d 0x168e22b884d0b45 0x75c427c5230e31) (w 0x208438c48518aba 0x115c42848538a46 0x141c0be84bc90a3 0x64c0a8814c82fb)) (q (w 0x64e2d1885082a3 0x8fc283c81d0a85 0x79437045a3840e 0x1e4606a879090a3) (w 0x3b42dfc5a10b7d 0x1c6c143871690ab 0xd6c1b0834b049e 0x6f60de87ce90af))) (q (q (w 0x1c0242cc0b30d69 0x1c0242dc14703d6 0x1f5c34b485d828e 0x1514289835a8faf) (w 0x166c2cf86970c62 0x215a2cfc5ef0be2 0x17be38f869b1006 0x2e41db82070a8a)) (q (w 0x215c38f46318a66 0x17be05c85ee90af 0x16362c7858d0005 0x150424c81bd0e21) (w 0x115429986310bde 0x1cb40a383b708ae 0x51c0f5885d0a42 0x166c316835a837b)))) (q (q (q (w 0x15140e786970a36 0x6f437f458f8b3e 0x20d2318c8530326 0x20d61a5835b0f76) (w 0x81c42ec8510dc5 0x2e431885330b1e 0x64c42981bd076e 0x143417084bc8c63)) (q (w 0x78437042e18a12 0x6f431887ec8a13 0x1c220c9c19310a6 0x163a0dec705049e) (w 0x1b7c318c0b9040e 0x216c2998509076e 0x14261db85330c62 0x1c0c24d857b0e15))) (q (q (w 0x15ec37148538e12 0x217e2d085f290b7 0x1f3c2cd86970a81 0x1c4442b857b0c5a) (w 0x126c2f785408b37 0x18b641781608bdf 0xc942cc86130539 0x1504385869308d6)) (q (w 0x1c0c42981bd0af6 0x166a381c3b70e0a 0x14cc38180b9076e 0x1b8a2cdc26d0326) (w 0x166c0a3870383ca 0x1ce40f686f08b37 0x148428482870b36 0x167e2cf81ce8b37))))) (q (q (q (q (w 0x81c05c87cf8a2a 0x1b8c36f86318c62 0x1d02417c6ff0ada 0x20dc1b048538ad2) (w 0x1dbc2358325049e 0xa723a8c7510efa 0x185c398846b064a 0x1cec1b0862f0b3a)) (q (w 0x1d442b68739108e 0x16742bd88528b3b 0x71405c86310b36 0x64c1db828704da) (w 0x177c0b0459d8a42 0x1bfc0a3872c8bbf 0x1ce6288843e8e63 0x160a30fc61f0575))) (q (q (w 0x153c29e841903d2 0x7a40f5885a83d3 0x7a60c985090b36 0x1a02284c81d0a91) (w 0x166e32985838d06 0x1a0621288290539 0xc94127875188d6 0x15a437486f90de2)) (q (w 0x9b40f586ff076e 0xc943a8476f850e 0x1c240de85690e16 0x7a43b787050e1e) (w 0x64c1db85210b3a 0xa720dec28704da 0x8c20f4c24f08d6 0x134076456982ca)))) (q (q (q (w 0x17b434a85b68b3b 0x1c2640481d08e0b 0x181427d85a10d09 0x1c3e05c81d08b43) (w 0x16ec30bc6830c2d 0x1dbe05c88588ea3 0x1df60f4875101cd 0x1ab240ec0830121)) (q (w 0x14542aa482980aa 0x211e3e685b6906f 0x161c001485386ba 0x51c37e45878b12) (w 0x6f428f85898e56 0x2e441a882e837b 0x9b43f68525076e 0x20be0a386ed028e))) (q (q (w 0x1d7c3ad85330bdd 0x18c439a856d0af6 0x14941db87070eb2 0x1cb22f7c82f0a42) (w 0x18c441a87110ada 0x17bc38083b70172 0x17be1368525105e 0xd6c383c84701cd)) (q (w 0x6f42f781928eb3 0x51c37f41938b12 0x162634585b8837b 0x17be07385b98bfe) (w 0x7ac370475b847a 0x54609581508ebf 0x1b02315c7bf0c55 0x147c0c947bf81aa))))))) (q (q (q (q (q (q (w 0x50c0a586e08327 0x20d60c98718905f 0x20d242bc1ed10a1 0xa7a0c9c1931042) (w 0x88c360429f8496 0x73a41ac23b1043 0x3b242cc5990bda 0x148c0c9485b816a)) (q (w 0x73c28a85448327 0x16642f6869310c3 0x17b62fe823a8b33 0x39c2de87f9039d) (w 0x1fe61fb86d08d27 0x218e1b887c10845 0x1afa432c75101d5 0x79c37e486781aa))) (q (q (w 0x79c36f48698e56 0x79c3f646df8e02 0x1a6c2f8886090d7 0x83c05e859e90db) (w 0x21be24d85408b3f 0x836251820d0a85 0x1aba438c4ef047d 0x66c2ae48738362)) (q (w 0x536025812b029a 0x6c41ae862b0479 0x1c6439386af0696 0x29c388871b0432) (w 0xb9c00b8091014a 0xce415a824b04c2 0x5ac0fc82e10f4e 0x20c28f852102ca)))) (q (q (q (w 0x4ac1c980e10462 0xc1c14885230aba 0x50c0f681530ab6 0x115c22a8151029a) (w 0x64c38e804b0492 0x156c207871c81c3 0x21340c9845701c2 0x6f439680e188ae)) (q (w 0x17bc11f40e181c2 0x536105823e8287 0x1c720a8c3c50b3d 0x1cc42b586ef028e) (w 0x1552070c19301c2 0x11020a9c4050446 0x19740e8816b8a32 0x1a5c303868b0be6))) (q (q (w 0x145c22441938d3a 0x2cc1e287a88337 0x7e62608550837b 0x1972130c3c506b5) (w 0x10341bb42e19026 0x167e204837688ab 0x1d322f7c0db06f9 0x1eec1ad45f381b6)) (q (w 0xfa4215462b8f0e 0x1cc618484e687d3 0x1e9e26584cd0fd1 0x19fa3d4c3a90855) (w 0x1444224467f8d16 0x204e3eb85468f77 0x1a2c32e484d86be 0x1ff63fe843e8cbb))))) (q (q (q (q (w 0x10ca335c6830cd5 0x10ba43ac335081a 0x150a43bc40907a6 0x1a0c32f48798936) (w 0x185633f86148cbf 0xa9233fc38106f5 0xd0c286487b864e 0x1654001487d88fe)) (q (w 0x8b6117822c8b2b 0xdea117c4370895 0x181c302487f881e 0x220619384fa8c0b) (w 0x220e13984370899 0x10140a9863906d9 0x1a2c33446398a66 0x1a2e05e82608cd3))) (q (q (w 0x173a315c34b0c55 0x14cc0a945cf8c0e 0xaec418860a82a7 0x10143c2483184b2) (w 0x13a624b84e8910b 0xa52271c49709c5 0x125c27242958492 0xa4e124829289cb)) (q (w 0x9aa148c2490521 0x91c134426b848e 0x1ebe1c387ae84d3 0x12ea273c49709cd) (w 0x125425c44bb892a 0x125624a84bc8973 0x53a094c1290279 0x125c405413d8256)))) (q (q (q (w 0x125e24b8730829f 0x129a254c48f0951 0x49c09f44a7891e 0x4fe120825a824f) (w 0x9ea12cc24104b1 0x90c13f425b8486 0x9f6121827c84f7 0x95a13fc49109a5)) (q (w 0x124426a42578482 0x134624884d0897b 0x220a092c1250269 0x59c424413588ce) (w 0x134e24887a682cf 0xa26ac5930005 0x1644001458b8b16 0x2762d8809c8007))) (q (q (w 0x5822c8c5db02c1 0x17840b045938bba 0x16c630d82ba82c3 0xaea2edc61d0575) (w 0x188c15d45dd8c42 0xaee31282ba8bc3 0x173228ec6870a39 0x1a8404e45cd8d42)) (q (w 0x147634a851c813b 0x16f22d7c6830b5d 0x181c2e545bd8cae 0x164634685908b97) (w 0x162a2d8c68d0b61 0x1a3c2c9458b8d1e 0x176e34785da8b27 0x17622e9c6890ba5)))))) (q (q (q (q (q (w 0x1a2430545d98d12 0x182e344860e8c0f 0x582001c6770005 0x19dc2ee41618cee) (w 0x16ae32585aa8bbb 0x18422e1c64b0b85 0x192c323460f8c96 0x135632584d48c23)) (q (w 0x17da2f0c64b0bc1 0x17e42e245f78bf2 0x17d62fc85f48b8b 0x5a161c2c3002d) (w 0x92400b4247848e 0xafe15f80168493 0x5a164c2c9002d 0x1c5400b45f98dce))) (q (q (w 0x5600a82ca802f 0xb2a005c00b0595 0x1b542fc40118022 0x5e36c80168597) (w 0x17e610282070d79 0x186e0e181c10c59 0x2c00880150e99 0x16642fe461d8ef2)) (q (w 0x2f410283c5047e 0x188e0a3845e8c43 0x18960d8849b1101 0x18b61a184890565) (w 0x156c2af81a30461 0x100c1ff85e08463 0x192e111872c8c8f 0x195e103820b0d69)))) (q (q (q (w 0x104433bc3350855 0x70c077809c8d07 0x135c0a3845a813b 0x182412b40ef8902) (w 0xd3c1a6882c84af 0x1a2605983608d0f 0x3b4346c84706c1 0x1a561f5837e8d1f)) (q (w 0x1fcc3e68809039d 0x163e3e7858e8d43 0x14e235ac04d012d 0xc8415d453987de) (w 0x127427946bd8632 0x1c561f8841e8dcf 0x1cc6247849109e9 0x16ca3d3c5bf0d09))) (q (q (w 0x107a001c0d90006 0x1c5206cc3ab07de 0x33c07345b38756 0x1e241ad47cf8156) (w 0x193c32687cd0f56 0x104c30e4789883e 0x20b6173807a9017 0xa92423c2810f2d)) (q (w 0x130422446158c2a 0xa1c3ba8849886e 0xc84212488184da 0x89611285549107) (w 0x1b3a35ac6b501d9 0x14cc43c488787fa 0xb9c01782689113 0x222e249854085cf))))) (q (q (q (q (w 0x17ca446c5370a89 0x6242a945f381ba 0x9041ac488f830a 0x19c42544891848a) (w 0x5d4254c48f0b62 0xcb42d886268ce3 0x224e1438376865b 0x156a44ac38306f5)) (q (w 0x15942af48978aca 0x222e247888a9133 0x22320b9c1730a91 0xfc226488d83fe) (w 0x6240c1822e9137 0xd841298686845f 0x1122448c89106b6 0x226a17cc2f905fa))) (q (q (w 0x10dc21f489b807a 0x227e078811a913b 0x22860c281870239 0x150a451c28708b1) (w 0x86c11d47398e72 0x61c44f48a583fe 0x5ce0ba8172913f 0x39a0bac38303e9)) (q (w 0x87c11e41f58b7a 0x22a629d8552914f 0x129a455c0150491 0x116a253c5e10ce6) (w 0x116a339c47709ae 0x22be26d88ad8296 0xdf2458c5f306f5 0xaba459c28901ba)))) (q (q (q (w 0x11430e833b04ba 0x211c1bb837d0826 0x17fc11d40458512 0x16e407648b58b12) (w 0x16ec30b82a4916f 0x22ee3d585549173 0x224a45ec2e1087d 0x207c42048bf8706)) (q (w 0x2106179841e903f 0x8ea460c4d70ab5 0xfbc2f045078a0e 0x162407148c387f2) (w 0x334136837e918b 0x3b43c18422918f 0xedc24d865a9193 0xa0414488aa8cb7))) (q (q (w 0x128c284823e9157 0x16c15945098412 0xacc01582ac80b7 0x233613582ac9197) (w 0x233e28a87ab0aa5 0x157c2ad81a309c9 0x1f7e29987de91a3 0xde614480dd06f1)) (q (w 0x1f72469c4dd02f9 0x229a46ac3fd0446 0x8bc11e48a78352 0x934252843e845f) (w 0xa74028827a91af 0xbe4211427b854a 0x106020825a854b 0x112212dc8410849)))))))) (q (q (q (q (q (q (q (w 0xa9417cc2f505e2 0x9fe33a827e854b 0xdda33ac3fb0845 0x2dc1b048418826) (w 0x38422d48d984aa 0x150a070c54f08b2 0xdd414848db840e 0x10ca1bac049060e)) (q (w 0xc1c14a48dd865e 0xc9c30a862491bf 0x144428b884c8c2b 0x1984401835e8c4b) (w 0x18942a3843f0a26 0x1896256850e8a8f 0x2136326879906d9 0x81c24d88bd0a91))) (q (q (w 0x2136426841e917b 0x13ea470c7990f0d 0xfdc42648e38652 0xfdc139886291cb) (w 0xc1c14948e7864a 0x1122474c37d06f6 0x2132475c4c304e2 0x962476c79f0a26)) (q (w 0x152212cc5870c12 0x93c34446099086 0x210e13983708d13 0x16d243dc05510f5) (w 0xd0c28748e191c2 0x23c6127836091df 0x23ce21b84650881 0xeb41f683511099)))) (q (q (q (w 0x21143ce854891eb 0x8fa3cec3bb0942 0x10ca0b9c20902e6 0x23e61c388f78686) (w 0x39a47dc68d01cd 0x1fec0e748fd8162 0xd0c1c3842a91ff 0x30c13183669203)) (q (w 0x24161a384309207 0xa0c22c49078aee 0x2f40e744e189c2 0x233646588cc9213) (w 0x23bc1a183870962 0x243619b84329217 0x41e1b7810701cd 0x1ef60e787bd0205))) (q (q (w 0x8f2487c51d0c6d 0x1241bd49118c0a 0x2e41ae491386ee 0x10aa48ac241048a) (w 0xce4216491787d6 0x91442980e69233 0x103c21548538482 0x6560ca850a9237)) (q (w 0xe9a285c409074d 0xa1c230491d8816 0x6c419384f8923f 0x1f0e3e18556864f) (w 0x25a490c3b70c61 0x24961a0892380e2 0x107a493c2830565 0xa4c1bb492987ee))))) (q (q (q (q (w 0x24b61a182b49257 0x8ea07bc0f70149 0x184157492f840e 0x232c172826a80c3) (w 0xcd446942e5855a 0x1182469c56f057a 0x11a4475446189ae 0x2bc05f859491d7)) (q (w 0x142e1e8850a9263 0x24ce19783390021 0x73a49ac22d0ab9 0xc3c272461b8c36) (w 0x5a410b41a5834a 0x22d4073421782c6 0x22d61278442861f 0x24de0a4828b08bd))) (q (q (w 0x1b5c36d81e70da5 0x38626b80e08da7 0xab236bc3b51105 0x1b6e125826d0626) (w 0x8ea180c3010869 0xb441e648838446 0x24ee18984229273 0x23ba070c47501c1)) (q (w 0x12cc2a6481b9036 0x12c419e850e927b 0xd9c29582e6927f 0x13441541118222) (w 0x1a0e2b7868285cf 0x212204ec0ad0139 0xb1c469484988ca 0x1161c18044858f)))) (q (q (q (w 0x1852284c1af0a11 0x15dc485461588d6 0x31c00380ca91a7 0x1bec03286b0818f) (w 0x1bec02e874c8197 0xeac1da82ba80bb 0x250609981d09217 0x156a12cc6d304b1)) (q (w 0x15bc48249438ace 0x10c41a18394920b 0x23840734945885e 0x15143eb826091c3) (w 0x18224a3c5150a36 0x11224a4c3250936 0x10aa4a5c43704e6 0x49a4a6c343071a))) (q (q (w 0x3441b6494f806a 0x254e139836e92a3 0x21e23e0c7c106e1 0xc0421748339066) (w 0x2556143859e8603 0xdb2030c26300c1 0x1e524abc0d507fe 0x35407547958382)) (q (w 0x108c168841e92b3 0x134e36984d292b7 0x162a2c3c6d30b0d 0x1b4c343458b8da6) (w 0x165636985948d0f 0x13522c6c6d30b19 0x1b4c2f144d58da6 0x179636985e48bc7)))))) (q (q (q (q (q (w 0x16422efc6d30bbd 0x1b4c2c945918da6 0x58636981608b27 0xa448c6d31121) (w 0x1b4c3f440038da6 0x186e369861a8fd3 0x1f52369c6d31261 0x24c611183fd106e)) (q (w 0x16524aec5dd0c89 0x2b408c811b0072 0x46a056c0bb0202 0x3c401cc1190072) (w 0x2b449c80af0da6 0xaec2d885c50c82 0x107c211895b05ea 0x19542fd85cd0922))) (q (q (w 0x11c445140ad8c06 0x8ec3a580ac815f 0x14ec29c87850aae 0x24c411183fd0aaa) (w 0xcb40d687e88177 0x245429187428203 0x8ec2fe80ad0f9a 0x155429d89310176)) (q (w 0x88c2ab87850a72 0x2e43ea40ad87fa 0x1aac302823a8177 0x1692056c223015a) (w 0x227a02bc0570b0e 0x13542c685e30b82 0x14e62ca82ba835b 0xf222aac0db06f5)))) (q (q (q (w 0x23822d2c5b10c82 0xa3c22f45c181aa 0x62426841498292 0xf1405e8860851f) (w 0x158a268c79b0fe6 0x60403c4641845a 0x1b4e102890880f3 0x98c1b38029055d)) (q (w 0x187c305827c8e87 0x218629987a284fb 0x154c3c2840109a5 0x24262df80e8913f) (w 0x10c2498c4a30fd1 0x2e42e0493987ba 0x7f410185e492bf 0x24ae489892a92c3))) (q (q (w 0x1502104c2090fd1 0xa4a4b1c535075e 0x13143f449658096 0x1c940f386f6898b) (w 0x1c960d787e88def 0x1e8a4b3c79912a5 0x1a9c43c84f5046a 0x1994335879b0cf6)) (q (w 0x14cc260849b0cce 0x25a605c86a0846b 0x25ae24f849d0fd1 0xd7245bc8b7047d) (w 0x93c350496d849e 0x162c2f4496f8172 0x25c60d9805300a2 0x10b2454c21d1151))))) (q (q (q (q (w 0xeb435e4973868a 0x16524bac41f0846 0x150a068c0d101ae 0x1fa2100c5370402) (w 0x14cc0fc49778632 0x25e60d7823883f3 0x10924bdc2750b19 0xb4427d497d876a)) (q (w 0x88410e85e292ff 0x13043dd87a2843b 0x2606288844a8f77 0x62e0c581910895) (w 0x1de2094c12902b5 0xbcc27c46f78dee 0x159c2af477985fa 0x177432283ca9307))) (q (q (w 0xae615c83ca8bbb 0x7524c2c5370a85 0x25124c3c2030262 0x11fc28749458ade) (w 0x7fc4c249898956 0xbc417d84f283ff 0x89629d822485e3 0x116229dc4c90aad)) (q (w 0xebc30f498589ae 0x87c2ef498b8782 0xadc15c498d8436 0xd7416b82588573) (w 0xb6c4bf425986b6 0x1de63bc83990bba 0x157a4bfc1c30b29 0x1bdc0b6422b8456)))) (q (q (q (w 0x20e637b883882db 0x8b20bec6f702f9 0x1bdc005422d8dee 0x4637b80108017) (w 0x22aa00ac6f70029 0x1bdc49a48ab8dee 0x24ce37b8932926b 0x5a320c6f70c81)) (q (w 0xaba37bc00b002a 0x12bc222498f80ca 0x2c00a82ca9323 0x265610385489327) (w 0x178a4cbc5150399 0x1aca4ccc1fd0406 0x265c2a2499b8416 0x12ae2558444932f))) (q (q (w 0x1582385c0b90e15 0x12244774561897e 0x267e06a80e6933b 0x1fa24d0c0d511f9) (w 0xc242ad49a3843e 0x269614a83070613 0x269e1a184890a19 0x8ea4d4c02704b1)) (q (w 0x444c949ab931a 0x1bde00886f69327 0x26b605580b70b29 0x8e24d7c4c90aa5) (w 0xb4414e4239911e 0xf141078812911f 0x125c22d48138d16 0x26c605986ba892f))))))) (q (q (q (q (q (q (w 0x1d8c4d9c3f70d9d 0x26de11186ce936b 0x1b3c31cc0d50c71 0x26ee20286ce9373) (w 0x18524dec2d70bb9 0x1c3230ac24f00aa 0x116a0efc1e703be 0xf4c30e44db89b6)) (q (w 0xcdc19f861c937f 0x98638382609383 0x1a12383c9b10eb1 0x5c427a49b18c0a) (w 0xc6413b88629387 0x128449849c587e6 0xf4c1f080149263 0xd663fe8358938f))) (q (q (w 0x2523fec5bf12b1 0x1ca20abc15902ae 0x3aa0acc1df03d6 0x68c41c48b99172) (w 0x77c0ac87009393 0x1c0606a86ce82b3 0x11124dfc3e1137d 0x187212fc4ad04be)) (q (w 0xd62256c40b0822 0x88411c4359849e 0x1e041a589b88473 0x27360f3872a9397) (w 0x26e63bf89b90f01 0x73a4e7c3390c39 0x1e6432389d18f4a 0x16d40d785e30fe6)))) (q (q (q (w 0x50c10d821f0b6e 0x1b3c06a830f01ce 0xf044dc856f0ef6 0x1d2c1a580b90c62) (w 0x191e0ac877f040e 0x18e61a586390d81 0x191c2b581e70e5a 0x1d8a323c647139a)) (q (w 0x191c0ac877f1242 0x7a630981e89373 0x1b463fc85c10da1 0x1c723fcc1e71371) (w 0x56449087f90c8e 0x26e61fb85c08c8f 0x191e32387f90e55 0xf1436987c51329))) (q (q (w 0x89c26387e88ff3 0x8344428551044a 0xf041d7879b0d52 0x1e1c31586370c7a) (w 0x89629980b9080a 0x1e1e1e083af0fd1 0x1b3c112c0d50449 0x15fc2b8877b0f02)) (q (w 0x15fe0ac874b0e7a 0x1d0439782250d85 0x15f42b585790e76 0x15f632381590afe) (w 0x1d9c3b082250d8d 0x1d1439b856d0af6 0x191c0ac857d0ec6 0x8942ba877e844b))))) (q (q (q (q (w 0x24a436742258c8e 0xd6c3e6864f0adb 0x1dfc1db834b0172 0x1b0a2bac159044a) (w 0xd6c3e6864f1252 0xedc0ac834b0172 0x7b432382250e7e 0x16344c642258aea)) (q (w 0x254c07787748aeb 0x16d44b787990eda 0x81c1a580e70b6e 0x56439487010172) (w 0xcac04440ef9396 0x1ac401d803700d6 0x16342d38627130e 0x262c2d88831023e))) (q (q (w 0xfac201836f128a 0x73c01387a50386 0x1a843cc85af03aa 0xea41e083af0fe6) (w 0x1d642db85b50b76 0x98435d86cf01ce 0x1d2c1a5836906aa 0x13ac3b180b9040e)) (q (w 0x272c0ac80ef0e02 0x73c20187a48077 0x6bc3f987990fd2 0x16dc2da821b043e) (w 0x354073830f0286 0xf041d786cf00d7 0x1d2c01d877b0c62 0x1cf405c877f040e)))) (q (q (q (w 0x56439e892102b2 0x1014470403b8efe 0x78c394408981aa 0x8ae115872881df) (w 0xea130c33b0a1d 0xcae0f3803b81de 0xcac39686390e21 0x1c841368984880b)) (q (w 0x23da2bdc95306de 0x1e642bd457d8726 0x1b0406a80e70b6a 0x7d22bdc0b90696) (w 0xb9447741f581aa 0x73c1f587a485cb 0xea43f987990856 0x39c3ac85b70b6a))) (q (q (w 0x3541c983430aff 0x2e41a586c10e2e 0x564103832b0af6 0x89601d8487044a) (w 0x8942bdc1e70e21 0xec4e6803b080a 0xebc03586c0844b 0x2e439386310782)) (q (w 0x1c440ac82070e26 0xec4e682250656 0x896490871c80d7 0x1c44195806b02b2) (w 0x1b443b2432b8656 0xcac0ac80b900d6 0x14e201dc03b03da 0x492035c27904ee)))))) (q (q (q (q (q (w 0xcae0e781d10406 0x6d60dc81b502d9 0x8fa202c43d09e9 0x26e43674539835e) (w 0xf441ef861c8b4f 0x189e0d888e28b5f 0x26f231cc2230fe1 0xd742e083ff0806)) (q (w 0x39c3ac85b70f9a 0xd2c07f86cf01aa 0x2e43a5803b0a7a 0x11f431145c182b2) (w 0xdbc136806b0eea 0x1e6404e874f04aa 0xf0c1d8896f0d42 0x23f438385b70b6a))) (q (q (w 0x1aec10286cf01aa 0x2e43a5834b0b82 0x56405c85a702b2 0x26a40ea41598e52) (w 0x169e3f987cd0d42 0x5642e0c5270ed9 0x78c39e41598076 0x17720acc72902b2)) (q (w 0x79c3934623863e 0xec28f81588c8f 0x13cc2cd84228077 0x15ee0f6857a8b37) (w 0xe4c38b46c790ba 0x11ac3bd46d18e3a 0x125c22f47078eda 0x3be07786fa892f)))) (q (q (q (w 0x26220acc77702b1 0x70c12c472f8686 0x1c140ea4259922a 0x1cde07c83a68e0b) (w 0x20e410a84df1269 0x1cee34f8836842b 0x1afa39fc51f0df5 0x1d162df8741933e)) (q (w 0x26623b0c49909ed 0x130c26247658356 0x1cee39d87d4898b 0x20b225bc4b70ed9) (w 0xbac03c4767805e 0xbae1c3895480f3 0x24fa12fc47f04bd 0x15e42be447f8aee))) (q (q (w 0x1cbe2bb872e8afb 0x255a122c2450d0d 0x119411a468786a2 0x8562b28214846b) (w 0x20c23d2c3c5128d 0x90c13e482d8482 0x20c6247893084fb 0x1aa41bc48f12d5)) (q (w 0x1244262406b8486 0x131639788d28487 0x252a397c7310ef1 0x83c268473188ce) (w 0x226059808889a3 0x3b23bcc0d511c9 0x56439f488580aa 0x267c36741598a3e))))) (q (q (q (q (w 0xce4197800a91a7 0x104620888dc91c7 0x1aca39dc73b0475 0x13243ee48e58166) (w 0x6bc0d585e491ef 0x1ea61f587a88bcb 0x43e4cf80d5021d 0x1bea47ec1590fcd)) (q (w 0x23dc2f149318a46 0x23de0fe8203043a 0x186a3c6c78d01cd 0x24d64c381d50266) (w 0x1baa47bc76511ed 0x1e0c073493f8a46 0xfdc06a84230f07 0x251e2d585e2928b))) (q (q (w 0x1d9611d87650479 0x6ac49a494b843a 0x255e111873a92ab 0x24d24b5c1af0439) (w 0x25ac11f49859332 0xb7c134496b8476 0xb7e00f844284d3 0x252c4b5815d1331)) (q (w 0x252e060874c8887 0x80c0ea8171047d 0x241e08f89069313 0x9d602882750f1d) (w 0x9d20f1c1e30df5 0x79c38c427581ae 0x26a60d7898c9317 0x1fda4dcc80f0029)))) (q (q (q (w 0x156422d49bd842a 0x79c37f455983ba 0xbc015808e9397 0xbe1a8836c8057) (w 0x4924e6c1b10d59 0x1fcc3db40218042 0x2c44d0810f0b6e 0x1fcc3cc89d0821f)) (q (w 0x1ede07385b70b6a 0x1543a749a18162 0x58c2b449d18d62 0x1c1638280ec8ad3) (w 0x2302432c8650545 0x3543db49d38816 0xc741de842493ab 0xf364ae83cc877b))) (q (q (w 0x257626182770f71 0xdac1b6803f04f9 0x89e1138556807f 0x9f624887310ee1) (w 0x4d42ed818d04fd 0x4fa09ac27d0e62 0x4fe151829d003e 0x16520c6c333124d)) (q (w 0xb7a13ec0b50152 0x24ea13fc85b0266 0x81411d42a38caa 0xcc419d800a85bf) (w 0x35c13c83708663 0xcce1a9895081af 0x1bea1b6c11f12e5 0x16442f3449190ba))))))))) (q (q (q (q (q (q (q (q (w 0x93c32d45db8366 0x79c37a45e788d6 0x1cc610385068cb7 0x1dc620781d90abd) (w 0x1dda42ec40f117d 0x1eb446d465b8cb6 0x1cc611187308f5b 0x39a493c82306b5)) (q (w 0x196c391493b8172 0x254623d84588cb7 0x10824b9c83b0a85 0xb74034442187f6) (w 0x2f447f868a85bb 0x23fe2b388d08d17 0x28c0fb810901f5 0x5fc050803083ef))) (q (q (w 0xaa412481650302 0xddc48984bb054e 0x28c0fb854d0a4e 0x6064d884f68143) (w 0x5b2154c9130525 0xa4c22d88af0256 0xdec1bb891301be 0x1534259850309fe)) (q (w 0xb1428580f90212 0xf44407842b085e 0x13fc0ed845a81f3 0x7dc06f854d0a06) (w 0x24ac1bd89130146 0x10bc21582c50a16 0x59429384bb07a2 0x28c0fb80fb0a9a)))) (q (q (q (w 0xf4421782c106f6 0x3e41a441098a16 0xb041628109023e 0x3e61e8842b085e) (w 0x56407c851f0eb9 0x142c050837a81f3 0xd0c28f86dd0eba 0x10ac21782c101f2)) (q (w 0x2863f3815907a2 0x3e628d81c30b4d 0x772034c94700d1 0x7940f1404b8096) (w 0x4ae14083768213 0x1bb20f1c24f1139 0xe1c09541f782b2 0x12642cb412b881a))) (q (q (w 0x1f343c5854d06ba 0xe1c20688dc8693 0x7de0fb86ea87a3 0x28225dc40d1219) (w 0x36c12344ff8812 0x6c073450381ba 0x103c4c1401b81d6 0x3b401988908a17)) (q (w 0x9122cbc8d901ce 0xd841ad8033003e 0x1132122c0e701da 0x6ac196444d806e) (w 0xc8437341a98352 0x1b7645d85fa8b4f 0x1b12373c2050159 0x2b2448c207015a))))) (q (q (q (q (w 0xe8409a48af840e 0x1e6433288d712a6 0x16dc2da82f30f16 0x111c3c780eb10ca) (w 0x4d61398467086e 0x4fa16bc2d7111d 0x250a09fc49b09de 0xea42a443a1881e)) (q (w 0x13be125843d06ce 0xa7617c82710539 0xd6a447c3e11231 0xa4c1bf434f869e) (w 0x5e0f3801686b7 0x22ee009800f0012 0x1d3246bc8c30439 0x236600780130012))) (q (q (w 0xc941db85e70f8d 0x112c02084488f8f 0x1e2c0b589408083 0x23620b5c1330fe6) (w 0x2400982cb1176 0x103c33f400f801e 0xd5e1ab85488893 0x8fa225c21903b9)) (q (w 0x201421f467f8362 0xb2c00b861c887f 0x3c16482bf0586 0xafe1a2898e802f) (w 0x2ae05580b709a9 0x117c22c819f09cd 0x187c30580408587 0xc942f381e88c17)))) (q (q (q (w 0x179e204891283d3 0x282402c56f1181 0x14441ac40a18ace 0x162a1acc5410a26) (w 0x62c11745418152 0x2c00b422f886e 0xce449980151177 0xc0421a840b1183)) (q (w 0xc061c9856b085e 0x233246cc0b913a9 0x265a46ec47b0506 0x1a2a486c7f30f36) (w 0xf1c3f4468b841e 0x24ce1dd84249233 0xc140464947863a 0xc544314305812e))) (q (q (w 0x145443c495387e6 0x217c34c81cd1307 0x126c47986630cbe 0x263e0f3872c839b) (w 0xf407549978dfe 0xf54005403d80a2 0xa3422a49b187ca 0x7ec28b843e88ab)) (q (w 0x1f343c5896906ba 0x10fe18b862286bb 0x10aa28bc40906f5 0x74a311c3350af2) (w 0x197c42f86991306 0x198e24d88f30cc6 0x204e28a851b1025 0x21fa4eac51f0b81)))))) (q (q (q (q (q (w 0x12d413047718ee2 0x22ac140800a93af 0xaf418188dc9157 0x207a46ec9510586) (w 0x8d4424481f8446 0x1b5c152860a9093 0x31600280c4854b 0xddc140828711a1)) (q (w 0xe1c2b5860b881e 0x1f7e11187de92a3 0x2272315c3f50c55 0x276e24d89d988ca) (w 0x21023c1c7830849 0xf409342a98552 0x14c028858c807b 0x1c3636f870c824f))) (q (q (w 0x155a17fc2ff0f2d 0x117a4eec3fd0446 0x139c1438471033e 0x103c47f419f89c6) (w 0xa9606c82a488e3 0x225a271c07505d9 0x107a273c4dd082a 0x34062489787fa)) (q (w 0xbde17b87e8818b 0x8f411f821f0411 0x231c1504209914a 0x231e08f842c8543) (w 0x190247fc3150ce9 0x68404147eb8fd6 0x2f4411883e93bf 0x193c3e6865910be)))) (q (q (q (w 0x1e2c3cd87389047 0x11ac279867d107f 0x140c0ba49e18936 0x2d42a0417584c6) (w 0x99c03782ec8a83 0x33c069857480df 0x33c069858c8aeb 0x87c10d859093c7)) (q (w 0x22b40d181dc8b23 0x11bc37d414b8296 0x26a411d41a388e6 0x1e92237c127047e) (w 0x1d720a8c151017a 0xad2239c75502b2 0x1fa23d2c25d0676 0x8ec2a4818505a6))) (q (q (w 0xb4e0b9888d047e 0xe8a446c11f1209 0x18720c8c7850322 0xb721d1c3cf07b2) (w 0x102c050417982f2 0xb761f189068143 0x254a0a8c20f02a1 0x57c0d448ad84de)) (q (w 0x13b409f41018202 0x57e05c835c827f 0x1f8a0d4c88b05a5 0x65c04142d38182) (w 0x274a0cbc097011e 0x204c345435d8ade 0x1a2e116855e89db 0xc42406c80d02f9))))) (q (q (q (q (w 0xe642a24311866a 0x103c1bb43358a6a 0x54c34f88828a8b 0x204e18e897c82a7) (w 0x1de03b84b505d9 0x5940b484e50c81 0x3406d835a82cb 0x12d6299886e86b7)) (q (w 0x244a320c20f0f69 0x103421647b5881e 0xe243b8486f866e 0xd2c4b647718ad6) (w 0xab417188cc9117 0x1f6428c87fe920b 0x1f661ee89028a33 0x1dfa3ffc88f1155))) (q (q (w 0x7ac36f488f90d2 0xaec35e89328dbf 0x241e4ba83f307da 0x25320c8c3f50321) (w 0x6c40a649138ade 0x95e2d882569267 0xd9a02dc28b00b5 0x5544ce426784ce)) (q (w 0xa2e17182e9125a 0x24a2171c7d70969 0x1a02174c3f70f82 0x21922d8c31504e2) (w 0x165409382750836 0xefc212468181a2 0x3ac06989ac8f83 0xaec30f812701da)))) (q (q (q (w 0x16cc40988ff0f9e 0x254e13682e89253 0x60e0c18189089d 0x231a227c0d506e1) (w 0xb14468497587ba 0x1ffe1c387fe92fb 0x201a012c02504ad 0x26bc25348078aee)) (q (w 0x1e142a982fd0fd2 0x154e036809085fb 0xac23c2c4151015 0xf64133417582ea) (w 0x30c06080168563 0x1e261fe87889017 0x2676209880f0fdd 0x205610783c51029))) (q (q (w 0x165a3f1c3d90fc5 0x123415a425b84b6 0xac43a18029050e 0x98c1c3833907b2) (w 0x37406d80168563 0x1d0e207868a8b2f 0xe9621983a50869 0x36c28182490559)) (q (w 0x91c15640dd81ba 0x145c4558011002a 0x3761c3812b01ba 0x36c2f785171155) (w 0x10244804247870e 0x140e1c687e2855b 0xaea2f7c17703a9 0x1cc436043f187e2))))))) (q (q (q (q (q (q (w 0x1c3449087108fc7 0x8fa4d6c1eb03da 0x7f43ca41818302 0x15cc1c484fe93a7) (w 0x17f428a885893cb 0x145446d48598b46 0x1b160a986c493cf 0x236a4f4c5330e61)) (q (w 0x1b143ab49eb8f8a 0x22435c46c58ea6 0x22639986c30e6a 0x1b0235cc83d06e1) (w 0x1b0e1a583b70ef2 0x83410081910bc5 0x193c326879b0f56 0x14cc45684230bc2))) (q (q (w 0xeb41dd832507ea 0xe4438b8325083a 0x1c7c24d87230e26 0x7ac38687270a42) (w 0x1c741fa872b0a66 0x18aa0c8c1e70e5a 0x64438c83b71096 0x1cb40f5872b0e3a)) (q (w 0xb8c478419183ce 0x1c6438b884b076e 0x64438d83850716 0x1c9c290871f0e5a) (w 0x7ac0f3872b0e3a 0x23c43eb83588323 0xe2c38b884b08d6 0x1b0c38d42018936)))) (q (q (q (w 0x81c4a442018402 0x8340f68710841b 0x80438c83910e2e 0x80638685210e3e) (w 0x50c18781ab0451 0x25ec3404229928a 0x7fa171c0b50152 0x39c11485b70f36)) (q (w 0x187c15d85f705c6 0x7b43888207115a 0x1c6c38b846b064a 0xeec38c83850722) (w 0x153c10083b7075a 0x1c4c0f5870d0322 0x148438f849b0e46 0x79c393871d0e56))) (q (q (w 0x8063df871a8323 0x8a60f387bf0321 0x7a43e3826d0d29 0x8a438d83850e32) (w 0x1c7439585210e3e 0x64406681e70e4e 0x1c5c1c5820083d3 0x6460f3819103d2)) (q (w 0x6420f4c8c30885 0xec38d41918a3e 0xe3c1c487190453 0x6460f387230322) (w 0x79c39589ad0e39 0xb8e0f3884f0a3e 0x1c7c299849b0fc5 0x7ac38687270a42))))) (q (q (q (q (w 0x147c39581ed0e22 0x21cc0a1435983ce 0xea418087bf023e 0xd2c27686310d6e) (w 0x148c38d87191096 0x81c1ac872d12a2 0x1c7c24d81eb0e1a 0xb8c28f872b0a42)) (q (w 0x79c0f687110e4e 0x21dc19f86f686b3 0x1c6c08f8455086a 0x54401d83a90d6e) (w 0x1c6430a86af0c62 0x148c28f852f10d2 0x1c34290871f0e46 0xb8c1ac871703d6))) (q (q (w 0x1c9c0c881ed0e22 0xcfc21a415183ce 0x16dc1d483488323 0x1e820f6c0ed0d1e) (w 0x1b82171c53507da 0x1a6c39c434982a2 0xd6631788030cbe 0x1bb4235824f1116)) (q (w 0x126c1c983890dd2 0x144c4f581ce870b 0x25b21c7c2070a36 0x126c235824f06b2) (w 0xe464f381ce86b3 0x17c435f81f50dd9 0x145437f81cf12a2 0xd6437488db1112)))) (q (q (q (w 0x81c05c849b071e 0xfd605c874083eb 0x1bb4143895111b9 0x7d434e85bf07ea) (w 0xe3c1ac86e908f6 0x81c1aa80b9070a 0x1c0c378893f0936 0x21ac29081510692)) (q (w 0x147c43441f58692 0x54437c81f5070b 0x1bf4490893e83eb 0x10762ca890687eb) (w 0x1c340a883f50dc5 0xd240f2851f03c2 0xfd618988ca8693 0x126c3c5879b1065))) (q (q (w 0x7d41a486ee88ab 0x79c377415182a2 0xf4c00541f58e3a 0x88c187434987c2) (w 0x1bac05c82070d7e 0x148c0f281e70dc6 0x21a40f0870d019a 0x1400380df0a3e)) (q (w 0x11ee070872c88d7 0x272a276c46b02a2 0x17c60a8852f81c2 0x11ea235c4ed08d6) (w 0x7ba276c1510be2 0xc3a01dc7230076 0x1c4410386c10c96 0x1c3442588690c52)))))) (q (q (q (q (q (w 0x153c06685250a3e 0x17c6291871909da 0x195c362876f0b1d 0x1c342a789c70112) (w 0x78421582cb0752 0xd0c0f381e50af2 0x1a722fbc0490522 0x1b1446d876f1212)) (q (w 0x23bc04486570932 0x134033808b023e 0xb041d2826b056a 0xa441a185f7082e) (w 0x784386854f019a 0x1240f381e50af2 0x36c16540678a66 0x21a402484d900ce))) (q (q (w 0x147c298845f08b6 0x13b423585230a42 0x76c0f3815108ea 0x206a033c1f50be2) (w 0x17f434e88db0932 0x81c29987f310be 0x1bb40a986be8113 0x21a4371870d040e)) (q (w 0x5440f0852f0a3e 0x1afa045c1e703ca 0x2e437f826b92ae 0x1b8c1f586eb040e) (w 0x1dc428f886906f6 0x148c033808b0712 0x7940fa81e10e1a 0xec38d408b83ce)))) (q (q (q (w 0xfac4ab403b8e32 0x21a4360837b040e 0x212c01d83890a3e 0x1c6431487110e1a) (w 0x544033847b0a46 0x22c3af808b03ea 0x1cb445786c08077 0x1c440f5870d01c2)) (q (w 0xec0a886e10c52 0x19c28f872a80cf 0x1d5a045c1e700cf 0x79437189211122) (w 0x22c03381e10e1a 0x54401d80e10a46 0xee045851f0dfa 0x126c103838f06b1))) (q (q (w 0xfb401740678172 0x2c4d88266805f 0x3860d887c88117 0x2c0088015002d) (w 0x20fc2778454802b 0x3f20a8c79b0936 0x93c37541e187ce 0x271c12441e58dd2)) (q (w 0x238c46542498692 0x1b8c4cd86fc84cf 0x23c0bd807a8523 0x4445d407b812a) (w 0x461f089c707a6 0x52047c11f0321 0x47c04788770976 0x64619f88c682f7))))) (q (q (q (q (w 0x107a165c4c71061 0x133c3e143498fa6 0x7f43ea4359862a 0x3ac0548126874b) (w 0x2e42db888487cf 0x11ae09380ea88ab 0x1c03281bf0251 0x37c09e81210ad2)) (q (w 0x21fc480855f0492 0x103c1bb88f90512 0x148428f82c70452 0x1b4438c86d90e46) (w 0x148c20c803b0e2e 0x79c42b856b03d6 0x4a60f3871681bf 0x15ac18084110021))) (q (q (w 0x1c8c11440118726 0x4a44a881e70e32 0x24aa06fc52301be 0x4a209ec3770612) (w 0xfa206fc0df0916 0x23442ad82bd0606 0x81c36f422992fa 0x1aac30288348493)) (q (w 0x79c390872d03f2 0x37c32383eb0076 0x15ec434824910d2 0x20fc1ab81ce8493) (w 0x1ee2180c7f30f36 0xf043c3824305e2 0x126c2a481ff12c6 0x147c124424388ca)))) (q (q (q (w 0xbc606f898e8493 0xbc429987ad0aa1 0x21a40f5870d07d6 0x12fc24c87110a3e) (w 0x21f20f5c9a711de 0xc34466862d02aa 0xc1e1a182bd060e 0x6640b1849511dd)) (q (w 0xd0c466817d029e 0x53c0cc81ea82fb 0x37c2bc885703ce 0x53e12484870076) (w 0x143440681551259 0x53c17241eb8686 0x14840f584e90332 0x15e4243803b060e))) (q (q (w 0x92428f83430726 0x53e094852301be 0x13d430781710439 0x160c020886111e6) (w 0x1a6417c87ab0cba 0x12d43d986910d2e 0x126c2608235086e 0x22f2020c53308ca)) (q (w 0xc020b8c43708ca 0x66624d879b1306 0x11944ec86db09e5 0x197436584c11092) (w 0x14cc24d88790d2e 0x81c2fe88830cfa 0x17f444186cc83d7 0x122c1c981eb040e)))))))) (q (q (q (q (q (q (q (w 0xa2c21541eb8076 0xec2bc834302fa 0x202210ec3930916 0x7540e78543087a) (w 0x7ac3f987cd0f36 0x7ae10385330172 0x88c441869f10c1 0x1da43b586c9046b)) (q (w 0xec290821d03d6 0x1b020f5c869040e 0x37c0f5421d846a 0x147c1788129029e) (w 0x148c4c586df0af6 0x4a612589d881bf 0x219c1b787450c7d 0xec37982730696))) (q (q (w 0x53c05c886a829f 0x23e1f0808e829f 0xe2425d88771326 0xce4204899283d7) (w 0xf441c38435085e 0x1aac33687ba846b 0x14fc2a686fc8493 0x78c0fd83a90932)) (q (w 0x1f343c5896f06c2 0x1b82145c0b908ce 0x196415242e58212 0x13042da85bf0cca) (w 0xf941c182d285e3 0xe0c481859685a7 0x11dc48f42f9912a 0x99e17582668603)))) (q (q (q (w 0xc1e24f89c30881 0x1bea0d4c3350351 0x1bea184c6f30076 0x1ea43ac430d8726) (w 0x1afc06a834b11c2 0x7bc05c87710dda 0xd0c29286eb0e1a 0x7aa0f7c8510a46)) (q (w 0x103431141eb823e 0xd5e19e8806866b 0xdbe20784e71326 0x65626f81950ab9) (w 0x1bac42889210dc5 0xdde37e85230fda 0xf962fe84650331 0x163a1f4c12710b5))) (q (q (w 0x104c1544411840e 0xeb43cf42a9858a 0x7fc3f4443d8a6a 0x8fc1178699035e) (w 0x22742fe86670cbe 0x7fe232849b02a2 0xc8e25283230c11 0x110637987df0d7d)) (q (w 0x32223ac0b11311 0x149438640c9838a 0x121e296870c88f7 0x85a0f8c1c503e1) (w 0x7140634217838a 0x122e0e2870a818f 0x2502062c1c50189 0x1c220e2c2551012))))) (q (q (q (q (w 0x63212ac01f003a 0x1eba24ac06508fa 0x766285847103b2 0xa5c06f803b03ee) (w 0xe1c1438544893f 0x11cc1c3860a894b 0xe143bf85290ace 0xad40ab848c870b)) (q (w 0x1ec030802b0506 0x1dd409482ae8057 0x1dec01584950616 0x24cc358402b8eda) (w 0x181432e86fb0056 0xe8c2a4869d0d2e 0x140c1c6842d0752 0x82c3bd876d0936))) (q (q (w 0x24ca015c73d0d76 0x1aec10581510bfa 0x51c2ac40618e7a 0x10ac1d380a30e52) (w 0x98c1d1861d0e9a 0xad40c6805b0df6 0x140c256838d08c6 0x28c22582de80f7)) (q (w 0xe9c131874d090e 0x187415a805b028e 0x125423e87290746 0x1ec0a885fd0df6) (w 0x1db428184ad071a 0x246202dc73d0416 0x257445281310316 0x2c433182df117a)))) (q (q (q (w 0x98c45884870eba 0x18741b383970496 0x1d2c3bb85030746 0x17f43948667086e) (w 0xe343ba846502a2 0x7fa03dc73d0416 0x1a642a483c70766 0x82c24d89d90cbe)) (q (w 0xa1414089a48147 0x92c1b382af0852 0x1dd403d82ef0146 0xac09086cf00b6) (w 0x1dec3a58777071a 0x14ac3b68503095a 0xae1c2873d0d76 0x121a02dc0850195))) (q (q (w 0x1e6c2a185150c82 0x1ac449985fd0fe6 0x82c3b6849b00b6 0x60202dc73d0d76) (w 0x11943ba8459097e 0x6c403082ab054e 0xd141d186b106ce 0x16c0158313065e)) (q (w 0x126c1c686bb0416 0xe143bd852b0eda 0x24dc164402b8e7a 0x1dd4270861d1372) (w 0x1e2c0a889d908c6 0x126c33f86fb0bfa 0x1cf41b3824b1206 0xe341ee836d0d62)))))) (q (q (q (q (q (w 0x121a02dc503095a 0x1cf4015805b040e 0x1dec295876d001e 0x12b4115402b870a) (w 0xae01585710a06 0xec114405b8a46 0x1861c9856b0a7a 0x1baa03dc32f1181)) (q (w 0xa4435f86ed11b2 0x1841f5840f0a7a 0x18614b80df10d6 0x18414b80df0dc1) (w 0x1b8a042c38500b6 0x19fa051c29701be 0x1be437886ad07ca 0x1fb437582070de6))) (q (q (w 0x214008811f0146 0x16c14b803b01be 0x19fa042c6fb070a 0x28e10381b110b2) (w 0x14540e787c50485 0x19f433381cd0262 0x37e10384650332 0x1764071894f0899)) (q (w 0x1e5449a85df1136 0x37c46d869d10be 0x2e424d823f0356 0x17f40e68131086e) (w 0x11940cc86670b6e 0x273c21a40df840e 0xf441c389bf10ee 0x1d3404f802a8253)))) (q (q (q (w 0x103c22487b51226 0x27e481894a8057 0x4c644e82e10a8d 0xe420abc383108d) (w 0x1d720c5c7f30f36 0x6361f5840f021e 0x1d3c071809d024d 0x1d7422488bf019a)) (q (w 0x6bc4c6818d133e 0x8ec0a685b7071e 0x124c058818b0bfa 0x14cc3c0874b0bd6) (w 0x1a742a483bf0ec6 0x1d54102864110be 0x1f2a04ec5150ff2 0x86404e877b0ade))) (q (q (w 0x2c40c585fd0476 0x1a742a483bf0ec6 0x81428a864110be 0x1d7204ec5330f02) (w 0x15bc2af840f133e 0x237c12e82be831b 0x6661c6840f095a 0xb4157802b0529)) (q (w 0x139404881630ece 0x3140cc8563034a 0xe3402d83450196 0x1fa417788eb0e9e) (w 0x1bec33f81af0d62 0x2743ba818d0ef6 0x86433385b701fe 0x8ec0a68185034e))))) (q (q (q (q (w 0x124c058818b0bfa 0xea429b85350a22 0x14cc3c0874b078e 0x1a742a483bf0ec6) (w 0x1d54102864110be 0xae36785150ff2 0x207204ec40f1225 0x148c39e40c582c6)) (q (w 0x1e044ab86ce82c7 0x148c05385f9031b 0x14a4281816305a6 0x155412383eb081e) (w 0x4241c38013090e 0x6d406284b88027 0x594014802d00de 0x3c00b82b10242))) (q (q (w 0x217404e82f9085a 0xe1c459852b081e 0xce400981090256 0x1be29185030a52) (w 0xb417684990e61 0x1dfc367874d0a66 0x148c243806f0f02 0x14a412e850302c6)) (q (w 0x4241c388b30672 0x5942c0406f8026 0xad409080910a0a 0x10ba04ec42b085a) (w 0xd140b281210b02 0x5a4041809d0686 0xe9c014802d01f6 0x14a400583670812)))) (q (q (q (w 0x2429187d904c6 0x42409583871166 0x22cc00b806f0026 0x52004c013070e) (w 0x4ac037800905d6 0x227a004c5230e52 0x4ac00a400b8a66 0x2600483d9079e)) (q (w 0xdfa009c159111d 0x249a014c37d084e 0x10d2016c7f30f9a 0x1662037c8750b5e) (w 0x38a04ec20f077e 0x12402540c58226 0x1a6c32a856c8093 0x26cc3ae404b8a92))) (q (q (w 0x42638087b681f7 0x1e64332819b06d5 0x44e1f984c304ee 0x16f432a801b0839) (w 0x1bea06bc63d01ae 0x16920acc6ef06ee 0x10aa0b1c401080e 0x2734412416580f6)) (q (w 0x1afa0b4c11f0d7e 0x66e3d581998c72 0x1bea0d2c5210df5 0x2e444241b58ad6) (w 0x82e110853a83ff 0xa4a114c31709e5 0xe24115c59f0bce 0x91e0d584f88487))))))) (q (q (q (q (q (q (w 0x1be435681b10881 0xec1c9857d06da 0xc9a12ec8510dc6 0xb1412142778f4e) (w 0x17f416f42438076 0x1b844358205005a 0x1b8c49886eb0166 0x2144371822310a2)) (q (w 0x36c1bf40b38d7e 0x24c40a786ea8507 0x1ba437d86ed0dc2 0xa163f686fa829f) (w 0x912149c2191131 0x6a2122c361059e 0x20e20d4c2f3040e 0xcec25887f7032a))) (q (q (w 0xa5628f8376832b 0xf8448b42a78df6 0x2e4103817d12ae 0xec23d84850af2) (w 0x24c437581a50df6 0xd0c1c382e50dc6 0x1cfc37e82a70dde 0x1e5a155c6bf0dfe)) (q (w 0xf4c4c982b19156 0x103c2b7842b07c2 0x1bbc1c383430556 0x212155c6d5054e) (w 0x24142468011021a 0xf841e988ab1126 0xaac0d289310daa 0x46207838705ca)))) (q (q (q (w 0xe1c00881b50855 0x6d44be4011881e 0x103c008807b05d6 0xa5437740118556) (w 0x4637d8011010b 0x25ac18388a90421 0x181433d86a70bea 0x19ac05c86bd1186)) (q (w 0x109420f866d0cca 0x36436b82a504b6 0x119421b82f10982 0x1fa2086c78b0f9a) (w 0xfbc1fc85a7060e 0x6642c1822f1152 0x194c30286650f56 0x1b9437a86590c9a))) (q (q (w 0x6943788465086e 0x91c3f441998982 0x108a0dac3f90836 0x22a40da820b12ee) (w 0x19ac33d86a7060e 0x1b5c152810d0cca 0x1bd43c5819901b2 0x10dc49886eb0dca)) (q (w 0x13040d286f108ca 0x193c33382a4821b 0x10dc23284c1021a 0xec1bb86f30a7a) (w 0x1bc437286f50df6 0xa5c1b480ff034a 0x4437f82ab0df2 0x43624889310dd6))))) (q (q (q (q (w 0x69437884650611 0x236c14241998df2 0x1bc424d82e50dc6 0x14cc15586f9034a) (w 0x9720dac0110dfe 0xec37981f907d6 0x18143d581690df6 0x1be40da869d0d22)) (q (w 0x1b8c08686ef0556 0x4437f86fd05ca 0xea40208308836b 0x1bc437a86fd036a) (w 0x1be414b8369034a 0x1b8c00886ff0556 0xfac0cd41b585ca 0x1ec0b4842b0bf6))) (q (q (w 0x15cc4f286f3046a 0x4437f86f90076 0xaac17286e3070e 0x43437781b507c6) (w 0xc9421f40118df6 0x142c4e4854c821b 0x5a61f185670742 0x1bf205fc0bf0389)) (q (w 0x1ba4375851f00ce 0x440d286f11262 0xa1437d88510dc6 0x1bc423383088337) (w 0x11520dac6e9034a 0x79437486eb0516 0x1fb40d286f11262 0x1be42bc81eb0d5a)))) (q (q (q (w 0x4415386ef0336 0x21c11f40118df6 0x460088308810f 0x5f20cdc53f06c1) (w 0xec2bc8485058e 0x5f4205842a838b 0x5f61a182c107a6 0x69449881c51325)) (q (w 0x10ac0f78416838b 0x5f40e282bd07c2 0x6941868343090a 0x1bec2bc803b03ee) (w 0x53a0bec0111262 0x37c3f6414f8022 0x69437886e50dea 0x1b8c01d86f30026))) (q (q (w 0x24c437586fb10a2 0x5f437c80110dda 0x440fb8159029e 0x2f443540119262) (w 0x4435989310dd6 0x53c4338758829f 0xf141a586fb0dc2 0x1acc49886eb0026)) (q (w 0x18437f414f8022 0x1bc437a83c50082 0x1acc49886eb034a 0xec379814f0022) (w 0xa5c37c88510dc6 0x8141f5826a8083 0x1f52030c0110d66 0x220c11185fb119e)))))) (q (q (q (q (q (w 0x21ac26082050d7e 0x10437e849f0dfe 0x239437c803b0de6 0x4435989310dd6) (w 0x21437088510dc6 0x24c447286ea8083 0x126c09840858022 0x147c37e8291078a)) (q (w 0x66402081e5010a 0x1bac0d286f10df2 0x1bcc00886b31262 0x1b4a020c8510076) (w 0xd7c28d8513102a 0x1fb4098c86d1006 0x1acc37586fd0522 0x79442886e30022))) (q (q (w 0x5660d286f11262 0x5641b780b30dfd 0x90c1c480110d66 0x2ce020814f0dda) (w 0x78c14e8671047d 0x1e2c33286170c06 0x16dc2da85bb0b7a 0x10dc0f680ed03f6)) (q (w 0x10ac03087ec82b3 0x1b940ac8829068e 0x1ba427588510dc6 0x6d40d286f103ca) (w 0x15e41e183b10752 0xf1437e836f0dfe 0x1acc49886eb0166 0x90c1c480410022)))) (q (q (q (w 0xec379814f0dda 0x4449886eb11ca 0x12a42d986be80c3 0x193c0f188b502ee) (w 0x18bc3e6831d0cbe 0x16c404288f10fa2 0x1bbc1bb83b90a7a 0x1ba40f281b500c2)) (q (w 0x1acc49886eb0dca 0xec37984370022 0x10427581a50de2 0x15e41c581ee80c3) (w 0x1bb403082950dde 0x1ec2059c041029e 0x75449a843b1136 0x1bfc04485330472))) (q (q (w 0x92c496804d0166 0x17f42db86670d46 0x15e41e284d10262 0x21437e829108f6) (w 0xa54242851f0dde 0x10dc02080610716 0xec42886f30dc6 0x69437886e50dea)) (q (w 0x4435989310dd6 0x592008c14f0dda 0xe1c20785670142 0x4600886fa8083) (w 0x1d72030c3df0fe9 0x1872042c74f1086 0x52400840898812 0x1643a640a188c6))))) (q (q (q (q (w 0x69c046801100be 0x2ce0ef8010811b 0x19943d589810f45 0x4e400841498982) (w 0x53e24080108273 0xdb20acc4771145 0x51c0084165870e 0x5f62078804828f)) (q (w 0x420ccc46703c5 0x2e434941a583ce 0x2f605e8130836b 0x42098c4790021) (w 0xcc415741c58912 0x78e295876c83bf 0x420f2c4690ee9 0x13641884145828a))) (q (q (w 0x1862bb806083cf 0x246a0f0c2c103c1 0x56c00841eb8ade 0x7be127815e82b7) (w 0x22a0dec1bd0025 0xf840c8408b8186 0x64601d88d08187 0x13120fbc56f0e85)) (q (w 0x123c25341f98012 0x84612082568417 0xb2a012c2410049 0x81c0c5422f8992) (w 0x8d61d682e28317 0x4fa070c32901c1 0x2dc12a413f8942 0x2f610780bc816f)))) (q (q (q (w 0x420dcc1b90021 0x4dc00841bb8376 0x8e62418010826f 0x42120c47d0021) (w 0x55400841bf837e 0x6de0db801082ab 0x42032c0650021 0x164008405f80be)) (q (w 0x5060a0801080b3 0x4209dc13b0021 0x123c17e401180c6 0x91e1d6871480c7) (w 0x117a12ac0cf024d 0x66c4b74257828e 0x1f3405c824f0332 0x740e841998f16))) (q (q (w 0x56a074c0b501d2 0x9620cdc1470262 0xd3c26a41d18a36 0x146c2e340ab8156) (w 0x7400f80190396 0x6ec0db816c8033 0x1dfc103818c803f 0x2262068088836f)) (q (w 0x24ec06980cf0359 0x14a43aa80bf01b2 0x217c3e68655104a 0x1aa430285bf0b9e) (w 0x1d2c3bb86ab0d46 0x7f4457877f0446 0x36637380ad0406 0x1d6c21188a105ed)))))))))) (q (q (q (q (q (w 0x26f20d6c11d0b66 0xc644d141cb8aca 0x16d42e68423035a 0x39c2df86590b66) (w 0x9661c48334835b 0x24a114c4c30451 0x1cf2021c0970086 0x80c4bc425b81de)) (q (w 0x9ae4d8890284bb 0x9ac42083d51339 0x3d4052428582ae 0x9041438174814b) (w 0xf0410f872481eb 0xffc0e0830f0286 0x6d405c84110806 0x5d610380d511b2))) (q (q (w 0x104c1eb87370461 0x8c609b815a836b 0xa2e098882f09b5 0x19da130c1c504c1) (w 0x24f43454291881a 0x12bc0dd850e852b 0x714163429d829e 0xa9e26a8764854b)) (q (w 0x9b416b42ab8aea 0xb062f282ba857f 0xc5421042098412 0xf8c18184308593) (w 0x103c2b384710742 0x1c403f80148597 0x52021c043012a 0x10e021833f066e)))) (q (q (q (w 0x1fe0d780530ae9 0x139c0da81950029 0x2fc26a40958aca 0xc6433a40bf9332) (w 0x15c45385de832b 0x2dc3e780d313c6 0x104c1eb8294836b 0x139c0e58215002a)) (q (w 0x24540da41cb8aca 0x6d605c898913a6 0x47c15983d30ffd 0x3c1a2806506da) (w 0xac400a4065870e 0xe1c00783e107a6 0x856207856f1202 0x16cc40988ff0bc1))) (q (q (w 0x187a14ac21b0bc6 0x3344f1837f057e 0xace02a89708563 0x16602c805f002d) (w 0x82215fc15711a1 0x33c1554209914a 0x2594023837e8557 0x1fbc40088aa808f)) (q (w 0x55c1c1826b050a 0x15bc09e4157801e 0x4f61c0800902fa 0x1892167c14708c1) (w 0x26c07842d7829e 0x1112078c11d0236 0x89c3f4411b8276 0x7041d2411d89a6))))) (q (q (w 0x232412a81ac844f 0x6ac16085df07f6 0x6b619283b50756 0x162412ac6551251) (w 0x6b216fc5ff0c06 0x1d2c16f823d04ba 0x6b605c8227034a 0xa5212ec1a50d9d)) (w 0x87c05c82df1312 0x16fc32c85b70fe6 0xa5605c893b10a6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994340227052891329839108),(4,123709488275657),(5,63473212974265539158703144723340951583),(7,163),(8,13490004101),(9,8322211925),(10,14631420108),(11,9798992004),(12,227806659116024777021059047429),(13,18790662149),(15,132503634845858),(16,1315106069726666765),(18,262470492258846274375459053589),(20,1157548813722370198),(21,74958013056127568376668189),(22,15384998935372755279892),(23,1540284404982276118),(28,10551960982613777399815),(29,2040039),(30,1324212226974138407),(31,56826647007791321735487001621160362056),(32,9408979012007419896009),(33,557138910629564697202163515527),(34,77078171670978891817230471),(35,69521425950597087591981191),(36,109414159147143),(37,74958012988567528464375868),(43,21763099804354644795244548),(44,9799082121),(45,9408920465211794202772),(46,1117003218305491076),(47,9731907717),(48,1139543211977056444),(49,4259615217133407014784872632749628052252082220),(50,70125999572398989697589393),(51,37783101282028116576313397),(52,262466260059102798556430442500),(53,262474421489161483201370275844),(55,5192923331156999191128809966010528),(59,72845898136035275568423069),(60,130302598054029),(61,123709689569481),(63,18777495556639119191880857950632468489),(66,103372308125991632708026390),(67,11806281034482084618249),(68,1117016417613045964),(69,8043753310768690602117),(70,74959304431815865608011825),(71,9445746394416463192209),(74,5172640919436767997587841350910109),(78,15385147560757058314260),(79,614084758375580238029186572422),(80,127008022519913),(81,37783101313542317509083153),(82,842259452048605331),(85,122416283436329225825599492),(86,4685909879624235917343),(87,1071983720276877513),(89,1499188),(91,12545173125540526235653),(93,3136239260595290284082),(94,37782326446710080351412253),(95,3791545929240572208237919471444606029438009350),(97,8302034751047588880529),(98,10330460425098115579912),(99,116558702747701),(100,954845044417790005),(101,136352931848208),(104,1842020080779714564),(107,583945313115939302248051153675748200595474),(108,7768776934845196772956358098460703),(110,4706076166052303528145285402607748),(111,2535581006945672002912686948491317),(112,4169401061503622676497),(116,11364455386441161293829),(119,2031809),(120,5801467373239612149856075113529358),(121,1270082716897075218),(122,571993588077164205907767476360),(123,986374640124461203),(124,69288037731720674820661510648021286918),(125,136353803935839),(126,66498963579883003948712076),(128,152464114477142015958780081212701322723377),(131,391858252255772692),(132,9150008446757693202452),(134,2515298597341651348065471051612188),(135,3468379734762661863453),(136,544758907139040309621623595156),(137,124825760307802113252712527),(141,1062977070777794693),(142,4259615213976105121872004117032728697103548447),(146,1315106069726666756),(147,1787969188669833225),(148,77380403053824954267336861),(149,123709488226505),(152,16175145191),(154,20937876512142583823452369077993127944),(155,11611185285),(156,15369347237),(157,15369281669),(158,9408924968812025667797),(159,6653432572926306143529196893814833),(160,12282355879),(161,292766964349321236),(162,12282290311),(163,15503646887),(164,124826276857169123924754470),(165,1044962119425319062),(166,1441220604597764125),(167,16175145189),(168,8458299659200478544801664596746300),(169,4686035992508765798431),(170,1450121),(171,9408807868623234850973),(172,1085498367583903945),(173,1044931881714614408),(175,8458398706495535807934371929292853),(176,1806001728584532012),(177,21103644606216729521894477578664927260),(178,68010268698601747129802897),(179,633898146676441616215547707565),(180,77078356115907128467931293),(181,126034501659974902866935813),(182,102266259734690),(184,309519165776233375327597371445),(185,14020966716625669070893),(186,2535581006945081635034288777240607),(188,1207024624592855044),(189,77379554481080116186423441),(190,1148550411634614487),(192,34156213174242234870497328),(193,13208337187766832341039),(197,15385147566805177770004),(198,76775939553963615659139092),(200,9445881520549575508174),(201,115154169283443240294711316),(202,1585329197751590943),(203,62871743399174749788635270),(204,126035128844769811512238133),(205,8892371075659052908680),(207,76775645059170552631640265),(209,15638257893),(210,2039991),(212,7708107968795214563182757821292597),(214,249105470081743023657254988957689879896095),(218,3791562296360821910171569459154350048150741001),(219,76776087821486491204755476),(220,11879686289),(221,16174686381),(222,186922815889437),(223,16174686353),(226,16175145161),(229,77078356138419626899161245),(230,37783101291044111051563044),(232,6896266878941755256873348539400196),(236,631425893449107672498221686967),(239,596752993362621062023832731781),(240,76472121976357778191696012),(241,16644743268),(242,1117019159009239113),(243,72846304040975437431095438),(244,53171695977222787670108087562583679029),(245,77077913344507014826090704),(246,5192923313018056930514794256171016),(247,8458398706495535807934371929333813),(248,136352328237109),(250,16711942240),(251,77077913344504263832076450),(252,626470506219336878835113705648),(255,1261054629807300625),(256,14362787863),(260,53171655412403580108436261442482085919),(261,277331515718263861816842534956),(262,309519165702428384634585227317),(264,262470492258846274375459053572),(266,9408924968811555791005),(267,1135012671898640437),(270,55010810828472432416268348),(274,8264961068879242076213),(275,292768064599400468),(276,111225344855152483705151561),(277,69521536649081426923864264),(278,1148522920622260386),(279,314474553079813667132507963450),(280,8560081978854546145413),(282,563009333559517271),(284,15638241481),(288,15638257865),(289,1121520016971981000),(290,841883855432555732500457570324),(291,1585335794821455903),(292,130568674500338612504674366),(298,1062237182425375939430101565471),(299,127558852591799),(300,9187564039927376830671),(301,2031680),(302,1499166),(303,1085493418036633764),(304,9445818463005617758384),(307,574474001996506921287833665669),(308,1026935627428962436),(309,7969952819826344042629),(314,51682885574663),(315,84931208287541496396652561),(317,6653437518339196800118881595760708),(318,1842008535035191302),(319,107604728590813167058591749),(321,999917328065290387),(322,631415616694129672019758039197),(325,16175128751),(327,13503521126143398363185),(328,77380144799410672119767247),(329,1148557009375445055),(330,2150175604047065612925984575840278),(334,1153054011127627949),(335,12101951365465422479368),(336,812155769086766438446113415176),(337,235859270705246),(338,77078319244938629124579529),(339,53171412006145085557790430008010915844),(340,9408875425917187055816),(341,435580207154340540889087120707049970778116),(342,77380144799410672321093833),(344,29963259240660996654896361080019970731302411493380),(345,277320634131324067962964557833),(348,12839492374438441771036),(349,15053020595190753755202),(351,633902377990588238713339945161),(352,2292174755704676234238833057022001),(353,9372026980913873797318),(355,77078319244940828349309135),(356,12986944727638216351775),(357,631425893449107672498221351069),(359,9408924972660920205495),(361,7933059331129169125523),(363,9445818459157528420528),(366,9335137992517186986129),(367,97020208170713515693719583),(371,41409546681469227091173446),(372,3579082729298824781846),(383,1148536666665394383),(384,8892402627247341117606),(386,7637744768020833730696),(391,292768064666255380),(401,37782658542159797596684305),(405,762659319474267695125717221380),(406,2271892346101135253292025345753104),(409,188022797295635),(420,4685968444013859799102),(427,9335137992517187469517),(428,38386973864496576531513391),(429,69521425950597087592112275),(430,1148550411634614491),(438,68010268698602296885616785),(442,122608969900183),(444,8191327264457543311495),(465,1117016417478811854),(478,1585320400316342301),(486,2515281262251981731506388558430236),(499,119996218102232283177205781),(500,119996218102232283177172997),(504,1010191112170186327141122588703),(506,8560262138234951213137),(514,911158025127196121707256872997),(542,563003286044237884),(545,122113314269304002955452469),(548,1148541614467752086),(551,1540282755446259743),(554,1873544179129688081),(560,9408924972660920205478),(565,14647975842557651501074),(567,53171412006147201214881758404531077129),(569,139104865665236),(570,11807303351597028188189),(573,2039860),(575,9335137996365679403184),(581,1080925488924762133),(587,9372026980913873535142),(594,1148544913673740489),(597,9335137996365947764900),(598,1148554259522642124),(603,1139547061073059940),(606,13503584176538181550126),(616,1878069769794920477),(617,314470321470415540720478142508),(618,1823994134176776196),(625,71334740861516989099909253),(639,9445872500154771898583),(641,1013427027905683604),(643,4612235516959917588540),(644,563012082002829357),(645,1148557008301646014),(651,1013430327178879126),(652,257522056684620191652699734036),(654,1878068121400131634),(668,1441214007528095789),(672,1769950940997263366),(681,62870636581019528467644549),(682,999917878961954963),(688,1153061707239112815),(698,262463238002884740210099412996),(703,348486532645937921087797439789538870476820),(705,3481969),(707,1751936540138848260),(708,3449113),(709,1769950938648330244),(710,1787965337157812228),(712,14352044306644888551455),(713,1769972931565568044),(714,1842008532686258180),(716,15385147558008749203476),(717,34156213174255431157792848),(718,18791604244),(719,1013430327178879174),(720,11843318661460032880688),(721,4612235516959917514800),(722,2150173130585465956269840052797468),(725,3318029),(729,1585320401255964703),(732,2629913),(734,3514649),(735,3547417),(736,16980574308),(737,3318043),(738,3350811),(740,3514653),(741,3547421),(743,3547423),(745,3252517),(749,33853833920188962826453008),(750,2515281263158786803703400460992540),(751,1783483730447679532),(752,14942340130748496445506),(753,1819512527466643500),(758,228702781161532),(759,11363685274753373151252),(761,1117010917370028164),(770,3547457),(771,3252549),(772,4612172460519632535612),(776,3318109),(779,3481929),(781,51177427936563469212387987540404125700),(782,136354073264332),(783,14610298737421724516418),(784,4612068860133399461917),(787,111225344855152483302383633),(792,563000536660975669),(794,16711598144),(796,115457101755155197461012511),(800,1387177408264028189),(810,3514721),(813,107),(815,3481957),(818,3383655),(820,3449191),(821,3481959),(825,1148550411634417830),(831,1441214007528095761),(833,9408924968811891458255),(835,188022595969055),(836,12544240884268099248157),(837,9445881505702342918306),(838,1265562078530797588),(839,414377899525832712),(841,270245118055989268),(848,15384967400829514850324),(858,84632482011280210482266132),(860,3579091739247999762454),(862,123314603042287727034376258),(867,2039872),(872,1121515616441466952),(873,11363577191111095369757),(875,1585329197751640141),(878,1445725307562344510),(883,4685909879623765975069),(896,16643710999),(898,270245117116448776),(899,1117024664284897353),(903,1387155418031472676),(919,61147003104702867452716371966354128924),(923,999920078253678749),(925,38386863053418398359134228),(936,2695449),(941,292768063860949012),(944,13577871053491706396720),(946,122113314206249757130080309),(958,279804977391748032151549034516),(961,436899746758705172),(962,1148554259388358860),(964,38386973855492675073204244),(965,3416421),(966,423386198426435604),(967,423386198426435592),(968,436896997308620808),(969,1540284404713701407),(972,3383639),(973,3416445),(974,4612194978516762697788),(978,72846340893926240267346056),(981,3383679),(983,1013428127551529110),(986,1148541614534877319),(987,3468379732013882720276),(990,27807507699143586152136724),(991,12214525975),(992,1585335794821365789),(993,4685968444013859700798),(998,3416405),(999,153937332396051),(1002,2398355985748044693524),(1005,1720444885033402430),(1006,4685968442362645954608),(1008,4686022494354267422768),(1010,16980574292),(1011,2072660),(1012,262470492037476332793191841836),(1013,77077913330977522031362210),(1016,14093884491596093440062),(1017,3416373),(1019,9445872508949925167261),(1021,2793781),(1022,238050106138632),(1026,1148550411634614494),(1029,117108525670534),(1031,999920078253432979),(1032,85838345315539249942134796),(1035,37783433282875301464145940),(1036,7969952819276588228756),(1039,4686035995257544867871),(1040,100064081485887),(1041,13023838211936069525533),(1042,1441221704109391903),(1043,3449161),(1045,31435650401713008532832264),(1046,262473514794756239832910438404),(1048,309519165997544756919495245870),(1051,279807395833728110513388732462),(1053,3121495),(1055,126035128867289459990233148),(1058,1585329197751697481),(1059,1148536666665377993),(1062,3579091739247999860758),(1063,16711598164),(1066,29058301960),(1067,2040001),(1071,3547445),(1073,3579091736498750930966),(1074,3837283095438648590344),(1076,16913473660),(1078,15790975927630359339028),(1079,68010194893611054184792209),(1080,11806425173860825964604),(1085,12101573076290862874641),(1088,7261716721353962852079567725461605),(1089,1441221704109490207),(1091,136347965464671),(1094,77077913344508114605678737),(1095,2064508),(1098,999917329072070806),(1099,1585336894333091871),(1102,13134568226422474448964),(1105,1071984270166909129),(1106,1441220604597854239),(1107,1441187618040832017),(1109,8043748802220925706402),(1110,436896997912944662),(1111,4686035998006323879967),(1112,9150584978438899556484),(1113,972895730502393991),(1115,292766964349304840),(1116,3837283095438514372616),(1121,122408425186410819356295234),(1122,231448674205704),(1124,436900846270316552),(1129,153948271599636),(1130,4685968444011913281567),(1131,2576128492272046993798201755557932),(1139,34155954870289455863029782),(1140,8486475169636828758150),(1142,37782510954696409709248534),(1143,77380144848956865694474416),(1145,13134590746619634556964),(1146,563003285842878486),(1147,1000293939306801620495058313269),(1149,414377899525849108),(1150,2072663),(1151,1585320400450560031),(1153,8117540287063193264261),(1154,574473095154568256077478568134),(1155,1010265462141191375150966825026),(1157,123314344747336099095494722),(1158,15385147558008749203492),(1159,1544801748974714930),(1160,238048629997616),(1161,77077913344508114606137545),(1166,1148541614803345562),(1168,563003285440045109),(1169,62871706577752443885592712),(1170,72845344589573134576918664),(1175,1441220604597878837),(1177,11806479219254303629329),(1178,51177428023221085793878941840464576518),(1180,77379554490085665703985309),(1181,153937332576278),(1185,1148557009174143198),(1187,1585335794821341257),(1190,77380144799411771899814089),(1193,7342241041083630084118),(1194,419246653542222150748269365000684769017862),(1195,38386863053417298377564180),(1196,153937466613768),(1197,193520556818509),(1199,423386199433322527),(1200,15089914069593136472110),(1203,15237474523479968129046),(1204,1878047778421571637),(1206,12544240880419607224340),(1207,15385039467770274086965),(1209,1544803399852982332),(1210,68010268680586249578455185),(1215,15089733919010300411908),(1218,67132261031769992436841700808414363654),(1219,11363649248705133256724),(1220,11807303351597028188180),(1222,14610298723676822274079),(1224,8892375604548789969060),(1226,14020088505352482988085),(1227,17047691390),(1228,14905446628856040955950),(1231,153937466613780),(1232,3468379732013882777622),(1236,119687825583426245512011807),(1237,119695462535472761065013279),(1239,14093884496544566591535),(1241,136345952182359),(1242,136354475008087),(1243,136347965202495),(1244,8191345273908451582099),(1245,136347965448279),(1247,1117016417478754461),(1248,1117016417277452433),(1250,4169428084752130891798),(1256,136352864796681),(1257,1387155418836852789),(1258,2072676),(1259,77380144830927622167199917),(1261,13134644792563942072388),(1262,14093884489946423107615),(1263,113262516625542),(1264,309519166034487785762796896316),(1265,1787965338030366724),(1268,4686036004053637832735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599041,get4 s2599041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x181442f89890ae9 0x69432c80530e96 0xa5408a84231192 0xc9405c825d035a) (w 0xa560d2877a835b 0x147c39441ad835a 0x223c32d81ad05c3 0xa640c141ad876e)) (q (w 0x1fa42df866901da 0x155c18a86ab0d4a 0x80c26987c30fba 0x24ea0c1c2270e76) (w 0x16fc42f87cd036a 0x232432c864f0c0a 0x3b214cc0b90846 0x1fcc3e68589016e))) (q (q (w 0x1d6c2fe85ff13c6 0x178430f82c10eca 0xa62171c0b9044e 0x97417183fb0632) (w 0xb960d2874b0cb6 0x261407c812f03a5 0x17f406989e30fe6 0x1fa44b0823f0286)) (q (w 0x1af42f0861f0582 0x50a07cc0b90632 0x45448582c112c2 0x4be07c829907f6) (w 0xb9412e821b043e 0x196c1da83ab0172 0xa540d681a50e96 0x1b3c1fd8298835b)))) (q (q (q (w 0x6b417041d38632 0x9e013882c835b 0x976302885f1311 0x12aa14ac3f906b1) (w 0x1db4125812d029e 0x2e44b786a103aa 0x8ec2fe82e58fe6 0x19640d9891085d7)) (q (w 0x17a4464842300aa 0x1fa42c988c3062a 0x89c17582031332 0x1d2c3bb84eb136e) (w 0x16fc12a42ed8172 0xa3c2ab86ab0d52 0x60c36782df047a 0x88405c84eb110e))) (q (q (w 0xb840e5878105da 0x1ddc3a585e10cf2 0xeac1da81ad0a3e 0xbb41108295001e) (w 0x1d3c17081cb0f02 0xeac1da81ad0a3e 0x173c0784183801e 0x4743ee86ab030e)) (q (w 0x9a078c15d099a 0x1fcc35081d5130e 0x72c4db8780804f 0xb840d6851f023b) (w 0x9c2f6415d801e 0xeac48587e912c2 0x2352013c227076a 0xa6417a831b0366))))) (q (q (q (q (w 0x80c2c985e90d9e 0x13ac01383f90e76 0x72c3c0874b0eee 0x2e40ae8227052e) (w 0xb840d6851f0306 0x12fc1804187801e 0x4043ba88d5028e 0x1b3c1fe829901e2)) (q (w 0xeac07f890b0b8a 0x1d2c3bb84eb076a 0x89c14b81cb0f02 0x1b3a078c00f0172) (w 0x133c2ab89d501b2 0x61c06cc0f107f2 0x72c3c0818302ba 0x3c0d6851f05c2))) (q (q (w 0xed41d582ec81e3 0x3c39481cb0f02 0x1aac14d88548203 0x20940c489dd0f86) (w 0x2e436783fd05be 0x1e04110874b0eee 0x3c408087290396 0x80c2ed4101801e)) (q (w 0x1f0c39d87dd0636 0x89c01383f90996 0x3c08e872882bb 0x1cec4b0866e823b) (w 0x9c0ae83f908da 0x13ac3a58777023a 0x2e40e5878101e2 0x47600781010e52)))) (q (q (q (w 0x1e0408e822101b1 0x4043a787290396 0x149c38340d9801e 0x40606c80f10e9e) (w 0x1ddc05c81d3004d 0xa5c06c877b0e96 0x86c09740278202 0x1b3c05c83b50756)) (q (w 0x1dec3a58777004e 0x9e080829701b2 0x174436780cf0b0d 0x2e43a581d10656) (w 0x1dd41438256823b 0x2dc019811d08ca 0x1fcc3e6858901da 0x8f43ad85fd0bfe))) (q (q (w 0x2de05c829708c6 0x1ca405b821f0d9d 0x1dec07880270356 0x9e28f810101b2) (w 0x1404185530245 0x46406784d4816f 0x1c6201cc7650072 0x69439340d9834a)) (q (w 0x9e01387e681e3 0x22da080c6e70d9d 0x70c0e081270582 0x86c160411d8c3e) (w 0x78a097c30f0286 0x1f9a0a1c77508ca 0x147c01386bb0772 0x6740d081dc804f)))))) (q (q (q (q (q (w 0xd0402f8091016e 0x1d407e8123037e 0xa8c3014007800e 0x864116892f00ee) (w 0x229c3f4405f801e 0x20ac3028271114a 0x108c35889d10cb2 0x5bc03b83130682)) (q (w 0x51400b80a502da 0x1c02f81dd0282 0xd941b1876d08ce 0x1ddc20c82330a56) (w 0xfac367874f0e96 0xdcc20a84130f0a 0x1e3ba877f001e 0xac402fc3e7061d))) (q (q (w 0x195413f88ff0c3e 0x180c3c588270b12 0x81c49785fd0bfe 0xb9a03ac3ad0776) (w 0xc418a827107f6 0x5bc03981370fd2 0x138c30e87370fd6 0x1ce007874b0eee)) (q (w 0x17cc00b804703b9 0x13f4280835b00e6 0x86c2af856309ba 0x119c03a8219043e) (w 0xd941b1876d086e 0x1dd43a587770a56 0x1ca400386cf0e9e 0xedc3aa83bf0d76)))) (q (q (q (w 0x9c3bf83bb075a 0xfa44f140078752 0x23fc30f805f019e 0x17fc30185890caa) (w 0x23a2023c207125e 0x22c2f9837d0092 0x158a024c2a9082a 0x124458808b09ba)) (q (w 0x1c02382a90432 0x1ddc3a787290d9e 0x1aec1d683bb0e96 0xedc1df87810eaa) (w 0x1872003c0270efe 0x211c142809f1032 0x1160078383008a 0x4c4394814708b5))) (q (q (w 0x1e04022800709ae 0x1aec1db87550752 0x1e013877f077e 0x1dfc00388af0d9d) (w 0x181c09f4007804e 0xb044c682710452 0x209c2c1823f035e 0x196432886530c0a)) (q (w 0x15840c040458436 0x108c41882c107d6 0x50c0224049832a 0x1d543a587770eea) (w 0x17cc1b9808a808b 0x51c2af841303ba 0x8fc16082ef008a 0x1ca402486590c0a))))) (q (q (q (q (w 0x1e0410c821f0436 0x1d2c3bb80ad008e 0x1d3c3bd8325040e 0x1ca2022c6cf0eaa) (w 0x1e040ab837d0be6 0x240c3678383015a 0x1c2c280450706 0xeec1d687550d76)) (q (w 0x1dfc1db83bf040e 0x9c20c82330752 0x148c1db80d8800f 0x1c0138869000e) (w 0x3c0e58094800f 0x87c10d80f8804f 0x90a022c31905c6 0x362024c579055a))) (q (q (w 0xbfc0c8405f8a46 0x1ce2b5840f0856 0x7d203ac27703fd 0x1b7411d4077800e) (w 0x128c3d580628117 0x208404540638bf6 0xfac39682070a66 0x69419e81eb0856)) (q (w 0x9642bc8049002a 0x17bc00540498712 0x17ec2fe87ab0fe6 0x88c4f48883044e) (w 0x81c3a4848b0d9a 0x2c0d2821c8017 0x126c031400b840e 0x88c4f48883044e)))) (q (q (q (w 0x1d1c3b986cb0172 0x81c01d85330016 0xe24039400b8092 0x1dc024800b132e) (w 0x147c43483af0782 0x1f52005c3a900be 0x88c4ab8407023a 0x22c16d81628093)) (q (w 0x1ddc367822313d2 0x17e29982070e96 0x17a031c00b0fc9 0x18c3bf800701fe) (w 0x20c046405f8016 0x13ec036821700e7 0xc4c1348111101e 0x25d408f886f1382))) (q (q (w 0x17f433e867f0d62 0x1db4383849b02a2 0x202c3bd83670a56 0x1e0420787b5027a) (w 0x18c3bf820700be 0x1d5400483810e9e 0x1c3b182330752 0x7bc22a405f8016)) (q (w 0x984231876d0e9e 0x1ac400f847f05ae 0x12c419e808f0426 0x13fc148861d0fee) (w 0x249200fc00f0aee 0x47c0df80890b3a 0x2e40ff86b105ba 0x20414681e680c7))))))) (q (q (q (q (q (q (w 0xb740b68737002a 0x224259828b0142 0x119c030854d0eea 0x16dc172815f03f6) (w 0x149c3b6824f00c6 0x15dc00f83870e9e 0x16fc35a4061801e 0x1fc43ee86ab034e)) (q (w 0x1874216807107d6 0x47c437822b1382 0x130423480750d62 0x1de3a780b9088e) (w 0x125c16183750295 0xe2040c1470346 0x18cc09986050b9e 0x1c1c127896d0a32))) (q (q (w 0xd341cf80810eda 0xb3447b86110796 0xfac20680890e76 0x1d2c3bb80070ec6) (w 0x1dec29e854f0172 0x2c394874f0446 0x9b4066877c8073 0x54189859f0a2e)) (q (w 0x20608f80c3085a 0x20e0ff875110f5 0x1ac408f886f0101 0x1db4383824f0106) (w 0x1dc3ba80390a4e 0x88c05c80ff0e9e 0x17c030877b0d9e 0x2c1d480070ec6)))) (q (q (q (w 0x1ac408f892280ef 0x1ec0d381b10196 0xfac20480890fba 0xb4416d84f680f7) (w 0xe6420385830bba 0x6c441287dd0c02 0xea403d81650d62 0x3fc3a587770ec6)) (q (w 0x90445140818446 0x20425f84c10eea 0x1dec29e86cf00ee 0x1c3b1805f00c2) (w 0x12da03bc00b0752 0x7ec351854d03de 0x109c36789570c72 0x1dd405c83eb0112))) (q (q (w 0x2061c3874f03ca 0xc14021806d002d 0x160c3974043823e 0x88c41287dd0c02) (w 0x10e02c804280db 0x9b407685bf0491 0x22604c8283024e 0x10c04b80710029)) (q (w 0x22e02c811f1382 0x19ec2df803d0291 0x177416d84f30d0a 0x2240458397021a) (w 0x177c32285d70572 0x6bc0d581610b26 0x89c394806d034e 0x1ac404086cf0446))))) (q (q (q (q (w 0x1dd40f284c100ea 0x2e407f874b0eee 0x17c030877b0a7a 0x1dc1c3874f0752) (w 0xf600580070ec6 0x69c3ad80cd0051 0x187414682830086 0xa608f89c10862)) (q (w 0x7840cb80050191 0x1603882bd00b2 0x7740aa89df0125 0x1400680db032e) (w 0x270401482bd00e2 0x39a002c11f028e 0x184c0b585bf13c6 0xae413d88370c32))) (q (q (w 0x164c2ef86450c1a 0x4340d781ab02c2 0x1f3405f896e801b 0x132406980cf0fe6) (w 0x2094036875b0bfa 0x1db4383824f001a 0x1ddc1b483970a4e 0x111c3a7853d0e96)) (q (w 0x2e4111822701fe 0xe1c01e86cf0ef6 0x1c3b1806100ee 0x36005805f0752) (w 0x6c40ff85b91049 0x1ca400680050d62 0xf436782230072 0x1dec03b83870e9e)))) (q (q (q (w 0x1c3b183a900c2 0x17c05c835501fe 0x5643a740058016 0x134c105877512de) (w 0x1f6c0ea84bf02ee 0x17ec2fe87ab0fe6 0x27a44418227080e 0x13ac367818d0446)) (q (w 0x81c2a780b90e96 0x1dfc02f83c1075e 0x1f6a006c00b000a 0x89c2fd822f0f56) (w 0x1b3c11189e91106 0x81c1d7800d0ef6 0x2e43a580050efe 0x2642002c00b00be))) (q (q (w 0x1db4096824b029e 0x81c0cc870512d2 0x1ca40e581f70efe 0x7fc2db817d0eea) (w 0x22343a786b113a2 0x3c20780b9042a 0xc4c223827a801b 0x10c4165860d0572)) (q (w 0x49c08f858b0c86 0x1f3c358805300a2 0x16dc309808303da 0x1c1c2a581ef049e) (w 0x149c2b3874f0eda 0xda429e804102d2 0x103c05c80ff0e96 0x1e04367800d0ef6)))))) (q (q (q (q (q (w 0x1c3b1805f000a 0xa6007800b0752 0x8fc073807f01d9 0xe62fe85b70476) (w 0x161c2c880d3061d 0x9440e181250ba2 0x25a40e781d50946 0x19c01c87f30316)) (q (w 0x2e43a587770e9e 0x99408d403d840e 0x28c3b684990472 0x1554358801701be) (w 0xe1c0b283790eea 0x1dfc394803d094a 0x1b3c006877b0052 0x2e40028781081e))) (q (q (w 0x1c3b183a900be 0x16005874b0eee 0x8141f5840f0319 0x52006c6bb0162) (w 0x15dc1ab84ff0522 0x17fc06688c48053 0x814367888306f6 0x1c3b1800d0162)) (q (w 0xf600580050d76 0x101c3ea897f0575 0x14436781b70446 0x1d3c3c0803d00a6) (w 0xf1c3aa8009027a 0xa43bf83c50766 0x2c4102874b0eee 0x1d8c002800d0d76)))) (q (q (q (w 0xa61d4800b000e 0x1dfc17285fd1105 0x8641754043840a 0x1b3c02187810a16) (w 0x1d543a783c50efe 0x8140148381070e 0x1c3b180050d76 0x261c2e040298016)) (q (w 0x274c28a89af0fd2 0x14a43aa83c30176 0xe6420387ab0fe6 0x220c4ab85fb0bfa) (w 0x1d2c3bb86cf0446 0x1435d80b1040a 0x10e00580290ef6 0x187c3ea81c3024d))) (q (q (w 0xd1420382230e9e 0x10ac0db86cf0242 0xecc1e3803d085e 0x8cc021877f0b02) (w 0x2c4102874b0eee 0x1d8c002800d0d76 0xa42a783a9000e 0x124367400d8016)) (q (w 0x1d543a783b10786 0x1ddc0068381070e 0x1aec05882050e96 0x1dec0038763000a) (w 0x17b2006c00b0052 0x1d3c10c89d512de 0x14a4020850b0eaa 0x14430d403d840a))))) (q (q (q (q (w 0x6ac071885f003a 0x16dc34e8193035e 0xac0c585430b46 0x14ac3b687070936) (w 0x24224874f019a 0xf43bf83c50eaa 0xa43bd800d0f02 0x1c3b183a90162)) (q (w 0x1aec102874b0eee 0xaa2002c00b000a 0xd0c19e801506ba 0x1b1a003c1eb0d06) (w 0xa84072400b800a 0x96a006c5b70c26 0x1d82002c0050016 0x3dc455400b8b06))) (q (q (w 0xa60088230803b 0x98c162828103bd 0x1b3a01ec26b0022 0x3b401980530556) (w 0x18142df878304ba 0x1dec19288450cb2 0x1d2c3b1873d0e9e 0x1b3a021c0050eee)) (q (w 0x12602880eb01a6 0x87c4c689990a71 0x13542c687650d9e 0x10c05a80a90092) (w 0x211432c86050b7e 0x1d8c39e874f0ef6 0x10e00287770e96 0xfac0f482bf0f01)))) (q (q (q (w 0x1954065841f01ea 0x1a6c19083290c0a 0x126c4ca86090d3a 0x1dfc2c2876d040e) (w 0x14294852b0706 0x1cf43bd874b0eee 0x1e22024c00f0ec6 0x16cc02240598446)) (q (w 0x3b2022c6d7084a 0x217c3e6893b036a 0x196432786050b7e 0x1d5405c86cf008a) (w 0x1ca402182970092 0x1d2c3bb80050ef6 0x10e3b180ef0e7a 0x8ec20f83bd11ad))) (q (q (w 0x1fcc301865908ea 0x8142db85bd0b7e 0x70c04d87bc808b 0x3b401980530006) (w 0x814373804501ce 0x14a43bf40038162 0xfc2022c5b7013a 0x12620f83bd0592)) (q (w 0x181412e85750475 0x33c2ca80490cb2 0x3b401980530d9e 0x1ddc002804501ce) (w 0x1cf405882050e96 0x1e041f582928093 0xda4001841f05d6 0x208c3a58777000a)))))))) (q (q (q (q (q (q (q (w 0x1d54490877f040a 0x3bc39e86bb0092 0xe3a780430ec6 0x196420f81a90849) (w 0x16f42df879b0c06 0x33c15940498b6e 0x8f407380ed0312 0xd2432c86050b7e)) (q (w 0x88c1fe88970406 0x1d2c00286cf015a 0x3aa02fc74f09d6 0x62415985df13c6) (w 0x196430285bf104a 0x225c10181fd0692 0x1b3c056822307fa 0x1402f80b50152))) (q (q (w 0x1d8c39e874b0eee 0x1b3a02fc74f09d6 0x193c497841f022a 0x81c2cc80e70bfa) (w 0x186002874b0092 0x11c30f811508d5 0x107c4a382c9048e 0x15d407540478092)) (q (w 0x8fc0b9821f0566 0x193c302879b125e 0x2a436780470cb2 0x81c0248061016a) (w 0x17c3c081cb0efe 0x1cf43a58777000a 0x1ca43a784eb0ec6 0x3bc0218003001e)))) (q (q (q (w 0x22543d287848007 0x39c07680cd009a 0xe0c0808781008a 0x186a022c0b10e7a) (w 0xcc00c885f04ba 0x24ec0768633030a 0xbcc122823b047e 0x107c21285fd0b6e)) (q (w 0x1143aa8823005a 0x8143a58777000a 0x660e280b10e7a 0xdf406082d30039) (w 0x1ca445985f3002e 0x6435d8383007a 0x164367401d801e 0x24843bf80270f02))) (q (q (w 0x1400e87550172 0xc00c86bb0e7a 0xe07787630086 0xe1c3d785170029) (w 0x76007822c8033 0x1a2a013c00f1155 0x3c06e4033801e 0x10e00781f6807b)) (q (w 0x2aa007c00f02d1 0x6bc0d5861b0ff6 0xb42fe8443047e 0x14c06280f2805b) (w 0x205c01581790002 0x16ac2e185d30042 0x6ac0f985e30bbe 0x414499814d0476))))) (q (q (q (q (w 0x16f42e485fd0206 0x1dfc43685990a12 0x1ddc00284390a4e 0x814058877b0e9e) (w 0xb2000c25b0d76 0x93c347805100a6 0x1d2c3bb80050fce 0x1aec10280b10e9e)) (q (w 0x8da010c76d04b6 0x17f442f805112aa 0x93c4b786330d1e 0x142c3f382190d12) (w 0x1ddc00280210f02 0x2c43a780030e96 0x1db412d86bb040a 0x1b3c02880c48043))) (q (q (w 0x6ac081885f126a 0x16f42e485070d3a 0x21b401589950b46 0x1db4010877f0936) (w 0x1aec05882050002 0x96c3a58777000a 0xa9a000c77b0e9e 0x181406980cf00a6)) (q (w 0x18cc11188fb0d1e 0x2e412783610d9e 0x1ddc00285290eaa 0x1dec3a7825b0e96) (w 0x56a010c5270eda 0x6e40bf845708a6 0x47c00e837f0596 0x1ac40268729019a)))) (q (q (q (w 0x93c041800d11f6 0x3c3aa81ef0172 0x14a42b389430a16 0x1c1c0108781081e) (w 0x141f185270eda 0x43bd874f0006 0x3e3188754801b 0x13ec10b810b00e5)) (q (w 0xc4c08889b9123a 0x30c4ba880b002a 0x21bc2c0840f0f6a 0x19fc358811f02f6) (w 0x1a7434c86050b06 0x1db4383849b132a 0x3c1c083dd0a56 0x4006877f040e))) (q (q (w 0x8cc00180050ef6 0x1b3a000c74f04b6 0x814002800d903e 0x4f200ac25b0d76) (w 0xc00a8781081e 0x149c3bf800f002b 0x7612d8001000a 0x1dd40bc84671139)) (q (w 0x4b4093819b0b52 0x4140df87290386 0x14c02a86d303aa 0x172c32f804d13a2) (w 0x18cc317868f10be 0x1d3c3a58689049e 0x1dfa010c2050162 0x843aa87e7002a)))))) (q (q (q (q (q (w 0x1435d801d0eda 0x3a00ac00104b6 0x14293877f0a56 0x1a34031401d84b6) (w 0x14a43aa80b9049e 0x1e02010c003000a 0xe041ee8007001a 0x96c1038003000a)) (q (w 0x1db4010877f001e 0x140008015003a 0x1e2000c74f04b6 0xc415a8445068a) (w 0x8e400882650276 0xd7c12987e8801f 0x1fcc3e689af130e 0x101c28a851b0f56))) (q (q (w 0x2ec2fd85fd0802 0x88c4418957044e 0x1ddc00286cf0172 0x400487550e96) (w 0x96c35d82050006 0x56293876d0ef6 0x543c084a503b1 0x5600180010e52)) (q (w 0x13fc23f802703f1 0x48200ec3870aee 0x714037801d037e 0x8cc00a85770686) (w 0xc000838704b6 0x8c16c8068802b 0x8ec081810503e6 0x6c40d585fd0b92)))) (q (q (q (w 0x188405e84d110da 0x8143bb877b0a12 0x97c01e401d8efe 0x14cc40b8729025a) (w 0x243aa80b9000a 0x8600180010686 0x15bc14e80430e51 0xe1c00780210f02)) (q (w 0xd0c3bf8205018e 0x1aec00a801d038a 0xc00487550172 0x3e000800504b6) (w 0x543bf82050019 0x86002825b0d76 0x5c00c81db0051 0x10c2aa81bb13ae))) (q (q (w 0x1c48282890e52 0x843c0840f0ade 0x741a181c5001e 0x96c00286bb002a) (w 0x243aa80b9070e 0x7c2003c0030002 0xc4c005400f8466 0x8f415a84450c02)) (q (w 0x6c400882650276 0xde42aa86b1002e 0x1dd4260807b06da 0x3c095819f015e) (w 0x1dec36782230472 0xf8c0208781070e 0x96c0008003000e 0x3e007825a8017))))) (q (q (q (q (w 0x160c387840506bd 0x17f430087f30f9a 0x1f8411e85150a26 0x1ec1b686b10362) (w 0x118c12087750982 0x1d5405c8387000a 0x1c00180010012 0x22041fa401584b6)) (q (w 0x66260846509f2 0x643ba828704cd 0x17ec30086650b06 0x1ac400b81b1047a) (w 0xe1c1b683790aaa 0xa1c0a3845c802f 0x1ec25f84c10eea 0x1db40078015002e))) (q (q (w 0x1e0436782230016 0x412d83e30082 0x2e3bd80070006 0x1db4157824b02e1) (w 0x1dd44df82390502 0x103c252836d00ca 0x47c1a281290b02 0x17f433f86b10196)) (q (w 0x2c3bf82070b32 0x96c11980050ef6 0x243aa80b9070e 0x2e00380030002) (w 0x1d541c383e3003d 0x1c00180010012 0x81c00640098016 0x8543c080090efe)))) (q (q (q (w 0x96c00280070016 0x147c000c0030002 0x1e29180008007 0x69438c86310e21) (w 0xc002886910ae 0x1dfa000c0070002 0xe000875d11fa 0x81c058811d0c81)) (q (w 0x1e0a986ce800b 0x43ae8781040e 0x3ea004c25b0006 0x8444ed400b8002) (w 0x39c2db878b02d6 0x2272006c9c50936 0x2a401280d70cc2 0x364e2849b001a))) (q (q (w 0x1b3a007c20f0f6d 0x9f43db401591ce 0x5e13a88ad0576 0x1d2c1d689b30e02) (w 0x1e74000875d0eee 0x78a00cc2070ef6 0x1dec3a78019041a 0x23f43bf89210eaa)) (q (w 0x6612d80010eba 0x9441f85fd0411 0xbec2cd401d8936 0x126c00e831910c6) (w 0x196401b87fc803b 0xfa00fc42310c6 0x168c2fd85130f32 0x9f400f84f1047e))))))) (q (q (q (q (q (q (w 0x81c3db82350576 0x196402b87fc8043 0x8418c8195003e 0x2d405486cf003a) (w 0xa5c3bb874b0f6e 0x14ac3b6849b046a 0x81c07089210eaa 0x1dec000875d0efe)) (q (w 0x1dfc1dd80fb0e02 0x96c000875d11fa 0x1db424d804b0032 0x81c49087550a56) (w 0x1d743bd88fd0efe 0x5200cc25b0002 0x1dec000875d0e02 0x8144d040158e9e))) (q (q (w 0x108c43888f2803b 0x193407381c9038e 0x18142df878b0a3a 0xbc31f86370f32) (w 0x10dc1e6839d0736 0x3a200fc01d138a 0x196403585bf10be 0x107c28d835106a6)) (q (w 0x7e00f86b9109a 0x6c199862700ad 0x16fc3cc858301d6 0x1964326865304f2) (w 0x1274190895b10c6 0x1ddc3a5800b003e 0x50c1aa80010eba 0x1db414b84470ef6)))) (q (q (q (w 0x1d7438080150a56 0xeec006401b8002 0x1ddc3a5800b11da 0x1d7424d8235040e) (w 0xeec012400d8002 0x182441f818b0226 0x241c35e864f0c9a 0x8d4099800d01a2)) (q (w 0x6c103849b039a 0x5414b852b0eda 0x1ddc3a583550286 0x111c000875d0ef6) (w 0x1d544908012801b 0x43ae8019001a 0xd543f3400d84b6 0x100c16d8004802b))) (q (q (w 0x1fcc0c5859907fe 0x81c05880390f6e 0x4bc250818a800b 0x243200cc2070072) (w 0x49c4ac85b7024a 0x169430f85d50a12 0x2d400282070bc2 0xffc20180190152)) (q (w 0x49c3fe869c8037 0x7e2d2861f0a92 0x20fc45c85fd08dd 0x126c00f831f049a) (w 0x2a4295876d0e0e 0x341ff84030032 0x1d2c3bb800506aa 0x1dfc103874f0d9e))))) (q (q (q (q (w 0x1d743bd825b002a 0x20ec22740198002 0xaec1e4826f0a92 0x6ac11f40218c92) (w 0x20fc4f085fd097a 0x126c15b831f049a 0x168c4d485068047 0x126c01180210a6a)) (q (w 0x14ac33c876d0e0e 0x2a426a827d0b1a 0x643db8275016a 0x1ddc3a586cf000a) (w 0x242a7877b0eba 0x81c1aa800d0002 0x1d3c12d80150efe 0x66000875d0e02))) (q (q (w 0x126c0c585b711a5 0x14ac02d876d014e 0x243bd875d0032 0x343b1800104b6) (w 0x259a00cc0150efe 0x267c34985b50a36 0x43ae80d5040e 0x8e2d0823e8043)) (q (w 0x26342ef85370a0d 0x49c01181af0356 0x14d44b9402390ca 0xc7c00d801f010a) (w 0x1413982070046 0x1ddc000875d01aa 0x1d3c01080a90e96 0x163430289aa804b)))) (q (q (q (w 0x6c04282750c7e 0x1ddc3a584a10946 0x43ae80d5040e 0x1d3c01080a9016a) (w 0x8c18b80248037 0x81c3bb874b0036 0x43ae827301aa 0x6e3a780210152)) (q (w 0x14d41a8890f0d0d 0x72418f8317003e 0x10dc24d81cd0046 0x1401080a90036) (w 0x1ddc3a5874f04e6 0x43ae80d5040e 0x267c0c585b6800b 0x16c3b680a70936))) (q (q (w 0x50c36780050a56 0x1dec3ae8019088e 0x1d8c000825b0012 0x543bf8355001a) (w 0x4c0ba86ce800b 0x1dec12d80050eaa 0x43ae87770e96 0x354058800e800b)) (q (w 0x4640c7807c801b 0x256c1e6839f022e 0x1ddc3a588ad05d2 0x256c00b400f87ee) (w 0x16b4007820711ea 0x1542a085cf0c9a 0x257c3c6863f0f32 0x43c3c9879104ea)))))) (q (q (q (q (q (w 0x9cc36780d507ee 0x1d743bb874b0eea 0x96c3b180010e9e 0xeec4a98460801f) (w 0x1ca43c08017028e 0x3541fb8153087a 0x4c43bf82070d9e 0x1ddc3a5800f11fa)) (q (w 0x43a780050eba 0x3b2007c25b0ec6 0x5605883bf0092 0x843c088050ee9) (w 0x1aec05886cf02a6 0x43a780050eba 0x96c0018207001e 0x24e41ca401787d6))) (q (q (w 0x1114189829e8033 0x53c14e84af0272 0x1d2c13981350eda 0x59c230401b89d6) (w 0x4c40a384d706ba 0xcc0dd801b0eea 0x25642dd86170e52 0x1e042b780d50e9e)) (q (w 0x1d7412d820702a6 0x3c00280030002 0x6600c84328037 0x6c4e88347023e) (w 0x1b3c0a987810ade 0x14000875d002e 0x96c0018207001e 0xb3c394401787d6)))) (q (q (q (w 0x9b413987750262 0x3540a9878f0f02 0x1d3c002875d0d9e 0x96c00182070002) (w 0x1c3ae401b802e 0x96c00182070002 0x1aec00686ce800f 0x5c00180010eba)) (q (w 0x24942568018801b 0x1e042b7800d023e 0x27441a381bf000e 0x4007801b009a) (w 0x15dc4a64007800a 0x1d72006c47307b6 0x26d2007c0011376 0x43ae800d801a))) (q (q (w 0x5e1f58007000a 0x1f0404382d50659 0x172432a85fd1022 0xefc00a886d0b32) (w 0x2c410283ed07e6 0x244c15283a2802b 0x1f340de87550a56 0x43ae80ed0b6e)) (q (w 0x660588007000a 0x5fc0ad81d70abd 0xcc0e281bb11de 0x64026801b8ade) (w 0x1d8c00280070e52 0x1e0400b877f002a 0x1ddc3a586bb001e 0x1427580010eba))))) (q (q (q (q (w 0xfac003829704b6 0x1d74006877e802b 0xeec191400d87d6 0x5e027827d0576) (w 0x26fc30e880f00b9 0x6ec16389d70022 0xd0c0e2801b053a 0xfac394856f0066)) (q (w 0x1c00a800d0a7a 0x3c3c08001000a 0x244a005c00b0ec6 0x1c0400e400d87ba) (w 0x1d7412d86bb0016 0x4243ae400f8002 0xc103800b0002 0x23f43ae400384b6))) (q (q (w 0xc6c00b40118002 0x51c339401590c6 0x10f400a878e802f 0x1ac1dd88ec802b) (w 0x1ddc13682cf0eea 0x10dc2284019887a 0xd433580170eea 0x18ec1dd832d05ea)) (q (w 0xba4431801500ae 0x71400c878f06e2 0xa5c27587770e96 0x10f400480a9016a) (w 0x1d54295876d0016 0x1400380030172 0x81c367872901aa 0x1d7412d80110efe)))) (q (q (q (w 0x12b4006400b8002 0x2400587630a06 0xc05380b90eaa 0xe0028007001e) (w 0x438d4005834a 0x4c4274007800a 0xa004c0070006 0x14004400b8c6a)) (q (w 0xc0d2800a800b 0x2e29180028013 0x2e00580d90005 0x1c4c39181750d81) (w 0x24001800b034a 0xc0788007000a 0x241128012800b 0x804083400d800e))) (q (q (w 0x2e41a5800104e6 0x1c005803b0e42 0x1efc2bf40018006 0x438b86d10686) (w 0x248405c834b000a 0xc0068013040e 0x69400380090016 0x3442740018006)) (q (w 0xc00280010af2 0x2cc000c003034a 0x1ca4000847a8007 0x6) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h44 h58 h59 h64 h79 h92 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599041 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1507,Z2398,Z3617⟩,⟨(R (R Z347 u69 69) u79 79),Z1796,Z2686,Z3829⟩,⟨Z678,(R u101 Z1986 101),Z2893,(R Z4034 u27 27)⟩,⟨(R u85 Z1112 85),Z2250,Z3312,(R Z4166 u60 60)⟩⟩,⟨⟨(R u1 Z41 1),Z1562,(R (R Z2459 u16 16) u64 64),Z3666⟩,⟨(R u65 Z437 65),(R Z1842 u44 44),Z2767,Z3881⟩,⟨(R (R Z824 u76 76) u79 79),Z2025,(R u122 (R u121 Z2974 121) 122),(R Z4058 u27 27)⟩,⟨(R u85 Z1169 85),(R u37 Z2287 37),Z3339,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3742⟩,⟨Z492,(R u101 Z1891 101),Z2811,(R (R Z3965 u27 27) u79 79)⟩,⟨Z967,Z2053,(R (R Z3179 u58 58) u64 64),Z4078⟩,⟨(R u57 Z1242 57),Z2346,Z3445,(R u57 Z1242 57)⟩⟩,⟨⟨Z180,Z1751,(R Z2645 u123 123),Z3782⟩,⟨(R (R Z563 u76 76) u79 79),(R u101 Z1934 101),Z2849,(R (R Z4018 u20 20) u27 27)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),(R Z3261 u125 125),Z4137⟩,⟨(R u92 Z1424 92),Z2370,Z3522,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1515,Z2409,Z3632⟩,⟨(R Z375 u16 16),Z1800,Z2692,Z3854⟩,⟨Z700,(R u101 Z1996 101),Z2907,Z4042⟩,⟨(R u21 Z1133 21),Z2255,Z3318,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1579 u27 27),Z2477,Z3707⟩,⟨(R u12 Z462 12),Z1851,Z2777,Z3885⟩,⟨(R u85 (R u65 Z862 65) 85),Z2031,(R u122 (R u121 Z2978 121) 122),(R (R Z4062 u27 27) u60 60)⟩,⟨Z1190,Z2329,Z3375,Z1190⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1698 65) 101),(R Z2615 u59 59),Z3749⟩,⟨(R Z509 u76 76),(R u101 Z1898 101),Z2815,(R Z3973 u79 79)⟩,⟨Z972,Z2060,(R (R Z3184 u58 58) u64 64),Z4095⟩,⟨Z1296,Z2351,Z3456,Z1296⟩⟩,⟨⟨(R Z270 u5 5),Z1761,Z2653,Z3787⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1939 101),Z2858,(R Z4022 u20 20)⟩,⟨(R u85 Z1066 85),Z2170,Z3295,Z4141⟩,⟨(R u92 Z1433 92),Z2380,Z3546,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1525,Z2416,Z3649⟩,⟨Z402,Z1813,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z723,Z2009,(R u57 Z2923 57),(R Z4050 u27 27)⟩,⟨(R u21 Z1144 21),Z2263,Z3323,(R u21 Z1144 21)⟩⟩,⟨⟨Z87,(R Z1600 u79 79),Z2485,Z3713⟩,⟨(R u12 Z471 12),Z1868,Z2793,(R Z3915 u60 60)⟩,⟨Z901,Z2043,(R u122 (R u92 Z3094 92) 122),Z4067⟩,⟨Z1202,Z2336,Z3401,Z1202⟩⟩,⟨⟨(R u12 Z150 12),Z1727,(R Z2620 u59 59),Z3760⟩,⟨(R u12 Z516 12),(R u37 Z1907 37),Z2829,(R Z3979 u79 79)⟩,⟨(R u92 Z1020 92),(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64),Z4113⟩,⟨(R (R Z1312 u28 28) u58 58),Z2358,Z3488,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z288,Z1771,Z2676,Z3810⟩,⟨(R Z643 u5 5),(R u37 Z1959 37),Z2878,(R Z4026 u20 20)⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),Z3300,Z4148⟩,⟨(R u92 (R Z1443 u76 76) 92),Z2386,Z3569,(R u92 (R Z1443 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1553,Z2435,Z3660⟩,⟨Z406,Z1825,Z2753,Z3877⟩,⟨(R Z747 u16 16),Z2019,(R u57 Z2927 57),(R Z4054 u27 27)⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),Z3331,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1628 u28 28) u64 64),Z2541,Z3719⟩,⟨(R u12 Z475 12),(R u37 Z1879 37),Z2801,Z3946⟩,⟨Z922,Z2048,(R u57 Z3117 57),Z4071⟩,⟨Z1220,Z2342,Z3434,Z1220⟩⟩,⟨⟨Z173,Z1735,(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨(R Z538 u27 27),(R u37 Z1912 37),Z2838,(R Z3986 u27 27)⟩,⟨(R u92 Z1035 92),(R (R Z2138 u44 44) u58 58),Z3246,Z4125⟩,⟨(R u92 Z1373 92),Z2366,Z3501,(R u92 Z1373 92)⟩⟩,⟨⟨(R Z297 u69 69),Z1785,Z2680,Z3824⟩,⟨Z654,(R u37 Z1969 37),(R Z2884 u64 64),(R Z4030 u20 20)⟩,⟨(R u21 Z1086 21),(R Z2218 u105 105),Z3307,(R Z4157 u60 60)⟩,⟨(R u85 Z1487 85),Z2390,Z3613,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1511,Z2400,Z3618⟩,⟨(R (R Z352 u69 69) u79 79),Z1797,Z2689,Z3830⟩,⟨(R Z694 u16 16),(R u101 Z1987 101),Z2897,Z4035⟩,⟨(R u21 Z1130 21),Z2251,Z3314,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z42 1),Z1563,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩,⟨(R u65 Z443 65),(R Z1843 u44 44),Z2768,Z3882⟩,⟨(R (R Z828 u76 76) u79 79),Z2026,(R u122 (R u121 Z2975 121) 122),(R Z4059 u27 27)⟩,⟨(R u85 Z1170 85),(R u37 Z2296 37),Z3341,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3745⟩,⟨Z503,(R u101 Z1894 101),Z2812,(R Z3966 u79 79)⟩,⟨Z969,Z2054,(R (R Z3180 u58 58) u64 64),Z4081⟩,⟨(R u57 Z1245 57),Z2347,Z3447,(R u57 Z1245 57)⟩⟩,⟨⟨Z183,Z1753,Z2647,Z3783⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u101 Z1936 101),Z2853,(R Z4019 u20 20)⟩,⟨(R u85 Z1060 85),(R u122 Z2157 122),(R (R Z3263 u123 123) u125 125),(R Z4138 u60 60)⟩,⟨(R u92 Z1425 92),Z2371,Z3524,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1516,Z2411,Z3635⟩,⟨Z396,Z1801,Z2693,Z3861⟩,⟨Z705,(R u101 Z1997 101),Z2909,Z4046⟩,⟨(R u21 Z1140 21),Z2257,Z3319,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1586,Z2482,Z3708⟩,⟨(R u12 Z463 12),Z1856,Z2790,Z3886⟩,⟨(R u85 (R u65 Z868 65) 85),Z2032,(R u122 (R u121 Z2980 121) 122),(R Z4063 u27 27)⟩,⟨Z1191,Z2330,Z3378,Z1191⟩⟩,⟨⟨(R u65 Z130 65),Z1712,(R Z2616 u59 59),Z3756⟩,⟨(R Z511 u76 76),(R u101 (R Z1904 u69 69) 101),Z2823,(R Z3974 u79 79)⟩,⟨Z980,(R u57 Z2067 57),(R u122 Z3202 122),(R Z4097 u60 60)⟩,⟨(R Z1309 u28 28),Z2353,Z3458,(R Z1309 u28 28)⟩⟩,⟨⟨(R Z272 u5 5),Z1763,Z2659,Z3789⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1941 101),Z2859,(R Z4023 u20 20)⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),Z3296,Z4144⟩,⟨(R u92 Z1435 92),Z2382,Z3563,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1536,Z2420,Z3653⟩,⟨Z403,Z1814,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z736,Z2011,(R u57 Z2924 57),(R Z4051 u27 27)⟩,⟨(R u85 Z1156 85),Z2266,Z3325,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1606,Z2486,Z3715⟩,⟨(R u12 Z472 12),Z1869,Z2794,(R Z3943 u20 20)⟩,⟨Z903,Z2044,(R u57 Z3106 57),Z4068⟩,⟨(R Z1205 u20 20),Z2339,Z3427,(R Z1205 u20 20)⟩⟩,⟨⟨(R u12 Z156 12),Z1729,Z2626,Z3761⟩,⟨(R u12 Z517 12),(R u37 Z1908 37),Z2830,(R Z3981 u20 20)⟩,⟨(R u92 Z1023 92),(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64),Z4114⟩,⟨(R Z1313 u58 58),Z2359,Z3491,(R Z1313 u58 58)⟩⟩,⟨⟨Z290,Z1773,Z2677,Z3816⟩,⟨(R Z644 u5 5),(R u37 Z1960 37),(R Z2880 u64 64),(R Z4027 u20 20)⟩,⟨(R u21 Z1078 21),Z2203,Z3302,Z4150⟩,⟨(R u21 Z1461 21),Z2387,Z3570,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1556,Z2437,Z3661⟩,⟨(R u1 Z417 1),Z1837,Z2764,Z3878⟩,⟨(R Z748 u16 16),Z2020,(R u57 Z2928 57),(R Z4055 u27 27)⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),Z3333,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2557,Z3721⟩,⟨Z476,(R u37 (R Z1888 u5 5) 37),Z2802,(R Z3958 u60 60)⟩,⟨Z925,Z2049,(R u57 Z3118 57),Z4075⟩,⟨Z1221,Z2343,Z3436,Z1221⟩⟩,⟨⟨Z174,Z1737,(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨Z554,(R u37 Z1913 37),Z2839,(R Z4011 u60 60)⟩,⟨Z1038,(R (R Z2140 u44 44) u58 58),(R (R Z3258 u123 123) u125 125),Z4129⟩,⟨(R u92 Z1375 92),Z2367,Z3517,(R u92 Z1375 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1787,Z2681,Z3826⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1970 37),(R Z2885 u64 64),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 Z1105 85),(R (R Z2219 u105 105) u123 123),Z3308,(R Z4162 u60 60)⟩,⟨Z1500,Z2391,Z3614,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,Z2401,Z3619⟩,⟨Z353,Z1798,Z2690,Z3832⟩,⟨(R Z697 u16 16),(R u101 Z1988 101),Z2903,Z4038⟩,⟨(R u21 Z1131 21),Z2252,Z3316,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1569,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1844 u44 44),Z2770,Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),Z2028,(R u122 (R u121 Z2976 121) 122),(R Z4060 u27 27)⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),Z3351,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R u1 Z1677 1) 37),(R Z2590 u113 113),Z3746⟩,⟨(R Z506 u76 76),(R u101 Z1895 101),Z2813,(R Z3970 u79 79)⟩,⟨Z970,Z2055,(R (R Z3181 u58 58) u64 64),Z4085⟩,⟨Z1288,Z2348,Z3449,Z1288⟩⟩,⟨⟨Z186,Z1754,Z2648,Z3784⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u101 Z1937 101),Z2855,(R Z4020 u20 20)⟩,⟨(R u85 Z1062 85),(R u122 Z2159 122),Z3292,Z4139⟩,⟨(R u92 Z1427 92),Z2373,Z3525,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1518,Z2413,Z3644⟩,⟨Z400,Z1808,Z2695,Z3866⟩,⟨Z710,(R u101 Z1998 101),Z2910,(R Z4047 u60 60)⟩,⟨(R u21 Z1142 21),Z2260,Z3321,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1592,Z2483,Z3710⟩,⟨Z465,Z1865,Z2791,(R Z3900 u20 20)⟩,⟨Z883,Z2034,(R u122 (R u121 Z2982 121) 122),(R Z4064 u27 27)⟩,⟨Z1196,Z2332,Z3384,Z1196⟩⟩,⟨⟨Z141,Z1724,(R Z2618 u59 59),Z3758⟩,⟨Z512,Z1905,Z2824,(R Z3977 u79 79)⟩,⟨Z983,(R u57 Z2070 57),(R Z3208 u125 125),(R Z4098 u60 60)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2354,Z3460,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z284,Z1765,(R (R Z2672 u20 20) u60 60),Z3792⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1957,Z2872,(R Z4024 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3297,(R Z4145 u60 60)⟩,⟨(R u92 Z1438 92),Z2383,Z3564,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1546,Z2425,Z3654⟩,⟨Z404,Z1817,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z743,Z2016,(R u57 Z2925 57),(R Z4052 u27 27)⟩,⟨(R u85 Z1157 85),(R Z2273 u76 76),Z3327,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1608,Z2487,Z3716⟩,⟨(R u12 Z473 12),Z1870,Z2795,Z3944⟩,⟨(R Z906 u20 20),Z2045,(R u57 Z3111 57),Z4069⟩,⟨Z1214,Z2340,Z3432,Z1214⟩⟩,⟨⟨(R u12 Z159 12),Z1732,Z2630,Z3762⟩,⟨(R u12 Z519 12),(R u37 Z1909 37),Z2832,(R Z3982 u20 20)⟩,⟨(R u92 Z1032 92),Z2117,(R (R Z3234 u59 59) u64 64),(R Z4121 u60 60)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2362,Z3495,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z291,Z1774,Z2678,Z3820⟩,⟨Z650,(R u37 Z1961 37),(R Z2881 u64 64),(R Z4028 u20 20)⟩,⟨(R u21 Z1080 21),Z2214,Z3303,(R Z4151 u60 60)⟩,⟨(R u21 Z1467 21),Z2388,Z3604,(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1557,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z429,(R Z1839 u44 44),Z2765,Z3879⟩,⟨(R Z749 u16 16),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4056 u27 27)⟩,⟨(R u85 Z1167 85),(R u37 Z2284 37),Z3335,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2560,Z3722⟩,⟨Z478,(R u101 Z1889 101),Z2804,Z3959⟩,⟨Z934,Z2051,Z3158,(R Z4076 u60 60)⟩,⟨Z1226,Z2344,Z3437,Z1226⟩⟩,⟨⟨Z177,Z1749,(R Z2643 u113 113),Z3778⟩,⟨Z558,(R u37 Z1915 37),Z2840,(R Z4012 u60 60)⟩,⟨(R u21 Z1044 21),(R (R Z2141 u44 44) u58 58),(R (R Z3259 u123 123) u125 125),(R Z4130 u60 60)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2368,Z3519,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R Z323 u5 5),Z1788,Z2683,Z3827⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1972 37),Z2887,(R Z4032 u20 20)⟩,⟨(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3309,Z4164⟩,⟨Z1501,Z2392,Z3615,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1513,Z2402,Z3620⟩,⟨Z372,Z1799,Z2691,Z3835⟩,⟨Z698,(R u101 Z1995 101),Z2906,Z4040⟩,⟨(R u21 Z1132 21),Z2254,Z3317,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1573,Z2467,Z3689⟩,⟨Z459,Z1845,Z2776,Z3884⟩,⟨(R u21 (R u1 Z842 1) 21),Z2030,(R u122 (R u121 Z2977 121) 122),(R Z4061 u27 27)⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),Z3372,Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1692 65) 101),Z2594,Z3747⟩,⟨(R Z508 u76 76),(R u101 Z1896 101),Z2814,(R Z3972 u79 79)⟩,⟨Z971,Z2057,(R Z3183 u58 58),Z4089⟩,⟨Z1294,Z2349,Z3454,Z1294⟩⟩,⟨⟨(R Z188 u76 76),Z1756,Z2650,Z3786⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1938 101),Z2856,(R Z4021 u20 20)⟩,⟨(R u85 Z1064 85),(R Z2165 u105 105),Z3293,Z4140⟩,⟨(R u92 Z1429 92),Z2375,Z3545,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1519,Z2414,Z3645⟩,⟨Z401,Z1811,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z719,(R u101 Z2000 101),Z2911,Z4049⟩,⟨(R u21 Z1143 21),Z2261,Z3322,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1597,Z2484,Z3712⟩,⟨Z469,Z1866,Z2792,(R Z3902 u27 27)⟩,⟨Z900,Z2042,(R u122 (R u92 Z3091 92) 122),Z4065⟩,⟨Z1197,Z2335,Z3395,Z1197⟩⟩,⟨⟨(R u12 Z146 12),Z1726,(R Z2619 u59 59),Z3759⟩,⟨(R u12 Z513 12),(R u37 Z1906 37),Z2826,(R (R Z3978 u60 60) u79 79)⟩,⟨Z988,(R u57 Z2074 57),Z3211,(R Z4111 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2356,Z3467,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z286,Z1770,Z2675,Z3800⟩,⟨Z619,Z1958,Z2875,(R Z4025 u20 20)⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3298,Z4147⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2385,Z3566,(R u92 (R Z1441 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1548,(R Z2434 u79 79),Z3656⟩,⟨Z405,Z1818,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨(R Z746 u16 16),Z2017,(R u57 Z2926 57),(R Z4053 u27 27)⟩,⟨(R u85 Z1158 85),Z2276,Z3328,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1627 u16 16) u28 28),(R u57 Z2490 57),Z3718⟩,⟨(R u12 Z474 12),(R u37 Z1873 37),Z2796,(R Z3945 u27 27)⟩,⟨Z921,Z2046,(R u57 Z3112 57),Z4070⟩,⟨Z1215,Z2341,Z3433,Z1215⟩⟩,⟨⟨(R Z164 u20 20),Z1734,Z2639,Z3763⟩,⟨(R u12 Z521 12),(R u37 Z1910 37),Z2837,(R Z3985 u27 27)⟩,⟨(R u92 Z1033 92),Z2135,(R (R Z3236 u59 59) u64 64),Z4123⟩,⟨(R u92 Z1372 92),Z2365,Z3500,(R u92 Z1372 92)⟩⟩,⟨⟨Z293,Z1782,Z2679,Z3823⟩,⟨Z651,(R u37 Z1962 37),(R Z2883 u64 64),(R Z4029 u20 20)⟩,⟨(R u21 Z1083 21),(R (R Z2217 u105 105) u123 123),Z3304,(R Z4156 u60 60)⟩,⟨(R u85 Z1481 85),Z2389,Z3612,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1561,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨(R u65 Z434 65),(R Z1840 u44 44),Z2766,Z3880⟩,⟨Z818,Z2023,(R u122 (R u121 Z2973 121) 122),(R Z4057 u27 27)⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),Z3337,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2562 u58 58),Z3724⟩,⟨Z479,(R u101 Z1890 101),Z2806,(R (R Z3963 u20 20) u79 79)⟩,⟨(R (R Z957 u20 20) u27 27),Z2052,Z3178,Z4077⟩,⟨Z1227,Z2345,Z3439,Z1227⟩⟩,⟨⟨Z179,Z1750,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨(R (R Z559 u76 76) u79 79),(R u101 Z1932 101),Z2841,(R Z4017 u20 20)⟩,⟨(R u21 Z1052 21),(R Z2142 u58 58),(R (R Z3260 u123 123) u125 125),Z4132⟩,⟨(R u92 Z1422 92),Z2369,Z3521,(R u92 Z1422 92)⟩⟩,⟨⟨Z333,Z1791,Z2685,Z3828⟩,⟨Z671,(R u101 Z1985 101),Z2888,(R Z4033 u20 20)⟩,⟨(R u85 Z1109 85),(R (R Z2222 u105 105) u123 123),Z3310,(R Z4165 u60 60)⟩,⟨Z1504,Z2395,Z3616,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
