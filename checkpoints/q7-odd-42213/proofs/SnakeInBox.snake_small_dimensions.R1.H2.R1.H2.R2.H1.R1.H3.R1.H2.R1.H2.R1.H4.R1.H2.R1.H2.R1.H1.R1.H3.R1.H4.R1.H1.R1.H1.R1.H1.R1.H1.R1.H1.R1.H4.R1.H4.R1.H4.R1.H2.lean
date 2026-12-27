import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (lf 7315267629) (lf 7449731143) (lf 1071986469257216176)) (node (node (lf 112711552835717) (lf 15772467302) (lf 112711552835717) (lf 112711552835717)) (lf 12685058213) (lf 122610110881991) (lf 9372081034554964132026)) (node (lf 17593662603272) (lf 9298023808194401697948) (lf 6376087639) (lf 3309875)) (node (lf 55528357437477) (lf 14430101703) (lf 9076870067985174806694) (lf 116558702215196))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 53331750395921) (lf 2056439)) (node (lf 1204243) (lf 12953493673) (lf 136904298930389) (lf 140203773386943)) (node (lf 270233571774595084) (lf 140200686117039) (lf 53332689952801) (lf 3162443)) (node (lf 6641602578041397330052) (lf 14027382921) (lf 1908965) (lf 548899))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 5839167571) (lf 16980549845)) (node (lf 3557007381) (lf 35738222026805) (lf 16980386011) (lf 3178761)) (node (lf 270353) (lf 12953559217) (lf 59930162520133) (lf 3342701)) (node (lf 26940786663461) (lf 876623) (lf 68726792429613) (lf 1335403))) (node (node (node (lf 2751537159) (lf 138552827412566) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 46734747664404) (lf 2039929)) (node (lf 810733704834072708) (lf 95507501207548606221221916) (lf 1008926177527169180) (lf 3227943)) (node (lf 123705863938193) (lf 11953940561512599404548) (lf 1892455) (lf 116557896908816)) (node (lf 876589) (lf 5436448781) (lf 13503584176538449985582) (lf 126455112319016)))) (node (node (node (node (lf 548883) (lf 13087801408) (lf 548883) (lf 548883)) (lf 11879686309) (lf 4058707078566841466894) (lf 1007715)) (node (node (lf 113811198713999) (lf 16643981419) (lf 113811198713999) (lf 113811198713999)) (lf 1466519) (lf 8191327264458147414166) (lf 68727664902204)) (node (lf 2147663880) (lf 4362592315) (lf 8523604055) (lf 3277119)) (node (lf 55528894341157) (lf 14430036103) (lf 66527500754985) (lf 126454307012636))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 15101206735) (lf 2056419)) (node (lf 5570224147) (lf 4228358203) (lf 1794139) (lf 1148555359906676926)) (node (lf 4228128791) (lf 1581121) (lf 53332622835744) (lf 3342667)) (node (lf 8412526040113556504708) (lf 14027366537) (lf 2040041) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 5839151123) (lf 16443416757)) (node (lf 5704687637) (lf 68723570860085) (lf 16980336797) (lf 3293455)) (node (lf 6509830161) (lf 565315) (lf 59930162274341) (lf 3309935)) (node (lf 57727649128485) (lf 1679555) (lf 15906676941) (lf 16912449571))) (node (node (node (lf 9740061023700435124228) (lf 15033262176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482931) (lf 14564368533) (lf 8523849851)) (node (lf 1237015) (lf 139101174472891) (lf 1135030265628426396) (lf 3195179)) (node (lf 123156108116112) (lf 15369674949) (lf 495453140528414758) (lf 126453501706256)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 17114718415) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 14027448463) (lf 811059)) (node (node (lf 1187857) (lf 17047576702) (lf 1187857) (lf 1187857)) (lf 12819161239) (lf 9076798001593970114710) (lf 16980599021)) (node (lf 50029725442067) (lf 8523358271) (lf 123710025162959) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 15638257893) (lf 138548935098396))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 1712333) (lf 1859763)) (node (lf 14161240211) (lf 4228341811) (lf 1794259) (lf 3187075)) (node (lf 6375858199) (lf 35738221944865) (lf 15101206689) (lf 3293521)) (node (lf 10846892702916925472774) (lf 972891882010476680) (lf 876643) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 14295916691) (lf 16712130775)) (node (lf 83418980840616371454885892) (lf 68723839311925) (lf 16980385997) (lf 3293467)) (node (lf 6509830173) (lf 1614019) (lf 486445941139210276) (lf 3219847)) (node (lf 468400752277356552) (lf 1794255) (lf 15906480301) (lf 98967321215016))) (node (node (node (lf 11342520453) (lf 139653010145376) (lf 11342520453) (lf 11342520453)) (lf 1466515) (lf 9002984002601856041108) (lf 8523833403)) (node (lf 712727) (lf 139101174472885) (lf 6510338139) (lf 3326251)) (node (lf 417827) (lf 125907840311429) (lf 131407277777063) (lf 139647641436176)) (node (lf 1925293) (lf 1679501) (lf 140203773452463) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 136352327729216) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 16040714383) (lf 2056437)) (node (lf 6493974569610265067656) (lf 2039989) (lf 15101272279) (lf 69827176546398)) (node (lf 119857237680274) (lf 12953575611) (lf 140202699579599) (lf 3211591)) (node (lf 125906229469349) (lf 15637995717) (lf 15638257833) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 15101206673) (lf 16712114405)) (node (lf 3556941843) (lf 12550824091) (lf 16846151899) (lf 3260675)) (node (lf 1318945) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 15503581351) (lf 1044953874766004360) (lf 1925347) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 12953460905) (lf 8043744303020015894674) (lf 2089207)) (node (lf 99516339626117) (lf 33538661785629) (lf 14295867549) (lf 3260709)) (node (lf 6509830161) (lf 1613893) (lf 8707908163813707907236) (lf 10939924496)) (node (lf 97318121808009) (lf 1053962173398220994) (lf 1957999) (lf 116559507521576))) (node (node (node (lf 86321394720901) (lf 136354743648356) (lf 86321394720901) (lf 86321394720901)) (lf 32988906012708) (lf 51682885648454) (lf 16980598971)) (node (lf 117657878806662) (lf 103915996946589) (lf 69825498701903) (lf 3162419)) (node (lf 1466531) (lf 56630687948871) (lf 9076870068535266394310) (lf 98966515908636)) (node (lf 1053944579064430754) (lf 6376005711) (lf 16040960177) (lf 125356405981236))))) (node (node (node (node (node (lf 286725) (lf 138550545711156) (lf 286725) (lf 286725)) (lf 4094009381) (lf 5302181903) (lf 130857723101360)) (node (node (lf 918828892453732493) (lf 136354877866086) (lf 918828892453732493) (lf 918828892453732493)) (lf 12148056213) (lf 122609976631447) (lf 2072701)) (node (lf 17593662603272) (lf 9298010295745849426076) (lf 8523604059) (lf 3178813)) (node (lf 29139809902597) (lf 15503843527) (lf 1908841) (lf 117658213859356))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 1513254010252525584) (lf 2023651)) (node (lf 1543675923) (lf 16711688361) (lf 16711885013) (lf 1148555360443678942)) (node (lf 10805813403) (lf 17114325179) (lf 6510329936) (lf 3195211)) (node (lf 8412526040113757855906) (lf 15638143175) (lf 15638241449) (lf 1597475))) (node (node (node (lf 1543577607) (lf 117661971955796) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 6107603027) (lf 16980549813)) (node (lf 5704491029) (lf 35738222026781) (lf 15101288605) (lf 3227913)) (node (lf 532513) (lf 12953460897) (lf 55531981545509) (lf 3211631)) (node (lf 22542605918217) (lf 876635) (lf 13429720636300764741676) (lf 1925283))) (node (node (node (lf 1140924421) (lf 139652339056726) (lf 1140924421) (lf 1140924421)) (lf 3557187603) (lf 5704810516) (lf 16712114393)) (node (lf 954848892909928580) (lf 95509714830349899919622172) (lf 1135030266031145116) (lf 3309863)) (node (lf 123708011454621) (lf 14295867589) (lf 61029942616135) (lf 117657408552976)) (node (lf 385059) (lf 7315497029) (lf 17114718439) (lf 11275165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 14027448519) (lf 1007699)) (node (node (lf 95667176464518) (lf 16644923512) (lf 95667176464518) (lf 95667176464518)) (lf 1564839) (lf 9076798002144061571222) (lf 8389607484)) (node (lf 2147647496) (lf 69823350956091) (lf 8523604047) (lf 3350935)) (node (lf 55528894275589) (lf 15503777927) (lf 66527500738601) (lf 10469859356))) (node (node (node (lf 4630683653) (lf 15301640259) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 123709085573265) (lf 2056403)) (node (lf 10134659219) (lf 4094124083) (lf 8255168603) (lf 1148553160883421374)) (node (lf 6375612439) (lf 35738356260913) (lf 6510215200) (lf 3178833)) (node (lf 1368103) (lf 15638143185) (lf 1908905) (lf 14228414548))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 11879702697) (lf 102157552558725185994768402) (lf 9298276040562678857908)) (node (lf 46731190509573) (lf 68723570860061) (lf 15101239501) (lf 3178773)) (node (lf 6510092321) (lf 581699) (lf 486445941139456068) (lf 3342703)) (node (lf 468400752277372964) (lf 1794253) (lf 15906676909) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 15772418144) (lf 9731907719) (lf 9731907719)) (lf 12550840499) (lf 16443416773) (lf 8389615707)) (node (lf 188435) (lf 103916399665309) (lf 1826911) (lf 3244331)) (node (lf 1335331) (lf 14295801989) (lf 4058752127208773959718) (lf 15771762704)) (node (lf 1433773) (lf 1679557) (lf 17114718383) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 14966972615) (lf 679987)) (node (node (lf 44533509398541) (lf 138555109113976) (lf 44533509398541) (lf 44533509398541)) (lf 1107989973884518550) (lf 123709622509781) (lf 16980484285)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 140202833862871) (lf 3293509)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 128108608659625) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 876611) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14027432081) (lf 1728691)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 2056411) (lf 3195139)) (node (lf 279240770828025870) (lf 292768064666468384) (lf 1013431976446263456) (lf 3342673)) (node (lf 10847144907794593103878) (lf 1044949476048404616) (lf 1007723) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 14698602707) (lf 2040055)) (node (lf 99516339626131) (lf 35738221912093) (lf 15101173917) (lf 3178789)) (node (lf 53328528777233) (lf 1630403) (lf 130307497681061) (lf 3342715)) (node (lf 11342766245) (lf 1925327) (lf 139104127590605) (lf 105564391079976))) (node (node (node (lf 11342585993) (lf 126459138850916) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 1761367) (lf 114248139091603012690067514)) (node (lf 5838659591) (lf 106115557073053) (lf 53332690001999) (lf 3178801)) (node (lf 811043) (lf 125908377182341) (lf 128108608413863) (lf 10469269532)) (node (lf 1433763) (lf 15906480269) (lf 9372022478413690945710) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 8781650092566125265038) (lf 2007267)) (node (lf 7674638247921714299016) (lf 1581225) (lf 136904298930391) (lf 69827176546366)) (node (lf 1286173) (lf 140200686117051) (lf 1008928926708973774) (lf 3227975)) (node (lf 125905424130181) (lf 13356277897) (lf 16712016103) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 1712273) (lf 16712114389)) (node (lf 5704425491) (lf 16845856923) (lf 14967070875) (lf 3293443)) (node (lf 270365) (lf 35738289045536) (lf 15504023779) (lf 3178861)) (node (lf 15503515783) (lf 647245) (lf 2056427) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 14362173526) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 1744981) (lf 16577781975)) (node (lf 117108525670533) (lf 68723570810925) (lf 16980287645) (lf 3309861)) (node (lf 6510092321) (lf 55531042086981) (lf 9003056068993060733092) (lf 98965710602256)) (node (lf 11342749833) (lf 1679437) (lf 69826438291535) (lf 117659019165736))) (node (node (node (lf 95117487743109) (lf 138553766936676) (lf 95117487743109) (lf 95117487743109)) (lf 32988906012692) (lf 51682885648406) (lf 17114816731)) (node (lf 2214780949) (lf 139100905971885) (lf 6510338127) (lf 3195187)) (node (lf 1859747) (lf 56630687883271) (lf 9076870068535266394278) (lf 105563585773596)) (node (lf 1417261) (lf 7449747535) (lf 15906513073) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 7315234853) (lf 7449862223) (lf 130857454665904)) (node (node (lf 9961593105863934074886) (lf 138553901154406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 9002857884217955877012) (lf 122609976533143) (lf 68727732019261)) (node (lf 2147663892) (lf 9298023808193998979228) (lf 69825364418639) (lf 3195197)) (node (lf 55528894308389) (lf 13893165191) (lf 66527500755045) (lf 123155772080156))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 15101206735) (lf 2023635)) (node (lf 1812111379) (lf 136352328220840) (lf 16711950553) (lf 1148555360443678910)) (node (lf 10805813389) (lf 17114325167) (lf 53332622835744) (lf 3244363)) (node (lf 8412490009117514285188) (lf 15637995657) (lf 16712016101) (lf 1335363))) (node (node (node (lf 2617319431) (lf 123159530176596) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 5704933395) (lf 16443547861)) (node (lf 3556941829) (lf 68723839311931) (lf 16980336853) (lf 3195149)) (node (lf 794657) (lf 869299194305052832) (lf 59930430971973) (lf 3244399)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 13429788191944845393964) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 125359358771296) (lf 2751537157) (lf 2751537157)) (lf 3959840787) (lf 14564368595) (lf 1121531563521933528)) (node (lf 954862087519248530) (lf 95509714816837451367415836) (lf 1135030266031079580) (lf 3326247)) (node (lf 123708011454609) (lf 15369609413) (lf 56631493189671) (lf 123154966773776)) (node (lf 876591) (lf 5167947789) (lf 16040911055) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 14966989007) (lf 1007667)) (node (node (lf 113259362508934) (lf 16912449643) (lf 113259362508934) (lf 113259362508934)) (lf 1564823) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 3959660571) (lf 4362592303) (lf 123710025195735) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 15638257893) (lf 15771861020))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 14027448465) (lf 2056371)) (node (lf 12013707411) (lf 4094124059) (lf 549490837693284378) (lf 9408965512754617893054)) (node (lf 6375858209) (lf 35738356260897) (lf 15101321433) (lf 3211601)) (node (lf 56628003282983) (lf 15638143113) (lf 893035) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 14430150867) (lf 17114800375)) (node (lf 46732801187861) (lf 35738221977645) (lf 16980386005) (lf 3277077)) (node (lf 2214830097) (lf 680003) (lf 486445941139456036) (lf 3252619)) (node (lf 468396903785332744) (lf 1925325) (lf 16980484301) (lf 17046683683))) (node (node (node (lf 11342520455) (lf 136354475212896) (lf 11342520455) (lf 11342520455)) (lf 12148170899) (lf 14295802005) (lf 8389615675)) (node (lf 5838659603) (lf 139100906021045) (lf 53332690034775) (lf 3260715)) (node (lf 303139) (lf 15369543813) (lf 468430992672604198) (lf 136349106503696)) (node (lf 1417379) (lf 15906480325) (lf 16040714415) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040714439) (lf 67076786634802)) (node (node (lf 88520417992841) (lf 139654620758136) (lf 88520417992841) (lf 88520417992841)) (lf 1581237) (lf 14564384981) (lf 1139548161054703804)) (node (lf 120407060603027) (lf 8523341871) (lf 140202833862863) (lf 3342661)) (node (lf 125905692598437) (lf 14027382981) (lf 16712016103) (lf 11274616867))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 15101206733) (lf 9224480056518695862450)) (node (lf 1220629) (lf 12819341499) (lf 1794203) (lf 3227907)) (node (lf 423372451980984342) (lf 35738289143856) (lf 1859683) (lf 3195219)) (node (lf 127005338443943) (lf 1044953874094915720) (lf 1941739) (lf 15301640227))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 12953460909) (lf 14430134419) (lf 17114783975)) (node (lf 117108525670547) (lf 68723839311917) (lf 16980385949) (lf 3195173)) (node (lf 53330676293661) (lf 1728707) (lf 9003074085041039229124) (lf 85771570872336)) (node (lf 11879653543) (lf 1794243) (lf 139104127590573) (lf 11274838056))) (node (node (node (lf 756683911430455428) (lf 15301697636) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482805) (lf 52232641470535) (lf 17114833147)) (node (lf 14429642899) (lf 139101174472877) (lf 69825498701911) (lf 3211569)) (node (lf 1351843) (lf 8412670172895966150788) (lf 127008828350631) (lf 10940022812)) (node (lf 1532079) (lf 1695823) (lf 16040960233) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1712209) (lf 2007251)) (node (lf 7674638256168252850312) (lf 2040001) (lf 16711885015) (lf 69827176415294)) (node (lf 33537319477275) (lf 12953575599) (lf 1144037465621479630) (lf 3293511)) (node (lf 125906229502117) (lf 14564335815) (lf 15638257833) (lf 12885426211))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 15101206673) (lf 16712114357)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 14698569883) (lf 3326211)) (node (lf 4362346525) (lf 35738154827808) (lf 8634112179769926238370) (lf 3195245)) (node (lf 8486285992611741450374) (lf 745549) (lf 1941613) (lf 876579))) (node (node (node (lf 1122313) (lf 15772336214) (lf 1122313) (lf 1122313)) (lf 12953460881) (lf 5704925252) (lf 2023655)) (node (lf 117110136348821) (lf 68723570810909) (lf 16980222109) (lf 3326245)) (node (lf 53330676293649) (lf 55531042021381) (lf 9003074083391570215076) (lf 105562780467216)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 69826438291503) (lf 123156577386536))) (node (node (node (lf 112709673787525) (lf 139653278580836) (lf 112709673787525) (lf 112709673787525)) (lf 29140413874196) (lf 47834259308566) (lf 17114816699)) (node (lf 1543675913) (lf 139100905971869) (lf 8523620447) (lf 3227955)) (node (lf 1351717) (lf 12027664488512300269574) (lf 9076843046387410583718) (lf 10469531676)) (node (lf 3288703013) (lf 5436465167) (lf 130857723298000) (lf 12080472116))))) (node (node (node (node (node (lf 286727) (lf 12885450816) (lf 286727) (lf 286727)) (lf 7315365933) (lf 7449731087) (lf 129757943038128)) (node (node (lf 113809185431687) (lf 139653412798566) (lf 113809185431687) (lf 113809185431687)) (lf 1564851) (lf 9076798002144061571270) (lf 8389607532)) (node (lf 1476558856) (lf 1564735) (lf 6376054863) (lf 3277117)) (node (lf 55528088969221) (lf 15503909063) (lf 57731273498665) (lf 125354795368476))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 1712335) (lf 2023603)) (node (lf 3422724115) (lf 1531963) (lf 1117015867454570708) (lf 1148555360443547838)) (node (lf 4228128795) (lf 1144019871287689390) (lf 6510329888) (lf 3293515)) (node (lf 8412526037914533249156) (lf 14564335813) (lf 15638241449) (lf 1597603))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 6107619411) (lf 16443547829)) (node (lf 5704425477) (lf 33539064504349) (lf 14698586269) (lf 3244303)) (node (lf 4362346513) (lf 1597507) (lf 57731139018789) (lf 3285391)) (node (lf 26940786647049) (lf 1695949) (lf 16980484325) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 126458870415456) (lf 2751602697) (lf 2751602697)) (lf 11289668610479358230546) (lf 14564368581) (lf 2056315)) (node (lf 954862087519248516) (lf 106115557187741) (lf 1135026967093543068) (lf 3162411)) (node (lf 105563922071696) (lf 13758931077) (lf 495453140528414790) (lf 125353990062096)) (node (lf 876603) (lf 1712333) (lf 16040911023) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 16040730831) (lf 811091)) (node (node (lf 113261375774854) (lf 17046683755) (lf 113261375774854) (lf 113261375774854)) (lf 1368215) (lf 9076798002144061472918) (lf 8389492796)) (node (lf 6107144219) (lf 69823350956079) (lf 140202833862875) (lf 3195205)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 136904835916005) (lf 136349911810076))) (node (node (node (lf 2508919334607006007301) (lf 15435874371) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12819226791) (lf 15101206733) (lf 1859795)) (node (lf 10403111059) (lf 8254890043) (lf 1827035) (lf 3162371)) (node (lf 6375563287) (lf 35738356162593) (lf 15101321377) (lf 3244369)) (node (lf 56627600613383) (lf 1044953874766020804) (lf 909419) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 14698586323) (lf 16712130791)) (node (lf 46732801122309) (lf 35738221977629) (lf 15101239453) (lf 3293461)) (node (lf 4362346525) (lf 811075) (lf 468429893160960036) (lf 3187075)) (node (lf 468400752277372936) (lf 1695939) (lf 16980484269) (lf 17046986878))) (node (node (node (lf 9731907717) (lf 138553498501216) (lf 9731907717) (lf 9731907717)) (lf 1532083) (lf 134704470204565) (lf 8523833435)) (node (lf 188423) (lf 139100906021021) (lf 69825498701915) (lf 3309867)) (node (lf 319523) (lf 125908377247941) (lf 495452590436827174) (lf 138548129792016)) (node (lf 1532077) (lf 1941709) (lf 140203773452495) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 15772155968) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 16040845519) (lf 2023669)) (node (node (lf 97317584773257) (lf 139654889193596) (lf 97317584773257) (lf 97317584773257)) (lf 1482921) (lf 136903762043093) (lf 2089087)) (node (lf 120409073885339) (lf 11732696719620923932718) (lf 140202699612375) (lf 3162439)) (node (lf 99517145063557) (lf 14564253893) (lf 1908967) (lf 11275624488))) (node (node (node (lf 11074117765) (lf 16643981379) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 1843409) (lf 16980582645)) (node (lf 1946329107) (lf 12819325083) (lf 14967070931) (lf 3252619)) (node (lf 423372451980984334) (lf 35738289143840) (lf 6913040483) (lf 3318163)) (node (lf 15503532199) (lf 1044953874766020744) (lf 1958123) (lf 15302156388))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 14698569875) (lf 17114783959)) (node (lf 117110136283283) (lf 68723839311901) (lf 16980287693) (lf 3227941)) (node (lf 4362346513) (lf 1859779) (lf 9003074085041039229092) (lf 9663963152)) (node (lf 11879653541) (lf 1925339) (lf 9298226494919463764140) (lf 13087604776))) (node (node (node (lf 9887797121270329483268) (lf 15772450916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 52232641372183) (lf 16980599003)) (node (lf 14429642887) (lf 139101174472861) (lf 6510338135) (lf 3309873)) (node (lf 1368227) (lf 1630279) (lf 131407143297191) (lf 92369446043676)) (node (lf 1532067) (lf 5436465223) (lf 16040960209) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 53331750412305) (lf 2007219)) (node (lf 7674638256168252833928) (lf 2039977) (lf 15101272277) (lf 69826371108926)) (node (lf 144131132739452940) (lf 17114341567) (lf 1843297) (lf 3342663)) (node (lf 125906229436549) (lf 15638077639) (lf 16712016101) (lf 12886237248))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 1728595) (lf 16980549861)) (node (lf 1946329093) (lf 1548349) (lf 15101288661) (lf 3350935)) (node (lf 6509830173) (lf 12953575601) (lf 1876069) (lf 3309933)) (node (lf 1384489) (lf 876621) (lf 68726792429645) (lf 1925155))) (node (node (node (lf 1140924423) (lf 136353804124246) (lf 1140924423) (lf 1140924423)) (lf 1466419) (lf 5704925204) (lf 2023639)) (node (lf 117110136283269) (lf 68723570745373) (lf 1135030266031145164) (lf 3211559)) (node (lf 106113677893777) (lf 11953868503918561476612) (lf 9003074085041038983332) (lf 13087408144)) (node (lf 368675) (lf 7315529805) (lf 13503516619794991923246) (lf 125355600674856))) (node (node (node (lf 95118293082253) (lf 15435915366) (lf 95118293082253) (lf 95118293082253)) (lf 32988905898004) (lf 51682885550102) (lf 16846119099)) (node (lf 2214764553) (lf 139100905906333) (lf 69825364451415) (lf 3277107)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 9076870068535266164902) (lf 13087506460)) (node (lf 4094042157) (lf 6375989319) (lf 130857723297968) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e2339c5b30ce5 0x146a44cc37909e6 0x18cc25b82930906 0x12de06481048907) (w 0x11ea44dc6690d39 0x182c22e489d8882 0xc840fc489f8d0e 0x182c34e431b8636)) (q (w 0x228e27b847e9143 0x121a452c0c904f5 0xa4a453c6570a32 0x186c2af48a98466) (w 0x18c42bd45598ab2 0x18ac351455f8c4e 0x184c23d48ab8c4a 0x22be220845e915b))) (q (q (w 0x1a2a458c6570915 0x189424748b38cd2 0x14441c084898912 0x22d61b58470891f) (w 0x30413d48b781be 0x228e07888a29173 0x22ee40185c70ff1 0x22f642885c7108d)) (q (w 0x22fe31e86431125 0x1fca460c5370acd 0x202a461c8010946 0x231e40c88c58946) (w 0x1992464c44108f1 0x171c2aa48cb8c76 0x233e1c3848c919b 0x11e4468c60b0d31)))) (q (q (q (w 0x235633a869491a7 0x235e28983890911 0x200a46cc58510c9 0x1fca46dc63d0c6e) (w 0x1c9a46ec6430c82 0x7a41e286ef0e6e 0x23862f581f891bf 0x18dc40048e38b6e)) (q (w 0x101c46948e58c86 0xe2400f44038806 0x234e2f585fe880f 0x1bc60f486bf0de1) (w 0x7e2473c6110a9d 0x23a619183250b9e 0x7a475c3070675 0x15fa41cc7c71072))) (q (q (w 0x23be0db88ed8cba 0x101a478c32303f1 0x1104230440786a6 0x23d62e385fc91e7) (w 0x118247bc5c70bfd 0x1bbc0f448f98c26 0x23ee20a85f28ddf 0xf6247ec3ed0bf9)) (q (w 0x14cc20984af07d6 0x173c129860691ff 0x240e450847a9203 0x9fa482c2dd0d15) (w 0x12cc31a4907830a 0x107402e83b89213 0x24361b4855a9217 0xee2487c67f0c69))))) (q (q (q (q (w 0x9e2488c3630862 0x1834345491385ba 0x245e309827a922b 0x11e248cc4f508f1) (w 0x52c293491b89ee 0x1a2a48fc4f5123b 0x5f40e5492185a2 0x2496188833a9247)) (q (w 0x24a611d89278296 0x1ad2495c6750d45 0x2c375892d8e9a 0xbb417d81f8925f) (w 0x24ce188889a9263 0xf14005892d0e49 0x24d62de8688925b 0x246249bc74d0e49))) (q (q (w 0x174c2aa49398882 0xbbc17f81f88ba7 0x24f60c2854e9277 0x1af249fc4fd0a51) (w 0x9b405946bd8d7e 0x1174307854a8d7f 0x250e13786349283 0x24ca4a2c1850395)) (q (w 0x19dc31a493389d6 0x2526066845e928f 0x24824a5c23b0679 0xe74302494d8cd2) (w 0x102c2e883d8929f 0x25461a986050bfe 0x7e41ce85d10bf9 0x19ec33e83d90cca)))) (q (q (q (w 0x1a9420985bb0c32 0x5dc1a9828b0d56 0x181410685fc92a7 0x193c0dc895292ab) (w 0x19924a9c5770ae6 0x256631d89578946 0x256e31d84970cc9 0x25762fe89550bad)) (q (w 0xcf24afc67d03f1 0x128c421496185a2 0x2316462866492c7 0x230c168894b129d) (w 0x56c2bb85730cc2 0x199414e8299118a 0x24fa462c5730c9e 0x258249fc605083a))) (q (q (w 0x202c0ad893f0476 0x18ec3f98853053a 0x15dc2b988c50c7a 0x3a408448c592a6) (w 0x252e0618778927f 0x1a1a4a7c41d0a55 0x259e2ab89658b7a 0x2a4b4c60b08bd)) (q (w 0x259a35ac6b70d6a 0x5f40c2887d0c72 0xb4413d827f0c1a 0x259e31c85548d6f) (w 0x1adc4b5c29d1039 0x6dc2ba85730fd6 0x1ade46280c912a6 0xe1c4b6c29d1019)))))) (q (q (q (q (q (w 0x19a434582d1115e 0x1ade46280c90d6e 0x9f4462c61308bd 0x8bc114834492df) (w 0x25c614c8804845f 0x1fd24b9c4fd0a4d 0xa641bb83871146 0x19c08446b78d6e)) (q (w 0x25de229890e92eb 0x1a1a4bcc0e90209 0x2d4231497b87c6 0x6d60da81f892fb) (w 0x9ea497c92f03d1 0x248416880c90c1a 0x1bae37581e89243 0x25fe22f860b0d0d))) (q (q (w 0xf124c0c6090a95 0xbac0fc47258e4a 0x182c34542eb85f2 0x250a4c2c45d1307) (w 0x255411481f90cf2 0x42a4c3c1770c0a 0x171c2ab498980ba 0x26361f385fc9317)) (q (w 0x9f24c7c8f904f9 0x3244a549918192 0x264e2ea85569297 0x1dea4cac35908c1) (w 0x26660ad899782a2 0x2a4cdc60d0d39 0x42a357c6b10d5e 0x61443d46b18192)))) (q (q (q (w 0x225a4cec63911b6 0x11e448c84eb0d56 0x267e2bb864f06ee 0x267a4d0c0f10209) (w 0xe1c43084410516 0x268e0a88526933f 0x1a924d2c1451341 0x3a423f49a7863e)) (q (w 0x257e2dd895e9353 0x26424d5c0c308bd 0x149a4d6c16d02e2 0x1adc4cf49af89d6) (w 0x26c613782bc933f 0xf624d9c6750d49 0x16d42e689870962 0x15d42bb83530bfa))) (q (q (w 0x18dc3328383073a 0x12c62b9864f133e 0x214c4c3843f1231 0xddc251839d109a) (w 0x26cc33284b10aea 0x15dc31b85730516 0xe1c4b145758c9e 0x193c33284b10aea)) (q (w 0x156a2bac6370ae6 0x314085496386e6 0x12c435b8850930f 0xb4449a44b18aea) (w 0x1ade48a827a8aeb 0x24124cfc25f04f5 0x4c419b49b58cd2 0x26e611d8600936f))))) (q (q (q (q (w 0x26ee22882710c69 0x12c24dec1b70fa5 0x12c62b9864f12b2 0x122a4acc0cd04f5) (w 0xae431a49bf889a 0x13dc48e42b98576 0x2706122833c8577 0xc124e1c2dd0ef5)) (q (w 0x9fa180c30103de 0x27160c283058192 0x21f442989c785a2 0x18dc31c863b112e) (w 0x272e0be827e9393 0x27244e6c4a50cc9 0xa64402829d103a 0x254c43881b70fd6))) (q (q (w 0x15ce25885730c9e 0xcf24a9c44d08e1 0x1a724e4c2d7029e 0x274628489cf8622) (w 0x274e13e86110a99 0xfa630283e90bfd 0x275600d801701f1 0x275e23e860f0acd)) (q (w 0x237a4ecc0c3115d 0xec2086c10d021e 0x8624edc499086e 0x15f24eec2550bea) (w 0x277e327858f0a76 0x121a4f0c511090d 0x12324f1c4530a1a 0x197c07a89e588aa)))) (q (q (q (w 0x27a607a883893cf 0x15c630185710c0d 0x1a9a081c0e90205 0x27ae32f831f0a26) (w 0x27b631d889d0fe5 0xb9e17382f303f1 0x1cb4387c7510e1d 0x176c2ee88de93df)) (q (w 0x27ce21b83b893e3 0x15a24fac53b0af5 0x170434649f78356 0x14ca4fdc2df13f3) (w 0x225a4fec4290a22 0x15b24ffc8610a12 0x124c4df4a0186ee 0x28162ec85789407))) (q (q (w 0x2272503c5c70d29 0x18a43524a098a12 0x28362f186a29417 0x283e2d084370c09) (w 0x15ea35ec6bd0015 0x144c2444a118caa 0x163432d857c9427 0xc944784a158a76)) (q (w 0x23c629b8568864b 0x157250bc5131161 0x14dc2b64a198b8e 0x287633489d09437) (w 0x155250fc95f0d49 0x7e2510c5c906ca 0x2812511c2f505d2 0x7d41814a0586ee))))))) (q (q (q (q (q (q (w 0x14ec2bc430383d6 0x289e334869a944b 0x1aac35385eb12bd 0x28ae18386a69453) (w 0xd841e289370e21 0x1aa431086aa926f 0x1aae284889a8d53 0x5d401b82110349)) (q (w 0x8462dd8680806f 0xe4a2f9c5b70be5 0xd5c29e439386a6 0x11661aa84588a7b) (w 0x123a1bac35106e9 0x5dc0de448f8932 0x175e2da85d6837b 0x6820d2c1750349))) (q (q (w 0x5d40d341a182ea 0x6a60ba81a8834f 0x23ea0d1c1750345 0x19444ad46818b6e) (w 0x256e31b899c91f7 0x170a2e2c5ad0b89 0x5bc0d845c38b5a 0x6ce0b781b28363)) (q (w 0x112a133c17104cd 0xd241b0444b869a 0xdf61a5837c86c3 0x6321bfc34b06fd) (w 0x16bc2f0418d82da 0xd7e1a4835e8bc3 0x14e22efc5af0bbd 0x5b40c745398b62)))) (q (q (q (w 0x6460b68190831f 0x243246bc49911ad 0x18fc4c9490d8c8a 0x258e32289629327) (w 0x23fa241c6250905 0x7c44a848ff86a2 0x100e282840292a3 0x27b24cec5af13e1)) (q (w 0x1aec005463d8c7a 0x1ace359800a8d77 0x7a2005c6b90015 0x1ba40f446b98dce) (w 0x7a637681e88dcf 0x99a374c6fd04cd 0x1bec13346ed8dfe 0x1bf638082668df7))) (q (q (w 0xf12133c6f904cd 0x1c8c1e246f98e42 0x1c0639383c48dff 0x112a1e2c7290789) (w 0x1ce429c444b8e6a 0x19ce3a986728a73 0x1ae238bc74f0e2d 0x1d3c13346b98e9e)) (q (w 0x1be63a786f884cf 0x1b52362c7510d89 0x1d4438246d58ea2 0x1c863a8873c8e0b) (w 0x1b9a359c7510d65 0x1d4437d46e78ea2 0x1bfe3a886fe8df7 0x1b0a225c7510895))))) (q (q (q (q (w 0x1d3436b46c38e9a 0x1b863a686e08daf 0x1c6a388c74d0e21 0x1d34374471b8e9a) (w 0x1b663a386d88dd3 0x7a2005c7470015 0x1cdc36441e98e8e 0x1b3e39b86ce8d93)) (q (w 0x1c4a368c7370da1 0x1cdc38e47138e6e 0x1c8e39b87308e3b 0x1c0235dc7370d75) (w 0x1c2c36e47018e6e 0x1b9638586e48dbb 0x7a1e7c3cf003d 0xd4400f435586aa))) (q (q (w 0x1c2e3d1801e86a3 0x7a393c835003d 0xd4c00f4347868e 0xd5e1ab801e86a7) (w 0x7a1e4c3c9003d 0x1f5c00f43d587aa 0x1cc6416801e8e53 0x7a39ac821003d)) (q (w 0x20f400f47379012 0x1cf6420801e8e73 0x7a3a3c825003d 0x20a400f474d9062) (w 0x1d463f8801e8e9f 0x7a3a9c75f003d 0x741ec401f8efe 0x1d7e3d383d8803b)))) (q (q (q (w 0xf62009c01307b1 0x1f0c3af40198032 0x14f60bd853c87b3 0x1c9a385c16b0e15) (w 0x1e941a347278f82 0xd5e0bd8356868f 0x1ca229cc1730a71 0x1edc39847298f2e)) (q (w 0x1cd63d587348e63 0x1ce239bc79f0e6d 0x1f3c39e47398f96 0x1d1e3d787468e7b) (w 0x1d3a3a6c7bb0e99 0x1e6c3a8474f8f66 0x1d4e3ac87528ea3 0x274a00fc775003d))) (q (q (w 0x16f42ae4759830a 0x239c13c475f8d1e 0xb443c8477f830a 0x98449747a3859e) (w 0x9ec0c187a784c6 0xda41dc47c384fe 0x20e23ebc4370b42 0x222c0098019003a)) (q (w 0x10dc1b683b88fe3 0x19742be48098b42 0x17f2412c1b71043 0x62414c5c9086a) (w 0xcda416c50f0a2a 0x20d616788318622 0x16b410083e311bd 0x1de241ec54d0a9e)))))) (q (q (q (q (q (w 0x15ea420c2d105ae 0x11c2473c5e3036e 0x182434349d3892a 0x110c49649ed8a9a) (w 0x28b603089f1888a 0x24ba517c8f904f5 0x1a9a518c1ad035e 0x34c39a4a338cea)) (q (w 0x28de05f810a946b 0x1a8a51cc4f10a4d 0x72a51dc5d909d6 0x28b251ec16f02da) (w 0x30c085845f00ca 0x28fe09c8978945b 0x28ca520c4ef0a4d 0x3ac0824a438cae))) (q (q (w 0x145c3f84a458176 0x26cc5218417148f 0x5f41424a498cae 0x293613480b51497) (w 0x293e17281e90e0d 0xd7a366c00b0d99 0x29462a5854d030e 0x2922529c3850761)) (q (w 0x229a524c8d507de 0x2dc35d4a558702 0x6400e873694af 0x6439e4a598026) (w 0x27a52dc8910026 0x1a7252ec07900de 0xd740174a5f8626 0xbe0c38065018e)))) (q (q (q (w 0x298603080ef0211 0x5b40b9854d0f69 0x299607b873c94c7 0x16b42d986891119) (w 0x29a638182e094cf 0xd7a535c5b30d0d 0x19b43454a6d80ca 0x22da538c2cb14df)) (q (w 0x13643f848b78c92 0x113424a8a55098e 0x27a607b89e894e7 0x29d610f82210d35) (w 0x29de1a6834908b9 0x7340b780490d5d 0x31c05d85490212 0x108c22f845d00ce))) (q (q (w 0x1cfc37c87230886 0xf7c1fc85c50e76 0x16b453b852b0a4e 0x24b253cc201028a) (w 0x29f651c8a7b81de 0x23542e7831b1485 0xa1405a810a94ff 0x20f4134817d038e)) (q (w 0x1bfc0f381e50b62 0x9a45254a818e5a 0xf1435e8049039a 0x42440a80b50176) (w 0x108c03382450216 0x9a41424a4b9502 0x42402481cc9507 0x28e45254a8580c2))))) (q (q (q (q (w 0x298c53b82fd052a 0x29e44a0835d06b6 0x14ac29383f90c86 0x28e45404a87828a) (w 0x1e4a540c2f10c86 0x1dd43c684fd14fe 0x108c033810b0186 0x13ac32182f11502)) (q (w 0x30c0904a7f87f2 0x1bfc0f0878b00ee 0x1de211872d0d8a 0x42c362c0c30ef5) (w 0x1da540c067048a 0x2a0453b8a4b057e 0xfe45438a7f1472 0x190c0a2852b0a4e))) (q (q (w 0xd741ad8a6314ee 0x1bfa03bca791282 0x292e211872d1472 0xfe414a881b048a) (w 0x22340a2852b0a4e 0x29e44a0835b00ee 0x1cec2e2407794ee 0x1bca53cc5ad0df2)) (q (w 0x1caa379c2490d72 0x294253fc4230df2 0x1cb438786ff069e 0xe1c2434a818846) (w 0x8042e24a878cb6 0xd7c35e87149513 0x2942545c3490056 0x1c845448a810b62)))) (q (q (q (w 0x2946211872d0e1e 0x2a3622684950915 0x29461fc84f114a1 0x2a3415f89b71015) (w 0x9a405a80e9050a 0x71c08581090cbe 0xf741ef855102fa 0x26de32184eb14a2)) (q (w 0x3a4528c6571519 0x914084880b103a 0xa5427e89b700ce 0x149c275852b00ee) (w 0x16c42a649b7828a 0x18d42f1853c951f 0x19d432b892b04d2 0x202c40b881d089a))) (q (q (w 0x8cc4984a918c86 0x15b2549c1770b6e 0x3d439c4a958c22 0x2a3445b8a9781ee) (w 0x225c32b844d092a 0x26dc42884fd09d6 0x1de03b81450a4e 0x7324dbc5ad14d5)) (q (w 0x1a3a535c16f02da 0x2a6e2e08a9983fe 0x2a762df835b1281 0x14ac1fc89b71495) (w 0x108a54fca9d14ee 0xb145374aa18e46 0xbc05d8a7c9547 0x24c085810914d6)))))))) (q (q (q (q (q (q (q (w 0x29dc54e8a9f00ce 0xbe29583f9136e 0x1c8c34385bf0845 0x92437986f70cda) (w 0x14ac1fc8a9b136e 0x16f42f186028127 0x20fc2b5854b105e 0x15ae1a58349069e)) (q (w 0xfe44db84f114fd 0x15ae295841d0ad6 0x16fc1ee89810d0d 0x88410e856a9303) (w 0x14ac4c0823b0126 0x1c4c37b4093828a 0x78c2a7824906be 0x24c001816d02e6))) (q (q (w 0x51429589811536 0x26dc55086ee8127 0x2a8c295898107f2 0x1bde4f784228ad7) (w 0x5b40b9854f06be 0x24c11e856b0006 0x14ac4c083f91536 0x1b340684093828a)) (q (w 0x202c528881c8d9b 0x4240748295048a 0x13f4017809300ce 0x1de03b84eb028a) (w 0x1dc049c1450a4d 0x27be025856c80ef 0x2946110821d11e1 0x29f603280c70215)))) (q (q (q (w 0x27c254dc5370a99 0x29dc22f846306b6 0x2a862028566953f 0x2a4440d4aa587fe) (w 0x27be02489ee9523 0x1812553c3dd06bd 0x14dc2a54aa98bc6 0x92637a82489557)) (q (w 0x16b454486f10e81 0x16cc2d78698955b 0xc2c338869c955f 0x2ace2f186a89563) (w 0x15e255ac64910a1 0x178c2cb8ab7870e 0x2aee29b89ee9573 0x1a6255ec43b0765))) (q (q (w 0x13e627c852907f6 0xcda547c5ad151d 0x28c3664abf8616 0xff61fe85289583) (w 0xcda561c03d06a1 0x2042562c2c50612 0x125445b4ac7852a 0x113407b80f50e62)) (q (w 0x2b26423865f151a 0x117a565c0290399 0x2a12054c0bb0152 0x1bac35d86d70322) (w 0x23a434a4a858dde 0xcdc33a82bf1486 0x1edc27e813110fa 0x21ec32184eb10ee))))) (q (q (q (q (w 0x9d40548a851546 0x29f441587b510ea 0xf41ba48e982b6 0x21cc2cb83870766) (w 0x1174142860f0ada 0xf6c1ee864305fa 0x2a8c211837d10f6 0x2a143c3872f0e3e)) (q (w 0x2ec06186b50d7a 0x17403081c5016a 0x9a44748109020a 0x20ac3da887504ea) (w 0x1074120823d048a 0x56c53e845b07f2 0x149c29584eb1592 0x6439848e982b6))) (q (q (w 0x2a62564c013003a 0x23a45634a998402 0x1940e8407780ee 0x125446748e9830e) (w 0xc3419d4ac7889a 0x2ad63218ab4959b 0x2b3e32b85e30afd 0x29360858a4d03a1)) (q (w 0x412561c1751585 0x13ac2444ad18262 0x205c52c4ad381d2 0x2ec35a872e94b3) (w 0x1840338a9f0846 0x19ac53d4ad594ee 0x42415f80a30d16 0x26dc56a8a4d0216)))) (q (q (q (w 0xfe453b8a7d153a 0xf741ef894095af 0xcf438282e49283 0x79c0f088150e5a) (w 0x7860338ad50846 0xcf43bd82fd1035 0x9d40f08a4d057e 0x1cbc21141e194fa)) (q (w 0x111403080670d6a 0x784061845f0216 0x149c1fc8ad71282 0x28f453e8a770a56) (w 0x12ac2a4868683c3 0x1ad44f8872508ba 0x7440e780a90092 0x29f44db8ad50212))) (q (q (w 0x293a024c3f914ee 0x73c15482230302 0x28b419e833b03a2 0x124446881b15aa) (w 0x14ac293894107f2 0x12651e8a7d14ee 0x15aa172c2d70679 0x1be42e08807159a)) (q (w 0x108c39584f11502 0xfe403b8a3d00ce 0x14ac4c089b70a4e 0x29ec19d88068e0b) (w 0x42c05184f10262 0xfe44748a3d0212 0x14ac4c089b70a4e 0x1c1603b87050e57)))))) (q (q (q (q (q (w 0x1bde55383dd0ded 0x14dc396c6e10365 0x2a3c2a782230dd6 0x81c19d8a3d0396) (w 0x1bdc541817d0aa2 0x29340828067016a 0xcec18482bf0262 0x2ad41fc88e9067a)) (q (w 0x1dc27e8a9114c2 0x1c1429384eb0a56 0x1bde338869a8aa3 0x13922a8c2950aa1) (w 0x24aa382c47107d6 0x190c0244a2d8bd2 0x2352024c27503c2 0x190c17d81e18b9e))) (q (q (w 0x154403b8048949b 0x2a122a8c145052a 0xb5453e8a45061a 0x20ac3da887504ea) (w 0x56c19e833b0552 0x2a0600e835294f7 0x22dc52a84870032 0x113424a84c709b2)) (q (w 0xb9453d8787108e 0x13ac32b88770f6e 0x21ea53dc15b0a4e 0x149c2758a7b1486) (w 0x1dc0ad833b060e 0x21f253dc5511022 0x56c19d8a7b0622 0x1de2a880771022)))) (q (q (q (w 0x15461ee83df113d 0x28e45308a451259 0x1cfc2e14a7b94fa 0x1d2c2ef4a858e02) (w 0x1fc2e782189523 0x2ad638d8724954f 0x124203bc29500ed 0x24ba56ac6ad0522)) (q (w 0x2b1453e8a61148a 0x2aa2497c241047a 0x249443e4ad78476 0x2b5c4b9887c95b3) (w 0x160c12287670876 0x2b5e2c5858910e6 0x18a431789af15a9 0x196c56785e30af2))) (q (q (w 0x160c4088ad715b2 0x162c2c48873070e 0xc6c352407780ee 0x51414a807695ab) (w 0x2b5e335868a80ef 0x2b662cb85e30af5 0x15aa56dc5eb1261 0x149c122823d0482)) (q (w 0x248c5414add8b16 0x1e0c2b580dd0446 0xb9415f82d500ce 0x2b7419e833b0e56) (w 0x1cae1628abe8ad7 0x248e11e82410ddd 0x15ea55fc30f0675 0x15aa56ec5e70372))))) (q (q (q (q (w 0x162c40685270f5a 0xc94519456b8c92 0x293432c87af10ba 0x13ac2b58adf90c2) (w 0x15ae03b88570a4e 0x210c024802f15bd 0x162c29384eb0ad6 0x218a017c07710ae)) (q (w 0xbe03b802f12e6 0x7400980190e8d 0x1964352404990ba 0x51414a802e80ef) (w 0x15ae047809a805f 0x1f14539892f109d 0x237a497c8371112 0x217a56fc4f11546))) (q (q (w 0x24be0178895125e 0x2b7c16b85bf0d1d 0x14ac1fc892f0f1e 0x22243e2823d0482) (w 0x24be0178879106e 0x178c248862f0af1 0x29ea56fc597070e 0xfe441b88890f8a)) (q (w 0x2254539884f0a56 0x29cc4278a9d10be 0x1e3a539c89510be 0x21e44978a7305ca) (w 0x20644b98527005e 0x18a435642e5805e 0x2b7c2bc8291125f 0xe1c32d85e3159e)))) (q (q (q (w 0xa4427e88948523 0x220c2c1852709d6 0x217c17288790b0e 0x3dc24642e5805e) (w 0x1a9a539c65f0712 0x29ee33a8a4d064a 0x292256fc44d0921 0x293419289b315b6)) (q (w 0x22fc449888b0f8e 0x110c22e4a498cbe 0x47e1f0811e95b7 0x29241f0c9731129) (w 0xbe017885f05ca 0xba172c31b1451 0xc6c50f402f852a 0xa4250fc255049a))) (q (q (w 0x178c1f442918b2e 0x178c50f8a498b2e 0x12542268a8695c3 0x2b8e1c383b6950f) (w 0x10c43f84ae58b2e 0xba574c42715cf 0x19e434a402f828a 0x2bb61fc852695d7)) (q (w 0x225a017c299005d 0x173c34a4aef89fa 0x1ad2578c1f91262 0x29865308a4514fa) (w 0x296a579c0191585 0x153a52dc891003a 0x10842954af58382 0x95412681f88843))))))) (q (q (q (q (q (q (w 0x1244317857c95ef 0x37406f801e95f3 0x2bf612e876a95f7 0x2a061c083891501) (w 0x22da57fc0d706a5 0xd9c1dc4b01889a 0x35c57d44338866 0x10ce037843295f7)) (q (w 0xeba29ec5b90a79 0xeba581c3b7006a 0x35c2384b0586ea 0x8462598210960f) (w 0x2c261c480f70911 0x2572585c6690d31 0x17ac3524b0d8bd2 0x2c463268664961f))) (q (q (w 0x2b32589c2970fbd 0xb5419e423f847e 0x2c5e2a2845c962b 0x207a58cca510675) (w 0x2a942944b1b94ee 0x2c76026837c954b 0x170c1b087130e7d 0x117c103802b163f)) (q (w 0x16fc1ad889e9643 0x2bb6576852a913f 0x2c8e1fd83f70acd 0x17844784aa5954a) (w 0x16642f18600964b 0xe1c0db8ace964f 0x90c19e4acf8b56 0x2ca628b84868487)))) (q (q (q (w 0x2cae2f185970af1 0x239a55cc6571571 0x31c23148e78b32 0x15cc2bd4b2d86ba) (w 0x15ce32686970af2 0x138a597c2d10d11 0x149a271c4e90796 0x104c1c944e982aa)) (q (w 0x2cce31d84709663 0x1a7259ac6591365 0x178c50f4b3789d6 0x17243034b398caa) (w 0x2cf627e89a29677 0x16c11985770379 0x1abc38683608aef 0x2d0627b8522967f))) (q (q (w 0x2d0e2e5819d0aad 0x2d162bc84b10af5 0x2d1e0a584f70a51 0x259a5a4c53b0aad) (w 0x12325a5c58f0a76 0x6ec4ef4b4d889a 0x2d3e20e860293bf 0x10225a8c0c908bd)) (q (w 0x193451944038806 0x2d4e11481bc8813 0xcf25aac4370c0d 0x14ca5abc2d51532) (w 0x2d6e24c8b59886e 0xd241a680c908c1 0x2d7e29d863496bb 0x118a5b0c0c10209))))) (q (q (q (q (w 0x17ac3544b638186 0x2d9e1c1857896cb 0x28325b4c58b0a9d 0x196c55b4a0d8caa) (w 0xd341a5847c956f 0x17a428a86a896d7 0x281e31f8a0696db 0xd3c1a4818516d1)) (q (w 0x2dbe334861496d3 0x233a5b8c2130341 0xda423848cf8cb6 0xe1c21b8b0296e7) (w 0x2c165818b0496eb 0x2d5421b84990b9a 0x19d417a869496ef 0x14ca2eac5d50c7e))) (q (q (w 0x104c246442b8856 0x125c2454b798916 0x16a45884b7b8ca2 0x2dfe327866496fb) (w 0x1aa25c0c3eb08e1 0x91419d4b838bd2 0x2e1e2ec8566970b 0x2e2632785950cc9)) (q (w 0x4225bfc58f16fd 0x167c3324b8b8286 0x121c02c848a971b 0xe3e1c78488971f) (w 0x19925c8c14b0675 0x19925c9c6370ca2 0x15ca5cac6510936 0xda42aa45738bc6)))) (q (q (q (w 0x274e22689d2972f 0x4625b9c64516e5 0x53c19b4b998976 0x2e762898b5a9737) (w 0x181a5cfc143066d 0x171c5754ba184b2 0x2e8e115860295d7 0x1aa25d2c45116e5)) (q (w 0x2dba5d3c40d081e 0x15fa5b7c34f069a 0x9e25d4c65b070e 0xbf45034bab85a2) (w 0x109c3024bad8cea 0x42c485852a975f 0x16841b483ae9217 0x15625d8c381084e))) (q (q (w 0x13dc2934bb382fa 0x2ede0a58336976b 0x122a5dcc3070525 0x18bc2aa4bbb88a6) (w 0x156c5b88554977b 0x15625b8c61d0c5e 0x197c1494bbf8b96 0x2f0e11285e09783)) (q (w 0x20d24dfc65f137d 0x144c3514835827a 0x28b628a8a2c978b 0x45622b81150165) (w 0x11f25e3c5cb0aad 0xd2c4118bc981e2 0x2f2e58d8495069a 0xcda5e6c2fd0509)))))) (q (q (q (q (q (w 0x1bc1d84bcf85a2 0x2c0c1f6837497a3 0x10a45864bd3875e 0x7439a4b0d878e) (w 0x2f5642680190026 0xe4a5ebc44108f9 0xebc1dc841500a6 0xec236837497b3)) (q (w 0x2f6e32a857888db 0x250a563c65b158d 0x19542bf49438cba 0x1284465457f8bc6) (w 0x2f7601e81a09197 0x6c25efc2fd0ef5 0x2f862b3856d044a 0x2cd2412c53b1049))) (q (q (w 0x4ec5b04b35864a 0x1e9e3d3827a97c7 0x2ca632b84531651 0x14a25f2c2db0d15) (w 0x3c423d4be78292 0x20925f5c44117d3 0x81434745938b26 0xdfa412c2db04f2)) (q (w 0x5c45d54bed87ee 0x2fc63cc8bef82da 0x240e28483111205 0x2fce2c482970f29) (w 0x176c37c844706f9 0x1c5c3dc85690ada 0x16fc1af870d0b2e 0x18543da8a630a9e)))) (q (q (q (w 0xc0b8816f0b42 0x1e840b9816d000e 0x1be633485830f7a 0x2c023d0c2d71735) (w 0x176430147bd892a 0x298c3dc85bd0ad2 0x1d5c2d085970876 0x1e7451e823b048a)) (q (w 0x5bc14b82950f2a 0x20c2580c58302e6 0xb5c19b4bf5857e 0x240e078890297ef) (w 0x2fe635684eb08f5 0x20c24fac1b913e9 0x16f42a64bfb8286 0x27d430087b517fb))) (q (q (w 0x9143ab85e70876 0x5cc0b68a3d0476 0x179c4fa4bff8cba 0x19745ff858b0f6a) (w 0xe1c50a4bff8f72 0x30062c587b5142b 0x17841be871b0e89 0x1a5c2b685690802)) (q (w 0x78c0b9800702de 0x1e5414c87c50b12 0x1812003c7b9052e 0x9142ec87570876) (w 0x5bc51e85690476 0x2c045f98c0382e6 0xa543ce82970f2a 0x1e745ff82990f8a))))) (q (q (q (q (w 0x2c0414c87c5052a 0x725f9c2970f2a 0x2b0c1b28455128e 0x251e2e385570aaa) (w 0x121c24c84fd0f61 0x185434c843f09d6 0x17944a387c90cd2 0x6ec2bc87cd0bb2)) (q (w 0x5c460083871572 0x14ec32e81730f7e 0x16243dc858b0f6a 0x2ffe4b28554928f) (w 0x185422087a906d2 0x5c42f187cd0cd2 0x72600c53b02e6 0x172438581f90cfe))) (q (q (w 0x24342aa819f033a 0x185422087a906d2 0x1efc0b581710cce 0x6ec3238bf302e6) (w 0x14ec2bc83830af6 0x1974580858b0f6a 0xa643e285890f72 0x1f325f9c2970f2a)) (q (w 0x11e433484eb1156 0x2fcc31a843f0c2a 0x5c4600857906ee 0x1ee429d865d02e6) (w 0x191c4a387ad0b12 0xa5c3ca858b0f6a 0x9a414c87c51602 0x3016220845c97e7)))) (q (q (q (w 0x15541ac83690f52 0x1eb45f987c90b8e 0x2c043238269128e 0x1ee42c587b50a76) (w 0x1f1414b87950b12 0x234423d49478532 0x178c48187cc91a3 0x300c3dc843b0c02)) (q (w 0x8ec58082950f3a 0x7340338757147a 0x1e544a3816d02de 0x171c3e44bf3852e) (w 0x301e2de866914c6 0x171c3e48c010c09 0x1ee421d8a630c8e 0x16f414a879d1806))) (q (q (w 0x28f411d8b0117e6 0x5bc0e680670eae 0xa5c3ca894702da 0x300629d8ab897e7) (w 0x1eb460387cd000e 0x251c2de8a6317e6 0x171c34387c8800f 0x251c2de800714c6)) (q (w 0x8ec21d8606800f 0x19c3ab80071602 0x5b40b78a3d039a 0x1e4a382970f2a) (w 0xddc1c38a1b0f71 0x42a4a3c3b702de 0x19c0e64a6380ce 0x2fce009870a9603))))))))) (q (q (q (q (q (q (q (q (w 0x1c2a601c5cd11a9 0x301e0098019003a 0x2dca4c9c19d1325 0x302e2268c09892a) (w 0x30362f186551365 0x1a625f9c01917e5 0x42a607c66909ea 0x16fc1af414d829a)) (q (w 0x5b4001854f0a9a 0x1c5f8400382e6 0x1ee423a856c97e3 0x15541ef853b0a46) (w 0x1ec434385bd0b86 0x19141b48b73093e 0x1c3c39080030f6a 0x10fc3d481df02de))) (q (q (w 0x9f405a81730c2a 0x1c3cc816d02e2 0x11d600c870a8007 0x1efc26c84c7180d) (w 0xda429d8bfe8e17 0x162c3dc87b50c8a 0x922387c5830b12 0x28f40f181df0006)) (q (w 0x1f1438781cd00ce 0x5b40b787a9053a 0x2fc43ce829b0f2a 0x1f3418f83448007) (w 0x1d5c0af80030df2 0x28f40e6823b00ce 0x30415f87730e1e 0x9f413c87950f8a)))) (q (q (q (w 0x5b40b7829b053a 0x5c400387990f52 0x1c2a001cbf10f3a 0x1ee42f18605084e) (w 0x160c5b987b50b0a 0x78e0a28bb483bf 0x9640ef849f0f62 0xb743b986690f9a)) (q (w 0x1e640b6817104f2 0x77e5f8879d000e 0x11d2124c5e9175d 0x1ed448685c90336) (w 0x181c2f187b90b0a 0x113c31787bf0c0a 0x11d62c1824908a2 0x92423a843117e5))) (q (q (w 0x113c2c187bf04b2 0x2d413e447588a2 0x2fc43ce847503be 0x1c3cc816d02e2) (w 0x1e720efc6690f9a 0x77c3e282a317e2 0x18ec2518b1083bf 0x15542e58ad488eb)) (q (w 0x178c32283690a76 0x162c3dc87b50caa 0x1e7423a87c50b12 0x5ac0ef879517e2) (w 0x19a43e686670f7e 0xa743ce41df8b06 0x1c2e0af834488eb 0x73411d80670eae))))) (q (q (q (q (w 0xc7c14d8795147a 0xb743b9816d02de 0x5b40b88279057e 0x19a43e680070f32) (w 0xc5f8879d03be 0x128c5be40038f52 0x1c4d6879883bf 0x9f2001c0030e43)) (q (w 0x1c3cc816d02e2 0x28f62f58a228f63 0x1e5256ac4f50a4d 0x13d40494baf8536) (w 0x2fce0a2852897e3 0x13e41fb860b1231 0x27d632e89f487ef 0x304603c4db0ee5))) (q (q (w 0x1ea40b6817104fa 0xc3e48c118e42 0x15ca001c0070f32 0xa3435345738b2a) (w 0x1f241678c069827 0x5b40b88bef04f2 0x1c843d480070f32 0x17ca23ac4750e43)) (q (w 0x103e2ff8607081e 0x181a5f7c2bf04f1 0x1e62603c5cd086a 0x26ca608c0071822) (w 0x30443e44c158bd6 0x2dcc4a387b48f93 0x10ec24a80030f5a 0x17403387570df2)))) (q (q (q (w 0xc3d6870f14d6 0x1f140b98615087e 0x1ea40b8866908ea 0x2ebc0038799135a) (w 0x2d43e487210f3a 0x2fbc1a246f98f62 0x5ac0b8867d15ee 0x1c3cc816d0f7e)) (q (w 0x1f34390879d063e 0x16245d7416b8df2 0x17642f187b90ad2 0x5bc18f816b0d4a) (w 0x195c390879d02e6 0xc3d686f90f9a 0x1ed20b5c4750f8a 0x15a422685851812))) (q (q (w 0x1ec405a80c90f52 0x1a942ec85e30f72 0x1f3432b817302de 0x1f1400187ad0df2) (w 0xe003879908ea 0xa6c3ca870f1601 0x5bc3d880c90f52 0x11d43e287c902da)) (q (w 0x57c3ab80070f32 0xc33389130ee6 0x1be43e6816b063e 0x1c3cc816d02e2) (w 0xe390879d0f92 0x1e0b0843914b9 0x11b20b5c34f0a71 0x18dc46a416d87d6)))))) (q (q (q (q (q (w 0x5c62268b7a82df 0x286a0b9c49f0fad 0x1614478446d8b0a 0x14e62c28aba88eb) (w 0x239a37cc64f1689 0x18fc575470f8caa 0x1d5e24a8bb08e43 0x8fa3b9c5851535)) (q (w 0xf4c586423f828e 0x1e6632c8a7a8f2b 0x2e123cec65515c1 0x190c57847a982ae) (w 0x39400780e68f5b 0x39e1e6879c81cb 0x1e762c4858b10e5 0x1ec63b385850ed1))) (q (q (w 0x24f23dac0ab13c9 0x2fc52b47b98a6e 0x7457940bf8006 0x1f162c287b88f7f) (w 0x7323e4c18b04f9 0x2cfa3e6c1af00c2 0x13543bd47d78006 0x281c314855691cf)) (q (w 0x1124076847c9227 0x251e43b8ac8927b 0x19d44d6c6590c69 0x295e02281b093cb) (w 0x42c08480a31515 0x3b423d4a6b8006 0x2b262c587ea94f7 0x11e407683791259)))) (q (q (q (w 0x2bfa496c003113a 0x114c2484ae181be 0x25ec22e4aeb8cae 0x2bce0fe819095e3) (w 0x2bfe27e84f710c5 0x2c3609f81490ea9 0x64009801d0ea5 0x55c1214b3f8ed6)) (q (w 0x196c1c389e28487 0x2dee1b58bd0968b 0x2ebe33784ff0d31 0x2346078850911a1) (w 0x2ec6078850108f5 0x237a5e8c71f06fd 0x2fbe00184ff0a0a 0x2e2a452c2611149))) (q (q (w 0xc0864c0981e2 0x2676001899c821b 0x28c23e1c0030f85 0xc41e4a318006) (w 0x1abe00186ae907b 0x1aca005c0030015 0xc4f846b38006 0x1af600186bc93e3)) (q (w 0x1aea35ac0030d69 0xc37746bb8006 0x1bc600186f08ddf 0x1ae2375c0030dd5) (w 0xc37346b98006 0x7a600181e88dcf 0x237a54fc003153d 0xc49148df8006))))) (q (q (q (q (w 0x1bce00186f29247 0x2982527c003149d 0xc3664a618006 0x2b060018ac08d9b) (w 0x2ab2545c0031515 0xc3d34aad8006 0x1e9e06a87288007 0x2432608c4af0a39)) (q (w 0xc445db4c178b42 0x306e35d86ee9833 0x4d605180a50269 0x307642b81850fb5) (w 0x1ee42a683e30b89 0x180260fc1850a6e 0x1b02610c2130412 0x6c2611c0690d5e))) (q (q (w 0x1d3a612c6eb0dc2 0x21ac00e80130032 0x26362e6898c984f 0x122a614c6bd0789) (w 0x30ae22a865f01ea 0x9f2616c5c70c0d 0x28f44d94c2f830a 0x30c60608780947b)) (q (w 0x5dc0da4c338192 0x8541068344836b 0x30d60a189a0841b 0x1c9261bc0ef0d69) (w 0x1ada61cc4f309da 0xc943564c3b819a 0x20e10b8082987b 0x2fa24acc2cf12b1)))) (q (q (q (w 0x9643f24c3f8a12 0x310e0c2896e9883 0x17f2620c58b1881 0x31162da85b7086e) (w 0x16d42dd863f0d29 0x19142c88b96988f 0x2f725cbc5b90b6a 0x19142ab855504b2)) (q (w 0x160c2dc85b503e2 0x1c320f8cc4110ee 0x16342bd4c418d72 0x1c9438d837e9893) (w 0x31360a0810a9897 0x14aa57ec06715f9 0x5642954c4f82a6 0x314e0a0810898a3))) (q (q (w 0xf5c1e68c4509bd 0x155226fc5a1188e 0x16e42da8c478b42 0x137e1a084df06d2) (w 0x148a62ac0c9020d 0x10746138c5789fa 0x16dc2d085fd188a 0x16d41eb83d3079a)) (q (w 0x16dc2dd86a51122 0x21dc19f84df0c2e 0x16dc2dd807689bf 0x316605c8a8a90ef) (w 0x74262dc2950ffd 0x161c11d818515fa 0x96462d84df0fca 0x2bf6060827e89bf))))))) (q (q (q (q (q (q (w 0x251a62dc6550d49 0x2e5c3ff81f1128a 0x1f9449c884d052a 0x15e40d581b706ee) (w 0xf3411d865d0af6 0xa7444583d707a6 0x16ec19f8c5b1122 0x16dc2dc8ab710ba)) (q (w 0x311461384df1102 0x7c61e683d307ae 0x1a1a1e6c6bd17a1 0x1bc454843d38cd2) (w 0xa4c1bb89a887af 0x137c2cb88808b73 0x2f742aa41f183e2 0x112430a44df8aae))) (q (q (w 0x220609e89248fff 0x2492445c3071721 0x3a45dc49398286 0x26a60a1833a928f) (w 0x2a4610182070a99 0x16dc2dd86571789 0xb0416686f0972f 0x9841318a30978b)) (q (w 0x3116168827e97a3 0x1c7a4e7c4eb139d 0x17743754c5d8d7a 0x205c11d888a98bf) (w 0x80c19e488b83e2 0x21de445887698c3 0x222e0c686d70dd5 0x1da631c66b0d0d)))) (q (q (q (w 0x1de2db85bb060e 0xcec0a784cf0f19 0x7c440b80770476 0x1e362758bea80ef) (w 0x1dc42686590d46 0x2e5c42e85b70b76 0x26a203bc87710d6 0xc440f888170476)) (q (w 0x1dc44881f1102e 0x7c6378874a80ef 0xcf2426c15b0679 0x19a4344487784ee) (w 0x31961688c18972f 0x9e2633c0c9145d 0x10fc22f4c69830a 0x31660648c5898d7))) (q (q (w 0x16dc2dd8659134d 0x13d4244885c8b77 0x42429480e909d6 0x1f943b5806702b2) (w 0x16ac1cf83ab0876 0x16dc301841d0bfe 0x224443580770b6a 0x180c21b88170b76)) (q (w 0xe7e03b85b50b6e 0x2b021d5c26104f1 0x1ae439d45bb8056 0x1f960ad852a8ed7) (w 0x153a40bca6b0f89 0x11b20c3c18706ba 0x21aa42ec1af06f6 0x180c20e84370fca))))) (q (q (q (q (w 0xe7c03b85b50b6e 0xe7e18586f680ef 0x16d607680f30d79 0x16de33682c90d11) (w 0x2f3a435c35911e5 0xc2c377489182b6 0x110457849a7861e 0x2f3e21e86029583)) (q (w 0x15a2636c6090ad1 0xec2637c223044e 0x5745c24c71883a 0x25643098948970b) (w 0x31d631f855698e7 0x31de03080f3020d 0x31e6023804d039d 0x31745f64c7b86fe))) (q (q (w 0xaa410186ee97db 0x73c0e886bb0446 0x3f4079833b067a 0x31840c84c5d81f6) (w 0x31860e781cb01fe 0x16d435e837b08f9 0x73c0218bd698fb 0xcd263fc1af06f6)) (q (w 0x320637e82b10556 0x1c94641c35b08b9 0x227423e83ff0956 0x2ec063844118ba) (w 0x1ad464086150b66 0x2ec06384410d76 0x31fe53b853718fe 0x79c376c6ed0c29)))) (q (q (q (w 0x10042f04c858b66 0x7044788c8788da 0x1d043a58a890ee6 0x13fc5584c8994a2) (w 0x16bc2ed86ef078a 0x2a243b981c111e2 0x31f435d87411912 0x29dc42e823d0482)) (q (w 0x110464180bb018e 0x322655186ee9513 0x31c35d823d0482 0x11040058c850176) (w 0x322e29b80bb018e 0xd2c1a48af508d9 0x14dc42e8a891916 0x1aec6444a8984ea))) (q (q (w 0x2a8257ac0bb018e 0x2c2a496c92d06f2 0x141423c8aa18802 0x321449687249913) (w 0x24b6220800b0d6a 0xed41d98437094d 0x9d463f8c34894f 0x11f2544cc351512)) (q (w 0x31e62da86bd18f2 0x31fe23e83ff06fd 0x322e23e83ff18f5 0x31fa642c5b11909) (w 0x1af438f8beb01e2 0x31fe05d80c70882 0x31fc646c0611811 0x2c6428af498ff)))))) (q (q (q (q (q (w 0x2ec063844101e6 0x31fa57ac23d0482 0x321462e4c7f94ee 0x11040798af50016) (w 0x31fa005c0bb018e 0x14aa544cc351512 0x2ec41e24af59282 0x320c078847d06f2)) (q (w 0x1f8c3ea844118fa 0xf340238c0898bb 0x3c444e847d07fe 0x2ec063844118ba) (w 0x2a265448c350faa 0x2ec06383ff0799 0x2f7e1788bde98bb 0x7340e8821d0365))) (q (q (w 0x130c2698a5898ff 0x2ec5d8892c990b 0x21740c38c83115e 0x24b613a84410a6e) (w 0x18423e804d0399 0x3f463f4c8381e6 0x3174359847d0dbe 0x2ec06384411906)) (q (w 0x190c5ef8a8281fb 0xaac1338a6897bf 0x15242a1868d0c2a 0x2fe2133c4ab08ba) (w 0x186430d85810516 0xbac32e8269050a 0x29642f7841b0112 0x1d7421c84d30986)))) (q (q (q (w 0x15241e9881d0282 0x1e7c0be80b509d6 0xddc40780c30ef6 0x71c084844108fa) (w 0x16d463c845d00ee 0x204c40a80c7078a 0x3f40c08267153a 0x9d445780c30176)) (q (w 0x206c27b85070882 0x5f406180b517be 0x24b454488af01fa 0x15241e9426797d6) (w 0x3f607e844108ba 0x201a133c29504cd 0x99e5448267052a 0x99c54482950fa5))) (q (q (w 0xbae1a487d684cf 0x150e21c85a10765 0x14aa2c0c4d51035 0x2a2622e892d87ba) (w 0x31e435e8af31905 0xaac30a46dd8dba 0xcdc156813297bf 0x8f449180850612)) (q (w 0x80c0ff81d097f3 0x2bc4347866d05c2 0x320c5798c7a85c3 0x1c1c35786d906f6) (w 0x19b636e871f0e06 0x160640785810ef5 0x110422e83e305c1 0x19c2a1875c85c3))))) (q (q (q (q (w 0x19b42c082e100ba 0x204440a880f078a 0x2dac36e847d06ee 0x2ec422e835904ea) (w 0x168425342e18882 0x18545ab8672894f 0x320415485651462 0x2fe419e833b18c2)) (q (w 0x298436380671762 0x11741b083bf0286 0x1aec36d86dd0e2a 0x110423e8061079a) (w 0x9d45b580bb018e 0x13dc28482e11812 0x2ec06380c304ce 0x3c423e83ff115e))) (q (q (w 0x73a170cbeb0882 0xb821b0c1cd15e6 0x17425342e1852a 0x116c33083591812) (w 0xddc13387df08e6 0x1f4c22080f108fa 0x99e220845d05c2 0x99a170ca890789)) (q (w 0x2cbc40a4267852a 0x9fa253c5ad0b66 0x15960c28543859e 0xb8e17181e90e0d) (w 0x160613f82070b89 0x19b61e28c8d0d79 0x1fdc4a584d51005 0x32400546738192)))) (q (q (q (w 0x1b6635d86fc8017 0x15042a486151906 0x12ac631845d1546 0x11f41ff866d0882) (w 0x11043398a9d0016 0x3243fe87ef0176 0x15062208bb08017 0x17c43a8801b05cd)) (q (w 0x1aa41a2843914ba 0x20140a0831f0eb6 0x3f43fd823b0212 0x31f463c804100c2) (w 0xffc2a083c50d7a 0x200c54e80f108fa 0x2c3f6816309aa 0x2ec4a584eb0882))) (q (q (w 0x3243fb87fd0fde 0x2b041e2400b80ee 0x3f627f85050cd2 0x2d5c36d8a3118c1) (w 0x1b1c35d837f17f2 0x11f4530806100ce 0x141c0a18c09158a 0x32436e871f01e2)) (q (w 0x1fb433984410176 0x1fbc5f5800b0ffa 0x150645782670192 0x4c1a282090341) (w 0x16842f482bf0ab6 0x11741ac83e30d1a 0x141c5d883c507b6 0x186431486670cf6)))))))) (q (q (q (q (q (q (q (w 0xc7c32c86a70d52 0x200c07e880502c6 0x13ac4a587f909aa 0x110405d800b0dba) (w 0x15045f587ef0ffa 0x99c45780c90fee 0x4ac083400b80ee 0x2c063806514fa)) (q (w 0x13dc5f5400b97d6 0x9fa005c00b01fb 0x1f422a0c2cd0312 0x2c133844116a2) (w 0x99e06488ae8017 0xeba336c2d513f1 0x1a362cb8673886e 0x181a363c597075d))) (q (q (w 0x1bf62e386dd8b42 0x15f2381c72d0dd5 0x8c56547078376 0x8c01481d08e5b) (w 0x16cc2d8861493f3 0x2a262cb857e94bb 0x2b2e0bf82cd04fd 0x1d6252fc67114bd)) (q (w 0x2f6a2c0c1850b02 0x2bc62c685e30a76 0x5aa50cc63f1431 0x1964149416b8e02) (w 0x2cd418f879e95e7 0x2fe603b86591366 0x1dc18f879f0649 0x1e1a630caf318bb)))) (q (q (q (w 0x31ee4328c7989aa 0x31fe2e385a10ab1 0x1baa1d5c2c90755 0xcf2640c309061a) (w 0x1a1a646c24105a6 0xa544024c8f8c1a 0x324e13089229923 0x28a449582b511c1)) (q (w 0x15540ba820f0c46 0x171c31f85a118fe 0x238603b8675140e 0x325632c831f1465) (w 0x28c42b44c979022 0x5fc16c827e9933 0x32762f18c5a9937 0x1a3c64fc3e30b85))) (q (q (w 0x14ec2f18c489943 0xc7c3534c498caa 0xa543fb4ca38cb2 0x223a653c80f194b) (w 0x32a603b87c10f32 0x32ae4028c950fd9 0x32b629d858d0aa9 0x7e218dc0770635)) (q (w 0x1dc47f41f980ee 0x24ee03b893a91ff 0x2572173c07705cd 0x1dc192495d80ee) (w 0x288e03b8a22864b 0x4a498c0771261 0x1dc00c401380ee 0x7603b801c8033))))) (q (q (q (q (w 0x1e62416c0771059 0x1dc50f479980ee 0x1eb603b87ac943f 0x2bda172c07705c9) (w 0x1dc59c4af780ee 0x2a0603b8a809673 0x1efa59ac0771669 0x1dc61e47bf80ee)) (q (w 0x6d603b81b4987b 0x223203bc0771479 0x6fc0054a3d936e 0x32c60098750995f) (w 0x32ce1128223144d 0x1a22534c6b914d1 0x32ac4014cb58c1a 0x32de00e87389957))) (q (q (w 0x4c00e80190e99 0x32ee14b800a9973 0x1fb265ec2951039 0x2d444024cbf96a2) (w 0x32ec14d8cbe9983 0xc6a65fc4410016 0x646584cc38b96 0x2f1a663c01d198b)) (q (w 0x2efa664c5a3032a 0x237a0cac5a3032a 0xafc3af4825904a 0x196462e8a288ebf) (w 0x4c00e8728977f 0x1e603c803e98bb 0x11f2665c2d10d1d 0x9e2666c6bd008e)))) (q (q (q (w 0x33346044ccf8c1a 0x333622080bb01e2 0x32de0098019196d 0x334616082cd0ddd) (w 0x141c666cccd0789 0x334e16b87768a0f 0x141a66ac0c90fed 0x11740158a7706b6)) (q (w 0x141e2208cbf115e 0xffc23e80f30fad 0xac53b80bb199a 0x32fc457844108ba) (w 0x8fc03447d78a0e 0x1abc60486eb0d82 0x164c3fd837b0d6a 0xb545e480bb06ee))) (q (q (w 0xf8c665868f0ff2 0x29dc65785070fae 0x110422e802b1546 0x2c65d8cbf115e) (w 0x333c345400b8a02 0x1fa2283c5490a03 0x1b06657800b052e 0x2c3608b511005)) (q (w 0x17ac498400b8882 0x23045e1846c8d83 0x168c2e385588faf 0x2f2629b854e9787) (w 0x252a666c0c90ff1 0x3c40a1810509aa 0x335e2208b510fee 0x309a66cc5ab16a9)))))) (q (q (q (q (q (w 0x1e142f484dd0992 0x32ec27b8cd699b7 0x412005ccbf0016 0xb1419b4cbf8276) (w 0x337602f810899af 0x337e125825303f1 0x2f8a670c5ab03ba 0x3c465f4ce381e2)) (q (w 0x1fa464a87d299cb 0x33a614d881c99cf 0x2014675c0c91869 0x33be14d87ec99db) (w 0x42c294805d18e1 0x104c20a86a298e3 0x105c28d4cf18726 0x2962679ca331366))) (q (q (w 0x8b44984cf58992 0x10c44c686950c0e 0x180a67bc6430b9a 0x1ccc2114cf98bd6) (w 0x7400c801e8e67 0xa5c3fb4cfb8026 0xce6528833899fb 0x23aa67fc66b0959)) (q (w 0x16ac30248eb8476 0x2c5f54d01886e 0x178c12985fe8017 0x6462e4d038b32) (w 0x341618c81f898bb 0x3ee27a80fb0a4d 0x34025fec17d17f9 0x341e12c85ab17b2)))) (q (q (q (w 0x17fa682c31d1a09 0x34263fc88bb0b46 0x342e05d80c70d79 0x63a686c2270bbd) (w 0xd12687c27b0406 0x142434c4d1195ee 0x2c65d87fc9a27 0xa6c67588149977)) (q (w 0x32ec657800b0fc6 0x32be061878e8017 0x1e4a65dc4f710d9 0x3ec44e4d158186) (w 0x10bc1b383b081f7 0x34661038a689a2f 0x179c2bd4d1b844e 0x347e26187f09a3b))) (q (q (w 0x155a690c5ed0c05 0x30e2691c5c70b46 0x1cfc2e24c398d6a 0x130c269801c9a4b) (w 0x34a62f487f09a4f 0x156268fc4d31a3d 0x1fc2695c5c906ca 0x3312696c50f0a2a)) (q (w 0x117a662c4c31a4e 0x17ac6844d2f9296 0x1e6c177893b19be 0x17460442ef8d06) (w 0x13042688cc699bf 0xee420583929a13 0xb4517440b876a 0x185c311855a9a63))))) (q (q (q (q (w 0x1dae3b585c29a67 0x181a69ac6b51901 0x12945ac4d378862 0x2f4e5e98b5496b3) (w 0x30a269cc5cb0c0d 0x15ca614c37b06f2 0xb340c74d3b8c36 0x1fc269ec27b04fa)) (q (w 0x7e269fc4c109a2 0x9413f4d1d9a3a 0x350e10182e29a83 0x33d26a2c0cd0f25) (w 0x5d46914cf589ba 0x17562ea831a9a47 0x19d435284171465 0x352614c87ec9a8f))) (q (q (w 0x26926a5c15912e9 0x5645314d4d8192 0x35462cd89cc9a9f 0x28226a9c2bf04fd) (w 0x326c3e14a0981e2 0x16962d289cc9aab 0x273614e82671a91 0xc6a6abc5e511d9)) (q (w 0x173c1924d598b9e 0x17943024d5b981a 0x357e25787f09abb 0x17fa6b0c22911d9) (w 0x2ce42f18c0d1ab2 0xdb40cf855a9ab3 0x359626a87dc9ac7 0x31ee63d858b0eee)))) (q (q (q (w 0xd943df84270c0d 0x155c2aa867715ee 0x1e1c2f388f69acf 0x1ddc3ba858b1446) (w 0x219247bc2f70b06 0x171c6b4c7dd0b16 0x160c30285ff086e 0x1edc31f898a9ad7)) (q (w 0x5d40bd87970b16 0x18a46b3498b8b06 0x171c31f8a070e42 0xbdc4a487889acf) (w 0x160c3f0879d1ace 0x2b2443e49498f76 0x35b66b38d591593 0x21f26b7c5831316))) (q (q (w 0x179c2c585ff0b8e 0x2bdc6ac8a230fd6 0x35bc17485831316 0x17c62f8857a9adf) (w 0xba45118af711a5 0x160c3ce85c7140e 0x1f42469c6750f76 0x35b26b8c7f90b16)) (q (w 0x234c3f04d6d8b06 0x12c5f648d3910e 0x227429180a30196 0x13d4220845f1232) (w 0x265605a89948197 0x32525f6c5971ab1 0x273450488950f1a 0x359e2d08d669ae7))))))) (q (q (q (q (q (q (w 0x1bf26bac05d0761 0xd2c4644d77886e 0x35e60df898a9193 0x6fc5048d6d11a5) (w 0x35b60058d790b12 0xba43c48af711ed 0x179c6b548f785ee 0x11044a48d6b95ee)) (q (w 0x32c6bc81bf1293 0x35ee00585891192 0x35ec6b5cd6b0ff5 0x35e42c481bf0196) (w 0x234a065c8c90016 0xba44a448c99ade 0x13d46b5800b1446 0x288c47b88c90196))) (q (q (w 0x35e46b682e905e2 0x32e00581bf0b12 0x1faa178c29b0fa1 0x13ac065868319ce) (w 0xa6c6b98a0917d6 0x23263908af68197 0x234e18f865900ed 0x1fb247bc3831aad)) (q (w 0x340a4a4c0cb04ce 0x6d42f84beb8b9e 0x174a0dac65503f2 0x75430245d386ca) (w 0x296421385e511ee 0x30c3bd84c909ba 0x17c62138d5c83ab 0x161440981d5115d)))) (q (q (q (w 0x2c2c1858b0fa6 0x75606589cd1032 0x29642f384270bf9 0x281c390867703f2) (w 0x3582673c5c70f3e 0x179c2fe85ff072a 0x15541b28ce71262 0x1624409853b1326)) (q (w 0x171c32185830f3e 0x2a4c1d48ce099cf 0xbb412585ff0c0e 0x155c3148a071262) (w 0x339c3e981991786 0x1e7c0ea88110b8e 0x32c40c800b0b06 0x32e4a48643139a))) (q (q (w 0x335461a41d5923e 0x32c3278d5103aa 0xbb4675880085db 0x179452d42ed8196) (w 0x178c59a43a98bc6 0x27363cd88051293 0x33025e1c5cf04ce 0x2f0e2208bc302de)) (q (w 0xbb45e18b511001 0x27144e642ed8882 0x273417f8d2e939b 0x32a4e6c2bf0882) (w 0x13d407d4b51986a 0x75466a8b509787 0x193c6a889cd1983 0xa2c1ce8a88939b))))) (q (q (q (q (w 0x2714400439d92aa 0x30d24e6c2bf139a 0xbb44e68ccd999a 0x199c4e842ed8196) (w 0x27462f28b66939b 0x23945b3cceb0195 0x339e11485fe91cb 0xbb2681c2bf1389)) (q (w 0x6c22c42ed91ca 0x33cc14383250c6a 0x18dc33a86530992 0x1022143c16f0b9e) (w 0xa1c19284e1095e 0x5bc60184a50b9e 0x1e6c40285a91622 0x14f4239845b04ce))) (q (q (w 0x2a6a0b7c63705da 0x3ec61a42878b0e 0x199425287f709ea 0x16a431b80cb0ca6) (w 0x2cd207dc16f04ce 0x340c666416f8bd6 0xbfc0b742ed8196 0xbb407d416f9276)) (q (w 0x8ce1198ce685db 0x1e6c220816f1a5d 0x239656a88048813 0x12943fb815b0812) (w 0x18dc06586530cca 0x3ee07d82ed0b52 0xc942f48d5f0d4d 0x23542e785cd166a)))) (q (q (q (w 0xbb632c86750f8e 0x2002204c0cd120d 0x3ee07d893b96ce 0x181a54dc26304f9) (w 0x155c1d38b678412 0x83c2ab43a789be 0x18843118a0709be 0x83e2cf85c70c7e)) (q (w 0xe9e2cf83a712cd 0x2392666c9a50fed 0x281c666894b02de 0xe9c3fb862902b6) (w 0x1994133879b0b4a 0x18fc065859f041e 0x155a07dc0fb0b8e 0xa92107c4df0412))) (q (q (w 0x3ec06588e58652 0x33366a687d081f7 0x1294673c6530cc9 0x1f72681c5a90c6e) (w 0x3ec3f38d03199a 0x19e456e81f881f7 0x16345a44ccd8c52 0x355e14588ec9693)) (q (w 0x42a6a8c64f1aa1 0x4226aec06702ae 0x5fc13c4d5f80c2 0x2c425e84589ac3) (w 0x2c61378943057a 0x2d12041c3f30105 0x145c57544598932 0x250e2d08d2a897b)))))) (q (q (q (q (q (w 0x2dfa47bc59711ed 0x161c3dc4aeb8c72 0x169631c85a48f73 0x358a5a2c17b1a45) (w 0x197456e4b7f8c8e 0x27462cb89d095bb 0x2ab24f8c34d13e1 0x111c5d84aad8402)) (q (w 0x30f632c8c3c9763 0xf3257cc65b15f1 0xd2449b43cd8696 0x312e1a58c4a926f) (w 0x2dda614c34b1851 0x161c60f4b779aee 0xe9e31c83a6983f 0x30ea5a2c63f1689))) (q (q (w 0xbf41774c3b85ba 0x348e14c80fa85df 0x348a695c6371aa1 0x17b43024d63853e) (w 0xe141d94d6b884e 0x188431682929adb 0x23362d088cc8c5b 0x281c0fc86291325)) (q (w 0x17f411689310e42 0xbb43608b348e43 0xbb652686430f8e 0x9f2360c14f0209) (w 0x1c846bb49938306 0x35be502869e8e43 0x348c43681d51129 0x42402e83b283ab)))) (q (q (q (w 0x35e606187749ae7 0x348c0ea82ed01f5 0x8ac25786a881f7 0x168467b85ff09c2) (w 0x24c42f58bad0b8e 0x6920eac675140e 0x30c3bb41a58026 0x33de6a28804975b)) (q (w 0x2d4465784d501f5 0x3243fe40fb9a46 0x348e31b8b1096a3 0x143c416801d1961) (w 0x358c49d482d8a2a 0x24ec14b80fa9277 0x11842648d1481f7 0x27442e983590f7e))) (q (q (w 0x171c29d8b490aaa 0x162c443887d0cba 0x160c22087eb0b12 0xca415286430016) (w 0x118607d86610196 0x1f822e9c9030195 0x24ee3ce87df0b0a 0x2d263ee858910cd)) (q (w 0xc9460681d51275 0x1182658c98b149a 0xa940058cb10ba6 0x3ec33080cb0652) (w 0x29344a4446188b6 0x147c4d58c7a8ba7 0x252607d800b0882 0x31ee3f58589110d))))) (q (q (q (q (w 0x25242e384370e41 0xa9400585831316 0x3ec33080cb0652 0x17ac2fe446188c2) (w 0x75450384371262 0x11e20eac5c70cea 0x1c8618885091ade 0x25266068beb0649)) (q (w 0x15fa5f5cced0195 0x13ac23c8377036e 0x11045f58675141a 0x118407d800b0b06) (w 0x25240bd870e97d7 0x21f42c288868e1f 0x1fe42c287fa9293 0x161415d88669963))) (q (q (w 0x13dc5f44ced8016 0x2fac2208ced10ca 0x219a676c0fb0196 0x13ac5f448d991b2) (w 0x10dc48083251452 0x11042c287bb1203 0x118407d800b0b06 0x1edc4804be98cb2)) (q (w 0x160c220865917d2 0x3ec005894908c2 0x1a7a480cced17d6 0x18c42ec8293060e) (w 0xddc074857d11da 0x13d432e891908f6 0x32c481890097d3 0x2fae4a588ae9203)))) (q (q (q (w 0xcf411d894f0c0d 0xafc3bc815519db 0x20143fb88d505de 0x2c2c180cb04ce) (w 0x171c31f853f01f6 0x11e2065c4611202 0x330406540fb8ac6 0x32c26a8bea8197)) (q (w 0x32c14b84608197 0x1edc2c287ba8197 0x1f3c2f18a1085df 0xd5a2b1c17702f6) (w 0x240600c801d0026 0x2846318826f0369 0x1db260cc2cf1831 0x62c0014cc180ce))) (q (q (w 0x6ca6a2c54104fe 0x171c1d341b3808a 0x31721d3c53b1712 0x1fb26b1c4c509ae) (w 0xc7c6a34d6f853a 0x35f614e880e9af7 0xa4a6bfc2c11245 0x162c3ac4d8184be)) (q (w 0x11f41ff83cc9b07 0x36163098263115a 0x361e26084d117a9 0x14ec2c888bd0aad) (w 0x5f40c288470c7e 0x41c0328d8504fa 0x1fcc3ec8c7701e2 0x362606585610d06)))))))))) (q (q (q (q (q (w 0x362e29d85911219 0x9f40be818510ca 0x158408380651b0a 0x1f743fb80f118ee) (w 0x362426689a51b12 0x36160ad89a0934b 0x362626284d70fe1 0x2062115c22b03f1)) (q (w 0x36144054d8d986a 0x33ea6c2c0cb108a 0x136c6c7c4c509ae 0xb3c6c9c8f71b23) (w 0x247c4024d95836e 0x251c19b4d978fee 0x364c4a3c14f0d82 0x365c6ca827b04be))) (q (q (w 0x364e38781b70cba 0x13d426d89990a4d 0x36146c9880f103a 0x2ab42a64d858e1e) (w 0xb3c4cf8946955b 0x23b42af85b8928f 0x228434c83070bb2 0x197427a8be90c16)) (q (w 0x16e66c289a48abf 0x1334305c4d50f01 0x30d4266880a9143 0x1bba2dcc5b90196) (w 0x12b24cfc2c305a6 0x12b627f84470cde 0x13fe16382d90ddd 0x2fa613f81890005)))) (q (q (q (w 0x16e64d2829b0b71 0xa4a4d2c0270a9d 0x98413d4d8584de 0x365606a87509b27) (w 0xb3413f81fd0679 0x3666481880e9b2f 0xf6400c801d06a1 0xf321b7c37306de)) (q (w 0x13343c243cd808e 0x78c2dc80c109b6 0x36760f188449b37 0x3040658d9b1142) (w 0x3cc6af45b98b72 0x32c26687f29abf 0x21de43b81d09b37 0xd2e1a5834d1231))) (q (q (w 0xcf419b830b1245 0x11f427983cc8617 0xa7c3f543cd88f6 0x367e26b8cc69233) (w 0x1fda6cdc5b91b35 0x16e46cd8da183c6 0x366e2628d9e8b73 0x15326cfc44708f5)) (q (w 0x19646bd4da3830a 0x16845de8b729af7 0x2ef632085c706d2 0x369613f82631515) (w 0x180a03bc31f00ed 0x2d141774da7881a 0x2754630498b9316 0x27560f6817902ee))))) (q (q (q (q (w 0x173c18d865919e5 0x11cc46988d5098a 0x11cc4ea851f0c82 0x27560c2877291a7) (w 0x24ac349820b1b4d 0x369e2cb8562968b 0x296a6d4c0f116c1 0xca44694dab8bda)) (q (w 0x36a426d877a91a7 0x17a459a4dad828a 0xbb617688009b5f 0x255a679c4c519e5) (w 0x27544334db18b52 0x1fdc43687dd10ca 0x4740138a6a93ab 0x1cec25681110d5e))) (q (q (w 0x307c42e83e314f2 0x209c43389d50f8a 0x21940c28afd05b2 0x4463fb886d0fba) (w 0x1fdc26d8ce30f09 0xb6620b8602823b 0xba45118af71a41 0x19641928cf285d3)) (q (w 0x2d1459a49d58f66 0x283257ec5e90cb2 0x36bc6134b458a1e 0x1ecc26b8a4d098a) (w 0x275457e81e0983f 0xeda4eac7b30c82 0x135c6134cf3884e 0x136c3c24daf898a)))) (q (w 0x36d62f986029b67 0x11fa6dbc3d906a9 0x10a41744db989d6 0x36f61f1835e9b77) (w 0x31a26dfc9550649 0x16f446a82bf1b4a 0x21743dc854d07c6 0x21760658537030a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,1013406683718885509),(5,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,1026920227353051177),(27,125355601207437),(36,981902380337037398),(59,9408979023550479835298),(60,59243416400319521383055493),(65,130302598054029),(73,794718),(84,5704441875),(88,5071206585475893846513996392792251),(95,1823994134915096582),(101,16979255381),(114,116560313417877),(115,1148544912331382946),(125,4095650118955552137298),(126,6510272597),(129,83015275544584),(134,262466865186185465618499870747),(136,22655840274701566920845962736213251712726824763421),(138,8080475631340185878675),(142,9335061424723632848983),(143,2988719334706387304468),(154,423372451980943379),(166,15944260919304),(181,262474119626695511910847709250),(182,15302434965),(183,1148557005885292701),(184,1121518367436087446),(185,125909182619784),(195,3837377684775725506565),(198,10773132750418941878276),(199,10773348923201055662084),(200,10773348927599370608644),(202,125907236135081),(208,810742502202318980),(209,1026919682631073957),(210,68916815426303685291212965),(211,1026919682362613892),(212,1026919682631049348),(216,1324083581899038726),(217,1324114368627269641),(218,631419546256495266526410383522),(222,1035923583082487942),(234,77078356097894928780533922),(239,140204444647637),(240,1148557009576493229),(241,794711),(244,1806001728584532012),(248,1652879341253935148),(252,102266259734690),(262,1067459227310989472),(263,604186074354943536044875063464),(264,139654890217658),(277,860289795288826018),(279,869298093920936096),(281,129757942767783),(287,4362461201),(289,35738154803217),(292,140203303493808),(307,5839167541),(323,486445391383175204),(328,140203236507863),(348,9076897086833086128283),(349,6510272577),(364,1062972121566273712),(368,8275485590897981956027835883208736),(369,307041168638452088749129302044),(370,9408947485158948569250),(371,869298643609600157),(372,76473265890690621108625570),(373,3689691126247949647876),(374,1148557009844371508),(375,1035953269560516713),(376,106114952101928),(384,1135012671898681500),(385,1135011022027219100),(386,46733271146532),(389,122106193731489567527477280),(397,1148524020670759074),(402,140200551743650),(412,257522661737749244834262409248),(419,80273342496835),(421,69825498636355),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,722988418703555085364703068164),(439,1031444175731146949),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(455,8191327264457945694343),(457,1035945575865442438),(462,77077802695573817341239469),(463,69826370871355),(467,76473745668179320697684136),(468,1076487319165960318),(469,68723436593188),(482,15053020595190753755202),(484,923326993851793540),(486,252569087675446006927650267140),(487,932334193106534532),(489,8523849836),(490,986377388634980484),(491,33551602663459632861003820),(492,119860593524899),(496,1144050652847808544),(500,130857454641328),(507,4685909891720273322016),(510,436900846203305999),(513,38387453479846891496267846),(515,968383332164452484),(516,3726625141846561857565),(517,70126184012817578937352326),(519,9372008966515296960686),(528,53331481591825),(533,8302034751047723122833),(537,1044953874564259973),(549,14499546213186808733714),(556,127008694296791),(560,139099495915605),(566,544992186539229222),(570,544996034964398118),(577,8265145763751085457574),(580,999917878962077846),(583,123709488226454),(595,105561505751093),(598,69825095983130),(600,1121523314164293729),(603,46732801212438),(606,1148538315932745878),(623,604186074354943536044875022504),(625,138553499222172),(628,53332622712861),(636,572024229395554336),(639,14905446626656480772125),(640,68723503702052),(643,4612176966316739493941),(668,544992186538844167),(670,15436906723),(672,454899300049461268),(673,292763115253374996),(680,68725181653069),(684,1062977070777794724),(687,8560329672983143260247),(689,127558852305022),(690,3726535066004918345748),(693,515045322516465967765447049350),(696,1062976519612530855),(697,140204444541154),(698,1067421839351357493),(699,131404995559591),(703,1148545463832068262),(704,901257829137542566309928443924),(713,127008962560169),(722,136905708314849),(730,1842020080779714564),(731,68726724976693),(732,139103724535895),(733,207994783005536658841307095046),(737,1639370194458083372),(738,1639378441399271468),(745,1148557008704020642),(746,9408979014204631015586),(747,1135037413527748780),(751,1648378493358686254),(752,1648386740299874350),(760,127558852665520),(761,1144045712428351662),(773,1139534415010627612),(790,138001461330070),(798,9187581982298947878934),(822,563017030409134125),(825,1044958823105216708),(832,1144045712428294318),(838,1040455223477846212),(852,140203706269886),(853,69827377684542),(855,1751936540138848260),(856,46732801212424),(857,1769950938648330244),(858,1787965337157812228),(859,68723503702036),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,7748447747163028619411),(864,35736074240020),(865,3252489),(866,864776896066879509),(867,1040450275138650308),(868,3318031),(870,207993875794555023565875363844),(871,3318037),(872,3318043),(874,3219749),(875,3252517),(876,19949416080169151068422148),(878,129757741711536),(880,3252519),(882,3350823),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(886,120897083408414749952999442),(887,1819512527466643500),(888,1842030525603495980),(889,32038895664264827462058000),(891,69826370846779),(892,9187550532977523703905),(893,1769946542883889170),(894,139103590547632),(895,14499618272979467206722),(896,14942340130748496445506),(897,32040297616812779986280454),(898,5111771402567281864138860839272596),(899,9076843046387410583687),(901,7121298999746992775313),(903,140204712976553),(904,3252549),(905,3318085),(907,3187015),(909,3252551),(910,3318087),(912,609136625549358389136928161857),(913,3318097),(914,14610298737421724516418),(915,80273342496875),(916,756685010740740136),(917,572025876515348512),(918,468396903785209861),(920,1026900988382969956),(921,1837513183423201296),(922,954843394345042004),(923,864771401797632064),(924,1134987379439861884),(926,1143994578694602878),(931,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,810728206269186100),(937,657604719426961424),(939,125908511531215),(940,3984965149811403989012),(943,73752924623199419241889917),(949,32947139744644019507281964),(953,544994935452770340),(959,3837377668281373466665),(966,14965989461),(970,9408974512256620175567),(972,1148557008100040866),(974,1035953266741813289),(976,68723839320093),(977,1134992872366907445),(979,64381498707634834069553192),(980,35738288988177),(982,9335178503470605254818),(984,8486529173794392449040),(986,9076770979995400183955),(988,463926291520200745),(990,118211795656837),(991,981897982156251301),(993,2150098844208105591415721020260358),(994,4464575992129231691817),(996,454892702778163205),(998,468430988847120391),(1003,906210194384796718875747663942),(1010,6510215233),(1016,1117012568181407864),(1023,549493036447842323),(1028,1031448024222597253),(1035,20106662774525306881726283622152994822),(1040,1044962122311188646),(1042,20771337592410081520240227144918515758),(1044,1071984270032773325),(1046,9408852910117267865652),(1048,69823350931488),(1050,69823350874141),(1052,1116972980930379896),(1054,17282012711237326575327518455906025508),(1056,810733703222796349),(1062,53330676514864),(1070,42374274419425230336121719008700833833),(1077,108307734503444),(1083,257511175171498902040569094152),(1088,69823350833181),(1093,262460819671553603842240454660),(1096,563003284097843253),(1100,463924093772251215),(1101,69827377741886),(1102,51682885672982),(1103,68726255427661),(1104,139103321096220),(1105,6510272582),(1106,46733271195701),(1107,9408812373322977894598),(1108,9076874549041592393878),(1109,140203706269907),(1110,51682885394454),(1111,5839167508),(1112,9408839395470833500310),(1113,8523849788),(1114,9002984002601855647877),(1115,972894631594729605),(1116,32988906012701),(1117,1067452076055625780),(1118,1067469668241670228),(1119,134702322122872),(1120,495453140528439366),(1121,977380083239649332),(1122,5704671252),(1123,977386680309416000),(1124,9335083931727190958242),(1125,1121531562716569813),(1126,1139544861513105604),(1127,1040450275608510614),(1128,8523726935),(1129,9408979005408537223255),(1130,1148557009576886460),(1131,1148541614467235975),(1132,8486529217774857560160),(1133,136905640345652),(1134,139104663273524),(1135,262470492037476332793191841836),(1136,1148557008570138820),(1137,1148549309102653602),(1138,136351522816065),(1139,1139534413668286492),(1140,468429889805295621),(1141,105015239254048),(1142,1071984270166769830),(1143,1071984270166769833),(1144,495453140528439334),(1145,47834460618772),(1146,1139541563179573456),(1147,15503843494),(1148,46733808001044),(1149,136904768676053),(1150,1071984268623323333),(1151,8302007725051375820960),(1152,124809201172684),(1153,8523538497),(1154,68727664451613),(1155,454896551270359060),(1156,9076897086833690296498),(1157,8560262135479393320980),(1158,1044961022799683748),(1159,74357940935341590908985522),(1160,1044953875101622408),(1161,76473561164710336339083428),(1162,8389099571),(1163,45633759518740),(1164,139654687866920),(1165,53332153090118),(1166,6510329921),(1167,69825498636353),(1168,68725181521973),(1169,14905446628855839596585),(1170,69823350833184),(1171,69825498456112),(1172,97315302678593),(1173,1148557009711120606),(1174,53331481894944),(1175,9408947493957323702462),(1176,1139514621721690274),(1177,122604070346817),(1178,130300517498940),(1179,32040223973969267557703684),(1180,8523358256),(1181,1035953269896061033),(1182,5839044627),(1183,10133700616),(1184,468429892288651341),(1185,15369609380),(1186,3837377660034230853670),(1187,9076545717540927807508),(1188,9371981942711529709673),(1189,98966516178965),(1190,69827377504309),(1191,14026547232),(1192,8781695134059420057773),(1193,9002984003701568995476),(1194,130857454665901),(1195,1121531563521933525),(1196,382841706011574301),(1197,1121531005711491109),(1198,9298230997419579539660),(1199,1148555905367113890),(1200,562985691106377760),(1201,8560320698775009263749),(1202,15905824890),(1203,9187541525778134745284),(1204,8255086612),(1205,139654687866944),(1206,136903559659584),(1207,46732801245204),(1208,139654687866932),(1209,8523620384),(1210,22542136033297),(1211,74357940935341591244529842),(1212,10133700628),(1213,68727664648261),(1214,9999917124),(1215,68726725189652),(1216,563007134804615245),(1217,8389287996),(1218,68725181546556),(1219,29139205685253),(1220,9194176532),(1221,1139537160501665897),(1222,139104194724045),(1223,382843355278901268),(1224,46732801359908),(1225,238718270792957957),(1226,108311895253074),(1227,864776896872185889),(1228,105563586043937),(1229,69825297104947),(1230,314470321470415540720478142508),(1231,14905446628856040898589),(1232,5838733332),(1233,6510329885),(1234,3837377684772436910085),(1235,14905541226988472623148),(1236,4362584112),(1237,5704925213),(1238,9408965511654300860594),(1239,14966071328),(1240,1126004373065261210),(1241,1148557009711120574),(1242,69827377405981),(1243,1024107),(1244,1071986469257216049),(1245,9224480056518695886995),(1246,1040437078246555688),(1247,999917878962200726),(1248,292766963879641105),(1249,7084252354570109820981),(1250,454910295635566633),(1251,4612140928723359014953),(1252,68723839205405),(1253,90713736257556),(1254,137997232824385),(1255,122604070322241),(1256,135255434215631),(1257,1098996520874180756),(1258,77078356061857885491683424),(1259,4058752127208035762198),(1260,5839167517),(1261,1013428126947508360),(1262,72241914774010535626440844),(1263,1121523316177813639),(1264,74357239914028594649227462),(1265,9076811514592278274246),(1266,9408979022453182972082),(1267,118761685827731),(1268,1117010915222388856),(1269,1148555359034204353),(1270,563009334029361188),(1271,468430992672219143),(1272,32039670540121858879045636),(1273,1044958823105200264),(1274,1071984270167023791),(1275,752161617890566242),(1276,468400752277233669),(1277,563017030408970269),(1278,1013428677844263072),(1279,1144052858179518559),(1280,896273507364388902),(1281,9076811516241478590614),(1282,9076843046387409870919),(1283,139105000005820),(1284,8523538517),(1285,1148553160883462334),(1286,140204511650014),(1287,130857253478576),(1288,77077581330112742876848290),(1289,9408852906269715513494),(1290,127008962699430),(1291,9408852906269715611798),(1292,1139536614974324900),(1293,468430992873930790),(1294,69827377684545),(1295,9408947493955041632418),(1296,1099005867797004493),(1297,1139516821281816738),(1298,9076870068535266418886),(1299,69827377872958),(1300,9408947485158747242658),(1301,1148555360443547711),(1302,1148557009711014095),(1303,382843355748802580),(1304,2150190453584585897409895756611588),(1305,1148557009710989502),(1306,64079746868077093224218708),(1307,17594132267013),(1308,6510305312),(1309,1148555360442638431),(1310,2064491),(1311,10805764116),(1312,69825498669088),(1313,1148557008100319422),(1314,5704515603),(1315,77078171589914098054824056),(1316,140203236368560),(1317,262472607768350135533854523408),(1318,140204712566957),(1319,307041168527758110209454997532),(1320,468430992873758767),(1321,7969930302377627287687),(1322,1148536666665402575),(1323,1324083581899038729),(1324,981897982156210240),(1325,1144034165945630846),(1326,7181320242),(1327,8523595835),(1328,1787975785739788320),(1329,22542136016913),(1330,9371914346387263750270),(1331,16912310332),(1332,262462633392378466706752110620),(1333,3099395315890183536646),(1334,11953868503918561271817),(1335,8389099579),(1336,8389091357),(1337,118761685926023),(1338,69827176046639),(1339,696387),(1340,37480722203628425615786028),(1341,51682885648403),(1342,46731995906053),(1343,32039854998555396720312336),(1344,8043748802220791185540),(1345,1098981675319459988),(1346,269902968788186869195566759980),(1347,127008492937429),(1348,140203236311206),(1349,3099395315889445421062),(1350,1108007568553975958),(1351,58830852235300),(1352,468429893160902701),(1353,1139542110049312935),(1354,468430990793400358),(1355,1135025313731870844),(1356,8389009453),(1357,29139474219027),(1358,563007134804648013),(1359,32040260844939413081341956),(1360,572025878461669447),(1361,8389140539),(1362,3837386691975785865248),(1363,76471494859125663271723153),(1364,1148545463832150192),(1365,486445941273698372),(1366,2515276312909971341079932716826660),(1367,8523702366),(1368,69825297129531),(1369,140203236507838),(1370,12064648055249806393410),(1371,1071984270166999255),(1372,140203236540631),(1373,468430992873545735),(1374,1044943978355630216),(1375,571992890025566240),(1376,563017029469773901),(1377,108312969494662),(1378,68723839295520),(1379,127008023158934),(1380,9371972902526926135401),(1381,292763115857453076),(1382,35737349513248),(1383,140203236450473),(1384,52231030439956),(1385,972895730300346391),(1386,69825498636320),(1387,8389353532),(1388,1148553160413692070),(1389,6107603012),(1390,127558852821167),(1391,9076798001594171441302),(1392,7859209291242790887558),(1393,8560329700476840444040),(1394,1040450275608494216),(1395,1117012568382750840),(1396,136354073288824),(1397,136904701681880),(1398,6510207008),(1399,1144052852139499615),(1400,140203236565190),(1401,1148522370530853014),(1402,3837377684225969987616),(1403,106115355779234),(1404,70126220933327874010955926),(1405,959366236432547868),(1406,1148557007093473442),(1407,139652338819167),(1408,468396903785332753),(1409,1044953874766020741),(1410,70126110225840185393381574),(1411,73752444949314404689027219),(1412,122060287959175),(1413,69827377872990),(1414,85771571437601),(1415,1148555360443285679),(1416,1148554810553598168),(1417,125356473090088),(1418,562985690770808864),(1419,490950090522533970),(1420,31435871794158843363450912),(1421,1736771),(1422,1468220762757849127),(1423,4021840609817492029444),(1424,32946918316164440325136445),(1425,468430992672694351),(1426,906210193757602915668940144678),(1427,9408902454111483855017),(1428,1148538315999994054),(1429,1148553160413692102),(1430,6778691589),(1431,563017030878896181),(1432,1035950524204638342),(1433,9187451443338951557268),(1434,1148557009173708962),(1435,122604070322238),(1436,1148544911525945506),(1437,1044961021591658672),(1438,8523620381),(1439,981897982155816976),(1440,6510272592),(1441,9003056068993060610221),(1442,1148555359436939483),(1443,53332153073729),(1444,8486511172590022500448),(1445,1121526065091354820),(1446,9076770979996407218326),(1447,130857722839121),(1448,98963227844629),(1449,1035925232349929606),(1450,129757943177392),(1451,68723839180832),(1452,136904298971296),(1453,123709958054048),(1454,5704802357),(1455,75566940623003906559590578),(1456,29139205857302),(1457,5704810525),(1458,140202632265903),(1459,1062977069368320165),(1460,544991084745760809),(1461,5839020054),(1462,140202833731774),(1463,69827377520690),(1464,70126147096801536703266948),(1465,1031443076219551892),(1466,8560329705424709935237),(1467,76473118393303624419164336),(1468,9076770979996205965462),(1469,7969952820925654245509),(1470,140204444647640),(1471,1044961022799421573),(1472,9002984002601856114836),(1473,140202632405182),(1474,436884902143926289),(1475,1076417492459208774),(1476,136905574113496),(1477,4362256392),(1478,1121531563521908952),(1479,9076798002144061571207),(1480,53330676531248),(1481,1139547610493419735),(1482,1121530463204942039),(1483,69827377856572),(1484,122606016749714),(1485,35738289143837),(1486,140202833797280),(1487,4362584124),(1488,1062977069368484009),(1489,1071986467646464175),(1490,1031443076219043987),(1491,140201759989950),(1492,1071984270166909094),(1493,562985691106394148),(1494,756690505009790997),(1495,69826371084375),(1496,745559),(1497,1062977070777794597),(1498,6510272544),(1499,53330676531260),(1500,1107983376009314367),(1501,9076798003793396162710),(1502,1139536614303375508),(1503,1148539962314211392),(1504,968378385436033174),(1505,572010484829167637),(1506,15089914069593136472110),(1507,9003056068993060544676),(1508,468430992873914404),(1509,1777731),(1510,76473560916982665657426068),(1511,1071986468787191953),(1512,2150190453584401461496005454520324),(1513,574473095302142208667154956464),(1514,981901280825409620),(1515,47834460635158),(1516,72241878047170970334658756),(1517,9408911461862038323398),(1518,887308094182588581),(1519,549493036112388155),(1520,88859885128367218314510342),(1521,3557007382),(1522,68727664451629),(1523,53332622835729),(1524,2150185501824502583400235148558340),(1525,98966516195413),(1526,1148557008704118946),(1527,2576128491667288936085707345477676),(1528,8523620439),(1529,6510329936),(1530,103912372183072),(1531,562985691710226461),(1532,1148557009173708864),(1533,8523358268),(1534,1067443828376248418),(1535,73753035317191153525170298),(1536,140203236565207),(1537,1148557009576632508),(1538,5839167556),(1539,1139538264174731440),(1540,5839003656),(1541,125908511531156),(1542,140204712976574),(1543,572025879535558743),(1544,139653010940110),(1545,1148555360443547799),(1546,1148557009710727343),(1547,125909249728676),(1548,572010483352510493),(1549,262463237744553761983627837444),(1550,8412679160296561352741),(1551,9408979011457194041440),(1552,1071984268623061157),(1553,19948751844240868136501252),(1554,32038674249289998237229062),(1555,1008926177124515936),(1556,262474421489161483201370275844),(1557,122060287959187),(1558,1139538264443191472),(1559,454892702778335252),(1560,954848888547090453),(1561,116558701961237),(1562,5839003668),(1563,1787965337493454852),(1564,2150175607069896720337864199553028),(1565,68725181423645),(1566,9408965508355497230498),(1567,8523538514),(1568,1463728156904374316),(1569,454910295165706260),(1570,562985691106279444),(1571,1099008066820260036),(1572,140203236565158),(1573,32040297760945562395926534),(1574,1342316552),(1575,53331682893841),(1576,6510215185),(1577,1476534280),(1578,46732801130504),(1579,8523620432),(1580,342311508388257798),(1581,1148555359906750654),(1582,981897982156013608),(1583,119688342114800850189107244),(1584,9408641212894684561472),(1585,8389492827),(1586,572025878662881333),(1587,46733808074805),(1588,454896551270432809),(1589,14160666644),(1590,554003234286264358),(1591,468430992672546863),(1592,65289300052602024003633172),(1593,46733606690845),(1594,9335115478367811158180),(1595,47831507435527),(1596,1139536065150615580),(1597,9371981909726180876393),(1598,123616465476733269268643844),(1599,139103590449316),(1600,1783483730917580844),(1601,3837314625581896466439),(1602,1013423178742210624),(1603,906210194384828244073138995238),(1604,572025877991931983),(1605,6612323053149729590709282486427670),(1606,292758717542432797),(1607,8389492787),(1608,139650929770548),(1609,122105418783584289330438185),(1610,140204712902849),(1611,9408979013656820613184),(1612,149741855825782718108185127149784916967428),(1613,238715522013962260),(1614,140204511649982),(1615,1639370194458026028),(1616,13429792690594187280428),(1617,140204511576257),(1618,123158255108148),(1619,123151745286196),(1620,1139532763663155307),(1621,8191165085937522180148),(1622,1099008066954502340),(1623,1116978477548609557),(1624,8486529193585601749044),(1625,69827377356839),(1626,68726724984883),(1627,1135026966690889852),(1628,1035947774888738918),(1629,1117015860944035927),(1630,139650124464192),(1631,1946337300),(1632,1116971880478482441),(1633,9408906956610593087650),(1634,8301962686854803464244),(1635,981897982156111924),(1636,1099004218327802025),(1637,68726725025845),(1638,76473819464163364680597666),(1639,67623992074276),(1640,14905446628856040955950),(1641,6198808639032118452264),(1642,1008905279020638229),(1643,562985691710447648),(1644,129757473013929),(1645,9408979019704268750876),(1646,17593662578695),(1647,9194627137),(1648,6862949995027451101320),(1649,5838905373),(1650,5838708756),(1651,136905574121688),(1652,139649319157824),(1653,47834460594229),(1654,8707908091235134832672),(1655,98967388422196),(1656,77078245480481431196590214),(1657,1044953874698911880),(1658,1139523968308584512),(1659,9371756723147742289941),(1660,1148547661311639727),(1661,981897982155915292),(1662,123156644495412),(1663,563001636575395866),(1664,130856984641705),(1665,16980582625),(1666,106115691282594),(1667,569520428118585573869822156969),(1668,1139534414608760884),(1669,1842018981268070406),(1670,1648378493358686271),(1671,722987208043732520057752944644),(1672,7121298999747663904928),(1673,69827176546391),(1674,1144000075715485717),(1675,8302007723402040770693),(1676,269902967459890680502558244892),(1677,2251617368972795316747496375877660),(1678,609136625549358421578226122914),(1679,1117016416471720056),(1680,1062963875161702575),(1681,1148557009912398040),(1682,1819522426494091308),(1683,123708883837075),(1684,9408956501705730130040),(1685,139104932913377),(1686,9408956494009484279928),(1687,98966516179026),(1688,3136216737647807332357),(1689,1112516666678870180),(1690,262463238002884740209226858500),(1691,129757943013552),(1692,1044961021591421101),(1693,140204444655847),(1694,722987208486467894123423760388),(1695,1139547060267761784),(1696,270245116042616837),(1697,307041168638452088749129244700),(1698,2150185501824687082370019671310342),(1699,1148557009710866622),(1700,136902083084340),(1701,53329065590801),(1702,53332153114677),(1703,53329065574417),(1704,136905574113505),(1705,103907405889556),(1706,2150098844208105591414070947512326),(1707,1071984270166769855),(1708,9408979015856448610466),(1709,1148557009107083426),(1710,35736879530001),(1711,47831507533831),(1712,270245118056177705),(1713,1139527817538895912),(1714,1139503075238346792),(1715,1139536612759666850),(1716,8412724196295184293984),(1717,127557241798831),(1718,8560226112736332939399),(1719,136901277777972),(1720,8412526037911579992116),(1721,8560226107788529762326),(1722,972891882010476553),(1723,139103590686896),(1724,89620667342869),(1725,140204712779969),(1726,136904230830144),(1727,122105418783588687511167017),(1728,1107989973079081011),(1729,4464598510126361813012),(1730,1107989974488498326),(1731,1139534415011627092),(1732,1139547059462455416),(1733,127008962683044),(1734,1116998268757925908),(1735,1139527817538797596),(1736,139102516789276),(1737,32989308690452),(1738,64381941429492603098791988),(1739,292763115857379348),(1740,1008911878170869847),(1741,1139527817538994228),(1742,123159530102868),(1743,51683154124822),(1744,123157382619188),(1745,3984965149814423986217),(1746,207996898736437491427413622790),(1747,15503483006),(1748,47832312840221),(1749,9372022469615852839038),(1750,76472417268345156177231925),(1751,1139533865322922080),(1752,136905708437717),(1753,1139533865322020892),(1754,76775497444674020832575662),(1755,65894242622850078675615876),(1756,122601385541654),(1757,76473265967251814773924002),(1758,1459226208289464324),(1759,9408911461860494532770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207260fcc1f0fed 0x4ec0844c919922 0x370e11e833a9b83 0x324664888d30fd9) (w 0x2fb460f885d10cd 0x21943ee87b30c82 0xfd4088485d9ad2 0x16e426d8daf0f0a)) (q (w 0x1984065868304ea 0x78c407885d10e2 0x4460f1880f194a 0x217623989d51b5d) (w 0x240c08849d583c6 0x4460f189d510e2 0x370a2f8c5970be1 0xd8c613430f861e))) (q (q (w 0x2fb64698dac93ab 0x136c5f6813f0f25 0x29625dacc91176a 0x234c46a879f15fa) (w 0x2ed42e38cbd0c82 0x363a469c4c509ae 0x2ed626d82e902a2 0x136c5da813f0ee9)) (q (w 0x1dd40a98752976b 0x232400d8011002e 0x1a642ec860304ba 0x171c5da8a070cce) (w 0x136c4cb84db09ea 0x13d42938523083a 0x54e15d811111a6 0x4760a982950239)))) (q (q (q (w 0x190446a8afd1b5d 0x54c3d981110b8e 0x265e12781f891a7 0x1e14407813d17e9) (w 0x234c438811d09b6 0x27345034afd82a6 0x203c469887115fa 0x4460888153023a)) (q (w 0x1dfa08ec1e90e11 0x54e0c28c691b4a 0x28da384c0650b69 0x1944c348d380ca) (w 0xfde1fb8528939b 0xfda51bcaaf111d 0x176430043f789ea 0x1a66686869895fb))) (q (q (w 0x11e423d804b1895 0x2fb66498278976b 0x35ca60fc23d133d 0x1a7a23bc37708ee) (w 0x303443f4c4b862a 0x2e435e4c91911e 0xda41d94c93818a 0x62c4d24ca58b4e)) (q (w 0xafc6764987930e 0x269633a85c7140e 0x32f640985851021 0xa4a4a3c0c1128d) (w 0x74e318862303a6 0x1b4c35788330d71 0x98413180f3031e 0x4146cb827f043e))))) (q (q (q (q (w 0x30419e833704f6 0x35040854ced859e 0xb3c0608ced1a1b 0x446266811099db) (w 0x267a6a0c0c11aa9 0x14c1d74d73817e 0xa6c4074d8f8772 0x133408881e31b4b)) (q (w 0x2e6e1678b9a8223 0x21760f1885d10e1 0x36b621384310025 0x444266890310b9) (w 0x21762248a7a8223 0xee253dc14f19d9 0x3c46e04ced83b6 0x370e18c89b09b83))) (q (q (w 0x1e7a6e2ca91149d 0x9d42dc42a18542 0x21fc567885a9b8f 0x121a567c7e3111e) (w 0x7e26e4c5130932 0x19f456e857912a2 0x2ce462d86290cf6 0x28f24a8c31f0bc6)) (q (w 0xa2c6244c919922 0x144c148887e9b97 0x372c0174dcd911e 0x1f8c6e688691922) (w 0x216c447887f052e 0x372c6d188749b9b 0x21fc2d885ad1922 0x6145474c91911e)))) (q (q (q (w 0x1c3c4464a8f90ea 0x2be435088ec8e1f 0x197c2898c1295f3 0x34ec2ca8b109827) (w 0x372e447849d1a77 0x216a6e7c49b1621 0x300443a4dcb9b96 0x374642d888f10fe)) (q (w 0x197c3e0859912a1 0x374e43f885b111e 0x374c40a8b2f0e1d 0x16cc2d68c910fc6) (w 0x2b3a387c87f111e 0x21fc6e588890b16 0x37343fe4acf9ba2 0x36c2387cacf0e1e))) (q (q (w 0x16a46914acf8c76 0x3246490888d093a 0x23ec2c1859f151d 0x1ff440a8c911096) (w 0xa7c14c829d0fc6 0x31437d8614951f 0x28c68586b30896 0x79c2d98d4b1a9e)) (q (w 0x28e41985b10786 0x13ac64a8ca90549 0x6fc05184230a52 0x1c6c372872f0362) (w 0x1341be87190e3e 0x7941e085670ad2 0x28f42d885af077e 0x1c3c42d888f151e)))))) (q (q (q (q (q (w 0xa6c4d288148147 0x16242c287e310ea 0x222451e80a30b06 0x1c3c42d888f151e) (w 0xddc6e440a3828a 0x1f8c31585890ace 0xa7414d89eb1112 0x79632f85b10b5e)) (q (w 0x134400c80130e4d 0x144c32f8c2b1776 0xf0e24c886883cf 0x197c495841503cd) (w 0x159a0f3ca130a26 0x22243f1844b8b12 0x16c42d78299052e 0x1b9459787fc8dcb))) (q (q (w 0xddc0f3888d0dcb 0x16cc2d683c31426 0x79e43481e5102a 0x16cc2d683770dc9) (w 0x121a0f2c1e5102a 0x1a9a1e1c44d0926 0x79414684870c56 0x79624c865f0a26)) (q (w 0xa340f28a431119 0x28c434851303ce 0x28e387888f10b6 0x79640a83110d35) (w 0x30442584db0f15 0x179451241e78192 0x1bee30e84868dcb 0x6ac2b7838710fd)))) (q (q (q (w 0x122c1bb86330526 0xa545a8456f8912 0xc440968815020a 0xc1c585856f01d2) (w 0x197c2d885af144e 0x133c3c5456f911a 0x205414a87fd17c6 0x16bc513470f8622)) (q (w 0x212c50180e90e1e 0x15be446865f0ade 0x15ba096c12d15a1 0x15be42d80a30932) (w 0x16bc2d9829503c9 0x1a6c0968a3683cb 0x16cc0f287fd03ce 0x15bc05186970b5e))) (q (q (w 0x7942758aae83cb 0x13f451b41e58146 0x28c0f288690d2e 0x79648b845e8147) (w 0x17cc61041e7857e 0x15be0f583c70862 0x218a2d9c6170915 0x444406470f9062)) (q (w 0x3a408349179016 0x2a3e6718780944b 0x18d2568c0670299 0x1d725a8c17902f6) (w 0xa4a648c1430282 0x32c3fa4ca980b6 0x4445478dcb8fe6 0x143c6514a8f8196))))) (q (q (q (q (w 0x44406587349b9b 0x4400b87af1ba3 0x9d45474dd38036 0x4444004dd588e6) (w 0x213a6b7c7f31ade 0x13546ea4dd7853a 0xa546b784cd1bae 0x171c6dd4d6f8652)) (q (w 0xa743e34dbb940e 0x375e1c084869bab 0x234a6ecc4cd0f55 0x1c4c1af8b5b0272) (w 0xf8c06085810e7e 0x360c61786110a9e 0x1444060858b030a 0x1fcc42788a11b0e))) (q (q (w 0x133442187d9108e 0x35bc14a8683053a 0x121c3158dba8b03 0x12646c385110702) (w 0x35bc6ec88430cbe 0x4e408545818b02 0xa6c26685809adf 0x36ee636869a8b03)) (q (w 0x32c06482950fe9 0x10e412e86fc9bb3 0x376408580670ec6 0x1604065829b0fb6) (w 0x30746ec896e8dfb 0xa543fa829b0dfa 0x1e0a37ec5810196 0x160406584d50276)))) (q (q (q (w 0xa7442f46fd8dfa 0x144424c8dd69bb3 0x30ac58183549baf 0x10941c08dd71612) (w 0x376e288865f0932 0x4140a08be30ea9 0x2cfe5318b3e9bbb 0x31726efcc6b1bad)) (q (w 0x252c2688ddf167e 0x197c14d84c1052a 0x59409c85810dfa 0x12644fe458182c6) (w 0x314e0338c52967f 0x13546848be319f5 0xd5424680e9052a 0x6400e80131502))) (q (q (w 0x16042688b3f07b2 0x1bf424c865f0982 0xd44540868c8b03 0x6400e80131972) (w 0x134462e46fd8932 0x378e2de8d829bc3 0x379602480cb17a9 0x331a6f3c6571255)) (q (w 0x14442154de9886a 0x1bee30b86fa8857 0x123a6e4c6571b91 0x2a0251fcb3f147e) (w 0x1ed63da8a8d095e 0x17be2f7838d17b5 0x2f6e07b80f506a1 0x8e08480230209))))))) (q (q (q (q (q (q (w 0x1baa58ac2411629 0x27a6f5cb571546 0x28ca6f6c43b04ae 0x2a7a519c6570a26) (w 0x2cb4082810b0086 0x37c60b2809c9bdf 0x27c26b0c2db1ac1 0x118c22f8043004e)) (q (w 0x15b26f9c1050216 0x14e40848045008e 0x9c407a80b29beb 0xd542434df788aa) (w 0x2c4064df986a6 0x37f62c7855a9bf7 0x11fa6ffcc6510a5 0x27024ebc9d71476))) (q (q (w 0x15d42ac49c182ae 0x9fc13d817d0c1a 0x444422457585a2 0x5ec2be4a3b8196) (w 0x196c1c38e0182ee 0x145c6634e038f5e 0x4446e54e058a32 0x130c1ec4e078fea)) (q (w 0x144c4558dc89c13 0x383631c8b109c17 0x383e226864116a1 0x383a704c4d31c11) (w 0x165c7014e0f8cea 0x383e32b8e0e9c23 0x384e28b851907b1 0x286270ac675140d)))) (q (q (q (w 0xbba50cc17b02ea 0x385e2b081751286 0x117a70cc3ff11bd 0x2f605e8e1b888a) (w 0x305e0bd8175182d 0xa1270ec98308bd 0x1e6a70fc79b15f6 0x2d40648d79179a)) (q (w 0x159a5e6c17502f2 0x1e6a58ec569163a 0x2f360648bcd0c86 0xafc16882d71c3d) (w 0x387e0ba801702f2 0xcdc074830715e5 0x2e7a710c143020a 0x12fc1ec4b9f860e))) (q (q (w 0x5e47104e238996 0x1140834e2182ee 0x9a432189e49c4b 0x2ec06386ba93cb) (w 0x124c32284709c4f 0x26b613489ac9c53 0x42a715c50d171d 0xce22ddc1090b76)) (q (w 0x222a19cc53718de 0xacc41e81c703fa 0x2419c833d066e 0x2c92159c5370002) (w 0x1d2c369818d0386 0x293c37886b90cd2 0x2c62000c2af0002 0x15320c6c53718de))))) (q (q (q (q (w 0x63452780010d0a 0x12ac15982af1522 0x2e4053861514ba 0x629b8109020a) (w 0x255a159c0c91341 0x16a419cc63b0ca6 0x166c1c18b048957 0x1a1648a8c688b37)) (q (w 0x20f629b85871549 0x103a372c38d0dc9 0x222e0f582090426 0x272a4abc9711129) (w 0x25c63c980c1059e 0x225c4d0c2d10a01 0x5f44b5897109b6 0xda45b8496b912a))) (q (q (w 0x27c208809892e3 0x25c45b9409982be 0x25c66d683b88823 0x255e429896b12ad) (w 0x296c4b5c65f1bad 0x272e22684cb097e 0x5446388ad30209 0x135c16e889694bb)) (q (w 0x2ac06a87b50f26 0x9fc32f8a730e7a 0x2d424a844d0f9e 0x1cf41c48a5c8f6b) (w 0x201406e80d70f26 0x5f44e588710f6a 0xe405a8369092a 0x280a3dac8531816)))) (q (q (q (w 0x3d453249cb8cbe 0x136426380129407 0x196c1c689e094bb 0x299625f801293c3) (w 0x185c6eb4ad38996 0xf401c8ad308e2 0x2c6622684931406 0x296c6a580990ee1)) (q (w 0x1e4c40e84d9098e 0x3a428082dd05a2 0x2c960a88b608133 0x26444b84db0f26) (w 0x5f440281a30412 0x21c407480370fd6 0xba04cc0331632 0x1fac04c8c7188e6))) (q (q (w 0x69a04ccb1910e2 0x21c404c8e2d805e 0x2663f584731632 0x1ed43f584731c59) (w 0x38b616e85009633 0x104c52d84d90f26 0x12342458897095e 0x5f423886170c82)) (q (w 0x125401c803d089a 0x1fac58c8c71100a 0x2c6642987b50132 0x2b4c23885110b65) (w 0x16ce249844d0072 0x296c39e8511071d 0x11c426584bf01ae 0x11342d981a70c92)))))) (q (q (q (q (q (w 0x197c245438f8926 0x143426587be8b67 0x124c22685b30a22 0x26458c8871071e) (w 0x1cf204cc8530f6a 0x122c1c486270166 0xe3e25784b50912 0x233c44389491791)) (q (w 0xd6443e844d02fa 0xf2c28e848a8b67 0x2f6c2d943cb878e 0x1ed424a803d0f9e) (w 0x296a2d9c85312ae 0xebc2138431095e 0x252424a8387150e 0x2d41c746278b06))) (q (q (w 0x564084810b01d2 0x10dc2188a5b10e2 0xe3e22683af084e 0x1efe0f586811841) (w 0x6a44a4c649160d 0xe3c1c383a10f7e 0x1cc03687710e7a 0x16ac226805d0066)) (q (w 0x252444581a8871f 0x13fc3c941a98e7a 0x201426387130a02 0x6a4010819706be) (w 0x15b446083e3044a 0x131444b854f0a9a 0x10c44438a5b0a6e 0xddc1c083870712)))) (q (q (q (w 0x16ac1c783b50772 0x21f4226817d111e 0x1ed404c85b30c4e 0x214c24a885312ae) (w 0x81c100833c8133 0x6a60f18870832f 0x314a1c7c53b1041 0x133c0d443a181e2)) (q (w 0x31320d4ce2d0f26 0x6a440244ff80ce 0x218c088889702fa 0x2644ab8853052a) (w 0x16ce22889488353 0x91a313c2971009 0x1aec37a80f319ba 0xcdc10f86ef0dce))) (q (q (w 0x3140a187b5867a 0xb44131826104fe 0x20fc44787eb0c4e 0x218c088889702fa) (w 0xb440a947bf903a 0xac462049498b16 0xcd4474835f0446 0x9943574ad38396)) (q (w 0x9961af870d0d72 0x19401581430215 0x320c41f888f04ca 0x20740be809910c6) (w 0x2b4c11e86130352 0x162c308854f111e 0x5f44ab81a9103a 0x16ec3898a6c8d5f))))) (q (q (q (q (w 0x322a2ddc3311246 0x6b4076885d0e2e 0xd7c13286d90e1a 0xb5c2dd81cb11d2) (w 0x320c4a486af058a 0x16fc3df858b0a9e 0x5f441f888f0b82 0x218c4298111112e)) (q (w 0x255c0d4881d0132 0x30d22ddc6130c22 0x88c37786bb014e 0x72c03289a90562) (w 0x20fc4478c8303a2 0x32b2053c61302fa 0x6fc3228c7b06d2 0x217423b847c8563))) (q (q (w 0xda421d85a101da 0x1bac16883310dd2 0x8f43b88aa30d16 0x225c44780a7048a) (w 0x207404c88630222 0xac4309860d0352 0x255c2de85bb10fa 0x5cc43840a790a6)) (q (w 0x65c0e8815b00ba 0x5f415880a70482 0x255c0d4881d10a6 0x29e2dd887d0b7a) (w 0x1fac0cc89a11009 0x5f42dd887d014e 0x218c4298111112e 0x255c0d4881d0132)))) (q (q (q (w 0x214c0888897191e 0x29e4ab809910c6 0xac615d84cf10e1 0x44444b82d70f26) (w 0x26443181a9103a 0xcf22ddc85312ae 0x20742dd86af8286 0xfe421145bb8352)) (q (w 0x214a211c52b0a4e 0x218c0d4881d0562 0x2fc49142b18132 0x30d414b87eb00c2) (w 0x20fc4478c09158a 0xac43c98897029e 0x29c5d588050b76 0x225c0be81a9103a))) (q (q (w 0x214c04c88630222 0xb5c4e0409992ae 0x6a62868bba814f 0x9fc2ba854710f9) (w 0x2c479858306b2 0xac616880c9112a 0x151e31c853b1bf9 0xbaa2ddc3870d19)) (q (w 0x118c054806107ca 0x414469810b0242 0x16a45c940a98186 0x7f413f4121893a) (w 0x2b41a942eb83fe 0x304c50b40ad8072 0x16a46e786190c3a 0x320419d43e58936)))))))) (q (q (q (q (q (q (q (w 0x1c362a8852a8db3 0x139238bc5d11a6d 0x4a3dfc3c707a2 0x331a474ca810702) (w 0x1036257840d07ce 0x23a479c4bf198d 0x4846e54949846e 0x36c24abc80308b6)) (q (w 0x255c3f988db0ca6 0x255e4d1877891b7 0x34224e0c00d01c1 0x10a46f44a6d93fa) (w 0x10ac2698cc69503 0x3312569c1610986 0x2c1e0b189fd09a6 0x1d6a58ccb030ea1))) (q (q (w 0x14ca5c9c1650742 0x200c58584eb093e 0x2c3f984731c0e 0x1f442c485fd0bb2) (w 0x304e2de83d29757 0x1f445c984371756 0x11cc70388030ff6 0x2c2a5d5c29d1002)) (q (w 0x142412c8d010bb2 0x11cc70388031756 0x23ca5d5c29d1002 0x124c4fe88f38996) (w 0x2c2c0988c529883 0x1f442c08803144e 0x4c662081650eb6 0x4c42ec89650bf9)))) (q (q (q (w 0x2a0426688030cd2 0x31bc5134131897e 0xf8c39d899d0d72 0xb7c3078443193e) (w 0x117c343846314e2 0x1fbc3bc894b1c3a 0x226a638c6690ffa 0x1264583412b8256)) (q (w 0x1f442c487f518e2 0x17f412685f2960f 0x1fcc29f8b0698e3 0x1fec5d587f50262) (w 0x181a098c29d1002 0x342421482e91192 0x14fc09888031176 0x252c53141318f36))) (q (q (w 0x4e40b281630eb6 0x10dc4b2860685d3 0x22ee2c088030cd2 0xa4c3778e271449) (w 0x6ac0d681af0302 0x9bc03381cf03a2 0x1fbc3cd865f1a0a 0x1fec3e885890ffa)) (q (w 0xd0c62087f3054e 0x97412a8af70eb6 0x1fd43cd88bb0476 0x200409887f91756) (w 0x282c37c4131853a 0xb9c1a2464d8c9a 0x282e14e88009177 0x28963fa8beb0fe5))))) (q (q (q (q (w 0x1fd2583cc710c0d 0x11e25f5c49d03c6 0x28162848b0b140a 0x1e6c32e8951100a) (w 0x32c40185830882 0x35c42c487fb0a76 0x31c650581bf0016 0x1fda641c3770979)) (q (w 0x1fd427585130126 0x1c92645c80518e2 0x14ac1fc84f114c2 0xafc1a281390a4e) (w 0x323e3fe87ef0d16 0x323c3fb82e916b5 0x19ec2f48cc707b6 0x328c65586a90cce))) (q (q (w 0x1fd4194831f1916 0xb92647c80518e2 0x1e6c64782551916 0x31c43fa88050cae) (w 0x2cee2188b3a98e3 0x322e32f83191b09 0x23261268a231191 0x16ec22c8363198d)) (q (w 0x23ca647c44d13c2 0x124c6478cb10eae 0x323e2658cc68927 0x32b2372c65b0dc9) (w 0x10341d74c9f8b92 0x1de2206ca87070e 0x1d6c66384c7189e 0x1d5c20e843b0862)))) (q (q (q (w 0x1d6c0ac810a989f 0x313c1dc805d00e6 0x1f441b48c0b016a 0xda420687fb0b12) (w 0x564084440d8b06 0x2b9402e80730eb6 0x313e22688cf01d2 0x107421d8be70eb5)) (q (w 0x35c454384eb189e 0x103624a840d1962 0x103620684930fed 0x1fda249c4191291) (w 0x10dc3fb8145129e 0x109422c8cc69293 0x2f9e32c82e4884b 0x14aa627c7e50fd9))) (q (q (w 0x22ac4534cab828a 0x34de2e58cac998b 0x148c3f984cd0fed 0x361640183dd06b6) (w 0x12641d783811a11 0x20047038583086e 0x28326e7c68311b6 0x288c6b34de99c0a)) (q (w 0x178c4c68de89bfb 0x200470385830cea 0x25ca6f4c68311b6 0x38c64028e2f82b6) (w 0x236c4008cb11bd2 0xfac5824de98d06 0x10dc24c8dcf1c67 0x10342c18de90fee)))))) (q (q (q (q (q (w 0x20047038cb1070e 0x35c4677868311b6 0x35c634188db1002 0x23246e7c9490c0d) (w 0x35c42e385830f36 0x171c2c18dce9bd3 0x14ec3fd4e359ae2 0x160c3e8820f0b12)) (q (w 0x38de26087f6841f 0x29b271cc9a51009 0x1fdc24c84d502ce 0x83c12d8de91c77) (w 0x381c6b8863f0b8e 0x38d434188db1002 0x38e64928e389c7b 0x1e6c4748cf3198d))) (q (q (w 0x38f40ae8e3899e7 0x8ec107825b0eb6 0x171c6f487ed1c6a 0x20042c18d710c7e) (w 0xa92107c68311b6 0x1a0c46d879b1192 0x1fb411d8e389ae3 0x381a6f4c79b1192)) (q (w 0x1a0c46d88011c76 0x96c3ad81571bd2 0x1e6c46487ed1ae2 0xac49b48c98b42) (w 0x37a62ec8b1c9ae3 0x171c2d088c91b9d 0x373e1bb85669193 0x5143f78a610fa1)))) (q (q (q (w 0x38e668487f69c6b 0x381c1c0851f1821 0x1a5c34188db1002 0x200470383811c72) (w 0x149a71dc68311b6 0x144c3fb8e3d8292 0x381c2758e3b100a 0x1d6c34188db1002)) (q (w 0x379c4b988049c77 0xddc10788c10bb2 0x23243fc83870ff6 0xe0471d8e390292) (w 0x1a0c46d88011c0e 0x16ac5d041498eb6 0x38d43924e3b8fa2 0x131425487f306b6))) (q (q (w 0x17342d58aab11d2 0x97430186050b7a 0x10ec3cd87fd0fde 0x379c40285db0292) (w 0xe0471c88c10bb2 0x83c1bb88c90ff2 0x200470383870ff6 0x249a71fc68311b6)) (q (w 0x15b42de854d0382 0x17646f388050a6e 0x1fe41c08e391182 0x1fec10783771192) (w 0x1fb43e88e07070e 0x1a0c46d88011c7e 0x24e40e28108924f 0x197c5dd80e90296))))) (q (q (q (q (w 0x1a0c46d88011c0e 0x14ac5208a7e9c83 0xf6c03e809f0272 0x30ac3a88e4111d2) (w 0x249c30083a3074a 0x1ff43f787d11252 0x10ec04883890f36 0x176c29b856d0292)) (q (w 0x23042ec8de7100a 0x23243fc83811c72 0xe1c3fd820f06ee 0x1a0c46d88011c0e) (w 0x77203ece3f0fda 0x96c039860117fa 0x17640d5807d0b56 0xddc10788c10ada))) (q (q (w 0x381c1c387fb0a6e 0x1fe434188db1002 0x1f60a4843b1192 0x16ac0ee817d0a9d) (w 0x286a048c07304b6 0xd6429b80910356 0x83c2d580730772 0x1fec1bb88c90ff2)) (q (w 0x12040a4843b070e 0x236c4008e0700fa 0x2cd440240918d06 0x1fb422585d91252) (w 0xddc3cd825d04ae 0x381c1c387fb0a6e 0x1fe434188db1002 0x2443e881491192)))) (q (q (q (w 0x12a452f899c8747 0x15344748d850302 0x180c2de85cd1556 0x1e6c3f788c10bb2) (w 0x1fec29b8377041e 0x236c4008e07070e 0x10ec46487f90d06 0x1f4403e84eb0292)) (q (w 0x112a240c3a30122 0x38142e686030bb2 0xddc1d18481100a 0x1fe41c387fb0a6e) (w 0x1f40a4843b1192 0x1a0c46d88011c0e 0xe0471c80910fa2 0x1a0c46d88011c0e))) (q (q (w 0x24626887f680fb 0x8ec38e8de90c05 0x5264188881133e 0x106c1ac809513b5) (w 0x16f42fa875b1556 0xc3c18881490f52 0x1fec17485370fda 0x1de42d585970fa2)) (q (w 0x133426a87f3160a 0x24466383f50a22 0x1fe410784730ffa 0x10dc71b807d1192) (w 0x1fdc24c8a6d0272 0x1a0c46d88011c0e 0x195c5168e3880fb 0x381c3fb807d100a))))))) (q (q (q (q (q (q (w 0x1f634188db1002 0x230423a804d13e1 0x25046978b2d154a 0x1ff46cd87f30a56) (w 0x379c2ec807d041e 0x1a0c46d88011c0e 0x19d450687fb0a6e 0x412048c8c90ff2)) (q (w 0x4fc04840959296 0x246402807d0ef2 0x24426e84c9198d 0x5266388e3a8123) (w 0x1fb40a5852700f9 0x173426b87f30292 0x2442758e050862 0x236c4008e07100a))) (q (q (w 0x1f2048c07d0d06 0x24c03e414989fa 0xe8e12e870a841f 0x1f404884fd041d) (w 0x83e2f48de68123 0x24410781491009 0x1a0c46d88011c0e 0x24a048c07d0126)) (q (w 0x1f4048814989d6 0x17a428c8de680fb 0x83e2c686e48123 0x2c2a225c6990d39) (w 0x22cc15486871a36 0x14ca240c6691136 0x195c17246999292 0x1b9403b81e08dcb)))) (q (q (q (w 0xe1465241e18cae 0x9745e7470b80da 0x12542268a729103 0x249e3288ace9193) (w 0x255a494c0db1b29 0x1444647495789b2 0x267e25781490fee 0x24a240c1510901)) (q (w 0x2cd63fb8a6d89fa 0x38a41b98bdb1395 0xdce226899f0f36 0x267446f8c6f0d35) (w 0xdcc3fc85370b7e 0x200c33487fd0fde 0x249c400840d099a 0x31041a1860286e7))) (q (q (w 0xdcc2818b0b0bb2 0xb7c3f683d30b7a 0x200c45988410596 0x1fec1fa8779099a) (w 0x12fc663844d13c2 0xb2e59a8949099e 0x132c3fb84fd12ad 0x56c24042cb8596)) (q (w 0x197c1e543738a4e 0xf2e2658697089a 0x1de4240c8c91251 0x249e16b88309193) (w 0x5140824929829e 0xf2c07484cb0fee 0xb2a1e5c2cb016a 0x544e044818902))))) (q (q (q (q (w 0x41407489be802b 0x1de40a882cb016a 0x1f440144818902 0x1204275837312af) (w 0x144466344818ffa 0x3a44e5499f8a1a 0xb2c05a813b020a 0xf2c24087f7133e)) (q (w 0xcea165c2cb1192 0x125416543cb83fe 0x31040a287f68903 0x238c61e48c98272) (w 0xdac5ed8ac691c7 0x29446fa8c1a937f 0x82c11549c18a6e 0xe94246420b856a))) (q (q (w 0x186c30b8ad88457 0x185e0608782856b 0x9c1af49cb8fea 0x3ac0778d3493c3) (w 0x2b660758c3694a3 0x2cd618683090d71 0x2f3e41d8111103d 0x2ff632e838b0e0d)) (q (w 0x2d0a484c4571211 0x306e2c886470a76 0x7e4487c457121d 0x1f2c4e88add196e) (w 0xa3c35f4c378cba 0x9a42e48c368d7f 0x2ff45bf87390c8e 0x164660d85910a76)))) (q (q (q (w 0x6e44fa82350525 0x288400e49f58cba 0x14ec4108a21882a 0x7260dc4570c8e) (w 0x156c2ab83ed13a2 0x1974058828107db 0x114431586470a76 0x15ea058c45708aa)) (q (w 0x1974058828b1836 0x28842bd40b18a76 0x2c431a867f1042 0x191c32e853b04d2) (w 0x1afc14183ec8503 0x18d415c867f0502 0x9a429d865d0162 0xb5c3c040b18c8e))) (q (q (w 0x2d0c0fc42819016 0x6c323853b0372 0xa0c5e3428b8162 0x9a405589f503f2) (w 0x14ec058801b0c8e 0x155c10a82848157 0x347415cc647033a 0x6c058828b0156)) (q (w 0x2ae134853b0cba 0x1d1a058c53b17f9 0x2ac058873508c2 0xa2e29d8b7f052e) (w 0x1d3a1f6c9031035 0x2dfc1a94457981e 0x15ec2bc81770376 0x1186055853b0cba)))))) (q (q (q (q (q (w 0x2ff41a846bf8bc6 0x67415c855b0076 0x2ac32382690a76 0x1ce43348d128573) (w 0x2ac05887470e7a 0x1afc14584610bb2 0xd42058c53b16fe 0xd4c0cf855b12c6)) (q (w 0x14ec2bd85790376 0x2c460b80ab0c8e 0x127c22b428b8cba 0x171c2fb8591075e) (w 0x2641a987470aaa 0x2ff45bf83691b16 0x305c14585d90bc6 0x191c29d80b108b6))) (q (q (w 0xe4438340b18156 0x1794009428b8cba 0x1ce21b8c35106e2 0xf241d485c707a6) (w 0x156c2aa819f0b7a 0xae40fc897706e2 0x15f42bc8e010372 0x2ac32382690cba)) (q (w 0xe1c29d80b10516 0xa12055c58d0162 0x2c6323819d05f6 0xae63ec80cb0fb5) (w 0x1d921b8c9c31035 0xdbc2aa4147828e 0x200400587f486df 0x19141b743918fe6)))) (q (q (q (w 0x213c065885e86df 0x11c426380148753 0x110c67f4457889e 0x12fc2658c5c88c3) (w 0x19141b48d368b23 0x87c1ef88de8d7f 0x2a8c19e83370d1e 0xaa468c470796ae)) (q (w 0x10ae0b2842a92c7 0x1ad20a6c0c10299 0x6d24bbc8d31abe 0x388a0dac6290cfa) (w 0x19f624a844d14aa 0x387c4fac6490f35 0x19f43d98bb71122 0x1e7a33ece0f0f96))) (q (q (w 0xb444fa4a21973e 0x1f2c51089f59c3e 0xc1c33e87af1ba2 0x1e7c00b80110036) (w 0x17a41c08cc48cfb 0x288628984991c12 0x191c14289950ab5 0x2c220858305de)) (q (w 0x26560bd817502f2 0x191c3db82ef1381 0x2d405d80c7050a 0x14ac38683f91be6) (w 0x1ecc5c8815b0a4e 0x7c4ca87471442 0xb4416b82d50f36 0x5e400d82bf058a))))) (q (q (q (q (w 0x1e940ba80170022 0x1a5c6d387bb0f82 0x1eac3cf8307173e 0x168463a49958cfa) (w 0x2d0e0bd81750b8e 0x27025cfcc6b16a1 0x2e440ad8987148a 0xb0400f8a210f66)) (q (w 0x1e6c2a08e21059e 0x1edc29b8b9f0c86 0x1d1c32b898b1686 0x1f2c0658675179a) (w 0x1eec33e87ab132a 0x6c18386971b4e 0x1f043d280170022 0x1d7c142467d8f3e))) (q (q (w 0x2d4064879b0c8e 0xd640bd817502f2 0x1d7e3228b5e82f7 0x1ab23d2cb8b0fd9) (w 0x1ede3338609170e 0xb5419a82010d11 0x226c1138b0a8403 0x12fc26587f0866b)) (q (w 0x26562668d868f83 0x2b25afc4cd1b5d 0x19ec6e640ad82ea 0x2e7e2298e2a9717) (w 0x16ea59dc5a11675 0x18dc6d845bb8932 0x254632c8950978f 0x3312212c42f0849)))) (q (q (q (w 0x16b44b1442f8a32 0xf5e2d783d692c7 0x75260dc6211999 0x18dc1d341d58b42) (w 0x2a3e2398a8e874f 0x166a37ec3d90df9 0x2e454d459b878e 0x9961a482649537)) (q (w 0x37d261bc9b71bd5 0x26dc3834c418b0a 0x27062c289c08e0f 0x200a635c4371551) (w 0x21ac2ba4c758192 0x21ae00585830192 0x332c28085bd1765 0x2f5a647c2d106b2))) (q (q (w 0x164e2c9837701e2 0xc1c0748d810c29 0x11043348a2717ae 0x16c41a7816a994b) (w 0x2ebc3348ca51582 0x27fc22084790a0a 0x1104065847308f2 0xddc34b85610a7e)) (q (w 0x14ec2bd85d9071e 0x5ae32e800b0b06 0x31521c7c2551a71 0x32c3b7806701e2) (w 0x200c21b857104ba 0x1c8440d44798196 0x2c2c1844108f2 0x1fa40b5853b0cba))))))))) (q (q (q (q (q (q (q (q (w 0x11e606580ab0b26 0x370a2b8c0cb07d9 0x45e33f82e7022e 0x15c408b89d90f21) (w 0x274406585c9196e 0x11e42e581f90cba 0x2c2c1853b15ba 0x35c20b5c16b02ee)) (q (w 0x11e622e845f136e 0x110432e8a0502d5 0x5ae29d800b0b06 0x2ed22b8c365193d) (w 0x16c62848593946e 0x2b5c6318b2115b5 0x2bc21dec441077a 0x7400c801306a6))) (q (q (w 0x33dc22f472194b6 0x26dc2f185fc936f 0x274439085c909a6 0x160c22080ab0cba) (w 0x369c29d84370016 0x19ec5a2472182d6 0x4561388114936f 0x45c0fc8af71a71)) (q (w 0x10dc33082b1103a 0x2b7406588971b4e 0x201400585830a76 0x2ac0b58721136e) (w 0x45c61d8792822f 0x26dc44b80ab100a 0x45e065816b0e42 0x15640b5c35908b9)))) (q (q (q (w 0xc942e58b550412 0x2b0464485b08e43 0x110444389ff8cd2 0x2c2a254c4a9022e) (w 0x2c28480fb81f6 0x189a254c4a90882 0x130c3c942b18562 0x206a254c4a913b2)) (q (w 0x1fa448180cb0536 0x12a444b88850b12 0x12a608b800b0196 0x143c353867d0e41) (w 0x12a432c8b8b0cf6 0x12a600585830882 0x31d2313c3251451 0x1fa4220845f052e))) (q (q (w 0x2c08b88850b12 0xe3c40947218196 0x189a1c7c7bb177e 0x250c65c46278cb2) (w 0x189c4aa819d0bd2 0x1e341c7886b0ff6 0x2c2c187bb110e 0x1c842548117086e)) (q (w 0x8244a18c5c822f 0x25545aa85e904a6 0x2e0a1c7c4370b96 0x385c14d83d90cfa) (w 0x160c1c786270f2e 0x1984158438f8b12 0x1fac3908ce90563 0x21ae00581170b12))))) (q (q (q (q (w 0x281618f867d0649 0x12a4435878d071d 0x164a08bc00b022e 0x2b04644850901f6) (w 0x45c34b8669077a 0x1c8429f84410016 0x2c14d893a81f7 0x1cc3d8411781f6)) (q (w 0x160c23b83b302ae 0x22740b583771276 0x32f421b844117ae 0x45e00580fb022e) (w 0x318c1de854515b5 0x3c408b41578016 0x11e458b83d2822f 0xe3e0ab89fe82d7))) (q (q (w 0xef643d858b0fd1 0x234223bc8fd12b9 0x11e612c8d010bb2 0x2c23c838f0779) (w 0x158407d84410196 0x5aa1c7c697022e 0x55c64486691582 0x16c20b5c00b0882)) (q (w 0x11040ab8c89113e 0xfb434b81170ac2 0x21ea1c7c38f0196 0x3ec065838f02d6) (w 0x257c114857a82d7 0x2832114c6550c52 0x178c55482290f1a 0x369c21b800b0b06)))) (q (q (q (w 0x225a1c7c11702d6 0xa6c40e80cb0562 0x3ee07d800b1592 0x3ea158c16b071e) (w 0x178c4aa40fb82d6 0x10dc08b82b101f6 0x1bf207dc00b0b06 0x16ec107845906ca)) (q (w 0x1ee443e41178ac2 0x219a0b5c8870fd6 0x211a107c8650f72 0xe3e42b82b18196) (w 0x206440580fb1019 0xfb616e88b8877b 0x212222cc59f1729 0x2a82254c0cb0222))) (q (q (w 0xfe4585454587fe 0x3dc5e043fb87f6 0x1e0408887908b27 0x1fa408887d88b63) (w 0x1c862d48b948dfb 0xeba3c6c29f0fd1 0x3d45dc47b19c66 0x8ec39c88610666)) (q (w 0x2d5402982b30aee 0x10cc4f987a30bfa 0x32dc47f84d307de 0x2d6425787b10826) (w 0x200c2d28437037e 0x187c56788510532 0x50c3c686530cca 0x16a4252829d1036)))))) (q (q (q (q (q (w 0x200c2b287908667 0x2b3c428829918ea 0x1e3432985a510f6 0xcca219c29d1036) (w 0x742199c43302c2 0x10ce1c388850b0e 0x10cc4f38b030e71 0x169443d843714e6)) (q (w 0x194c332895b0c3a 0xccc3b7824500ce 0x129414e881b0f1a 0x30d443043338b52) (w 0x214440d8c750666 0x194c567829d0532 0x10ce03f8dec8667 0x159619980fb1125))) (q (q (w 0x187e2b2852710dd 0x16d463e83cd0211 0x13cc27682e10882 0x22bc06380bb0c3e) (w 0x21bc220883b111a 0x159443781450aca 0x2bc41bb891a85c3 0x178c1ce8324879b)) (q (w 0x15962f1864c873b 0x9bc33f844f0ebd 0x2b744e881f9196e 0x1afc29d87cb0cba) (w 0xec22dac6450ae2 0x13ec380461f9b5a 0x1afe27d87248cff 0x2e423c6c5851555)))) (q (q (q (w 0x389c3778923061a 0x1fbc3fe8b571abe 0x2a8c220845f02b6 0x1fd46e587f305c2) (w 0x414384810a90d7 0x22e631d8b7c8e13 0x23f63f988011186 0x246e5058aa30fd9)) (q (w 0x1fe43eb818d03e1 0xddc08280b51816 0x22c424387fb01d2 0x149c27583f9150e) (w 0x10346278b571546 0x125440288fd0cae 0xca43fe844d0902 0x175a0f8c7f302b6))) (q (q (w 0x118210bc21707e6 0x17744ce8a69021e 0x2c2c52f83db0b82 0x13ac4cf83d30d16) (w 0x19a43f982e90d32 0xca43f787fd0596 0xf0c1c088f2821f 0x31c432b85130fe6)) (q (w 0x200c24c810f100a 0x1f442cb87fb00fa 0x434256410f8b56 0xcd44fd85bf133a) (w 0x201433483d31616 0x13ac53883f50a2a 0x133c34c877911e6 0x1fd41c88b93093e))))) (q (q (q (q (w 0x19843f787fd021e 0x1f442c1807d1006 0x165c3fd8a0b0b56 0x17045488b96821b) (w 0xb2e18f8ab2821f 0x1c043a487d71509 0x1a2c343820707be 0x103424087ef0ffa)) (q (w 0xba418f87b685d3 0x121c3fd837709e2 0x14ac1fc8495150e 0x103422681490a4e) (w 0x232424088050cae 0x5240f042e99416 0x237424088050f36 0x786174880308b6))) (q (q (w 0xba6265882d0d31 0x20021f9c307066d 0x116c43543398672 0x12b653086d8881b) (w 0x1fda34cca611901 0x127425288c3081a 0x1b663308a0b0fda 0x18a45408dbf18b5)) (q (w 0x1e6c2b985e3136e 0x1de60a08a608e93 0x265a3ebc0f108fd 0x2874402482d84ae) (w 0xfac261801890d7 0x1ec45ec8a250726 0x13ac31e48b18d46 0x1d243ca80f11162)))) (q (q (q (w 0x169421b84730d06 0x1b6432986650c32 0xa7c19c87d111b6 0x236c43586610b52) (w 0xce63308a0b0fda 0x210222cc63908b1 0x1ea419b875b15a6 0xce43fa849b11b6)) (q (w 0x198450587ed0286 0x198450587ed0622 0xa7c3e883e5100a 0x237a19cc3390fea) (w 0x2984375463d89f6 0x1fda3a4c30f0db3 0x1fb42758339123a 0x1fe2435c6611416))) (q (q (w 0x31c05d8a311436 0x2c543f787fd020a 0x236c50587ed02b6 0xce43fb87f90b0e) (w 0x33cc5dd80e90cc2 0x30ac3a8836d06ce 0x194446d81f11236 0x1fdc14f886b0fa2)) (q (w 0x198450587ed0672 0x1fec1cd838906ee 0xd9c67940bb870e 0x12242298bdb006a) (w 0x19443cd80bb090e 0x10743f240bb90d6 0x282c3f680bb0772 0x2ee19c87f70cc2))))))) (q (q (q (q (q (q (w 0x282c3f6815b0211 0x161e33083390fee 0x122c30e8b7d1c61 0x2ec02e858701d2) (w 0xce43fb886b0ca2 0x16a43308a0b0fda 0x2dc4019890c8177 0x247c3fb45878c5e)) (q (w 0x198450587ed0672 0x2012435c0bb0fea 0x1f44206886b11fa 0x198450587ed053e) (w 0x2ee19c87f70176 0x103631c859f1621 0xce43fb8beb0175 0xce60cb8b968177))) (q (q (w 0x19a41e989630d15 0x22c65f8880490d7 0x165c4e8853b12b9 0x23cc2f285b90cba) (w 0x3ec3f989490996 0x22c405d88010fee 0x279c5848b189163 0x29b43fb8499084a)) (q (w 0x10944f38b189187 0xdcc3fb44258932 0x176447681bb084a 0x165c46184eb1616) (w 0x255c3fa83870ffa 0x2c9a1b9c8051162 0x10960ee82131292 0x22c63d2805d0b3a)))) (q (q (q (w 0x1d6c640805f0d69 0x22c411d82510676 0x3a40a187a50046 0x6dc1b987ef0ffa) (w 0x2840fd829b0fda 0x17411d842484a3 0x1fd407881090676 0x1fb40a183070b3a)) (q (w 0x10941c38af8884b 0xdcc138825115e6 0x9462ce829b036e 0x6dc1b9838b1511) (w 0x64c0388ce08717 0x7bc128838b0ea2 0x1fd2128c1b70f36 0x13ac242837708fe))) (q (q (w 0x3a40da8c3d11de 0x6dc2ce8a1115e6 0xdcc3cd8251064a 0x1b320dac3730bc6) (w 0x2ec47242518046 0x165c4a841b5836a 0x1e6c0da87ed0717 0x18f448e41b586e6)) (q (w 0x52c51c8ac50e1a 0x200c0488d0886e7 0x23c46208c24884b 0x33243fc8cb10a6e) (w 0x1f442ec86190c52 0x1a6418686a90d4e 0x7ec3f787fd060e 0x1fec0a1879b0c4e))))) (q (q (q (q (w 0x167605d8801036a 0x336231ecb2d1381 0x8f437547518b96 0x1d443e88a610eb7) (w 0xcec11d863d0ff2 0x50c5628a450b3a 0x6d43fd87ef0ffa 0x189c0fd80bb1002)) (q (w 0x109632f84250f36 0x16f42d184370c01 0x1fe453083d30fa2 0x29d42ec863d0dd6) (w 0x200c3348a27158a 0x2fec52281ff00fa 0xc440a189250476 0x1fbc3fe8425100a))) (q (q (w 0x2ec40081b50ff6 0x7fc337899c884b 0x2fec34e8a5f0d3e 0xc443f78143124a) (w 0x144c4cf880507b6 0x6d43fd842509d6 0x13ec11f8a7e83ff 0x28e448e83730fca)) (q (w 0x1f44018b570e1a 0x1fdc0a587ef0ffa 0x31b434341ff83fe 0xcec2e1821d0442) (w 0x2d5c46f830d031a 0xdce380873f158a 0x7fc3fa80fb1b41 0x200a0ffc0bb1002)))) (q (q (q (w 0x2ec4008e07143a 0x1fd2212c4810fea 0x12047038803143a 0x7fc05d88010fe6) (w 0x217427482508903 0x13dc0788c3506f6 0x1fd2128c15b1146 0x200c3f7825103e2)) (q (w 0x14aa03ec7fb00fa 0x94616b81f18e0e 0x1fdc0ff81b500f9 0x167609c82e880fb) (w 0x16743338a2b066d 0x127c26788410d16 0x13ac266859d9006 0x1204402865900fa))) (q (q (w 0x23ca2e1c1ff0fe6 0x19640ff87f31bae 0x18f603e8481100a 0x19640ff859d0fe5) (w 0x381c03e8481100a 0x1cfe05d88010c7a 0x1d4623f80231851 0x50c0788bb107b6)) (q (w 0x1cfc2878515198e 0x1ff431e87f510ba 0x120440281b50ff6 0x1672240c5c300fa) (w 0x2014078847b09d6 0x1fd421f8625084a 0x2004240844d1c0e 0x1f40ff87f30176)))))) (q (q (q (q (q (w 0x148c1ef868680fb 0x1fec2c482f083ff 0x200403e87ed036a 0x1f467744258176) (w 0x51438687248903 0x12043f787fd1c6a 0x7843f984fb09e2 0x1f43f681e30fea)) (q (w 0xba20f0c9570126 0x2e4c2398391093e 0x1fdc03e87ed084a 0x12043e880bb03c2) (w 0x4342d087f88177 0x2ec4028bab021b 0x1fdc03e87ed036a 0x6ac64540bb83c2))) (q (q (w 0x73e11d8af7039e 0x1fdc0da829b0261 0x43403e87ed03c2 0x7843fb807d0fda) (w 0x1fb463882f0821b 0x23cc3f9413180fa 0x144c35485e90262 0x1fd40868805063e)) (q (w 0x1fb40f087f70176 0xb40e8407d80fa 0x554128402d804e 0x1aa410586028177) (w 0x12428a85e90852 0x171c50384c109a2 0x2162086c6750f5e 0x10dc6834131981a)))) (q (q (q (w 0x19d42978a0c836b 0x1304268804883c3 0x143c28a804885d3 0xe4639686cc85e3) (w 0x291a158c1110561 0x26fc1da44258a32 0x218417088508903 0x170e14c807c8b3b)) (q (w 0x22d231ec6391719 0x32435b473f81b6 0xd1466186068f37 0x1bca3d2c25d0876) (w 0x61471646f385d6 0x1f961648a6e8fa3 0xec23f6c3e3163d 0xe141d747ef8066))) (q (q (w 0x1fce1fc852a870b 0xaf23facaed1bdd 0x1fde0fc831f12be 0x1fe61f682dd1229) (w 0x149c38684fb1be5 0x1f23fdc1450192 0x98c3ff47fd852a 0x16c02883b08fff)) (q (w 0x200e28986269003 0x2c0a402c3ef0bad 0x1812451c597070e 0x22c621b8ddb0be6) (w 0xf0e28883c309cd 0x17cc34083c707a2 0xe04288841a89cf 0x22d61f786028837))))) (q (q (q (q (w 0x123c0d485f30026 0x197c146831d067e 0xcfe21b84991146 0x12fc144864b0c69) (w 0x106c00984530352 0x83410881650116 0x160440283ef03de 0xa5424c865f001a)) (q (w 0x7be16e8b968117 0x14f419f85f50115 0x10dc24c88a30b42 0x17cc0b189fc8117) (w 0x22c4045860309ce 0x228c32f80110b02 0x4a045c4370932 0x58c26189fd09a6))) (q (q (w 0xe9449f8488841b 0x3945aa803f00ba 0x132c1f783f10346 0x68e24c8b3b06ce) (w 0x1f45b080950f01 0x6a425f809581d2 0x197c29781a30026 0x4e424c820d0536)) (q (w 0x21f406087588347 0x532108c7930fd6 0x7ac0d1436780ce 0x12641068303068a) (w 0xcfc14a85810116 0xf441c083c28117 0x315442841a3878e 0xf0e62a88528607)))) (q (q (q (w 0x1d543bb87790f01 0x2f9411382dd0dd6 0xf0c44d8b0b1166 0x199c02e8b1b0606) (w 0x4c15e8d170996 0x14345cc80e9090a 0xa9c1378c8b09d6 0xd0457b8b530a66)) (q (w 0xcfc045825d0686 0x28c0068011001e 0x1f4451829b08e6 0x126410681a3052a) (w 0x3e2c0865f086e 0x22e03e894b1861 0x285a113c0670ec1 0x18ac09c84cb012a))) (q (q (w 0x2e2c4f58b5b0026 0x8340d1800f0a26 0x160424c865f052a 0x25bc7168780801f) (w 0x1c5a04ac2750116 0x5f404a420d84aa 0x211c16e8906812b 0x22c07d87810fb2)) (q (w 0x30ec3c1430384ea 0x2544a1433f9086 0xa6c269833f0606 0x2562c0800f0b3a) (w 0x3c43ec8c530ec1 0x2543fe430381f6 0x2db400940958996 0x1a3219fc31f1716)))))))) (q (q (q (q (q (q (w 0x3c46ee43c38706 0x21841e98862890b 0x2d406f807d090a 0x85c2eb8213007e) (w 0x180c50783a50b7a 0x14cc0b283430c0a 0x3421b8b31082a 0xf0c2c084cf067e)) (q (w 0xd0e24f836b14ca 0x370408481410ea9 0xb743fe43a581e2 0x1741d243c39166) (w 0x1e0c1e18862890b 0xec42c0848510c2 0x133c1b5834316f6 0xd0e19f8437093e))) (q (q (w 0x25ba1e1c4af0a65 0x210c60e84858192 0x2204507821689cf 0x1bc04f809d0926) (w 0x3421b816504ba 0x218c07d88528927 0x11e623c83028c97 0xa5403386b100f9)) (q (w 0x1ac60a088430fb6 0x160424984790ec6 0xcfc1a1829b0c96 0x3e14e800f012a) (w 0x16f404ac3591765 0x1e0c07d8780867f 0x30ec67288428687 0xd0c14a807d0116)))) (q (q (q (w 0x2d5223cc5810b3a 0x139c2de84938b42 0xbcc2eb475987a6 0x17641a28881141e) (w 0x9743ac4779860e 0x167432586b10ec6 0xa5403e829b0b02 0x1aac3bc88d08d63)) (q (w 0xa6c358830304ba 0x1674325847902c6 0x3ec5ea43038b02 0x2e2c5b686b18092) (w 0x1f2181c303063e 0x33ec14a875999c6 0x1de618f8b8b16da 0xd4c1d8805d1b81))) (q (q (w 0x6400e8cfb06a2 0x127c267843707b2 0xf4c2de8880900b 0xe966e08793074a) (w 0xe9414a87590f21 0x10dc2c083b100ba 0x1f21d2c4cf093e 0x1fa4442887b0f8a)) (q (w 0x1f143c34759852a 0xaa416e83d70eee 0x2c2c459833517ca 0x1ff40b586691136) (w 0x11dc2d585970eb2 0x104c1d2835906d2 0x160429984eb082e 0xfd4267849f086e))))) (q (q (q (q (w 0x1d54078897482d7 0x1f21d2c1390eee 0x4e41d282951b52 0x5ac14d84cf02ca) (w 0xc0c40284cf0ef2 0x1f20b5c303097e 0x133c3c18295120a 0x160443088630cd2)) (q (w 0xe9418f8b6c874b 0xc0c0b584bf0092 0xd4c1d7416b801e 0xc0e07b80f517b6) (w 0x6400e8351075d 0x376c18181a911d2 0x1d21d2c65f0932 0x278c1db83d90856))) (q (q (w 0x41223bc0170932 0x1d6609c80e91af2 0xf641e181a90986 0xe943d584770702) (w 0x197c24c84370536 0x10ac1e183d888ef 0x6a41ec442b82ca 0x314c1c080e90ef3)) (q (w 0x10ac03a875313b6 0x197c00d80170f2e 0x23a2215c3750932 0x126407a89e70352) (w 0x123c00c48058cbe 0x197c24c80f7173e 0x1f415f86849103 0x9741838295068a)))) (q (q (q (w 0x1cf403a889b02ca 0x1ca4275851313b6 0x37e439c873106a6 0x20141a885ab0b42) (w 0x126421b8581074a 0x388a458c8810cbe 0x10aa461c44d1bae 0x230c23b85a10b56)) (q (w 0x10dc0b5865f1162 0x298c3a9416b801e 0x4e40b181651af2 0x37ca215c0170036) (w 0x35e4585813b0bb6 0x144c26987cf0eea 0xf6c2158b5b09d6 0x132c3d5442b8f2e))) (q (q (w 0x38443dd829b0856 0x11cc05185810f96 0x2f041f588008857 0x29cc31980f7086e) (w 0x17446da44778932 0xc64682831d15ee 0x3dc46b84770eeb 0x1dd223bc3c7086e)) (q (w 0x15dc45a4775878e 0x1dd45e089e716a6 0x10dc22a8499142e 0x11dc1e4827101ea) (w 0x15de14d842b0ac2 0x8c46f88b010ed1 0x2f040d581bd16a6 0x115450b822b0eea)))))) (q (q (q (q (q (w 0x1f840c283c904e2 0x16842cb887308ee 0x197c24c84370b06 0x10ac14d829500fa) (w 0x10dc1f78b068457 0x8ac1068803078e 0x1445e042318856 0x2b944f3863306a2)) (q (w 0x8c41c388cf0b76 0x10dc115820d1a0a 0xf22028c42b0932 0x15dc02880f701ea) (w 0x3ec42440518856 0x134c23c422b90b2 0x3c0b580510996 0x1463d6807c801f))) (q (q (w 0x22ba0b5c20504fd 0x165c3ba42319786 0x10ae18f84310e2e 0x215423bcaff0125) (w 0x147421382d888f3 0x15de474849085b3 0x11e623c84771475 0x19dc16c828d0aee)) (q (w 0x10ac34a86210c56 0x34142e7831915ee 0x9d466a896e85b3 0x10ae42281850633) (w 0x139a2bbc7dd10ca 0x29b4429463383c6 0x29b43fa887c8eeb 0x1dd43d6c0c9028a)))) (q (q (q (w 0x15dc31984730146 0x1ff418e8dfd001e 0xa6c00782d90c82 0x1ecc53687ce85b3) (w 0x18cc51182d88c67 0x180a16cc00f063a 0x105c33c869115ee 0xe0414484870c6a)) (q (w 0x12545af842716f2 0xa2632f8641089a 0x61414483191089 0x29b4144c7dd10ca) (w 0x1ff414d8d670a7a 0x1c4c6924319801e 0x12140a9835f1522 0x1dcc1f18c41130e))) (q (q (w 0x5143e281850a6e 0xc643f5887d110e 0x1ff4341800f0512 0x359c14d893b0a7a) (w 0xa260f1886282a7 0x215218cc4a910b1 0x54c23c431d9476 0xf8c62c4153801e)) (q (w 0x1ee43e682871a9e 0x1f6c42b8c1d0ec6 0x12a60c2848488f3 0x1a460648d4f0ece) (w 0x2adc18e87db1086 0x16e42cb825d0bf2 0x19c3b3477584ea 0x73e11d81cf128a))))) (q (q (q (w 0x73e0e787ad0fb9 0x73e0e787ad1ad1 0x1f64423858b1b45 0x14d40d5828f039e) (w 0xd142fc877511da 0x359c27083a30246 0x16e405185970536 0x16f41c384b504ea)) (q (w 0x2bc08c41238b9a 0x2be25a8ac709b6 0x73e3b0814d0f01 0x15f4147851d0921) (w 0x1a5430d861d13a2 0x165c1c380af0246 0x378a057c4b50cba 0x190426d86951396))) (q (w 0x2bc3ed885709ce 0x16e414d8d671b86 0x4c0d340af84ea 0x5a409284c90432) (w 0x173c10686070876 0x2bdc68881f90be2 0xa6c6b38275015e 0xaf8b2e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,141574580498314734954767695205386514776083),(1,2150098844208105591415719610859524),(3,1013406683718885509),(5,66527433515093),(7,15101075577),(9,119860593524869),(10,98966516703367),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2147663877),(22,468412297619251205),(23,1026920227353051177),(27,125355601207437),(36,981902380337037398),(40,9335178503470135394356),(59,9408979023550479835298),(60,59243416400319521383055493),(62,1474612),(65,130302598054029),(69,116560313417749),(72,140204712845519),(73,794718),(74,1062977070776754213),(76,139649050722388),(81,876630),(83,562985690300915729),(84,3689731653698337374237),(85,15504023733),(86,896314743211597958),(87,2832539047511773788252601001097254729944080437),(88,9335083925129450070164),(93,37782510936674313209126941),(94,5704687635),(95,1823994134915096582),(101,16979255381),(114,116560313417877),(115,1148544912331382946),(125,123703179010133),(126,6510272597),(129,83015275544584),(134,9408979014206778687574),(135,4686036001857030864941),(136,139102516093015),(138,986374640124461203),(139,127008962781399),(142,1436706559140151340),(143,2988719334706387304468),(144,16980582615),(149,572025876313808919),(150,6375858196),(152,9408979005958091751510),(154,423372451980943379),(163,1008885487811174433),(164,1826913),(166,29139004432392),(169,76776124633964279412047993),(171,563016479982411861),(181,490925348289355796),(182,15302434965),(183,1148557005885292701),(184,1121518367436087446),(185,125909182619784),(189,8449342941223417585685),(195,3837377684775725506565),(198,3837386693622905561120),(199,10773348923201055662084),(200,10773348927599370608644),(202,125907236135081),(203,59927746158624),(208,810742502202318980),(209,9298267022367435382940),(210,68916815426303685291212965),(211,1026919682362613892),(212,9076811514592278274198),(216,1324083581899038726),(217,1324114368627269641),(218,69521536635569527254950057),(222,1035923583082487942),(231,7822122127965194461192),(233,1022421580360491158),(234,9408979014205906002082),(239,140204444647637),(240,1148557008704381089),(241,794711),(242,46733271146516),(243,103909553512468),(244,1806001728584532012),(247,572025879400980509),(248,309514329593235973809168154656),(252,102266259734690),(255,563017030140936269),(256,563017027993190445),(261,105016045478050),(262,127557107720365),(263,69521647351997886754103337),(264,628942454927499853096473657397),(267,138554371768461),(275,954842291477225481),(276,631425288912419899384035377314),(277,8486515701484524347494),(279,869298093920936096),(280,69825498636373),(281,129757942767783),(287,4362461201),(289,35738154803217),(292,140203303493808),(296,309514329593235973809167925277),(306,2150143414885813461893590642900996),(307,5839167541),(320,7822284264151601283133),(323,486445391383175204),(324,139652339056737),(325,1044962122311327879),(328,140203236507863),(336,99517145047104),(344,1139536058171293783),(345,47834460495904),(346,140204176105638),(348,1139528367697362984),(349,6510272577),(357,140203236507841),(364,1144053406526595193),(368,138546787311701),(369,307041168638452088749129302044),(370,9408947485158948569250),(371,869298643609600157),(372,1139534415145844822),(373,29140346839060),(374,1148557009844371508),(375,1035953269560516713),(376,9408852910117939150934),(384,1135012671898681500),(385,70125667499476614626074756),(386,46733271146532),(389,122106193731489567527477280),(391,571992889958408224),(396,1139537163924217958),(397,1148524020670759074),(398,1139533865389334624),(402,140200551743650),(409,138555177050236),(410,69827377741871),(412,4686035980413802225696),(415,1044961014946766885),(417,8301998720048258031644),(419,80273342496835),(421,69825498636355),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,722988418703555085364703068164),(435,29139809837073),(439,71335183677961896652873934),(440,9298023790044271583285),(441,20771337627079958923166353430308986912),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(450,8560262142083846406279),(453,140203236270242),(455,1139536064413335652),(456,17281667831034415822194456043303616518),(457,1035945575865442438),(462,9408884439713578475682),(463,69826370871355),(464,5838807057),(465,869299194304897169),(466,70125999540869944216666244),(467,9335174024613210783912),(468,1139547059529613432),(469,68723436593188),(478,9150598488138068787264),(481,1013430327178821792),(482,15053020595190753755202),(484,923326993851793540),(485,292768064733552672),(486,9408879935006385561682),(487,932334193106534532),(489,8523849836),(490,986377388634980484),(491,4095636594410358423596),(492,119860593524899),(496,1144050652847808544),(498,140204444491991),(500,130857454641328),(502,68723033915421),(505,105007723020320),(507,572010484829118496),(509,69827377635407),(510,436900846203305999),(513,38387453479846891496267846),(515,968383332164452484),(516,3726625141846561857565),(517,70126184012817578937352326),(518,140204444524760),(519,9372008966515296960686),(520,574473397201542190603923783812),(525,8781663607213365256334),(528,53331481591825),(529,1513262806210969616),(530,9408956492909435781240),(533,8265096163674661756969),(535,9408911453064871403718),(537,779210707002597512),(549,13503588686185123004494),(555,73752555643291295095881863),(556,136904567431383),(560,563001636575420442),(566,544992186539229222),(570,544996034964398118),(571,17047404641),(572,4624919278749592553956276412530741),(576,574474001664461023261721116808),(577,8265145763751085457574),(578,5704687652),(580,999917878962077846),(583,123709488226454),(585,129757741850800),(595,105561505751093),(596,55531041890345),(597,2040021),(598,262468980437430407245248929824),(600,1121523314164293729),(603,46732801212438),(606,1148538315932745878),(623,604186074354943536044875022504),(625,138553499222172),(628,53332622712861),(636,572024229395554336),(639,2751627281),(640,68723503702052),(643,4612176966316739493941),(668,544992186538844167),(670,15436906723),(672,454899300049461268),(673,292763115253374996),(674,69827377619015),(675,1121523316177797284),(680,68725181653069),(684,1062977070777794724),(687,8560329672983143260247),(689,127558852305022),(690,9408961001457939103841),(693,515045322516465967765447049350),(695,9371990951015598104741),(696,134155922612429),(697,140204444541154),(698,70126147029208501911461908),(699,8412724220487594147893),(703,1148545463832068262),(704,16980385985),(707,574473397090852727759310225545),(712,1013427027972522024),(713,968378385436033159),(717,75264155693712196463362255),(718,138552828133500),(722,136905708314849),(728,5755942663877466685468),(729,972894630655205523),(730,9298203975272126652540),(731,68726724976693),(732,139103724535895),(733,127008694264004),(737,2039860),(738,1639378441399271468),(745,1148557008704020642),(746,9408979014204631015586),(747,1135037413527748780),(751,1648378493358686254),(752,1648386740299874350),(759,9408884439714182652111),(760,15503843504),(761,1144045712428351662),(773,1139534415010627612),(779,963856087936049173),(783,8043753302521682133125),(787,140202632118434),(790,138001461330070),(793,17047486627),(798,136905708314840),(805,9371959417022582866041),(806,77078208550965587410927713),(822,563017030409134125),(825,1044958823105216708),(830,1148523470914871417),(831,122407650382626227061620802),(832,1144045712428294318),(834,563005482785480745),(838,1040455223477846212),(840,8412363869289915523113),(844,262468980437430415491586138144),(852,140203706269886),(853,69827377684542),(855,4362567728),(856,68010121097625910757654649),(857,1769950938648330244),(858,1787965337157812228),(859,68723503702036),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,119687567288493311418531906),(864,35736074240020),(865,3252489),(866,864776896066879509),(867,1040450275138650308),(868,3318031),(870,207993875794555023565875363844),(871,3318037),(872,3318043),(874,3219749),(875,3252517),(876,262468980437398880948345708576),(878,129757741711536),(880,3252519),(882,9408839394919600980130),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(886,120897083408414749952999442),(887,1819512527466643500),(888,1842030525603495980),(889,262462633281675482617090310160),(891,69826370846779),(892,9187550532977523703905),(893,1103503968993730758),(894,6198664521646495924264),(895,14499618272979467206722),(896,14942340130748496445506),(897,32040297616812779986280454),(898,5111771402567281864138860839272596),(899,309512213641010254881340489760),(900,15089828501748629897236),(901,8449568166842706763911),(902,563003285440143392),(903,9371909807048072069152),(904,3252549),(905,3318085),(907,127557107581101),(909,3252551),(910,3318087),(912,136905574064343),(913,3318097),(914,14610298737421724516418),(915,80273342496875),(916,756685010740740136),(917,572025876515348512),(918,468396903785209861),(920,1026900988382969956),(921,1837513183423201296),(922,954843394345042004),(923,864771401797632064),(924,1134987379439861884),(926,1143994578694602878),(927,9002984002601855721605),(931,963850593599782998),(932,2576128488644199574254043720392736),(934,1035908187637710950),(935,1008886589873487968),(936,2150190462048247420007042351546386),(937,657604719426961424),(939,125908511531215),(940,734175260417646677),(941,119687567144357779625836585),(943,75566940564456010818404530),(949,32947139744644019507281964),(953,544994935452770340),(956,609134509375722245167246499990),(959,3837377668281373466665),(966,544994935452770372),(970,9408974512256620175567),(972,1148557008100040866),(973,68725181481013),(974,1035953266741813289),(976,68723839320093),(977,1134992872366907445),(978,631419546182559672542709416081),(979,64381498707634834069553192),(980,35738288988177),(984,8560316189677757006022),(986,144294180267732053650733324581469654499332),(987,631423777164660360175984369734),(988,463926291520200745),(990,118211795656837),(991,138553499181212),(992,1117016416941883512),(993,2150098844208105591415721020260358),(994,4464575992129231691817),(996,454892702778163205),(998,468430988847120391),(1000,563005482315620381),(1003,6308945990),(1010,8389091381),(1014,490947339595644932),(1015,7969930297429825200261),(1016,1117012568181407864),(1017,53332689936416),(1018,3911164660520807825428),(1019,631407757643117854173751951514),(1020,8389042205),(1021,563008234047840309),(1022,1581108),(1023,549493036447866899),(1025,1148541614467416226),(1026,1013428127349883027),(1028,1031448024222597253),(1035,20106662774525306881726283622152994822),(1040,1044962122311188646),(1042,20771337592410081520240227144918515758),(1044,1071984270032773325),(1046,102266460979345),(1048,69823350931488),(1050,69823350874141),(1052,1116972980930379896),(1054,3800484196078147936288),(1056,810733703222796349),(1062,53330676514864),(1070,6308945939),(1077,38388006747047917942849564),(1083,257511175171498902040569094152),(1088,123709488201863),(1093,1144041864137384101),(1096,563003284097843253),(1100,463924093772251215),(1101,69827377741886),(1102,51682885672982),(1103,68726255427661),(1104,139103321096220),(1105,1040450275608494213),(1106,46733271195701),(1107,9408812373322977894598),(1108,9076874549041592393878),(1109,140203706269907),(1110,51682885394454),(1111,5839167508),(1112,8302003219252322254980),(1113,8523849788),(1115,972894631594729605),(1116,140204444418261),(1117,58337681351883070110957725),(1118,1067469668241670228),(1119,134702322122872),(1120,495453140528439366),(1122,5704671252),(1123,977386680309416000),(1125,1121531562716569813),(1126,1139544861513105604),(1127,1040450275608510614),(1128,8523726935),(1129,22542136090629),(1130,1148557009576886460),(1132,8486529217774857560160),(1135,262470492037476332793191841836),(1136,1148557008570138820),(1137,9408965499556988289186),(1139,1139534413668286492),(1140,981902929958592674),(1141,105015239254048),(1142,1071984270166769830),(1144,495453140528439334),(1146,1139541563179573456),(1147,15503843494),(1148,46733808001044),(1149,136904768676053),(1151,8302007725051375820960),(1152,124809201172684),(1153,8523538497),(1155,454896551270359060),(1156,9076897086833690034323),(1157,8560262135479393320980),(1158,1044961022799683748),(1159,74357940935341589365407891),(1160,1044953875101622408),(1161,76473561164710336339083428),(1163,9335016377178527531072),(1164,139654687866920),(1166,6510329921),(1167,69825498636353),(1168,68725181521973),(1169,14905446628855839596585),(1170,69823350833184),(1171,572025876515127325),(1172,69827377504285),(1173,1148557009711120606),(1174,53331481894944),(1175,9408947493957323702462),(1176,1139514621721690274),(1177,122604070346817),(1178,130300517498940),(1179,32040223973969267557703684),(1180,8523358256),(1181,1035953269896061033),(1182,5839044627),(1183,10133700616),(1184,468429892288651341),(1185,15369609380),(1186,3837377660034230853670),(1187,1107976772160757789),(1189,98966516178965),(1190,69827377504309),(1191,14026547232),(1192,1148545463832027298),(1193,9002984003701568995476),(1194,130857454665901),(1196,382841706011574301),(1198,9298230997419579539660),(1200,562985691106377760),(1202,15905824890),(1203,9187541525778134745284),(1204,8255086612),(1205,123709488251087),(1206,136903559659584),(1207,46732801245204),(1208,8560271153680408969349),(1209,8523620384),(1211,119989097627480888594112530),(1212,10133700628),(1213,68727664648261),(1214,9999917124),(1215,68726725189652),(1216,563007134804615245),(1217,8389287996),(1218,68725181546556),(1219,3837377684773577949189),(1220,9194176532),(1221,1139537160501665897),(1222,139104194724045),(1223,382843355278901268),(1224,46732801359908),(1225,238718270792957957),(1226,139103322095700),(1228,105563586043937),(1229,69825297104947),(1230,314470321470415540720478142508),(1232,68723839246372),(1233,6510329885),(1234,77078356097894921062064160),(1235,14905541226988472623148),(1236,4362584112),(1237,5704925213),(1238,9408965511654300860597),(1239,14966071328),(1240,1126004373065261210),(1241,1148557009711120574),(1242,69827377405981),(1243,140203236532443),(1244,1071986469257216049),(1245,9224480056518695886995),(1246,1040437078246555688),(1247,1040449725718372514),(1248,164714279950016639465063052577125869699076),(1249,7084252354570109820981),(1250,454910295635566633),(1251,4612140928723359014953),(1252,68723839205405),(1253,963869286773473301),(1254,29139809861637),(1255,122604070322241),(1256,135255434215631),(1257,1098996520874180756),(1258,8265123246852460290144),(1259,631424986975536369779006291990),(1260,5839167517),(1262,72241914774010535626440844),(1263,1121523316177813639),(1264,1459212463857246217),(1266,1148557008368713909),(1267,118761685827731),(1268,1117010915222388856),(1270,563009334029361188),(1271,468430992672219143),(1272,32039670540121858879045636),(1273,1044958823105200264),(1274,959356339216719933),(1275,752161617890566242),(1276,468400752277233669),(1278,1013428677844263072),(1280,896273507364388902),(1281,1144032512986611838),(1282,140200551743609),(1283,139105000005820),(1284,8523538517),(1286,140204511650014),(1289,9408852906269715513494),(1290,127008962699430),(1291,9408852906269715611798),(1292,139103590449315),(1294,69827377684545),(1295,9408947493955041632418),(1296,1148541614467342493),(1297,1139516821281816738),(1299,69827377872958),(1300,9408947485158747242658),(1302,1148557009711014095),(1303,382843355748802580),(1304,2150190453584585897409895756611588),(1305,1148557008301646014),(1306,64079746868077093224218708),(1308,6510305312),(1309,1139533859148005463),(1310,2064491),(1311,123709488226324),(1312,69825498669088),(1313,1148557008100319422),(1314,5704515603),(1316,140203236368560),(1317,262472607768350135533854523408),(1318,140204712566957),(1319,307041168527758110209454997532),(1320,32038969482774016138862596),(1321,7969930302377627287687),(1322,1148536666665402575),(1323,1324083581899038729),(1324,981897982156210240),(1325,1144034165945630846),(1326,117111814070405),(1327,8523595835),(1328,1787975785739788320),(1331,16912310332),(1332,262462633392378466706752110620),(1333,3099395315890183536646),(1334,1040481),(1336,8389091357),(1337,118761685926023),(1338,69827176046639),(1339,696387),(1340,37480722203628425615786028),(1341,3689740663647176556573),(1342,46731995906053),(1343,32039854998555396720312336),(1345,1098981675319459988),(1346,269902968788186869195566759980),(1347,127008492937429),(1349,3099395315889445421062),(1350,1108007568553975958),(1351,1139509672241209431),(1352,468429893160902701),(1353,1139542110049312935),(1354,468430990793400358),(1355,1135025313731870844),(1356,8389009453),(1357,3557064723),(1358,563007134804648013),(1359,32040260844939413081341956),(1361,8389140539),(1362,3837386691975785865248),(1363,76471494859125663271723153),(1364,1148545463832150192),(1365,486445941273698372),(1366,2515276312909971341079932716826660),(1367,8523702366),(1368,69825297129531),(1370,12064648055249806393410),(1372,140203236540631),(1373,468430992873545735),(1374,1044943978355630216),(1375,571992890025566240),(1377,108312969494662),(1378,68723839295520),(1379,127008023158934),(1380,9371972902526926135401),(1381,292763115857453076),(1382,35737349513248),(1383,16712122581),(1384,22541934690321),(1386,69825498636320),(1387,8389353532),(1388,218257487486980),(1390,127558852821167),(1391,9076798001594171441302),(1392,7859209291242790887558),(1393,8560329700476840444040),(1394,1040450275608494216),(1395,1117012568382750840),(1396,136354073288824),(1397,136904701681880),(1399,1144052852139499615),(1400,140203236565190),(1401,1148522370530853014),(1402,3837377684225969987616),(1403,106115355779234),(1405,959366236432547868),(1406,1062977069368344687),(1410,70126110225840185393381574),(1411,76775497453693314849685697),(1412,122060287959175),(1413,69827377872990),(1414,85771571437601),(1415,1148555360443285679),(1417,125356473090088),(1418,562985690569449504),(1421,1736771),(1422,98531513050719486512644174),(1425,468430992672694351),(1426,53329870954518),(1428,1148538315999994054),(1429,1148553160413692102),(1431,563017030878896181),(1432,1035950524204638342),(1433,9187451443338951557268),(1434,1751958533525987372),(1435,122604070322238),(1436,1148544911525945506),(1437,15369609392),(1438,8523620381),(1439,123709488226464),(1440,6510272592),(1441,16980418723),(1443,53332153073729),(1444,8486511172590022500448),(1445,1121526065091354820),(1446,9076770979996407218326),(1447,130857722839121),(1448,1126035163149123747),(1450,129757943177392),(1451,68723839180832),(1454,5704802357),(1455,139102516789344),(1456,29139205857302),(1457,5704810525),(1458,140202632265903),(1459,1062977069368320165),(1460,544991084745760809),(1461,5839020054),(1462,140202833731774),(1463,69827377520690),(1464,70126147096801536703266948),(1465,1031443076219551892),(1466,8560329705424709935237),(1467,76473118393303624419164336),(1468,9076770979996205965462),(1469,7969952820925654245509),(1470,140204444647640),(1471,1044961022799421573),(1472,9002984002601856114836),(1474,436884902143926289),(1475,1076417492459208774),(1476,136905574113496),(1477,140202833830081),(1479,9076798002144061571207),(1480,53330676531248),(1482,1121530463204942039),(1485,35738289086493),(1486,140202833797280),(1488,1062977069368484009),(1489,1071986467646464175),(1490,1031443076219043987),(1491,140201759989950),(1492,1071984270166909094),(1494,756690505009790997),(1496,745559),(1499,53330676531260),(1500,1107983376009314367),(1502,1139536614303375508),(1503,1148539962314211392),(1504,968378385436033174),(1506,15089914069593136472110),(1507,139104933036245),(1508,468430992873914404),(1509,1777731),(1510,139099160354837),(1511,558512880086581315),(1512,2150190453584401461496005454520324),(1513,574473095302142208667154956464),(1516,72241878047170970334658756),(1517,968382232652865668),(1518,887308094182588581),(1519,549493036112388155),(1520,88859885128367218314510342),(1521,3557007382),(1523,1148539963723579554),(1524,2150185501824502583400235148558340),(1526,1000287590675154024491852832804),(1527,2576128491667288936085707345477676),(1528,8523620439),(1529,6510329936),(1530,103912372183072),(1531,562985691710226461),(1532,1148557009173708864),(1533,8523358268),(1534,127558852821127),(1535,73753035317191153525170298),(1536,140203236565207),(1537,1148557009576632508),(1538,5839167556),(1539,1139538264174731440),(1540,5839003656),(1541,125908511531156),(1542,140204712976574),(1543,572025879535558743),(1544,139653010940110),(1545,15905841277),(1546,1148557009710727343),(1547,15369674915),(1548,572010483352510493),(1549,9335183032362355490978),(1550,8412679160296561352741),(1551,122105418783588687242666013),(1552,1071984268623061157),(1553,19948751844240868136501252),(1554,32038674249289998237229062),(1555,1008926177124515936),(1557,122060287959187),(1558,1139538264443191472),(1559,454892702778335252),(1561,116558701961237),(1562,5839003668),(1563,1783494176277905440),(1564,2150175607069896720337864199553028),(1565,68725181423645),(1566,9408965508355497230498),(1567,8523538514),(1568,4464575992131244785671),(1569,454910295165706260),(1570,562985691106279444),(1571,1099008066820260036),(1572,140203236565158),(1573,69826371108911),(1574,1342316552),(1576,6510215185),(1577,2751643665),(1578,46732801130504),(1579,8523620432),(1582,981897982156013608),(1583,119688342114800850189107244),(1584,9408641212894684561472),(1586,572025878662881333),(1587,46733808074805),(1588,454896551270432809),(1589,1148545463832289456),(1590,554003234286264358),(1591,468430992672546863),(1593,46733606690845),(1594,1135006070466060309),(1595,47831507435527),(1596,1139536065150615580),(1597,9371981909726180876393),(1599,139103590449316),(1600,1783483730917580844),(1601,1148538315932352583),(1602,1013423178742210624),(1603,906210194384828244073138995238),(1606,292758717542432797),(1607,8560320643240007573557),(1608,12886081569),(1609,1842008535035191302),(1610,140204712902849),(1611,9408979013656820613184),(1612,149741855825782718108185127149784916967428),(1613,238715522013962260),(1614,140204511649982),(1616,13429792690594187280428),(1617,140204511576257),(1619,123151745286196),(1620,9076694405056497369223),(1621,794704),(1622,1099008066954502340),(1623,1116978477548609557),(1625,69827377356839),(1626,68726724984883),(1627,1135026966690889852),(1629,1117015860944035927),(1630,8486529200182671515712),(1631,1946337300),(1632,1116971880478482441),(1637,68726725025845),(1639,67623992074276),(1640,14905446628856040955950),(1641,6198808639032118452264),(1642,1008905279020638229),(1643,562985691710447648),(1644,129757473013929),(1645,9408979019704268750876),(1646,17593662578695),(1647,9194627137),(1649,5838905373),(1651,136905574121688),(1653,47834460594229),(1654,8560262142083107987621),(1656,77078245480481431196590214),(1658,1139523968308584512),(1660,1148547661311639727),(1661,981897982155915292),(1662,123156644495412),(1665,16980582625),(1666,106115691282594),(1669,1842018981268070406),(1670,270245116848013317),(1671,722987208043732520057752944644),(1672,7121298999747663904928),(1674,1144000075715485717),(1679,1117016416471720056),(1680,1062963875161702575),(1681,1148557009912398040),(1683,123708883837075),(1684,9408956501705730130040),(1685,139104932913377),(1686,9408956494009484279928),(1688,3136216737647807332357),(1689,1112516666678870180),(1693,140204444541144),(1694,722987208486467894123423760388),(1695,1139547060267761784),(1696,262463237818372264576912957446),(1697,307041168638452088749129244700),(1698,2150185501824687082370019671310342),(1699,1148557009710866622),(1700,136902083084340),(1701,53329065590801),(1702,53332153114677),(1703,53329065574417),(1704,136905574113505),(1705,103907405889556),(1706,2150098844208105591414070947512326),(1707,1071984270166769855),(1708,9408979015856448610466),(1709,1148557009107083426),(1710,35736879530001),(1711,47831507533831),(1712,562979093835259945),(1713,1139527817538895912),(1714,1139503075238346792),(1715,1139536612759666850),(1716,8412724196295184293984),(1717,127557241798831),(1718,8560226112736332939399),(1719,10804690952),(1721,262463238002875734110222065670),(1722,972891882010476553),(1723,139103590686896),(1725,140204712779969),(1726,136904230830144),(1727,122105418783588687511167017),(1728,1107989973079081011),(1729,4464598510126361813012),(1732,1139547059462455416),(1733,127008962683044),(1734,1116998268757925908),(1735,1044953874766004359),(1736,139102516789276),(1737,32989308690452),(1739,292763115857379348),(1740,1008911878170869847),(1742,123159530102868),(1743,51683154124822),(1745,3984965149814423986217),(1746,123156644495424),(1749,9372022469615852839038),(1753,1139533865322020892),(1755,65894242622850078675615876),(1756,122601385541654),(1757,4685968447862754230310),(1758,1459226208289464324),(1759,9408911461860494532770),(1762,20605184127606240271214904322329788444),(1763,139103723774005),(1764,1148541614467727558),(1767,896276805966422114),(1769,139102583545977),(1770,12953346168),(1771,1108009217821393103),(1772,117660697165910),(1773,1044958823038181538),(1775,9076811512392649973780),(1776,9335065931073784709160),(1778,9335034403677772824780),(1783,3911164653923268296724),(1785,3911092592480805453844),(1787,118207835963539),(1789,7896071221203576725568),(1791,76774611528019490816663605),(1793,127558852304982),(1796,123708883886237),(1797,1148548761964437702),(1798,1148554809748267224),(1799,1148557007630540963),(1800,15503482966),(1801,1148540514956050595),(1802,140204712960188),(1804,2150170653798176453410861072367660),(1805,5704417299),(1806,68725181480980),(1809,123709354000547),(1810,21441953300487),(1811,1824004582758588422),(1814,68723033800733),(1815,8523620417),(1822,6510329873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e4303894f184d 0x2bdc68885cf041a 0x19e433b8c1b13a2 0x165c32e80af0c52) (w 0xb643fe800f02a6 0x15421d808c815f 0x18c411c86050526 0x2b742f381b90be2)) (q (w 0x360a02ac5970cba 0x9d43ed88571396 0x219c29b8da2811b 0x84453687dd10ca) (w 0x48e3fe800f1276 0x9f424283e304c9 0x30462088d31936 0x1e4c29b81850f8a))) (q (q (w 0x29b43f5887d110e 0x2d7c21541258146 0x17b409287dd10ca 0x2a3c09185bd0c06) (w 0x9d4007843b0746 0x15409c821b0ffa 0x15616c829b049a 0x29b43f5869110a5)) (q (w 0x1540b484db0aee 0x7d468887fd001e 0x359c16c829b015e 0x42c0218d5480ab) (w 0x1e1c0a880c116c2 0x20ac43a88650fbe 0xf8c3e68a8a815f 0x324060854d0f12)))) (q (q (q (w 0x1dfc13f861104c6 0x2fa2091c18518d2 0x5440608c41130e 0x1f543f087770a6e) (w 0x1f72092c1230fc6 0x24ec05781250246 0x288c10d82f7057e 0x16f41c3808c815f)) (q (w 0x6e42dc85ff11da 0x9d405785970bce 0x236511824d05ee 0x232057c2b110ad) (w 0x2363fe8055001e 0x32c0e782270571 0xd9c3c141238222 0x48e09187db0ec6))) (q (q (w 0x22e13a808b04fd 0x4c63f84c502fa 0x164c07a835706da 0x18c421d82930246) (w 0x137c11986070c46 0x18fc2e38b3b1ad6 0x1ff413a808d0b42 0xbdc17a82bf05b2)) (q (w 0xa6c02a8a23049a 0x278202ac00f0c66 0x2363b98bc907c6 0xc2a07ac2c11149) (w 0x48e35d830f19a2 0x2bac2da849d0b39 0x319404c41258b1e 0x1f42b981538aae))))) (q (q (q (q (w 0x18e42c7853b0156 0x6e6487801c82d3 0x7e40dc836d06a1 0x193c0b485cb0b92) (w 0x1be42f28add0c72 0x1f4490858f0a76 0xfcc14941698156 0x5a40dd89df00b2)) (q (w 0x1f40ad82d10c9e 0x19a459741698156 0x151c2de80990373 0x14ec2b981691696) (w 0x5a6055807d1242 0x9bc0fc85cb02a5 0x14ec56e857302d2 0x1f449086390b1e))) (q (q (w 0x305c3d541538156 0x2ac03e892102a6 0xa7c1d34125824a 0x2032092c0ab024a) (w 0xa3c2464153981e 0x28541c3845302d3 0x29640a9864f093a 0xa7c1d385711036)) (q (w 0x15cc14e85e5103a 0x1be42ec80ab0c72 0x496092858f0a76 0x2cba0a9c2d10609) (w 0xccc43741bb8c1a 0x7d605583a6839f 0x203c42a8a1d10e1 0x15cc14e84a1092e)))) (q (q (q (w 0x8360fa81cf0a76 0x1f440781b910e1 0xb440dd82788373 0x2032113c07d0423) (w 0x89c405881d1412 0x16f40be81b90936 0xa740558b4b0a8e 0x7d40e7853b0ae6)) (q (w 0x287442941b9841a 0x27643bd42279086 0x28ba119c80b101a 0x203c42282d119aa) (w 0x8340dc8359094a 0x73c14e80ab00fa 0x49431c8b8903ea 0x287443e4125853e))) (q (q (w 0x6144f641b990ae 0x83616a86f083eb 0x1e0a0ddc1bb04f5 0x2ff211cc7810196) (w 0x355c326424d8c5e 0xac6017807c84cb 0x3240908c45039d 0x23ec42242d9830a)) (q (w 0x494432859505b2 0x32c0a982e085b3 0xb6442a884502a7 0x2b3c0928865030a) (w 0x1f7216ccd7d0c9e 0xb662e182d9053e 0xbd626984c30025 0xc1630d85731231)))))) (q (q (q (q (q (w 0x32414e8c451039 0xccc43e8853030a 0x186c31b83050ae6 0x1f432788cb024a) (w 0xc2e6a885950532 0x2104113894b0d6d 0x1f434b8d270466 0x16414e829901f2)) (q (w 0x15ec19985e5070e 0x232c30d86371042 0xa3c2ca830b0c9e 0x89a07cc2d91aa2) (w 0x3072113c07d0192 0xb44113827f143a 0x32143bd422780fa 0x202c3e989c505ba))) (q (q (w 0x10dc2cd807d044e 0x49432785951196 0x129469d8d2b0666 0x89c0dc8810844f) (w 0x34ec6958333024a 0x271c40e41b9894a 0x6e4182887d10a6 0x12946a883331a76)) (q (w 0x193c46581251a56 0x165416c829900fa 0x233a0dcc29f053a 0x6e45ca849b0c3a) (w 0x3e62ca82d901f2 0x248406488af1019 0x210a113c29d0373 0x16741138853181e)))) (q (q (q (w 0x18dc31d829900fa 0x186c37c85d90ae6 0x5a2113c59501f2 0x5a607c864f0962) (w 0x198c0b483870af9 0x165430d861d0c9e 0x56c3fa4169844e 0x210c4b680c9044f)) (q (w 0x16742dc80a310ae 0x4943278acf093a 0x2e2414c807d01f2 0x2b3c421412582d2) (w 0x494327896d1242 0x2e2424e829900fa 0x11cc0dc423382d2 0x9941bb847e85b3))) (q (q (w 0x3c427b85950bc6 0x214a132c0f90466 0x193c4908265159e 0x996092829900fa) (w 0x99440e839d0ac9 0x2e2407c85950ac6 0x231a132c169053a 0x8cc1328c6505b2)) (q (w 0x5a45c4829d024a 0x3e4330829900fa 0x17941c688ec81f3 0x5a620083d6824b) (w 0x28d2119c9210561 0x233a132c78101b2 0x2b5c12842998606 0xb662768d9e84a3))))) (q (q (q (q (w 0x117a182c4db0f05 0x36da185cc850d8a 0x334c3f443338026 0x1e0a1c6c7d306cf) (w 0x1f7a1cec80d05ae 0x2032017c865005e 0xcca1d3c80b0196 0x127442143338032)) (q (w 0x248442143f38946 0x7ac2eb8b548803 0x2c144ae8681045a 0x18dc332442b886e) (w 0xd94676894288a7 0x105449544978862 0x126e32b8519114e 0x3172250c4eb1345))) (q (q (w 0x12c626e84c90122 0x180c26fc66712c9 0x1fec03e44e78d46 0x317214ac7e3052a) (w 0x125426c84c714aa 0xa543ec8547889a 0x145c26e8c5c852b 0xa543f48d7b192a)) (q (w 0x15962508c94852b 0x15943f487f90ff9 0x1f6a14ac2950eee 0x11c214ac29503c6) (w 0x1faa238c6190c56 0x2fc3774295852a 0x15ce07d87d88acb 0x1f9c14a800f0fb9)))) (q (q (q (w 0x3c3f34295853a 0x24b46f94577853a 0x1f8c3bb8bad16c6 0x15dc53687dc8afb) (w 0x118446f4577852a 0x81c18a812707f6 0x1a2c293852303fe 0x297c33483d31136)) (q (w 0x165c5d4412789fa 0xce619c89a683ff 0x1e9a230cad70e0d 0x15cc3f340db81b6) (w 0x23022b9c4a5093e 0xddc1cc839515fa 0xe662cb8c6a872b 0x1a9206ec0dd00f9))) (q (q (w 0x1f4a2c7c5eb1746 0x1f6414e85959242 0x1fa43288acf0b86 0x16d64c189aa8b37) (w 0x1ada2dcc85d0ea1 0xaec3e945d785a2 0x9b6136807c8bcf 0x179a2f6c4a31171)) (q (w 0x166e2cd87db053a 0x179e44681111095 0x17e60a780c11b2d 0xcf459781fd199d) (w 0x29620cbc2cd032e 0x7f667d8cb705ae 0x1f2141c28303b9 0xa1403e42f985f2))))))) (q (q (q (q (q (q (w 0x38613a80e0850b 0x1f206cc0d900f9 0x35c03e40d381a6 0x37e06f807c81af) (w 0x1f230ec64300f9 0x191c03e46338c92 0xa5e14b807c8c87 0x1f2134c26900f9)) (q (w 0x66403e426b84d6 0x6760ce807c8333 0xa920cfc19f00f9 0x9d40d042a584ea) (w 0x69e13a81a68343 0x1f2180c2750601 0xbec03e42fd85fa 0x191e45f807c85f7))) (q (q (w 0x1f2324c93100f9 0x293403e464d8f32 0x198e541807c8c9f 0x1f2332c8b700f9) (w 0x2bec03e46779526 0x1a46589807c8cf3 0x1f2362c27516e1 0x9d45ee46f98f7a)) (q (w 0x1d46570807c8e0f 0x3352072c27501c9 0x9d44a5476784ea 0x1dd65bf807c8ee7) (w 0x1f22e9c5d300f9 0xa8403e41d583aa 0x1e664d6807c8543 0x1f22d9c5b300f9)))) (q (q (q (w 0x2ac03e47a793ca 0x1eb613a8c748157 0x115a058c0b100f9 0x9d400a445784ea) (w 0x161e13a8586802b 0x1042132c26500f9 0xbc03e427584ea 0x1f6141807c805f)) (q (w 0xa0e1ae88f90f91 0x9e0138025131d 0x104642780f91091 0x1eee0678d3104fd) (w 0x33e23dec0c3197d 0x259a1a0c2e70682 0x167c50385c70c52 0x200606289928f93))) (q (q (w 0x20862bd83e91201 0x104620880cb10b1 0x237a420c2bf0509 0x126457148a59302) (w 0x22d659f8d1e914f 0x83245bc65715bd 0xe0437d420d858a 0x113424a873f14ba)) (q (w 0x22fe2578ae69173 0x230e226849514a9 0x2012464c2dd0d6d 0x233e26588058036) (w 0x7f246bc44d12d5 0x296c334868b1162 0x4c65b83531b92 0x233c46b80191c46))))) (q (q (q (q (w 0x133425f84cb099e 0x2e1c45541fd889a 0x144c5098a1706ee 0x145c35148ab8932) (w 0xb82458c6570cf6 0x2ac15842e18196 0x132c25f8a58919f 0xa64126873691af)) (q (w 0x165c24c88a313ce 0x296421a879f070e 0x47a126c5110a1a 0xd6430f411f8a42) (w 0x228e4fe8d3e8a43 0x236e1b285c9188d 0x1714168838b1019 0x894111869b10c6))) (q (q (w 0x1af442c87030e82 0x2514016804517a2 0x208c3d7885b03a2 0x2a4413082630c1a) (w 0x18442a783e304fe 0x360c2c58185185e 0x84c0d042258fb6 0x34cc4b38b330072)) (q (w 0x2182306c6230c4a 0xc1616882cf060a 0x15623a0c06103a1 0x25c22d3c5a70332) (w 0x82c2ff48dd8b42 0x323c4c2420b9366 0x385442b48e585a2 0x23be09e878291db)))) (q (q (q (w 0x23ce275841d17e5 0x210c59d84c70091 0x23e66a786170192 0x23f643087f90f05) (w 0x23f2482ce150746 0x243e3d78a2305ce 0x243c47c89050ec5 0x1f6c2c4847891f3)) (q (w 0x42c0e2822488f3 0x23c423c83a30c2e 0xd1409c88f910ae 0x21643fe8589121e) (w 0xc7c2ec85e90bc6 0x4e429342258fb6 0xc7c3fe890f068a 0xc7c11286a909d6))) (q (q (w 0x1fdc25d851a844b 0x1ff431385e9121e 0x2bdc12a8a1f04de 0x215432c87af044a) (w 0x9be71e8762844b 0x23cc15f89350681 0x1e0c18f87af0746 0x215413784eb1346)) (q (w 0x1a943338b6509d6 0xc7c00782250bd6 0x17ac5fc88610cb2 0x2034007822503d6) (w 0x20346ec880d0536 0x9be182880c844b 0x1ddc29384f304a1 0x9463ed87dd071a)))))) (q (q (q (q (q (w 0x224a1a0c3e709c9 0x2c3429544799192 0x24042e3836e8a37 0x31443aa436f89ca) (w 0x1fde0a6876e8f5f 0x23263c2814d0ec9 0x1ebc02e87f90fed 0x109c1b784c51192)) (q (w 0x10741f384370876 0xda41da83af00ba 0x19743af47af8b42 0x113c2598b73015a) (w 0xe4c6c5857109ca 0x191423981110f7e 0x1d52056c51f0f5e 0x242c09c81590f4a))) (q (q (w 0x1dec15f8a6d0f26 0x36443c885750d6e 0x1d5c2d08369182e 0xdba259cc0b016a) (w 0x168426b875f898a 0x54448547578eae 0x302c05a84b30f4b 0x1e0a259c5a106d2)) (q (w 0x2b425986170f4a 0xc72056c5a106d2 0x5f471644b3899a 0x1efc1c98d8b0f4b) (w 0x12cc3d7886f0f0a 0x324408547bf815a 0x76420a86048fef 0x84c07081a1003a)))) (q (q (q (w 0x34cc2aa8b730066 0xda432286230c4a 0x132c25f84370b42 0xc403a462582e6) (w 0x14cc2c3816516e6 0x16841b48b31036a 0xd4a0dac173086e 0x362c4e88033003a)) (q (w 0x1fda479cc170a76 0x18123fbc05d00e6 0x1fdc03a8533012e 0x305c1a98ba5016a) (w 0x168421b8bd91662 0x189447981b506d2 0x1efc0b984bf0996 0x161c5b940978f5e))) (q (q (w 0x6d61b480710062 0x16843df8173012e 0x161e0ec81a0812f 0x12bc27287a51285) (w 0x6d41a98c2b0c4b 0x1d5c43785a1182e 0x25c0fe87af0f0a 0x7bc43847a5815a)) (q (w 0x15642de85f71162 0x12bc61583d50072 0x1e143d283b90682 0x302c0fe875710de) (w 0xda460b80ad012e 0x26d444a40978b42 0x23ec45888930f1e 0x23741dc85590bee))))) (q (q (q (q (w 0x16841b480310072 0x30ac1a940ad9816 0x1892056cc17015a 0x6820f7c1fd0eae) (w 0x16845be856f092e 0x7bc3c744979286 0xee401984971126 0x12bc27283411286)) (q (w 0x7f41c38757015a 0x1ebc2d083690c8a 0x15c41c940ad812e 0x38b43c741ef878e) (w 0xf1e04b889302fa 0x102c61085870c01 0x371c5748039082a 0x13145de85c71b12))) (q (q (w 0x1ebc2d08369078e 0x2b6056809710be 0x2b463f87f91125 0x25e04b83690f1e) (w 0xda414f860d159d 0x139204bc0970b42 0x18bc03688db02e6 0x115c5b98bbd04ea)) (q (w 0x191404b800d002a 0x1c2a00ac5a106d2 0xccc3628355084e 0x16841b48c1708a2) (w 0x642138384812f 0x10ec0ed8074815b 0xd5c1da83af121a 0x25c5b980d506a6)))) (q (q (q (w 0x136426380ad182e 0x1d61b485a1002a 0x131c03a81b511b9 0x562d08369002a) (w 0xccc0568775079d 0x13645b984c70c5e 0x16cc2d08c1701ba 0xdba03ac369002a)) (q (w 0xf241e783af086e 0x16cc2d08c1706a6 0x25e03a8369002a 0x2b605684311b1d) (w 0x3763ba862f0cc9 0x3741b480ad012d 0x1f7204bc5a1002a 0x146c3c2876515a2))) (q (q (w 0x2d425f8075083a 0xf546c7843b16e6 0x16cc60b85a101ba 0x25c2278369002a) (w 0x169c2fd807c815b 0x363c029805b015a 0x16cc60b80dd07aa 0x5404b844f16e6)) (q (w 0x1d92029c3690b42 0x42c03ec141161a 0x1d402983b500ba 0x113c5b980b5097e) (w 0x25c1ea8d8f0876 0x542d98c1701ba 0x32aa00ac3690b42 0x78c1124053883a)))))))) (q (q (q (q (q (q (q (w 0x25e19286a480eb 0x1e12056c4db0ebd 0x5ce06080dd898e 0x6d60b985751b49) (w 0x21bc61385a106d2 0x10c42138053063a 0xa5c00a849f092a 0x1d9427f87dc83b7)) (q (w 0x3740538ca684eb 0x21bc21d8765184e 0x14c3ee8495063a 0x5424f8431084e) (w 0x29c0b98c4c814f 0x1d9461387dd00ce 0x10c421380530876 0x14e0ed8015093e))) (q (q (w 0xc7443785a10369 0x5424f8369092a 0x11a4420868e814f 0x125418e886f0c8a) (w 0x169c2de8015093e 0x664486863106d2 0x33f2053c5a1014e 0x35b20dac015093e)) (q (w 0x30f20edc3cf00da 0xcce2f483b30826 0x332c40782590c09 0x16f41e988710bd2) (w 0xda44a18559184e 0xc7443780530b42 0x127c0da80a7092a 0x96459d40a7802a)))) (q (q (q (w 0x5f44d08da486df 0xc7443781b5014e 0x29e00a849f092a 0x104c1e98bbf10e1) (w 0x172c0d080330766 0x16841b48c170b7a 0x29c0be89a100a6 0x127c24a831d10de)) (q (w 0x10542fe41b5802a 0x16841b480330766 0x17a44688870870b 0xe140d08c210bb2) (w 0x29c02985a1036a 0x5424f849510aa 0x13647168784836b 0x127c24a831d10de))) (q (q (w 0x38b406e4385802a 0x309c24a831d10de 0x5424f817d070a 0x13ac17240dd836a) (w 0x3c461f88ad10e2 0x268413e880f0c26 0x172c6998855182e 0x3742d083690ab2)) (q (w 0x5cc24a831d10de 0x33c20dac015093e 0x97404e83b300ae 0x41c407813900ba) (w 0x21540788c35020a 0x317c2b4405784ea 0x16dc3ff8a310d6a 0x60c02b88710cd2))))) (q (q (q (q (w 0x5cc63b81b502fe 0x34cc434882700a6 0x243429a86291692 0x16841b485590b7a) (w 0x3746c5886710aa 0xc7443780a70fba 0x15e00a849f092a 0x16841b48c130ab1)) (q (w 0x127c24a831d10de 0x25a0b9c0dd002a 0x309c0b988710bd2 0x156431485cb00ae) (w 0x3746998943121a 0x127c2d08369182e 0x337c42a4057802a 0x37600a849f092a))) (q (q (w 0x2ffa02cc0591951 0x17a43db86ad0c52 0xddc02c83931662 0x2d2440780dd0766) (w 0x1ff4134832510ce 0xda43228c170156 0xc7443780530b42 0x5424f80a7092a)) (q (w 0x6742ac405980ae 0x196402c40a78b96 0xda42d08057014e 0x21543fe8d9880b3) (w 0x1644388057092a 0x9ba02bc015093e 0x105c05640599742 0x171c26b88e10bfa)))) (q (q (q (w 0x5424f85a106d2 0x376311892e815b 0x2f9c47183011361 0x19ec26384af096a) (w 0x125423b4173864a 0x1d40dac057002a 0xca402b8015092a 0x16430b827e84eb)) (q (w 0x31fc08884db02fa 0x12542d083690b8e 0xeca02cc053002a 0x17f40ec824b0d02) (w 0x17c61c41d98c0e 0x8c29383f914fe 0xb6454d852b0212 0xf6c26c88fd1332))) (q (q (w 0x180407485e91202 0xc940b981d703a6 0x15640be8a3d03b2 0x191460b8555195a) (w 0x65402984950b42 0x15c02c8bcb06d2 0x21820e9c01504ea 0x199c34381d983c6)) (q (w 0x32dc4d08a588603 0x131c3d1877a870b 0x9f406081db070a 0x26ec31a825f04f2) (w 0xc042a98645182e 0x17240cd846502fa 0x16413a81d30b7a 0x5424a805300ae)))))) (q (q (q (q (q (w 0x206a0edc3690b42 0x2641e98861123e 0x125422d81db0cb2 0x9d402b8059002a) (w 0x149a0edc1d30b7a 0x1cc61e84eb1922 0x5cc48083330bd2 0x243424a84770c52)) (q (w 0x1640e985c903b6 0xda460b819504ea 0x15c02980150b42 0x332c03a828880b3) (w 0x16f424a81d907a6 0x16841b48c7f0ab2 0x26203ac01500ae 0x15c22d807514da))) (q (q (w 0x104c5f382a48133 0x7bc04c81730026 0x68400680330766 0x16841b48645182e) (w 0x542518053092a 0x2d9a006c05900ea 0x14c2d0800d0b96 0x185c2a1400d80ea)) (q (w 0x136c02a89170f06 0x116c0068111015a 0x5f40298015092a 0x17644dc400d80ea) (w 0x6b438d8c368067 0x3742ec8569163a 0x137c3cc40598a6a 0xfe427580590aaa)))) (q (q (q (w 0x16240ad852b0a4e 0x1f6c112886110b2 0x29c19281e30156 0x14c0568297182e) (w 0x15c232800d036a 0xda42d08015092a 0xaec463400d8c8a 0x21b422d87fd00a7)) (q (w 0x1254251885f093e 0x217a02bc015001a 0x2b5444a405989ee 0x109c3c780ad02a2) (w 0x127c4368d8909b6 0x1254251800d10be 0x16f46654075802a 0x1a942578d288133))) (q (q (w 0x2252053c31b05ca 0x206405380ad97e2 0x156431485cb0132 0x305c6998943121a) (w 0x127c43685a106d2 0x1d4449849510be 0x15c00a84a3001a 0x18a445f8ca28133)) (q (w 0x8242aa86070492 0x2b41b486450b96 0x21b424a885f0132 0x54251800d093e) (w 0x330408540998b42 0xdbc59d87e704ba 0x1e3c27281510182 0x26bc35440a790da))))) (q (q (q (q (w 0x13640a287f10bd2 0x26418d8173014e 0x127c4368c17015a 0x1d402b849510be) (w 0x14c00a84a3001a 0x217c24f886d08b6 0x5424a84a3001a 0x14e16881ba802b)) (q (w 0x15e3848d5f1925 0x1d60e18bd104f9 0x5543ea82510fd1 0x2663ee87d30eee) (w 0xcda053c2e10df9 0x15dc3e940ad8672 0x240c5b687ea82e7 0x15dc3e987a1060e))) (q (q (w 0x1ddc0fe87db014e 0x1f72053c591099e 0x6d6053819583c6 0x1f4a0ddc19d0509) (w 0x27043ef41d3958a 0x1ca40118b730142 0x2e3c3f080e901b6 0x1f8c54388b9151a)) (q (w 0x1f6c24a844d0faa 0x65c0e989af036a 0x1fe43bb815b067a 0xa5432b87d305a2) (w 0x1f6c05387dd0fd6 0x25340b940db836a 0x13f452f40db81b6 0x36e06d87fc83a7)))) (q (q (q (w 0x1f6c71785470fd5 0x1f4c05387dd036a 0xfe427441d981b6 0x1a2c335852b0176) (w 0x56c0ec8777071a 0x1f743ea80db0fa6 0x358a05dc683014e 0x1fa40da87db0122)) (q (w 0x38bc3ee40bb8176 0x1fac2bb87d3014e 0x194c5e340a78176 0x36e05387e70177) (w 0x1f7432985a91195 0x29c3f380db0b36 0x1360268c24814f 0x169206dc2c11b25))) (q (q (w 0x2eb470e41b58ca6 0x1fa405387d9071a 0x76e47280aa83b3 0x155c1ac817d131d) (w 0xcda0f7c0c90aaa 0x3340f242098796 0x97e462895884a3 0x9d6281850b0789)) (q (w 0x87653a821d18d9 0xce19d80330d35 0x29c3ec87f30af9 0x42402f8a7e8513) (w 0x37cc0638d0b15b2 0xdca02fc3c50e4a 0x67c14242958296 0x13c427d82948603))))))) (q (q (q (q (q (q (w 0xf740638936852b 0x166a18dc45d08be 0x97c3bb43338242 0x75405387d9175a) (w 0x138c71787eb0f2e 0x118219cc0a70a3e 0x1fa21b4c3f905a2 0x1f541b4836f8962)) (q (w 0xce40a5852b0a4e 0x75219cce2f0fd6 0x17a1b4c0a70f2e 0x1f643ea87e309e2) (w 0xa1202fc3f9014e 0x1c3402f437392fa 0x14ac19c83690fd2 0x38bc3f5814b0a4e))) (q (q (w 0x1f6a02fc0a70fb2 0x17e0b9805f0576 0x1f6407d81b50fcd 0xce602f87dd014e) (w 0xe3417a84d30749 0x15dc21b88b31bb6 0x17c3ee87970b42 0xda634183390fb6)) (q (w 0x317424780e90f79 0x135426884c10eee 0x29c3ec83690fd2 0x17c3ee83390fb6) (w 0x16f45d6897e86d3 0x16846ed855905ea 0x30ac394836d033e 0x144c0ea87e91612)))) (q (q (q (w 0x1f643cb83690fd6 0xce43ed8499014e 0x16d217ac05f0fba 0x29c3ec877706ce) (w 0x123c62e43678d06 0x1fa407484d10982 0x15dc3e983670d82 0x29c3ec8777175a)) (q (w 0x17c3ee83390fb6 0x1fa42bb85948673 0x1f7405387d909aa 0x17e19c82f500be) (w 0xb4466585071309 0xce62f08b1c85eb 0x14ac4a08b231495 0x1f643ea87e31276))) (q (q (w 0x1f7c3f08537014e 0x108414a436780be 0xa443f083671276 0x56c02f852709d6) (w 0xccc3f38e2f0fd6 0x1f8c3ea85770fa6 0x1f4c71787eb06de 0xd9e6b283338aee)) (q (w 0xcdc34e820d04e9 0x24945138221113e 0x9d618881430cd2 0x17c3ef87d50fc6) (w 0x15dc3e980a70fb2 0xd9e3f583670fd2 0xda647485e9085d 0xd9c26984c318ba))))) (q (q (q (q (w 0x1e5c19987dd0932 0xd9e05a82848667 0x10aa141c0cf0505 0x317407c85a90f2a) (w 0x130c269805f014e 0x3ec3f382b90ae6 0xccc3ed80a70fb2 0x17e19987db032a)) (q (w 0x29c3ec80cd0b85 0x1f9c22f805f0eee 0x11cc194809901f6 0x29c3ec84410196) (w 0x378204cc17300be 0x3a424781d90982 0x1f645d6814f020a 0x1f6c02f8777014e))) (q (q (w 0x2662bb87d30132 0x1ddc0aa828909d1 0x5cc04c87dd00be 0x2662688a5a80bf) (w 0x121a053c4c1167e 0x1a54310862b0a5e 0x656007885e82e7 0x38c0bc81750509)) (q (w 0x6c0088017079e 0x48e4e6812281c7 0xfec2ed85050805 0xc6018895283b3) (w 0x3082144c29700bd 0x218a15cc5970876 0x244a065c8530196 0x210a199c5c70b3e)))) (q (q (q (w 0x37ba182c0c9060a 0x216c264804907ea 0x339c1f9830509ba 0xb3c3c186370b52) (w 0xc16681885502b6 0xccc3e4888b0e0d 0xcce31b80f91c2a 0xafc199830510ad)) (q (w 0x42a182c1bf0b52 0xc1413f433380ca 0x339c06483f286df 0xdbc1c2c6370b52) (w 0x119c0f2884286df 0x5f460e85c70ab2 0x339c182838506de 0x170c2d481bf0c6e))) (q (q (w 0xdbe14f805e860b 0x23ba182c96d060a 0x8ec492438589aa 0x1604418880c871b) (w 0xe1415f810d10c6 0x1a6a1c2c581101a 0xe341dac6030bb2 0x1e0c214813d0622)) (q (w 0x281c26a82e90cce 0x4342e38863070a 0x24e2086c581101a 0x1604406813d8476) (w 0x18142f28318870b 0x17c21c6c5830b0a 0xabc5ef43c7870a 0x24e462089c113e2)))))) (q (q (q (q (q (w 0x216c0a18a4517f6 0x17c0c085371046 0x1e341ae835b0b56 0xe341fa85bd0a9a) (w 0x16044068429070a 0x217c1e383190a6e 0x6060868857060a 0x17c38e89231271)) (q (w 0x17643388cd9163a 0x216c0c08603076a 0xe141c6831107ea 0x14dc2c0880d0852) (w 0xc1442f83c70632 0x2ad20c0c10d10ae 0x1e343378b1d06b6 0x181c2ec85bd0d36))) (q (q (w 0xc6429b81810c0a 0xc441c2838d078e 0x1604406882310b6 0x43442b830510be) (w 0x2afa0c0c42907ea 0xf14056820d14ea 0x5742108a410e02 0x89443140ad8cd2)) (q (w 0x83612c805e82bb 0xaf20ccc19900bd 0x162c005426b84d6 0x2112157c7310e6a) (w 0x162400542bd89ee 0xe161f3860286bb 0x14642f786291419 0xb2e28c82ca871b)))) (q (q (q (w 0x22c416580e7184d 0x309a073c7b30bc6 0x2ce41f48aa9174e 0xc7c352867b0f66) (w 0xb2e2cb85e30caa 0xf1635288eb07d1 0x2a421e3c2a90ded 0x350c171827d0c22)) (q (w 0xf762e68c268797 0xa1f9c40507ad 0x10c19b85f9043e 0xb3c0858105067a) (w 0xfbc02443fb8182 0x1b0440d4049895e 0x52c0a344038f22 0x1db407d8760828f))) (q (q (w 0x25ec3c6440b8ec6 0x18246e244138b7e 0x32a20acab10d3a 0x379220bc9030222) (w 0x23546a384af0b9a 0x19643278a050c9a 0x374c30e8111082e 0x23546a38048885f)) (q (w 0x187432c8a050c9a 0x60442140499ba6 0xc7443184b305d2 0x1220c0c8631c5e) (w 0x10bc0c080498c9e 0x19645028c148303 0x105c0a1870e85d3 0xafc17d864905d2))))) (q (q (q (q (w 0x21c20c0cdd30302 0x11cc0fe800d0562 0x13042478098882f 0x26623982b110e2) (w 0x3a404c853f0151 0x105c42980c3020a 0x17c0a188310f26 0xbf415f82970302)) (q (w 0x2b240558c7a8133 0x19242418b508153 0x26cc1748a330cee 0x24433a8a051486) (w 0x197c30e82fb0132 0xac41ee40998302 0x385446a8a330a2e 0x193c0488a051486))) (q (q (w 0x7e2174c4730c3a 0x293c0de82b9054e 0x35cc04384190112 0x73402e80610136) (w 0x5f4216805f0356 0x29e42818414810f 0x2f243e683e31ae6 0x21c47b8867050e)) (q (w 0x2d4331817d006e 0x8ec18888270f66 0x9143b2823d0482 0xfd402f8d691272) (w 0xdf423685de806f 0x1d14375871f073e 0x7140758ad90d7a 0x42c082806100ca)))) (q (q (q (w 0xdc49c823d0482 0x209c051814307ea 0x11cc02f82b1005e 0x142c2818724805f) (w 0x211453086eb1562 0xbc61383db09ae 0x20c449c8241047a 0x50c1588871104e)) (q (w 0xba423980a30c3a 0xca017c05f0302 0x298421d86eb0ce2 0x904122823d0eca) (w 0x542d088451272 0x2f02019c311104e 0x21c201bc0e90356 0x28c02f81430066))) (q (q (w 0x36ac300403388e6 0xa9c21d84dd03f2 0x19c11d89230ee2 0x2f040d581cd0396) (w 0x67c3e68a031c4e 0x3454058866302fa 0x17c30e8269016a 0x2d0c2e384730146)) (q (w 0x2ac443883f0b42 0x15b2043c01510a6 0x183c0d58aa506fa 0x1af422f8bc10e3e) (w 0x42c082806101d2 0x214c53e8a45010e 0x9a441f80a9110e 0x17c17480ab002a))))))))) (q (q (q (q (q (q (q (q (w 0x25cc0a1818108e6 0x50c01785c70066 0xbe02f818105d2 0x13ec097811f1be5) (w 0x14ac68a87bd0a4e 0x13244b988530f26 0x28c0a182b1002a 0x17c0c082e908e6)) (q (w 0xb0c36c88448067 0x209c2648785098a 0x20c449c8241047a 0x50c017803310e2) (w 0x26417484730146 0xbe14b805f0302 0x249411d84370769 0x50c2688a5b0622))) (q (q (w 0x17c0c082e90982 0x17342e381a48067 0x199c01940878b9e 0x21c054c6950067) (w 0x375a043c61d0982 0x197c34a80b18c56 0x22420d411f8c3a 0x59c2fa826b00a2)) (q (w 0x13543d8811901c6 0xe044f381730c56 0xca459f84991bae 0x197c04c84c103fa) (w 0x146214861d0302 0x26402885c7023d 0xcc50340518302 0x187405440338b8e)))) (q (q (q (w 0x10dc24c8d748113 0xf64085837506a6 0x173400c801d0026 0xa1405a80330112) (w 0x7f40a18051010e 0xa5c0c080990982 0xc02019c2690c3a 0x18fc466405181b2)) (q (w 0x143428883d8810f 0x126424787788113 0x144c13a873c8133 0xdd2054c3470e4e) (w 0x4660fe80e387d6 0x2e7451087590131 0x1a0437d40998cae 0xf4c2de85570bfa))) (q (q (w 0x1ce404480990e7a 0x4645a183650b42 0x7f424c84370e6a 0x7cc56183571c22) (w 0x2db2044c47306a2 0xa7c3e340998cfa 0xa7400788388233 0x22450e8746823f)) (q (w 0x4be1a8811f0f3e 0x2df45b6867d1071 0x47c1a8846b1c46 0x16a4673411f893e) (w 0x1f2c08886410f8e 0x127c08f873d025e 0x47e1a880890e8e 0x1cd407d81b50f8d))))) (q (q (q (q (w 0xd440448747023e 0xac2044c11f01c6 0x136c00f411f8f72 0x9643cf815b07f6) (w 0x2243a783470e4e 0x16ac207412f86a2 0x16f407181f3025e 0x1d345e4818b0f1a)) (q (w 0x4be398835906a2 0x1cec2778ab10d71 0x14aa0b9c5c514f2 0x634552817307be) (w 0x4bc3e5417382b6 0x5cc150412f86a2 0x47c102805f025e 0x1d3429b878d1792))) (q (q (w 0x1cc41ac83470e4e 0x1d1c0718e0f0e7a 0xd443e580890e9e 0x262a097c3511c22) (w 0x1f2c09785831c06 0x380c177412f86a2 0x38441a841738b06 0x1bd456b86fe8303)) (q (w 0x6344fa833d048e 0x384c24341a582b6 0x2b41ca87cf0cae 0x2a9419e81a50476) (w 0xa6c3cf815b13ea 0x16f42df8363092a 0x47c555820500be 0x6043a685371792)))) (q (q (q (w 0xd1c393812f02e6 0x2243a7835106b2 0x38c3a3844d0e62 0xa7c08f805e815b) (w 0x1cc4044874f06b2 0x2b43e380f90e9a 0x2243a781e306a2 0x2b614d805e8113)) (q (w 0x5dc0bc80e915e5 0x118c064864281c7 0x118c15f8366823f 0x324231412f930a) (w 0x1f2a097c179025e 0x6061a880891686 0x1cd40c0811f025d 0xd440448ac306b2))) (q (q (w 0x60618f83a2823f 0x47a0d2c65f1771 0x2260448351182e 0x1d3c15881210549) (w 0x286402f8473099a 0x2ec3e3411f8112 0xf6208fc11f1ba6 0x28fc26081b589a2)) (q (w 0x964113874e84b3 0x1cd41708bcd0e8e 0x28643988727023e 0x47e3cf87390112) (w 0x77411d81a51721 0x41408580e900ba 0x19044e941a582b6 0x89e05a8bcd0f56)))))) (q (q (q (q (q (w 0x13041d783810369 0x6943a78499086e 0x5d40bc85ab044e 0x1e7c08f808902ee) (w 0x374c08c41a58e72 0x46639c811f034a 0x374c15880e113a5 0x1d3c0448a190222)) (q (w 0x46c02f86410b02 0x1a5c02a411f9baa 0x69639c81191baa 0x5e40f6897918c1) (w 0x5145e6832902ee 0x6943e785810e9e 0x47a0bcc7390232 0x374c00f87c70546))) (q (q (w 0x5e43d58e0f09b6 0x1ce408c81a50f9e 0x38626d80e08233 0xf3c08880bb0fe1) (w 0x1ce408c83c907aa 0xa2404382b08177 0x224266874f06ae 0x254a08fc0bb0e72)) (q (w 0x1d1c08f849501c2 0x1ce404486410176 0x1c9c0a287f48177 0xd5c04480870e62) (w 0x1ce405d87350192 0x1ce426a80878e9e 0xec40a7898881c3 0x13842c084370e6e)))) (q (q (q (w 0x2241a980e1003e 0xf5405d87350192 0x38639c81190792 0x37940708499010d) (w 0xf3c1e483d50176 0x17a043c7390232 0x21c2e140e18b56 0x21c1468032823f)) (q (w 0xce39c85810e6e 0x179a0bcc2e1179d 0x6c08c41a585c2 0x6d633c82648233) (w 0x10420f6c51305e1 0x2d0c6b342278632 0x99617085b084b3 0x752135c321161d))) (q (q (w 0xbfc55341d5802a 0x25e32c809684eb 0x2dda143c5ad0ed5 0x55c170428d83fa) (w 0xa5e2d68a8482af 0x76210ec2210439 0x31c01341d986f2 0x31e29b8c40804f)) (q (w 0x17a110c25300bd 0x168c02f41938326 0xa6e2cc805e84a7 0x17a12dc25b00bd) (w 0x1cc02f424b8496 0x1b6036805e80e7 0x17a0dbc1b700bd 0x1c402f419b8336))))) (q (q (q (q (w 0x75e0eb805e80e3 0x6f202fc1dd00bd 0x6fc0d041bd837e 0x69e0df81a68343) (w 0x1d3a0dfc1bf0549 0xd4c2488e2f0066 0xf3c1ea8de50cbe 0x1e9c39e83c90176)) (q (w 0x1ce408c835506ae 0x273c043811f1072 0x379432f86350cce 0xf2405d83cf07aa) (w 0x1e9c39e861d04d2 0x21c08c835506ae 0x1ff439b40338e72 0xce04380330177))) (q (q (w 0x156a043c4990ce5 0x18f208fc6430332 0x6820ccc651093a 0x18e44b3855b0426) (w 0x162414a87368343 0x47c3fe870d0a4e 0x1cf4578874d0ff6 0x1cd46138127028a)) (q (w 0xd1c3938015010e 0xd4c019808906ae 0x16841e783d50792 0x49c0cc8838824f) (w 0xd5449f8490824f 0x149c275865f06a6 0x14ac20e83b300ba 0xf3c1ea8087184e)))) (q (q (q (w 0x2241a980e10792 0x3840398abc8333 0x1d4c0ac819883bb 0x3840438c2703ba) (w 0xf541e483530112 0x19142ad4159879e 0x1954595419984a6 0x16140c688a483bb)) (q (w 0x3439881dd0e9a 0x149c29584f309da 0xd1c0ad8aa316ae 0xcc1a983570e4e) (w 0x1d1a006c8390e9e 0x69c0ac81dd83c6 0x69e3a78175002a 0xa562c580150e61))) (q (q (w 0x1cf208fc253023d 0x1d3a14fcaf107a6 0xcc39387fb001e 0x167c0d042a18e6e) (w 0xa8e19481be8343 0x1cc40d088390542 0x6861ab80890952 0xcc06485bd12fd)) (q (w 0x22409381750ab2 0x5620d0c1a104a6 0x15e20acc47302e6 0xd5c2f1856306a6) (w 0x152423141738e7a 0x25fc150c0c9090a 0x68439880c90066 0x68447d87348343))))))) (q (q (q (q (q (q (w 0x1cbc21142a58b52 0xd7c535871100ce 0x2a1c3a687c50f9a 0x6142df852709d6) (w 0x273400a873103ea 0xcc0d08735052a 0x2b414ac2a51072 0x5ca177c737028a)) (q (w 0x2a940f842f18536 0x2b5c178874d0a6e 0x69c0cc873102b2 0xa544a6873d0cae) (w 0x147c177815b05a2 0xcc1ab8089068e 0xa9441c81a10e6a 0x5640fe874e82b3))) (q (q (w 0x1d1a0acc1a10e6a 0x133c00f815919c6 0x68606085d68333 0x6643a7815903b9) (w 0x2e435a8c368333 0x357c4e687c3034f 0x3140d341dd85a2 0x87c0ad82d11a8a)) (q (w 0x195417841a79122 0x3ec6a6874e852b 0x66439a81590e8e 0xa74490873682b3) (w 0x66439a81591072 0x170c41c41598066 0x50c39b419982b2 0x28841938bc0854b)))) (q (q (q (w 0xd4c0bb81f303ee 0x664007815904d2 0x1684054873082ef 0x7c0bb80870912) (w 0x424074810b0186 0x126400787350e6e 0xcc0cc808903fa 0x2a60ac8288810f)) (q (w 0x1cdc4e48e09003d 0x14dc2b681c5001e 0x160c07085a10e62 0xee41bb83530702) (w 0x10dc24c83b10e9a 0xcc0cc80890b76 0x1ff200fc08700ba 0x7e00f82a502b2))) (q (q (w 0x14ac1fc8ad703e1 0x49c1588288810f 0x1d3c39a847313ea 0x1a2c0ac8033003e) (w 0x25cc39e87990cce 0x564319803306ae 0x1d3c0a28735089a 0x2ee0ac80bb003e)) (q (w 0x15742de817b12fd 0x190c0938175025e 0xd5c04482890562 0x1d3c019847302b2) (w 0xa7a05dc0bb003e 0x5d42de874d06a6 0x47c2ad85550b12 0x5641ab80890c86))))) (q (q (q (q (w 0x1d1c0cc800b0b06 0x1cf208fc0330176 0x16143a68231052a 0x1d3c08f8731055e) (w 0x66422d800b01f6 0x19ca08fc0bb0e8e 0x49e3ca8393093e 0x22409381e30e9d)) (q (w 0xcc08f87350d06 0x19640b980bb0e8e 0x302439b41278e7a 0x2ec3a381590ffa) (w 0x27d416c81f0825f 0x3441e867d01c6 0x1cd433083470e9e 0x2ec3a38033023e))) (q (q (w 0x3639b80a90332 0x6641a980990725 0x17409740998176 0x127c21b80990762) (w 0x1d3439b8143001a 0x1cf409385970ffa 0x47c39a81590112 0x2174376400d8e62)) (q (w 0x104c3808bef088e 0x1bbc334853703b2 0x388c1a9409983d2 0x1cd4044849f0d1a) (w 0xfdc2254089823e 0x2744044874f09ea 0x1d2c04c874d0cba 0xc3c395866d0de2)))) (q (q (q (w 0xd1c3fe87370286 0x1d1c0ac83570e4e 0x19a405481990176 0x36398800d0066) (w 0x3408f80150e69 0x41c012827c801b 0x133c3c84033818a 0x26621b88a68113)) (q (w 0x264054ce2f10dd 0x178c44b80ad1036 0x42a071c59d03fe 0x126440d87ad028e) (w 0x2ec4f380ad0512 0x38c02e807100e6 0x2ee428859d070e 0x38e29c804518a9))) (q (q (w 0x3041678d0d07f5 0x2234097c14f024f 0x386c35d41479076 0xe5c245414f9c4e) (w 0x48440641738922 0x7e20bac29d1036 0x89a0bbc2210496 0x5ee2398dc70222)) (q (w 0xeac13d8029031d 0x1b5437382c904c2 0x11c02581068053 0x109c2578c268097) (w 0x309a0ccc3af0862 0x16cc3a741e99652 0x11bc6fb41f38df2 0x23a425c84bb0c6a)))))) (q (q (q (q (q (w 0x1d3c5a6853d04e2 0xd8c5ed89bf02e6 0x29cc32f87b306d6 0x131c6134173889a) (w 0xb4434241f789b2 0x32460588448463 0x126c5af424b816a 0xa5622682dd10de)) (q (w 0xa7e14d83870901 0x135c1b183410761 0xa964618b29184e 0x1c141c3853d1211) (w 0x1d4400a8b5f04da 0x19941528389080e 0x113432b87b30c66 0x27540cc42a59186))) (q (q (w 0x113432b8b29090e 0x7a20ccc0e11186 0x7a646183630736 0xa5400a890710c9) (w 0x13c5a642958182 0xa54027c1f30712 0xa92157c65703d2 0xa563c282af052a)) (q (w 0x195c15281e9009d 0x540b981f2809f 0xc20f4c44d14e6 0x162c4a24031806a) (w 0x7ce1648d92806b 0xa9623e83ff08f5 0x219a13cca9504f1 0x162c2c488650156)))) (q (q (q (w 0xb663048688855f 0xe00280b90005 0x23045858c6f1c31 0x19a429b899d0d36) (w 0x17040c4854c800b 0x203c07388668313 0x5446c40e790e2 0xbc60748d8085df)) (q (w 0x79217dc65700ed 0x219217ec2bf0192 0x9fc0568185002a 0x309c24a8b8085ff) (w 0x2d9430c867b0a32 0x3043c282e704d6 0x211422682ff016a 0xafc32b87b305fa))) (q (q (w 0x1d9217ec7fd063e 0x2d8462987850746 0x1d9c26c88448603 0xe8c3b280670216) (w 0xb746a04321984e 0xc0407783210f0a 0x8bc33d85190272 0x6f410d826b16ca)) (q (w 0xb2c32b8869104e 0x2d8417883ec837b 0x146452e800c8437 0x18b41498ca304e2) (w 0x314a117c31f0cae 0x1d9c422822f01d2 0xe8c3b280670216 0x2b40de821b0f0a))))) (q (q (q (q (w 0x6f618f86570ffa 0xd1412e81410ec9 0x1364613421b8272 0x18b465185170a32) (w 0xc82117c0f7063e 0x16c45b84bd0a32 0x1e143b38845045e 0x3dc033814d0216)) (q (w 0x1ff4056831f0436 0xbfc462884480b7 0x3de16e80c107da 0x1e141d1805b0ec9) (w 0x1ff410d81bd01ee 0x16e43782fd063e 0x21bc3278a05005d 0x19241f3858e805f))) (q (q (w 0x187433a85cd1806 0xbe017880e81ef 0x336c63984c51089 0x21120a6c31d1162) (w 0x53461384d718e6 0x1e120dec31d0122 0x53461381bd09ba 0xc74048880f005e)) (q (w 0x336c458402f90de 0x1e1404884dd184e 0x29642f588b0829b 0x24432b80f70c92) (w 0x94440541bd85f6 0x1dec15f84c5045f 0x6f417d809119ea 0x135c11742519c2a)))) (q (q (q (w 0x1dec15f825114b2 0x6f417d809119ea 0x5c08c422f9c2a 0x373c25e41198022) (w 0x202c4cc80c312f2 0x1dec45884c50bb2 0x27dc149425199ea 0x3944bc80b3056e)) (q (w 0x96c2ec8273161a 0x195c30385fd02ee 0x204429b858508aa 0x384405877b019a) (w 0x135c2e680f707ce 0x161429b825114b2 0x46411788110cae 0x2962059c09119ea))) (q (q (w 0x178c14d88b1131a 0x3404880b31026 0x614066896e8167 0x204c29b825084d7) (w 0x24433a8517141a 0x94611788110b16 0x202c13584dd0ef5 0x94452c84d701ee)) (q (w 0x24432b88110166 0x17a059c119045e 0x320c460405f8326 0x514064810501d2) (w 0x944262880a84a3 0x325c2ec8813197a 0x19d428b88b11946 0x8840f3821884a3)))))))) (q (q (q (q (q (q (w 0x173431380810326 0x13743bd826b019a 0x1492040c4d71016 0x3ac54f8c23083e) (w 0x13ac592810b01de 0x334135813f0102 0x201c408880b0ef6 0x4c26e84d70042)) (q (w 0x8608c809104a2 0xa6c4de81771041 0xc8c26e877b04d6 0x202c07b8c0d0bc6) (w 0x22c4048881109ae 0xe12040c6570bc6 0x642e680811672 0x64e04885e31162))) (q (q (w 0x25bc0c58aa5153d 0x1dec066813f0a6e 0x32f440a804119ea 0x8bc40881931026) (w 0x1dba020c1190122 0x2b40648d4f0302 0x21ec13582b0819b 0x145c372413f85c2)) (q (w 0x9243038cb70b96 0x1dbc12e843b1676 0x62e08c85a11a9e 0x6143c88d530199) (w 0x3240c5887b027e 0x33622d859d0ffa 0x4c00c801d003d 0x202a09fc4d10982)))) (q (q (q (w 0x884303418b8b02 0x382a0c9c2530b96 0x130c65b88e90bd2 0x20a208cc11909a6) (w 0x255411441e78b1a 0x8a62f18aa90433 0x4c00e801902b1 0x144c5b686a70cf6)) (q (w 0x58c45d42498cae 0x64009800c84a3 0xfa42148013803a 0x26dc14d820d1552) (w 0x174430140198bc6 0x5c0ac401d886a 0x4a135c01b0022 0x10dc25f85330a2a))) (q (q (w 0x4a139c49f0996 0x126459f83c307de 0x19ec1f88012856f 0xb7635486a713ba) (w 0x149a178cdfb1015 0x94c4d24087810e 0xbf607b801285f7 0xbfe40f8281010d)) (q (w 0x12144bf833f08c5 0x51c3c843018192 0x47608e8316828f 0x4fa18bc3071735) (w 0x5c00f43218122 0x275a00fc01b0022 0xc9e32c867501e2 0x2b64611823f0dd5))))) (q (q (q (q (w 0xcfe0138a4501de 0x3d425b810b1b2e 0x2d7423980a30192 0x8405943418286) (w 0x9ac40d822f0082 0xc0415088108043 0xd04064802112fe 0x10607084730146)) (q (w 0x9fc15082050fd9 0xb4402987bb18ce 0x1044078767005e 0x137426480128083) (w 0xcfa102c0910167 0x3246cb80f516ba 0xa86064810b020a 0x4640a343018286))) (q (q (w 0x51e19089210233 0x10208cc3210231 0x377c6424147828e 0xcfc1b881e4867f) (w 0x195c0a380c90642 0x3bc03440418082 0x42c13f8105004a 0x295c023827880d3)) (q (w 0x2b644e08109031e 0x1a405c80c50d76 0x1bbc36186d70dc2 0x11e10f83091902) (w 0x414375802515b1 0x9608581f304fe 0x11c5288cdd0d69 0x2e406280479902)))) (q (q (q (w 0x25840cb821f004a 0x81442882d11122 0x56c40f81270f02 0x14a012c80b1096) (w 0x842029c1f3050e 0x320414386d7031e 0x14c0628197158a 0xa437a82470842)) (q (w 0x65c4268337043e 0x2144014c2d102b6 0x56c0938781040a 0x1614422881f1096) (w 0x21244058845004a 0x134c12440258082 0x1fe419b8781060e 0x4e4190885105a2))) (q (q (w 0x1044058025173a 0x1c743a58338804b 0x6345528cd1178a 0x6346a240418a6e) (w 0x10c17d88570082 0x248425b810b0b3a 0x216442d815b0192 0x2d7434b800b10aa)) (q (w 0x16740b78e1480a7 0x9ac42b878311ca 0x1a404382e080d3 0x1a60a58c7316ba) (w 0xb4417088ed0b39 0x3840344087857e 0x24844374069810e 0x16140344087863a)))))) (q (q (q (q (w 0xbd4472887280d3 0x21c0348227110a 0x14e01280e100a6 0x14c07d885b0601) (w 0x15445a04053804a 0x22bc44c802b126e 0x110440a8157180a 0x203440785850b3a)) (q (w 0x204c1de82f1074e 0xae012866100a6 0xbfa029c36d00f1 0x1a6405878102aa) (w 0x1e642282bb1085 0x334419b82431901 0x308c35a86bb047e 0x30d460480230172))) (q (q (w 0xc9c1bd814301e2 0x11a043c81f1096 0x258401183370172 0x50c0788c35032e) (w 0x214440f884b05a2 0x202c4248843010e 0x202a023c0250056 0x75c4a1408780f2)) (q (w 0x2db428786b11676 0x10dc0c98a050c4e 0x11c2c28847010e 0x9ac012802b1092) (w 0x31c1be8be0804b 0xb5c2da402b8a6e 0x960128288808f 0x155c1ac863106e5)))) (q (q (w 0x4a043c6430ab2 0x7c26984c306d2 0x10fc50b401f8932 0x30c201845f01d2) (w 0x5c08f41478f22 0x21720aac01b0022 0x8c36684490002 0x606380f1186a)) (q (w 0x4a034c06910a1 0x2b401241578a2e 0x5560aa87aa804b 0x19546ad820b11a9) (w 0x1938bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1349336659091600994991429557538675917007880220),(1,262463237818372264577114202116),(2,172884213733463819398723349341585698930732),(3,1013406683718885509),(5,66527433515093),(6,9798992004),(7,15101075577),(9,14631420108),(10,1876181),(12,1148544913673560104),(14,1071980420131061933),(15,140202833797277),(16,347126233925429520305347808761841573167157),(17,2147663877),(18,1148544363044741160),(19,46732801024005),(20,37782843023114081548017704),(21,54172004156271720790790975113199419424),(22,468412297619251205),(23,9408848389469841072224),(24,9002984003701568512133),(25,29140413759493),(26,4464566958540355608614),(27,968378385434992663),(32,171519927308722780677679290981295736660000),(35,68725181521949),(36,77078356016807589391810612),(37,4764893191),(38,32039153918680209994088487),(39,631417127851404190303205982260),(40,73752924452052735649423412),(41,69217054412140212074381445),(42,139654956851321),(43,15089828501749435277344),(44,1117010363385913439),(45,9408974507857700986976),(47,70124191570776442023223336),(52,9298113881834202603604),(54,9195020328),(56,9195003944),(57,9731907624),(58,17614360195763416514307347751828004868),(59,9408979023550479835298),(60,1008923978502930497),(62,123155772473377),(64,5172640916414933126954727142342720),(65,130302598054029),(67,71335183677941002307018804),(68,1135030815450693660),(69,954848886936477732),(70,802221719300356454291347898377),(72,140204712845519),(73,794718),(74,1062977070776754213),(75,1148555359906267298),(76,1044962122244219016),(81,876630),(83,9372085523859664797822),(84,1135030259923517505),(85,15504023604),(86,1581096),(87,1139536064412590180),(88,1130538761501466831),(89,16980230301),(93,623991906020719923484565667880),(94,5704687635),(95,1823994134915096582),(99,544992186538917895),(101,1144053407936053374),(102,77078319028708663815217193),(105,86321663205428),(107,117107988783156),(108,86321663090740),(109,35738087759892),(110,1148548762098712766),(111,117107988668468),(112,1908776),(113,36573806527532011868184583),(114,116558702747701),(115,8265109688217842221120),(122,46733606740021),(123,9408979023551284920372),(124,2040039),(125,123703179010133),(126,6510272597),(129,83015275544584),(134,1139536614907363414),(135,4686036001857030864941),(136,139102516093015),(138,986374640124461203),(139,127008962781399),(140,9408852905713851703349),(142,38085074315869460088864812),(143,80273342496853),(144,16980582615),(145,2576128482901764983543865538658310),(146,1044962121573064870),(147,3911007016939516330013),(149,572025876313808919),(150,6375858196),(151,477417848747499549),(152,9408979005958091751510),(154,423372451980943379),(158,11879309377),(159,139103322169550),(163,5172638438721023104907315310985301),(164,1826913),(166,9408979011457327562780),(167,1824004582758465540),(169,391859901187924004),(170,1736867),(171,1148540514956067020),(172,80273342496821),(174,117656200593472),(180,4095636590562067726380),(181,490925348289355796),(182,15302434965),(183,1148557005885292701),(184,1121518367436087446),(185,68917036832274616145191008),(186,136897519861824),(187,102266460979240),(188,68177841807427),(189,1139477233024032821),(192,1148524020469309585),(195,3837377684775725506565),(196,4612154448320548741165),(197,1139534415010627648),(198,3837386693622905561120),(199,10773348923201055662084),(200,10773348927599370608644),(201,9408979022453585797282),(202,1117016417008885846),(203,562985691106353184),(204,631417127851404190306024554536),(205,125905155432488),(206,125905692565556),(207,125905155432500),(208,68723839246365),(209,9298267022367435382940),(210,68177841971287),(211,2535563674273743214504684430958598),(212,9076811514592278274198),(216,1324083581899038726),(217,1324114368627269641),(218,671110017394835484),(219,15503515688),(220,963875881762857013),(221,73752924452052736723288116),(222,77078356021311741526278196),(223,136352327180329),(231,138555176222816),(233,8523620411),(234,1148557008569647156),(236,572025879065714767),(237,8560329707617625219137),(238,20771337584978814101182178593559879712),(239,140204444647637),(240,1148557008704381089),(241,794711),(242,46733271146516),(243,1071983720276959437),(244,8265114240753186111540),(246,1148541615004549206),(247,73753182904656193364074549),(248,309514329593235973809168154656),(249,68723436593172),(250,4612172464368526991401),(251,1008923428345061472),(252,102266259734690),(254,15101255893),(255,130857387614374),(256,563017027993190445),(258,140204712845469),(260,35738289020960),(262,12953460776),(263,69521647351997886754103337),(267,138554371768461),(268,631425288912419899386115793058),(269,8265010644216183521313),(270,572014334193311791),(272,11879686184),(274,140202094542912),(276,9408970008657193992354),(277,8486515701484524347494),(279,9408979014206107172928),(280,563005483121025065),(281,68913383840948738905874473),(284,1139528367697264668),(293,8449617710279448502293),(294,8523409194579947683904),(296,68009198652316040866054301),(297,15638241320),(300,139103590424764),(301,11879456808),(303,382841706011402260),(306,702629719711604764),(307,5839167541),(308,1466420),(310,12013690932),(311,7896165835827206135861),(313,140202833780896),(314,9334845229950213267601),(320,7822284264151601283133),(321,55531041890309),(322,9002857882567748780084),(323,4021840609816753848364),(324,426024),(325,1044962122311327879),(326,9335097460120071225520),(328,140203236507863),(330,631417127851404190303205982249),(331,32946918338680239438708780),(332,574474001664461021613124763780),(333,15638257704),(335,69823436044575706111344680),(336,3911092585332436434976),(337,136343804354601),(338,47834259382294),(343,8264686338307594289193),(344,1026874047126208553),(345,47834460495904),(346,140204176105638),(347,1067476821175042208),(348,1071983716518371473),(349,6510272577),(350,1008922871139590228),(357,1148544913606451296),(364,68726725304380),(366,42374132415353853050636818655080718500),(368,8322211925),(369,307041168638452088749129302044),(370,9408947485158948569250),(371,869298643609600157),(372,77078356021311189018902569),(373,29140346839060),(374,1148557009844371508),(375,8486511197329034125408),(380,103915459944500),(382,77078356160939275846959156),(385,70125667499476614626074756),(386,139104932773974),(389,8301962680251357741120),(391,571992889958408224),(395,105007722962973),(396,1139537163924217958),(397,32040223973973116251152462),(398,1139533865389334624),(400,140204712927447),(402,140200551743650),(409,22542136016901),(410,69827377741871),(417,8301998720048258031644),(421,69825498636355),(430,544992185599828009),(431,1459212463857246212),(432,722988418703555085364703068164),(439,2039848),(446,1468220762757849094),(447,1468229558850871302),(453,140203236270242),(454,1148545463832207567),(455,1139536064413335652),(456,17281667831034415822194456043303616518),(460,140203236532400),(462,7896071240446439505981),(463,69826370871355),(464,5838807057),(465,869299194304897169),(466,70125999540869944216666244),(468,1139547059529613432),(469,68723436593188),(474,8707800048278948495422),(478,9150598488138068787264),(482,631424986976139923055492735008),(483,69826370838587),(485,168797668373350310025923029484727397744660),(486,9408879935006385561682),(489,8523849836),(491,4095636594410358423596),(496,1144050652847808544),(498,140204444491991),(500,130857454641328),(505,4095636603756207259692),(510,436900846203305999),(512,7896161295393939267637),(515,968383332164452484),(516,3726625141846561857565),(517,9150598488138068394000),(518,140204444524760),(521,4612235524109293625421),(529,1513262806210969616),(530,9408956492909435781240),(533,5152356031233508186207974107807948),(537,779210707002597512),(549,13503588686185123004494),(553,1139547611433074904),(556,136904567431383),(566,544992186539229222),(568,1130522268021588116),(570,544996034964398118),(572,9298275971831456571412),(578,5704687652),(583,123709488226454),(585,129757741850800),(592,14966071325),(595,105561505751093),(596,55531041890345),(597,2040021),(598,262468980437430407245248929824),(601,1139528367764086880),(627,77078097870495646051860605),(628,53332622712861),(636,572024229395554336),(640,68723503702052),(656,8043753302517655576645),(670,15436906723),(672,454899300049461268),(674,69827377619015),(684,1062977070777794724),(687,8560329672983143260247),(690,262463237744553761984366157830),(693,515045322516465967765447049350),(703,1148545463832068262),(704,16980385985),(713,968378385436033159),(718,138552828133500),(730,68725181480989),(732,262474421636748952637578412054),(737,2039860),(745,1148557008703864884),(746,9408979014204631015586),(751,1648378493358686254),(752,1648386740299874350),(758,17114800341),(759,9408884439714182652111),(761,1144045712428351662),(764,35737685041181),(773,1139534415010627612),(782,16980549684),(783,8043753302521682133125),(787,140202632118434),(793,16443416628),(801,16443547700),(803,134698496884788),(804,1139514621251829812),(805,9371959417022582866041),(806,1148557008099885108),(822,563017030409134125),(831,122407650382626227061620802),(834,563005482785480745),(840,125351036878888),(844,262468980437430415491586138144),(852,140203706269886),(853,69827377684542),(855,4362567728),(856,68010121097625910757654649),(857,1769950938648330244),(858,1787965337157812228),(859,68723503702036),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,119687567288493311418531906),(864,35736074240020),(867,1040450275138650308),(868,3318031),(870,207993875794555023565875363844),(871,3318037),(872,3318043),(875,3252517),(876,262468980437398880948345708576),(878,129757741711536),(880,3252519),(882,9408839394919600980130),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(887,1819512527466643500),(888,1842030525603495980),(889,262462633281675482617090310160),(891,69826370846779),(892,118211795263540),(893,1103503968993730758),(896,14942340130748496445506),(897,32040297616812779986280454),(898,5111771402567281864138860839272596),(902,563003285440143392),(904,3252549),(905,3318085),(907,127557107581101),(910,3318087),(912,136905574064343),(913,3318097),(914,14610298737421724516418),(917,572025876515348512),(918,468396903785209861),(921,1837513183423201296),(927,9002984002601855721605),(928,468400752277356551),(932,2576128488644199574254043720392736),(936,7859209280796557885492),(941,119687567144357779625836585),(953,85767611654165),(959,3837377668281373466665),(966,544994935452770372),(970,9408974512256620175567),(973,68725181481013),(974,1035953266741813289),(976,68723839320093),(980,35738288988177),(982,1134975281522974741),(984,8560316189677757006022),(986,144294180267732053650733324581469654499332),(988,463926291520200745),(989,46733271146501),(990,5704491030),(992,1117016416941883512),(998,468430988847120391),(1000,563005482315620381),(1003,6308945990),(1010,8389091381),(1014,490947339595644932),(1015,7969930297429825200261),(1016,1117012568181407864),(1020,8389042205),(1021,563008234047840309),(1022,1581108),(1024,29140413915141),(1025,1148541614467416226),(1026,123709488201875),(1028,1031448024222597253),(1035,20106662774525306881726283622152994822),(1042,20771337592410081520240227144918515758),(1046,102266460979345),(1048,69823350931488),(1050,69823350874141),(1062,53330676514864),(1070,6308945939),(1077,38388006747047917942849564),(1083,257511175171498902040569094152),(1088,123709488201863),(1096,563003284097843253),(1101,69827377741886),(1102,51682885672982),(1104,139103321096220),(1105,76473708689114533081645176),(1108,9076874549041592393878),(1109,77077323003622169422651490),(1110,51682885394454),(1112,140203706245335),(1113,8523849788),(1114,9150598488684334653560),(1118,1067469668241670228),(1121,140202162692303),(1122,5704671252),(1124,8264843985735029006344),(1127,1040384846008320041),(1128,8523726935),(1129,22542136090629),(1131,1013427027972718656),(1133,134155788370125),(1135,262470492037476332793191841836),(1139,1139534413668286492),(1140,981902929958592674),(1144,495453140528439334),(1146,1139541563179573456),(1147,15503843494),(1149,136904768676053),(1151,8302007725051375820960),(1153,8523538497),(1155,454896551270359060),(1156,9076897086833690034323),(1160,1044953875101622408),(1166,6510329921),(1168,68725181521973),(1169,14905446628855839596585),(1170,69823350833184),(1171,572025876515127325),(1172,69827377504285),(1173,1148557009711120606),(1177,122604070346817),(1180,8523358256),(1182,5839044627),(1185,15369609380),(1186,3837377660034230853670),(1187,1107976772160757789),(1190,69827377504309),(1191,14026547232),(1192,1148545463832027298),(1193,9002984003701568995476),(1194,130857454665901),(1200,562985691106377760),(1204,8255086612),(1206,136903559659584),(1207,46732801245204),(1211,119989097627480888594112530),(1213,68727664648261),(1215,68726725189652),(1218,68725181546556),(1223,382843355278901268),(1224,46732801359908),(1226,139103322095700),(1229,69825297104947),(1230,314470321470415540720478142508),(1233,6510329885),(1236,4362584112),(1237,5704925213),(1239,14966071328),(1241,1148557009711120574),(1243,140203236532443),(1247,1040449725718372514),(1248,164714279950016639465063052577125869699076),(1249,7084252354570109820981),(1250,454910295635566633),(1252,68723839205405),(1254,29139809861637),(1256,135255434215631),(1264,1459212463857246217),(1267,118761685827731),(1268,1117010915222388856),(1271,468430992672219143),(1272,32039670540121858879045636),(1273,1044958823105200264),(1276,468400752277233669),(1280,896273507364388902),(1281,1144032512986611838),(1284,8523538517),(1286,140204511650014),(1294,69827377684545),(1299,69827377872958),(1300,9408947485158747242658),(1302,1148557009711014095),(1304,2150190453584585897409895756611588),(1305,1148557008301646014),(1308,6510305312),(1309,1139533859148005463),(1311,123709488226324),(1313,1148557008100319422),(1314,5704515603),(1316,140203236368560),(1319,307041168527758110209454997532),(1320,32038969482774016138862596),(1321,7969930302377627287687),(1323,1324083581899038729),(1324,981897982156210240),(1326,117111814070405),(1327,8523595835),(1328,1787975785739788320),(1331,16912310332),(1332,262462633392378466706752110620),(1334,1040481),(1336,8389091357),(1337,118761685926023),(1338,69827176046639),(1339,696387),(1341,3689740663647176556573),(1342,46731995906053),(1343,32039854998555396720312336),(1347,127008492937429),(1350,1108007568553975958),(1352,468429893160902701),(1355,1135025313731870844),(1356,8389009453),(1357,3557064723),(1358,563007134804648013),(1361,8389140539),(1362,3837386691975785865248),(1364,1148545463832150192),(1366,2515276312909971341079932716826660),(1367,8523702366),(1368,69825297129531),(1372,140203236540631),(1373,468430992873545735),(1378,68723839295520),(1379,127008023158934),(1381,292763115857453076),(1382,35737349513248),(1388,218257487486980),(1394,1040450275608494216),(1399,1144052852139499615),(1400,140203236565190),(1401,1148522370530853014),(1402,3837377684225969987616),(1410,70126110225840185393381574),(1411,76775497453693314849685697),(1412,122060287959175),(1418,562985690569449504),(1421,1736771),(1426,53329870954518),(1434,1751958533525987372),(1435,122604070322238),(1437,15369609392),(1438,8523620381),(1443,53332153073729),(1447,130857722839121),(1454,5704802357),(1460,544991084745760809),(1461,5839020054),(1462,140202833731774),(1463,69827377520690),(1466,8560329705424709935237),(1468,9076770979996205965462),(1469,7969952820925654245509),(1474,436884902143926289),(1477,140202833830081),(1479,9076798002144061571207),(1480,53330676531248),(1485,35738289086493),(1486,140202833797280),(1496,745559),(1499,53330676531260),(1504,968378385436033174),(1507,139104933036245),(1508,468430992873914404),(1509,1777731),(1513,574473095302142208667154956464),(1520,88859885128367218314510342),(1521,3557007382),(1524,2150185501824502583400235148558340),(1526,1000287590675154024491852832804),(1530,103912372183072),(1531,562985691710226461),(1533,8523358268),(1536,140203236565207),(1539,1139538264174731440),(1540,5839003656),(1542,140204712976574),(1543,572025879535558743),(1544,139653010940110),(1548,572010483352510493),(1551,122105418783588687242666013),(1555,1008926177124515936),(1557,122060287959187),(1558,1139538264443191472),(1559,454892702778335252),(1561,116558701961237),(1562,5839003668),(1565,68725181423645),(1567,8523538514),(1569,454910295165706260),(1572,140203236565158),(1573,69826371108911),(1577,2751643665),(1579,8523620432),(1586,572025878662881333),(1588,454896551270432809),(1593,46733606690845),(1596,1139536065150615580),(1600,1783483730917580844),(1603,906210194384828244073138995238),(1606,292758717542432797),(1612,149741855825782718108185127149784916967428),(1613,238715522013962260),(1614,140204511649982),(1616,13429792690594187280428),(1617,140204511576257),(1623,1116978477548609557),(1625,69827377356839),(1626,68726724984883),(1629,1117015860944035927),(1640,14905446628856040955950),(1643,562985691710447648),(1649,5838905373),(1653,47834460594229),(1666,106115691282594),(1671,722987208043732520057752944644),(1674,1144000075715485717),(1679,1117016416471720056),(1680,1062963875161702575),(1681,1148557009912398040),(1686,9408956494009484279928),(1694,722987208486467894123423760388),(1700,136902083084340),(1701,53329065590801),(1702,53332153114677),(1703,53329065574417),(1708,9408979015856448610466),(1710,35736879530001),(1711,47831507533831),(1712,562979093835259945),(1717,127557241798831),(1719,10804690952),(1723,139103590686896),(1727,122105418783588687511167017),(1729,4464598510126361813012),(1732,1139547059462455416),(1734,1116998268757925908),(1739,292763115857379348),(1740,1008911878170869847),(1742,123159530102868),(1753,1139533865322020892),(1756,122601385541654),(1757,4685968447862754230310),(1758,1459226208289464324),(1759,9408911461860494532770),(1763,139103723774005),(1773,1044958823038181538),(1791,76774611528019490816663605),(1798,1148554809748267224),(1802,140204712960188),(1805,5704417299),(1810,21441953300487),(1814,68723033800733),(1815,8523620417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24404088b114b1 0x7fa040c5e31036 0x75e01285e3036e 0xa6c0db82b50325) (w 0x248401281550b3a 0x353440641ff83ae 0x7fe0eb81ff101e 0x8a42f784350025)) (q (w 0x26dc2898a0d0c52 0x7b4110801c8417 0x15ec31486a3012e 0xa6c2f18655036e) (w 0x55401281ff01f6 0x22c41c68012803b 0x13ac50640978bc6 0x167434385230cce))) (q (q (w 0x356420e85bd012e 0xb2c55485ff07d2 0x55410685e30536 0x7400c801d004a) (w 0x22c4009401d804a 0xa2204bc09101ee 0x28b417e401d803a 0x3740798db883ff)) (q (w 0xb4419b8307034e 0xddc0ad885112c2 0x15fc2bd8dc7108e 0x25440db880b1892) (w 0x207c425865502aa 0x9414d85e3108a 0x3ce00e81d71086 0x18a40a183c50d61)))) (q (q (q (w 0x31242bd817b0f2a 0x178c32a8561036e 0xa6c1058843136e 0x9407980191016) (w 0x66144801d02aa 0x7619d8d7f066d 0x118a012c1430959 0x1baa04ac27d012a)) (q (w 0x2d7405e86b50fca 0x365c640801c81e7 0x3bc03286b50d76 0x514082810b01d6) (w 0x190c17c81ba81d7 0x67c0378052834f 0x6ee03086b480a7 0x3ac64080b910ee))) (q (q (w 0xb340ad89cd1722 0xb44c740eb909a 0x219a067c183019e 0x16720c1c86f181a) (w 0x303443d41318262 0x75e00c858b0f3a 0xca40178b5d01d5 0x12843c440eb8032)) (q (w 0x300444282051486 0x16240eb81830262 0x6417080a301d6 0x60e53b802481d7) (w 0x9a41498051152d 0x38542ce87910cae 0xba443740518c86 0x6ac02882b110aa))))) (q (q (q (q (w 0x60c64682030396 0xb84051833d057e 0x60e07581430032 0x4c40ea8c011109) (w 0x3ac0c1858903ae 0xb84183801902aa 0x894051802081d7 0x8bc442418385c2)) (q (w 0x5542c481d71802 0x8143c341d58032 0x336066881a83af 0x326c43280751289) (w 0x86c70a80cf0216 0x39c4378077029a 0x4b45ae8093005e 0x28c00c81550192))) (q (q (w 0x8940ea86570d2e 0x33e18380eb05c2 0x894158822f0199 0x4b600c815505c2) (w 0x4b443781bd05d1 0xb84112801902aa 0x33e07580cf025b 0x19fa075cc0110c9)) (q (w 0x29dc386891d1472 0x52c19e82d50dde 0xc2418682bb0146 0x6f646d8012829b) (w 0x920a6c14d019d 0x209c108c33d05aa 0x640a6814310d2 0x3004408414d819e)))) (q (q (q (w 0x28e435f421b92a2 0x51453085270e1a 0x89e051801914ee 0x88c0d9422988e6) (w 0x6ce0c2894503a2 0x149a11fc229019d 0x89427b889d0252 0x215211fc14d047e)) (q (w 0x219c2c4800b00b6 0x53411f880f0596 0x33e00c80cf0d06 0x290c04880f702ad) (w 0x32844c240f78cae 0xb44fc8462829b 0x55e0a18698805b 0xc1c00c8a331076))) (q (q (w 0x8fe06780fb0146 0x6411f882302ad 0x55e06780fb0146 0x28c6408b1b14c1) (w 0x199c345832d01f6 0x6432b85130d4e 0x55e0ab8307019e 0x3204357832d14c1)) (q (w 0x6406780fb1046 0x33c07d80a302ae 0xe642cb821882af 0x86621b85e3193a) (w 0x204211fc00f1035 0x18a430c800f11b6 0x2db4353867b0026 0x89418386570a26)))))) (q (q (q (q (q (w 0x90e067815701f6 0xd423a87fd1025 0x1a2c154811d0446 0x28c00c86970486) (w 0x8fc35386670bb2 0x195c28986a90bc6 0x3ec11283071466 0x6f208ec0cf02ae)) (q (w 0x1e7430c86290cf6 0x195c289820b0d4e 0x160c5b6801902aa 0x55c10c822a82af) (w 0x55e00c81550b12 0x6f632b85131451 0x137442b87730a81 0x1964112810d03fe))) (q (q (w 0x7ec31381ed0a1e 0x167416a86ae83db 0x7ec0de822503da 0xc1c06780fb023a) (w 0x4764d480cf82aa 0x33600c80cd10dd 0x1e1a010c021101d 0x25bc0c288651346)) (q (w 0x8403b8e150ee6 0x303452184eb040a 0x640aa812d019a 0x8600580a30cae) (w 0x4740108229101d 0x334114805a819b 0x33608e80210d06 0x206a02dc05b101d)))) (q (q (q (w 0x2040c141ed863e 0x8bc18f812d02aa 0xba040c1ed02aa 0x474096c081063e) (w 0x2c11340cd819a 0x26a4105c05b0307 0x33606780cd0d06 0x3341128b9110a9)) (q (w 0x8fa066c00b019e 0xc840f685131486 0x3c00f877a819f 0x3262111c0cf1876) (w 0x30c0168e1b0c1e 0x7c3bd89ab14e2 0x33c05188071026 0x17640aa81bd03f6))) (q (q (w 0x89428986a90bc6 0x33408e80190016 0x47411282230ffa 0x332016c0cd0016) (w 0x4740058225003e 0x183c07488aa837b 0x6f43bd89ab0f7a 0x47400582251026)) (q (w 0xb6016831f019a 0x89401685130521 0xb6066800b023a 0x21ec55c861b0325) (w 0x162c2c181551802 0x1fec0ea40cd8032 0x86c409831f0ffa 0x1a5c23980e70146))))) (q (q (q (q (w 0x162c2c4858302aa 0x35343fe41bd8032 0x642c488671026 0x20420eac1bd044a) (w 0x5544a8880f079a 0x110400c858b0b06 0x6f60ea81bd044a 0x202208ec02d023a)) (q (w 0x30ac08f816700de 0x12645ce800f1612 0x8ac3ce8513003e 0x47401680190b12) (w 0x178c21b8dbe8437 0x55c2c181550436 0x1a62016c11d005a 0x2d7412080a3065e))) (q (q (w 0xcdc16086d8823b 0x28c017811d0296 0x9045ae83290016 0x248400c802d047a) (w 0x20ec1208698823b 0x13ec1fe813682af 0x14ac307831a826f 0x6ac09b85e10ad2)) (q (w 0x1bac16182ad00a2 0x1a5c51c8a610e8a 0x55c5db82bf0a7e 0x3dc442883b0286) (w 0x8f400580a302aa 0xbc08e802d0482 0x21a028c0190652 0x172c0ce82bf0b42)))) (q (q (q (w 0xc1c0a18325066e 0x14608e815500a2 0x534198870d0845 0x1bbc35c87230e76) (w 0x2b1436c40f79546 0x3dc0a6c827023b 0x91429f823d0482 0x1440a1802d0032)) (q (w 0xba028c00b0146 0x840f680810baa 0x144114808182aa 0x144040868300b6) (w 0x16e0eb887a80a3 0x1844130835b1559 0x2060c28c690efe 0x44c09b8af50e01))) (q (q (w 0x44e05e86d11472 0xcac5ae8c730296 0x8f40408cd10582 0x2c051802d0032) (w 0xbc1588c7300b6 0xca4028800b0032 0x4de005823280b7 0x55e120823d0239)) (q (w 0x50c0168019104e 0x28c00c805b026e 0x82028c0510016 0x1a0c1054021825a) (w 0x1932028c0510042 0x55463984e909d6 0x204198804080b7 0x38541c78049047a))))))) (q (q (q (q (q (q (w 0x167402d878302de 0x89401681550d2e 0x8ca020c0190016 0x90402080f70a7e) (w 0x216442a8245047a 0x2c0518051044a 0x2212020c02d0032 0x1da421d8c2d01ee)) (q (w 0x21fc122823d0482 0x162c3ce81d510ce 0x6402085830b12 0x1922020c02d0476) (w 0x195c70a80970bd6 0x91411e80f680a3 0x300402040979532 0x4b631f819281ef))) (q (q (w 0x5542c680f70b3a 0x292400940f78082 0xb411d80911162 0x2d7408941378bc6) (w 0x334416083310656 0x31cc09b887b0102 0x2c05180f70082 0xac40168019047a)) (q (w 0x3de07b800b0032 0x16c11c82b904e9 0x4c42ce8763064a 0x640aa824501ee) (w 0x178c2b0802d0476 0x89202dc00b0082 0xba010c00b0042 0x86010832900b6)))) (q (q (q (w 0x21a40a6405b8306 0xb40a18241047a 0x1a5c07380190042 0x16c42a80410ac2) (w 0x4b442b40218016 0x160c0aa80cd0b3a 0xb8402dc0190b16 0x102066c0210082)) (q (w 0x334010858303b6 0x39c43a809681cf 0x6401680210b16 0x25e01081bd019a) (w 0x203c42a8153055d 0x72404b82cb01d6 0x6402080210b16 0x10608c8021805a))) (q (q (w 0x1b7204bc0b5034d 0x21ec3b785cb087a 0x8411d81550c9a 0x1040168019048a) (w 0x8428981551006 0x215c086859c8083 0x10601080fb0082 0xb3c190801f0f21)) (q (w 0x51a040c23d0102 0x204326801f0932 0xb400c832902aa 0x10601085130082) (w 0xcdc07a82bf0091 0x50c53086990dd6 0x90402088230b3a 0x28c00c802d047a))))) (q (q (q (q (w 0x892020c02101f6 0x12601080fb019e 0x16c44283210455 0x6402480410b12) (w 0x124a020c02101f6 0x11c3aa40498b96 0x1ec037856a80b7 0x68c02d8c2b023e)) (q (w 0x7c21b84991612 0x8ec0aa880303d6 0x6412280410d06 0x842898657005a) (w 0x2060a1811c80b7 0x84016823b0731 0x8f40408040819b 0x208c42d802d0482))) (q (q (w 0x64010805b01f6 0x29f422289c080b7 0x4e4185881114e2 0x2e74024877b0346) (w 0x7ec4038813003e 0x5540518803001e 0x104341802d0476 0x3ec02d82250cae)) (q (w 0x8606680190042 0x193452183170f01 0x422016c155040a 0x1065288c810376) (w 0x641948661037d 0x2064fc8a5080b7 0x42c082806514a1 0x340d58592819b)))) (q (q (q (w 0x6440cf80a10396 0xafc4fc828501a2 0x14fc1348643067a 0xb6455240a1816a) (w 0x7c2067c8df050e 0x28419580cf0776 0x2cd436586d3019a 0xc2423982b10a7e)) (q (w 0x212c186815b1472 0xca4034811b103e 0xb4428815b162a 0x2b62050c0190042) (w 0x33e085810500ca 0x29409984fb0109 0x2160688ad9026a 0x21439680370045))) (q (q (w 0x2d4142817d0f9a 0x11cc1588643019e 0x1bac36486cf04d2 0x335c11e8923057e) (w 0x28419d8b85176e 0x46c40f884b00b6 0x56c58a832900d2 0x64010802d10a2)) (q (w 0x1bac04b80ce806f 0x335c11e82b104d2 0xc1c19289a91122 0x1a40ad8b15006e) (w 0x212c0aa802d10a2 0x21244228329103e 0xb600c802108e6 0xb401bc4eb1239)))))) (q (q (q (q (q (w 0x772016c021108a 0xb403c405b847a 0x20b45a7402d8042 0x2e142e78761168e) (w 0xc1c19186a1064a 0x8143c0406982aa 0xc1c03488431736 0x5542e98c0d1256)) (q (w 0x2ae2034c5e30caa 0x178c19b830701ba 0xb4034885105a2 0x52c0108019108a) (w 0x210c4678021108a 0x8400c8845005a 0xb40108d9c805b 0xb401b8844805b))) (q (q (w 0x28b44ca402d8042 0xb40108851006f 0xc02040798cb2 0x258419b89cd047a) (w 0x8440f884b0286 0x200c0fd82d10032 0xe03c802d02aa 0x50c28081c712c1)) (q (w 0x1e400c82d11812 0xe00180211086 0x19640ff850f0c99 0x35740408c5280f3) (w 0x332040c2450f52 0x1e844698041016e 0x207c425801f0f02 0x1e40a18851162a)))) (q (q (q (w 0x55400c80210006 0x212c0404085805a 0x20600c8021103e 0x2fc22482a50001) (w 0x63437586ef0d6a 0x357c0118049108e 0x1d8412b80f1186a 0x207c4258ac50102)) (q (w 0x644248b15005a 0x189c04280211086 0xc03c88510286 0x60108155005a) (w 0xf6c0788bb10b71 0x144c28788430d62 0x50c00084eb0a2a 0xb4010884b1092))) (q (q (w 0xde32c80368003 0x1d8411d843d09cd 0x1aa418387a90676 0x21442f186590032) (w 0x50c0168001006e 0x2fdc36640018042 0x357c42e80230082 0x210c58a80f1186a)) (q (w 0x50c00084eb0a26 0x212c01b88510006 0x640168021103e 0x21340cb805a8003) (w 0x2144168800382b6 0x207c42580ab00d2 0x162c4238c011086 0x6400085891092))))) (q (q (q (q (w 0x79c00940238042 0x2112016c5e3136e 0x2bc41c1802d0046 0x16242c58849108e) (w 0x601080190002 0x234c0858c9b00e9 0x1e046198475028a 0x26cc10288470bb2)) (q (w 0x207c4258155045e 0xc7c32c8019108a 0x8e01080011016 0x19c42380ef102d) (w 0x1d841ed8b3b1a96 0x17a433d83a30026 0x1aa4353825505e6 0x196400c81550c4e))) (q (q (w 0x514000880b063e 0x1e040a289af0042 0x211401188510ff2 0x202c42487fd0042) (w 0x210a00cc0210002 0x6601080191b3a 0x440581550715 0x202a00cc0190042)) (q (w 0x400c8023801e 0x131400940018042 0x3200cc4d70122 0x4600d8011002e) (w 0x23a200bcb250f21 0x6e00884c709b2 0x6c13689090e09 0x121c29e84070ea2)))) (q (q (q (w 0x125400a86f9171e 0x18cc00c844d0cae 0x2b440d40218022 0x5e00b886e805b) (w 0x209c40781270f09 0x10ec03e80ad129e 0x6c1b580710772 0x2e3c2438c2b02b2)) (q (w 0x113432b80e1092a 0xa2423980a30002 0x1dea01bc00103fa 0x1063fc87870462) (w 0x244416e82bf0d6d 0xc447480b50072 0x328c30c867b08e2 0x5c02082e5063e))) (q (q (w 0x3a40ac801b06d6 0x2a345c784871856 0x195c24a88c3002a 0x400c8037089a) (w 0x2a1c01040178022 0x40fe80170002 0x6616889c2802f 0x5a010c3870d8d)) (q (w 0x232201bc145135e 0x244400d805d00e6 0xdc24a80e10332 0x146428b80130a26) (w 0xa5200dc001002e 0x4c000849509b2 0x144c01b85190a2e 0x13a00dc01b002e)))))))) (q (q (q (q (q (q (q (w 0xdc24a801b03ee 0x400b85130a32 0x6e1e382e2802f 0xde4ce8c4b11bd) (w 0x14ec2c685c703dd 0x10626a88668073 0x23a2024c0ad1031 0x1f4443c404f822a)) (q (w 0x1364263801280b7 0x17e038805e80d3 0x1ce16482db0dd5 0x187a03cc8c300d1) (w 0x1c41b583d10702 0x2444212407d94ba 0x42c074805d151a 0x125460c88950d82))) (q (q (w 0x197c060881902b6 0x2040f2884e8103 0x3840608819059e 0x35426c804e8103) (w 0x29cc4f4800d091a 0x113424a807d0cbe 0x13e00880810f1e 0x2484449820507c1)) (q (w 0x56c027884f00fb 0x21b4040878f1032 0x2de46c4404f815a 0x125422680e90cbe) (w 0x2de45bd89e88103 0x197c2628d8911d2 0x404033876d0876 0x544226804f0102)))) (q (q (q (w 0x135c24a80c110da 0x30423c80110f1e 0x2de460840818f1e 0x113424a865f151a) (w 0xec402e8100810b 0x29741b58381084e 0x51404280e913d2 0x204436849500f2)) (q (w 0xeac51881cc8123 0x17444185370312 0xebc30f80210b06 0xdac1e88381084e) (w 0x61404289e914ba 0x1e426d88791126 0x20dc4448015092a 0x20404880b9018a))) (q (q (w 0x310c43c4021809e 0x195c03b8e1500f3 0x32440c8b3d112a 0x13c4368c3b1126) (w 0x97c0088021109e 0x1de010884f0192 0x1a1c30988010fd9 0x206064845f08c6)) (q (w 0x32417b825900f1 0x3244b4808080f3 0x353c0c0876c8103 0xafc53688950192) (w 0x206403c88930f36 0x84427886d009e 0x1f2027c0770f1e 0x1dc3c7804f02b6))))) (q (q (q (q (w 0x864368021109e 0x181c21285cb0dc9 0x13e00885a11676 0x126424781a90025) (w 0x1e600881f880ef 0xc9203ec01105cd 0x4432440858022 0x25e00888e88123)) (q (w 0x376a050c0111a09 0x444a840a58022 0x33e0088626819b 0xc0a068c011137d) (w 0x4414c40d58022 0x39e00883a481bb 0x64a075c0111005 0x4412840ef8022))) (q (q (w 0x44e008829e81ef 0x86208ac01102ed 0x4402841198022 0x19c06081008023) (w 0x59403b876d01d2 0x1a5c58382b70b92 0x29432f813b086e 0x8440c8049022e)) (q (w 0x95402740518b42 0x10dc028889501d6 0x1e3c02d88190042 0x206402485811126) (w 0x58c45a404f8042 0x8440c804f00a3 0x156421c8082809f 0xdb40cd803f0772)))) (q (q (q (w 0xa3201fc25300e2 0x16e2608c07012e 0x228c02d825b02cd 0x1264027832901c2) (w 0x250c07340838042 0x213c064827f02fa 0xfc010843703fa 0x38416780e50932)) (q (w 0x13c01081fd0f1e 0x224c16788b2807f 0x20e027878f0106 0x3403b828f00bd) (w 0x3ac61582210e2e 0x195c28987b10712 0x38401f8083112a 0x840fe8499086e))) (q (q (w 0xfc26a8020807f 0x17c4a6889280bf 0x13c01f801f112a 0x2942f940218042) (w 0x168408b88f5045a 0x26a01fc4371aee 0x6fc010405f84ae 0x4a010c04f0652)) (q (w 0xa7401040138996 0x13c536881c809f 0x1dec00c8408809f 0x2044215836f09a6) (w 0x203c0fe84591016 0x3e42398175009e 0xa7424e85a90242 0x2bbc29340198042)))))) (q (q (q (q (q (w 0x24846ff404f82b6 0x242428e404f809e 0x340b88b7904e2 0x30643c8873f152e) (w 0x18ec28f8651112e 0x20e226849d14e6 0xb44632868510f9 0x3e400a853d0106)) (q (w 0x484027836f0242 0x7f44598870809f 0x20e09081cf05a2 0x214a04dc9211089) (w 0x11644a6887d138a 0x73c16880830136 0x48400c836f009e 0x310c1b740198042))) (q (q (w 0xa7440588110192 0x16a424e8e0d11f6 0x21ea027c0210032 0x20e42887ad1886) (w 0xb441198685108d 0x11cc027836f0106 0x16a470688fb0242 0x13e0108019093a)) (q (w 0x13c0e7809b101d 0x16a447d829d0242 0x66010801907ca 0x6442f83291b19) (w 0x2cec6b587f08043 0xafc48388790b42 0x1f2027c34501ee 0x9741d18603046e)))) (q (q (q (w 0x27403f82170142 0x10ec12e815f013e 0x424629805d0eda 0x54671878f09b6) (w 0x3c440c82b3109e 0x12400c885f028a 0x64671885e80fb 0x1db40a082b280ff)) (q (w 0xc7c5c5804f04ba 0x213c0648a09112a 0x1fc3c784cf02c6 0x21b400c885f0092) (w 0x82024c81900fa 0x86024878f0182 0x217c65d84cd0751 0x684449404f8032))) (q (q (w 0x13e024878f009e 0x213a02cc01900b1 0x16443684cf04ce 0x13e00c885f009e) (w 0x6442f8c350091 0x56c027852680b3 0x133c43640498092 0x164064884f0092)) (q (w 0xc1443040218042 0x1c4036800c8093 0x211c2068852809f 0x644b64059894a) (w 0xdbc010407d8042 0x84255884280ff 0x100403e40838032 0x64024808308b6))))) (q (q (q (q (w 0x5443e40498042 0x20e255802080fb 0x6440581b905c1 0x8414e80490106) (w 0x12427a891d0137 0xa74504880a813b 0x27e04180490042 0x1672050ca1d05c1)) (q (w 0x21142528453143a 0x194c02480190b52 0x27c04e80830042 0x20e04f80490142) (w 0x2db42f489550109 0x2f1c1188896810b 0x20c03f885300fa 0x17b404d80210ca6))) (q (q (w 0xaf4293407d8042 0x26c28f815b00fa 0x58447f409d8092 0x19c4f983b70ec2) (w 0xb440458c0900ba 0x16469181850b3a 0x16a442284a5086e 0x6404e807d10a6)) (q (w 0x20c010807f0092 0x26c0248ceb0136 0x8618c88848033 0x1263c881110f05) (w 0x207a02cc5811019 0x62c428407d96ba 0x159c026856880ff 0x16602c8860809b)))) (q (q (q (w 0x20e06484cd10a5 0x11cc3258111112d 0x26e65a827a8117 0x42c08381290255) (w 0x27e4b4869a813b 0x286443801710b1 0x218201cc63f0071 0x21a2052c897002e)) (q (w 0x209a072c5af181e 0x5c40640f78696 0x40605680f9903a 0x42642a801710e1) (w 0x289a056c0ad101d 0x21c208ec5dd062a 0x223a017c019005e 0x20fa08fc85b002e))) (q (q (w 0x20a090c823002e 0x21ba041c019002e 0x5ac04d41279476 0x20c017409b85b6) (w 0x32041c019014a 0x32cc01a41298516 0x4ae334801914ea 0x10644280410f11)) (q (w 0x4b613082c704f5 0x4c608280430215 0x211202cc05910a9 0x1604438413380fe) (w 0x4d60528059002e 0x121c1db8455009d 0x196c24c8437049a 0x215a09bc3870536))))))) (q (q (q (q (q (q (w 0x2b3209cc87d002e 0x15440941478286 0x154406414b910a 0x45c1068bd2829b) (w 0x12640fe8437026e 0x52c14d8387015a 0x6434b8a6d00b2 0x2ca08bc0190202)) (q (w 0x16c3c281b7024a 0x54614d89390476 0x2640db806d0175 0x4bc0a8886f03fa) (w 0x135442a406d8536 0x10403688610f06 0x1b608b812f1c5e 0x251c09280b30f25))) (q (q (w 0xa6c00b865b036e 0x2eda059c0190142 0x4606830704de 0x28419480b310c6) (w 0x1746b740b38032 0x5c0418099014e 0x20e00c80a5005e 0x218c00081e104e5)) (q (w 0xa6c059802f0106 0xca403680a1014a 0xbe0518019022e 0x2d740278113103d) (w 0x2f2c411838713ce 0x5c0a5404f905e 0x38bc020406d8032 0x2a1a020c06d025e)))) (q (q (q (w 0x154405406d8292 0x6400b80548107 0xbe027802e8133 0xb2027c9af150d) (w 0xb600c802f02f6 0x29e0db88f700d1 0x1674016812f0092 0x6940bc817b0042)) (q (w 0xb600c802f08e6 0x125408980711405 0x20bc020402f958e 0x48a020c4730146) (w 0x1c60a18a450262 0x3a40368be31b65 0x2c12036cac703fa 0xe42cb843709a2))) (q (q (w 0x4cc04c880f0932 0x2661c3806d14da 0x36ca027c15b009d 0x7f40278827025e) (w 0x262027c4730146 0x2112059c0411c5e 0x50c3a440bb9142 0x4bc06d80bb0227)) (q (w 0x13c03e84730146 0x2ee06480ba822f 0x1f409780b3022e 0xb40208099009e) (w 0x207203ec4730146 0x26600c801700aa 0x280c01884c50c3d 0x2b1c24a864101a2))))) (q (q (q (q (w 0xc61c38019002e 0x198403e82a30131 0x204203ec019005a 0x81c6c1809980aa) (w 0x20c064803904fe 0x5fc00c801700da 0x13c42680ba8073 0xb341208acb0bf2)) (q (w 0x1f401680410072 0x214c0648aca8073 0x28402a80f90062 0x6400b84730072) (w 0x2dea018c02d00fa 0x352c62b876f083a 0x12540748a9710de 0x2941c38ac703fa))) (q (q (w 0x24a01cc01908e6 0x10600c801715de 0x104027c00f10dd 0x1c4018881b0032) (w 0x29401c88510192 0xc441d888d110a 0xc6016801908e6 0x371c01cc6970299)) (q (w 0x10600c80310042 0x216c09784d50f05 0x10471788551046 0x6401880211b8e) (w 0x19042cb80ee8083 0x646e388630002 0x6401880210082 0x266c10f86f28083)))) (q (q (q (w 0x6ac617803504c2 0x165c00a855f10f6 0x642ce888d1a9e 0x149a01ac86109ea) (w 0x6142c581cd01fe 0x542af887b0356 0xb427a80350b2e 0xc4430859d0042)) (q (w 0x49a01ac0410032 0x218440d8035001e 0x240c00c80310082 0xd6018804110c2) (w 0xc401085970199 0x206c01a88970032 0xcac5f640218082 0x1aec371801d0366))) (q (q (w 0x21ec0c2858b1536 0x56c6af89cd002a 0x1674446883b005a 0x64018804110c2) (w 0x133c093401d8042 0x840978049003a 0x20ec44688610b3a 0x7600c80310082)) (q (w 0x3e2010c055100d 0x6400b8a6d00aa 0xc60648094805b 0x26401ac5c7118a) (w 0xb401c80188083 0x20a016c02d02ba 0xb417081110002 0x694051402d8032)))))) (q (q (q (q (q (w 0x14dc552802a8073 0x1f6717802c80db 0x1e4c26d82a110a5 0xe403e8121025e) (w 0x56c00c8473002e 0x69442d4083805a 0x4bc26d80488127 0x32a024c0190126)) (q (w 0x208c02440958002 0x20c03e80950222 0xca40df802d0032 0xb600c8661005a) (w 0x640fe8055101d 0x343c4c840498d2e 0x6c202ac0c9118a 0x142c478869f062a))) (q (q (w 0x1c6402a802b0bb6 0x1aec35986db0dc6 0x42c0988027148a 0x4ec015c0190192) (w 0x1f6024813308e6 0x3242c185850081 0x53c36d40418032 0x38401a405580aa)) (q (w 0x1a5c00c80c90132 0x12c071846c806b 0x1d92041c0190192 0x45402d86050876) (w 0x6c1e585d9054e 0x14dc0708be91522 0x177418a809e8037 0xd414180830036)))) (q (q (q (w 0x10403e802b0282 0x4cc06484730d2e 0x6e23980a30092 0x16407d811100fd) (w 0x2d74099402b863a 0x6401580490036 0x1bbc2ee85688037 0x2f422f86bb0c1e)) (q (w 0x42c09889cd00ea 0x1624064812d1936 0x4cc01c813b0032 0x6400d802b0092) (w 0x32417181e4806b 0x6b418a8dba8083 0xc202cc5890bba 0x98404c85a10b8e))) (q (q (w 0x1a5c242817f0082 0x4cc01c803500b2 0x6c00c802b0092 0x9fc13083ca8063) (w 0xd40188185185e 0x12409980c90072 0x6c2c480590056 0x6434b80210032)) (q (w 0x6c09a80f88037 0x6e00c802b08e6 0x42c03182471271 0x2f842ed837c8043) (w 0x50c010402b809a 0x28c06d86e70dea 0x27bc712856c8043 0x184413186bb0096))))) (q (q (q (q (w 0x1ae436980211a7a 0x8606d80a30dde 0x8601082eb1271 0x1b7c377871d0055) (w 0x11cc010402b8dce 0x92c43240318036 0x6c41a80311142 0x41c022846c8063)) (q (w 0x15040158abb0096 0x6c23980a301b6 0x153201ac5370032 0x9dc3898bc91b7a) (w 0x3145fd853719a2 0x11cc0518031006a 0xc600e802d0036 0xaa01ac21d1271))) (q (q (w 0x8429b80830a82 0xc4064802181ea 0x6c23980a3006a 0x2282015c01d005a) (w 0x6c00c831d106a 0x32401a80208063 0xc7401880fb0043 0x6c00c802b0126)) (q (w 0x4ba015c01d005a 0x64016801b0072 0xbbc4224031803a 0xc40fe860a806b) (w 0xac0168561006a 0x152018c01d0032 0x41408580270086 0xc401ac1430192)))) (q (q (q (w 0xac2c2802d0036 0xd0a018c01d0032 0x4340888a7b09aa 0x1614018831d015e) (w 0xb400d80190056 0x7f440f402b803a 0x5e45ae88271046 0x6fc01540318032)) (q (w 0xc400d83290cc2 0xae00c801d005a 0x5c43881fd10a5 0x10425980948083) (w 0x135443840438032 0x47c09780010f26 0xac021845b05c2 0x74016801b0062))) (q (q (w 0x13c00c401b8032 0x2184481802b9036 0x29b4428886f03fa 0x161401a402d8036) (w 0x223441d802b0042 0x62010c01905c2 0x3240108071047e 0x74536886f005a)) (q (w 0x7600d888d1076 0x6c00e81e30149 0x338c13240218032 0x440d827302c6) (w 0x222015c86f0032 0x84437802b025e 0x225c000888d1076 0x6400d801d014a))))))))) (q (q (q (q (q (q (q (w 0x1e4c00b87828037 0x645368100803b 0xae05384008043 0xac00b802f10a5) (w 0x28400e80211242 0x29b400c801b0ff2 0xae0008852802f 0x1b200bc1e3002d)) (q (w 0x1c7436f80290b0a 0x87c3f286ef0dce 0x2244253884d032e 0x8419482d102b6) (w 0x5e00c80170036 0x5a010c8ad0065 0x654406401783c6 0x4dc406402990aa))) (q (q (w 0x2b4016c00f1026 0x202a017c0170032 0xc6007880d03fa 0xddc4c7846d031d) (w 0x295c4f983b706b2 0x10dc070805d004e 0x1b8404e80190192 0x12640f986eb0dae)) (q (w 0x32404d8029023a 0x198401780ad0062 0x9e00b801b0032 0x9c07c800f0211) (w 0x9e05180170032 0x1d2c35d837b0895 0xbe37886ef0a8a 0xce00784cf0ef5)))) (q (q (q (w 0x6405680fb0046 0x9e00b802719c6 0x3c40cb8b6b0f69 0x129c1688143158a) (w 0x9c05c80c50652 0xd60138c350036 0x10e00e84cf0055 0x116013894d0035)) (q (w 0x32401a80190086 0x253408440438182 0x5c00d80190086 0x4a021c035004e) (w 0x38400a8795097e 0x4e34181fd10c6 0x26c3dd8a51066d 0x214c0a182d1020a))) (q (q (w 0x42400980498002 0x10c022811f0242 0x6400b8027006a 0x3c40640138036) (w 0x644a68030802f 0x204c08e80f2804f 0x174032806115ca 0x32404d8499013a)) (q (w 0x28c00c800f086e 0x4c4a68017004e 0x153a013c01b0032 0x30bc04e861113c2) (w 0xd600c858b030a 0x186c03489d1041d 0x2d4062895306be 0x16fc3c28711006a))))) (q (q (q (q (w 0x1a140fa8e2d00e6 0x5cc0c2858b0256 0x125422d801510ca 0x28c42a80190cbe) (w 0x26c040403594da 0xd442280c90952 0x6c013801314da 0x2da400a882a804f)) (q (w 0x358401740358032 0xc4c18a8aaf0fae 0x142401088ad0892 0xd40788c3f0d56) (w 0x253401140218cd2 0x6c010801901f6 0x2192010c0270026 0x541eb897b0f72))) (q (q (w 0x21146b08545104a 0x11fc2208313062a 0x29b45d888d1115a 0x3c461f86ab0a12) (w 0x8407b80e50cd2 0x86009801b004e 0x6400a86850271 0x47c16880490047)) (q (w 0x3e2013c0190242 0x9e00c8027001e 0xac0ae82d10045 0x6c01380c90082) (w 0x147c00c80210026 0x29fc56c8d4a8047 0x149c29584fb0e4a 0x273451c81f50b7e)))) (q (q (q (w 0x47c00a81390b16 0x9e0a280190242 0x9c00087fb10a5 0x8c0848019023e) (w 0x84009801b0032 0x8c471680328047 0x6407d802b030a 0x542678786804f)) (q (w 0x6407d802b19c6 0x8c009801b004e 0x20ac00140278042 0x8c400a82d110ca) (w 0x9c01180130036 0x1a1415f81808007 0x1e14407801510ca 0xc0f188710eca))) (q (q (w 0x338c01380210036 0x4c01180f118a6 0x14a402b87328007 0x20cc43484f7028a) (w 0x314c00183c1077e 0x9c011801301e2 0x214c6a688708007 0x9c00180190002)) (q (w 0xa24001c0210046 0x6600187fc8027 0xa5a00dc0030b85 0xc1c8402187be) (w 0x12540fe81e88047 0x2b142b240278006 0x272411e802f986a 0xd600180868067)))))) (q (q (q (q (q (w 0x171c01a82bf176d 0x14ac2778020806b 0x14a010c4f90a4e 0x1bc00640418006) (w 0xc142404380d6 0x12600180d6808b 0x1872025c00301bd 0xc319404d8006)) (q (w 0x14e0018642809f 0x64202ac00304d1 0xc0ce40578006 0x176001819e80b3) (w 0x242031c0030c8d 0xc37440658006 0x1b60018a4e80d3 0x1a42038c0030561))) (q (q (w 0xc6a440738006 0x1f6001836080eb 0xbb2040c00314d1 0xc05540838006) (w 0x226001886a810f 0x34a048c0030369 0xc06c40938006 0x460018010812b)) (q (w 0xfca001c003055d 0x226c51382c505aa 0x25400640999166 0x80456281128137) (w 0x27633483110286 0x213a04fc1cf1125 0x424436402b8056 0x217c0008862814f)))) (q (q (q (w 0x2b607c88188157 0x217c2208caf08bd 0x2d60f1886c8167 0x444298e2f1089) (w 0x2c409f40b9802a 0x2e432f80530d2a 0x14fc45e814317ea 0x54428801110a6)) (q (w 0x2c5401083d280a7 0x19a440f853f108a 0x860098143002a 0x24400680410ec1) (w 0x2c2461583110f52 0x22cc14082d70932 0xac19480211266 0x6c00a801300a6))) (q (q (w 0x74c274806c8043 0x1684300405389fa 0x1b61ed8c27085a 0x1b443385db0e49) (w 0x1e142ec85030992 0x171c161839f1562 0x209c3b28a610226 0x8ec12080a900a6)) (q (w 0xc4441889390f52 0x21c18784730146 0x14e00981430042 0x53c36b806100f9) (w 0x14fc12089230dd6 0x8423980a30026 0x1840d7814e80c3 0x11cc05180131246))))) (q (q (q (q (w 0x8d445440618042 0x17430080791406 0xa9c01a843b00b2 0x9140308c810ee2) (w 0x15411d823d0482 0x11cc051865f0026 0xd62d085c70042 0x2f0450180950081)) (q (w 0x72c03381ab0ee2 0xb4c101801d03a2 0x2e4419e8025060e 0x28c02a8a61006a) (w 0x11cc05085890242 0x54000808714fa 0x2940a180130042 0x962398053014e))) (q (q (w 0x4644980111129 0x39a012c053004a 0xb0c3c884d3000e 0x1ea411d81130ede) (w 0xc4449288310412 0x20ec23980a30286 0x10dc2d080210026 0xd633383b4800f)) (q (w 0x940038697007d 0x401f80a4800f 0x1c0128473002a 0x262003c0070022) (w 0x53c3e687410656 0x1bac36b80570dde 0x1a2c53e84730146 0x1cac58a86690a7e)))) (q (q (q (w 0x4c0a18021061e 0x240348b6e8023 0xc3c37580110013 0x4c0a1872b162a) (w 0x2982008c4730146 0x1bac0088589105e 0x1cac0438b15061e 0x28c00981430042)) (q (w 0x1d6c19d401188e6 0x2c5434c8a61158a 0x28c0108121004b 0x44009814308e6) (w 0x50c0ab4011800e 0x1c41b84730146 0x84401080110026 0x11cc05181430026))) (q (q (w 0x4441b8021000e 0xd7444a40078036 0xac0098087110e 0x38bc42a4011802a) (w 0x542ce8903021a 0x28c04e4021800e 0x240c42140538026 0x15c411805280af)) (q (w 0x8450e8015000e 0x10dc0428d1e8043 0x2cc00a80010b42 0x4400080fd10da) (w 0x54010802b0156 0x202a003c01b000e 0x8600380150032 0x640038a6d101d))))))) (q (q (q (q (q (q (w 0x15e00c881880a7 0x16632f84d300ed 0x314c04a80410eb9 0x1c02c80e901aa) (w 0x10dc24c85a10026 0x118c16f87ec8083 0x16d409d88d312fe 0x206c020877b0186)) (q (w 0x1c29f8019007e 0x1bda01fc0130d2e 0xfc00b40418626 0x840298057000e) (w 0x644094017800e 0x21c010800b0b12 0x5c05a80070026 0x8400c83bc8043))) (q (q (w 0x1c00a801708e6 0x1c00c80ac802f 0x402b4021802e 0x5400b80210022) (w 0x4a003c01b000e 0x56003801180e2 0x5e024804b0019 0x54422802710a9)) (q (w 0x86008880e802b 0x9e18882090225 0x50c413803f9562 0x1c7c1be846c8093) (w 0x31c2a786bd0382 0x1042ef835b0a6e 0x142c28187450e4a 0x24e45228a61004e)))) (q (q (q (w 0x124013c30f14fa 0xc41388650146 0x5471781430026 0x560038021000e) (w 0x1c00a801110d9 0x24c04d40118032 0x4600d8010802b 0x8640c81111035)) (q (w 0x21ea020c1e30021 0x1260038879015e 0x4600880411b31 0x112449e82a506fd) (w 0x42020cd5f01da 0x4f402d40118032 0x1c63c404b81c2 0x30c51f813e80a7))) (q (q (w 0x215c008805300b3 0x1c0394053800e 0x7f4029884680b7 0x1c43d88570022) (w 0xe1c2cb87b080a7 0x1760038499086e 0x14c239801b0091 0x211c04e805a8093)) (q (w 0x16e00c881080a7 0x4426789290f0d 0x21d44158053000e 0x1c02d80070092) (w 0x13401a86948093 0x26420988de806b 0x226c53a84050a06 0x1cac1888925144e))))) (q (q (q (q (w 0x13602486690cda 0x4fc34984291a41 0x14e032824f00ca 0x214202dc5bd0069) (w 0x12e00881fd0096 0x1e3400680430a41 0x16f44408805012e 0x1d8415f803509a2)) (q (w 0x24e43d48bfb0476 0x17442484370622 0x4424c84c103fa 0x440fe88510096) (w 0x50c013803e806b 0x20ec02d854a804f 0xafc0138349069e 0xc4449c8bfb0476))) (q (q (w 0x10dc01a8013004f 0xd602480a30022 0xd401fc58b0025 0x2437540358092) (w 0x24e4562804d14ea 0x124334866d0286 0x279c31781288013 0x165c5ba838701ba)) (q (w 0x22025c4370932 0x4201ac0350146 0x239a018c0350062 0x13640d801100b2) (w 0x13202cc00f0021 0x13601880350032 0x27c424381af1401 0x18542ed84eb087e)))) (q (q (q (w 0x2041558a271136 0x19a408e868b0112 0x14dc0c3810f153a 0x4424c865f0146) (w 0x29c4221800480b7 0x14dc087805b1356 0x28c008804b1026 0xd40098807153a)) (q (w 0x1640188049009a 0x16142c5802c800b 0x1240088035000a 0x9c2668842800b) (w 0x2184008843710b6 0x14024803f0026 0x9c42d8008804f 0xa2004c005101a))) (q (q (w 0x147c00280090652 0x2062002c6610022 0x123c09f400980ea 0xf401d8044804f) (w 0x10dc26880970762 0x1bc02984990982 0x13540b3802713d2 0x18c39084991146)) (q (w 0xca402a851f013e 0x160400440298022 0x147c002809f0052 0xc1442f40098022) (w 0x4428f809f0012 0xf43f74009800a 0xe0415f86fb008a 0x4424c8d1f1166)))))) (q (q (q (q (q (w 0x2c246158015001a 0x2cdc008849900aa 0x206200ac6690622 0x4421b801500a2) (w 0x15a00ac0050012 0x543c7813b124e 0x2600d8009000a 0x24002801b10bd)) (q (w 0x2600c8020800b 0xda00ac0fb00fe 0x142848bb114be 0xa61a68c3e8043) (w 0x82016c5af11a1 0x14dc20981d9021e 0x12401680290cd2 0xcd40b44021800a))) (q (q (w 0x142446887d714be 0x183c0874029800a 0x140108c3f0052 0x240c00240218092) (w 0x1ad401183328053 0x1bac381871f0082 0x42011cd5f0de2 0x460148005002a)) (q (w 0x44024858b0041 0x240c40c40118026 0x6c00280110032 0x146438474800b) (w 0x14c452987c08023 0x78c0384015893e 0x2252010c0070026 0x87c01740298036)))) (q (q (q (w 0x133c3c98bf71392 0x20740a18b151abe 0x20fc447808b001e 0x4c00281fd10c6) (w 0x1401088710052 0xb60ef886c8053 0x4c2c5818d0021 0x440e1808c8023)) (q (w 0x1d0c38a80130b16 0xc60c686e70de2 0xc4011823d028d 0x4c58a8c09158a) (w 0x209c434811b0047 0x50c4328003024e 0x840848019101e 0xe00380050026))) (q (q (w 0x357c00180330f09 0x49c4078143162a 0x8443488270212 0xe00980050032) (w 0x1c00982bb00e1 0xc62f680568043 0xc01880210059 0x40a001c029009e)) (q (w 0x6bc0e28af3017e 0x21643a180110356 0x90449181190dce 0xcf4183830d0612) (w 0x4840a180550f42 0x1c00988570146 0xca41ce8783000a 0xcea008c005014a))))) (q (q (q (q (w 0x25dc6408337183e 0x323461a80b7017e 0x357c0bc80390f22 0x8a010c0130286) (w 0x1e1c3c580130b16 0xba011c0070efa 0x2724533823d16d6 0x357c078802305ae)) (q (w 0x440108013162a 0x133c266814303fa 0x112008c0290006 0x17a43018213042a) (w 0x34b406787c104ae 0x6c02a804f0996 0x1c0b64021886e 0x8400b806b002a))) (q (q (w 0x9cc26781670022 0xca400180290036 0x33c12b84e68023 0x59c46b85150bd2) (w 0x133c007800904e6 0x44018815d086e 0xa40fe86590036 0xaa001c0050006)) (q (w 0xe00280030036 0x1c0028071014d 0x116c00140098026 0x162c0058008801f) (w 0x14001889510fa 0x225a008c0070026 0x20fc44784d5004a 0x1400180130286)))) (q (q (q (w 0x3a401380a4802b 0x345400e86c1008e 0x21f42c5800b002a 0x1c0098003000a) (w 0x162c00580ab0022 0x4c43e881d112a 0x1c002800f0006 0x2415d88188017)) (q (w 0x3c005800110da 0x1ec021805e8013 0x7ac5ce8167011e 0x20c00f80eb0346) (w 0x3432b8001086e 0x2c2898b091856 0x3600780090932 0x5842698d2d0a65))) (q (q (w 0x4a008c00f0002 0xeb43ca40138742 0x40678d1f0866 0x1c21b801102c2) (w 0x102c008852d001e 0x2ac21b83a90026 0x16002800f0002 0x3400280b30005)) (w 0x3c00580010012 0x190036 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h91 h92 h100 h110 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4047,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u120 Z2908 120)⟩,⟨⟨Z292,Z4149,Z292,Z292⟩,(R u92 Z1325 92),Z2201,Z3155⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1549,(R u15 Z2395 15),Z3560⟩,⟨Z896,(R u100 Z1796 100),Z2646,Z3950⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u21 Z1133 21),Z2026,(R u121 Z2935 121)⟩,⟨Z406,(R u92 Z1431 92),Z2261,Z3257⟩,⟨(R (R Z697 u46 46) u142 142),Z1588,Z2444,Z3661⟩,⟨Z930,(R u100 Z1851 100),(R u120 (R u100 Z2685 100) 120),Z3989⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,Z1193,(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨(R u12 Z471 12),Z1501,(R u110 Z2358 110),Z3351⟩,⟨(R u15 (R u12 Z782 12) 15),(R u92 Z1643 92),Z2547,Z3817⟩,⟨Z990,(R u37 Z1880 37),Z2771,Z4007⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4131,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨(R Z506 u76 76),Z1521,(R u110 Z2377 110),Z3501⟩,⟨Z818,(R Z1735 u36 36),Z2594,Z3907⟩,⟨(R u21 Z1048 21),(R u37 Z1909 37),(R Z2830 u56 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4066,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R u57 Z2923 57)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,(R u92 (R u91 Z1370 91) 92),Z2218,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u15 Z1556 15),(R u15 Z2401 15),Z3610⟩,⟨Z901,(R u100 Z1800 100),Z2656,Z3954⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u121 Z2939 121)⟩,⟨(R u1 Z421 1),(R u21 Z1449 21),Z2276,(R Z3261 u128 128)⟩,⟨(R u15 Z730 15),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z934,(R u100 Z1857 100),(R u120 (R u100 Z2690 100) 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1206 u56 56),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨(R u12 Z475 12),Z1507,(R u110 Z2365 110),Z3388⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1666 1) 37),Z2560,Z3824⟩,⟨Z1002,(R u101 Z1890 101),(R u120 Z2791 120),Z4013⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4135,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 (R u91 Z1265 91) 121),(R u110 Z2156 110),(R u57 Z3106 57)⟩,⟨Z512,Z1530,(R u110 Z2381 110),Z3519⟩,⟨(R (R Z825 u76 76) u79 79),(R u100 Z1752 100),(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u120 Z2840 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z353,Z4161,Z353,Z353⟩,(R u91 Z1384 91),Z2222,(R u110 Z3192 110)⟩,⟨Z625,(R u15 Z1563 15),Z2413,Z3635⟩,⟨Z908,Z1811,(R u100 Z2676 100),Z3959⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2943 121)⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),(R u110 (R u101 Z2307 101) 110),Z3318⟩,⟨(R u15 Z743 15),Z1620,(R u110 Z2476 110),Z3694⟩,⟨(R Z957 u27 27),(R u100 Z1866 100),(R u37 (R u21 Z2719 21) 37),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨Z484,Z1513,(R u110 Z2369 110),Z3447⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2795 120),Z4017⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4140,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 (R u91 Z1277 91) 121),Z2167,(R u57 Z3118 57)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1539,(R u15 Z2386 15),Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2627,Z3917⟩,⟨(R u85 Z1064 85),(R u110 (R u101 Z1940 101) 110),Z2850,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨Z400,(R u92 (R u91 Z1424 91) 92),(R u100 Z2254 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z666 u69 69) u79 79),(R u91 Z1580 91),Z2425,Z3644⟩,⟨Z924,(R u100 Z1847 100),(R u120 Z2680 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u100 Z2055 100),(R u121 Z2974 121)⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),(R u101 Z2316 101),Z3323⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),Z2511,Z3773⟩,⟨(R u91 Z980 91),(R u100 Z1870 100),(R u101 (R u85 Z2745 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1226 120),Z2112,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z502,Z1517,(R u110 Z2373 110),Z3493⟩,⟨(R u12 Z795 12),Z1712,Z2590,Z3899⟩,⟨Z1027,(R u101 (R Z1904 u69 69) 101),Z2806,Z4023⟩⟩,⟨⟨⟨Z284,Z4145,Z284,Z284⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1543,Z2390,Z3553⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2641,Z3944⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u120 Z2889 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1081 21),(R u37 Z1971 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z297 u69 69),Z4151,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1328 92),Z2209,Z3158⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1551,(R u15 Z2398 15),Z3598⟩,⟨Z897,(R u100 Z1797 100),Z2647,Z3951⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2936 121)⟩,⟨(R u1 Z408 1),(R u92 Z1438 92),(R u100 Z2263 100),(R Z3258 u128 128)⟩,⟨(R u110 Z701 110),(R u91 Z1592 91),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3663⟩,⟨Z931,(R u100 Z1852 100),(R u120 Z2686 120),Z3990⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4114,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨(R u12 Z472 12),Z1503,(R u110 Z2359 110),Z3353⟩,⟨(R u15 (R u12 Z783 12) 15),(R u92 Z1649 92),Z2551,Z3820⟩,⟨Z992,(R u37 Z1885 37),(R Z2776 u56 56),Z4008⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4132,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1245 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u92 Z3094 92)⟩,⟨(R Z507 u76 76),Z1524,(R u110 Z2378 110),Z3505⟩,⟨Z819,(R u100 Z1749 100),Z2600,Z3908⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u120 Z2837 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4157,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u92 (R u91 Z1372 91) 92),Z2219,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1557,(R u15 Z2402 15),Z3613⟩,⟨Z903,(R u100 Z1801 100),Z2662,Z3955⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),Z2046,(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨(R u15 Z731 15),Z1608,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3689⟩,⟨Z936,(R u100 Z1861 100),(R u120 (R u100 Z2692 100) 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1215 120),Z2086,Z2998⟩,⟨Z477,Z1510,(R u110 Z2366 110),Z3412⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2792 120),Z4014⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4136,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1268 121),(R u110 Z2160 110),(R u57 Z3111 57)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1532,Z2382,Z3521⟩,⟨Z830,(R u100 Z1753 100),(R Z2617 u179 179),Z3913⟩,⟨(R u85 Z1060 85),(R u110 (R u101 Z1936 101) 110),(R u120 Z2841 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z369,Z4165,Z369,Z369⟩,(R u91 Z1393 91),Z2250,(R u110 Z3204 110)⟩,⟨(R Z643 u5 5),(R u15 Z1569 15),Z2414,Z3639⟩,⟨Z921,Z1817,Z2677,Z3960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u100 Z2050 100),(R u121 Z2944 121)⟩,⟨Z455,(R u21 Z1462 21),(R u110 (R u101 Z2310 101) 110),Z3319⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1627 u28 28) u160 160),(R Z2486 u128 128),Z3696⟩,⟨(R Z962 u27 27),(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z491,Z1514,(R u110 Z2370 110),Z3488⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),Z2574,Z3872⟩,⟨(R u92 Z1017 92),(R u101 Z1896 101),Z2796,Z4019⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4141,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1280 121),Z2170,Z3129⟩,⟨(R u12 Z521 12),Z1540,Z2387,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2630,Z3941⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),Z2858,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2009,(R u121 Z2932 121)⟩,⟨Z402,(R u92 (R u91 Z1425 91) 92),Z2255,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1583,(R Z2430 u79 79),Z3645⟩,⟨Z925,(R u100 Z1848 100),(R u100 Z2681 100),Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u120 (R u100 Z2056 100) 120),(R u121 Z2975 121)⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),(R u101 Z2317 101),Z3325⟩,⟨(R u15 (R u12 Z778 12) 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3810⟩,⟨(R u91 Z982 91),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1227 120),Z2117,(R u121 Z3039 121)⟩,⟨Z503,Z1518,(R u110 Z2374 110),Z3495⟩,⟨(R u12 Z796 12),Z1729,Z2591,Z3901⟩,⟨(R u92 Z1029 92),Z1905,Z2823,Z4024⟩⟩,⟨⟨⟨Z285,Z4146,Z285,Z285⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u12 Z566 12),Z1544,(R u15 Z2391 15),Z3555⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2642,Z3946⟩,⟨Z1076,(R u37 Z1961 37),(R u120 Z2901 120),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4152,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1339,Z2214,Z3167⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1552,Z2399,Z3599⟩,⟨Z898,(R u100 Z1798 100),Z2649,Z3952⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u100 Z2042 100),(R u121 Z2937 121)⟩,⟨(R u1 Z411 1),(R u92 (R Z1446 u76 76) 92),(R u100 Z2266 100),(R Z3259 u128 128)⟩,⟨(R u110 Z712 110),(R u91 Z1597 91),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3665⟩,⟨Z932,(R u100 Z1854 100),(R u100 Z2687 100),Z3991⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4115,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨(R u12 Z473 12),Z1504,(R u110 Z2361 110),Z3373⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1656 u128 128),Z2553,Z3821⟩,⟨Z995,(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56),Z4011⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4133,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1254 57),(R u110 Z2144 110),(R Z3099 u128 128)⟩,⟨(R Z508 u76 76),Z1525,(R u110 Z2379 110),Z3506⟩,⟨Z823,(R u100 Z1750 100),Z2610,Z3909⟩,⟨(R u21 Z1052 21),(R u37 Z1912 37),(R u120 Z2838 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4158,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u92 (R u91 Z1373 91) 92),Z2220,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u15 Z621 15),(R u15 Z1561 15),Z2409,Z3632⟩,⟨Z904,Z1808,(R u120 Z2674 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u121 Z2941 121)⟩,⟨(R u65 Z440 65),(R u21 Z1455 21),(R (R Z2299 u46 46) u173 173),Z3263⟩,⟨(R u15 Z734 15),Z1609,(R u110 Z2462 110),Z3690⟩,⟨Z943,(R u100 Z1864 100),(R u37 (R u21 Z2710 21) 37),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1217 120),(R u121 Z2093 121),(R u121 Z3026 121)⟩,⟨Z478,Z1511,(R u110 Z2367 110),Z3417⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2793 120),Z4015⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4138,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1271 121),(R u110 Z2161 110),(R u57 Z3112 57)⟩,⟨(R u12 Z516 12),Z1533,Z2383,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1754 100),(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),(R u120 Z2842 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z384,Z4166,Z384,Z384⟩,(R u92 (R u91 Z1421 91) 92),(R u100 Z2251 100),(R Z3206 u128 128)⟩,⟨Z651,(R u15 Z1573 15),Z2416,Z3641⟩,⟨Z922,(R u100 Z1845 100),(R u120 Z2678 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u120 Z2051 120),(R u121 Z2945 121)⟩,⟨Z459,(R u85 Z1475 85),(R u110 (R u101 Z2311 101) 110),Z3321⟩,⟨(R (R u15 Z747 15) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2488,Z3699⟩,⟨Z969,(R u100 Z1868 100),(R u101 (R u85 Z2736 85) 101),Z4001⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1223 120),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z492,Z1515,(R u110 Z2371 110),Z3489⟩,⟨Z793,(R u101 (R u65 Z1703 65) 101),Z2588,Z3896⟩,⟨(R u92 Z1020 92),(R u101 Z1898 101),Z2797,Z4020⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4142,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1288,Z2181,(R u121 Z3132 121)⟩,⟨(R u91 Z554 91),Z1541,Z2388,Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,Z2636,Z3942⟩,⟨(R u85 Z1066 85),Z1958,(R u120 Z2886 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2011,(R u121 Z2933 121)⟩,⟨Z404,(R u92 (R u91 Z1427 91) 92),(R u100 Z2257 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z674,(R u91 Z1584 91),(R Z2432 u79 79),Z3649⟩,⟨Z927,(R u100 Z1849 100),(R u100 Z2683 100),Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u120 Z2057 120),(R u121 Z2976 121)⟩,⟨Z469,Z1496,(R u101 Z2320 101),Z3327⟩,⟨(R u15 Z780 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2537,Z3811⟩,⟨Z985,(R u37 Z1875 37),Z2753,Z4005⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,(R u120 Z1228 120),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z504,Z1519,(R u110 Z2375 110),Z3496⟩,⟨Z797,Z1732,Z2592,Z3903⟩,⟨Z1038,(R u37 Z1906 37),Z2824,Z4025⟩⟩,⟨⟨⟨Z286,Z4147,Z286,Z286⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u12 Z567 12),Z1545,(R u15 Z2392 15),Z3557⟩,⟨Z883,(R Z1787 u36 36),Z2644,Z3947⟩,⟨(R u21 Z1077 21),(R u37 Z1962 37),(R (R u120 Z2906 120) u128 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4065,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1085 21),(R u37 Z1974 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z333,Z4153,Z333,Z333⟩,(R u92 (R u91 Z1368 91) 92),Z2217,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1553,(R u15 Z2400 15),Z3602⟩,⟨Z899,(R u100 Z1799 100),Z2651,Z3953⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z2938 121)⟩,⟨(R u1 Z414 1),Z1447,(R Z2272 u76 76),(R Z3260 u128 128)⟩,⟨(R u15 Z727 15),(R Z1603 u79 79),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3668⟩,⟨Z933,(R u100 Z1855 100),(R u100 Z2689 100),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨(R u12 Z474 12),Z1506,(R u110 Z2362 110),Z3385⟩,⟨(R u15 Z785 15),Z1659,Z2557,Z3823⟩,⟨Z1001,(R u101 Z1889 101),(R u120 Z2790 120),Z4012⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4134,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1256 u27 27),(R u110 Z2154 110),Z3105⟩,⟨(R Z511 u76 76),Z1529,(R u110 Z2380 110),Z3517⟩,⟨(R (R Z824 u76 76) u79 79),(R u100 Z1751 100),(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R u21 Z1057 21),(R u110 (R u101 Z1933 101) 110),(R u120 Z2839 120),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4160,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R u91 Z1375 91) 92),Z2221,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z622 15),Z1562,Z2411,Z3633⟩,⟨Z906,Z1809,Z2675,Z3958⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4089,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1166 85),(R u100 Z2048 100),(R u121 Z2942 121)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u110 (R u101 Z2304 101) 110),Z3317⟩,⟨(R u15 Z737 15),Z1614,(R u110 Z2465 110),Z3691⟩,⟨Z946,(R u100 Z1865 100),(R u37 (R u21 Z2716 21) 37),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1218 120),(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨Z479,Z1512,(R u110 Z2368 110),Z3418⟩,⟨(R u12 Z789 12),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R u120 Z2794 120),Z4016⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4139,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2163,(R u57 Z3117 57)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1536,Z2385,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,(R (R Z2620 u59 59) u179 179),Z3916⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z1939 101) 110),Z2849,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨Z396,Z4167,Z396,Z396⟩,(R u92 (R u91 Z1422 91) 92),Z2252,Z3211⟩,⟨Z654,(R Z1575 u27 27),Z2420,Z3642⟩,⟨Z923,(R u100 Z1846 100),(R u120 (R u100 Z2679 100) 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4097,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2973 121)⟩,⟨(R u12 Z460 12),(R u85 Z1487 85),(R u101 Z2313 101),Z3322⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3756⟩,⟨(R u91 Z971 91),(R u100 Z1869 100),(R u101 (R u85 Z2742 85) 101),Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨Z495,Z1516,(R u110 Z2372 110),Z3491⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1704 65) 101),Z2589,Z3898⟩,⟨(R u92 Z1026 92),(R u101 Z1901 101),Z2804,Z4021⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4143,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,Z2188,(R u121 Z3137 121)⟩,⟨(R u91 Z558 91),Z1542,(R u15 Z2389 15),Z3550⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2639,Z3943⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),(R u120 Z2888 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2020,(R u121 Z2934 121)⟩,⟨Z405,(R u92 (R u91 Z1429 91) 92),(R u100 Z2260 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z693 u46 46) u142 142),(R u91 Z1586 91),Z2435,Z3651⟩,⟨Z929,(R u100 Z1850 100),(R u120 Z2684 120),Z3988⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,Z1190,Z2064,(R u121 Z2977 121)⟩,⟨(R u12 Z470 12),Z1500,(R u110 Z2356 110),Z3328⟩,⟨(R u15 Z781 15),(R u92 Z1637 92),Z2541,Z3816⟩,⟨Z989,(R u37 Z1876 37),Z2770,Z4006⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4130,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1235,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z505,Z1520,(R u110 Z2376 110),Z3500⟩,⟨Z817,(R Z1734 u36 36),Z2593,Z3905⟩,⟨(R u21 Z1045 21),(R u37 Z1908 37),(R Z2829 u56 56),Z4026⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u12 Z576 12),Z1546,Z2394,Z3559⟩,⟨Z894,(R Z1788 u36 36),Z2645,Z3948⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),(R (R u120 Z2907 120) u128 128),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
