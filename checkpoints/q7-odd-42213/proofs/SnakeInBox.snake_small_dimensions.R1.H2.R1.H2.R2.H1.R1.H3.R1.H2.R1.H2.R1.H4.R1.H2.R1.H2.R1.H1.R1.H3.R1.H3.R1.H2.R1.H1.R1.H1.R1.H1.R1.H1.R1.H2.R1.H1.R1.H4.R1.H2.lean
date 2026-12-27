import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2590470 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1459208065542299652) (lf 3424565) (lf 141838207991812)) (node (lf 117110136316053) (lf 123709085556937) (lf 3391869) (lf 117110136316053)) (node (lf 11678310534) (lf 778331) (lf 11678310534) (lf 11678310534)) (node (lf 170428463464486) (lf 1007667) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 2617434119) (lf 12101532526851584983048) (lf 3342663) (lf 2617434119)) (node (lf 119307280507017) (lf 121510599237829) (lf 1179664) (lf 119307280507017)) (node (lf 12483674284) (lf 9445746396616225063072) (lf 12483674284) (lf 12483674284)) (node (lf 8254890043) (lf 139104127525053) (lf 8254890043) (lf 8254890043))) (node (node (lf 92919001325703) (lf 14027432133) (lf 3408215) (lf 92919001325703)) (node (lf 4362346521) (lf 15101272265) (lf 1376296) (lf 4362346521)) (node (lf 8781505959783715618958) (lf 1908905) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557187765) (lf 17248952513) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 3556941843) (lf 14966989007) (lf 3178861) (lf 3556941843)) (node (lf 1351717) (lf 68725987057749) (lf 131954818023496) (lf 1351717)) (node (lf 483379) (lf 7584210991) (lf 483379) (lf 483379)) (node (lf 35738356260897) (lf 3408153) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 1409359877) (lf 117111478853765) (lf 3408183) (lf 1409359877)) (node (lf 1677910035) (lf 132506252353737) (lf 3539325) (lf 1677910035)) (node (lf 10920940892388331929608) (lf 1843297) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115288703145) (lf 17248887001) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 11208302727) (lf 8560262142083443769540) (lf 3195211) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 118761551593620) (lf 98966247473176) (lf 7969822190145161576596)) (node (lf 15906250925) (lf 15637979301) (lf 15906250925) (lf 15906250925)) (node (lf 35738222026805) (lf 1153060608667254972) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 110511187370117) (lf 15906480325) (lf 3440987) (lf 110511187370117)) (node (lf 6510092321) (lf 6376104027) (lf 1474612) (lf 6510092321)) (node (lf 62125695639569) (lf 132506789159081) (lf 62125695639569) (lf 62125695639569)) (node (lf 139101174472885) (lf 3187075) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 5704458261) (lf 62128917192783) (lf 3375473) (lf 5704458261)) (node (lf 99517413531813) (lf 8389369941) (lf 131955623329876) (lf 99517413531813)) (node (lf 1387141674136125460) (lf 62129856946257) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1441187619047604256) (lf 3522841) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 4630683653) (lf 954875284611965060) (lf 3375425) (lf 4630683653)) (node (lf 10268893331) (lf 8855378520966094717072) (lf 3441023) (lf 10268893331)) (node (lf 8560118009301034123428) (lf 1585320401457250336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12416622761) (lf 1007707) (lf 12416622761) (lf 12416622761))) (node (node (lf 13356032135) (lf 8560262142083443753096) (lf 3359055) (lf 13356032135)) (node (lf 119859250946194) (lf 188021991850006) (lf 123155503644696) (lf 119859250946194)) (node (lf 7449485359) (lf 15570862244) (lf 7449485359) (lf 7449485359)) (node (lf 8389107771) (lf 210014908956734) (lf 8389107771) (lf 8389107771))) (node (node (lf 110512261177481) (lf 7449747535) (lf 3408225) (lf 110512261177481)) (node (lf 53330676293649) (lf 14832853147) (lf 116561118134336) (lf 53330676293649)) (node (lf 132504104607919) (lf 68727060930605) (lf 132504104607919) (lf 132504104607919)) (node (lf 1564735) (lf 3326211) (lf 1564735) (lf 1564735))) (node (node (lf 5704425477) (lf 53331750363153) (lf 3359091) (lf 5704425477)) (node (lf 12148121765) (lf 139103053766869) (lf 138553498501216) (lf 12148121765)) (node (lf 103916265447573) (lf 141303419347153) (lf 103916265447573) (lf 103916265447573)) (node (lf 141300197728417) (lf 3457321) (lf 141300197728417) (lf 141300197728417)))) (node (node (node (lf 13221568645) (lf 113812943986823) (lf 3522881) (lf 13221568645)) (node (lf 10330320810210796666888) (lf 1744981) (lf 98965710602256) (lf 10330320810210796666888)) (node (lf 385069) (lf 9445746397716005191888) (lf 385069) (lf 385069)) (node (lf 12953526425) (lf 1711436586065690684) (lf 12953526425) (lf 12953526425))) (node (node (lf 40133852274697) (lf 1794255) (lf 3473749) (lf 40133852274697)) (node (lf 999887088542466190) (lf 123709622493337) (lf 98967321215016) (lf 999887088542466190)) (node (lf 12819243183) (lf 1974505) (lf 12819243183) (lf 12819243183)) (node (lf 8389140541) (lf 141304224686305) (lf 8389140541) (lf 8389140541))) (node (node (lf 11745239183) (lf 7449862223) (lf 3514795) (lf 11745239183)) (node (lf 12953329809) (lf 53332555817045) (lf 138551351017536) (lf 12953329809)) (node (lf 106114751733905) (lf 16980484301) (lf 106114751733905) (lf 106114751733905)) (node (lf 516143) (lf 3514795) (lf 516143) (lf 516143))) (node (node (lf 117108257235091) (lf 132505178595529) (lf 3449251) (lf 117108257235091)) (node (lf 3154452519) (lf 1135030266232520908) (lf 3154452519) (lf 3154452519)) (node (lf 103366442524820) (lf 9445818464107210014896) (lf 103366442524820) (lf 103366442524820)) (node (lf 9445602263833815416992) (lf 3309867) (lf 9445602263833815416992) (lf 9445602263833815416992))))) (node (node (node (node (lf 1106053) (lf 117111747322053) (lf 3506485) (lf 1106053)) (node (lf 810731505810817156) (lf 114912724066449) (lf 3416479) (lf 810731505810817156)) (node (lf 1384489) (lf 778319) (lf 1384489) (lf 1384489)) (node (lf 170428463464470) (lf 679987) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 4764917767) (lf 12101532530700077006856) (lf 3424585) (lf 4764917767)) (node (lf 101715631349909) (lf 119311307415701) (lf 131951059927056) (lf 101715631349909)) (node (lf 7315365933) (lf 2900067) (lf 7315365933) (lf 7315365933)) (node (lf 12819341499) (lf 140754468831452) (lf 12819341499) (lf 12819341499))) (node (node (lf 110511187370119) (lf 14832771277) (lf 3424599) (lf 110511187370119)) (node (lf 6509830169) (lf 15101272217) (lf 105565196386356) (lf 6509830169)) (node (lf 1450033) (lf 15638012073) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 17248821441) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5704425491) (lf 16040714439) (lf 3211631) (lf 5704425491)) (node (lf 29140078370853) (lf 6510321749) (lf 138551887888456) (lf 29140078370853)) (node (lf 417811) (lf 1648379043718479918) (lf 417811) (lf 417811)) (node (lf 11806208975238779502624) (lf 3424537) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 2483101701) (lf 13490495621) (lf 3424567) (lf 2483101701)) (node (lf 204823) (lf 123709085524113) (lf 3359103) (lf 204823)) (node (lf 10920940892388331913224) (lf 1585320401457348688) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 106115288703129) (lf 140753059381432) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 13355786375) (lf 7969930299079227113608) (lf 3244363) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 6375923735) (lf 105563317338136) (lf 7969822186296669536392)) (node (lf 12684992677) (lf 15839592644) (lf 12684992677) (lf 12684992677)) (node (lf 68723839311931) (lf 8255168575) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 110512261111941) (lf 15906611405) (lf 3490139) (lf 110512261111941)) (node (lf 35736342700049) (lf 6376087635) (lf 131953475846196) (lf 35736342700049)) (node (lf 62126769446929) (lf 15638012073) (lf 62126769446929) (lf 62126769446929)) (node (lf 139101174472877) (lf 3227907) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29138736029701) (lf 53331750395977) (lf 3457393) (lf 29138736029701)) (node (lf 99517145063557) (lf 8389369933) (lf 138552693194836) (lf 99517145063557)) (node (lf 1387137825643986964) (lf 62129856946225) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1441187618913386528) (lf 3178789) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 4630814725) (lf 5302198343) (lf 3408193) (lf 4630814725)) (node (lf 10268893319) (lf 8855446076609906966672) (lf 3506559) (lf 10268893319)) (node (lf 8560118005452542083208) (lf 1585320401323032608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12416622745) (lf 1007675) (lf 12416622745) (lf 12416622745))) (node (node (lf 1122313) (lf 181425459019852) (lf 3375445) (lf 1122313)) (node (lf 4093861909) (lf 188022797156374) (lf 1245208) (lf 4093861909)) (node (lf 4228243495) (lf 15839297700) (lf 4228243495) (lf 4228243495)) (node (lf 35738221977645) (lf 17249050865) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 110512261243017) (lf 6375989319) (lf 3440993) (lf 110512261243017)) (node (lf 10805780625) (lf 14967070875) (lf 123158187999296) (lf 10805780625)) (node (lf 106114751766697) (lf 1639371844329504812) (lf 106114751766697) (lf 106114751766697)) (node (lf 4362592315) (lf 3350935) (lf 4362592315) (lf 4362592315))) (node (node (lf 5704687637) (lf 62127843385361) (lf 3391859) (lf 5704687637)) (node (lf 12148056197) (lf 123709890928845) (lf 1966192) (lf 12148056197)) (node (lf 101716973625493) (lf 141303419347121) (lf 101716973625493) (lf 101716973625493)) (node (lf 9445602264933595545776) (lf 3522857) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 11074183301) (lf 13826056326) (lf 3547567) (lf 11074183301)) (node (lf 1261025489527685140) (lf 1531274456545771588) (lf 109960827043856) (lf 1261025489527685140)) (node (lf 163831125229612) (lf 9445746397716005191840) (lf 163831125229612) (lf 163831125229612)) (node (lf 12416524441) (lf 1711436586065559612) (lf 12416524441) (lf 12416524441))) (node (node (lf 40134926016521) (lf 14631420108) (lf 3490133) (lf 40134926016521)) (node (lf 999903581619536014) (lf 14564368585) (lf 105564391079976) (lf 999903581619536014)) (node (lf 12819226791) (lf 16175145161) (lf 12819226791) (lf 12819226791)) (node (lf 4094074925) (lf 141304224686273) (lf 4094074925) (lf 4094074925))) (node (node (lf 13892706439) (lf 7449731087) (lf 3539297) (lf 13892706439)) (node (lf 15100813457) (lf 6510321755) (lf 116561655005256) (lf 15100813457)) (node (lf 132504104607913) (lf 16980484269) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953575611) (lf 3547567) (lf 12953575611) (lf 12953575611))) (node (node (lf 117110136283283) (lf 114912858284177) (lf 3187075) (lf 117110136283283)) (node (lf 2751782919) (lf 1826911) (lf 2751782919) (lf 2751782919)) (node (lf 101167217803412) (lf 9445818464106941382832) (lf 101167217803412) (lf 101167217803412)) (node (lf 1613893) (lf 3326251) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1204359) (lf 13758963909) (lf 3522869) (lf 1204359)) (node (lf 954862087049461892) (lf 132506252353741) (lf 3441021) (lf 954862087049461892)) (node (lf 26940786663461) (lf 15101321435) (lf 26940786663461) (lf 26940786663461)) (node (lf 170427658059798) (lf 1666398938913718322) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 4765048839) (lf 114912455614601) (lf 3457353) (lf 4765048839)) (node (lf 119307817394325) (lf 120960776315076) (lf 138548129792016) (lf 119307817394325)) (node (lf 11879686309) (lf 15906709701) (lf 11879686309) (lf 11879686309)) (node (lf 12819325083) (lf 140754468831420) (lf 12819325083) (lf 12819325083))) (node (node (lf 84122371432581) (lf 15906513101) (lf 3490135) (lf 84122371432581)) (node (lf 4362346513) (lf 14564270233) (lf 109963242962996) (lf 4362346513)) (node (lf 35737416605737) (lf 16175145161) (lf 35737416605737) (lf 35737416605737)) (node (lf 139100906021045) (lf 141303419248833) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46732801122323) (lf 1712209) (lf 3244399) (lf 46732801122323)) (node (lf 29139809902597) (lf 8389402717) (lf 123159530176596) (lf 29139809902597)) (node (lf 1482805) (lf 16040706222) (lf 1482805) (lf 1482805)) (node (lf 1441187619047702576) (lf 3473689) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 4630585349) (lf 14295867589) (lf 3506487) (lf 4630585349)) (node (lf 188435) (lf 132505178546321) (lf 3383707) (lf 188435)) (node (lf 101716168319113) (lf 1585320401457348640) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526453) (lf 1024123) (lf 12953526453) (lf 12953526453))) (node (node (lf 13355835527) (lf 8560262138234951729288) (lf 3293515) (lf 13355835527)) (node (lf 7969822190145161576584) (lf 188022797254726) (lf 109961363914776) (lf 7969822190145161576584)) (node (lf 15906218149) (lf 15839592612) (lf 15906218149) (lf 15906218149)) (node (lf 4094124085) (lf 210014909087838) (lf 4094124085) (lf 4094124085))) (node (node (lf 92919001391241) (lf 1695823) (lf 3318163) (lf 92919001391241)) (node (lf 53328528744465) (lf 104576584825608357357961242) (lf 138550545711156) (lf 53328528744465)) (node (lf 106114751783081) (lf 1941613) (lf 106114751783081) (lf 106114751783081)) (node (lf 139100905971885) (lf 3252619) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801155093) (lf 62128917192781) (lf 3482023) (lf 46732801155093)) (node (lf 12148088997) (lf 123709890978005) (lf 1835104) (lf 12148088997)) (node (lf 1387141674136010772) (lf 13577312605488242360368) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 106115557171361) (lf 3309863) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 10000343173) (lf 4899528711) (lf 3440961) (lf 10000343173)) (node (lf 1253401) (lf 696403) (lf 3539327) (lf 1253401)) (node (lf 8560118009301034123400) (lf 123709890961569) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288604825) (lf 2072701) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 40133852209157) (lf 1695949) (lf 3391829) (lf 40133852209157)) (node (lf 4093911061) (lf 123709622493385) (lf 131951596797976) (lf 4093911061)) (node (lf 7449600047) (lf 1908841) (lf 7449600047) (lf 7449600047)) (node (lf 4362575925) (lf 17249050849) (lf 4362575925) (lf 4362575925))) (node (node (lf 6198790635083801870468) (lf 7449731143) (lf 3473761) (lf 6198790635083801870468)) (node (lf 12953329817) (lf 122060556427418) (lf 1572928) (lf 12953329817)) (node (lf 106114751766673) (lf 16980517101) (lf 106114751766673) (lf 106114751766673)) (node (lf 532543) (lf 3416479) (lf 532543) (lf 532543))) (node (node (lf 46732801122309) (lf 62128917192721) (lf 3506547) (lf 46732801122309)) (node (lf 810742502202318980) (lf 139103322218709) (lf 2064508) (lf 810742502202318980)) (node (lf 846777897163456660) (lf 141303419117745) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9445602264933595545760) (lf 3162411) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 13221666949) (lf 1646665) (lf 3178821) (lf 13221666949)) (node (lf 1261021641035644936) (lf 1531274456545771540) (lf 116557896908816) (lf 1261021641035644936)) (node (lf 1433773) (lf 9445746397716005126304) (lf 1433773) (lf 1433773)) (node (lf 864792845361676440) (lf 14020088513050138345532) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 40134926082057) (lf 6241755205) (lf 3539285) (lf 40134926082057)) (node (lf 1318945) (lf 119311307448473) (lf 109962437656616) (lf 1318945)) (node (lf 16040452263) (lf 16175145129) (lf 16040452263) (lf 16040452263)) (node (lf 68723570810925) (lf 141304224555201) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10134659219) (lf 100949364644900102929432590) (lf 3228003) (lf 10134659219)) (node (lf 15101075617) (lf 6241869909) (lf 123158724870216) (lf 15101075617)) (node (lf 132504104607889) (lf 1135039063399170220) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953575599) (lf 3383707) (lf 12953575599) (lf 12953575599))) (node (node (lf 99516071190661) (lf 132506252353743) (lf 3219847) (lf 99516071190661)) (node (lf 1324083581899038726) (lf 794719) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 4228276247) (lf 9445818463007429755056) (lf 4228276247) (lf 4228276247)) (node (lf 46734412161093) (lf 3375413) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 9798992004) (lf 14295834821) (lf 3359031) (lf 9798992004)) (node (lf 1237015) (lf 123709085556881) (lf 3506557) (lf 1237015)) (node (lf 22542605918217) (lf 15101321423) (lf 22542605918217) (lf 22542605918217)) (node (lf 170428463366166) (lf 1908953) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 10134560903) (lf 119311039013001) (lf 3162443) (lf 10134560903)) (node (lf 6789122479188201341064) (lf 120960776315028) (lf 92369177608216) (lf 6789122479188201341064)) (node (lf 12685025453) (lf 15906709669) (lf 12685025453) (lf 12685025453)) (node (lf 1548349) (lf 140754468700348) (lf 1548349) (lf 1548349))) (node (node (lf 92919001325701) (lf 14832738501) (lf 3539287) (lf 92919001325701)) (node (lf 6509830161) (lf 1008925627771322520) (lf 123157382692916) (lf 6509830161)) (node (lf 62126769446953) (lf 16175145129) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115557138605) (lf 3162371) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 3556974613) (lf 62127843434569) (lf 3342703) (lf 3556974613)) (node (lf 1315075283132653572) (lf 6241820749) (lf 1736788) (lf 1315075283132653572)) (node (lf 1387141674136125476) (lf 1974385) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1441187619047702560) (lf 3490073) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 2483200005) (lf 14295801989) (lf 3522871) (lf 2483200005)) (node (lf 188423) (lf 132506252353681) (lf 3408255) (lf 188423)) (node (lf 128104447385737) (lf 12986944728738600452128) (lf 128104447385737) (lf 128104447385737)) (node (lf 101716973658265) (lf 8389615675) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 13355901063) (lf 8560262142083443769480) (lf 3342667) (lf 13355901063)) (node (lf 7969822190145161560200) (lf 188022797254678) (lf 116558433779736) (lf 7969822190145161560200)) (node (lf 15906349229) (lf 129757942939812) (lf 15906349229) (lf 15906349229)) (node (lf 68723570860085) (lf 210014909087806) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 110511187435657) (lf 5436465223) (lf 3375457) (lf 110511187435657)) (node (lf 53330676293657) (lf 14967087323) (lf 109964048269376) (lf 53330676293657)) (node (lf 106114751783057) (lf 68727060930637) (lf 106114751783057) (lf 106114751783057)) (node (lf 1135012671898730668) (lf 3293443) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 3556941829) (lf 62128917192777) (lf 3539313) (lf 3556941829)) (node (lf 11342749829) (lf 139103322218715) (lf 131956428636256) (lf 11342749829)) (node (lf 103916265447589) (lf 13577312604388730732592) (lf 103916265447589) (lf 103916265447589)) (node (lf 141300197728433) (lf 3408169) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 11074084997) (lf 1468216364308684806) (lf 3506497) (lf 11074084997)) (node (lf 10330320810210796666888) (lf 679955) (lf 83572547584016) (lf 10330320810210796666888)) (node (lf 8560118009301034107016) (lf 141302345474209) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526441) (lf 1711436586065690716) (lf 12953526441) (lf 12953526441))) (node (node (lf 22541666230281) (lf 1794253) (lf 3424597) (lf 22541666230281)) (node (lf 6241394709) (lf 15101272277) (lf 138548666662936) (lf 6241394709)) (node (lf 11879702695) (lf 62129453998121) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311925) (lf 17249050817) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7379454313395251101828) (lf 5302181903) (lf 3490145) (lf 7379454313395251101828)) (node (lf 15100813465) (lf 1810525) (lf 131954281152576) (lf 15100813465)) (node (lf 132504104607917) (lf 16175177933) (lf 132504104607917) (lf 132504104607917)) (node (lf 516155) (lf 3449251) (lf 516155) (lf 516155))) (node (node (lf 99516071190675) (lf 123709085573321) (lf 3252619) (lf 99516071190675)) (node (lf 1368103) (lf 139103322218701) (lf 138554572243056) (lf 1368103)) (node (lf 103366442524836) (lf 9445818464107210014928) (lf 103366442524836) (lf 103366442524836)) (node (lf 9445602264933327044768) (lf 3244331) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 13221798021) (lf 40136939708425) (lf 3227975) (lf 13221798021)) (node (lf 1261025489527685128) (lf 1531270608053633044) (lf 123154966773776) (lf 1261025489527685128)) (node (lf 1532079) (lf 9445746397715736690848) (lf 1532079) (lf 1532079)) (node (lf 4228358203) (lf 141304224522429) (lf 4228358203) (lf 4228358203))) (node (node (lf 84122371432583) (lf 7315628109) (lf 3359063) (lf 84122371432583)) (node (lf 2214797329) (lf 14564368537) (lf 116559507521576) (lf 2214797329)) (node (lf 16040583343) (lf 1908937) (lf 16040583343) (lf 16040583343)) (node (lf 8389107765) (lf 17248952545) (lf 8389107765) (lf 8389107765))) (node (node (lf 1220629) (lf 14027448519) (lf 3342691) (lf 1220629)) (node (lf 123708011454617) (lf 8389369947) (lf 1638472) (lf 123708011454617)) (node (lf 434227) (lf 7584211023) (lf 434227) (lf 434227)) (node (lf 1581121) (lf 3375385) (lf 1581121) (lf 1581121))) (node (node (lf 117108257235077) (lf 123709085573265) (lf 3375485) (lf 117108257235077)) (node (lf 96218610196615) (lf 6510338127) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228177943) (lf 1007699) (lf 4228177943) (lf 4228177943)) (node (lf 46734143692805) (lf 3391797) (lf 46734143692805) (lf 46734143692805))))))
set_option maxRecDepth 65536 in
private def p2590470 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e61f1847908a5 0xaba27dc38d0761 0xdfc1d844fd852a 0x57c036816889ff) (w 0x140e246843e8a03 0xf7c203c48d080d 0x14160af809b0306 0x1144283c4830901)) (q (w 0x142e18683970a13 0x46c0ec80f90301 0xf341f583f701ce 0x41e383cb0792) (w 0x1436045809a81f3 0xf7a287c3550745 0xe040c145118a06 0xf64248840d0762))) (q (q (w 0x144e221844507ae 0xa721c1c383055d 0x12342454515852a 0xec428cc47f0a2f) (w 0x19c0b4451b8736 0x12ee0cd84ba8a3b 0x147e1db83b509a5 0x147c27883c309b1)) (q (w 0x148606b80ac8a3f 0x76e0ed81dd0241 0x77615f82c509b5 0x77425682bb095d) (w 0xb1416184dc8a47 0x12b416084b08a4b 0x20415345278a4a 0x14ae1a5838a8a53)))) (q (q (q (w 0x14b621f848d0865 0x12ea297c4830825 0x11f421444bb8332 0x11f6246844e8853) (w 0x11c41c245318916 0x11e420043dd87ba 0x14ce20383fc88e3 0x114421ac4830869)) (q (w 0x14de1a1832a8a6b 0x115a21fc47d087d 0x11f620b845788b2 0x14bc1ff45398622) (w 0x129c0cb84aa8a77 0x11e421b44bb8976 0x14fe1bf83ac8a7b 0x80c1524541855a))) (q (q (w 0x64c0cd84b88407 0x150e0ea83b08973 0x10422a2c1910a55 0x101c2084547891a) (w 0x1054238816c8a93 0xd141c5416d83c6 0x152e0a9812083c7 0x5aa2a6c2c50989)) (q (w 0xd541d4454f82be 0x154607681768753 0x8cc1fc844d0859 0x96c2a045538236) (w 0x7241d3425784ae 0x15060d383a684b7 0xf4c1fd455585ae 0x11f40f443fb8236))))) (q (q (q (q (w 0x156624183fe8aaf 0x10ec2adc4590805 0x57c14f816b0abb 0x122e2a3848a8abf) (w 0x45a2a3c4590875 0xfe408d456182b6 0x158e168831a87f3 0x4522b2c4ff055d)) (q (w 0x79a2b3c34902b6 0x11c424245498a92 0xb941cd44718736 0x15ae10382a88ad3) (w 0xcaa187c0c7061d 0x15240c04245848a 0x14bc240454983aa 0xd722b6c1e70a5f))) (q (q (w 0x81c198456f8492 0x15ce15d856a8ae3 0xd8c119842908c5 0x110e23c84428853) (w 0x108e22984790845 0x102e24884790815 0xd72229c4770795 0x118e1958331025a)) (q (w 0xd74094812d022d 0x7140e681208923 0x4229842a838b 0xd341cc44538466) (w 0xf54240839a8aeb 0x1206284839a87ab 0x602284c2fd0559 0x3c40bb418182be)))) (q (q (q (w 0x15de29883b081e3 0x15ba1e8c3d307a1 0x45c198812906e6 0xf4e0c880ed065a) (w 0x1034222c4590889 0xf2420e82008adf 0x107611984270403 0xa722bcc1d50301)) (q (w 0xe6a2bdc2e300e6 0x11f40f3457d871a 0x14d4186447d861a 0xf5c24283968aff) (w 0xab221bc29d086e 0x15b41cd4581852a 0x161629d81e68b07 0x1204186458782d2))) (q (q (w 0x162e21f830c8b13 0xfa22b7c56f0309 0x14f424243e987b6 0xe6c1bf829c8b1b) (w 0xf5c1ec84850876 0x21ebc4010806 0x27a1e5c3cd0796 0x11841a94037806e)) (q (w 0xf3611984270792 0x103a1ecc3db07e5 0x1b42a743f387b6 0xf6e1ed84048803) (w 0x46a1ebc3d702d1 0x10ac11943f787ee 0x103e0e08120880b 0xdbc22a846d08d5)))))) (q (q (q (q (q (w 0x120c1f044278626 0x11b421243ff87fe 0x10ae1c08542884b 0xf8221dc3810761) (w 0xf1c0004455886a 0x11b41f843c98792 0x8041e343f187ca 0x144415842018002)) (q (w 0xf1e14a808b0a1a 0xc32235c2e30619 0x115404d446d8186 0xa722c7c29d0a9f) (w 0x11e41f1459188aa 0x142223cc41507c7 0x14222c5c2fd0b16 0xb5c1534593852a))) (q (q (w 0x83c198459580be 0x11e623c809e841f 0x7542c1459783d6 0x156c0b44583871a) (w 0x81c152455b87ce 0x13c06980ac8b33 0x6fc03983d6809f 0x16162c2816687af)) (q (w 0xb140cd8053015d 0x103e0e3840e8b37 0x47608e811f039d 0xf5a08fc53302d1) (w 0xe6a0e7c15f05d2 0xba428a83d78b1a 0xe2a299c1bf00e6 0x53c207458d867e)))) (q (q (q (w 0x14522cec1f703ea 0x167e034851585d2 0x5da2d0c2f50549 0x168e1c583a5064e) (w 0xa72094c1290749 0xf5e1c682e907ae 0xa722d2c2e90539 0x262296c4fd0a5a)) (q (w 0x11a41b640998b22 0xbdc140832086db 0x7e40ab81da88d3 0x9f418f459183ea) (w 0x169e19482a884fb 0x16a605680150151 0x103c0ed813703ed 0x5540ed45ab838e))) (q (q (w 0x5022d6c1f503f2 0x16ac0ed814f00b2 0x1662d681c7081e 0xaa20a0c3550749) (w 0xf4400045ab8102 0x16be19c838a87a3 0x12d220cc41b0831 0x128220dc4970292)) (q (w 0xf5a0a4c4f30292 0x7da1ebc069052a 0xa9a2d8c0dd03b6 0xbec18d45b385ea) (w 0x72c0e181208b6b 0x16e603985a48b6f 0xaa2296c2950a59 0x1fc05780198032))))) (q (q (q (q (w 0x16d616b85b48b77 0x13d22dec2c103c5 0x55c0fc45bf8372 0x7240bc45c1838e) (w 0x16f61df85bc8b87 0x16b2094c1cd0251 0xc0c12b41cd81b2 0x16606c805884af)) (q (w 0x46a000c3cf0001 0x10b4119411b87ea 0x8ce2178232879f 0xb3212ec43104b9) (w 0x112416643f58896 0x10b622e8322859b 0xe12191c45f0645 0x11d41c2442f88e6))) (q (q (w 0x976246825c870b 0xf9a217c483085d 0x11641fa43e788b2 0x46e23d811a87eb) (w 0x10b220fc477083d 0x1134000442d88ee 0xf3e22683ce8003 0x60a1e9c34107a5)) (q (w 0x112624a843187e6 0x1a225c0ed02f5 0x8ba226c07900fe 0xf2a117c2890692) (w 0xabc1598297042a 0x116628984fc8693 0x53e0aa814f0241 0x556134826d0465)))) (q (q (q (w 0x42604f817f0211 0x4220bfc14703d5 0x60a084c3d907d2 0x22604481eb82c6) (w 0x27a10cc2190455 0xe3c1cd422b807a 0x9441d641b18362 0xd8a128c2ff0622)) (q (w 0xe4c1d7426988ca 0xbfe233836284db 0x88a1b1c4f9013d 0x79a1c7c3110846) (w 0x10540f343938832 0x10ac0c143d987c6 0x88a1f1c4070a2e 0xec2111c3e5084a))) (q (q (w 0x7641fc43e58a2e 0x69c0e881f2882b 0xbe611c82f88847 0x1622215c56d0af9) (w 0xf9c04b445d871a 0xfc61f8809e88bf 0x116c20c810903d1 0x103a084c1470622)) (q (w 0x73402c859d027e 0x544090405981b2 0x13e4188415782ae 0x119e02c849a88cb) (w 0x60a239c0590939 0xf8a23ac411080e 0x1ec15443e383aa 0x11ee29a829c88ef))))))) (q (q (q (q (q (q (w 0x14c41d64483861a 0xe341d6448d861a 0x14c60db83988937 0x14d61a283c10715) (w 0xc420f1c2bb03c5 0x11aa138c0cd04e2 0x9dc18f446b8192 0x1f4057456d860e)) (q (w 0x1402b459d8092 0x10fc15745ad810a 0xf54247443f861a 0xb940df84fb071a) (w 0x11602280ae87ab 0x2b2213c275084d 0xfc06985c58126 0x2a401380ae807f))) (q (q (w 0x15de2bb830c804f 0xd7c109825704b9 0x3c212bc5170a06 0xad42cc40f1838e) (w 0xba40df851a84bb 0xa2418f451b871a 0xb24165829c8b33 0x171e04582b08597)) (q (w 0x26a2e4c15f02d1 0x1a41e345cb80ce 0xbf40ea8512878f 0x11ae17e846a8b9b) (w 0x5a22e7c1910895 0xa3c18e45d18aba 0x1cc0b4428f8772 0x174e09680f4863b)))) (q (q (q (w 0x17560ca80d50151 0x60a055c0530155 0x10c422345d783a2 0x17661a0838a8863) (w 0x2a22edc0d503e9 0x17760cc82c301be 0x177e1ee83fd02d1 0x16ca2f0c18d02f1)) (q (w 0x11d40f345b3856e 0x178e1c6854288eb 0xb0c0cc83c30715 0xe940b7832c8bcb) (w 0x27a0b7c3550716 0xbf42f140398072 0x17a602f81688bcf 0x158a2f5c093014d))) (q (q (w 0xbbc16a42d385a6 0x158e2e8829e85ab 0xa922f6c2410641 0x7540c142418482) (w 0x17c604585ef82be 0xe2a2f9c12f06b9 0x3240f345f58332 0x17e614482308bef)) (q (w 0x5ea2fdc0790ad5 0x35c05445fd8102 0x3b403b817a8bff 0x180e02980ac8c03) (w 0x12ea151c2a30661 0xe0c0c246058116 0x152e0a6854a8c0f 0x18260eb81d90aa5))))) (q (q (q (q (w 0x143a305c01f01e9 0xe34246460d8766 0x694058448d85c2 0x9dc140823a8163) (w 0x22c1c18182834b 0x2e2307c503080e 0x6fc2b440b18162 0xbcc1014569871a)) (q (w 0x75417e85648407 0xf661ec809a8c23 0xca62fe83290b55 0xaba29fc53f055d) (w 0x924108456f8ade 0xe3417e83ac8493 0xc4e17283128c27 0x18560c481c10aa1))) (q (q (w 0xe2a30bc2c30715 0xee428746198582 0x176e0ca85da8773 0x10ba130c2610641) (w 0xdfc284461b8722 0xe6a127c251049e 0x2ba128c38d0912 0x84230ec195008e)) (q (w 0xbd412e401f803e 0x17ee15e85fa8423 0x1802120c2430481 0x64c2fe4601831e) (w 0x187e178850e8bfb 0xbe22e1c18d0b85 0xc0c12b4235846a 0x33c084425784ce)))) (q (q (q (w 0xbe621683f68213 0xeb40918135033e 0x10bc249839709f6 0x13f422084450a0e) (w 0x58e14a8163011a 0x13ec091819f0829 0x11142838493072e 0x48c1fb44158882)) (q (w 0x7641ee847f072e 0xfd21fbc17d033e 0xec424982330166 0xab4109832307ee) (w 0xf2c00083d1082a 0x2cc16643b1811e 0x11841a9835f079e 0x48c0cf81d90236))) (q (q (w 0x124c1cb84fb075a 0x111422184150a0e 0x58c1d884fd0882 0x2ce0fe81ff052a) (w 0xf4408dc32307b9 0x13ec10a808d02fa 0x140c28b82ad055e 0xe6c059829c82c7)) (q (w 0x7fc0b1847f0866 0xbe41c240b3852a 0x5f40cf81d90246 0xabc27d83970736) (w 0x151c2818517090e 0xa54059829b0866 0x48e045852c8167 0x58e15f81930651)))))) (q (q (q (q (q (w 0x5f620385030c0d 0xcac1968247003d 0x13f200fc3550c1a 0x2720cfc09b0a22) (w 0xad418c42cd8116 0x1f402242f98512 0x62c040844a808b 0xd4e04880068653)) (q (w 0x98418d43858126 0xeb6210821684c3 0xec6259804d0941 0xf3e27583b309d1) (w 0x3f600083ed01f9 0x1252000c00107f1 0x22c0cf43938726 0xc760da831c833f))) (q (q (w 0x60a1f6c1fd08a5 0x85a1fac15f0116 0x2ca10bc405083e 0x2ba1fbc38d05fa) (w 0x27202ec0ad00ba 0xd442a943f987d2 0x107e19f8618882b 0xcaa1d6c3d10759)) (q (w 0xaba210c32d0c16 0x14ec0f2442d811a 0x110e07b8578885f 0x118613782fd0615) (w 0x112628983830891 0x59a236c2e508d9 0xf6c0f28181020a 0x792082c41907e6)))) (q (q (q (w 0x95424d4167816a 0xeba0c0c303055a 0x87c20e42ad83aa 0xac404e8253001a) (w 0xa7c11e84fd0596 0x1a10fc295053a 0x84c22942cb8086 0xef40fc441d83fe)) (q (w 0x6841ee449b8392 0xb7417384528343 0x7f411942dd80e2 0x57c07180f88467) (w 0xf761e8832285cf 0xa7414f823d0401 0xe861d083328403 0x1072119c2330535))) (q (q (w 0x46a0fec1fd042a 0xdda08dc1830756 0x18c16e43ab84c6 0x7ae04681ea85bb) (w 0x12c20d0c1610341 0x1a20ec0d501ba 0x1cc25444eb80ee 0x152c0fb451180d2)) (q (w 0x16c05880ba8a27 0x854158405b8126 0x4c10040b1811e 0x15d205dc29f02d6) (w 0x8ca10ac32d034e 0x45a119c2dd07a2 0x3b430a83430a96 0xb7602085ea8563))))) (q (q (q (q (w 0x18e03880630465 0x7e4038c15303b5 0x152c2d841538bb6 0xea2119c1cb0386) (w 0xcf408a43a985ae 0xfb60ff83ec867b 0x186a10ac21502e9 0x104003453b8646)) (q (w 0x9e613c83648a97 0x7fc1f683d10a75 0x43e08780ae86cb 0x11ea29dc2c10a55) (w 0xa54235c46b05c6 0x154e162860288f7 0x110428380b50735 0xb8429684fd087e))) (q (q (w 0x2d61c6829505fa 0xa5414f84550a19 0x3042a785a48883 0x15d6060858e8a9f) (w 0x15e617e85cd09f9 0x10d41f38445043d 0x18a2d2c409081a 0x69c0bb40638602)) (q (w 0x7142a845db8736 0x7160898117026e 0x154607680530686 0xf6606081d507b1) (w 0x10602080930a41 0xd1c2f5c3bf0715 0xfde17083f68c07 0xcb22a5c0470a95)))) (q (q (q (w 0xa641a083310492 0x181e076844b00fa 0x14c16283d30715 0x11ba305c6070696) (w 0xb8c230446f8832 0x71230ac4ed09e6 0x154430341c581da 0xfcc2eb46078c16)) (q (w 0xd41b080fc8baf 0x145c04e80b1075e 0x10f421983e90a06 0xfe422340358116) (w 0xd1c1d9838a87f3 0x1a406084408c17 0x61c1c080348c33 0x22c0ea80890306))) (q (q (w 0x92201ac43d07e6 0x5ec198832d003a 0x9261a080ed003b 0x8142f943818532) (w 0x186e1988205865a 0x3b41a585bd02ee 0xa7402f82148c43 0x13ec24784350a0e)) (q (w 0xa540ea838d05fa 0xd3c20a421585c2 0x12dc10a84b0869f 0x85631080ed0696) (w 0xa54278808b0a9d 0x144252441580be 0x10540458578894b 0x8562258621042a)))))))) (q (q (q (q (q (q (q (w 0x151c1c684870bb5 0x12dc25882e1053a 0x112c02f862101da 0xba405f8098882b) (w 0xac40198051093e 0xa5427884d30116 0x334252409980be 0xbf426c843f0562)) (q (w 0xb8c0458295016a 0x112c10a84150132 0xe0430382950c42 0x2d61da853a8133) (w 0x12c417e82e308f9 0x72425581d5018a 0x3b40bb8497034e 0x7241ec84d2842b))) (q (q (w 0x112c0bb805f034e 0x10fa158c0ed0116 0xb8c04580c305fa 0x14405a82150562) (w 0xe041a58099038a 0x188204cc607052a 0x2642644381816a 0xdbc23781e88133)) (q (w 0xa2c24c80cb0296 0xd414f428b84ca 0x64404c4035852a 0x88e111809e86df) (w 0x40c04c84b90a21 0xd426543d986de 0x2f40658499051e 0x12a417484cd05ae)))) (q (q (q (w 0x110417d84c70972 0x7f201ac4b90952 0x169406083c70112 0x12e4254808b006a) (w 0x22c1ec84590592 0x12e425481970986 0xd61b781030132 0x132c1a6828b0631)) (q (w 0x11641dc83a305f6 0x22c01a84c50582 0xba426683b505ae 0x12e425481970986) (w 0xdbc26381030132 0x2640cb84c303aa 0x1a42ba403586de 0x12e4254808b052a))) (q (q (w 0x2640cb84c30206 0xb8c01ac03506de 0x224288858e8113 0x130c01a80cf052a) (w 0x12e4254808b032e 0xd61b781030132 0x922044c2c30c05 0xb1429540998322)) (q (w 0xbbc17b823a8197 0x7d41ad81da8493 0x374119828b874a 0x8c412f821a8467) (w 0x16941fa428f845a 0xdbe0ea835b8116 0xd0c077820b065d 0xf9c2a3821e81df))))) (q (q (q (q (w 0x87e1fe84030a06 0xcbe036808b0a02 0x137a1b7c06d06dd 0x1cc23d43d98696) (w 0x15ec2ae831c882b 0x73c01a444182be 0x44c09b81008897 0xd7c1d6446f822e)) (q (w 0x184c1b48436875b 0xc2c1708295071a 0x10cc21a851708a2 0xda61708295053a) (w 0x15a2225c44b09e9 0xb8414e8547090e 0xda2228c29500da 0x30c2bf436985fa))) (q (q (w 0xa5417e857b05c6 0x15f428c85e688fb 0xa1614283208933 0x1662044c19b0111) (w 0x66c065449f8582 0x1296163838a8197 0x88225cc1bf065d 0xfcc21280f90016)) (q (w 0x10f421c81b30352 0x57c2af829f0ac6 0x156421a80ba8017 0x3440a581e88177) (w 0x5ac0d980e681f3 0xb640fe40e782d2 0x10242ac831c8297 0x13f20c1c15f0306)))) (q (q (q (w 0x14e407c41a98862 0xd2068c27501a2 0x76c28940f980e6 0x3540a981cb0386) (w 0x60e0ea818282a7 0x78422383db0a01 0x1b40cf84fd0352 0x163a0d9c08b02be)) (q (w 0x13720f0c2e30186 0x161c1f680bd0aa6 0x23c04681b50ac6 0x66c07c8183010e) (w 0xc0418182950962 0x147c0ea803502be 0xdbc22583b5072a 0x112c1ca851f006a))) (q (q (w 0x84c1c883ec8443 0x154c2c0854309ba 0xff405e85030a2e 0x6d418e85630b0e) (w 0x23c046819b01f2 0x75422c84b1010e 0x147c110815f0366 0xed41ca8035052a)) (q (w 0x24c00342218896 0xd420a82208127 0xfcc22181128443 0xa7c2af843d01c2) (w 0xedc11084d485b3 0xb0c27642218896 0xc7a212c19b0716 0xfb4005431f8586)))))) (q (q (q (q (q (w 0x60c047808d0556 0xd414a83030602 0x6d42b1400b81f2 0xf720c1c15f07da) (w 0xaae2b185df03fe 0xc72218c391036a 0x84c2c0844707b6 0x3e414a84310306)) (q (w 0x57c0d4808d011e 0x2e005803503aa 0x3e625980cb09bd 0x26a0c1c2fd0366) (w 0x109425941b387be 0xdbc11083410427 0xd40058183006a 0x54c26a400b8442))) (q (q (w 0x12cc11081030976 0x1c603881f48307 0x111c1ed85410a01 0xbf429682af05ae) (w 0x7e2212c06d052a 0xcbc0d380dd00e2 0x60c23e84d509da 0x135201ac221006a)) (q (w 0x163201ac035032e 0x3941734071858a 0x16c40a785ac8307 0xa72110c1cb0386) (w 0x16b2173c1690aaa 0x2b42d48221039a 0x88604382c30bba 0x151c15785b50539)))) (q (q (q (w 0xa541fe84030a06 0x10f42eb81f4865f 0xcbc0b482e7034e 0xa6406f82c30442) (w 0x12cc0af8165052a 0x886039821d09da 0xe4428181fd0a11 0x5a42b182ab07fa)) (q (w 0x52c14f42ab852a 0x140c2a38509053a 0x52e14a83fd0806 0x10cc1f981a10305) (w 0xc8c2bd81a1887a 0x52c0b580e507a2 0x57c046808f0556 0xb8c29642ab852a))) (q (q (w 0x1cc17e82ab05c7 0x88601a82210982 0xaae276841f09bd 0x5a420185470af5) (w 0xf740d042e7834e 0xf6c0b4816b01ca 0x42a072c15f087a 0x3400981f90286)) (q (w 0x394100829f01aa 0x57c05d83ef05ce 0xb8c047808d052a 0x1304259807305fa) (w 0x3601a82210556 0x135400681990965 0x4e01183ac801b 0x163205dc5c30951))))) (q (q (q (q (w 0x1784072c4c50a9a 0x2f421341a18332 0x16414584970836 0xb5c1a68527096a) (w 0x96c1d285a30282 0x129c254818d0392 0x4a609481da8403 0x2962d180a50515)) (q (w 0x6840cc8071098a 0x6840e480e48343 0x3401a82010332 0x6640bc84c881cb) (w 0x8060e484c88343 0x7d205dc0bb0342 0x72420e849b0252 0x7242d182c70612))) (q (q (w 0x4a610e84a9031a 0x8040cc80a50991 0xa6407280bb0252 0x13aa006c4d5001a) (w 0xe1405680a90086 0xedc26a40a58b3a 0x33401b400d801a 0x2ee0458424806f)) (q (w 0x272072c06d06b5 0x111c20083e9020e 0x57c27e821f0ade 0x4a603682950116) (w 0xf7a110c3f909f9 0x41c1fd809d0236 0x7640c2840101c6 0x3942d2821f03ae)))) (q (q (q (w 0x1b414a808b02be 0xedc05d40e38252 0x17c09140e5801a 0x72412d85e105ae) (w 0xbf41db81078992 0x32072c0e5001a 0x3601a84c101c6 0x96c2d183150515)) (q (w 0x13b4264818d0392 0x3600680e5076e 0xb5201ac29503c1 0x1352072c30505a6) (w 0x60c0b5400d801a 0x22c03480348237 0x2761ff809c806b 0x13cc19b81530981))) (q (q (w 0x66403884df003e 0xedc19a82990966 0x2ec0834123801a 0x130205dc3b705fa) (w 0x6340cb84c901c6 0xcdc11984c081c7 0x107c26f801f09e6 0xa6405d84ed01c6)) (q (w 0x3409183b7066a 0x2ee09580f4801b 0xcc2006c00d09a9 0xde2071c20b01e6) (w 0x10ea083c13d026e 0x7542a481e70916 0x496092837c8247 0x504210812b0659))))))) (q (q (q (q (q (q (w 0x4a619c83b306aa 0x49621081250659 0xc7209bc4150019 0x754217413d82be) (w 0x13cc0a3813d036a 0xdb209ec4c1001a 0x54e133825706be 0x4f6094813d0991)) (q (w 0x57c0ea842f02d1 0x60e0cd855282d7 0x15420f0c3bf093d 0x1402d418f831e) (w 0x7e19c801e80b7 0xe2a059c38d0165 0xe8c15b82a5064a 0xe0210fc3b505ea))) (q (q (w 0x8e402d42338322 0x99e01e82cc80b7 0x85a155c2950905 0x18642c780fb047a) (w 0xf7c1808407030e 0xf1c286819f04a6 0x75414a808b0182 0xb141c54187801a)) (q (w 0x5ba10bc193033f 0xecc1a2847b0a4e 0x5be09e8187001a 0x61c19f82170965) (w 0x13c250423d827a 0x3440c982c5010e 0x12cc27982fd0af2 0xed4027c1d509da)))) (q (q (q (w 0x61c006816f047a 0xa6400f416f827a 0x5be0b784de830f 0x85e1d98345042d) (w 0x61a0b7c16f0981 0x7f414f423d843a 0x101c28181eb0b8e 0xf841ef8301086a)) (q (w 0x75404582670442 0x7f60068295007a 0x88614a846b09dd 0x75430a80c90aad) (w 0x94e00684f3028e 0xa7a166c23d09da 0x145c21a843b06ca 0x1044209808f011a))) (q (q (w 0x13cc0a981e508b2 0xa7a0a9c1d5052a 0x10d40f580b107da 0x104420984070a06) (w 0xc04181829503ca 0x13ca0a9c1d502a6 0xcd40d38153028e 0x64c161838b0b46)) (q (w 0xb341da823d0966 0x13ca0a9c1fd001a 0x54c26041eb866e 0x12c20a9c13d02de) (w 0x2a0b7c4a90882 0xdbc264400b866a 0xed407c41fd801a 0x8f609b819b0962))))) (q (q (q (q (w 0xd6410d803f0525 0x8b4118832b04be 0x12c402982d903f6 0x182c1c583b509ba) (w 0xa5409b8527047a 0x54c0fe800d0016 0x2d415841378992 0x22c00685790322)) (q (w 0x85211ec2990132 0x2c0e2805100a6 0x14600683090322 0x12b40e286010a95) (w 0x644006800b00a2 0x13740c784b080a3 0x144293838b076a 0x2c09b8191047a))) (q (q (w 0x882005c153001a 0x3414c821d003e 0xa540cd816e80a3 0x4de0a981fd001a) (w 0x7fc1e483eb01cd 0x2341d8814b05b2 0x57c0d480d1011e 0xbf40ea8103052a)) (q (w 0x14427683410992 0x2c00681fd026e 0xc24109405182a6 0x66c30b40e7876a) (w 0x7f40738050826f 0x87404c81530682 0x2e14c81530016 0x12ca028c19900e1)))) (q (q (q (w 0x13a04cc00b00d2 0x13e0068217012a 0x4f2073c33f0459 0x137a027c099009e) (w 0x52e0c384c104a6 0x13b20a9c16703d1 0x1162027c04f0296 0x17fa031c29500c6)) (q (w 0x2c4031414b810e 0x10442098503086a 0x8ec0a3824d02a6 0x17c14a814b09e6) (w 0xbdc26f84c103aa 0x5ec19383a305de 0xb0c1c58071003e 0x17c14c80990326))) (q (q (w 0x3402783b50016 0x1cc262400d827a 0x1324039800a809f 0x2c02f85ce80c7) (w 0xc42005c00d00c6 0x4e4090400d849e 0x1c617a83b880c7 0x3f204cc12b0241)) (q (w 0x5f415781d9052e 0x2c604585030c1e 0x75c15782970235 0x57c0c280fb05fa) (w 0x9601282b281f7 0x9a207ec20d0475 0xacc29f834904aa 0xabc09a84fe8237)))))) (q (q (q (q (q (w 0x184208dc11b0a7e 0x94058412b8116 0x96281808b02fa 0x17bc2e6840b0ac9) (w 0x46a058c2fd03aa 0x10b208dc5030a2e 0x65416e4139852e 0x52e1fd82fe827b)) (q (w 0x54e0c981630715 0x1a0b1c2f10549 0xffc2e4407980f2 0x156c04d41678136) (w 0x57c04580c300ce 0x56c0c481f282df 0x61e0458036830b 0x101c28180fb0c1d))) (q (q (w 0x3ee1f083df0ab2 0xd5430682a10655 0x5f60be81b28313 0x22c17e80fb04cd) (w 0x65c15f85d881f7 0x65615d852a831f 0x143a0a9c2bf02a5 0x9dc18c41a985ea)) (q (w 0xa0418c41b3856a 0x47c1fa41c5856a 0x7a615f85f4823f 0xe9a0fec0fd0b41) (w 0x7ac26f41ff85ea 0x85606184b28427 0x85e10382bd0549 0x3628b85030019)))) (q (q (q (w 0x7da110c0e10665 0xb6c0aa423d817a 0x2aa0aac311061a 0x22c2e540ab857a) (w 0x41e0838566849b 0x93e259832909a9 0x94e118802b0451 0x64c0bc839f054d)) (q (w 0x16220bcc081057e 0x101212ac2e5037e 0x14c2134c3cb05be 0x145c24483af06d6) (w 0x5a40b583fd07b6 0x55a0b4c38d02be 0x16442d881578382 0x17442dc416b8b82))) (q (q (w 0x187c148407380e6 0xbbc12e82370472 0x36c18c800b09ce 0xd8a06dc2ef0636) (w 0x6fc0b74239807a 0x27c004809a84ef 0x3f417982a48013 0x27e079820e8137)) (q (w 0x47a07ec3e50821 0xa542c7411f82be 0xd1c2b0429785d2 0xcc42e9832a853f) (w 0xd140cf42a18672 0xa9e1378312833f 0x67e0cc83c1033d 0xd3a0ebc1d704d9))))) (q (q (q (q (w 0x65c29d41d983b2 0xbb418d426d8786 0xac619f8462855f 0xaa2122c24508c5) (w 0x6fc03942b380fe 0xafc0bc854480e7 0x42e1f8810a82f3 0xa1215ac1b70b09)) (q (w 0xefc2d7428585e6 0x82610482b2859b 0x3bc11882810921 0x19c2c340ef8416) (w 0xeba140c15f0182 0x145c13485e304b2 0x104400780610042 0xad42c3847505d6))) (q (q (w 0x57c2a4858303ce 0x3e0dc81d5071a 0x1172010c21f09e9 0x9fc11d406185fa) (w 0x81c1584269850e 0x4fc09042038406 0xe0018082827f 0xdf41bd812f027d)) (q (w 0xce40f440838346 0x4fe17082aa825f 0xa1e17084810615 0x33401b827508c9) (w 0xaae1e085ae806f 0x22c158c44909f5 0x115413342b385fa 0x16dc0a042b58b3e)))) (q (q (q (w 0x82c14742d382a2 0x9d613a830e8417 0x62169c3bb05a5 0x14001401980fe) (w 0x1606680388007 0x3201cc38d04a9 0x49c031400d85fa 0x83c00340638346)) (q (w 0x1fc079800680ff 0xf423c817e80ff 0x3ce00584ae819b 0x6e40f2852f0af9) (w 0x35409e412783aa 0x5fe17981c4827b 0xa7a0e2c3b503fd 0xeec0a041e5832e))) (q (q (w 0x18e03180828283 0x80a041c3c502d5 0x22c0be416b8576 0x7fe034829682fb) (w 0x24a025c04b01dd 0x2b4049c05d0b76 0x179c056c4d501aa 0x75405640ef80a6)) (q (w 0x13242b484f4815b 0x80e26a824f076e 0x5e6029817907a5 0x17c0a180e102d9) (w 0x3dc05581150226 0x6d423a8123010e 0xbf40bc84c902be 0xaec029819b015a))))))))) (q (q (q (q (q (q (q (q (w 0x13b418b825c8157 0x60a055c0bd0156 0x14c15d80ab0126 0x146410140938336) (w 0x9b427a84ed01de 0x66c04984d5076e 0xaec1ec84b301f2 0x1f430e409389be)) (q (w 0x2b60df851c8157 0x3040ea83930559 0x3be18282ae81c3 0x97207bc45f0805) (w 0x641c240f985da 0x11d2089c0a9015e 0x49a08ac1ab02c2 0x115c006412385d2))) (q (q (w 0x17da006c411082e 0x179c24a84190372 0x7542fb412783aa 0x5861b0834e8287) (w 0x7da080c0290201 0x55e1e081f502ae 0xa920b6c40f0991 0x5d20bcc2f30bda)) (q (w 0xe0c23a41758546 0x33e06785cd05fa 0x13a0d5c08b0161 0xa740cc80d502ae) (w 0x1214132853d00c6 0x16440d3839b050e 0xe1c17e838d01aa 0x13841e082950332)))) (q (q (q (w 0x2c27a82e1058a 0x1382027c1dd0a4a 0x77602781990556 0x2a20fac0430b89) (w 0x82a101c15f0bd2 0x80c04880070092 0x15a424483db03ea 0x13dc06a833f037e)) (q (w 0x1441e183b709de 0x7740cf804f0332 0x1460fa83528093 0x7740cc804f03e9) (w 0x1dc02880a8833f 0x13242ce819f000e 0x7740cc804f0092 0x76c0ab404981aa))) (q (q (w 0x13cc0c683c10b82 0x4ec04c404f8992 0x18c113856703ca 0x14ac0fb81f90346) (w 0xd141e0819702b6 0x26600584f480c7 0xa8209dc47d09cd 0x81c2b585710036)) (q (w 0x4ec0cfc2bb068a 0x13c279806302ca 0x1cc27a413b89be 0x57c14c80f3052a) (w 0x1ce024813b009e 0x1cc0d1c19f095d 0x12b4031804f02ca 0x18e27980490276))))) (q (q (q (q (w 0xd5c039c56d0475 0xb3c1a28165024a 0xf040f082890642 0x12c4256852704da) (w 0x4ee036852c824b 0xa2419082cf00e5 0x1ce0f082c10782 0x19c05f80f70159)) (q (w 0xcc0ae813b093a 0x92c27a85f906fa 0x1cc23482f3048e 0xbec0af83450116) (w 0xa2419082d703c2 0x49427682c10782 0x12402784f300c6 0x374163404f89be))) (q (q (w 0x1ce0b2812880c7 0x22c05e806d052d 0x1b406e84e480db 0x1b422884e680db) (w 0x1cc0b2819f09ea 0x1392036c04f09be 0x1ce05e808b03fe 0x3de24483db0b91)) (q (w 0x19c0df80730ad2 0x49617e813e80e7 0x4a61be827906f1 0x65c0ca826d00e5) (w 0x89c08340738782 0x41e0ad837d0252 0x13c03984f506aa 0x1b40cb852b068a)))) (q (q (q (w 0x15da036c3c109be 0xbf41c680610846 0x12bc07984f505c2 0x65c0ad81950962) (w 0x1ce1e080bd04da 0x6bc09a80230001 0x19403a8577037a 0xe34030848d087e)) (q (w 0xa5417e81250b16 0x149c07984f505c2 0xf040f18535095e 0x73c0d14001895a) (w 0x1b4256807302ca 0x12da011c049009e 0x40f680230282 0x124036804f017a))) (q (q (w 0x17c0d385e08003 0x13d4170812500c2 0x14d425780f30a4e 0x6341e084ad03c6) (w 0x8c04581fe8047 0x12fa030c4f5017a 0xfa40838473030e 0x11b4285845b069a)) (q (w 0x18427282fd05ca 0x16f405e8023071a 0x78c27a83450a6a 0x15da030c18d0782) (w 0x19617e843f06fe 0xb5c04584e503a2 0xb4c12d800b03e6 0x78c2de80610392)))))) (q (q (q (q (q (w 0x1324011818d0782 0xea40324061817a 0x72416981f303a2 0x12f2032c18d0782) (w 0x119c0c381a7030a 0x116c0e883e90b12 0xe34172846d0aee 0x2f4045806509c6)) (q (w 0x137417e818d0782 0x6341554065856e 0x1b4032806280db 0x13c03080bd0046) (w 0x13cc00084c90092 0x8e17e80388003 0x132201cc3430095 0x4c27e404980ce))) (q (q (w 0x4e17e85930c26 0x12e06081b90199 0x2a2030c1d30229 0x44009406386a6) (w 0x145c29e81390536 0xb8423f84850a06 0xfdc17e8369052a 0x4e0ea81688023)) (q (w 0x19621481190799 0x192036c15f0209 0xebc164823f04b2 0x12542be85310bc6) (w 0x6dc1c6806d0912 0x114031406583aa 0xf5a022c0d3007e 0xf8c1ef40738372)))) (q (q (q (w 0x1a603482b480eb 0xeba054c00b09a1 0x121c249839703b2 0x145c2a381d7071a) (w 0x6d414040cd8866 0x41602f857281a7 0x4a083c001099d 0x3dc1cc4013836e)) (q (w 0x19c04e80ac81ef 0x19c0df80f6813b 0x4560c884c881ef 0x146c140809309cd) (w 0x135426481d50372 0xbec11984f504da 0x8cc264409389be 0x2c10884e68233))) (q (q (w 0x24e04984df024b 0x5aa038c07109e9 0xd9c094c4df072a 0x5fc0d9823a826b) (w 0x13d41da82f501b6 0xb04049813501b7 0x4dc079413589be 0x167402840f3876a)) (q (w 0xb04264852101ae 0x4de26f80530336 0x35c0c180870bdd 0xba42be848907e6) (w 0x12cc2738137036e 0xd2c09a80f309ea 0xe4042408789be 0xd9c06b859b00ba))))) (q (q (q (q (w 0x59416080b500a6 0x5ac26f811909be 0x21c25584bb016a 0x137c136810306ce) (w 0x135c04484aa8073 0x14400d846e810b 0x35c2cd81830082 0xb041a5819b00a6)) (q (w 0x6dc215405189be 0x13d2029c0f309ea 0xb5c02982f5001e 0x2f418c84c903aa) (w 0xefc0f082890a8a 0xe40428051096a 0xd2c160826d0126 0x754069403989be))) (q (q (w 0x13d2029c03900a3 0x14c13680a90972 0x137c08c803909be 0x1240da811e80a7) (w 0x132413684d103aa 0xe426f80530466 0x161a029c1290093 0x160a042c15f03aa)) (q (w 0x8ba043c0bd0372 0xe74019834d0756 0xf6c1f38489012e 0x6fc03380ad0806) (w 0x21c302823b02be 0x2f416b82ed0992 0xa2417c854502fe 0x14c1df81e10c06)))) (q (q (q (w 0xb0401c8103071a 0x24c26f834b0092 0xb04049804901b6 0x145427a403389be) (w 0x63426440398016 0x14e15b82cc8093 0x132202ec05700b9 0x62c264408782a6)) (q (w 0x24e07484c88113 0x132204bc1930991 0x5ec26440a982ee 0x34e0e084c8816b) (w 0x132206dc1c70991 0x1dc26440818102 0x1ee03d84c880ef 0x132203ec07d0991))) (q (q (w 0x5cc26440e982e2 0x3ae07584c881e7 0x672076c0ed0991 0x59407a411982ca) (w 0x4a629484c881eb 0x132209ac5ab0991 0x1804264405980b2 0x4e62fe84c8826f)) (q (w 0x132200ec01d0991 0x38c26440a5814a 0x27e04f84c881c7 0x2ea041c0830991) (w 0x11dc26440bb82ca 0x1fe03f84c88277 0x1322001c1650005 0x55c26440ab8156))))))) (q (q (q (q (q (q (w 0x5060ba84c8827f 0x1322022c0450991 0x2c27340f181e2 0x8c4015807e82a7) (w 0x135a015c13b0452 0x354052407f8002 0x4b407a40a58112 0xcc419582a90036)) (q (w 0x3d604b80b48037 0xcfc02b412d8b4e 0x2bc01380f5002e 0xf0409740178716) (w 0x20e06e8082825f 0xbcc0d282190475 0x10c10b820701f2 0xaf410485fb000e))) (q (q (w 0xfc05180b882af 0xa4c11d82cf05a2 0x15ac12f802f005a 0x8242fd800702ae) (w 0x39c10b8243057a 0x8242fd80070086 0x8c2016c207057a 0x1c021802d067e)) (q (w 0xaf410482070bf6 0xbe1658230805b 0xaf410485fb000d 0x66c1ba833c8173) (w 0xbc09a801b0196 0x8b401885fb0412 0xb419d82bd0086 0x652016c0b9040e)))) (q (q (q (w 0x14dc2b88371021a 0x5402a82070676 0x8b4114828d0ad6 0x5619d802d040e) (w 0x81c10e80330035 0xecc1bb401b8676 0x98c00d823506aa 0x54147821b044a)) (q (w 0x15aa00ac33b040e 0xa9401680150006 0xdc40f14003840e 0x94c2b8832b01e6) (w 0x4ec07180070ad6 0xe19d82070006 0x9200ac08b02cd 0xaec001401b85fa))) (q (q (w 0x961fd81548007 0x212017c1cf0131 0x1cc04c4031836a 0xbd406e82608067) (w 0x10e0a982b7077a 0x15602182490771 0x10c11b82b703f9 0xadc0f680ee80e7)) (q (w 0x1cc11d83a7043e 0x10e17a8043077a 0x262005c00b09ce 0x16541cd407387ee) (w 0x2e607684c0810b 0x32e0a780d903ed 0x5a06cc1170981 0x22416183c300b2))))) (q (q (q (q (w 0x43c07a401781be 0x37c04485e50586 0x120413a4017802e 0x1274172838d05fa) (w 0x80427a81a7010e 0x38c04384e481c7 0x39e00b84ec81c7 0xe34008c0110735)) (q (w 0x69c07180e705c2 0x68400b820109ea 0x13ba071c08900b2 0x13c0ed813f00e6) (w 0x68406d8089009f 0x1ce06a80e3002e 0x7dc0a8808709d1 0x354039816d03b6))) (q (q (w 0x38c0d080db0112 0x2bc00c805680e7 0xafc0528045004e 0x1cc0d081f10112) (w 0x139c008804e8033 0xe340f880db034e 0x80427a82e500e6 0x68400b80190112)) (q (w 0x175405583528023 0x4f40d0807303e2 0x1c07581168033 0x1a027c0910142) (w 0x13c0538047026e 0x4409e80190712 0x1cc0f881ef0112 0x4600b84ed0342)))) (q (q (q (w 0x22416280d503e9 0x4403e8077000e 0xc040b080cc802f 0x6c40c084370166) (w 0x145c28182e9052a 0xe42a384870866 0x20c2798099071a 0x17c00b84df0112)) (q (w 0x66008808109ce 0x139c00b83f709bd 0x44040815309ea 0x14cc008c01909da) (w 0xa9200bc099071a 0xec1c781fb0742 0x76c06584a1018e 0x16ec0e581c30176))) (q (q (w 0xbf413780d50516 0xce427984ed09be 0x66401080110982 0xedc0f48335057e) (w 0xedc0c7401989ea 0x139c016801909ea 0x5c2734019802e 0x18a010c02d002f)) (q (w 0x25420e861d004e 0x9e00b82bf0332 0x156428380850b91 0x121c22b84608073) (w 0x64008856905ca 0x1e2008c02109be 0xafc2dd80270082 0x6606f8199002e)))))) (q (q (q (q (q (w 0x1a013c09b0475 0xc7c02d827f00ba 0x3bc00c8027060e 0x13b406f83c30b76) (w 0xafc0cc80210022 0x4bc2794011802e 0x1302008c011002e 0x30425840178682)) (q (w 0x167c04c40198192 0x9e001816a8043 0x26201dc1d5019d 0x66c260404180d2) (w 0x1302027c38b008f 0x24c2604057868e 0x1760a684c080b7 0x130202fc1590981))) (q (q (w 0xd2c260406382b6 0x1ce0cb84c080d3 0x1302026c04d0981 0x454260407781fe) (w 0x1f608884c080f3 0x1342042c1030231 0x17aa044c4cf005a 0x24602380570586)) (q (w 0x24e17081b90931 0x26e259801109a9 0x81c19f82450055 0x204096838a8143) (w 0x15c02740a5812e 0x2e409c40a78766 0x48402d80d88157 0x1342014c0770052)))) (q (q (q (w 0xa403e400b8016 0x3bc183823a8053 0x1b60db806c80b7 0x52a03bc0030959) (w 0xe424740b38262 0x31e07e81e68177 0xf0402b80730715 0x33e23885c8819b)) (q (w 0x7540db806d04a1 0x3560da814280db 0x1f603e810101b1 0x1822032c06509e9) (w 0x47c1fe835104ae 0xb7c17580ad01ee 0x6fc0af838d00ce 0x1427c8270815b))) (q (q (w 0x32429c80d4800b 0x1bc1c8845281b3 0xc4063800d04d6 0x3240da80d501b2) (w 0x23c04681d505fa 0x1134057400d8162 0x314007403f807e 0x236045809a80df)) (q (w 0xc4422d83e90499 0x13cc17e826f0966 0x23e27684df042a 0x6fc03380ad019d) (w 0x3426a40ad871a 0x23c27684df0022 0x12cc13b84f4811f 0x11c15f803e815f))))) (q (q (q (q (w 0x116c012403f809a 0x5f428283e90266 0x22c12681ad0376 0x12ca012c06702de) (w 0x11e27a8153005a 0x9604782fd004a 0x1fc27481050061 0x264047821d004a)) (q (w 0x30c064809a804b 0x12da012c0250063 0x1a4027402d805a 0x8c012404d858a) (w 0xe2a011c4ed0062 0x1cc26a4025802e 0x13d404c800b043e 0x10c04240318046))) (q (q (w 0x2c10f80950062 0xc601184f50132 0xadc1e180730049 0x9405684da804b) (w 0x100c2a3802109aa 0x860df80670b92 0x100c1f3826709bd 0x960df80670b92)) (q (w 0x2fc0fb805f0945 0x1cc00a81d1017a 0x8426b811f0786 0x19c01881bf004a) (w 0x144010c09b0046 0x9041348290804b 0x28c072832104c2 0xb0c17a821f0b66)))) (q (q (q (w 0x13d41da84b302a6 0xfc03784a08063 0x12cc01784e701ae 0x4c05b800e807f) (w 0x8c018803f00da 0x4e27980250042 0x4c011812509e9 0x961ca80268043)) (q (w 0x4c01281cf09cd 0x8ea009c0210046 0xb4271402184f6 0x12b400884ce8047) (w 0x4c04282cc8023 0x9e142805a804b 0x1362016c16f09d9 0x1412018c3b30782))) (q (q (w 0x2f403381d10116 0x18c03981f903e6 0x4c018802d034e 0xc268402d89aa) (w 0x13d40d4800a807f 0x2e0098031005a 0xe5404a80af09d9 0x540e8823c805b)) (q (w 0xb40054015823e 0x19c0df8014805b 0x4c1df806300e6 0xb5c013831a802b) (w 0x6fc0b380cf017a 0xe2c3028067071a 0xefc00a84d1056e 0x4c02b800b005a)))))))) (q (q (q (q (q (q (w 0x4ac276400b805e 0x103422283f3092a 0xe8a00ac00b0be2 0x4c1aa815305ea) (w 0xe3401c8408804f 0x2c15b81b70be2 0x5401384f509ce 0x22c0338166802b)) (q (w 0xdbc00a4027836e 0x9c27a40158016 0x2c00980150766 0xf7a005c00b0182) (w 0x3ec115806b0236 0x2c0098367011a 0x25410a401585fa 0x11f401f4015802a))) (q (q (w 0xd9c00a8001099e 0x15426a40158026 0x272013c01309da 0x13d401e808d02be) (w 0x9e0058015004e 0x3bc02d827d0475 0x134a016c2b7050a 0x426780850b7a)) (q (w 0x4c1b38015004e 0x7a00ac00b012a 0xd9c2768065043e 0x2540ef80850026) (w 0x2c00a81ab043a 0xecc0f18152803f 0x4c1b3806509be 0x2540ef8085003e)))) (q (q (q (w 0x26a005c00b002a 0xe2a006c00b001a 0xe3405d40158312 0x4200fc5e3036e) (w 0x46009800b0006 0x2c03b80a70045 0x7c00840238026 0x2c29182fd0046)) (q (w 0xf541e74011801a 0x12bc17e81d5009a 0x400884d109b6 0x2c006801306ce) (w 0x2c02384de8023 0x2c259401f801a 0x4c1b380010112 0x4c1b380648047))) (q (q (w 0x3400f83950046 0x3c038400d8022 0x334255802d017a 0xadc00983bf0122) (w 0x12aa007c00b09da 0x2c01680d701ba 0xb2005c013077e 0x2c0ef802501ae)) (q (w 0x3c15b8013077e 0xbc273800d09da 0x72c0ed80ca8017 0x82006c1cd0386) (w 0x2c055400f8506 0x2c1d980868023 0x34402284a08027 0x2c17e81d509e6))))) (q (q (q (q (w 0x20400982bf012e 0xbd409440138016 0x2c00984ed0572 0x4e04a84f50136) (w 0x5c03c83b30029 0x3a40e2401f8016 0x8600585b3043e 0x15c2011c0130965)) (q (w 0x9600580170172 0x113c1f480090035 0x22c137831108b6 0x13b417e80c309e6) (w 0x8c00f802509be 0x8aa004c4f50042 0x13b417e808b00ea 0x12426a801909be))) (q (q (w 0xc1d98339002a 0x128200ac00b0042 0x58c007808b006e 0xaec103833f0056) (w 0x2c17e84df09e6 0x32007c02109da 0x13542508049076e 0x7ac0458109000a)) (q (w 0x13cc005826f007a 0x5400784ed05fa 0x8401180130012 0x2c041400989ea) (w 0x2c03d80b4801b 0x2fc1398222801f 0x17cc1b9807c8027 0xcc4196820d023a)))) (q (q (q (w 0x1e400b80a90716 0x2c00483950172 0x8342f9832c802b 0x6600483950662) (w 0x2a40f780d30051 0x6e00580790716 0x34c0b6805d0051 0x4600884b2803f)) (q (w 0x69c045803b09d9 0x2e40a082b70022 0x1e400b81df002a 0x29425940118016) (w 0x2c09384ed077e 0x9640a280b28043 0x3842cb82b100c2 0x137c2df803d0182))) (q (q (w 0x441ca80210116 0xd9c0ea8009071a 0xacc27640218006 0x8415f82b70966) (w 0x692010c1d50012 0x81c19f802b01f2 0x35c08940238016 0x49c04084ed012e)) (q (w 0x9600580090966 0x9601282bf0965 0x13b4011804b09bd 0x24159808b09e6) (w 0xadc276402783aa 0x8401282b3004e 0x46008800903aa 0x16425040218136)))))) (q (q (q (q (q (w 0x1241e082fd000a 0xd9c001810709aa 0x2c010808b0022 0x1c00d80148007) (w 0x1e404f80b9001e 0x502002c00b002e 0x1e400b80050032 0x5600580030172)) (q (w 0x241ca82bb0141 0x8e415340198016 0x13cc00c84df042a 0x2540458003002a) (w 0x14a001c0090042 0x2c26a84ed0092 0x1c00f84d2802b 0x3c0a0809f056e))) (q (q (w 0x2e403c8017000a 0x7ec11040058016 0x2fc009810b06ba 0x374250814902f2) (w 0x137c01e80f100b2 0xadc01183c30426 0x13cc26a84ed0092 0x5404d808b000a)) (q (w 0x4400483950006 0x24c04c40038016 0x1e00184e6800b 0x1a004c0170039) (w 0xf04252400f8132 0x22008c00b0092 0x1a004c0b900f2 0xc0044005800a)))) (q (q (q (w 0x1404d40098016 0xc01984e6800b 0x1401a80068027 0x5600580a8800b) (w 0x7200cc00b0091 0x2c04b401b8016 0x7e0058078803b 0xb32005c00b0171)) (q (w 0x3200ec2c3003a 0x186c00a400d8032 0x8e00284ec8043 0x7627984b3003a) (w 0xc002803309c9 0x410e8010804b 0x13bc19c802509a6 0x7404a80050006))) (q (q (w 0x16009801c8003 0x4002800d09a9 0xed4102400189e6 0x7c1c58331002a) (w 0xc26d80690582 0x7c01040058016 0x7c00d80690016 0x1404c8395002e)) (q (w 0x41b380030016 0x641c540058046 0x51c091400b8786 0x140038099001b) (w 0x2c26a40058002 0x1401182c1067e 0x874004400589be 0x342734007800a))))) (w 0x3c0018001000e 0x10427340018136 0x1400180070002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2590470 : (runProg 5 (evenMask 217) (s2590470,get4 s2590470 0) p2590470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h64 h78 h79 h114 h123 h124 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3954 u51 51) u78 78) u115 115)
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have u63 := (R (R (R Z4153 u51 51) u115 115) u127 127)
  have good : Claims4 f s2590470 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1735 u33 33) u50 50),Z3566,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z501,Z2048,Z3874,Z501⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u63 (R u43 Z2394 43) 63),(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2925 57),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1842 u44 44),Z3651,(R u1 Z102 1)⟩,⟨Z600,Z2154,(R (R Z3911 u51 51) u115 115),Z600⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2487,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1456 21),Z3204,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z175,(R u101 Z1932 101),Z3718,Z175⟩,⟨(R u14 Z789 14),(R u124 Z2266 124),(R (R Z4027 u51 51) u115 115),(R u14 Z789 14)⟩,⟨Z1180,(R u124 (R u114 Z2688 114) 124),Z1180,Z1180⟩,⟨Z1527,(R u124 Z3308 124),Z1527,Z1527⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1986 101),Z3810,(R u14 Z465 14)⟩,⟨Z883,Z2341,Z4110,Z883⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u63 Z2815 63),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1609,Z3433,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1753,Z3574,(R u1 Z37 1)⟩,⟨(R u27 Z515 27),Z2054,Z3879,(R u27 Z515 27)⟩,⟨(R Z1014 u28 28),Z2435,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1431,(R u124 Z3095 124),Z1431,Z1431⟩⟩,⟨⟨(R u65 Z117 65),Z1865,Z3663,(R u65 Z117 65)⟩,⟨Z614,(R (R Z2167 u105 105) u122 122),Z3923,Z614⟩,⟨(R u85 Z1106 85),(R u114 Z2583 114),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1501,(R Z3210 u122 122),Z1501,Z1501⟩⟩,⟨⟨Z182,(R u101 Z1937 101),Z3737,Z182⟩,⟨(R u14 Z793 14),(R u37 Z2278 37),(R (R Z4043 u51 51) u115 115),(R u14 Z793 14)⟩,⟨Z1201,Z2692,Z1201,Z1201⟩,⟨Z1539,Z3318,Z1539,Z1539⟩⟩,⟨⟨(R u14 Z472 14),Z2019,Z3826,(R u14 Z472 14)⟩,⟨Z920,(R u14 Z2348 14),Z4120,Z920⟩,⟨(R (R Z1311 u28 28) u58 58),Z2862,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3439,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1760 u97 97),Z3614,(R u1 Z44 1)⟩,⟨(R u79 Z539 79),Z2060,Z3883,(R u79 Z539 79)⟩,⟨Z1037,(R (R Z2460 u44 44) u64 64),Z1037,Z1037⟩,⟨(R u124 Z1435 124),(R u63 (R u57 Z3117 57) 63),(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1870,Z3680,(R u65 Z130 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3931,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1133 21),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u14 Z1510 14),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨Z186,(R u37 Z1961 37),Z3759,Z186⟩,⟨Z797,(R u101 Z2311 101),Z4068,Z797⟩,⟨Z1217,Z2768,Z1217,Z1217⟩,⟨Z1553,Z3327,Z1553,Z1553⟩⟩,⟨⟨(R u14 Z477 14),Z2029,Z3833,(R u14 Z477 14)⟩,⟨(R u114 Z927 114),Z2361,Z4139,(R u114 Z927 114)⟩,⟨Z1326,Z2899,Z1326,Z1326⟩,⟨Z1648,Z3512,Z1648,Z1648⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1798,Z3619,(R u65 Z65 65)⟩,⟨(R Z587 u44 44),Z2117,Z3901,(R Z587 u44 44)⟩,⟨(R u21 Z1044 21),Z2482,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u124 Z1439 124),(R (R Z3180 u58 58) u64 64),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z159,(R u101 Z1895 101),Z3712,Z159⟩,⟨(R u79 Z772 79),Z2262,Z4017,(R u79 Z772 79)⟩,⟨(R u85 Z1157 85),(R u124 (R u114 Z2684 114) 124),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u14 Z1516 14),Z3304,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1972 37),Z3763,(R u79 Z334 79)⟩,⟨(R u79 Z811 79),Z2330,Z4077,(R u79 Z811 79)⟩,⟨Z1225,(R u114 Z2796 114),Z1225,Z1225⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3337,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨Z489,Z2043,Z3861,Z489⟩,⟨(R u27 Z941 27),(R Z2379 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2907,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1658,Z3524,Z1658,Z1658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1749,Z3569,(R u65 Z19 65)⟩,⟨(R Z506 u78 78),Z2050,Z3875,(R Z506 u78 78)⟩,⟨Z989,(R u63 (R u43 Z2399 43) 63),Z989,Z989⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z2928 57),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1844 u44 44),Z3654,(R u1 Z103 1)⟩,⟨Z603,Z2158,Z3914,Z603⟩,⟨(R u21 Z1085 21),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),(R (R Z3205 u122 122) u125 125),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z176,(R u101 Z1933 101),Z3719,Z176⟩,⟨(R u14 Z790 14),(R u124 Z2268 124),Z4035,(R u14 Z790 14)⟩,⟨Z1182,(R u114 Z2689 114),Z1182,Z1182⟩,⟨Z1530,(R u124 Z3309 124),Z1530,Z1530⟩⟩,⟨⟨(R u14 Z466 14),(R u101 Z1996 101),Z3820,(R u14 Z466 14)⟩,⟨Z894,(R u14 Z2342 14),Z4112,Z894⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2829 u51 51) u53 53),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z1627 u28 28),Z3434,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u114 Z1754 114),Z3575,(R u1 Z38 1)⟩,⟨(R u43 (R u27 Z522 27) 43),Z2055,Z3880,(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1015 u28 28),(R (R Z2456 u44 44) u64 64),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1432,(R u124 (R Z3104 u122 122) 124),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z118 65),Z1866,Z3665,(R u65 Z118 65)⟩,⟨Z615,(R u43 Z2188 43),Z3925,Z615⟩,⟨(R u85 Z1107 85),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1504,(R u63 Z3227 63),Z1504,Z1504⟩⟩,⟨⟨Z183,(R u101 Z1939 101),Z3739,Z183⟩,⟨Z794,(R u37 Z2287 37),Z4046,Z794⟩,⟨Z1202,(R u124 Z2693 124),Z1202,Z1202⟩,⟨Z1541,Z3321,Z1541,Z1541⟩⟩,⟨⟨Z473,Z2022,Z3829,Z473⟩,⟨Z923,(R u14 Z2349 14),Z4122,Z923⟩,⟨(R (R Z1312 u28 28) u58 58),Z2863,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3488,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u43 Z1770 43),Z3615,(R u1 Z45 1)⟩,⟨(R u79 Z543 79),Z2061,Z3885,(R u79 Z543 79)⟩,⟨Z1039,(R (R Z2461 u44 44) u64 64),Z1039,Z1039⟩,⟨(R u124 Z1436 124),(R u63 (R u57 Z3118 57) 63),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z141,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3707,Z141⟩,⟨(R u14 Z677 14),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3933 u51 51) u115 115),(R u14 Z677 14)⟩,⟨(R u21 Z1140 21),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1511,(R u124 Z3301 124),Z1511,Z1511⟩⟩,⟨⟨Z187,(R u37 Z1969 37),Z3760,Z187⟩,⟨(R u79 Z808 79),(R u101 Z2317 101),Z4070,(R u79 Z808 79)⟩,⟨Z1219,(R (R Z2776 u50 50) u53 53),Z1219,Z1219⟩,⟨(R u27 Z1554 27),Z3328,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u14 Z478 14),Z2030,Z3835,(R u14 Z478 14)⟩,⟨(R u114 Z929 114),Z2366,(R (R Z4150 u51 51) u115 115),(R u114 Z929 114)⟩,⟨Z1328,Z2900,Z1328,Z1328⟩,⟨Z1654,Z3515,Z1654,Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3620,(R u65 Z69 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3906,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2484,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u124 Z1440 124),(R (R Z3181 u58 58) u64 64),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨Z160,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3713,Z160⟩,⟨(R u79 Z775 79),(R u124 Z2263 124),Z4019,(R u79 Z775 79)⟩,⟨(R u85 Z1166 85),(R u114 Z2685 114),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u14 Z1517 14),Z3305,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1974 37),Z3764,(R u79 Z344 79)⟩,⟨(R u79 Z812 79),(R u14 Z2333 14),Z4103,(R u79 Z812 79)⟩,⟨Z1226,(R u114 Z2797 114),Z1226,Z1226⟩,⟨(R u79 Z1582 79),Z3339,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨Z495,Z2044,Z3866,Z495⟩,⟨(R u27 Z944 27),Z2382,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2910,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1712,Z3525,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u114 Z1750 114),Z3570,(R u65 Z25 65)⟩,⟨(R Z510 u78 78),Z2051,Z3876,(R Z510 u78 78)⟩,⟨Z990,(R u79 Z2412 79),Z990,Z990⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z104 1),Z1851,Z3656,(R u1 Z104 1)⟩,⟨Z604,(R (R Z2164 u105 105) u122 122),Z3916,Z604⟩,⟨(R u85 Z1103 85),(R u114 Z2579 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1487 85),(R (R Z3206 u122 122) u125 125),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z178,(R u101 Z1934 101),Z3722,Z178⟩,⟨(R u14 Z791 14),(R u124 Z2269 124),Z4038,(R u14 Z791 14)⟩,⟨Z1193,(R u124 Z2690 124),Z1193,Z1193⟩,⟨Z1533,Z3310,Z1533,Z1533⟩⟩,⟨⟨Z469,Z2011,Z3821,Z469⟩,⟨Z897,(R u14 Z2345 14),Z4115,Z897⟩,⟨Z1288,(R (R (R Z2858 u115 115) u117 117) u127 127),Z1288,Z1288⟩,⟨(R (R Z1628 u28 28) u64 64),Z3436,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u114 Z1755 114),Z3578,(R u1 Z39 1)⟩,⟨(R u43 (R u27 Z528 27) 43),Z2056,Z3881,(R u43 (R u27 Z528 27) 43)⟩,⟨Z1029,(R (R Z2458 u44 44) u64 64),Z1029,Z1029⟩,⟨(R u124 Z1433 124),(R u63 (R u57 Z3106 57) 63),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1868,Z3668,(R u65 Z127 65)⟩,⟨Z616,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3928,Z616⟩,⟨(R u85 Z1109 85),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u14 Z1506 14),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z184,Z1958,Z3756,Z184⟩,⟨Z795,Z2299,Z4048,Z795⟩,⟨Z1213,Z2753,Z1213,Z1213⟩,⟨Z1544,Z3322,Z1544,Z1544⟩⟩,⟨⟨Z475,Z2025,Z3830,Z475⟩,⟨(R u114 Z924 114),Z2356,(R (R Z4134 u51 51) u115 115),(R u114 Z924 114)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2884 u64 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1644,Z3505,Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z1774 43),Z3616,(R u65 Z63 65)⟩,⟨Z565,(R u57 (R u43 Z2067 43) 57),Z3886,Z565⟩,⟨Z1040,Z2474,Z1040,Z1040⟩,⟨Z1437,Z3158,Z1437,Z1437⟩⟩,⟨⟨Z156,(R u101 Z1889 101),Z3708,Z156⟩,⟨(R u14 Z683 14),Z2260,Z3936,(R u14 Z683 14)⟩,⟨(R u21 Z1144 21),Z2647,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u14 Z1512 14),(R u124 Z3302 124),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨Z188,(R u37 Z1970 37),Z3761,Z188⟩,⟨(R u79 Z809 79),(R (R Z2325 u105 105) u125 125),(R (R Z4072 u51 51) u115 115),(R u79 Z809 79)⟩,⟨Z1222,(R u114 Z2790 114),Z1222,Z1222⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3331,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨Z479,Z2031,Z3840,Z479⟩,⟨(R Z930 u81 81),Z2367,(R (R Z4152 u51 51) u115 115),(R Z930 u81 81)⟩,⟨(R Z1335 u89 89),Z2905,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z1655,Z3517,Z1655,Z1655⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1818,Z3632,(R u65 Z70 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3907,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),Z2485,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1441 u91 91),(R Z3183 u58 58),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z161,(R u37 Z1910 37),Z3715,Z161⟩,⟨Z777,Z2264,Z4022,Z777⟩,⟨(R u85 Z1168 85),(R u114 Z2686 114),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1518,Z3306,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z434 65),Z1983,Z3769,(R u65 Z434 65)⟩,⟨(R u79 Z813 79),(R u14 Z2336 14),Z4105,(R u79 Z813 79)⟩,⟨Z1228,(R Z2803 u117 117),Z1228,Z1228⟩,⟨(R u79 Z1587 79),Z3341,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨Z499,Z2045,Z3868,Z499⟩,⟨(R (R Z959 u17 17) u51 51),(R u63 (R u43 Z2388 43) 63),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u27 Z1353 27),Z2911,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z1723,Z3563,Z1723,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u114 Z1752 114),Z3572,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z512,Z2052,Z3878,Z512⟩,⟨Z992,(R u79 Z2417 79),Z992,Z992⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u124 (R u123 Z3086 123) 124),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z116 65),Z1862,Z3661,(R u65 Z116 65)⟩,⟨Z612,(R (R Z2166 u105 105) u122 122),Z3922,Z612⟩,⟨(R u85 Z1104 85),(R u114 Z2580 114),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1500,(R (R Z3207 u122 122) u125 125),Z1500,Z1500⟩⟩,⟨⟨Z181,(R u101 Z1936 101),Z3724,Z181⟩,⟨(R u14 Z792 14),(R Z2271 u107 107),Z4041,(R u14 Z792 14)⟩,⟨Z1200,(R u124 Z2691 124),Z1200,Z1200⟩,⟨Z1537,Z3317,Z1537,Z1537⟩⟩,⟨⟨(R u14 Z471 14),Z2017,Z3825,(R u14 Z471 14)⟩,⟨(R (R Z906 u17 17) u50 50),(R u14 Z2347 14),(R (R Z4117 u51 51) u115 115),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2859,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3437,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u114 Z1758 114),Z3579,(R u1 Z43 1)⟩,⟨(R u43 (R u27 Z532 27) 43),Z2057,Z3882,(R u43 (R u27 Z532 27) 43)⟩,⟨Z1031,(R Z2459 u64 64),Z1031,Z1031⟩,⟨Z1434,(R u57 Z3112 57),Z1434,Z1434⟩⟩,⟨⟨(R u65 Z129 65),Z1869,Z3670,(R u65 Z129 65)⟩,⟨Z617,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3929,Z617⟩,⟨(R u85 Z1111 85),(R u114 (R Z2590 u113 113) 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1507,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z1507,Z1507⟩⟩,⟨⟨Z185,(R u37 Z1959 37),Z3758,Z185⟩,⟨Z796,(R u101 Z2304 101),Z4067,Z796⟩,⟨Z1216,Z2767,Z1216,Z1216⟩,⟨(R Z1550 u78 78),Z3325,(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u14 Z476 14),Z2028,Z3832,(R u14 Z476 14)⟩,⟨(R u114 Z925 114),Z2358,Z4137,(R u114 Z925 114)⟩,⟨Z1325,(R Z2885 u64 64),Z1325,Z1325⟩,⟨Z1647,Z3509,Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1788 u33 33) u51 51),Z3618,(R u65 Z64 65)⟩,⟨(R Z586 u28 28),(R u57 (R u43 Z2080 43) 57),Z3895,(R Z586 u28 28)⟩,⟨Z1041,Z2477,Z1041,Z1041⟩,⟨(R u124 Z1438 124),(R (R Z3179 u58 58) u64 64),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z158,(R u101 Z1891 101),Z3710,Z158⟩,⟨(R u14 Z684 14),(R u124 Z2261 124),Z3938,(R u14 Z684 14)⟩,⟨(R u85 Z1156 85),Z2666,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1513,(R u124 Z3303 124),Z1513,Z1513⟩⟩,⟨⟨Z190,(R u37 Z1971 37),Z3762,Z190⟩,⟨(R u79 Z810 79),Z2329,Z4075,(R u79 Z810 79)⟩,⟨Z1223,(R u114 Z2791 114),Z1223,Z1223⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3333,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨Z488,Z2042,Z3854,Z488⟩,⟨Z936,Z2369,Z4163,Z936⟩,⟨(R (R Z1336 u89 89) u122 122),Z2906,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z1657,Z3521,Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1822,Z3645,(R u65 Z71 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3909,(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2486,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),Z3200,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z172,(R u37 Z1913 37),Z3716,Z172⟩,⟨(R u14 Z788 14),(R u124 Z2265 124),Z4023,(R u14 Z788 14)⟩,⟨(R u85 Z1170 85),(R u124 (R u114 Z2687 114) 124),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u14 Z1519 14),(R u124 Z3307 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨Z459,(R u101 Z1985 101),Z3774,Z459⟩,⟨Z822,(R u14 Z2339 14),(R (R Z4107 u51 51) u115 115),Z822⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u63 Z2814 63),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1606,Z3432,Z1606,Z1606⟩⟩,⟨⟨Z500,Z2046,Z3873,Z500⟩,⟨Z968,(R u63 Z2390 63),Z968,Z968⟩,⟨(R u27 Z1358 27),(R u57 Z2924 57),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z1727,Z3564,Z1727,Z1727⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2590470 ok2590470)
