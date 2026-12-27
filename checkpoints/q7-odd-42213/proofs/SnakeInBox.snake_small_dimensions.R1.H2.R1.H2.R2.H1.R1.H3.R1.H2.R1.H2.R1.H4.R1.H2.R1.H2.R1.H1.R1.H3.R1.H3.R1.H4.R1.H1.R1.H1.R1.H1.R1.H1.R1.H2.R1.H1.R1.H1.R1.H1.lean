import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408201) (lf 155655) (lf 155655)) (lf 10773348927599370608644) (lf 127007486173319) (lf 131407143297191)) (node (node (lf 92919001325701) (lf 3506547) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 16040714439) (lf 140203907735727)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 33538661834773) (lf 122060220809366) (lf 1144052860663316666)) (node (lf 1286173) (lf 68723570860061) (lf 14967070935) (lf 3391763))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 114912455614661) (lf 132506789388489)) (node (node (lf 918828892453707908) (lf 3441023) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 123709085573321) (lf 1657386792661942320)) (node (node (lf 47832446984211) (lf 1966192) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 14967070875) (lf 1139548160517701820)) (node (lf 121508719730829) (lf 1135011022429847708) (lf 1585320401323032608) (lf 3244321))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 5436448837) (lf 68726792429613)) (node (node (lf 6493974569610265067656) (lf 109961363914776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 105015642742935) (lf 16980353243) (lf 1153061708313116862)) (node (lf 999903581619568790) (lf 55530505183301) (lf 1859683) (lf 3244331))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (lf 101716168335497) (lf 8707854109071898083468) (lf 1135037413527748780)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 1080961228892078224) (lf 14765670596) (lf 2097336)) (node (lf 101715631349911) (lf 1531963) (lf 53332690001999) (lf 3227907)) (node (lf 15100813457) (lf 56630151028807) (lf 1062977070778040484) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 1035945575462789254) (lf 1071984270166769830)) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 8781650092566125265038) (lf 140203773255855)) (node (node (lf 12147957909) (lf 109963377180726) (lf 12147957909) (lf 12147957909)) (lf 1387137825643986964) (lf 1794139) (lf 1711436586065690684)) (node (lf 51129505521677) (lf 68723570745373) (lf 17114587351) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 1044949476249747652) (lf 128108474212521)) (node (node (lf 13892722831) (lf 83572547584016) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 123709085573265) (lf 132507192107185)) (node (node (lf 100615582834835) (lf 125357748158536) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 1810525) (lf 1720444884832075870)) (node (lf 8117414157133615939724) (lf 69823216672815) (lf 141302345490641) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (lf 1035923583082487942) (lf 7315497029) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 5839151123) (lf 679987)) (node (node (lf 1253401) (lf 139654083887216) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 15101304989) (lf 141304359002337)) (node (lf 1318945) (lf 13758963909) (lf 15436906723) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 7449747535) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 14765555860) (lf 8523849851)) (node (lf 720660063086346376) (lf 12819341499) (lf 69825364418639) (lf 3326211)) (node (lf 123705863905425) (lf 56630687948871) (lf 1892455) (lf 3277119)))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906250925) (lf 62128917192783) (lf 1144045712428351662)) (node (node (lf 12147925125) (lf 131953610063926) (lf 12147925125) (lf 12147925125)) (lf 101716973740181) (lf 8255135771) (lf 141304224768237)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 53332690051153) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253702) (lf 1044949476249747592) (lf 8855486620552901755048)) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (lf 12819243183) (lf 114912724066449) (lf 141303419347153)) (node (node (lf 14429659287) (lf 123159664394326) (lf 14429659287) (lf 14429659287)) (lf 1396149973036613654) (lf 68725987057741) (lf 141304358985967)) (node (lf 14966595739) (lf 140200551866551) (lf 141302345474209) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3539301) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 15906513101) (lf 132507057627309)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 1728659) (lf 2056371)) (node (lf 18143619751945) (lf 12416639157) (lf 16980353229) (lf 17249050865)) (node (lf 53328528744465) (lf 13490495621) (lf 1603340847750594596) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034107016) (lf 7449862223) (lf 69826438291503)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 1540282755446358086) (lf 8523833403)) (node (lf 828750302635262088) (lf 12819325083) (lf 15101321435) (lf 3482023)) (node (lf 55528357437477) (lf 118211393167559) (lf 1612349146651181094) (lf 3178821)))) (node (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102788) (lf 12101424440460528091144) (lf 15638257865)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 47830433718291) (lf 1753174) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 16846135515) (lf 141304224522429)) (node (lf 121508719730843) (lf 139100905906333) (lf 1585320401457348688) (lf 3293467))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 1794253) (lf 62129722662957)) (node (node (lf 44533509398537) (lf 85772107743256) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 12282159251) (lf 131956428636256) (lf 12282159251) (lf 12282159251)) (lf 101717107957911) (lf 12839366271999406604316) (lf 140204578824383)) (node (lf 14966546583) (lf 17114325175) (lf 1153045214564941984) (lf 3506473))) (node (node (node (lf 40134925950983) (lf 3457383) (lf 40134925950983) (lf 40134925950983)) (lf 1333091880732508168) (lf 13758931085) (lf 139104127393965)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 14832787653) (lf 137454121795762)) (node (lf 1261021641035644936) (lf 12416622761) (lf 9298167940976811278492) (lf 1157564759124345056)) (node (lf 10805813393) (lf 15369543813) (lf 130307766132901) (lf 3359031))) (node (node (node (lf 110512261111943) (lf 3359091) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 14966989007) (lf 140203907735783)) (node (node (lf 86321931657363) (lf 1474612) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 12617996332616565440534) (lf 16980598971)) (node (lf 12550643867) (lf 9224227824150620029082) (lf 140202833862863) (lf 3383707)) (node (lf 55528894341157) (lf 118210990497927) (lf 128108608413863) (lf 3211591))))) (node (node (node (node (node (lf 141838207991812) (lf 3424585) (lf 141838207991812) (lf 141838207991812)) (lf 99517413531813) (lf 127008023044231) (lf 1071984270166999238)) (node (node (lf 110511187370117) (lf 3539315) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 13893165199) (lf 140203773452495)) (node (node (lf 10537345173) (lf 138550545711156) (lf 10537345173) (lf 10537345173)) (lf 33538661720085) (lf 118211594469526) (lf 2072701)) (node (lf 33537319477275) (lf 33538661785629) (lf 17114587355) (lf 3490067))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 132505178595529) (lf 1657386792527724592)) (node (node (lf 47832446984199) (lf 2064508) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 14698569883) (lf 1153060608667254972)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 6241787981) (lf 13429734148748914294828)) (node (node (lf 7674566190327676371080) (lf 117657945423896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 8855446076609906966672) (lf 1007667)) (node (node (lf 14429905047) (lf 131956831289446) (lf 14429905047) (lf 14429905047)) (lf 855785096552530086) (lf 14832853149) (lf 1148555359906676926)) (node (lf 999903581619568782) (lf 55530236715013) (lf 6913040483) (lf 3260715))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222821) (lf 1695823) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 14765670548) (lf 1900728)) (node (lf 101715094462601) (lf 4228358203) (lf 69825498701911) (lf 3252619)) (node (lf 88521223381137) (lf 56630687899719) (lf 1044961022799544484) (lf 3522871)))) (node (node (node (node (lf 9798992004) (lf 3162443) (lf 9798992004) (lf 9798992004)) (lf 125906229469349) (lf 1035945575865442438) (lf 1071983720075411622)) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 11879686309) (lf 1712209) (lf 1144046262788341966)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 6376104027) (lf 1711436586065559612)) (node (lf 51131384602653) (lf 11658617006051033448476) (lf 17114587343) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 936859236700815496) (lf 16175145161)) (node (node (lf 113811198713999) (lf 100065222246416) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 132505178595473) (lf 141303419363537)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711974) (lf 68725987057755) (lf 1720444884832075838)) (node (lf 8117414155484147122316) (lf 1432179320012849198) (lf 141302345490593) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3424613) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 7315628109) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 131951596797976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 6107586579) (lf 1666398938913718322)) (node (node (lf 18143619768341) (lf 139654889193596) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 139103322218701) (lf 17249067249)) (node (lf 18143888220177) (lf 125907840344261) (lf 1876069) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 6375989319) (lf 69826572574799)) (node (node (lf 29139004465171) (lf 117659019165736) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 1761367) (lf 8389615707)) (node (lf 828750302635278484) (lf 12685107355) (lf 12913288357932669026382) (lf 3350935)) (node (lf 1008894837687255184) (lf 56630687883271) (lf 61029808365607) (lf 3309887)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 53331750395977) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995749) (lf 104576584825608357357961242) (lf 141304224768221)) (node (lf 88521223397525) (lf 103915996946589) (lf 53332690051105) (lf 3490073))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (lf 10847144912193109417990) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 927837190414786694) (lf 126453501706256) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (lf 11437260579116744491030) (lf 53332555702301) (lf 141304358887647)) (node (lf 12819112087) (lf 17114325179) (lf 141302345375905) (lf 3408169))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 14027432077) (lf 139104127590605)) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 14698602707) (lf 1859795)) (node (lf 10330320810210796666888) (lf 101717107875993) (lf 14832738461) (lf 17249050849)) (node (lf 1297054836503805968) (lf 125907571875973) (lf 1603336999258325028) (lf 3473717))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 483375) (lf 7449731087) (lf 13503521126143398363182)) (node (node (lf 29139004465157) (lf 131952670539816) (lf 29139004465157) (lf 29139004465157)) (lf 12148170899) (lf 1540282755446358038) (lf 8255135803)) (node (lf 1270064576834273307) (lf 16845889723) (lf 123710025162959) (lf 3514795)) (node (lf 29139809902597) (lf 127007486189767) (lf 1612345298024710182) (lf 3227973)))) (node (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 1026919682362613892) (lf 1477220814650114056) (lf 15638257833)) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (lf 15906349229) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 30238247673863) (lf 1835104) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571364) (lf 14832853147) (lf 1153060609606910172)) (node (lf 103914654638229) (lf 851282596235411612) (lf 1585320401457348640) (lf 3326235))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 1794255) (lf 68727060930637)) (node (node (lf 114908697059469) (lf 98966247473176) (lf 114908697059469) (lf 114908697059469)) (lf 16040583343) (lf 123709085524113) (lf 9445818464106941382832)) (node (node (lf 14429642899) (lf 139653010145376) (lf 14429642899) (lf 14429642899)) (lf 105015777091751) (lf 12839492372788972978204) (lf 1153061709118554334)) (node (lf 14966513807) (lf 17114325167) (lf 9445746397716005126304) (lf 3522857))) (node (node (node (lf 22541129293829) (lf 3506535) (lf 22541129293829) (lf 22541129293829)) (lf 1333091880732491784) (lf 15906611405) (lf 1135039063399366860)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 1080961229026328744) (lf 14832787605) (lf 17248886969)) (node (lf 1261025489527685128) (lf 12416622745) (lf 1826911) (lf 3162371)) (node (lf 15100813469) (lf 1026932878649892996) (lf 128108474179749) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3391859) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 16040730831) (lf 132507192058063)) (node (node (lf 10268876947) (lf 109963242962996) (lf 10268876947) (lf 10268876947)) (lf 837769598330101906) (lf 122609976631495) (lf 17114816731)) (node (lf 14698127515) (lf 1548349) (lf 15101321423) (lf 3178761)) (node (lf 55528894275589) (lf 127007083520135) (lf 131407143526599) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 963883583378350214) (lf 1071984270166999206)) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 16040845519) (lf 140203773452463)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125476) (lf 122060220711062) (lf 68726792364093)) (node (lf 33537051025429) (lf 68723570810925) (lf 140202699579599) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 114912455614601) (lf 15638241481)) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 114912858284177) (lf 132507192107241)) (node (node (lf 10256632912558071889926) (lf 2080894) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1499191) (lf 16846119067) (lf 2089087)) (node (lf 8117288054694580748428) (lf 1564735) (lf 141302345490653) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 7315529805) (lf 13429788191944442740780)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688745) (lf 1728595) (lf 811091)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552530070) (lf 15101305037) (lf 17249067261)) (node (lf 999903581619536014) (lf 1459208065542299652) (lf 194620404039779) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 40133852274697) (lf 40133852274697)) (lf 101716168319113) (lf 5436465223) (lf 69826572574823)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14094467220) (lf 17181769912)) (node (lf 101715631349909) (lf 4094124083) (lf 69825498701903) (lf 3260675)) (node (lf 123705863938201) (lf 47833655336967) (lf 1062975421309026468) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 1646665) (lf 132506789404901)) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 53331750412361) (lf 1080995317645164718)) (node (node (lf 10537312389) (lf 125356540198966) (lf 10537312389) (lf 10537312389)) (lf 103916265447603) (lf 6241869907) (lf 14020088513050138345532)) (node (lf 51131384569877) (lf 103916399665309) (lf 9371954918371161194702) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 8560226109437932765320) (lf 16175145129)) (node (node (lf 11745222791) (lf 1179664) (lf 11745222791) (lf 11745222791)) (lf 7449600047) (lf 123709085556937) (lf 141303419363505)) (node (node (lf 10268893319) (lf 131954818023496) (lf 10268893319) (lf 10268893319)) (lf 1396149973036711958) (lf 53332555816989) (lf 1720444884831944766)) (node (lf 8117414157133615890572) (lf 1432213954964701230) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126800) (lf 1761491) (lf 2056419)) (node (lf 13745439023113) (lf 101717107974313) (lf 123709890863261) (lf 17249067233)) (node (lf 53328528777241) (lf 112713432342661) (lf 59930162274341) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 7449731143) (lf 69826572574767)) (node (node (lf 15944596496389) (lf 123156577386536) (lf 15944596496389) (lf 15944596496389)) (lf 3691405331) (lf 52232641470535) (lf 8389615675)) (node (lf 828746454143238280) (lf 16845873339) (lf 123710025195735) (lf 3416479)) (node (lf 1351717) (lf 12027664488512367419398) (lf 61029808136231) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (lf 810742502202318980) (lf 1477224663142154308) (lf 16175145191)) (node (node (lf 95117487743109) (lf 3473789) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 14967087323) (lf 141304224768189)) (node (lf 121506840682651) (lf 139100905971885) (lf 53332689952801) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 181425459019852) (lf 68727060930661)) (node (node (lf 26939175854089) (lf 131951059927056) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 118207768879239) (lf 125359358771296) (lf 118207768879239) (lf 118207768879239)) (lf 105015777091763) (lf 68725987057693) (lf 141304358887615)) (node (lf 14966595735) (lf 12819292335) (lf 1153045214564942032) (lf 3424553))) (node (node (node (lf 22541666164743) (lf 3408231) (lf 22541666164743) (lf 22541666164743)) (lf 1333091880732508196) (lf 14832738501) (lf 139104127590573)) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 14430134419) (lf 1859763)) (node (lf 10330320810210796666888) (lf 12416639145) (lf 16980353181) (lf 141304224686305)) (node (lf 1297089471455658000) (lf 15369609413) (lf 1603340847750348836) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3506545) (lf 92919001325703) (lf 92919001325703)) (lf 163831125229612) (lf 100949364644900102929432590) (lf 13503584177088541343790)) (node (node (lf 10182728842672787832836) (lf 139649252048936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550856883) (lf 1540278906820018198) (lf 17114833147)) (node (lf 1270064576834265106) (lf 12550824091) (lf 140202833862871) (lf 3522821)) (node (lf 55528894308389) (lf 113812943986823) (lf 1612349146650951718) (lf 3293509)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408215) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026919682631049348) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 62127843385361) (lf 1657386792662171728)) (node (node (lf 47830433718279) (lf 1867876) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163571348) (lf 14967070931) (lf 1153060609606910140)) (node (lf 121508719763613) (lf 1135011022429913260) (lf 12986944728738600452128) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 14631420108) (lf 68727060930605)) (node (node (lf 114909770817677) (lf 100065759117336) (lf 114909770817677) (lf 114909770817677)) (lf 16040452239) (lf 132505178546321) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 15101305051) (lf 1153061709118554302)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 1153045214564843680) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 3539303) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335525) (lf 14832738445) (lf 1080994217999302828)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328720) (lf 14161584277) (lf 2097384)) (node (lf 1261025489527668744) (lf 12416524441) (lf 53332690034775) (lf 3187075)) (node (lf 10805780625) (lf 1630279) (lf 130307497435301) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3424627) (lf 92918464454789) (lf 92918464454789)) (lf 12483674284) (lf 14027448463) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 122609976533143) (lf 17114816699)) (node (lf 120407060603027) (lf 33539064504349) (lf 17114603743) (lf 3227913)) (node (lf 10773132750418941878276) (lf 127008023109831) (lf 131407143526567) (lf 3293511))))) (node (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1035941177416278150) (lf 1044962122311188646)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 16040714383) (lf 131407143362735)) (node (node (lf 10268876933) (lf 1490998) (lf 10268876933) (lf 10268876933)) (lf 1387141674136125460) (lf 999917328870719638) (lf 1711436586065690716)) (node (lf 51129505521685) (lf 68723570810909) (lf 14967038159) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 128106595131529) (lf 15638241449)) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 132506252353743) (lf 141303419363565)) (node (node (lf 10268893331) (lf 123158724870216) (lf 10268893331) (lf 10268893331)) (lf 34638307680295) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 123710025212065) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 6241755205) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 125354526933016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 6107619411) (lf 811059)) (node (node (lf 7896026202252887867526) (lf 139653412798566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828762948696850582) (lf 16980386013) (lf 141304359002353)) (node (lf 999903581216882830) (lf 1459221259950268420) (lf 15504023779) (lf 3326251))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 6376005711) (lf 62129856897103)) (node (node (lf 15944596496403) (lf 100066832859176) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 120960373522580) (lf 2056315)) (node (lf 101715094446217) (lf 8254873627) (lf 69825364451415) (lf 3293443)) (node (lf 123705863938193) (lf 56629748359175) (lf 1062977070777794724) (lf 3211583)))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 44535120453701) (lf 15638257893)) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686285) (lf 62127843434569) (lf 1144046262788145326)) (node (node (lf 12147990677) (lf 126456051843126) (lf 12147990677) (lf 12147990677)) (lf 101716973740197) (lf 6376087579) (lf 1711436585126035516)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 1843297) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469894) (lf 1044945627757707400) (lf 15638012073)) (node (node (lf 13892706439) (lf 109960827043856) (lf 13892706439) (lf 13892706439)) (lf 11879702695) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 12282175639) (lf 139651399532616) (lf 12282175639) (lf 12282175639)) (lf 1396146124410372118) (lf 68725718605853) (lf 1720444884026638398)) (node (lf 12819112091) (lf 12819325111) (lf 123709890896033) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3506533) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 14832771277) (lf 139104396091565)) (node (node (lf 82814444134824463330082835) (lf 139648178307096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 1794259) (lf 2056403)) (node (lf 18143619768329) (lf 101717107974297) (lf 139103322218653) (lf 141304358904033)) (node (lf 53328528777233) (lf 15369576645) (lf 1603340847750594628) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 5302181903) (lf 69826438291535)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 52232641372183) (lf 8523833435)) (node (lf 828750302635278472) (lf 12819325107) (lf 140202833862875) (lf 3449251)) (node (lf 29140078370853) (lf 12027736546106405347334) (lf 1612349146651181126) (lf 3547567)))) (node (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (lf 1026919682631073957) (lf 12101424440460528091144) (lf 132506789404873)) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 30238247673875) (lf 1638472) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447573) (lf 14832853203) (lf 141304224653533)) (node (lf 121506572230797) (lf 139100905971869) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 1695949) (lf 62129722662989)) (node (node (lf 26940249612297) (lf 139647641436176) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957927) (lf 68725718491165) (lf 140204578824415)) (node (lf 14966841505) (lf 140200551833775) (lf 1013431976714698912) (lf 3457321))) (node (node (node (lf 40133852209159) (lf 3424615) (lf 40133852209159) (lf 40133852209159)) (lf 1333088032240467976) (lf 15906480325) (lf 130307497500845)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 14698569875) (lf 1728691)) (node (lf 1261025489527685140) (lf 12416639129) (lf 139103053652125) (lf 17248952545)) (node (lf 10805813401) (lf 13758931077) (lf 130307766132933) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 3539313) (lf 110511187370119) (lf 110511187370119)) (lf 1433773) (lf 14027448519) (lf 13503584176538181550126)) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388627) (lf 1540282755446259734) (lf 16980599003)) (node (lf 10537361555) (lf 16845856923) (lf 15101321431) (lf 3547567)) (node (lf 55528088969221) (lf 127008023060679) (lf 131407277777095) (lf 3342661)))) (node (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1477224663142137864) (lf 16175145189)) (node (node (lf 918820095555379332) (lf 3408255) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 62128917192721) (lf 1657386792662171696)) (node (node (lf 47832447000599) (lf 1884262) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 16846151899) (lf 1153060609606779068)) (node (lf 121506572181645) (lf 1135011022429913244) (lf 1585320401457250336) (lf 3211553))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 1679437) (lf 68726792429645)) (node (node (lf 114910844690577) (lf 1245208) (lf 114910844690577) (lf 114910844690577)) (lf 8781505959783715618958) (lf 8855446076609906966728) (lf 1007715)) (node (node (lf 12282159239) (lf 131956697071716) (lf 12282159239) (lf 12282159239)) (lf 101717107859607) (lf 139103322218715) (lf 1153061709118423230)) (node (lf 999887088542466190) (lf 1613893) (lf 1153045214430625952) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222823) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (lf 1080961229026295952) (lf 14832672917) (lf 17181769912)) (node (lf 101715094462613) (lf 833265998702641304) (lf 69825498701915) (lf 3195139)) (node (lf 15100813465) (lf 47834058006599) (lf 1062977070778040516) (lf 3473719))) (node (node (node (lf 110510650499205) (lf 3473779) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 14966972615) (lf 140203907735759)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 33538661834789) (lf 122060220809414) (lf 16846119099)) (node (lf 981886983818403986) (lf 68723570860085) (lf 140202699612375) (lf 3358995)) (node (lf 10773348923201055662084) (lf 118211393151111) (lf 127008828350631) (lf 3375433))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13c24a6c3e309e1 0x2a4a7c3e90ac2 0x20ea4a8c06f00f6 0x166c4a9c78f110e) (w 0x83c1c9832292ab 0xbbc1a2420f8216 0x2566374872c92af 0x2a4adc6c10e59)) (q (w 0x21224aec0770106 0x257e43688499122 0x1e2c3bc881b09ed 0x13fa4b1c15b12c3) (w 0x227440d49658b0a 0x13dc4b4c7ff12cf 0x25b61f1841b12d7 0x1f842f986c7065d))) (q (q (w 0x208c3b8877310b2 0xf8c11384f71042 0x25be44e87d88ee3 0x55c19689718f16) (w 0x2244447497385ca 0x1c1c4bbc83912eb 0x14c44bdc59b12f3 0x884195497d8c7e)) (q (w 0x1f040ff82750752 0x1d843ae87630f46 0x2ca4bfc0030eb6 0x1b5430240b3857a) (w 0x260e332872a9303 0x10f405080a50189 0x261e367873a930b 0x138c323802d07b5)))) (q (q (q (w 0x133c37b871b09c2 0x262e4b3878a9313 0x1940ad898d89e6 0x1cb4361832c931f) (w 0x1dbc3b988a10fc2 0x10f24c8c81f1046 0x26562bd89938ae2 0x2a4cbc6c909e5)) (q (w 0x138c016899981fe 0x1b3c271499b89c2 0xcb24cfc71b133b 0x1bd438d49a185ca) (w 0x269609885009347 0x22344d3c89d1135 0x49c096800a9353 0x15cc1f885049357))) (q (q (w 0x26be1e884e4935b 0x25d443649b18222 0x26d634e87071367 0x1b8a4dbc0ef060d) (w 0xd7447449b982ca 0x26f63a289a29377 0x1b8a481c903120a 0x1d4c48d49bf86b2)) (q (w 0x17ba4e1c9231383 0x42427149c58b86 0x27263a28922938f 0x1bd438f49cb924a) (w 0x273e44e8836939b 0x274e2cf89d19136 0x21e63bc88790d95 0x1f424eac7450db9))))) (q (q (q (q (w 0x162428049d7910e 0x21cc41049d9899a 0x25bc3e649db90b2 0x277e1dc834893bb) (w 0x24724f0c3b90689 0x177a4f1c8e90c4e 0x273c40d49e58c52 0x20fa4f4c4f113cf)) (q (w 0x27ae2ce883f9082 0x5d6288836702e9 0x22fa1b3c3f70a05 0x15dc28045119376) (w 0x27be360872893db 0x224441c49f189e2 0x27d61e484e093e7 0x14124fbc6f50e39))) (q (q (w 0x227444649f987f2 0x4963c4812493f7 0x23423c4c62b0dc9 0xf2427449fd8212) (w 0x28063ec832a93ff 0x248a501c4b90b7d 0x1ba44908a058ea2 0x281e397872d0cca)) (q (w 0x214c504c89d10d5 0x283631786e29417 0x9d23b9c7730f39 0x167a3cec38306fa) (w 0x20d44094a0f906e 0x284613a84350f8a 0x284e08082f30639 0x27c250ac1010015)))) (q (q (q (w 0x2a237c46f08e6 0x1dac3e3447387f2 0x133427147c784ea 0x285e36385d293e3) (w 0x269250cc3970e3d 0x75c0b449a58b12 0x27f608189fc9437 0x10f250ec55509c5)) (q (w 0x28862a18a1f8aa6 0x288e217844d0861 0x1f3a512c28b04f9 0x21043ea4a279122) (w 0x28ae1fc85029453 0xf242a980ff09d1 0xec61d8827c945b 0x246a517c7450dbd))) (q (q (w 0x18cc3914a3183ca 0x28d62bb85049467 0x211c51bc89d10a5 0x28ee377872c9473) (w 0x17ca51ec6d7068d 0x1f1413a4a3f9472 0x77c2be85bc8f8b 0x2826504889a9483)) (q (w 0x115421e4a438d42 0x149a523c515148b 0x17ba0bec4d702fa 0x2a524c77910a6) (w 0x642525c1350256 0x1f6419741918a6a 0x293e3e68a4d8ef2 0xc1c4ebc9d71125)))))) (q (q (q (q (q (w 0x3bc29a83870e16 0x294e510899a94a3 0x1c2a52ac8871125 0x29661858a5793ae) (w 0x1c2a50ac1111429 0x841904a5b8a6a 0x154422783a10866 0x10f400583c909d2)) (q (w 0x297636b84cf09a2 0xbcc52fc5190db1 0xf441e4800b087a 0x285452e84e509c6) (w 0xf2408684e894bb 0x134421e800b0aa6 0x27fa530ca53099e 0x133c21e8a638aa6))) (q (q (w 0x10cc22784e894cb 0x134421e895d0792 0x1adc3ac4a67899e 0x14643a18a698cc2) (w 0x108421e85150a82 0x139427183c9079e 0x3ec0054a6794ce 0x299c536c10714d7)) (q (w 0x29be044816894cf 0x10ca538c1cf0b39 0x1562539c48b00a6 0x138c52983d70a32) (w 0xbec36c8a7589ca 0x13342804a779496 0x57c0958a7694f3 0x139452384e294ef)))) (q (q (q (w 0x29a253dca6d148f 0x13943a183d907ae 0x4ec005811114ea 0x140227ec4cd09fa) (w 0x292a53ec4cd14f6 0x29d6266815f14ea 0x22ee45d83511179 0x22ec1ab835b11ed)) (q (w 0xbec38986d89177 0x29f40af812b09c6 0x23de123827b099a 0x1eca53fc5110dc5) (w 0x197a540c7cf1122 0x14842c64a8388ae 0x7140de847f150b 0x1b6438984e2950f))) (q (q (w 0x13c1f98a669513 0x178a533c6010bf2 0x133c21e4a8b879e 0x2a3e37f86d8951b) (w 0x2974529810f14c9 0x2976123827704f6 0x13a4532c10d0015 0x2a46529855309a2)) (q (w 0xe1c29a8a570609 0xd641a88a5c9527 0x1f3c1854a5d8dc6 0x2a5e068800a952b) (w 0x294a54cc24d0a21 0x2a6e0278405099a 0x105254ec35f0dc5 0x207a54fc7ff077e))))) (q (q (q (q (w 0x13c4450881f910e 0x2a8e44388029543 0x2a9e20e8aa59076 0x1bd439d4aa98b3e) (w 0x228444387dc9557 0x2ab6396832b0fbb 0x2abe3b788030839 0x1d82454c0671151)) (q (w 0xc3e08ab1910a 0x178c14b865e9567 0xe5413e4ab58bbe 0x21bc44387b4956f) (w 0x2ade1c78ab68f6b 0x203a55cc1c9150d 0x2ac621a80031562 0x1d0a4bcc9790b31))) (q (q (w 0x223c3854abb8da2 0x25dc3854abd8eda 0x1f62560c5a1157f 0xf6455a49cf939e) (w 0x2b1617283049587 0x203a563c88f0e11 0x1afc2e84ac9910a 0x2b36177831e9597)) (q (w 0x177a567c56309e1 0xb941954ad18ca6 0xe441cc827c95a7 0x2b560fa85d28723) (w 0xef256bc9d10e59 0xef60e281bf06e2 0x38a3b4c76b0ed1 0xa4c13e476b85e6)))) (q (q (q (w 0x255c18f831d075e 0x20fc2cc4ad985de 0x208e420882295b7 0x1fc2194add8fc2) (w 0x2b860fa825495bf 0x9f2571c5230db1 0x1bdc36c4ae585ea 0x16844f987ce95cf)) (q (w 0x7b418449f3860e 0x2bae4bb85a095d3 0x16824f4c9e90b35 0x177c48e4aed8932) (w 0x2bbe38386330c6a 0x166a55fcabf0b35 0x17e436e4af193ce 0xabc12f824695e7))) (q (q (w 0x2bde37e827c95eb 0x13dc2cf81151571 0x1de43b7881b1076 0x1a420e87ff1006) (w 0x2be62c783dd0932 0x13dc57dcadd065d 0x2be257ec11f05ca 0x158c57e4af98ac6)) (q (w 0x2ae62c78ab895ff 0x2b1e319876d158d 0x201a580c9750f19 0x10743dc88079082) (w 0x2c1624c8b0384b2 0x2c1e4838afd11f1 0x5743cac7770f29 0x2c2e24f859e9613))))))) (q (q (q (q (q (q (w 0x2c363b187610005 0x572500c7791401 0x5e40e0495592aa 0x2c46031815a961f) (w 0x1c1a589c0690835 0x2b941a24b158892 0xc6a58cc241162f 0x1ddc3dd4b1b85de)) (q (w 0x1f8e3bb87e28f77 0x107258ec23704f9 0x2c860348b1f8932 0x9d23bbc7770fad) (w 0x18cc3834ab39566 0x2b361a88acc9647 0x1052592caa50b41 0x1f0413a4b278932))) (q (q (w 0x2cae363832a9653 0x173a596c3a50e85 0x203c21a4b2f8d7e 0xe4c1c6827c901f) (w 0x21c2599c8d51663 0x2cd641e887190e6 0x2c7a59bc5a10d46 0x105259cc499164a)) (q (w 0x5ec2934b3b954a 0x1e3259ec6fb0b06 0x200259fc7cf1122 0x1eec12b4b419092) (w 0x24840348b1f1012 0x10525a1c91711d2 0x5dc0f54b45900e 0x2d26015831c968f)))) (q (q (q (w 0x20125a5c2930639 0x2d363c8880590e6 0x57206fc0df05f5 0x2a942cf4b4f969a) (w 0x2d4e1a88b1a96a3 0x17825aac35112ad 0x73446a4b578caa 0x2d6e361872c96b3)) (q (w 0x1d6e3ae875b0005 0x1e443aec8730f6d 0x2d760e6859a8f6f 0xb945afcafb09e9) (w 0x45427b4b61823e 0x7d42f1891c96c7 0x5dc0a34b6583da 0x158c5788ace96cf))) (q (q (w 0x2dae37a873c96d3 0x1ca25b6c3a50661 0x2cfc1844b6f8d86 0x2c7a5b9c15d16e3) (w 0x2d0a5a8c49916a2 0xb941974b7583ea 0x2de62b1891896ef 0x2dee072852909c5)) (q (w 0x11545bec5410879 0x2df25bfc4e509c6 0xb42708b7d8aa2 0x14045bf80d10016) (w 0x2de402783fd099a 0x29e448c4b798ab6 0x2e062fc86e3067e 0x245c55c806916a1))))) (q (q (q (q (w 0x1014241892111d2 0x23e25a8c3dd09d6 0x2c4a5bac8e916ea 0x167a5a7c069169e) (w 0x23cc59dc4991676 0x13841df8b59169e 0x2a2438980e51536 0x11fc27d89170db2)) (q (w 0xf745a88b811232 0x1d443a285ff009e 0x8ec45f8af316f2 0x1b8c19b833b067e) (w 0x27d421e44fb8bf2 0x2a2636c86f70e26 0x3940ae8a730b3d 0x154454884e916b2))) (q (q (w 0x2a22539c8370f16 0x29ce5398a91951a 0x29ce53983c91521 0x206c56784c51511) (w 0xfcc48c8a730ef2 0x1b8c19b84fb07ee 0x17fc2fc804f07ba 0x13ee45f8af316f2)) (q (w 0xfdc48c83dd160d 0xc1a539cb79043e 0x1d843b187c10f3a 0x46c1d4805f0006) (w 0xcbc195815d022e 0x1dbc3ec87cf0f1e 0x20e441d87790eda 0x3bc24c859f106e)))) (q (q (q (w 0x23e4490891705ca 0x87c5ac88d5120e 0x24623b0cb790ea2 0x1d842aa899b099a) (w 0xf745838a73009e 0x2bcc27d8b79043e 0x2bfc48c44fb917e 0x272a3b0c90711f2)) (q (w 0x13ee579870309f6 0x272a3b1c3f314b9 0x13c3b1479d8e06 0x2dfa3b1c5ff0bf2) (w 0x24823e0c405099a 0xad448c891715f2 0x13c3718351048e 0x1f0424183fd049a))) (q (q (w 0x1d443a285f90ec6 0x13ec3ce804f142a 0x1b8a3cec8bf15e6 0x297612387c186a2) (w 0x13ec3ce89bf11d1 0x17e44df44fb8bf2 0x29ce41b859a8f3b 0x2a2627a86c9065d)) (q (w 0x138c0ce81990385 0x1e744744a918d9e 0x101423f8a9095f3 0xf642f14a91809e) (w 0x2c1e3ac86dc95ff 0x2c57f86610d6e 0x2a4436c874309a2 0x17e418683150742)))))) (q (q (q (q (q (w 0x13ec50a85ff0c02 0xadc13d82770b1e 0x11dc21b82af056a 0x13c3b1840508fe) (w 0x2c57f8a68861b 0x1b4418ac2f30e86 0x10dc50a858f063e 0x1b7c202847f08ee)) (q (w 0x2c1098a689523 0x1b643a184d114d3 0x101423f8477086e 0xc3454883130dbe) (w 0x9dc15a82af0ec6 0x18042ff84fb0b1e 0x13d2189c04f0bf2 0x206c5444b4f8d92))) (q (q (w 0x1d2c5a14a898fb2 0x2a440f683130e02 0x87c1ee830d0dbe 0x22fc2ff86010bf2) (w 0x9ec13b84fb0f3a 0x101421d82af056a 0xe82186c04f0ec6 0xc341fe84cd14a6)) (q (w 0x9ec13b84fb009e 0x168424584fc861b 0x56c3c7876f1076 0x1a4294811516b2) (w 0x291c48b84e30a02 0xff436e84cd14a6 0x22fc30085f90b1e 0x2be40278a1509f6)))) (q (q (q (w 0x1d8c15782b504ee 0x13f6017800a8627 0x1b44179874314d1 0x1e3e36f831d0646) (w 0xc56368830f0629 0x1b3c35b87430eb1 0xbc10984e50cc2 0x177435b8b42948f)) (q (w 0x2c10c84d109ca 0xc5419081ed148e 0x87c1ee878f0dba 0x22fc2ff86010bf2) (w 0x163c27d879d142a 0xc3415782b504ee 0x101423f8477086e 0xc3602787630626))) (q (q (w 0x2972189c06902b5 0x17e4027879d061a 0xc561dc8742861b 0x95a3b1c0f102b9) (w 0x294c46a478f83ea 0x248a523c04f0f3b 0x241c1728a4714a2 0x1ba44914a47899a)) (q (w 0x13ec45f83fd148e 0x13c5308404948f 0x29760bb81a694a7 0x87c1ee8a470ec1) (w 0x1c2a3b0c30d117e 0x29a61838a478d86 0x1f3e3b687cf111e 0x223e52983f71535))))) (q (q (q (q (w 0x28a63c98a29060d 0x3c402b85311561 0x294e0ab815b0b42 0x24740a88ae90bc1) (w 0xefc3198635082e 0x294c2c98aef0e0e 0x223c1f989170932 0x1f343ff8837111a)) (q (w 0x29443bc88d50f16 0x1b0426485611512 0x2d8457e811f0aba 0x17fc2fc821f07ba) (w 0x13ec49182e5117e 0x14d41c389f28ef3 0x1e7424c8b5901de 0xff42668917111e))) (q (q (w 0x24843bc891907ee 0x13c49289230e96 0xb943b084fb117e 0x279c2cf4761920e) (w 0x2d340ad477989ee 0x29443648b6893e7 0x31a529c6e90a6a 0x2c04d8a9185aa)) (q (w 0x6fc1d7817704fa 0x167c4f38ace8137 0x22b44cd849b098a 0x2a1c0e381d9032a) (w 0x11fc19f833b122e 0x223c371848307e6 0x163c1ee8a5311aa 0x1d8445f85f9009e)))) (q (q (q (w 0x65648c89250ac6 0x724027809b1571 0x26e0e888ad16b2 0x5e40498a9104f9) (w 0xd0409c81c30016 0x120c23b847f0136 0x7445ac88ad111e 0x163c3ac81950392)) (q (w 0x90427d88bf009e 0xf64005409b8ec2 0x2d0c06c891d16ca 0x11fc0e181c516ea) (w 0x223c1dc848307e6 0x87c1ee81c916b2 0x22fc2ff85f9009e 0x65611d88e9061a))) (q (q (w 0x2d1a529c33f0dc5 0xa740e381c5018a 0x1784148800b0122 0x24740f68af71586) (w 0x11fc5ba8b430e86 0x10dc241847707e6 0xc2a048c58f07ba 0xf243b78b650fa2)) (q (w 0x1bec385843d1126 0x2d9454a476f8dce 0x10f441c83c90eda 0x1d0c2ad85830b36) (w 0x3bc29a83870ede 0x244447840511aa 0x65452986e30676 0x13c10f809b0e96)))))))) (q (q (q (q (q (q (q (w 0x22fc2ff86010bf2 0x23a4120830d09f6 0x2af2048c7610476 0x57436c878d0dce) (w 0xcdc0778535070e 0x1b8c3ce806916b2 0xff42668917111e 0x13c474809107ee)) (q (w 0x8ec45f85ff0bf2 0x24627d89230ec2 0x167a04dc3d909d1 0x1a43c741959072) (w 0x23ac2b188f48477 0x134417b86d88677 0x3fc0bb80e289f7 0xc3404888f88ec3))) (q (q (w 0x2c24421409195e6 0x29a2186c59b01ca 0x23e23b6c8970faa 0x1e76371876f86b6) (w 0x1b8a3e8c0910bf2 0x2442fc888f86ae 0x30422984be912f 0x22743d84a538192)) (q (w 0x23da3ecc7d914d3 0xff437186dd06ba 0x2442ff85f9009e 0x1f4644b87d105fa) (w 0x1aea47bc35d0dc5 0x134450e46bb8ea2 0x1ec4a880a1152b 0x77406480c702ce)))) (q (q (q (w 0x25462418477086e 0x22b403382cb1609 0x245c49086e312a2 0x9dc20283dd043e) (w 0x13c1268247055e 0x93412382af0d76 0xabe027840508ee 0xabc35dc9bb0dc5)) (q (w 0x225c04886010bf2 0xad453342af8fa2 0xd7457a824704ee 0x13c15786e30dba) (w 0x225c048858f0bf2 0x5fc07086d8855f 0xabe157892281c3 0x1c1a3e8c1c902e1))) (q (q (w 0x1c0407049518c6a 0x3842928ae281c3 0x71c0e280df03ae 0x91c13d82b7056a) (w 0xbf402786e306ba 0x163428e8a7a81c3 0x11fc2c7804f14fa 0x17fc2fc889701c2)) (q (w 0x38615787030122 0x1c1a28ec3fd14f9 0xf6444684e90a52 0x13dc40d89ab113a) (w 0x45437483dd0ac6 0x1adc31986611232 0x1c0c202843708ee 0x14960af804f15ea))))) (q (q (q (q (w 0x14941fe84cd14ed 0x9dc13d82b514ce 0xd7457a82470eb2 0x17e402786e306ae) (w 0x2442c786010bfe 0x38417e82af0e06 0xddc1ba86d881c3 0x18f41c2870886ef)) (q (w 0x38607089248a4b 0xe722ffc9e70b31 0xe1c46a436b86d6 0x139444e8a9e873b) (w 0x225e08a815f1512 0x26e40eb855909c5 0x1d0c3678897038a 0x10dc21d847f0932))) (q (q (w 0xad45338405122e 0x241c1238277056e 0x1b8c1ab835d15ea 0xf7410f89191242) (w 0x163c30085f9009e 0x1d2c15787030122 0x29d43a1489781c2 0x91c15a851d14f6)) (q (w 0x1b8c266835706ba 0x163c30085f9009e 0xff404882af0e06 0x1b8a070c0e1112e) (w 0x1dbc04842af86b6 0xa4c1d0409181c2 0x17e404886e281c3 0xe7c13c83a28123)))) (q (q (q (w 0x1ca4504869e873f 0x147633682c50747 0x2462fc80910db9 0x1b7a44bc9dd060d) (w 0x15dc53c49b986a2 0x299e1df84e893bb 0x96253ac4770b6d 0x1eec12a4a778f6a)) (q (w 0x1d34048891a94f7 0x246a53ecaf3124a 0x13342724a898e9a 0x2a7e44e88469537) (w 0x2ae61ab812f0689 0xc24571c6c70ba1 0x221c3eb884b15df 0x1f5e44c88930fde))) (q (q (w 0x13d4579c6c50bdd 0x2c1605881c295f3 0x1ca2584c0a70191 0x12ec2154b438cca) (w 0x226e54f889a968f 0x181a5a8c8871141 0x9f25b0c60f0b8e 0x29544254b698d0a)) (q (w 0x13fa5bac70914ab 0x2d245a94b798ae6 0x15b427f4b4985de 0x13542814b7f89a6) (w 0x140a5c1c13d1703 0x4540aa4b85899a 0x1a403188ae82ab 0x2e1e2be873e915f)))))) (q (q (q (q (q (w 0x17c438489fb10a5 0x1b8a4fdc5c30c6a 0x13c1a34b898c4a 0x12043474b8b809a) (w 0x19bc3388a10971b 0x2e4636285f2971f 0x2e4e34f8a0b0bdd 0x18125cac9690835)) (q (w 0x18643714b978b8e 0x21be443886e9733 0x28425cdc8570d3e 0x18f41d383a90ace) (w 0x1cac3948467088a 0x21ac45086a10d3e 0x214c42b889d110e 0x199437482270bea))) (q (q (w 0x2e6e5cd85f0973b 0x19944fd4b9f8c6a 0x19945cf4ba18dd2 0x8418f4b9f8b86) (w 0x1a7a5d1c10502e2 0x1afc2f74ba592be 0x2ea6084831e974f 0x152c5d5c4ad0b7d)) (q (w 0x212e443884a975b 0x1c725d7c841109d 0x2d4442b4bb18c66 0x2166439885896a3) (w 0x16f25d9c5770b79 0x16fa5dac4a70ae6 0x29a44294bb78a9a 0x29a631a870890a7)))) (q (q (q (w 0x1c325dcc4130ba9 0xd1a5ddc5d514aa 0x21322fcc5030bf2 0x7c0b5484d90e6) (w 0x8c272487382de 0x2efe30786e2977b 0x3825e0c6150dc9 0x38618f831d06d2)) (q (w 0x200a5e1c1090639 0x107c351880390de 0xafa437c067093a 0xf743034bc5814e) (w 0x9041a14bc7843e 0x2f2e26284f49793 0x1c8a1bcc17906f1 0x191c38e4bcd8a8e))) (q (q (w 0x206e54f881a979f 0x181a512c2b11449 0x156c0e24a9f808a 0x2f4e08484e497a3) (w 0x2f5638389b30d45 0x107a5ebc3bf083d 0x1b5418f4bd9893a 0x2f762668bd297b7)) (q (w 0x14123b4c7690005 0x1ba45ea4bdf8ada 0x2f862ba850497ab 0xd1a5f1c067083d) (w 0xb2c45b4be5848a 0xf8c2fa4be79292 0xec61db83b097d3 0xc7a5f5c27b0741))))) (q (q (q (q (w 0x198c39e4bed8426 0x1cf415c834297df 0xd1a5f8c6f5076e 0x255e1778957056a) (w 0x10c25f9c5c30be1 0x2d2c18f4bf587f6 0x87c1d283489697 0x2fe62d8817097ef)) (q (w 0x2fee1f185c30be5 0x2b625fec28b05b5 0x2a42444ad992ae 0xbbc5f88ab697ff) (w 0x30061e7821897e3 0xd0a5d7cbaf0f25 0x2d443974c038096 0x215e4438856980b))) (q (q (w 0x177a603c54709c5 0x16e2604c6490796 0x171c3014c0b8ab6 0xa4614885e0981b) (w 0x22b4607c2cb1241 0x304e2eb871a9823 0x1cfa60ac6e90e55 0x1b0c373832d074a)) (q (w 0x10d456487f2982f 0xbbc09789e09593 0x9f41d9873e9833 0xa5410c4c1b95ee) (w 0x121c0594c1d804e 0x37e1ba80de8167 0x2d221bac34f1831 0xd545064b4986a2)))) (q (q (q (w 0x307e3a986e09833 0x21ba237c56908dd 0x1d9c001486f8596 0x1d7e3af80028ecf) (w 0x72001c7650005 0x1dfc067401d8eea 0x1dd63c080ce8ecb 0x9d2067c783019d)) (q (w 0x1efc13a477f8f7a 0x9d63e182748f03 0x10d23c1c80b0869 0x204421a47bd901a) (w 0x1f0e40984348f7f 0x11d221ac8150869 0x206423a480b902e 0x2036413851288eb))) (q (q (w 0x1712289c8290a25 0x21ec36545c5908a 0x204e43e86ca9023 0x1b2a40ac8830d95) (w 0x21fc36548179102 0x1d9644e87648d97 0x1dd2405c89d1015 0x224440647759122)) (q (w 0x20464488810901b 0x1e4a409c8871025 0x210406747939082 0x11d64208474819f) (w 0x1dfa00ec7ef0039 0x22243c1477f9112 0x1d7e445875e8f07 0x1ef23c0c88b0f01))))))) (q (q (q (q (q (q (w 0x22143be47bd9116 0x1e9644287a48efb 0x1fca3d5c8850f55 0x22143fd47ef910a) (w 0xe43380028fe7 0x1efa13ac86704e9 0x20d43cc47bf90ce 0x1fd641a87f48f33)) (q (w 0x1d9a3fdc8350ff9 0x20d43e14767906a 0x1e6e3f6879a8f87 0xd223d7c7ed0f5d) (w 0x10e44c447ed9632 0x206600289848ffb 0x2a413c1f515dd 0x1752094c1330252))) (q (q (w 0x285c182482983ea 0xf44005483583ea 0xba41738ab29083 0xc2c18381f3108b) (w 0x18841e7843290cf 0x8410c487b8972 0x20d243ec31f1696 0xc1241aca271092)) (q (w 0x1ddc425887f95c6 0x18d438488991126 0x1f8c196488183ea 0x15e421e4883914e) (w 0xa6c38f48858ade 0x1b3c444c65d110f 0x138c274888b88ae 0xc72448c547133e)))) (q (q (q (w 0x1b4437e8b4b0742 0x1bf6179831e8743 0x2c3244ec3b10689 0x13cc27b84c907ca) (w 0x2626104831e930b 0x16d2444c8890e35 0x2c662bc8aef894e 0x2222610c4d10015)) (q (w 0x1bd4611c4e108ae 0x1a8a612c5471346 0x18c24f825b0f6a 0x21342e84c278596) (w 0xc1435f8c298fa6 0x30ae31a81f51102 0x139a616c5550e45 0x1b0c6154c2f877e))) (q (q (w 0x45428148819102 0x30c6015831a9857 0x25d42e886bf0e0d 0x126420f4c339092) (w 0x2c96592841e986b 0x2aca61bc2970cb9 0x1cfa61cc2230452 0x45c5864c3b8dea)) (q (w 0x199411385f0987b 0x157c51d4c3f8b86 0x124424b84349477 0x310e31b869c9883) (w 0x572622c6cf0a05 0x89c5f94c4781da 0x312e17883789893 0x3136331855b0e75))))) (q (q (q (q (w 0x1c9e35087270b3d 0x38a627c79510ed 0x5dc17984d50276 0x21dc3934c5181fa) (w 0x218432247279086 0xbb419646458f86 0x166a62ac11718a7 0x2a40634c578abe)) (q (w 0x1e1e001878698b3 0x235262bc52d18ad 0xf6a62dc8ad03b2 0x43c2714c5d805e) (w 0x2a630c55518bf 0x89c2f94c638222 0x10aa633c5c318cb 0x116c38f4c6987ea))) (q (q (w 0x31b61f8896498d7 0x138a637c55113e9 0x19942f74c718222 0x8941974c738b86) (w 0x24c03f80ca98eb 0x10f425280ca98ef 0x30263cc09300fe 0x125c2d04c7b812e)) (q (w 0x30f608d8c3c98fb 0x173a4fcc14113f1 0x1ba45344c7f8c6a 0xe2e3f2838a9903) (w 0x9d61d682750fd1 0x133462f43ad86c6 0x1fa60a08a2a8fcb 0x1c2a515c5870a09)))) (q (q (q (w 0xa9c3954c838dda 0x1dfc3e44c85854a 0xfdc27f47c9859a 0xf143b487f6990f) (w 0x2f12645c0191913 0x1d1c5554bc5876a 0x323e1dc8c3a991b 0x29e2648c14314f1)) (q (w 0xa941954c93822a 0x3de3c380f6992b 0x17ca3c3c5891249 0xa8c5f9403b8076) (w 0x11c42f74c97854e 0xe401d447188d6 0x326622083c48077 0x173a64dc5891295))) (q (q (w 0x12344074c9d8b86 0x328626684e6993f 0x1072651c6330e35 0x11a43944ca580d2) (w 0x1c22653c5650b3e 0x1c22654c6410502 0x162448a4cab965e 0x32be246841c995b)) (q (w 0x32c63208acb1951 0x95a659c2410695 0x13341b34cb5802e 0x32462c48c90996f) (w 0x32e63c8875d04b1 0x57465dc7b704b5 0x32fe35f8ca6997b 0x1caa432c8650ce5)))))) (q (q (q (q (q (w 0x11542ac4cc18de2 0x193c4fb4cc389ca 0x21843214cc5872a 0x90430248618f86) (w 0x1d1c6624cc78cfa 0x3326552841e998b 0x5142814ccb8b3e 0x13342834ccd87f2)) (q (w 0x2a9c2d0450787ba 0x333e4d3872e954f 0x1682668c6f90e41 0x214c12c4cd3907e) (w 0x335e1138c4919ab 0x33663c88805083d 0x106a66dc6cf09c1 0x89c12b4cdd8786))) (q (q (w 0x338652a85ce99bf 0x170c624846d0be5 0x13346434ce3844e 0x33963318728990f) (w 0xf6a673c6150dc5 0x33a627184e508aa 0x245a003c0070202 0x2ebc0ae4ceb80d2)) (q (w 0x2c6c5a4821899db 0xefc20d4cef86a2 0x1e44088880509ca 0x5041ee815b0016) (w 0x1c28084ff022a 0x1ba455f4cf1899a 0x1394294830c99e7 0x2914272430d89c2)))) (q (q (q (w 0x1f8c42e4a4589c6 0x15942af87c299eb 0x15942af880e99ef 0x33ac678891699f3) (w 0x280650087b099e3 0xc32667cccf106d 0xf7420d430d899a 0x5043c88503100a)) (q (w 0xf746154cfb82ba 0x33f630a86dc9857 0x318a67fc74b0db9 0x161c52280e519f6) (w 0x156c18683bf0b02 0x33ac2668007122e 0x161c21e430d99e2 0x33542f94ceb8b02))) (q (q (w 0x27da66ac5c3044e 0x1edc0ad4cf18e8a 0x1a8a67dc2590f6f 0x14a42cd4d018c6a) (w 0x341624087429a07 0xc7a683c477097d 0x254c2cf4d098da2 0x140a686c15d1a17)) (q (w 0x34460a08d0f8806 0x8c05484770185 0xf6c21e84ff0126 0x27c422a854319d6) (w 0x344e266810f09ca 0x22b2664ccc90b31 0x7440e48b591a26 0xfc421e430d861a))))) (q (q (q (q (w 0xc8460e81a29a27 0x321c39986089a2b 0x13344d84d1787ee 0x12c41e684329a33) (w 0x347609d800a9a37 0x13fa68fc6eb0e0d 0x344a690c3f10b0e 0x29e428185210792)) (q (w 0x40409d80e309ca 0x2a071c4cd05e6 0x133468c80e30fd2 0x1486039843081c7) (w 0x91a691c4a50861 0x349630386030572 0x10c268dc07f1a35 0x130a693c073097a))) (q (q (w 0x10a2694c4311446 0xc32695c4310046 0x40427240e381c6 0x30c6618831c861b) (w 0x33c2696c2bb0d19 0x12c42154c6b98d6 0x2ec2697c07f079a 0x33ac27f4bb186f6)) (q (w 0x34ce28c87009a63 0x17445f9824f0d3d 0x5142824d3590e2 0x13540054d3787f2) (w 0x166c4e887289a73 0x34f637487289a77 0x34fe32685511345 0x350616880a7018d)))) (q (q (q (w 0x350e34083bb0e79 0x33be1a88bf119dd 0x35160878b310639 0x1b826a3c7510dc1) (w 0x28c0604d498eb2 0x1c7414b8b529a97 0x1d1437a8bf119de 0x1d4436e4cef86a2)) (q (w 0x38e07189189a9b 0x173a6a7c47b0d1d 0xf6a6a8c3c10c7e 0x11c42cf4d5388ae) (w 0xfb601e83ec88e3 0x1d9c61e822d065d 0x17ba6aac7c51652 0x11c4234c46908ca))) (q (q (w 0x28c049800a88e3 0x13fa6abc0c90196 0x29f43024d598afe 0x101a53ec7250c06) (w 0x35762fb8d5b8902 0x15146afc53d0879 0x358e1b987009ac3 0x35960e8849b0b3d)) (q (w 0x5c26b3c1150691 0x26d26b4c083020e 0xe8a6b5c6650dd2 0x1b821d1c6650dd2) (w 0x67c0504d6d8e9a 0x324147802508ba 0x11fc20540258186 0x11762d884e8833f))))))))) (q (q (q (q (q (q (q (q (w 0x13a26b7c7550e35 0x191c38d4d718a8e 0x35d62eb88889ae7 0x27b26aecd5d0e75) (w 0x10c54f4d778262 0x35e61f18aa8953f 0x35ee1a3804302d9 0x166c4f3c9e709e5)) (q (w 0x170c31985ce9afb 0x360609b85009aff 0x25643748abd113d 0x5c26c1c535070e) (w 0x28f42814d8580f6 0x1d2c3724d87826e 0x362e24f86a29b13 0x101a6c6c0770015))) (q (q (w 0x363e281850108fe 0x4b40b74d9189aa 0x365603781dd1b27 0x365e33383e10bdd) (w 0x5ba6ccc6650e5d 0x14a46be4d9b826a 0xbc2ed82189b3b 0x368652a870e9b3f)) (q (w 0x368e0b5804102e1 0x30026d2c6c11af9 0x2bac3874c0187a2 0x369e5a5821895d7) (w 0x2e444a64da9863e 0x192c10885e09723 0x180c04886049b57 0x36be2e385e09b5b)))) (q (q (q (w 0x36c630785c70bbd 0x4fc0054db38c66 0x13a26dbc1391b6b 0x9145b04db99802) (w 0xbbc6018b549b77 0x2b5e56b859a9807 0x36f630785c71b59 0x1da26dfc66b0e51)) (q (w 0x26146e0c119023a 0x202a6e1c80f086a 0x259c33583df08de 0x276c2f7446f934e) (w 0x31fa6e2c4f71017 0x276c2f94c7f8b86 0x37261fb84289b8f 0x2d0c504ca090d39))) (q (q (w 0xefc2704dcb8cca 0x373e26684e09b9b 0x2f626e8c3cf09c1 0x28dc57c4dd380ca) (w 0x1ffc20e4af992ce 0x375e5a8872a9bab 0xd1a6ecc1451709 0x17426edc21f027e)) (q (w 0x6e40d24ddd8b86 0x131c6be41b5836a 0x377e295855d0373 0x13d26f0c4b90b79) (w 0x171c36c4de3823e 0x138401684e29bcb 0x37a60e685a09bcf 0xc8c18e82f309f9))))) (q (q (q (q (w 0x37b607781569bd7 0x16d2340c6810e81 0xf442744def8972 0xfcc3014df1821a) (w 0x1cea6fac6831be7 0x13344d24df78cf2 0x29d62b98a749bf3 0x19fc6fdc5790e81)) (q (w 0x37fe23e81c49bfb 0x1392700c2970429 0x15f43a04e03879e 0x381e1fb842e9c0b) (w 0x382633f858b0e81 0x2832705c5550e41 0x29ec428435d86ba 0x383637a8d4294f7))) (q (q (w 0x1b72707c77710a1 0x11fc2814e118c4a 0x7745374e138a02 0x38561ad831c94df) (w 0x27c270bc62b19fd 0x1d1461d4e198aaa 0x387630c86dc9c37 0x387e271845509c9)) (q (w 0xc12661ccc309c5 0x21342e94e219c1e 0x16142804e238fa6 0xfdc30c8a229c4b) (w 0x38a62a485b89c4f 0x106a715c4cd1aed 0x2d442f74e2d900a 0x205e41188169c5f)))) (q (q (q (w 0x13a2718c60f0db9 0x1d3436e4e338a8a 0x38de0f085bc9c6b 0x140271cc4cd09fd) (w 0x141271dc4ff009a 0x38ea1ffc14107fe 0x12143474e3d899a 0x38fe30386030486)) (q (w 0x141423c84d30879 0x12c2188a230a06 0x1d5c36e4a238086 0x2f842828e3f1c83) (w 0x2f8620186070096 0x140a721c6470bc1 0x1a45544e458096 0x173c4af869c9c8f))) (q (q (w 0x392632b821492bf 0x25a620d89691bc5 0x76c2dc4e4b80d2 0x393e3668a7c9c9b) (w 0x16d2728c55b0b69 0x175c36e4e538af6 0x1b7272ac99f1ae2 0x1940ad4e578c5a)) (q (w 0x1cec696873e9cb3 0x397631586dc9cb7 0x31ba72fc2e5060d 0x7445854e61899a) (w 0x39960818a1c9cc7 0x138a733c4a30865 0x1d02291c5230a36 0xfec2174e698cfe)))))) (q (q (q (q (q (w 0x39b63678e3a9cd7 0x16da737c57713f1 0x1f341824e71895a 0x39d61e784e89ce7) (w 0x138a73bc5750b69 0xa7432f4e7989a2 0x39f62688e029cf7 0x16da73fc5c70bc5)) (q (w 0x13345bc4e818af6 0x1f6a742c3fd1d07 0x1b3c38d4e879022 0x113422884e11d13) (w 0x3a360ef85be9d17 0x6a2747c5450b7d 0x15f471b41a98132 0x3a4e2698e3a9d23))) (q (q (w 0x1b8a72bc7571cad 0x113c7454e958c36 0x3a5e1ad86e09d17 0x181a74cc4d506cd) (w 0x18641fb8d251446 0x3a6e4e9872e9447 0x27c274ec7511cb9 0x2640654e9f8206)) (q (w 0x1d1c7064ea1896e 0x3a8e1e784289c1b 0x3a961f884a30c42 0x27c2753c40709fd) (w 0xf3c6e74ea98212 0x3ab61d2834a9d57 0x177a757c4d30a01 0x38042ef4eb18da6)))) (q (q (q (w 0x3ace3698e018bc6 0x39f2574c0e515d1 0x4cc6bd4eb581f6 0x3ade1dc834a9af7) (w 0x1b7a75cc7450dc1 0x151c2704ebb8ea2 0x3afe0ef816a9d7b 0x3b06011802d02d9)) (q (w 0x361e02180451b0d 0x223a761c6151d75 0x1eac1194ec58c4a 0x3b2603f842a9d8f) (w 0x3b2e483811f0a21 0x312a766c997065d 0x100c69c4c4b8766 0x1a3a69cc5050a02))) (q (q (w 0xea45084ecf8566 0xbc10a4ed1874e 0x17cc155822e9da7 0x12945ff4ed58bde) (w 0xd44087831e9daf 0xe446684ed985de 0x4043b54cd184fa 0xdc40bf4edb89a2)) (q (w 0x3b76256843c86e3 0xec45b54edf8942 0x47c4cb832c9dc3 0x9f2771c96712de) (w 0x1c7c38d829b06d2 0x211642283069dcb 0x286a6acc4d31ab1 0xdc40df4a1b825a))))) (q (q (q (q (w 0x1ba41c38a5a9dcf 0x3ba61c2870a94b7 0x7fa4fac54513e9 0x1d9c3d2812318ea) (w 0x1c3a3d2c7c51652 0x121c3464eeb850e 0x3bac1824eed857a 0x3bae4ba8a27070a)) (q (w 0x17421f7c46507dd 0x276c27b4eef8c6a 0x17c2778c3e317f6 0xd443704ef390a6) (w 0x262608889889deb 0x17425cbc241172d 0x27bc2794ef78c66 0x3be6031815c93df))) (q (q (w 0x380a77dc6d7063d 0x19e45b54efd899a 0x301660285f09dff 0x1b8a780c7dd0e55) (w 0x156c5a14f038c4e 0x1ba42b187289e0b 0x3c2629a85a09e0f 0x572785c49b1551)) (q (w 0x12042024f0d8396 0x181a788c6051e1f 0x10ca789c23d07f6 0x11442ef4f1588a2) (w 0x3c6633c8a7c9e2f 0x28ca78dc3550dc5 0xd5c60f4a3386f6 0x3c7e3a986dc9e3b)))) (q (q (q (w 0x299a790c6cf09cd 0x1ddc42e4f2381ca 0x3c9e23c85be9e4b 0x2b3a794c4430a75) (w 0x119665384650d82 0x2f021bcc2f506f1 0x185478c4bc18e96 0x3a660958e98994f)) (q (w 0x2d0a78cc45907b5 0x117c73d4f2b96a2 0x300e1a88c029cf7 0x2c6277fc7471dfd) (w 0x13347124b198e9e 0x1ff62a087fc9c4b 0x36421d0c6f50741 0x1bd46354d918012))) (q (q (w 0x1d263a48c2498d7 0x355a612c27f1961 0x15a42374cb183b2 0xb7c13b82e088df) (w 0x1e268800685bf 0x11ba170c74518d5 0x3445c0446f891e 0x31ae2e18ad49703)) (q (w 0x1554087899d1431 0x22bc45488c09433 0x355e0a189069153 0x2aca796c45f0cb9) (w 0xa941b180cd0076 0xcbc12a8309060a 0x1f8c3dd877715a6 0xc12152c22705ca))))))) (q (q (q (q (q (q (w 0x1ddc15282550502 0xa9611382e50f76 0x325c1568a0104a9 0x1d9a500cc49044e) (w 0xcbc00c803b019a 0x21244b783090ba6 0xb943d987b1144e 0x2ace11381f50b86)) (q (w 0x1ddc15280110611 0x11241e242a585ca 0x174c2e880150822 0x2acc12b82a510a2) (w 0x89c2f987c50fea 0x7d41728a010b86 0x1bcc26588149403 0x203c3f783c48de7))) (q (q (w 0x322240ac449078b 0xa0c50088150de6 0x174c2e884110892 0x95467182a510a2) (w 0x89c2f98257006e 0x7ec18442a58b86 0x193c16a86bc8823 0x33147068c1a8d7b)) (q (w 0x1bce2ad8563124a 0x1c8a40ac7511431 0xc5c1ed8ab388ae 0x301c75e85470222) (w 0x1b8445f80e31236 0x325e48c8e97099a 0x201c2da848b0839 0x2fec3b8885b0ab6)))) (q (q (q (w 0x1a41f18227023e 0x331677a89068ee3 0x33123b8c5470ee2 0x2d643798963023e) (w 0x247440a87711236 0x1d4430f8c9707c6 0x245c0348615123e 0x22fc31688e90c56)) (q (w 0x1d4436e87511d2e 0x25bc4b38ecc8de7 0x20564c58de28ee3 0xf8c264811909e9) (w 0x325e71183089317 0xcae1b183650655 0xf6a1b2cb2b0be1 0x2baa2edc02f0bb6))) (q (q (w 0x17ba595c4990c6a 0x338e2e18cc587c6 0x322a711c11f02b1 0x3cbe0ae815b019a) (w 0x15aa798c11909e5 0x13d2418c7bd1062 0x18dc2e74f3387c6 0x138a79ac6c50782)) (q (w 0xbb41974f37942a 0x9fc1004f398242 0x36160828d848403 0x369e0848da71751) (w 0x182279dc1151de1 0x1cc436c4f3d8d0a 0x3d0634287429e7f 0x3772565cacb14d1))))) (q (q (q (q (w 0x2da43054da19b42 0x127c24d892c96d3 0x3c9e79385b89e87 0x16ea7a2c7451555) (w 0x1a822ddc4b30a9a 0x36fa155c2a30556 0x21244134dbf8d82 0x3d264e98b429e8f)) (q (w 0x1412582c3bb1609 0x28427a5c041008a 0x174c2e884490c72 0x3b261e88ec89e9b) (w 0x3d3e37785670e51 0x3d462b385691421 0x3d4e25a84a90879 0x166a7aac6d309cd))) (q (q (w 0x3c6a7abc59f0886 0xf042e74f598c4e 0x1eb41184f5b9422 0x1efc4174f5d8ece) (w 0x17ca417cf290f7f 0x186c78d43e787ce 0xfdc19f86089e53 0x3d7e30c8b99196e)) (q (w 0x3d8614b828b0d6d 0x30162e186651809 0x1e9a3bdc75b0ef5 0x8ba0ffc1ff0ece) (w 0x1a82117cb290f56 0xf7c20a47a78932 0x1b1c2f84f63891a 0x3d963f18a37065e)))) (q (q (q (w 0xea4780cf0115a5 0x6b27b3c22b0ce2 0x2aca0d8c1ab0362 0x7d41844ab388aa) (w 0x3dae368871a9ed3 0xa7614e829b0359 0x3db63c1882b0a71 0xc14183801703fd)) (q (w 0x119e233869c83ff 0xe6a092c75f0249 0x2c6a7b7c27704f6 0x100c3034f71869a) (w 0x15744074f73847a 0xd3c5f64f758ac2 0x41c2744f77820a 0x7c2154f7987a2))) (q (q (w 0xcb27bdc3d109d2 0x10127bec2e5023e 0x7d412d4f7f808a 0x181402786029f03) (w 0x3e161138ad29f07 0x3a9a4c1c6e91305 0x17d27c3ce3d099a 0x18f450845078a0e)) (q (w 0x3e2e3638cc49f13 0x280256dcadb10e9 0x3e1418283a70512 0x28dc4b78a2705ca) (w 0x1ecc42485d10f62 0x17427c6c5c303ea 0x3e3412a4a7b94f6 0x3e461f184149f1f)))))) (q (q (q (q (q (w 0xb9412d8a810609 0x47c3b84f9383ea 0x3e5e08f84f69f2b 0x2f5a7ccc06304b1) (w 0xf745b14bd780d2 0x18d434f4b638696 0x178476985de9f37 0x3e7626488109da7)) (q (w 0x13ca2f2c3d90bc9 0x12c1234f9f8242 0x3e8e2a485b69f43 0xb601680d30015) (w 0x2ea2069c5771c6d 0x379a71bc2ef069e 0x14027d2c547099a 0xa242e84fa7947a))) (q (q (w 0x256c4a64fa9850a 0x3e3a7d5c967134e 0x30e27c7c22703ea 0x2e427d6c2e705d2) (w 0x1dec0354b9187c6 0x1dee1dc8b8680d7 0x96a5c3c3a51c09 0xe946b34e0580d2)) (q (w 0x39160278e449acf 0x2e464b38a371721 0x101a7d7c7c710d1 0x19a45084fb1809e) (w 0x3ed61ab86e09f67 0x3ede570885317e5 0x7d46ee8a391401 0x18d4440838506fe)))) (q (q (q (w 0x3eee42385ce9f73 0x3b547dec7670f59 0x2e3e2958b8e9f7f 0x13827e0c6d709c5) (w 0x17c27e1cde707b6 0x212442b8ddd049e 0x28dc4258d34849f 0x170c4468893112a)) (q (w 0x25343628cc49a6b 0x228440f88571f8b 0x16627e3c5631e0e 0x3f2e24c8fc98ac6) (w 0x2d062e78b410829 0x3f3631c86371421 0x220a7e7caf90f15 0x2d0a441c991132e))) (q (q (w 0x215c6624aa19542 0x2d0c55088a10d8a 0xc12550c3e30cca 0x1242034cc583ea) (w 0x170c0fa8eee9fa3 0x3f4e61e8b289ddf 0xc127cbc5631f2d 0x19bc3944fd585ce)) (q (w 0x159c2784fd78aca 0x217a7ecc3e3098e 0x30e42f9485f8efe 0xbdc09c87609fb7) (w 0x1a420f476189a2 0x3f7e25d85b69fbb 0x3f8659482251619 0x3f8e375850b0e0d))))) (q (q (q (q (w 0x166c2cf852b1881 0x1bb41bf87089fcb 0x27727f4ca111fcf 0x1ba45a14feb8286) (w 0x1b43be8b289fdb 0x1df629a8b5c80db 0x1ea25aec3c10829 0x3fc61188fef8f02)) (q (w 0x26a7f9c02302e1 0x1afc2f8409b821a 0x3fde3328b431feb 0x2c325c8c2271721) (w 0x1e1407a4ff98246 0xab42f840f58eb6 0x12642cc47858552 0x3ff602481be9ff7))) (q (q (w 0x5627ffc21d04d5 0x1da2800c055023a 0xfac27a50038246 0x8ca802cdc10ed2) (w 0x401e12b825b0546 0x95a804c06304b5 0x1cc658500b807a 0x323c4924cb18016)) (q (w 0x80412c500d920e 0x3b1c594420184ae 0x3fdc5fb8d989d8f 0x403e122860697ef) (w 0x401a65ac0111969 0xb0c59450118f52 0x40563778434a027 0x7d417281ef12fd)))) (q (q (q (w 0x146051805092ff 0xd8e37883630e59 0x405e16482c51651 0x95a163c2c72025) (w 0x2ca416382a300d6 0xdfc7ea406b961a 0x30e40358254858f 0x10d43d7823280d7)) (q (w 0x1c1a3d7c3df07c6 0xdc8054fd58d86 0xe401a8256806f 0x241a01bc03709ea) (w 0xe0c1854039991e 0x89c2fa500b83de 0x406636685dea027 0x314a80dc60d0bbd))) (q (q (w 0x195410a4c538242 0x406e2e3901aa03b 0x49280fc2eb10f1 0xb143514125819a) (w 0x2a810c69d0cee 0x1bb480f5023824e 0xe2e3bf838aa03f 0x1972418ced11061)) (q (w 0x117e390845f053a 0x904168867d1789 0x117e22f81aca04b 0x10a2813c6cd0e75) (w 0x192c2f050298c3a 0x9f2311c623040e 0x3b9c0e2502b8776 0x3b52773c12d015e)))))))) (q (q (q (q (q (q (q (w 0x24c018403b8076 0x40b636183049dab 0x1c2a73fc6131cfd 0xb8c408502fa05a) (w 0x40ce1f284f4a063 0x3d0281aceed0389 0x48c8194f418776 0x175631a85d4a067)) (q (w 0x9f281bc0a70181 0x6b40d3809702f2 0x79446a41a78722 0x3dc61058f70a073) (w 0x40ee1da83af04f9 0x78c2cf849f1159 0x162c21e503d8392 0xa4c391503f8b06))) (q (q (w 0x2036375880ca083 0x1a82821c3bb1661 0xaa411850458cd2 0x314e79c8c530463) (w 0x9f2143c2870609 0x1a7a823d03b161e 0x2e5427850498cda 0x191c80c4b9587c6)) (q (w 0x412e2218414a033 0x181a75fc12f1d7d 0x1812788c61b1e22 0x276c799504d971a) (w 0x413e73d803093b7 0x17d2828cb350d41 0x3bb40e1505396a2 0x27363a289cc9ddb)))) (q (q (q (w 0x208c42c88a51fed 0x19f430250559042 0x9f457b8c4aa0af 0x41666e38de29897) (w 0x375282dc11f02ad 0x2e9a82ec46f07be 0x195413e4ba78cca 0x2cbe5978950a0bf)) (q (w 0x17825cac55b1729 0x2c347ba4a839506 0x1c6c2288e8ca0c3 0x204c44950639112) (w 0x126431a8b40a0cb 0x419e64290489683 0x158424883e90ef1 0x3e2631d8f88a0d3))) (q (q (w 0x1d0a7fec04d1ff9 0x33640ad506b8d12 0x41b6402841c99b3 0x179a837c54f1c99) (w 0x9f2838c6490796 0x2c7482b42f185e2 0x3e2c196507384fa 0x209441087e310b2)) (q (w 0x3d141d286631e66 0x11dc2054f8b9c36 0x182283ac42f0866 0xf8c63950778cc6) (w 0x81c148826aa0f3 0xa461f28ab0840f 0x2fca83dcb3f02ad 0x2e2c0054dd79bae))))) (q (q (q (q (w 0x41fe10f832ea0fb 0x19941f18af91ba9 0x420e15483aca103 0x421e7be9085865e) (w 0x2532321c85f0c85 0x36ca42fc4990bfe 0x202a6d9c69d077e 0x2a841f1894d0d7e)) (q (w 0x74424f85a09017 0x2c3e1d98b0ea113 0x16fa845c3b50695 0x15f4726508d8966) (w 0x423e0bd81a49c9b 0x420a848c3b91571 0x1eac7ba5083870a 0xfac1f48ab0a127))) (q (q (w 0x425636a860a9563 0x41da84bcb511b31 0x127c350507787ba 0x426e202860aa133) (w 0x427634283bb16d5 0x1a7284fc65513ed 0x202a850c46f10d6 0x1e2c0ab480b8cca)) (q (w 0x42961c8871ea147 0x2cd634e8b350b3d 0xa92672cce51b59 0x7cc4bf50a7946e) (w 0x2bee57d84f292ff 0x2e6a854c82309e1 0x121c1de4b9b8582 0x2d82855c687090a)))) (q (q (q (w 0x2fda856c2bd150e 0x28dc4d384f3022a 0x19c5ec50af92ce 0x2f8e24d8be297b3) (w 0x42c630a861f1279 0x42ce48486251219 0x214442387bb214d 0xb942e181f50ba2)) (q (w 0x1cf42428c3aa14f 0xdbc36c50b58dea 0x9f428a85170e7e 0xb8438f8655087a) (w 0x34924fbc6f513ee 0xae45b04f0f9e1e 0x22b285bc68f080a 0x2c4285ccccb00ce))) (q (q (w 0x74477c4b1183a2 0x74458589531df3 0x96c3d590169617 0x32ec0ac47aba00e) (w 0x219e80588669977 0x27da5b6c7e316d9 0x36f434186850722 0x28cc41349f78b8e)) (q (w 0x427c60d48278616 0x30ee61d83bb156e 0x411a84fc67b0c11 0x9048565047890a) (w 0x42b4823868ea15b 0x2cfc0ac5047a076 0x42ee37988f8a15b 0x2bea85ec2bd150d)))))) (q (q (q (q (q (w 0x178a85fc123044a 0x178a80ec5df203a 0x181a860c3d30426 0x83473f50c38096) (w 0x269c7fb4e7f87a6 0x413430350c5946e 0x9f485e8606a18f 0x42f617a83371302)) (q (w 0x427a864cb3f0615 0x152c21e509f87e6 0xf2c56850cb8a7e 0x4336327827c95a3) (w 0x1ad6327828d0d69 0x37ca584c2d11611 0x2d6c1844df38cf6 0xde61bc827ca19f))) (q (q (w 0x3b8219ac3350db1 0x1410a46a58d4a 0x3b4c14585e0a1a3 0x41de10f9076a1a7) (w 0x3f6a352c64f0d49 0x1e3a7edc2e905ce 0xecc81550d5843e 0x40ae81d81c48767)) (q (w 0x36ba86bc12f02d1 0x12940614daf8c1a 0x32ce81d8cb2a1b3 0x436e36686e719c9) (w 0xdec3198c290609 0x1a363468b6a9853 0x394a5d2cba51bb9 0x40ec3f650dd8942)))) (q (q (q (w 0x40ec36a90bc8fdb 0x4bc0b750bd8fda 0xda870c35721bf 0x229c45087bb103e) (w 0x417e37c905ea1c7 0x1c8432a903b06f1 0x194c2ab871a86f3 0x3e143ee8d988aaf)) (q (w 0x19946de890ea1cb 0x1540ad50e78cc6 0x1c7c84e8390a1d3 0x43b62288888a1d7) (w 0x1c8a877c1e50b7d 0x417e1c8871f20be 0xe6a346d0b50d19 0x43b438d50f186d2))) (q (q (w 0x43ce120908aa1db 0xd2c343813f216d 0x183c12083b5172e 0x180c1228404a1eb) (w 0x2d5a87bc68f0c0a 0x5ca5abc6552082 0x152c4ca450f8a1e 0x77c3a985bf0b7a)) (q (w 0x41063428b968a97 0xc527d9c6671f65 0xc561dc812f206a 0x32ca81ac1ef0609) (w 0x171c5ab905f217a 0x32ce341898696af 0x2c405682bd2135 0x3dde1778f76815b))))) (q (q (q (q (w 0x427a838c62120e1 0x162c582509b8c2e 0x185e30b8df2960b 0x1a92625cb311895) (w 0x2477346a58d5e 0x37ce34190aa8d5f 0x314a056c2b70159 0x123c82e42b78002)) (q (w 0xa960fa82a498a7 0x28c23d7c3e50f5d 0x3f0418e4ee7a07a 0x3f061cb810f0aaa) (w 0xde2357c43b0d5d 0x1d4c70e43798722 0x41761ad8b98a07b 0x302a711c0691c45))) (q (q (w 0x1be48664c0b8392 0xe461c8871f0e46 0x41bc7938bad1325 0xa92391c54f03b6) (w 0xd2a4c9ca370eba 0x1dc2184bad8da2 0x17ce67a85f2a0df 0x19da84fca4d0f15)) (q (w 0x5ec0e04faf9f5e 0x42f651390cea157 0x42f2866c1f30611 0x7d43d987b1134e) (w 0x41643638b5ea17b 0x1d1461d5059823e 0x162c1dd906a9877 0x433e05490d8a0d7)))) (q (q (q (w 0x171c307868314f9 0xf8c3329012a1b3 0x43ee3a88cfca1f3 0x24ba4e7c9cf0b41) (w 0x1ad438e50fd945e 0x3bfc33c83b10c9e 0x16e233cc6f50e8e 0x3a0235ac53f0ae2)) (q (w 0xfec005471d8942 0xd2c1d2872e9d03 0x181c30486d50cc6 0x2b3c27983dd022a) (w 0x43fe2b18967134e 0x40962aa90250721 0x2dce03481f516e5 0x7d45138849104d))) (q (q (w 0x26364c68156904f 0xba408c907b0611 0x132408c898ca0f7 0x25864b08156a203) (w 0x1f0c1f7850d09e1 0x47427943ef8ff6 0xfbe3e183ef0a1a 0x10f2286ca271e8d)) (q (w 0x1ad67938e8b0d6a 0x3d1e2a381c90b7e 0x3732881c6f71111 0x436c39051058d9e) (w 0x1ec428689a70c66 0xac6dc51078f66 0x177c80e82970e2e 0x36e61e78a8b0dba))))))) (q (q (q (q (q (q (w 0x417c5ab833921e9 0x167a19cc60f0dbe 0xf2421e4b57a0a2 0x10cc28483f320a3) (w 0x2d5c2458c410862 0x14c02a805d0ed2 0x2dbc184505f997a 0x210c41b8777134e)) (q (w 0x1ca437887c4a1eb 0x143440e889f07de 0x166c7ab84910d36 0xb1416490f50b3e) (w 0x158c20685e920be 0x1c9a1f7c1f520f6 0x29ec3dd90bd0d2a 0x1d9c3d6823315c2))) (q (q (w 0x7d465e805500ba 0x14340ca40558cda 0x170402a86970d32 0x41ec1f786631b5a) (w 0x7d42b186190bd2 0x96c0a789ee80ab 0x21ac3dd8967134e 0x1bdc27d414f90ee)) (q (w 0xf441e4800b087a 0x10c421983fb07e6 0x441c38a84fa832b 0x2a7c03f825b0016) (w 0x1a84245819500a6 0x158c58588ad029e 0x1d4449087031396 0x1b745ac855503ea)))) (q (q (q (w 0x53e30c8dad0cc6 0x181c27d8de71d01 0x10f412086f7099e 0x275423d84b11a9e) (w 0x65630c86dd0ea2 0x32c2119c0ff1529 0x53c0ca82c118ee 0x158c58588ad1b5a)) (q (w 0x1d4449087031396 0x2d6411985550392 0x1420a7c6190dba 0x9141fd813f00e6) (w 0x1b4c6f3800b07df 0x2d642aa8233029e 0x158c58588ad00aa 0x1d4449087031396))) (q (q (w 0x247447c86190dba 0x15630c86e306be 0x158c41388431a05 0x574492878d0f2a) (w 0x247403487510cf2 0x53e48b8921120e 0x2d6445687512049 0x53c0e88921120e)) (q (w 0x167c2ae87ae829f 0x210c31b878f1642 0xb14286875d100a 0x32f43c687910f2a) (w 0x1a424c81f502ba 0x2bb233cc917123a 0xf0c7de46958a52 0x56461a90070232))))) (q (q (q (q (w 0x1e343d988012002 0x438c86d469780d2 0x382c2b191070f56 0x272c1bd86c905ce) (w 0x209c18583090c66 0x155434b8a270a1a 0x24745ac806903ea 0x19e42f48703122e)) (q (w 0x2b520a7c8f9029e 0xdec3638e0b220a 0x143418583090c66 0x155434b8a271092) (w 0x245c48e8b5903ea 0x185447c89210cf2 0x1562f48055029e 0x53e38189c30db9))) (q (q (w 0x1d7c24583c31fb9 0x72408c87a90b7e 0x40040ae8159200e 0x209c3c687b31002) (w 0x24742a3806903ea 0x1c0c4e1891b122e 0x1544e18e1d11f2 0x55a02ac5e90e06)) (q (w 0x158c806467992a6 0xce234bcd0d0ab6 0x7245ac855513ee 0x241c78f84eb0d2e) (w 0x53c49089170932 0x434c62c43398c1e 0x195404b90f71a9e 0x42da34bc5c704ee)))) (q (q (q (w 0x1c4409f83790d0e 0x155434b8ed3208e 0x343445681c916b2 0x27244e585631616) (w 0x241c03484990672 0x1c0c27589171242 0x171c6dc8f1f11d2 0x43ec307814f1b7a)) (q (w 0x15645f88e900aa 0x53e03484991a19 0x2bfc19cc02b09d1 0x221c4d1437987b2) (w 0x11942cf46978dea 0x1a662a8843c88cb 0x6b238ac1db1fbd 0x712393c093021a))) (q (q (w 0x184454547af8152 0x11e406448778b8e 0x152443c0a9038a 0xac413e40559e52) (w 0x15602a89068563 0x3ffa4fbc4950d39 0x182253dcecf04ee 0x41b43c84a95880a)) (q (w 0x2c2e30d8f1e95c3 0x2bfa62cc5830879 0x2d8a106c5c7041a 0xe9433186091302) (w 0x43fc360895b0e52 0x2d8e4d389670ac6 0x159c26386ef0a25 0xdf41c187c48a27)))))) (q (q (q (q (q (w 0x10441e18a169963 0x3cd44074a1783f6 0x340e2798985098e 0x3ef64b3856308de) (w 0xc1a7efc44d07b5 0x13247ae4fff85ce 0x1dc483b89eea01b 0x6a432e50259f2e)) (q (w 0xb3c13e8cd102f2 0x3fc52e41a985a6 0x171c8268b6094bb 0x186c13582cf0352) (w 0x2c11e826b05ae 0xdec0f6872714ba 0x155430d83070612 0x13cc1d4900c8353))) (q (q (w 0x47c4b38ee30ee2 0x3b8e2aa90ea99a3 0x47c4b389a72049 0x6a4456500d8ac6) (w 0x14c0e48b5903a2 0x1e2c3e6815902ae 0x1b744ea89cb201a 0x1c0c585861b1236)) (q (w 0x23e402a82e5023e 0x2d847b4891c8353 0xcbc590821f07ba 0x1e44513896f100a) (w 0x47c711878d0f16 0x2e6448b4b0b85ca 0x23a448d89211616 0xc941af8ec3183e)))) (q (q (q (w 0x15647c81a900aa 0x13da0d4c7771ed1 0x186c1af4b0b807a 0x15602a88be9d87) (w 0xeec3418b7d1dc9 0x4292812ce1b1e8a 0x76c46a50478aaa 0x13a4445899ea09b)) (q (w 0x21fa445c555143a 0xf5421e487f83ea 0x41b61df8f54a0bf 0x107c20e83c10521) (w 0x261423688648523 0x247220fc4f713de 0x7d4803446d9a06 0x139c24a8bd690cb))) (q (q (w 0x261426284c7101e 0x1d7c8084bd789e6 0x41de3f883c6a023 0x256a852c11d21d1) (w 0x107c4f784f3055a 0x7d40f787a4883f 0x334401e8f968f4b 0x158c08f89670ee2)) (q (w 0x1dc45858cd0a16f 0x241a585c967023e 0x21042744cd19e52 0x158c53950bd8466) (w 0x1d4c718889094e7 0x154072891b21b7 0x2352874d0fb21c7 0x39427984c5143a))))) (q (q (q (q (w 0x43ae4b3856301de 0x7d45b2860f1239 0xefc3dd8f55200e 0x1ea42cf8ccb1086) (w 0x245c3af85550932 0x17a447488d51242 0x3a407880ef01ca 0x52c0a6811d0ac6)) (q (w 0x155485e4b65a1d6 0x18645b1824511aa 0x2d9607780e516ca 0x138c1fd83d11841) (w 0x42f630c84310866 0x1fc43d48865078d 0xf94223875b0ebe 0x1a45908c351f96))) (q (q (w 0x219641b87ff0f62 0x2c0ca8a9f2179 0x8cc36983d11b5a 0x245c30c84e309d2) (w 0x155458888ad10ca 0x17a446a892111d2 0x3a407880ef01ca 0x2a0cacb650f16)) (q (w 0x8c36984d1153e 0x186485e84e309d2 0x43cc36b8a1c90cb 0x237c45a81d9034e) (w 0x43ce24c8916a17b 0x122c4328f43217a 0x52c2cd859f0a52 0x2d9441b8195022a)))) (q (q (q (w 0x241c2b180ef01ca 0x43ec8748cd100aa 0xf7c5b0846c832b 0x158c08f8f9707ba) (w 0x3c44836841688db 0xcbc7ae803307ca 0x8dc23688250fc6 0x2d6445681a70542)) (q (w 0x167c29481c902a2 0x39427584991f96 0x103442387ff023e 0x93485b88371aca) (w 0x3c449085630bd2 0x353a0d3c2e501d2 0xf24301843d0d0e 0x13a421086d3099e))) (q (q (w 0x245c2aa8865143a 0x186c0d3823791aa 0x69e077872501ca 0xe9c4bf901704b5) (w 0x2c3441289910fc6 0x2c8462983e517ae 0x15543d887ff00d2 0x235449090eb11d2)) (q (w 0x3a407880ef01ca 0x69e0d3811f0ac6 0x105e4b389a7083d 0x69c11b8619122d) (w 0x3bc39280e521c6 0x65687d819500aa 0x10f20d3d0fb21b5 0x65447c423788f6)))))))))) (q (q (q (q (q (q (w 0x107e17287a4832b 0x2492236c6f51dc5 0x3bc46a47a5832a 0x2d96685815a92ff) (w 0x1a0c5ebc58b1e89 0x1d14236897e9dc7 0x1a623d2c0550f4a 0x350c77285830b16)) (q (w 0x1bd43a38eff1bee 0x156c3318b348e8f 0x3b943198c1b16d6 0x1bd438189030d2e) (w 0x7345be8499120a 0x4274236890111a2 0x387447d8ee30e8e 0x69c47e89050e8a))) (q (q (w 0x15407281950f4a 0xa401180c280ab 0x13ca236c3db032b 0x13247cf4747898e) (w 0x167c62b8c9e91a3 0x132427948fd9eae 0x2b4a480c0f5024a 0x2842481c3a90442)) (q (w 0x15445f49058a66 0x25fe01190d680ab 0x8da5b5c0a30185 0x48c63a4237889a) (w 0x327e259843c98eb 0x280c2df8f270ffa 0x280e0ef87550a8e 0x30ba6a1cae31989)))) (q (q (q (w 0x30be413883501ca 0x3b8e41a8f230615 0x3bfe07580f30ecd 0x1b3c7a1c3db1d79) (w 0x183c2df90631d16 0x1d4c81e810702ca 0x69c60f8f1f0a8e 0x3bfc6584f9fa1f6)) (q (w 0x418e3f18f849dff 0xf3c3108eb11c05 0xba46454eb18c8e 0x133c270506d8616) (w 0xa9285ec541216f 0x1d7442c8f6901e6 0xb943ed87df144e 0x55c59f8e5ea1af))) (q (q (w 0x3bc5148156a1b7 0x28a6172811f039a 0x289c4b38997060d 0x438e0ab878d0f16) (w 0x5743c68a2710cd 0x43a60e680ef00d2 0x2d72875c6d70685 0x2a140e24b5d8926)) (q (w 0x221e0538887037a 0x1b62542c11f1621 0xa3435c50f5899e 0x382462c464f8c9e) (w 0x34fc37a8ee51c36 0x19fc5eb4c599c1a 0x34fc62c8541087a 0x3166329843c97af))))) (q (q (q (q (w 0x1eec3bb8cb51ed1 0x7d48538ddd10a2 0x2b3a69fc22705ca 0x87c79d50a78d92) (w 0x2c3279dc343068a 0xe9c59487c900b6 0x3ce463a89030506 0x435c69f8ad304ae)) (q (w 0xb941138f8d1f1e 0x2b840ae50f783ea 0x43fe15187c895c3 0xb9469f8bb11989) (w 0x3dac614871e9763 0x30a61a58bad05c6 0x214e5fd88530f1d 0x1d9c5138849142d))) (q (q (w 0x44040ae8cb10f1a 0x23545ac80ef21d2 0x1a442982230452 0x4326864815ca1d3) (w 0x1dc4851510581de 0x27ce4f9841ca147 0x2d7c19786c50be5 0x2d7e83f86068be7)) (q (w 0x17ca83fc61f19fd 0x13a282cd0590d92 0x1bd44d1888908ae 0xcc467a8c48a20f) (w 0x386c7a283a50cc6 0xefc4145109844e 0x1b3c31984e72217 0x443e63a8efea21b)))) (q (q (q (w 0x1b3c3638ef71add 0x21242a38c2f198a 0x443438f4ef783ea 0x39477b837b179a) (w 0x3bde4248547104e 0xc2a886c1151759 0x15bc6fb51119c1e 0x3bde5138ef69bef)) (q (w 0x2fea889c19b133d 0x15ec0e34bfb844e 0xf0c2e940b18162 0x47c86d41f783ee) (w 0x445e326843ca22b 0x3d0a88cc7fd133e 0x3f127a1c5471bce 0x47c82c4fc58cc6))) (q (q (w 0x416288dc22720b3 0x182a88ec22707c6 0x447e34382430802 0x44a890c4a10b69) (w 0x12b42da512381a2 0x225e44b8f7ca24b 0xcb25b8cb711c45 0x21545fd51279da2)) (q (w 0x144447c89171dee 0x3ed44835129983e 0x44a2896c8bf2257 0x44b487d891f0de6) (w 0x18c47cf88bea253 0x3d0a894c6dd2252 0x1b3c75e4f438d9e 0x2f3438f8d53225b)))))) (q (q (q (q (q (w 0x44be18b81111aa7 0x307c1928a0306bd 0xefc5ca85b4a263 0x44646b884c5094e) (w 0x394a5cac547180e 0x151c88c8d71894e 0x44662a3912e9ca7 0x3af42ad84c51299)) (q (w 0x106c24583bf0b6a 0x1e444b38805194a 0x2e54072815d0f16 0x280c4638f4700d2) (w 0x151c36e90b107c6 0x3d0a494c8ef1252 0x42c62a390ed1d16 0x42f272ac5471ca9))) (q (q (w 0x44b2609c6f71826 0x151c5e6871f0bae 0x31647448ebc8baf 0x3c7a62cc54720be) (w 0x1ddc5d84e898bae 0x1b247994ebd90ba 0x2be0578488a25b 0x44ce46e81cd1191)) (q (w 0x124c89ac5330b41 0x5a42688d8ca26f 0x18cc6a1513989c6 0x7d438f89a306f6) (w 0x18cc6ee4d438dea 0x44e67bc9138a277 0x209c38d80e51e41 0x3de44d591389e43)))) (q (q (q (w 0x238c64788d2a273 0x44fe2e18470a27b 0x450608185552271 0x416a8a1c2d104f9) (w 0x234407a505b839a 0x451e14682daa28b 0x42be5a186c1215d 0x202e55086c11015)) (q (w 0x4312550ccdb0e3d 0x1b3c6514cdb844e 0x21fe4248c2f10fe 0x4241a7812f15b1) (w 0x328e3678e64985f 0x14ea89ac4972269 0x2a7c065453b8f7e 0x62c0c3830a8f7f))) (q (q (w 0x33148368834830f 0xf0c61a418b83ea 0x155422f506d80c2 0x452602e8dc088bf) (w 0x3ef4801c8d12005 0x41b4299852d086a 0x452e4b38fcb08de 0x2712623c05d188d)) (q (w 0x11928a6c66707d2 0x3da2232c9a712ce 0xab43394c8b9916 0x184421946738e52) (w 0x2c343d081d2a29f 0x373420d515191a2 0x454e4a683e3098a 0x455625884a50879))))) (q (q (q (q (w 0x221a8a0c1d72281 0x14b4620488785a2 0x285a8abc59f0b36 0x124c21a515981e6) (w 0x3d3e3328f4ea2b7 0x3fe28aec3df1a05 0x541e34ff98242 0x409220ac41d082a)) (q (w 0x13bc5af50258dea 0x47c6f64b5f87ba 0x3c407487689bdb 0x18a41e7842ca2bf) (w 0x1b1427685eea2c3 0x42be4d390aea2c7 0x177a8b2c6291515 0x459e25f8451089a))) (q (q (w 0x2492589c3e31625 0x247447c90791a86 0x198c5c34d439242 0x45a62678b3c970f) (w 0x45ae21980450851 0x10f28b6c57b015d 0x45c6251916f895e 0x13da66ec05f19b9)) (q (w 0x3cc28b9c11d07d6 0x262c7df4f318992 0xca42fa4fbf87c6 0x4592194ca3715f2) (w 0x10ca8b2cdd10da6 0xb2c804517584ca 0x45de25280c6a013 0x42528aed15d09ed)))) (q (q (q (w 0x187478950958d1e 0x30dc1904f138da6 0x33407a4c378e42 0x17762ee8320819b) (w 0x9aa2f2c2130bc9 0x202c49051798566 0x3af675e8bfaa2f7 0x158c48f917b122d)) (q (w 0x1c0c4e589c122f7 0x45fe36e917d8ea2 0x46067b48eff1989 0xcec479880b11e9) (w 0xcee27588ed11e2 0x247c48e8ebd122d 0x1bd475c88e90ede 0x3af465188d491e3))) (q (q (w 0x249448f891d21ee 0x1d4447888e90d26 0x23e448b917f0c62 0x23c43a8912a91e3) (w 0x22fa478d17f0c62 0x23a448b891f223a 0x15446a148f591e2 0x40fc3bb8849146e)) (w 0xe440488010ffe 0x2f5c45f89211642 0x23d4474917d11e2 0xe648d891f07c6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(3,125357748822163),(14,130868728892618215167950853),(18,66800826099900788803485832),(22,108312298430598),(27,103374078441400680801665031),(28,42374274384795252429461232932241465417),(29,886453927976544622506294968343),(40,7305658333200229924999),(42,1139537711398584407),(53,402911437705313977339673357268952100683780),(54,1460477106411747793835594132537348),(72,127006949040225),(77,125908846616709),(86,8523413693230765957263),(87,8781650092566125265031),(88,8301967182757513871510),(89,131401304367238),(102,1033125767164584837124),(103,129660319644891343849947155),(105,1153045214095081617),(111,100067639189659),(112,76169374120719644240347284),(113,8412530502476195242009),(122,1033125766064871882756),(123,1918587496001439842308),(146,1992356458997481521156),(148,100615582834820),(167,279803768797938268057018507284),(170,10330856742414945779720),(186,155039394127890),(190,9224371956933029240979),(195,11363613213309903577117),(197,8458527406315127535696094236581894),(200,703187724824897537175839735820),(202,7674732831760427630725),(207,1035950524204638342),(211,139103724904596),(212,15975335260535250034708),(216,8228238752157111845004),(218,8228238735114278961292),(220,29319919527921814218211350),(251,13134536697924534214661),(255,6247229764068414440926157362839558),(256,732948758531360015135107252228),(259,70126147164342885991891080),(262,1044962122512277637),(263,828761848849604741),(279,17531416839961858464342022),(280,10847144917140509089798),(281,16979828883),(283,131406270963909),(285,89464237222577360865640473),(295,8539926918379562255679575762018345),(314,567488191557648428),(323,11363685274753373192237),(328,54500396573407023767544348508111831044),(334,8744747577974843482260),(338,7261835529744121302002566739337220),(341,1657386790648406055),(343,15570739353),(344,105015844151468),(347,93702598165064096694992915),(355,1387177408666705956),(367,131953274978448),(368,140204712763580),(376,99517816225964),(390,115461875736723),(393,10330505466592283009046),(394,631424986754742959874925396121),(404,124825649622825273462874167),(405,1396149423549374502),(410,9224389965832101765303),(412,120959433744517),(413,628946083992661229986978013224),(430,13490266265),(433,1720444882952626235),(434,108210298332287599078989862),(435,1040449725517078678),(437,1135011022027194523),(440,981889732597473426),(442,140200014946457),(443,124258908332187),(444,1044961022799741061),(453,2250764014361342476316),(456,9445872508950931685533),(462,85770296074293),(463,138551150149788),(464,9408969982265559056532),(465,38388006967749042118574128),(470,567488191758975020),(472,140200551833772),(473,17114325164),(478,76774980719648480066453646),(482,3320765255824928448516),(499,13208332681418627137543),(502,12027664488512367419431),(503,1040442027123286151),(511,122060220784775),(520,11363649242107861958661),(522,99143871148963304418385990),(523,8376949636931804880066891426742276),(527,51509349549918677013035279974718914564),(538,224306412503116),(558,1157548812446998676),(559,626473226597592412882832957588),(562,1022644862607760090003017424928),(563,13577312605488510918735),(564,1612345298024800335),(566,564563529583925776382690467982),(567,15237582624165011775561),(568,108211847827261846859669536),(569,968384434159108228),(570,129661352860747545828704270),(637,137454121574547),(638,108312969494662),(643,108207052178234428816678950),(646,15385071001762416369684),(647,1270067325613342747),(648,12415467544),(649,15495837029652341907482),(654,38387896287284599256899625),(656,8560226109437932347527),(657,14698111124),(658,14020088513050473570349),(669,4575211414528572620828),(677,139103322112153),(683,9445872513899338244253),(733,77380144799411770892746909),(738,222108194734179),(746,13134644792563807584292),(747,9445872504553489572028),(749,1049450876786745509),(750,71637304308265030409142420),(754,1062975421308903557),(761,31133049903827740552118294),(764,576949881706115761722038304918),(767,1544788004811014224),(779,1085494518957596873),(785,1085493419445690537),(801,33853944789819433645621292),(802,37480722248671019093557292),(807,77380587593335930254500013),(825,7748786679091591283086777245089855),(828,1589788262325731348),(832,9445881516150320775343),(838,77380661434356521609183406),(842,12987503185538090344480),(843,1153061709319733421),(844,139103053758670),(850,9408979020804653916343),(855,8191286701821307068551),(858,9445872500154838950048),(861,15570509864),(862,77380587593332631719485585),(869,1909593318791725106),(889,16980517045),(894,828761848245551251),(906,8302034753246343700625),(910,1013430876330598560),(913,1153060607928901789),(915,8117414157133615865989),(931,1540282755714834454),(932,9408979020254294057170),(941,213856219611140),(942,3481897),(943,216055242866692),(944,12282208403),(945,10330415389651463372805),(946,124824616366432827151122451),(947,222652312633348),(948,224851335888900),(949,7748447747163028619411),(950,15790975927630359339028),(951,12416393268),(952,15237433991081509568534),(953,3514653),(954,126033542186047456325828627),(955,3547445),(956,29319919505397767626555414),(957,1153061709118447799),(958,12987070831177568067609),(959,213858904293420),(960,216057927548972),(961,213861052039244),(962,1612345298024652847),(963,14967038078),(964,140753663238328),(967,10920927384338228887560),(969,3514649),(970,3547417),(972,3318043),(973,3350811),(974,15570509876),(978,76473081297118850762317849),(979,13577312605487772540976),(981,6003873047959521407133030128091142),(983,8191286718314249896081),(986,3023145),(987,1337586683192983560),(989,3547433),(990,216060075294796),(991,4706091024657320830525482317480071),(992,15570755765),(993,222657145061452),(994,222105241501740),(995,224854020571180),(996,4132331908230449299472),(999,15385147558008749203476),(1000,828746454008922145),(1003,14056905428455328612372),(1004,2548009),(1006,3137847),(1009,3547447),(1010,120960708944029),(1012,118211594494087),(1014,1040432681274671254),(1015,3252549),(1017,3252551),(1018,3318085),(1021,3318087),(1022,1153060609002791112),(1025,3023177),(1026,3481929),(1027,3514697),(1029,4685981958111276752969),(1030,126035128804232467466305562),(1031,217709342736460),(1032,1878068121400131634),(1033,1896082519909613618),(1034,10367462027677024051225),(1035,1544801748974714930),(1036,4422080338314117699579800034803847),(1037,2924887),(1039,3449175),(1041,3514711),(1043,1032519373351505834276999733268),(1044,13134568224770857803817),(1047,37480131907819716311875612),(1048,237713202851774116047855476780),(1050,15385039458423552778281),(1055,3514721),(1056,110514140233862),(1058,762589200042650530362150666244),(1060,3416421),(1061,3449189),(1062,3481957),(1065,255046176679795866753950859272),(1067,3449191),(1068,3481959),(1071,279805582297442758076450619465),(1072,33853944789827131569438764),(1074,1040452474161930388),(1075,762589200042650528713487319046),(1079,4169450589554852831249),(1080,3481969),(1081,828750302635278469),(1083,127008962584740),(1084,1860053722890649650),(1085,1085493419378811016),(1086,68915560935102388437680265),(1087,8458527453167533859720353246781481),(1088,4612194980714644938793),(1089,115759333124481663594061846),(1090,140202833862860),(1091,42207877481547381159018757182532493448),(1092,77380587633869427754893516),(1093,9445872508401712603284),(1095,15570755737),(1096,9445872508401713160340),(1099,215420307399717210549720915988),(1101,3137893),(1102,9408668240540568223894),(1108,900803498021822473),(1111,900799093062967305),(1117,101708449873944),(1128,1540282755446136851),(1144,626467181525646376780854141015),(1146,626467181525646376780853600311),(1147,15570641049),(1150,980554901272057160655507292189),(1152,6936816843472385887573771271847940),(1153,11437553313092724973609),(1154,240188478467435059386320781341),(1172,5192923329040899391448493213909079),(1190,12618036868861838114889),(1191,12618036870511105556559),(1192,14020088513050473963612),(1193,2892057),(1194,29319919527889374464344072),(1195,828762948898250902),(1196,1720444885033271358),(1197,1720444882952806462),(1198,110511187443849),(1199,34156213174253781957345348),(1200,28412966809682178847457300),(1201,28412966809682178847457288),(1202,1148536116574019782),(1203,3383639),(1204,215426352508498191853126098952),(1205,1481735960290443286),(1206,31133308234815862963617800),(1207,3383607),(1208,2547993),(1209,18740379584583234373206036),(1210,3416445),(1211,3121505),(1212,37783433354953239219109968),(1213,37783433354953239219109920),(1214,37783433323428041827393568),(1215,7268841411744571228293),(1216,1071984270166614182),(1217,14093884498193834369086),(1218,119998505593084561550655492),(1219,1153061708313116883),(1220,828761849185247365),(1221,12618036865012607426579),(1222,28412966863725374375903252),(1223,232759024547822918320613670929),(1224,12655038443398636167190),(1225,8621046651157975999391358970568708),(1226,15101321420),(1227,1540282755446104086),(1228,86321663099012),(1229,120960373203078),(1230,16846127252),(1231,1153060608667254932),(1232,1396149973036736534),(1233,1153061709319864540),(1234,140202162667673),(1235,3383679),(1236,3137917),(1237,10268893316),(1238,1013428127551529110),(1239,115462211010693),(1240,115462211281029),(1241,3121521),(1242,37783433377478385121067088),(1243,11363464594523139842073),(1244,140753059111093),(1245,12416393256),(1246,140204713017564),(1247,15570739369),(1248,17249050720),(1249,17247993952),(1250,1612349146651205702),(1251,120960373399705),(1252,17249067132),(1253,17248010364),(1254,140204712886460),(1255,1400672816600842272),(1256,3137889),(1257,1724931989905735712),(1258,17114833128),(1259,3121461),(1260,17114521750),(1261,13245226163519336554518),(1262,15101255830),(1263,1148519072331514006),(1264,1148519072331612310),(1265,15637184552),(1266,8707894651363880632489),(1267,1589822351347433494),(1268,29319919527919614859722784),(1269,15827743316089871400992),(1270,123709488251030),(1271,115465033918161135642271766),(1272,14765711508),(1273,24181209932196912868540424),(1274,123709152665801),(1275,13577312605488510771273),(1276,122060220735623),(1277,309521886228302928163606331430),(1278,84122639171612),(1279,120960038019220),(1280,886396201694690895436865437737),(1281,139104395993241),(1282,17248952444),(1283,14094469967244232998974),(1284,1724940787072729168),(1285,3023207),(1286,13490389161),(1287,1855536379099480096),(1288,3320765255823988736044),(1289,103366442524819),(1290,12147925126),(1291,107605761594955099728412677),(1292,140754468380829),(1293,707149264069918855),(1294,139102315061396),(1295,121510666289309),(1296,14832746653),(1297,8523413693780588937384),(1298,105015844151461),(1299,3416373),(1300,29319661129369800717606937),(1301,118211393142934),(1302,112713432014995),(1303,140204712984760),(1304,88521223381088),(1305,1153060607592603709),(1306,123709488152726),(1307,3383655),(1308,2941285),(1309,1720444883154198590),(1310,950360688727212182),(1311,1607841698397339686),(1312,1153061707440586905),(1313,1724940787072499760),(1314,119860861976724),(1315,1711436584052031539),(1316,1860047126156558406),(1317,118207768879236),(1318,1860016886029533206),(1319,1391642524783001622),(1320,37783433305389451108917273),(1321,4868332964281059952614886513688712),(1322,3121509),(1323,1391681012522254396),(1324,37783433282875301464145940),(1325,14020097521897922011165),(1326,990895282853224595),(1327,1017935026519163058),(1328,113263187828870),(1329,112713432014996),(1330,86321663197318),(1331,14765162565),(1332,14020088513050473963580),(1333,84122639843460),(1334,10268876934),(1335,905307647808536721),(1336,106389051217826614903808017),(1337,15200689127221835259936),(1338,8302025743298712887456),(1339,1661854653530554376),(1340,14899929238),(1341,2832521351001025697565294186248716243516326020),(1342,1148548762434330850),(1343,15569584152),(1344,2531625),(1345,623994323909329235073576566948),(1346,84628386433217748785111057),(1347,628941247698974383220416757902),(1348,17249067104),(1349,1044961022799585444),(1350,14161658060),(1351,1017933926403367090),(1352,72845455256526777146785932),(1353,37783433305389451108974621),(1354,589329584920738304981307015302),(1355,83023128215684),(1356,12416524312),(1357,14430011540),(1358,1044935181189054616),(1359,1044962122310688903),(1360,1153060607593316540),(1361,3449161),(1362,2892105),(1363,29319845686892427106058248),(1364,29319919473868721944264712),(1365,1153061709319880926),(1366,38387896201690914952200230),(1367,1896059428487610376),(1368,31133160660864922755940356),(1369,1153060606586691772),(1370,76171182117838041390874820),(1371,139100905971886),(1372,104465887019161),(1373,1148548761762906291),(1374,1878069772278267964),(1375,37783433305411993916112928),(1376,37783433305410893599178784),(1377,76171182117838041390874757),(1378,1387141674270367780),(1379,1878131345130995772),(1380,178676679950412),(1381,940942028867029695485570416676),(1382,100617461989524),(1383,12618144956902162448454),(1384,9335097462319832735945),(1385,1396149973036736550),(1386,13134536697924198768681),(1387,38387896215219308503482400),(1388,828762948898046100),(1389,1661881595122647120),(1390,2810167),(1391,8560226109437798129797),(1392,24181209932196912868524040),(1393,1603340847750209572),(1394,100617327853740),(1395,1139534965237235890),(1396,1387199404939059250),(1397,37782916796576829731733536),(1398,12987016787981905764384),(1399,9445818456959444811983),(1400,1544788004811014176),(1401,1612349146651058246),(1402,833265998501306502),(1403,140204578291884),(1404,15237506057473788264470),(1405,28412966863738020437475350),(1406,28412966809694825110355993),(1407,1044961022799282309),(1408,3121433),(1409,24181209932205710035435528),(1410,1148531716178313370),(1411,1144052859925233888),(1412,8892267488468502978696),(1413,8376949633909195151582347344945156),(1414,218254266122244),(1415,9408839379524223475862),(1416,10330613552982870114321),(1417,99135717629532080812924953),(1418,14020088513049064480837),(1419,7010591510958058078358),(1420,1148550411231920335),(1421,846777897297813668),(1422,1040433780048076967),(1423,12101573072442572193800),(1424,99136086609449551411879961),(1425,1711498158918287452),(1426,29319845686892426971840520),(1427,12101573072442572193860),(1428,217707194990636),(1429,309519165702428384634585186336),(1430,1148555359906676799),(1431,940942028867029695485570678852),(1432,103915996954781),(1433,103915996954652),(1434,34156213174251582665654304),(1435,34156139337732942207516704),(1436,34155733486834876428845064),(1437,34155733495842075683880992),(1438,1148538865957093533),(1439,2531609),(1440,309519165702432890982991708228),(1441,14093884496544566927454),(1442,1932088225506574404),(1443,8301940165559205372040),(1444,103366375415941),(1445,828761849185280148),(1446,2695449),(1447,1540278906014556182),(1448,3137895),(1449,103366375415972),(1450,104465887043734),(1451,34156213124710336557350944),(1452,85768416796697),(1453,1720444882952634419),(1454,12101519029247312207942),(1455,6288121451134050686827150770102322),(1456,127008962560166),(1457,1022608598670481767612419940439),(1458,29319919473846178935914504),(1459,64684246671375854973673606),(1460,77077544414117043620905126),(1461,7674566190327542120583),(1462,1950163645703176214),(1463,1720444884026638387),(1464,1764750391388116592179034271719444),(1465,250085952787434856848778534932),(1466,1607853794636169276),(1467,1396146124611698710),(1468,1013428127752904902),(1469,14093623317),(1470,16980353230),(1471,123709756727494),(1472,118210788761747),(1473,118210789040275),(1474,14430027926),(1475,1153061707439792191),(1476,15369576632),(1477,896317493198864519),(1478,1144046262788087982),(1479,2576175538225075449395465706487852),(1480,124825391327875845084078121),(1481,34156213174254881468891184),(1482,42540427911502140197809918835360866312),(1483,8781695141208258961583),(1484,15503794360),(1485,53499136977563338891083814),(1486,2576175538829538314154138227048489),(1487,38388006967746293204910118),(1488,38388006967746293205008422),(1489,6789217068524942598277),(1490,34156213174254881670037540),(1491,13208440781556264263750),(1492,828761849185206425),(1493,9445746396615486808224),(1494,1130507972356915350),(1495,2924825),(1496,6247616059698610531864942471454761),(1497,1153045214095081632),(1498,9445818456958974943392),(1499,9445746390018416705693),(1500,107598382897330015296585737),(1501,309521886043794948980335935524),(1502,115458654150789),(1503,15504023736),(1504,140203907670200),(1505,846777897163571353),(1506,8781474434586324025489),(1507,1044962122310148135),(1508,8523251547150365376687),(1509,1540347076876484630),(1510,1153060608667295932),(1511,9445872513900143747260),(1512,855771900198109279),(1513,115461875736729),(1514,38388006967749041380261936),(1516,12101573059248096878609),(1517,1022418282630906004),(1518,118210654806169),(1519,1013430327111630998),(1520,8560329705975069728903),(1521,12101501001654058950673),(1522,8523224525002509566087),(1523,9372026932528314458153),(1524,13208364209365737611302),(1525,1135011021691650204),(1526,8449437547608159715461),(1527,1153061709118161007),(1528,77380661434328480975610037),(1529,1612349146651205670),(1530,8560329696077853819015),(1531,7748766889280406320438368174661726),(1532,77681785940469776760602760),(1533,108202661339699891323461673),(1534,1080961229026295973),(1535,8781650092566125265041),(1536,905331838540906661),(1537,104465887043719),(1538,38387564200851427920691238),(1539,139103322128532),(1540,8892375604550803497161),(1541,1153045214429700129),(1542,1071984270167023814),(1543,131944684003345),(1544,131951059410985),(1545,9445872504553489531099),(1546,1720444885033402430),(1547,93701196901639459355156502),(1548,13490380969),(1549,1153061707238981804),(1550,125355601207437),(1551,16980385976),(1552,14161068164),(1553,633901773896658357116427010258),(1554,14021128846212858257453),(1555,34156139337704901708029969),(1556,348491185025008269883753360678501298380836),(1557,118211593429015),(1558,1153060608666992797),(1559,12282405017),(1560,846777897163571333),(1561,15385147566807594008612),(1562,12101573072442572177416),(1563,42041906563379013144375681031152746644),(1564,31131979875570177766735876),(1565,1148557008570138805),(1566,1787959290313760772),(1567,108203546837467422882455593),(1568,1837530776884428881),(1569,13577312605488041033805),(1570,138003139313814),(1571,10330361346456203501573),(1572,13208364209366676987945),(1573,1148517422460141725),(1574,1153061709117513823),(1575,3023129),(1576,118209647976595),(1577,4685981949314176983048),(1578,1396149973036507155),(1579,12987079838376621506589),(1580,9445872502354197823694),(1581,10804756496),(1582,1026932878649893029),(1583,120960373399709),(1584,139102315258013),(1585,99515802730630),(1586,13208332681418425950249),(1587,13208332683067693391913),(1588,7674777890300112208007),(1589,13134545706772720951337),(1590,1148536116574019785),(1591,139102315454665),(1592,120960373399685),(1593,13208440776058035019846),(1594,11437373169107428777991),(1595,62871559003799854209179781),(1596,539803519761609985081052635269),(1597,53199119357155448965939336),(1598,12987016787981905797152),(1599,13134644792563942072388),(1600,14020097521898996146236),(1601,1711436584052031547),(1602,1720444884831576111),(1603,127008492937417),(1604,2804229396311381688324),(1605,51177326549277879107529656045695811590),(1606,1148557009375576286),(1607,1153061709319749815),(1608,17114521783),(1609,14899929111),(1610,11437229051170506792998),(1611,30528992813381748808515604),(1612,1459210814321369092),(1613,1135029716073300092),(1614,1603340847884836932),(1615,1085491219885859022),(1616,120960709066900),(1618,12101424440460527869977),(1619,140203907670242),(1620,14020088513049668231213),(1621,114861087508179586625601596),(1622,1004420926618452022),(1623,12101501004952929615880),(1624,1819487788119474205),(1625,9445881510652762808527),(1626,1333088032240345093),(1627,127008023060630),(1628,1265537886321950728),(1629,14508622630532926236950536),(1630,14508622630536774728974344),(1631,115465402853036562720612384),(1632,1720444884026376251),(1633,9298167939327006572692),(1634,11363649245956354228265),(1635,8892375605650314944687),(1636,29319919527915765965029384),(1637,29319919473868721810046984),(1638,968389382095954055),(1639,1589840494832894014),(1640,15503532086),(1641,1932097572630560800),(1642,31133566412661804285370376),(1643,33249260523575288627798024),(1644,24181209923189713613799432),(1645,124826276857168573564903465),(1646,12101519016052702519301),(1647,10920936392636995239944),(1648,1715930838434857028),(1649,13208364209366677250121),(1650,945856316234981823911838883934),(1651,16175128760),(1652,1026936177184374916),(1653,14967038156),(1654,1607802660835196936),(1655,9408979013654204031144),(1656,140204713017532),(1657,38388006895683750760775712),(1658,2941239),(1659,1824027674583752780),(1660,1783495277937418316),(1661,14508622639543973983731720),(1662,17181843687),(1663,17114734824),(1664,13577366650332836921392),(1665,59157582676318182939325357567108104196),(1666,9408965499558397796542),(1667,8855446076609772716231),(1668,1130504673687797908),(1669,1265564827913945120),(1670,29319919473846178935898120),(1671,1040449725516660871),(1672,127008023134343),(1673,981902929958609095),(1674,4624854909797813294788254985568404),(1675,77682892794679637919211686),(1676,118210990350469),(1677,1044947826981871749),(1678,118207634522244),(1679,1711436585126035547),(1680,118211594543305),(1681,8560221605838304977032),(1682,70126220951332925597876358),(1683,8892375589155761168519),(1684,594281344819589377503037358216),(1685,1044949476249747589),(1686,1080995317645164735),(1687,923348437818286213),(1688,118211594518726),(1689,1144052860663341242),(1690,115154353777909426801123369),(1691,999917328266616967),(1692,1040453574142902404),(1693,38387896273767753061204000),(1694,1720444885033402462),(1695,3984960646211910934569),(1696,8892267488468502978700),(1698,828761849185288349),(1699,16980517048),(1700,1144052859925168312),(1701,6493974569610130817159),(1702,16980517096),(1703,1144046262788169902),(1704,13134644785966536564809),(1705,633901773084934054531068035204),(1706,51509674068472335329081600336944316420),(1707,14429642806),(1708,140202431144134),(1709,1076486768202145926),(1710,633902378359536630985406341254),(1711,123709890871500),(1712,15101305038),(1713,1144052860663316671),(1714,12986944728737324933137),(1715,828762947890700311),(1716,905324690909896837),(1717,38388006967749042118557776),(1718,17114603704),(1719,9335178533710866424028),(1720,1153054010859290831),(1721,9445872513900143747292),(1722,5192923331761425261500518847054021),(1723,123709488251033),(1724,255044968012293734397047472136),(1725,6789226075723727536263),(1726,29319919527919614859411478),(1727,1603411766384828484),(1728,999917328870596761),(1729,38388006895683748747452445),(1730,6789217058628868120709),(1731,7932928714642126086279),(1732,140203907678392),(1733,13577312604388260708369),(1734,905307647540011140),(1735,8486470663288422318214),(1736,1035946125218201747),(1737,828750302635163783),(1738,101165338599559),(1739,13208377720165357969481),(1740,14093884491596093440062),(1741,7932928701997742358663),(1742,66796730625444760787353622),(1743,1049447026616762533),(1744,37782916823603376103587876),(1745,828750302635262087),(1746,37178048044889095121666070),(1747,68915560935102388437721220),(1748,68915560935102388437680260),(1749,8892375604550803300525),(1750,1071984270166999137),(1751,1085497268072390820),(1752,129757876101316),(1753,111229698831694382343258181),(1754,100615448576132),(1755,12282159236),(1756,76473118411324069504254120),(1757,1040457421293019271),(1758,130857387728993),(1759,14093884491595489370191),(1760,1842020078028251140),(1761,6936816844380297962602180143947780),(1762,33249260510085932839911446),(1763,1544791303614152742),(1764,8560329699926614810820),(1765,38387896287284599861264464),(1766,14765670469),(1767,14765711556),(1768,125908847050953),(1769,12101573059248096747537),(1770,1855527031841275912),(1771,38387896273771052065603622),(1772,118210789040263),(1773,828762948696596519),(1774,1603340847884836900),(1775,4612122917624860639254),(1776,9445818456959444656288),(1777,12617964804669589348377),(1778,1126026915805282482),(1779,14765670533),(1780,12986944727638283100185),(1781,7268863942938726662278),(1782,84628017354219986402648089),(1783,9445818456959444811977),(1784,120959769223301),(1785,8818584112558756855958),(1786,9408884439714182586569),(1787,77380661420846272550281435),(1788,17114521753),(1789,9445881514501254799550),(1790,9445881516150522241214),(1791,8191295734861366821014),(1792,70126147164355531113824388),(1793,125908175888532),(1794,10920801280799883427865),(1795,8560329699926145007752),(1796,1153061708514320574),(1797,1139548160517439645),(1798,140204713058479),(1799,2924853),(1800,17181745353),(1801,118211594543254),(1802,846776247694598292),(1803,17114734793),(1804,139102650605716),(1805,140204712902846),(1806,17181761737),(1807,14094540948),(1808,1607818055877279780),(1809,84628017435285879810891796),(1810,140202162643094),(1811,1040449725181534344),(1812,1153045214564450461),(1813,15101255833),(1814,1914069978505052168),(1815,1724939137335443526),(1816,17181761765),(1817,123708817047700),(1818,17114661089),(1819,100617461989529),(1820,14899929286),(1821,122060220809351),(1822,14899929223),(1823,628946084066479763374172848263),(1824,16175136993),(1825,9335137996365948010660),(1826,118211594215559),(1827,240188780329932570168020697113),(1828,71637304344289428509073540),(1829,215426352508498191853126230041),(1830,1153061707440685213),(1831,1148555909662572775),(1832,1153045214430625887),(1833,9445872508951267442836),(1834,1153060608197533844),(1835,16175079593),(1836,10330505461644010897425),(1837,77380661420845722727334094),(1838,17181843657),(1839,1387141674270367764),(1840,139102650998985),(1841,12987016787982039588881),(1842,139102315061401),(1843,8892375592454497796232),(1844,9445881516150320914622),(1845,8560329692229227577479),(1846,138003609215111),(1847,123709488177287),(1848,8302034753246612496544),(1849,1855516035382657060),(1850,125908846977172),(1851,9445881507354093740240),(1852,14765162643),(1853,138554573168781),(1854,125907571474579),(1855,1040457421494231173),(1856,1040442028197036164),(1857,123709488226502),(1858,127008694264015),(1859,1400686560898859058),(1860,1153060608197533884),(1861,140754468610253),(1862,1153045214430625945),(1863,1153045213625295008),(1864,1153061707440586897),(1865,122060489285767),(1866,15503655081),(1867,17181352089),(1868,1040449724912705683),(1869,38387453493361538668937248),(1870,16980517065),(1871,120960708747417),(1872,72845344589573134576918664),(1873,1044961021591625926),(1874,1085493418707771593),(1875,69521425950599287018160262),(1876,120960708944025),(1877,125908847091913),(1878,824256599484973119),(1879,122060489285782),(1880,1139543212245459092),(1881,70126147096801536703266948),(1882,125907571515539),(1883,1148518522240155798),(1884,17114833080),(1885,139104396050616),(1887,1013411083510292628),(1888,887310291930628229),(1889,8597223171579614494872),(1890,125907571761305),(1891,30829748465705265861550086),(1892,936859236700397701),(1893,833265992460468247),(1894,103374594981762691779313686),(1895,1144046262788145329),(1896,38386715538020300621275180),(1897,71335183677961894102401192),(1898,59243416400319521383055493),(1899,8781650092015966797969),(1900,100617461989533),(1901,99516138307731),(1902,1013429776953229513),(1903,123709689569481),(1904,9445881522748464226476),(1905,1032535088169139764695795048484),(1906,9445872513898734149806),(1907,12987232993753462349918),(1908,14020088513049064284205),(1909,15385147558008279416877),(1910,72544367756494956485935258),(1911,107599010140683813456879657),(1912,31133566520765789206003734),(1913,1337629569381580838),(1914,17181368501),(1915,1032519373351600478042116759593),(1916,10330613552982870097937),(1917,950360688592978068),(1918,125908511432852),(1919,2250741493063529701382),(1920,38387896273748508990152742),(1921,15369437353),(1922,14094316844858177626215),(1923,14093884498193632993367),(1924,12987070831176628568093),(1925,29319919442341872734969864),(1926,10330307299411780313096),(1927,4848070369274782622717381442863238),(1928,69823804974946434319433862),(1929,1040447525889581191),(1930,8744801638765309755528),(1931,8560320698774741164228),(1932,1026930679424852100),(1933,15570755753),(1934,139103321907353),(1935,16980443361),(1936,8458398706496126626214515285860393),(1937,14764515349),(1938,2941237),(1939,1153045214430617760),(1940,15503646889),(1941,13245334269153927553118),(1942,1080994217999040653),(1943,693269394247027544480156811270),(1944,1540282755445891091),(1945,12618036865013211799574),(1946,13134590742770001485897),(1947,120960373399686),(1948,1396163716931960851),(1949,3854113441943198152676959230550089),(1950,9408884439712303276198),(1951,9482775003198496850098),(1952,1148555359436914863),(1953,9335183030162929844424),(1954,140204713033950),(1955,140754468741153),(1956,314473646385412920766806753312),(1957,122060220211335),(1958,7220817623877866079342033702862884),(1959,14093884491596093415511),(1960,38386900045993434027507756),(1961,123709689569425),(1962,124809335308436),(1963,1585320401457225760),(1964,15369429161),(1965,59152836562759460663617828604738912300),(1966,30829305680793252013326340),(1967,1071983719337238711),(1968,8892402627796626940069),(1969,12101501009351378804804),(1970,130881457479341079802462230),(1971,4686022490505305563183),(1972,11363649242107862130708),(1973,1153060608667254963),(1974,3542193746400837730332),(1975,103915929854108),(1976,1031427681043259561),(1977,8560329705974398263431),(1978,1783478785128718412),(1979,1031424932129742981),(1980,120959769190533),(1981,990906280721301637),(1982,11437373172956055117849),(1983,963883583378350217),(1984,10920927384338698674184),(1985,1071984270166999175),(1986,11437445230550093045801),(1987,1035949974515990728),(1988,37783101318059662709833774),(1989,5172640913690237770275003855986710),(1990,89767428043307229095829545),(1991,38387195256937462955900969),(1992,12101528030949210136644),(1993,30527590802285351592599560),(1994,15237433991081509568537),(1995,103367843486942513972305945),(1996,10920688686960707051537),(1997,13577366650333441073200),(1998,15385134050510213890067),(1999,139103724904601),(2000,819750800968704151),(2001,1013431975908999325),(2002,139103322169477),(2003,8191322743814277611670),(2004,1603336999258267693),(2005,124826276812127629019258942),(2006,31131795439656287464644612),(2007,38085258954455229361668140),(2008,1035941177416278183),(2009,34156250045217882449068076),(2010,17181368473),(2011,33249260523574189116170278),(2012,37783101291044110716018729),(2013,1855542426883342404),(2014,68628616134686107792899867693832912900),(2015,487341176016934536553771108263884107071492),(2016,139100570427549),(2017,1026941675414061256),(2018,108211479504872670568833097),(2019,38388006954235494054682697),(2020,12987079838376689066064),(2021,106390158108042179981795401),(2022,34156176249234388490338350),(2023,10367565622014466637846),(2024,1035941177416278159),(2025,17531453733450004876681220),(2026,1711436585126035507),(2027,14093884496543895789647),(2028,12618144960200965808201),(2029,7261357683376656163557300047781892),(2030,12101424440460393652249),(2031,1026935627428962436),(2032,143617668984422448746939432964),(2033,1711436585126060123),(2034,123323420671532149682978848),(2035,1711436585125765173),(2036,7707625167041774001019491640000556),(2037,15101255863),(2038,14093884498193834369118),(2039,162181857787948),(2040,30829748429675369062522886),(2041,7268845915344198598789),(2042,1612356293946564646),(2043,115465624213973144219402278),(2044,1787976884513071108),(2045,12987016787982040137801),(2046,999908529421893767),(2047,1387141674538803220),(2048,10330568516986596392967),(2049,123625283051928447866822660),(2050,1012738319093439253095324467204),(2051,732949363068065805943653335046),(2052,10920981420936351916049),(2053,11363433064927097757716),(2054,1022608598670229528097451335705),(2055,8560329705973257527431),(2056,6003845798770920023015486570676228),(2057,13208364209364596613161),(2058,1837538475210555468),(2059,1783487578738401321),(2060,9335183037310225391812),(2061,1085497268072390852),(2062,626467786025566774630070681732),(2063,15237573608719084118071),(2064,7464832944337904382840132212473897),(2065,84122774061188),(2066,1153061709319823582),(2067,1153061708313157854),(2068,8523332621290513662121),(2069,8191178622027588354190),(2070,1387176309222187044),(2071,114859316620739711664037924),(2072,1878099459092267090),(2073,12617964804669790674951),(2074,11363464594523139973161),(2075,6494042131851214160008),(2076,123705863905308),(2077,12819292332),(2078,139103724904649),(2079,17114587340),(2080,9408884439714383716527),(2081,1148522921024987293),(2082,13577312601638340788271),(2083,1153060609606402205),(2084,13577375657532561162287),(2085,12101482989454908506180),(2086,15100813340),(2087,623994324093648022934819766405),(2088,119860593500357),(2089,1724939137335214118),(2090,12655038453846748413990),(2091,8892375605650314879142),(2092,3800421130838347137049),(2093,84628386433217747979804692),(2094,127007083372697),(2095,125908712800453),(2096,29319956398883712532529156),(2097,15975344272682642743337),(2098,1715938534814793778),(2099,115465993148859566883962927),(2100,34155954870289456265691158),(2101,140204511453359),(2102,99136086627477144262221829),(2103,8560226109437932413063),(2104,1085493418036633764),(2105,72846340961487380228178089),(2106,70126184003803232857030790),(2107,1747451636101980164),(2108,108203546837467422882717769),(2109,26296092093637178211598355),(2110,7342632904285098229892),(2111,17114734821),(2112,314470925933311839435676106760),(2113,4649142491166938669095),(2114,767560907844818134361058934806),(2115,51510140635695555169281798245932277782),(2116,12987016787981905371153),(2117,824256600089084054),(2118,9445818456959310471328),(2119,8117553768722064375948),(2120,140200014921881),(2121,1328615222764298316),(2122,628946084029473669839953707174),(2123,13245334264205454065726),(2124,13577312605487772336145),(2125,1085494517682479270),(2126,1153061709319823535),(2127,1265541735216627734),(2128,314470926191660835908545536073),(2129,232759023551541112353339916308),(2130,10330568516987066195975),(2131,12618144956902162350131),(2132,1932095923027591238),(2133,8191340761509778399382),(2134,1391626030229389320),(2135,1022594089789506730268404990039),(2136,77380587588826834210005192),(2137,1049438775446929462),(2138,1153061709319626942),(2139,14765744324),(2140,356556051233663387892757897248),(2141,16980516916),(2142,16980336836),(2143,28412966863738020437499911),(2144,8560320698774204096645),(2145,8560329705973257265287),(2146,15237582624166085640230),(2147,76775645027646455489609894),(2148,18135842811238431282331656),(2149,139103322218702),(2150,11363433067675876753413),(2151,7637857358011517993096),(2152,810742502202318983),(2153,71335183677961894102442152),(2154,10921224648302719737864),(2155,93997782959210404992327709),(2156,140203236565199),(2157,18135916674775919785852948),(2158,1153045214430617801),(2159,828762947488784520),(2160,100616052613256),(2161,232759023736076107084845989908),(2162,314470925933343354736255344681),(2163,69217718359799633061617718),(2164,25922035256088243498830113690167353369),(2165,950363987329343654),(2166,77380587633869427754893521),(2167,9445746396615687774361),(2168,860291444757594268),(2169,109958746873937),(2170,137454121869490),(2172,886403455692533120557702897705),(2173,16980517095),(2174,9335097446374094913608),(2175,4132331908230315040784),(2176,3468379716618840866835),(2177,77380587588826833874542796),(2178,18135842811238431550808072),(2179,77380661434356521475211412),(2180,631425892784452860511542124566),(2181,13134969048988199067689),(2182,1130507972356915223),(2183,51509349557346317248765578771670736917),(2184,1607818055877165076),(2185,77380587570808035237699741),(2186,26296350433634148407255060),(2187,1139543212782469326),(2188,633901773084934043534945067157),(2189,3800421130838347161625),(2190,3800421132487614603289),(2191,1040455772629491847),(2192,9445746397716005118153),(2193,6641530511650326749316),(2194,9445746397716005101769),(2195,6287861441105705293721939002884118),(2196,5192923325111779684628918772097048),(2197,17181122614),(2198,12618036865012607639574),(2199,5192923325111779774718509143466133),(2200,9335137992514368503863),(2201,8486204919017993150497),(2202,12987016787980898795549),(2203,12986944719391476154397),(2204,990902429678772372),(2205,1603411766384828452),(2206,77380587507722451853688860),(2207,108211847827263496127111200),(2208,139101711081625),(2209,1085469776657350801),(2210,6936816843472422781061918690951172),(2211,1080967826297438376),(2212,15089828488003660734473),(2213,309075812560251646572184951612692619230666890550779933),(2214,13208377720165559361615),(2215,8523427200731180466312),(2216,56826403581726087606944694701815545860),(2217,846850126905439822500034322440),(2218,119860794826897),(2219,123323420617480157859676189),(2220,107605761594955099728486405),(2221,15052980062794308763721),(2222,7221384604042746940835614601428996),(2223,1842001386330562566),(2224,8449545644995675234440),(2225,13208364209366274596947),(2226,1031445274437165220),(2227,594281345004146902877802709192),(2228,140202498285725),(2229,1044949476249731207),(2230,8781663603365007376519),(2231,1085487370991157449),(2232,132505782591689),(2233,12618036868861837647879),(2234,70125372288514444963946661),(2235,62569327548896196110172300),(2236,72241877799447149084442760),(2237,8855473093254566387799),(2238,1157564207891808343),(2240,762601591532319595810621988870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc424913b1e41 0x45427b896d103a 0x15541c883b51852 0x158c42990e9043e) (w 0x24942e181f500d2 0xf8c48e8907117e 0x2f5e2b1880a92db 0x23c44b689251242)) (q (w 0xe447a88e922fa 0x23e448b891f1236 0x23c688e89268073 0x23d64b38a371f7d) (w 0x1d545019129118d 0x151c8588e8c92db 0x30a63188f1e9407 0x454a4b6c03912da))) (q (q (w 0x200440e815d1816 0x2e5477b80e50f1a 0x1a43aa85471252 0x30a44b6803911d2) (w 0x24a648b891f0072 0x20142598e5122a5 0x1e2c3c8843d12ce 0x2e54072815d1ae2)) (q (w 0x1ff445d80691e8e 0x307c78f86312262 0x23fc47d88e50ea6 0xe601c85471252) (w 0x3a5c45f46f38de6 0x33d419648bb8072 0x198c1d286c922c6 0x156c7a28e1b1f16)))) (q (q (q (w 0x2d6424c811f0ef2 0x23b4479833b11ce 0x446c483433b87c6 0x18c44dc88bb0676) (w 0xf8c01c8a190de6 0xcee48b891f22fa 0x307c88c8e531121 0xcec3a9833b0072)) (q (w 0x20e43bb887e8073 0x61c2cf433b9086 0x61e2b184991f96 0x452a379c6f11e99) (w 0x1f54402884d107e 0x21fe2b187cd0fa6 0x210c3f18903221d 0x21fc0c38cc51ed2))) (q (q (w 0x40c445418785ca 0x317243fca1900aa 0x385436b8bd31c3e 0x2ea2445c1090646) (w 0x271c27486d71b3e 0x42444583950e32 0x382c22b8c36872b 0x318427486cf0dae)) (q (w 0x222e2aa810f072e 0xaba45dc76922ad 0x5aa1adc35b072a 0x164092439586ae) (w 0xb8c10f8f690f1e 0x340c08a83450692 0x21244b3846f22b2 0x20e441b87bb0eee))))) (q (q (q (q (w 0x12642b1859f1086 0x1ec17b800a80b3 0x22b455c90e11b2a 0x52402c81c9039e) (w 0x5aa02cc90706ae 0x365403d88e594d6 0x73c456812f21c2 0x492473c3570392)) (q (w 0x2d6c4ad8f69006e 0x269c23791591a06 0x1eec3bb884912ce 0x167c4218839106e) (w 0x241c02c83a511ce 0x7d40a484990ac6 0x167a02cc1f5030e 0x20e48368be322a2))) (q (q (w 0xdec41a8801103a 0xb940eb90bf08be 0x40c0a484990ac6 0x4544f38ee6824b) (w 0x35ec0058ec112fe 0xefc092890706ae 0x13a436786d7098a 0x15540818e650466)) (q (w 0x248448e805911aa 0x272c1ad88f90ac6 0x49648b88e90e06 0x47c1d28b55120d) (w 0x370c7de8a3b022a 0xf0c4248967134e 0x332c41c88370782 0x2d64034859f18a6)))) (q (q (q (w 0x49402a88bf1116 0x247449085630932 0x1c0c4e588e9122e 0x409449241258072) (w 0x259c6818fbd0ab6 0xf7c3c6878b1092 0x33644f9815b0786 0x1a477a8907023e)) (q (w 0x235445f8499039a 0x23a448b891d1242 0xe4092887f00aa 0x3cb40b380ca830f) (w 0x268c34b9107228e 0x40fc2a882e11d16 0x73c456909d204a 0xcea0b3c6e10392))) (q (q (w 0x1544170859f06f6 0x59c812903f0ab6 0x235424c8059124a 0x23a448b891d1242) (w 0x21fc0c38e9711f2 0x43ec48d8039024a 0x3e7c02a40598072 0x1d4c60f81a72232)) (q (w 0x1cb201cc0590072 0x181a02cc6f1074e 0x1b7a092c3f70c3a 0x59e4c083490e6a) (w 0x2fb20c3c61519fd 0x1ccc70e41a78222 0xd2219dcc871ebe 0x1a9432e435b9f62)))))) (q (q (q (q (q (w 0x33c417085d9052e 0x117e4dc8bf116a6 0x3e9c1d2855b0e5d 0x19ec60645d98692) (w 0x197630c86028c3b 0x1a9629a8387157d 0x1a447b046f1839a 0x1cbe13b8437095e)) (q (w 0x16763e38c410b39 0xc1243fc2211fc1 0xb943f18777083e 0x23ee1e78db091cf) (w 0x23fe2b8853d0b6d 0x24a62bd8dff0b6d 0x3c443f8c3d065d 0x375a4b6c2e501d2))) (q (q (w 0x91a4bfc3a90456 0x268e3028603009e 0x10e421d87fd0981 0x12e46e890ec8983) (w 0x133c29f86f70982 0x14fc2dc81e10b6a 0x14fe08a81588983 0xd2a3fec1e11159)) (q (w 0xa8c12d49c7809e 0x279e0fa80690f1e 0x3b4a51dc8491939 0x10f2535c5e1052a) (w 0x15b42604ab988ee 0x2f8e2a19168972b 0x2fb61e786290bcd 0x2a5f8c3871451)))) (q (q (q (w 0x55a605c145027a 0x4162606c15b0022 0x180a614c22d07d6 0x228261bc5c70c1e) (w 0x19941d1889f049e 0x93e31a85c31fda 0x387a62ec3852069 0x45144804ca38dae)) (q (w 0x84c5ed8afe9203 0x332e295843497b7 0x310a681c75719f9 0x183c2f14c43892e) (w 0x35c67d9869c9a87 0x259c57c8c4d09ed 0x225e1728896989b 0x38026ebc0e311d5))) (q (q (w 0x33d45fd4dff8c3e 0x1d143464e019f0a 0xf8c24c87789c2b 0x394e223904a9ca3) (w 0x173427485290e1d 0x387c1ed45cd877e 0x15362a68e709ccb 0x296a738c4830389)) (q (w 0x12647844e8d93ae 0x3b9e23b84069d7b 0x2be25d5c5451755 0x269c33289831ace) (w 0x359e1ef84f695f3 0x330277bc3871101 0xfb42f74cc1874e 0x14ac68f43ed8be2))))) (q (q (q (q (w 0x212457184109a3f 0x1f4a571c1fb144e 0x264e17287cd1326 0x2e32790c54909d1) (w 0x183c5b086051c6a 0x3d1e22785b89e5b 0x39363a685491c99 0x44c2df819b1aa5)) (q (w 0x354e2a388912162 0x1f927afc53d0b71 0x4c451a47e58a92 0x103e20785ce946b) (w 0x1a3a7b0cd971421 0x3e2e30386030572 0x1f8c42c88a71fed 0x18646924f9f8fbe))) (q (q (w 0x3ec604b81a29f4f 0x13827dec6251569 0xb2c3514fbf8a92 0x7e48164fe1893e) (w 0x13927fbc525070a 0xd6474a5025942a 0x40d63138ab4a05b 0x1abe2bd81df0d5d)) (q (w 0x38ea825c5731c75 0x1b0427a506d8ada 0x427637d90f489eb 0x38b60348e2d0f21) (w 0x10a478bcf171569 0x854010842ca17f 0x2ad42ef829708a2 0x43a6263901e885b)))) (q (q (q (w 0x1d7a876c10709c9 0x15bc76e50f581d2 0x1d342dc8f270b7e 0x43de0398b6a9dbb) (w 0x1392883d11d1229 0xc8c2edce1f0bb6 0x25d45238cc4a21f 0x25d48174a47944e)) (q (w 0x1afc385502f944e 0xadc84988d0a233 0x47c7ba84f2856f 0x41ea07ac0f5161a) (w 0x2242468c0e903ea 0x35d436e50939caa 0x13a44cf86cf08ae 0x39945e9499f89c6))) (q (q (w 0x14bc29b8a109aeb 0x23d2732c3810712 0x96a47ac05f00ae 0x14c42d051298f6e) (w 0x2d9289dc4932263 0x14c2184b6580d2 0x39d4017821aa28b 0x3acc6e8514b89d2)) (q (w 0xac10d8625079e 0x89c5bb514ba296 0x2dc28a8c11f16ef 0xbc19c4b7185ca) (w 0x454e1e78eb28673 0x306065847d0181 0x187c8acc6490bbd 0x454e8a98e02a2d3))))))) (q (q (q (q (q (q (w 0x17ca8bec5811d5d 0xce28bfc22707c6 0x2fe6083802117f2 0x1de28c1c5c3192d) (w 0x56a8c2c561091a 0x8b602b822d213e 0x1e2c4b790851341 0x1b5c27249a1870a)) (q (w 0xc143618a68a10b 0x21444268777112a 0x139284fc6351bba 0x461e266802f0056) (w 0x140c28a847f20bd 0x13fa69cc4cd1a72 0x14128c4c603090a 0x337a8c5c481090a))) (q (q (w 0x430c6924cdf80d2 0x1a43db878ea187 0x2de61fe8b788f6f 0x42328c6cd610671) (w 0xe1c185508d8a8a 0x1344186518f81de 0x46461bf887e861b 0x464e1c4863d0e1d)) (q (w 0xdae0d2836b0359 0x460a8cac441078d 0x15b4757518383ea 0x129c3ab85b4a32f) (w 0x350e2e38d42a333 0x391a8cdc58120bd 0x13c2184e47839a 0x43b61e890eca33b)))) (q (q (q (w 0x138a8cfc6b10865 0x89c51f51a18a86 0x264a51fc5c318d6 0xb946628a3f0786) (w 0x380c36985e2947f 0x35328d1c3cf0c4a 0x40c79051a58c3e 0x134408084e29e43)) (q (w 0x20c8a7840aa34f 0x16c47f9514f800a 0x30827f9cde709ca 0x368c0b884e30046) (w 0x7960f285491e42 0x109c06d85db1751 0x5ac6d181710016 0x46a62718bd30b62))) (q (q (w 0x2ea46d18d9f08b9 0x1b5c268800b1696 0x3bec7f9445da352 0x1b8c22ec45d17f2) (w 0x10dc21d85589753 0x60e0c1870a97f3 0x33ca751c6251d45 0x369469d4cf38ac6)) (q (w 0x3e545e384f69fe7 0x38ca5e3c11f12ce 0x129c6af4e3387aa 0x42344ca85bd0b72) (w 0x151c35a854a894f 0x129a2a5c1df0ea6 0x43ba35ac75703be 0x1dbc37049958a92))))) (q (q (q (q (w 0x58423b8504a353 0x5862b98f270b6a 0x32ca8d5c2771345 0x226c4c14cb38e9a) (w 0x46b637b843c9137 0x182a8d7c6830c11 0x3f541975027a04e 0x3ce42648e86a363)) (q (w 0x18bc36e4e8785da 0x33e43778b42a367 0x1fce3fc87f30f7a 0x89c82a8f9f1d99) (w 0x3b360a08d1c8ff3 0x13fc08a83dd13e5 0x2aa28dac4cd14f2 0x46d42ad8b651856))) (q (q (w 0x46d600281129857 0xd963f1885706c9 0x46de098814306bd 0x424c6a980ff2245) (w 0x27763a98fa513ba 0x27126a9c61f1c69 0x224c51b884b081e 0x3762207c5c3111a)) (q (w 0x127c68551b98806 0x2232588c1d11622 0x21fa685c8991eca 0xb2c7cc42eb85d6) (w 0x229c1b288a09ecb 0x1fcc1f643658e56 0x3e6651b89a70fe7 0x1a8a441c88312b1)))) (q (q (q (w 0xf7c7cb51bb8592 0x158c08f8882a37b 0x27f60c089fca37f 0x354280851f0db1) (w 0x36c36c51c181a2 0x138c27285191a72 0x34e62e384cd2382 0x417c8e1c6492035)) (q (w 0x19e633c85a0a38b 0x3a4e6ac8e93080d 0x471e02f80571619 0x1d0a757c1311d5d) (w 0x261c4b24eed9dda 0x406a8e4c47b08ee 0x1b4c7de501b8c96 0x38e27dece03079e))) (q (q (w 0x38e2683c44f1a0e 0x15b47c351cb88ee 0x127c53851cd8876 0x29be0988a6e94e3) (w 0x1b1427f83dd0bdd 0xae430345ef898a 0x1a3c1fb85c70c22 0x12ec748468b8d16)) (q (w 0x19fc2c28c8ca39f 0x19ce339872c991b 0x47462b2848d0b31 0x3dce2e386131ee5) (w 0x474e17b813d068d 0x458603c83f522c1 0x21b25dec1071779 0x282c34e4a3b9476)))))) (q (q (q (q (q (w 0x38f454b8a78a3ab 0x475e2668d10952f 0x34f415683630755 0x1f0c3f586e90e5a) (w 0x1cb600491b486c7 0xb6270802d0a4d 0x3962293c543211d 0x28c06347eb83a2)) (q (w 0x423e03289f29cb3 0x11828dac6fb1cb5 0x2aaa8ecd05f0c92 0x1bd439f8ee50576) (w 0x379c54b89f09dcb 0x471c40751db899a 0x1a9637486a4a3bb 0x32ae42489751955))) (q (q (w 0x1a7a8efc2bb0d1d 0x350a51dc6651476 0x98413286070846 0x43d28f0c5c70c4a) (w 0x158c23250f581e2 0xda414682b088cb 0xac625890f6851b 0x13dc27886c50075)) (q (w 0x341201dca3712ce 0x403a1b4c40508fe 0x135c52f4d0587f6 0x2a3e26b8a8ea1ef) (w 0xbbc18e833f0ed5 0x2e5c15d834aa3c7 0x30242024b978482 0x12045c6813d087a)))) (q (q (q (w 0x2430386050696 0x1b6457b83730dfe 0x9ec2e382ef09a2 0x4048f14c0984f2) (w 0x1b641bb836d1812 0xdb617785c709a2 0xa6c604c1010641 0x90413e82110bc2)) (q (w 0x9061b682ef0b8e 0x1ce42f0864b23bd 0xd1c36c827d0632 0x34406b8b970696) (w 0x181c240836d05de 0x192e2e382410c0a 0x8442f0829b0641 0x46b656891ac8537))) (q (q (w 0x1b648d68d331e6d 0x2e5c09e80dd080a 0x192c14d827d2082 0x90430386050902) (w 0xbbc2e3800906da 0x417c8ac843c81bb 0xd2c1b986d9099e 0xbbc3008405009a)) (q (w 0x171c6638dab04fa 0x2bfc00542418cf6 0x177c35389b886db 0x9141b684fd0c97) (w 0x3742e382410c0e 0x2c109836c8483 0x171c302824506db 0x13742f14aff81ba))))) (q (q (q (q (w 0xec436c82110536 0x2e5c1a58b8d0e72 0xdb41228607009a 0x2bfc06e82ef0b8e) (w 0x9041e7864a8e73 0x9062e38aff0e72 0x3762e380dd06d9 0x374325c403201d)) (q (w 0x2b9a06ec5c70482 0x183c06e424189a6 0x1ce609f8eb681bb 0x2b9e380843b0d1d) (w 0x2bfe341909d0879 0x962099c13317c9 0x312454c8a91822 0x177a5cbc0a90952))) (q (q (w 0x3cde32b8cc7a0be 0xd5c30781671715 0x10f20b3c04d048a 0x59c0054b8b9e6e) (w 0x13842a9872c82cf 0x36c2651c6d71946 0x328c1a583b10cae 0x10f412280dd20be)) (q (w 0x59e0b3800b009a 0x139427085430e59 0x39246a14ca3899e 0x183c2e3905f198e) (w 0x3cde3a68ef49c93 0x406a512c2f51449 0x453c10a500f879e 0x403c30b84292037)))) (q (q (q (w 0x403e2e38877079e 0x10ba820c4af0865 0x3bc786509d87e6 0x10dc21c858c9e1b) (w 0x311c8528b0ca29f 0x46b63ab8e30a2b3 0x8c61968231065d 0xab64ac82ad1a79)) (q (w 0x70a8efc1df21c1 0x184c106417982f2 0x16062c08eae841b 0x3952309c5452249) (w 0x1d4c7444e558ea6 0x2f6e0888bda9d13 0x41b230ec60d0c39 0x1d4c8494eaf89a6))) (q (q (w 0x32ce2bc8cb2a0db 0x304a849c5852391 0x1d1422f4c138a82 0x44961fe918888bf) (w 0xa928c4c4792395 0x171c79642a585ca 0x35d60848d749e5b 0x41ea8c2c3df2309)) (q (w 0x47c851507b81d2 0x110e221882ea147 0x23d2116c11b0459 0x289c0c5482f80d2) (w 0x39ec14e836a8317 0x23d61e591c2853b 0x37de3a786fb1bed 0x21a421a85670ce5)))))))) (q (q (q (q (q (q (q (w 0x9dc5f55015a02a 0x1bac285870a97d7 0x2743288460a387 0x1a8c13f85d088c3) (w 0x225443888931096 0x1ba44a851c98d8a 0x325664a8254a397 0x24da4dbc387136d)) (q (w 0x350c8d1893111e2 0x84c1ec81111536 0x1876200861c91e3 0x133c005843d156a) (w 0x13a4272830d08b6 0x187421e51a38b8e 0xac230ec5c722d2 0x4464b42b18132))) (q (q (w 0x2b1412b8993002a 0x170c17282271f1a 0x4245d4401183ea 0x2b162ba8e3a9327) (w 0x39e23aac7551799 0x187c7204ba981fe 0x13cc2358830979b 0x25bc4b38de31efa)) (q (w 0x3d1c5d9446b823e 0x12b42034bb38aee 0x10dc2da8e6d09fe 0x5141a54e3b8d9e) (w 0x10748ca841a9cf3 0x42ae0eb90aa9e8f 0x476a7afc5711ebd 0x98421851958aee)))) (q (q (q (w 0x47963158e40a3c7 0x16f28f3d0930b79 0x5628f4c5b9089e 0xb0413451eb969a) (w 0x3f347a6869f03da 0x3d3654f8a1a8d3f 0x3b7a8f6c5450879 0x324a8f7c4e3099e)) (q (w 0x19941b24c938ab6 0x3c415251f1844e 0x1d743ed8a271ed2 0xcbc152c7df10b2) (w 0x47d609f8be4a3e7 0x1dea8fbc0a90329 0x1d348e751f98e9a 0x47ee2a48df0a39f))) (q (q (w 0x344a8fecba90015 0x14f46e851ff8a9a 0x17b44f75201899e 0x1b4c3078d24a407) (w 0x481e1138fb6a40b 0x1e2c3ca884308c9 0x10140268a8688cb 0x2e3424080ad0576)) (q (w 0x48262028d24815b 0x1fe608f85630ff1 0x5ee37d817b1dd9 0x3bb637d85830e7d) (w 0x26c2905c1f30ed1 0x10b2906c9890dae 0x10b62e38877079e 0x2efc6ba86d71b4d))))) (q (q (q (q (w 0x413c2f24d759732 0xbbc1a342138426 0x369e1fa84308bcb 0xc7c1bd81ed1b41) (w 0x25526d0c635063a 0x45240ae495580d2 0x3104898504f82ae 0x3f942b0855d086a)) (q (w 0x44c62b182ac9fcb 0x3722290c3fb0a41 0x1fd464c4dc98c32 0x88c2f847f58f8a) (w 0xf7c6574c998cd2 0x3b762a48edc995f 0x25bc4b38b4f0659 0x45261eb84e8969f))) (q (q (w 0x2eda16ac2d52285 0x2142194bb783b6 0x357636d8d5ca287 0x483e2668a9719d1) (w 0x2a2a908c01f1535 0x484e3698eb30042 0x1b1c36489db18c9 0x2a7c69249dba2fe)) (q (w 0x114480d52159efe 0x36c455a90bf052e 0x339c6a4501b9a86 0x4bc0eb83949a93) (w 0x20e43608abca42f 0x12341ef8aa8957b 0x157426389e8a433 0x20be417883693d3)))) (q (q (q (w 0x37a2548c0971521 0x12342cf4de98a6a 0x16642228706a437 0x18f48dd44458a62) (w 0x10b6308842ca43b 0x1264335921d1da1 0x46d621d91b4a43f 0x39c60988e712195)) (q (w 0x2a4a7e8c4831fa1 0x1eec64a4a938dd2 0x2c5264ac2210fc6 0x21c46c54b15888e) (w 0x3abc825843c9b17 0x3de65a80f69d5f 0x36aa00cc0190789 0x1cfa306c5c70c1a))) (q (q (w 0x162c0e14dab8df6 0x36fc768504b8766 0x471421e495b92b6 0x343e687800a9b7f) (w 0x45225d3cba71685 0xe8447c50cb8a8a 0x84e2e382128743 0x1c3c1658d8b1129)) (q (w 0xc744c4837b11d2 0x246c45686d70a52 0x77c0ee84e509d2 0x248c31a89ab020a) (w 0x84c48e81711242 0xbaa082c9ab020a 0x2a34271421385da 0x4142175c10f14c6)))))) (q (q (q (q (q (w 0xbb627184e9099e 0x3e5a4c4c0771b25 0x18c3e445ed8bda 0x364e08689989b17) (w 0x47ca4d7c10d135d 0xac6ff5051844e 0x18ac1e78e031516 0x240c1958d8a9bff)) (q (w 0xa9400882570506 0x7d469f8f8f1f1a 0x1c1a152c22705ca 0x1aa4869432b8fae) (w 0x26dc59f8f0c8d53 0x31744eb8ee89b17 0x35f43608ad6a1a7 0x3a348c74ad78ac6))) (q (q (w 0x3a3617290509afb 0x2a828c13b14f1 0x13344fc9051135e 0x15fc0be847293f3) (w 0x442c274417d8df6 0x27fa885c5290e0a 0x4ec4d649ff8a8a 0x47ce1fa8428a38b)) (q (w 0x2a6a830c0e720c1 0xba47ce52219bd6 0x488e09c800a9f3b 0xd22741c3f11d05) (w 0x1982912c0430082 0x15b46f7466184ee 0x489e3f383aa9bdf 0x48a68d383390015)))) (q (q (q (w 0x2e3a915c01f0015 0x1e049134b8f8a62 0x171c5418d42a44f 0x48b610a8a838c1e) (w 0x430418c91a31b61 0x183c2e38877079e 0x1340e251a3977e 0x207c8538304a45f)) (q (w 0x3c1c45388a10eee 0x48c62b18d3aa14f 0x198c24c8db31869 0x36ce30785c71b5a) (w 0x36c2547ca8f0879 0xde456183d908b6 0x2c561c60f0b8e 0xc1c07481fea467))) (q (q (w 0x171c27d923283ff 0x4364724843ca467 0x171c27d8ae70df6 0x374916827904ee) (w 0x197e32f8ed2a46b 0x379291bc47b097d 0x192c27e82f709aa 0x2a91cc60f0b8e)) (q (w 0x2ea44568c5b0f7e 0x20fc46a8d650a86 0x3c1c2b188a50de2 0x34e427e47bf8dd2) (w 0xf643df89190c96 0x1aac2ef85e114d6 0x22fc4918e310d4e 0x245c44790fb1b7e))))) (q (q (q (q (w 0x249433d866311f2 0x3d6406e86a9194e 0x241c30785c71b5a 0xcfe19f85028d53) (w 0x23d421e84cf1bfd 0x37433d8f590d52 0x183c2e38dad120e 0x48cc39887588d53)) (q (w 0x183c2e38d051c3a 0x2f8c4db88d48f7f 0x1340b3834b05c6 0x48d491982451b76) (w 0x38c456187350e62 0x1547ac88f91246 0x171c6d680dd0292 0x2e2a0b3d0d90c1e))) (q (q (w 0x36ca535caf70df6 0x228c5518af790e2 0x201457b4b8b9142 0x3c1c49281670fa6) (w 0x3d6447480691716 0x198c2c787bf122e 0x248430785c71b5a 0x3740a480551246)) (q (w 0x59c44788be82cf 0x200c59041678c1e 0x245c1ee84990d3a 0x3b4c3458f8b0c66) (w 0x171c13b86850d0e 0x1a2e47489210cc6 0x1a3c53589d52465 0x13347ac91250d16)))) (q (q (q (w 0x2464325888f117e 0x36b448380dd02ce 0x59e354860f0b8e 0x852345c7531729) (w 0x36c46a18297230e 0xf6460546a981ba 0x465c3ac47bf8d52 0x2efc19b905f0482)) (q (w 0x18143df86a91c62 0x183c30183fd14fa 0x1cc45c642418b8e 0x3b4c91c8277188a) (w 0x37430785c70bc2 0x45f421e43379c62 0x462c19b84570e63 0x241c35487bf0482))) (q (q (w 0x2b9c6dd92328483 0xcde13b8279171a 0x183c2e387530cbe 0x1d62354ce3101ba) (w 0x1aa23dfc93100aa 0xcdc76946a988ae 0x171c3df87530d52 0x374307888f1c62)) (q (w 0x85219bce311512 0x3746d882971586 0x1d4c49846a99a86 0x1c04919405580aa) (w 0x10dc21d865f04f2 0x183c06e85c7080a 0x29f412286a9079e 0x1aa419b86050c06))))))) (q (q (q (q (q (q (w 0x171c4478e3100aa 0x1c0202ac0dd0c1e 0x36aa06ecde504f2 0x90402a43378ade) (w 0x379202ac90702ce 0x246a120c6ff0a2e 0x59c02a85179a06 0x13da02ac9071eb2)) (q (w 0x2974005416795e2 0x200461a46a98e4e 0x17c1e180f115c6 0x1434072910a8dff) (w 0x1efe0fa88491866 0x1e3c3d5803d1641 0x7d403487b31002 0x297622992369007))) (q (q (w 0xdfc535c7bf1005 0x2b9e6f891fc9513 0x58c420c841085d 0x32dc1fb8e99026a) (w 0x15744bd41638c32 0xb14508497b8dd6 0xf041ef83890702 0x2ce4575897b166e)) (q (w 0x126429a81cd164a 0x3c1a578c63500d2 0x42422e4af79412 0x3bd437188bf08bb) (w 0x2cde4838cd106a2 0x23540f2c10303c9 0x23a445f8881070e 0x2e361ab88be9717)))) (q (q (q (w 0x241c59b88f91716 0x1abc84a4b3799a2 0x2c1228be5008a 0x3afc13b887301f6) (w 0x35b48ef87ed03be 0x241c097890706ae 0x231c483835703ca 0x14823f6c055166e)) (q (w 0x1a448b86190976 0x1c9c00580330f56 0x1efc3d99009115a 0x17a4440837b06fe) (w 0x2ea448e81f50c6a 0x1c9e02a87ed0a92 0x21242868f231051 0x79c45690090f66))) (q (q (w 0x7d431a85490e4e 0x23a402a87ed123a 0xce46d4472799a2 0xd4476c8549021e) (w 0x15439388f905de 0x22a2393ccd1120e 0x2e5c10f88990f76 0x46348758c8117fa)) (q (w 0x38460e837b17d6 0xc746d485db10fa 0x1b8c1778703159a 0x47d400540e186a2) (w 0x247449280e10222 0x334402a80071e6e 0xbbc39387ed0292 0x23a448383511732))))) (q (q (q (q (w 0x220448e40e199a2 0x23e459bc3870fdb 0x2cdc46a4b9591aa 0x1545ca88e8966f) (w 0x386070872719a2 0x3bd481e8f1d13b9 0x40f401c89190ea6 0x241c02a80e11246)) (q (w 0x289c77140e199a2 0x14a4523472783ea 0x38449047278e4e 0x291e1db8bc881c3) (w 0x379c5cacc0b1a1d 0x17e25e4c5550466 0x17e66058b9505ee 0x248c44086351511))) (q (q (w 0x247448b89190f4a 0x23e41ab89210bd2 0x2e3402a890706a2 0x32bc1484a89920e) (w 0x471c8c2880e97cb 0x23a25fec0e9029a 0x23a2544ccd11512 0x122c4324c1d99a2)) (q (w 0x31162cd859f0a52 0x4294653c7691fc9 0x36ae8278fe49a0b 0x2b9c1e8909d1441) (w 0x14c1f787610016 0x1e343d990010f56 0x2a2430c85e90a1a 0x22041c388d506fe)))) (q (q (q (w 0x248c31a8c27115a 0xd5c48c87a51242 0x23e402a891d03ea 0x14364838c1d06a2) (w 0x2f8c1608c790015 0x54412d83ef0ec2 0x1ecc41c8d050392 0x1efc53187590f1a)) (q (w 0x39407880e91c3a 0x309c46a88ad0a1a 0x248c4408635070e 0x247448c81f50f4a) (w 0xd5c49080e100aa 0x2a24483835111f2 0x14364838b8d183a 0x241a3d5c4cd1791))) (q (q (w 0x53c48b4a89971a 0x53e53c8cb70ab6 0x23a446a80ef1aae 0xd4447c892119a2) (w 0x241c28687ab16b2 0x1a459247ab9512 0xdfc4014b258932 0x7d444086351866)) (q (w 0x200e48e89171246 0x2e5407f8b59029d 0x27c46f380e51816 0xcec0a7c8030a52) (w 0x1eac47485e9099a 0xd4447c850d1512 0x15466889071242 0x200e0348c2a8677)))))) (q (q (q (q (q (w 0x38740a74bc98932 0x248402a85e9099a 0x2a24286835111f2 0x1eac070833b0eb2) (w 0x53e66888e9120e 0x2e5400582451479 0xcec26a85f88677 0x379c70986988677)) (q (w 0xcee371833b099a 0x1b8453c85890eb1 0x143607188f889ab 0x241c8be833b09a9) (w 0x241c0a1814f01c2 0x135602a891c8677 0xdfc31a85e914d5 0x248a2fcc9211102))) (q (q (w 0x24640a482fd0f4a 0x245c19d84d50bf2 0x17e601c891889ab 0x424234cc6d72121) (w 0x156c33183b91576 0x20e443685990d3a 0x18d424c85351866 0x2ef43e88b2a8f57)) (q (w 0x1a642718ce90a52 0x1a663d588d50206 0x7d4424910b1865 0x5c403d81288f57) (w 0xb2c45681e3072a 0x40c3d5886d0d46 0x18d434c838711aa 0x17e445f89231a92)))) (q (q (q (w 0xcec48b849903ea 0x15466880e1029e 0x247448384d51242 0x19ac850407b80aa) (w 0x1f14298852b0f86 0x1264374851d12f2 0xdec44a8c80872b 0xa42ea81ad109a)) (q (w 0x73c35244d5877e 0x53c5cc807a8a3b 0x352203dccd111d2 0x48a234ccb990072) (w 0x2f0c7da8d490e32 0x38c46181331c6e 0x23e4474869905de 0x245c57888d48267))) (q (q (w 0x30bc34cc91d117e 0xbbc5238b991a8a 0x2464677892311d2 0xcec03d88f90266) (w 0x241c6688055029e 0x2b2a03dc92101c2 0x4ce31a884912ea 0x1ee03d80e11235)) (q (w 0x4382070c6d306cd 0x40420a7c08903ba 0xcee0ac90010232 0x1ea1b3ce411235) (w 0x32a476345178a2e 0x38143c782c7006e 0x1ddc4ba881f13ce 0x229c44f88a10f76))))) (q (q (q (q (w 0x1ea3d5c06903ea 0x1aac30447d199ce 0x230e03c823d0862 0x2bd412386610d6d) (w 0x1ade0328d0c8cc3 0x241c28b8091067d 0xcfe67e807a8123 0x1ffc3dd90d516c5)) (q (w 0x370420b4a3d9012 0x914434800b001a 0x17a44d38b630ce6 0x32a47f746738ac6) (w 0x279c7029007058e 0x19cc44687b10f9a 0xf9437888d50ec2 0x1ba42f4856307be))) (q (q (w 0x2352523c1f500d2 0x1bc46f3867b1442 0x2442ad800b0c12 0x133471c8b831bb2) (w 0x1a4c1ee8a471232 0x248c374891d0c2a 0xd4447c85170ea2 0x15403d833f120e)) (q (w 0x29ae5108de6948f 0x2aee33d83fd0c11 0x29ac00580ff19d1 0x2d641c391049597) (w 0x1ec419d4b9591aa 0x2d8c66e833b8f16 0x46e40728919147a 0x29ac5658ce9048a)))) (q (q (q (w 0x291c20686150bd2 0x15448e81f5172a 0x1a4483835111f2 0x1ec19f87511246) (w 0x1eac7834c1d8a2e 0x13346d689190cc6 0x18542f484c50da6 0x1d4449186e9123a)) (q (w 0x241c1a888f90a2e 0x1eae02a807b067e 0x139433980e50675 0x106c66e83bf0ec2) (w 0x7d403485e9147a 0x24640488aba8677 0x1eac60e84630676 0x23e40fa8a47172a))) (q (q (w 0x241c30a869306a2 0x248c3748055123a 0x145c03d833f0ea2 0x23a202ac7d100d2) (w 0x15648380551e52 0x1aac00583cd1b91 0x36b43258617087a 0x145c30a86d309a6)) (q (w 0xfdc5c1807b067e 0x244304433b920e 0x2c69586ab0dc6 0xfdc5c1833b199a) (w 0x1ec19f89070c2a 0x1b4c30b8a208123 0x311219dc9af1be2 0x20dc0e88ef901ca))))))))) (q (q (q (q (q (q (q (q (w 0xfbc5b188ad0f16 0x23a43b0800b048a 0x1bc446a833b1e36 0x1854371835111f2) (w 0x24448c8563120e 0x1d4449186e90a2e 0x1ec19f8055122e 0x1545c68ce680ab)) (q (w 0x240202ac07b120e 0xc2c1e186c9006e 0x1ddc41a881f198a 0x229c44f88a10f76) (w 0x154492403783ea 0x15603d833f0e96 0x353a03dc0ad1f15 0xae402184310d56))) (q (q (w 0x1541928b611f4e 0x113c81440918b8e 0x1e4c3b640ad8792 0x1ab41599146848b) (w 0x3022159caf50c12 0x7d464b433b85e6 0x4441af433f85ca 0x33ea1e6cf7909d2)) (q (w 0x134e08f83ef80c6 0x408228bc55d0e8d 0x32547b187c710d2 0xdfc428880110da) (w 0x22042ea87bf070a 0xb9424c81f50c6a 0x3da470785d48c97 0x4c4709467383ea)))) (q (q (q (w 0x14f45bc8a448d5b 0xff42c38e388e8f 0x21244ba8b2e8f57 0x292c68747d18c6a) (w 0x201415b8290906b 0x1e441e0896f12ce 0x377c0ad8cd90f16 0x1d0a148c11f230a)) (q (w 0xe942ad86631c9e 0x21b47be85990d3a 0xade02a87db1072 0x1dd48e391eb17c9) (w 0x3dd421a879b02e6 0x13ca3bac1cd0ac2 0xf0436087750bfe 0x347c4a8870f0606))) (q (q (w 0x25d461987d11fce 0x126431a86ff056e 0xade02a82e5023e 0x8c22ffcd671b85) (w 0x2ff43d6815712e2 0x47c8c282e50f86 0x422445646ff80ae 0x10c43f084a5107e)) (q (w 0x182410f8261065e 0x154c21e83f30d06 0x8da3bac5290a86 0x182478984e1167a) (w 0xfec03c823d0862 0x1dd608f877515ce 0x3bc1c382451bd9 0x91646a8b590a6a))))) (q (q (q (q (w 0x39ec6a182630195 0x43648b38cc720be 0xadc029891d0b8e 0x55c0ac88ad18b6) (w 0x47c2c7861b0fd6 0x248448b8be30302 0x98e4918055048a 0x3bac4b790870ed9)) (q (w 0x98c3c6878b0f26 0x3a541228775023e 0x40b447c82e51246 0x248402a861b13aa) (w 0xc1a131c925030e 0x1f547be832f2106 0x1db6172811f0fc2 0x5642c9805f0bfd))) (q (q (w 0x1db43c9882302ae 0x47c131852b0a62 0x3a541228775122e 0x40b447c82e51246) (w 0x248402a861b13aa 0x3d2131c925030e 0x14c427184c52066 0xa7207ac0e50a52)) (q (w 0x316c663843d0aa6 0x171c86c818117c6 0x3d457682b7123a 0x1e4c411883f0fd6) (w 0x9140c08921023e 0x1544ea81871246 0x23e407880e901ca 0xda48d78aca81eb)))) (q (q (q (w 0x3c4436686d30b8e 0x87c1548f5d0066 0x1f847be832f074a 0x98c07480f101ea) (w 0x3a541228775122e 0x248449188f905ca 0x17a40c389d5205a 0x47c275861b049a)) (q (w 0x33a207ac92500aa 0x28848a4426394d6 0x6bc0d5429d887a 0x2762a9809d035a) (w 0x5aa0d5c0a918f5 0x8dc21841afa046 0x10bc1b4c609056f 0x2b9c1fd8079047a))) (q (q (w 0x38641198a648bff 0x3a523cdcd110eeb 0x14947f447ad9532 0x21e48e4895a90d3) (w 0x1704434888d134e 0x198c336866b1b5a 0x25e4295853115ee 0x1ba402a82e50932)) (q (w 0x1812335c6350ac6 0x240658e827d22f2 0xd7a4b8c3871f25 0x41b460f8e31225e) (w 0xc943a9903d0a8e 0x16e251ecd0300aa 0x84c1984a478afa 0x39c42dc4213865a)))))) (q (q (q (q (q (w 0x17e40ef8a350aee 0x246c4e0903d1c62 0x3c9c226843c9497 0x23542a48f21132a) (w 0x23e44908881070e 0x247474b8f5f1a06 0x26560ef88e91c62 0x40c0d684d51e31)) (q (w 0xdec1c388d51e42 0x13562e581f51102 0x264e47c876f1325 0x24a413b868f1345) (w 0x183c56189ab245a 0xc9426a891d0b8e 0xbf40ef892500aa 0x24a63ab892111d2))) (q (q (w 0x183c32f8f0f2355 0xe1c440891d0b8e 0x151421e88d50d5e 0xc94494853d0a92) (w 0x1d5c49088e900aa 0x10b43f6465f85fa 0x10f446a83f3070e 0x23a429e85490a8a)) (q (w 0x2cda216c2fd1242 0x452c89c88770206 0x264c17e865f085a 0x1d5c49081df11d2) (w 0x292c4918e2b132a 0x2352216c3a51236 0x3a5c79088f912e2 0x26f416580671246)))) (q (q (q (w 0x12d42288917115a 0x1d342d184ad089a 0x47a474788e9123a 0x1d347188055087a) (w 0x37ea256c1871242 0x19c4b845a38d06 0x387437089170ede 0x247402a8e1b1246)) (q (w 0x2484165874d1c62 0x25c4491465f830e 0x19c74b803911f2 0x23a4165891d122e) (w 0x197c2ba89191c3a 0x12b40f49039115a 0xcdc02a88e91242 0x1d342d18e31030e))) (q (q (w 0x1eb4216891b074a 0x183c01c41e9917e 0x3ea47ad43378c32 0x197e0b2906c885b) (w 0x24a62a390b10b7d 0x43ec60f903d0cbe 0x11dc813465f9c62 0x117474b49718d06)) (q (w 0x38a446a445d855e 0x15bc2564993a072 0x1d3481c89930af2 0x13a40b28a46895b) (w 0x20a438683bf0a52 0x1f4c3bb884d1132 0x12b41c38cc51716 0x246c02a82e50e9a))))) (q (q (q (q (w 0x1eb44748635117e 0x18d43df889e8e1b 0x47bc2db48299102 0x156c2a4810309aa) (w 0x235481c882912b2 0x1c344928881070e 0x246c3d688e903d2 0x340c49044d5917e)) (q (w 0x3c0226ac91b09aa 0x3cb44d1821f0cc6 0x2494561922d04ee 0x171c30791ad1c6a) (w 0x15419284d5123a 0x1eb417e870303d2 0xe1c71041e99236 0x18d425681f50ba2))) (q (q (w 0x61c7188921123a 0x1afc37489250e9a 0x246c02a82e503d2 0x7a63d688e9117e) (w 0x7a447c876f08b9 0x7a63d688bf1236 0x7a449189c30cbd 0x384a0f4c8bf1236)) (q (w 0x15042a8843d236e 0x343a22ec4cd0f5a 0x267c6f3815f01f6 0xcdc48c84cd08ba) (w 0x1eb474b86dd0dc2 0x3ec41a415f9246 0x12b626689f11bce 0x1afc2e089a719c9)))) (q (q (q (w 0x3947b48c970f9a 0xb9427084e3077e 0x41ba26ac1f500aa 0x2c1fd8f8b08f6) (w 0x197e36984d11b5a 0x3de432f84d50edd 0xe419b85631732 0x24740f484ad1232)) (q (w 0x248c3a287ad11d2 0x460219bc15f1396 0x1f8c3bb8c9518ea 0x348a26ac1f505ca) (w 0x210c53888ad0112 0x24641f9856309aa 0x15042a88163087a 0x2e6447c855511aa))) (q (q (w 0x24740f4861920ba 0x1543d688e91242 0x488447c40898a52 0x246426686ac82c7) (w 0x15042a88039087a 0x272c19b80890f5a 0x42e2044c92302be 0x1ea0afc1c903ba)) (q (w 0xefc4d5815f1be6 0x3c3c24c8005203a 0x24642b18db9122e 0x23a42c78055064a) (w 0x183c2e389210f5a 0x12b203dc1e91b7a 0xabc4e5807b08ba 0x183c7188bbf13aa))))))) (q (q (q (q (q (q (w 0x2c1a03dc9230112 0x1ec2c787030e4a 0x384c131408983d2 0x22430c8103099a) (w 0xb9454988d50262 0x23e4718891d03ea 0x1c0c39287591d2e 0x1ec3d688e90b1e)) (q (w 0x245a044c05503d2 0x24642b183951c3a 0x22041c2837f0112 0x3a5c48e88f90c6a) (w 0x163c39287591c62 0x1ec38187ad11d2 0x406a044c1e91242 0x57e2e38619055e))) (q (q (w 0x57a19bc3852321 0x10f20afd0d9079e 0xe5636984cf1bea 0x1f1479c8cb50ecd) (w 0x21443048c95043e 0x175433983f30d06 0x13942a183bf087a 0x31d4531839509c6)) (q (w 0x23543ed87b30206 0xe141c3837f0f7e 0x247431a81f51102 0xabc47c82e502be) (w 0x1c0c3d688e90c32 0x224492892100f6 0x36120afc0551232 0x23e43b788ad03ba)))) (q (q (q (w 0x18d4325839590de 0x10dc86c83db123a 0x245c49280550bd2 0xf6a22ec3bf1232) (w 0x172c31a864b072a 0x246448b80550bd2 0x9e417d4395877e 0x4824157922d0012)) (q (w 0x171c3078ac31bca 0x1bec2678395123a 0x1c0c02a8325087a 0x2240af845d124a) (w 0x1eb4474892100f6 0x1dbc6ba439583d2 0xf5c48e864b11f2 0x1542f4839507aa))) (q (q (w 0x248403d87ad11d2 0x245c48c808903d2 0x43421cac3bf02be 0x2ad490482af0cae) (w 0x183c86c8db11a86 0x117602a83250b8e 0x154c7d784630879 0x139427482c5099e)) (q (w 0x21b408186a30d3a 0xe1c1bf87bf11aa 0x23a42f48881070a 0x4140b644ad8c6a) (w 0x2f4c08486d710fa 0x247425688f90ede 0x245c24c839508ba 0x1ec38187ad02be))))) (q (q (q (q (w 0x22449281e91242 0x2246fc892480f7 0x1b4c7a6407b80f6 0x2ea4271829d0016) (w 0x2a4c46a85530206 0x248c49282e503ea 0x43ec0c3876f123a 0x185402a8ce71b7e)) (q (w 0x23a40f48439086e 0x3f22044c07b0f5a 0xb1c88587c90936 0x158c0fa80371f02) (w 0x212445387770f76 0xde452883f113e 0x171c6de867b2429 0x31740298037123a))) (q (q (w 0x1ddc08181d702d2 0x229c46a81150442 0x25646c18883155a 0x1a4c3d688e9064a) (w 0x1ba43b782e50c2a 0x24942b190fb1246 0x245c6738055030e 0xde03d81e91232)) (q (w 0x133c13c82fb1bc9 0x10f40048ed30a3e 0x36f433d8f0f0d4e 0x1eb402a83250b8e) (w 0x286a082c61503d2 0x36b433d8f0f242a 0x7a43d68055064a 0x1dc4423415f8c2a)))) (q (q (q (w 0x182456a8115043e 0x19ec23f83bf02d2 0x33a413184e5177a 0x75c0af86d30b82) (w 0x7d454988d50206 0x1eb44748105123a 0x248c30a82af0dba 0x158c3b782e521f6)) (q (w 0x339c02a8187124a 0x1ec0f480891232 0x45420b8846820b 0x2ef41df816915aa) (w 0x75c67484e5001a 0x7d454988d50206 0x1b4c2e085c7123a 0x57e2b189170bd2))) (q (q (w 0x42ac4ba8a5b11a9 0x3c1c21e812d113e 0x36b4331867b1e1e 0xdc1d2810502be) (w 0x1dbc491892505ca 0xc9467390fb030e 0x1eb447481e900aa 0x22403d86150d26)) (q (w 0x150c43240379232 0x3da452d80e511aa 0x227c48e877712ea 0x10f4783900f114e) (w 0x36b430b86630d56 0x246404488e903d2 0x61c49290fb1246 0xdc15788f905ca)))))) (q (q (q (q (q (w 0x185436e80550f5a 0x41bc330410580f6 0x19ec25183f32136 0x40c2718543087a) (w 0x24740fa8a9311aa 0x339c08286d30b8e 0x248c04488e9064a 0x61c49281e921f6)) (q (w 0xdc15788f905ca 0x1543d6807b0c2a 0xfdc3698d30806f 0x2241928a23020b) (w 0x4b602a87ad006e 0x34c41fe84031595 0x24740fa8a9311aa 0x22447486d30b8e))) (q (q (w 0x185415788f905ca 0x43ec49180550f5a 0xdc0c3892503d2 0x10f2096c12d00f6) (w 0x4b46d6867b0b02 0x1ec30a8089006e 0x4c4515403783d2 0x2bfc21c8e4880f7)) (q (w 0x4b63d5843c8113 0x2efa01bc037117d 0x133c8d0415f86be 0xe568358b3083d3) (w 0x18d465585cd0265 0x1a0c13143fd92ea 0x117636a86d714fa 0xbc634282f11e7d)))) (q (q (q (w 0x6ba256ca9f17e9 0x6be0ee8d951b0a 0x288a084c10911f1 0x38602a832501c2) (w 0x3b9228fc24316d1 0xeec0e145cd8e8a 0x2cc47d843bb814e 0x3f40bb83bb1896)) (q (w 0x346c158800a81fb 0x68c04b8c4a8c97 0x10c30441a38776 0x18640488c368caf) (w 0x1a3c15e80c68123 0x15dc64340c79d9e 0x16ac47f843c857b 0xef22d4c9f50b52))) (q (q (w 0x90c02384310b66 0x197e1fd804b0086 0x248448e863512bd 0x3e6a339c48b0cc3) (w 0x248448e88ad0596 0x1ab63c8887111d2 0x1b560a9811f1231 0x10c40e480530d5a)) (q (w 0x198c33985b70a42 0xefc072865f0c12 0x14f485b85c109c6 0xc941fd843d1f16) (w 0xaf42d489f52346 0x40f44918e35205a 0x23e430c8e1d1a06 0x469a2d4c055006e))))) (q (q (q (q (w 0x27d42d4800b1abe 0x91a2d4c8f91362 0x122630484890156 0x247431a8ce12395) (w 0x469c2e085291242 0x154192800b1f4e 0x40f48d18923205a 0xefc71a89251a06)) (q (w 0xfcc30c84a10852 0xc942d88df28cbf 0x3940e486d48ce7 0x1ab433984e30b6e) (w 0x10c3048663090a 0x14c32f85210082 0x16a425083f30862 0x248c70e80371362))) (q (q (w 0x1864681903d2346 0x23e481682bd00aa 0x12b46318864857b 0x16a626886d30c32) (w 0x3e9c2a283f30879 0x133c76f84ad0b52 0x15419282bd0da6 0xaf630c88f9205a)) (q (w 0x1cd439980b30389 0x346c3ac81eb14fa 0xfcc14e843d0aa2 0xc940058fa7028e) (w 0x40b401b814900aa 0x133c36986191c3a 0xa7626d84d1099a 0x16a61fd8a9f085d)))) (q (q (q (w 0x1fc0f580b30779 0xdc02a8149064a 0x18646d6867d0016 0x52402a8325028e) (w 0x10f42a9891b006e 0x1d2c2c6916f0866 0x16a47d3829d07e6 0x133c26684d109b2)) (q (w 0x40b402a83250da6 0x3eea059c6191c3a 0x24841d28635169e 0x158c49281870e86) (w 0x2464491891d02ce 0x45401b805516b2 0x17042fd8edb1236 0x150c28a85190a36))) (q (q (w 0xbcc21e90f70a82 0xefc1e483cf0016 0xfcc1fb83fb204a 0x2cc4d8852907ba) (w 0x23ac09d80e082cf 0xf3c816803701c6 0x40344e5413b861a 0x1543c6878b0fa2)) (q (w 0x34545ac429d806e 0x19844e4458d8392 0x14c218848b1a9e 0x1864490829d02b6) (w 0x247401b8055023e 0x1ba4918429d8cc6 0x43ec3a58923124a 0x1824331858d053a)))))))) (q (q (q (q (q (q (w 0xcec60082771f42 0x40417986191c3a 0x170418683cf077e 0x40b419280091f4e) (w 0x36606c803700aa 0x3d047d0829d0c11 0x33cc4928187207e 0x163602a83250c32)) (q (w 0x22b405391770879 0x74459981e90342 0x16340e481cd16b2 0xdec38c82b31246) (w 0x1b8c70e803701b2 0xefc08085290c32 0x1b3418683cf0792 0xc940048fa70b82))) (q (q (w 0x2d6206cd02d00aa 0x403453941a182ee 0xcec13b8c008567 0x330c3048199048e) (w 0xacc49287450d06 0x1dac291843d0342 0xf2448d813b01b2 0xc94004830d0202)) (q (w 0x3874816803700aa 0x59c05985290c32 0x1d0c5b6884281b3 0x10c424584790b42) (w 0x1b34304821f0086 0x273a09dcdf50d06 0xe9421883310916 0x18243a1821f0086)))) (q (q (q (w 0x122c4e7832e8343 0x17f479f84ad05c6 0x1446944331843e 0x210c3ca815b00a6) (w 0x7ac01f81be80a3 0x168424585210862 0x146c0d0833100a2 0x10f42a185150a32)) (q (w 0x4ec0c381491c3e 0xdc08f82b3124a 0x15430c8e1d0a52 0x113c03984c2807f) (w 0xa72028c429085e 0x430c0d08f410b82 0x10f401f85150a32 0x1441df83c909be))) (q (q (w 0x1d1400591a30276 0x47c1598925030e 0x40b401b8055064a 0x2cc4d885291c3a) (w 0xaf406c861902ce 0x391468b403f91f2 0x2c8d180e311d6 0x387481680370e8a)) (q (w 0x381a028c9b10c32 0x10428a8609056e 0x2c0708c871c8a 0x14404880e311d6) (w 0x26c470e902d006e 0x129429040518c32 0x7a42a988ad087a 0x2d640e8800b021e))))) (q (q (q (q (w 0x186401b8051007e 0x3640b380b31362 0xaf448d88f9057a 0x373c0208368807f) (w 0x186426680e11c8a 0x2461e883cc80a3 0xbac45684a510c9 0xdc5ac81d1021e)) (q (w 0x87c16584d28167 0x248430488ad1232 0x128c23d84a500a2 0x186401b80550876) (w 0x3c244e5405191d2 0x1e2c3ca900d1086 0xc6443b80e320b6 0xbac17688d501ca))) (q (q (w 0xdc02a88e900a2 0x18643718e1d205a 0x180a028c48b0166 0x13a436984cf046e) (w 0x14d414e40d989c6 0x24944e581871e7a 0x2464542878b201a 0x182447488ad11aa)) (q (w 0x104021810f01c2 0x10c443285c1077e 0x3a8c25684290a42 0x40b401b805500a2) (w 0x246c05986191c3a 0x1b8c04891a70016 0x154192902d0c32 0xfc8d380911d02)))) (q (q (q (w 0xc9430c86e3057a 0xfe47c902d00aa 0x23b44938e4b1261 0x24841fe89228087) (w 0x375c7cb881d123a 0x1b6c6ae899f124a 0x12040218dad0c2a 0xefc1ec837b08fe)) (q (w 0x13a41908efb080a 0x1b5c26286d3099a 0x31c408883390d9e 0xdc02a83dd0016) (w 0x91a028d1a7205a 0x1a0c39e860b056a 0x248464089228123 0x13cc40e8975123a))) (q (q (w 0x23a4071811f0ac6 0x267c04889251236 0xdec30a86db087a 0xc8477d8d2507ae) (w 0x1b4c267920509d2 0xce436786d7098a 0x1541928c710222 0x2c028902d006e)) (q (w 0x158c4c64051a34e 0x246c5ac8dd7023e 0xf6c27480e5021e 0x14816803700aa) (w 0x1334262860f00a2 0x3c1c295921e8123 0x245c49089232396 0x25d443888a5123a)))))) (q (q (q (q (q (w 0x207441088231322 0xe408f856309e6 0x10fc48d88e901c6 0x40b401b84c50122) (w 0x154492860f0c2a 0x11c8a781c68123 0x1a3c3058e450096 0x1c0413d837706e6)) (q (w 0x1b6421b84391566 0x1384188831707b6 0x144002809119d2 0x2ce370860f0c2a) (w 0x246449086991245 0x4ee0a480e191d2 0x38e472287370c15 0x59c09d891a82cf))) (q (q (w 0x43c1ed86d905c2 0x33a42708311062e 0x144002902d006e 0x2cc370860f0c2a) (w 0xe4c1c6851e82cf 0x6c439f41a19662 0x6841908d9f013a 0x43c27483db08b2)) (q (w 0xe46eb409d800a 0x246c04e813b8276 0x59c36786d7099a 0x14481680370166) (w 0xda04ec60f0c2a 0x183c30a902d0276 0x33a436b8da88167 0x2ce059891a82cf)))) (q (q (q (w 0x1b6c8eb8167021e 0x144002902d013a 0x3444059409d8c1e 0x2743698ce9021e) (w 0x2763078051000a 0x40343c58313122d 0x61c09d41a1823e 0x1546eb81a1124a)) (q (w 0x23a401b8b59205a 0x1d7445441b1a05a 0x24940ad81870f22 0x31447481a1115e) (w 0xc840e482190516 0x90c0238b31035a 0x11643038a9f043e 0x36436b86d307b6))) (q (q (w 0x6c40878ce909d2 0x15448d8dd7023e 0x1481680370292 0x1448eb809d00a2) (w 0x1c443538758808f 0xc6479f8de50bc2 0x1b8c36e84e30622 0x417c30e40d98b8e)) (q (w 0x13742ee41a18cf6 0xc646a141eb8dae 0x7ac390423789d2 0x2bfc13e8759071e) (w 0x8dc26e83d50536 0x1b3c36b84cf0342 0x30dc5b0824301b2 0x1b8c36e80470b8e))))) (q (q (q (w 0x8da023c051013a 0x23a204ecbbf20be 0x724062815b115e 0xc840d682190516) (w 0x1a143ac41a1823e 0x6c40d08b3120ae 0x11402486dd0c0a 0x116422686d3009e)) (q (w 0x1436b84dd087a 0x378c41287950072 0x2741df80431bae 0x1442018401099e) (w 0x40b4262804707ba 0x1cf20d6c03700aa 0x4ec04881a12086 0x6b430a85f70db6))) (q (w 0x375c6f188250f2a 0x113422c80431b52 0xdc02a83bf09ba 0x1241ee8005205a) (w 0x1b5c3678403008a 0x133c04e843d098a 0x10e02880470802 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(3,125357748822163),(8,38387195256940211869229097),(12,3320765255824928448533),(14,130868728892618215167950853),(18,66800826099900788803485832),(22,75566055071195379098886278),(27,1892376),(28,1139536063473451095),(29,1022627332297918447693611843624),(31,15503794228),(33,69823731214997786640031925),(35,8523404689330046288053),(40,8523404689330046148742),(42,1892406),(44,1720444882952609847),(53,402911437705313977339673357268952100683780),(54,1460477106411747793835594132537348),(61,118211393142937),(68,42373990433536983689914959771089567876),(77,125908846616709),(78,8523427207329391165621),(86,8523391170284894077097),(87,8781650092566125265031),(88,8301967182757513871510),(89,70428452397238180937900188),(96,7637744768020833730696),(99,628946084324630586615332479116),(102,1033125767164584837124),(103,129660319644891343849947155),(105,1153045214095081617),(108,591805464999376629422463008949),(110,628949710807036107516104032429),(111,100067639189659),(112,5111761500255745754676364471107681),(113,8412530502476195242009),(122,8523156939666581282841),(123,732876220805404279144148254726),(126,77077212170040840950014097),(130,1040456322922414281),(132,10268876852),(146,8523413693780588830886),(148,100615582834820),(150,127008224501964),(153,15385147569556372815908),(157,4868342870219225897408740977287193),(167,110513200767121),(170,10330856742414945779720),(175,8523427186436119789720),(176,77379554481079565893968025),(177,7932946729590055813172),(179,68916151244425195292885124),(186,155039394127890),(188,8191210155471317213326),(189,631421964071223011381980954781),(190,631415919036265033522105000068),(193,114852565098897933273899035),(195,17114734823),(197,1032472520945181810018459394054),(200,703187724824897537175839735820),(202,7674732831760427630725),(207,1035950524204638342),(209,5172564151134810630853120736002193),(211,1031425481885761669),(212,15975335260535250034708),(213,62568405198181712555810952),(215,828761847507353745),(216,574474002107178370283156504673),(218,8228238735114278961292),(220,29319919527921814218211350),(242,123707407442073),(244,14698127508),(245,8744788131264694026421),(251,13134536697924534214661),(255,6247229764068414440926157362896902),(256,732948758531360015135107252228),(259,70126147164342885991891080),(262,127008962322565),(263,828761848849604741),(265,93694038664121072536961028),(278,31132533327436932286980103),(279,17531416839961858464342022),(280,767611684168060962188527058950),(281,16979828883),(283,8523427207327914598581),(285,89464237222577360865640473),(288,8523427207879213932722),(290,47152719087885961503612953),(295,38388006967746293205286953),(305,8412661166796424061076),(314,567488191557648428),(323,11363685274753373192237),(326,12819341489),(328,11419119017142999000522265410296683924603204075524),(333,70126147164347284642439316),(338,314470623701919972427928248345),(341,1657386790648406055),(342,1720444885033271343),(343,15570739353),(344,7564070381717485133959),(345,4706090994732311239536539808825369),(355,1387177408666705956),(362,132503634845841),(367,131953274978448),(368,140204712763580),(374,120960105128084),(376,636378258032270016914033909932),(390,13154820243),(394,631424986754742959874925396121),(404,124825649622825273462874167),(405,309521886043794948979329105940),(410,9224389965832101765303),(411,309503447969474753250602401796),(412,14765301893),(415,30528992813382848521510932),(429,569514685130579030131716055190),(430,13490266265),(433,7748194943147316844747545991684150),(434,38387896273771049448300582),(435,16175136864),(437,623988277361513036796581281932),(438,8560320698772861632646),(440,981889732597473426),(442,140200014946457),(444,1044961022799741061),(453,2250764014361342476316),(456,9445872508950931685533),(458,9408965491310852481181),(462,85770296074293),(463,138551150149788),(464,9408969982263881269300),(465,38388006967749042118574128),(470,567488191758975020),(472,140200551833772),(473,17114325164),(477,9408839372927153684625),(478,76774980719648480066453646),(482,3320765255824928448516),(499,13208332681418627137543),(502,886463599641378489965073776712),(503,14508622639543973983731729),(510,15385251158945677746236),(511,122060220784775),(519,115154243088435036375621705),(520,11363649242107861958661),(522,99143871148963304418385990),(523,8376949636931804880066891426742276),(527,51509349549918677013035279974718914564),(534,59152836562759460663617828604940337198),(538,224306412503116),(545,4575211414528773963804),(546,114860939934234693262360653),(558,631419546256504281422716182676),(559,1148557005549920437),(560,72845898136035275568423069),(562,10367642179909597126688),(563,13577312605488510918735),(564,1612345298024800335),(565,68623342616573736732573137989661982745),(566,564563529583925776382690467982),(567,15237582624165011775561),(568,108211847827261846859669536),(569,968384434159108228),(570,129661352860747545828704270),(580,323987365606397506470205877273687617577094),(595,140753663434912),(598,8560329705973928763527),(608,1153060607929073883),(618,130869946607429905199472669),(634,1540298698364862486),(637,137454121574547),(638,108312969494662),(643,108207052178234428816678950),(646,8412152194057900466201),(647,1270067325613342747),(648,12415467544),(649,15495837029652341907482),(651,1540284404982276118),(654,38388006895683748143276049),(658,14020088513050473570349),(659,986376289861664908),(669,4575211414528572620828),(671,1261090910469521416),(677,16980385945),(678,8302034745000006516893),(683,9445872513899338244253),(704,14698602649),(718,58488323967010291819256399225711591456),(721,9445881510652964102334),(724,8560329705973458960519),(733,77380144799411770892746909),(738,222108194734179),(742,140204712902876),(746,13134644792563807584292),(747,9445872504553489572028),(748,945851176566060885467527635054),(749,1049454175321366676),(754,828762948898177174),(758,6936898554770341732061924385153049),(759,13208868674098198011987),(761,31133049903827740552118294),(764,1139536064413237416),(767,70126220924322324225007773),(774,1085494519158710445),(777,1153045214564819145),(779,1085494518957596873),(785,1085493419445690537),(801,33853944789819433645621292),(802,37480722248671019093557292),(805,70125261608030209618100369),(807,77380587593335930254500013),(811,8781695141206178209927),(814,1071983720075436230),(821,38552297428855556929846961102140284981),(825,636373422033816628871237386295),(828,29319845686869884097708052),(832,9445881516150320775343),(837,139103322202327),(838,77380661434356521609183406),(842,12987503185538090344480),(843,1153061709319733421),(847,275402813497906935761110179314103539669308204326010926),(850,38388006895683748143300637),(852,8117414157133615865990),(854,84935894291996163789791342),(855,1013423726082072711),(858,16175079577),(859,240188780329932549276225929233),(861,15570509864),(862,77380587593332631719485585),(869,1909593318791725106),(888,37783433305411991298613273),(889,59153221983015825651654621518828519460),(894,828761848245551251),(895,1137470049639006814746917583713792449673633801),(906,8302034753246343700625),(910,1013430876330598560),(913,1153060607928901789),(915,15385147562956551528489),(918,810733705035423879),(919,628946386297930151885490462885),(920,118211326083222),(924,1148518522240155783),(931,8523409193480436203668),(932,9408979020254294057170),(938,1139543212715417788),(941,213856219611140),(942,3481897),(943,216055242866692),(944,12282208403),(945,10330415389651463372805),(946,124824616366432827151122451),(947,222652312633348),(948,224851335888900),(950,1059714759403681237967749455892),(951,12416393268),(952,15237433991081509568534),(953,3514653),(954,139102650605702),(955,3547445),(956,29319919505397767626555414),(957,1153061709118447799),(958,12987070831177568067609),(959,213858904293420),(960,216057927548972),(961,213861052039244),(962,1612345298024652847),(963,14967038078),(964,140753663238328),(967,10920927384338228887560),(969,3514649),(970,3547417),(972,3318043),(973,1139537713747869853),(974,15570509876),(978,76473081297118850762317849),(979,13577312605487772540976),(981,15503909071),(983,8191286718314249896081),(986,3023145),(987,250085952787394322802864758806),(989,3547433),(990,216060075294796),(991,126035128867287808038314025),(992,15570755765),(993,222657145061452),(994,222105241501740),(995,224854020571180),(996,4132331908230449299472),(999,15385147558008749203476),(1000,15385147569556373078084),(1003,14056905428455328612372),(1004,2548009),(1006,3137847),(1009,3547447),(1010,123709488013469),(1012,118211594494087),(1013,10330613570575056158737),(1014,8412278309691410784297),(1015,3252549),(1017,4259929638372566421661695962256994535285030984),(1018,24483404489123118176370692),(1020,314470925933356879279032705049),(1021,3318087),(1022,15100813328),(1025,532377689077271964643064283161),(1026,3481929),(1027,3514697),(1029,4685981958111276752969),(1030,126035128804232467466305562),(1031,217709342736460),(1032,1878068121400131634),(1033,1896082519909613618),(1034,10367462027677024051225),(1035,1544801748974714930),(1036,4422080338314117699579800034803847),(1037,2924887),(1039,3449175),(1041,3514711),(1043,1032519373351505834276999733268),(1047,874016801191287242530482233353),(1048,237713202851774116047855476780),(1055,3514721),(1056,8560194582587783577734),(1058,762589200042650530362150666244),(1060,3416421),(1061,3449189),(1062,3481957),(1065,255046176679795866753950859272),(1067,3449191),(1068,3481959),(1071,279805582297442758076450619465),(1072,33853944789827131569438764),(1075,762589200042650528713487319046),(1076,63140865403075486146672815893079564334),(1079,4169450589554852831249),(1080,3481969),(1081,828750302635278469),(1084,1860053722890649650),(1085,1085493419378811016),(1087,17531453724441157293981700),(1088,4612194980714644938793),(1090,140202833862860),(1091,42207877481547381159018757182532493448),(1092,77380587633869427754893516),(1093,1139542662422372509),(1095,15570755737),(1096,9445872508401713160340),(1099,26296424243129542303227924),(1101,13171547294508356788286),(1102,9408668240540568223894),(1108,89469365989441437534855206),(1111,900799093062967305),(1117,7139687984254185742843306739548164),(1121,636374026533646934935287963783),(1128,30528586917451534510006291),(1138,6789122479188201226372),(1139,71946229990064425484256049839284043780),(1144,567044244516922971351129858073),(1146,1085494519158907081),(1147,15570641049),(1149,129757876101321),(1150,980554901272057160655507292189),(1151,123709756670112),(1152,574474002033265277804783894664),(1153,11437553313092724973609),(1154,240188478467435059386320781341),(1172,77380587588826834209931424),(1190,12618036868861838114889),(1191,12618036870511105556559),(1192,14020088513050473963612),(1193,2892057),(1194,240188780772654411993527296020),(1195,828762948898250902),(1196,1720444885033271358),(1197,7748194939520539385906407246585900),(1198,110511187443849),(1199,34156213174253781957345348),(1200,28412966809682178847457300),(1201,28412966809682178847457288),(1202,1148536116574019782),(1203,3383639),(1204,215426352508498191853126098952),(1205,1481735960290443286),(1206,8052884153005523859052699559600149),(1207,3383607),(1208,77380661335267432793235622),(1209,18740379584583234373206036),(1210,3416445),(1211,3121505),(1212,37783433354953239219109968),(1213,37782916796576830470152224),(1214,37783433323428041827393568),(1215,38387896273771052065546287),(1216,1071984270166614182),(1217,14093884498193834369086),(1218,119998505593084561550655492),(1219,1153061708313116883),(1220,905324690909896839),(1221,12618036865012607426579),(1223,232759024547822918320613670929),(1227,1540282755446104086),(1228,86321663099012),(1229,120960373203078),(1230,16846127252),(1231,1153060608935690388),(1232,695760387853662343557095505942),(1233,71939646596776408078729384),(1234,140202162667673),(1235,3383679),(1236,3137917),(1237,10268893316),(1238,1013428127551529110),(1239,115462211084421),(1240,115462211281029),(1241,3121521),(1242,37783433377478385121067088),(1243,11363757328498918924313),(1244,140753059111093),(1245,12416393256),(1246,140204713017564),(1247,15570739369),(1248,17249050720),(1249,17247993952),(1250,1612349146651205702),(1251,7342659925882862485639),(1252,17249067132),(1253,17248010364),(1254,140204712886460),(1256,3137889),(1257,1724931989905735712),(1258,17114833128),(1259,3121461),(1260,17114521750),(1261,31133049917346786107006998),(1262,626470203840308022588076359832),(1263,1148519072331514006),(1264,1148519072331612310),(1265,15637184552),(1266,8707894651363880632489),(1267,89464237222577361268318233),(1268,3579082731498989207584),(1269,15827743316089871400992),(1270,123709488251030),(1271,115465033918161135642271766),(1272,14765711508),(1273,24181209932196912868540424),(1274,123709152665801),(1275,13577312605488510771273),(1276,122060220735645),(1277,309521886228302928163606331430),(1278,86321931657268),(1279,123708817088660),(1280,886396201694690895436865437737),(1281,77380587588826834209931417),(1282,17248952444),(1283,14094469967244232998974),(1284,1724940787072729168),(1285,3023207),(1286,13490389161),(1287,1855536379099480096),(1288,3320765255823988736044),(1289,103366442524819),(1290,12147925126),(1291,107605761594955099728412677),(1292,140754468380829),(1294,139102315061396),(1295,121510666289309),(1296,14832746653),(1298,860288146155643045),(1299,3416373),(1300,29319661129369800717606937),(1302,112713432014995),(1303,140204712984760),(1304,88521223381088),(1305,1153060607592603709),(1306,123709488152729),(1307,3383655),(1308,2941285),(1309,38387564223370526038982704),(1310,1139537714418614424),(1311,255046176163273525740431646761),(1312,1153061707440586905),(1313,1724940787072499760),(1314,119860861976724),(1316,1860047126156558406),(1318,1860016886029533206),(1319,1391642524783001622),(1320,37783433305389451108917273),(1321,4868332964281059952614886513688712),(1322,3121509),(1323,1391681012522254396),(1324,37783433282875301464145940),(1325,14020097521897922011165),(1326,8855513638850856026253),(1327,1017935026519163058),(1328,113263187828870),(1329,112713432014996),(1331,14765162565),(1332,14020088513050473963580),(1333,115462546628741),(1334,10268876934),(1335,968384431072116881),(1338,8302025743298712887456),(1339,1661854653530554376),(1340,14899929238),(1341,2832521351001025697565294186248716243516326020),(1342,1148548762434330850),(1343,15569584152),(1344,2531625),(1345,9298240004069145280676),(1346,84628386433217748785111057),(1347,628941247698974383220416757902),(1348,12415582232),(1349,1044961022799585444),(1350,14161658060),(1351,8338856175002692501651),(1352,72845455256526777952116878),(1353,38388006895661207953637405),(1354,589329584920738304981307015302),(1355,122060220309636),(1357,14430011540),(1358,1044935181189054616),(1359,1044962122310688903),(1360,1153060607593316540),(1361,3449161),(1362,2892105),(1363,29319845686892427106058248),(1364,29319919473868721944264712),(1365,1153061709319880926),(1366,38387896201690914952200230),(1367,1896059428487610376),(1368,31133160660864922755940356),(1369,1153060606586691772),(1370,76171182117838041390874820),(1371,139100905971886),(1372,119860794851527),(1374,1589839394113216572),(1375,37783433305411993916112928),(1376,37783433305410893599178784),(1377,1135039062996721797),(1378,1148541614467727495),(1379,1878131345130995772),(1380,178676679950412),(1381,8412661166796424061062),(1382,100617461989524),(1383,12618144956902162448454),(1384,9335097462319832735945),(1385,1396149973036736550),(1387,38386973855493774584840214),(1388,828762948898046100),(1389,1661881595122647120),(1390,2810167),(1391,8560226109437798129797),(1392,24181209932196912868524040),(1393,15385071001762416197637),(1394,100617327853740),(1395,120959769223302),(1396,1387199404939059250),(1397,37782916796576829731733536),(1398,12987016787981905764384),(1399,9445818456959444811983),(1400,2535581005434293304408522434519065),(1401,1612349146651058246),(1404,68625127698899583332016240310006505542),(1405,28412966863738020437475350),(1406,28412966809694825110355993),(1407,9408915964911574155442),(1408,3121433),(1409,24181209932205710035435528),(1410,1148531716178313370),(1411,1144052859925233888),(1412,8892267488468502978696),(1413,8376949633909195151582347344945156),(1414,218254266122244),(1415,9408839379524223475862),(1416,34155733495824480477560849),(1417,99135717629532080812924953),(1418,1711436586065436741),(1419,7010591510958058078358),(1420,1148550411231920335),(1421,846777897297813668),(1422,1040433780048076967),(1423,12101573072442572193800),(1424,99136086609449551411879961),(1425,1711498158918287452),(1426,279803768724151306606191312921),(1427,12101573072442572193860),(1428,217707194990636),(1429,309519165702428384634585186336),(1430,1148555359906676799),(1432,103915996954781),(1434,34156213174251582665654304),(1436,34155733486834876428845064),(1437,34155733495842075683880992),(1439,2531609),(1440,309519165702432890982991708228),(1441,14093884496544566927454),(1442,1932088225506574404),(1443,8301940165559205372040),(1444,103366375415941),(1445,828761849185280148),(1446,2695449),(1447,15237402456538739040278),(1448,3137895),(1449,103366375415972),(1450,104465887043734),(1451,34156213124710336557350944),(1452,85768416796697),(1453,1720444882952634419),(1454,12101519029247312207942),(1455,6288121451134050686827150770102322),(1456,127008962560166),(1458,240188780329932554224498057238),(1459,64684246671375854973673606),(1461,7674566190327542120583),(1463,1720444884026638387),(1464,215423631761244696245591810068),(1465,250085952787434856848778534932),(1466,1607853794636169276),(1467,11437445226701668032534),(1468,1040455223410835663),(1469,14093623317),(1470,16980353230),(1471,123709756727494),(1472,118210788761747),(1473,118210789040275),(1474,14430027926),(1475,1153061707439792191),(1476,15369576632),(1478,12416639000),(1479,314474553005990655443782287404),(1480,124825391327875845084078121),(1481,34156213174254881468891184),(1483,8301967175058919096456),(1484,15503794360),(1485,53499136977563338891083814),(1486,2576175538829538314154138227048489),(1487,38388006967746293204910118),(1488,38388006967746293205008422),(1489,6789217068524942598277),(1490,34156213174254881670037540),(1491,115465624213973144219402310),(1492,14765236371),(1493,1153045213423935648),(1494,1130507972356915350),(1495,2924825),(1496,6247616059698610531864942471454761),(1497,1153045214095057056),(1498,9445818456958974943392),(1499,1153045213625295005),(1500,107598382897330015296585737),(1501,309521886043794948980335935524),(1503,15504023736),(1504,140203907670200),(1505,846777897163571353),(1506,8781474434586324025489),(1507,1022608598670675382811293573145),(1508,532377689667644336195435233305),(1509,1540347076876484630),(1510,16175112417),(1511,9445872513900143747260),(1512,855771900198109279),(1513,115461875736729),(1514,38388006967749041380261936),(1515,4685981958111478079561),(1516,12101573059248096878609),(1517,1044961019980849285),(1518,118210654806169),(1519,1013430327111630998),(1520,8560329705975069728903),(1521,17114554525),(1523,9372026932528314458153),(1524,13208364209365737611302),(1525,138551150108828),(1526,1062975419631083684),(1527,1153061709118161007),(1528,37782510923150869070585881),(1529,1612349146651205670),(1531,7748766889280406320438368174661726),(1532,1135030266232430748),(1533,108202661339699891323461673),(1534,16118715081180972728989004780991062025),(1535,8781650092566125265041),(1537,104465887043719),(1538,38387564200851427920691238),(1539,139103322128532),(1541,118209782145156),(1542,1261025489527685125),(1543,131944684003345),(1544,131951059410985),(1545,1153060608466002139),(1546,1720444885033402430),(1547,93701196901639459355156502),(1548,13490380969),(1549,1153061707238981804),(1551,16980385976),(1552,14161068164),(1553,633901773896658357116427010258),(1554,14021128846212858257453),(1556,463918594066161671),(1558,1153060608666992797),(1560,846777897163571333),(1561,15385147566807594008612),(1562,12101573072442572177416),(1563,130857387729094),(1564,31131979875570177766735876),(1565,1148557008570138805),(1566,1787959290313760772),(1567,108203546837467422882455593),(1568,1837530776884428881),(1569,13577312605488041173069),(1571,10330361346456203501573),(1572,13208364209366676987945),(1573,1148517422460141725),(1574,1022615853111144877463259627542),(1575,3023129),(1576,118209647976595),(1577,4685981949314176983048),(1578,1396149973036507155),(1579,12987079838376621506589),(1580,9445872502354197823694),(1581,10804756496),(1582,11363757328498919055401),(1583,120960373399709),(1584,139102315258013),(1586,13208332681418425950249),(1587,13208332683067693391913),(1588,7674777890300112208007),(1589,13134545706772720951337),(1590,1148536116574019785),(1591,139102315454665),(1592,120960373399685),(1593,13208440776058035019846),(1594,11437373169107428777991),(1595,62871559003799854209179781),(1598,12987016787981905797152),(1599,13134644792563942072388),(1600,14020097521898996146236),(1601,1711436584052031547),(1602,1720444884831576111),(1604,2804229396311381688324),(1605,51177326549277879107529656045695811590),(1606,1148557009375387855),(1607,1153061709319749815),(1608,17114521783),(1609,14429184023),(1610,15975128093302922223652),(1612,13208377720165357707305),(1613,1135029716073300092),(1614,1603340847884836932),(1615,1085491219885859022),(1616,120960709066900),(1617,986396082614501511),(1618,12101424440460527869977),(1619,7139717699650942798592492047482884),(1620,14020088513049668231213),(1621,15385147566807593812028),(1622,1004420926618452022),(1623,12101501009351378804744),(1624,1819487788119474205),(1625,1148544913673707727),(1626,1333088032240345093),(1628,1265537886321950728),(1629,14508622630532926236950536),(1630,14508622630536774728974344),(1631,115465402853036562720612384),(1632,1720444884026351671),(1633,9298167939327006572692),(1635,8707908163813708087502),(1636,29319919527915765965029384),(1637,15053106167432971141196),(1638,968389382095954055),(1639,1589840494832894014),(1641,1932097572630560800),(1642,31133566412661804285370376),(1643,33249260523575288627798024),(1645,124826276857168573564903465),(1647,89464311009554755215458329),(1649,13208364209366677250121),(1652,1026936177184374916),(1653,14967038156),(1654,1607802660835196936),(1656,140204713017532),(1657,38388006895682650913603616),(1658,2941239),(1659,1824027674583752780),(1660,1783495277937418316),(1662,17181843687),(1663,17114734824),(1664,13577366650332836921392),(1665,16175128801),(1667,72543814318143400102731976),(1668,1130504673687797908),(1669,14056914436754229215254),(1672,127008023134343),(1673,981902929958609095),(1676,118210990350469),(1678,118207634522244),(1679,1711436585126076507),(1680,118211594543305),(1682,70126220951332925597876358),(1683,8892375589155761168519),(1684,594281344819589377503037358216),(1685,1044949476249747589),(1686,1080995317645164735),(1687,923348437818286213),(1689,1144052860663341242),(1690,115154353777909426801123369),(1691,999917328266616967),(1692,8523427206779433541764),(1693,38387896273767753061204000),(1694,1720444885033402462),(1695,3984960646211910934569),(1696,8892267488468502978700),(1697,127008962543780),(1698,828761849185288349),(1699,16980517048),(1701,6493974569610130817159),(1702,16980517096),(1704,13134644785966536564809),(1705,140203907653857),(1706,51509674068472335329081600336944316420),(1707,14429642806),(1708,140202431144134),(1709,1076486768202145926),(1712,15101305038),(1713,1144052860663316671),(1714,12986944728737324933137),(1716,905324690909896837),(1717,38388006967749042118557776),(1718,17114603704),(1719,9335178533710866424028),(1720,7464206541237490776196839589232684),(1721,9445872513900143747292),(1723,123709488251033),(1724,255044968012293734397047472136),(1725,6789226075723727536263),(1726,38388006895661207014055961),(1727,1603411766384828484),(1728,999917328870596761),(1729,38388006895683748747452445),(1730,6789217058628868120709),(1731,7932928714642126086279),(1732,140203907678392),(1733,37780887443024900887027720),(1734,905307647540011140),(1735,8486470663288422318214),(1736,1035946125218201747),(1737,10537312390),(1738,101165338599559),(1739,13208377720165357969481),(1740,14093884491596093440062),(1741,7932928701997742358663),(1742,66796730625444760787353622),(1744,3732411555168788437774706762621020),(1745,828750302635262087),(1746,37178048044889095121666070),(1747,8560226112736668483719),(1748,68915560935102388437680260),(1749,58491711198744486430295583891032055828),(1750,1071984270166999137),(1751,1085497268072390820),(1752,129757876101316),(1754,100615448576132),(1755,12282159236),(1758,130857387728993),(1760,1842020078028251140),(1761,6936816844380297962602180143947780),(1762,33249260510085932839911446),(1763,1544791303614152742),(1764,1040449725382860996),(1765,38387896287284599861264464),(1766,14765670469),(1767,14765711556),(1768,125908847050953),(1769,12101573059248096747537),(1770,1855527031841275912),(1771,68916667739741308687400985),(1772,118210789040263),(1773,828762948696596519),(1774,1603340847884836900),(1775,4612122917624860639254),(1776,9445818456959444656288),(1778,1126026915805282482),(1779,14765670533),(1780,12987070831176628543513),(1781,7268863942938726662278),(1782,84628017354219986402648089),(1783,77380144799410672321093833),(1784,120959769223301),(1785,8818584112558756855958),(1786,9408884439714182586569),(1787,1148550411634614491),(1788,17114521753),(1790,9445881516150522241214),(1792,255046176679795871702692831273),(1793,125908175888532),(1794,10920801280799883427865),(1796,1153061708514320574),(1797,1139548160517439645),(1798,140204713058479),(1799,2924853),(1800,17181745353),(1801,118211594543254),(1802,9408979020254427988142),(1803,17114734793),(1804,139102650605716),(1805,140204712902846),(1806,17181761737),(1807,14094540948),(1809,84628017435285879810891796),(1810,140202162643094),(1811,1040449725181534344),(1813,15101255833),(1814,10367398970685036765209),(1815,1724939137335443526),(1816,17181761765),(1817,125909182554260),(1818,17114661089),(1819,100617461989529),(1820,14899929286),(1821,633901168695811224612172914893),(1822,14899929223),(1823,628946084066479763374172848263),(1824,16175136993),(1825,9335137996365948010660),(1826,118211594215559),(1827,240188780329932570168020672537),(1830,17114603677),(1832,279805582297442755326731616278),(1833,1477231810236194886),(1834,139103590686868),(1835,16175079593),(1836,7674638256168252833927),(1837,77380661420845722727334094),(1838,17181843657),(1839,1387141674270367764),(1840,139102650998985),(1841,12987016787982039588881),(1842,4612104896077780860957),(1843,8892375592454497796232),(1844,9445881516150320914622),(1845,8560329692229227577479),(1846,138003609215111),(1847,123709488177287),(1849,1855516035382657060),(1850,125908846977172),(1851,9445881507354093740240),(1852,7932955736241568268423),(1854,125907571474579),(1855,1040457421494231173),(1857,123709488226505),(1858,127008694264015),(1859,4501446954581060010003),(1860,139103590686908),(1861,140754468610253),(1862,31133566345106709893292054),(1864,1153061707440586897),(1865,77077507502626044510847176),(1867,17181352089),(1869,38387453493361538668937248),(1870,16980517065),(1871,120960708747417),(1872,72845344589573134576918664),(1873,125908041670854),(1874,1085493418707771593),(1875,69521425950599287018160262),(1876,120960708944025),(1877,125908847091913),(1878,824256599484973119),(1879,1013428127752880263),(1880,1139543212245459092),(1881,70126147096801536703266948),(1882,125907571515539),(1883,1148518522240155798),(1884,17114833080),(1885,139104396050616),(1886,106390084321065883868069917),(1887,1013411083510292628),(1888,887310291930628229),(1889,8597223171579614494872),(1890,125907571761305),(1892,936859236700397701),(1893,833265992460468247),(1894,14429642884),(1895,1144046262788145329),(1896,38386715538020300621275180),(1898,59243416400319521383055493),(1899,8781650092015966797969),(1900,100617461989533),(1902,1148541613527793821),(1903,123709689569481),(1904,9445881522748464226476),(1907,1035942826683719814),(1908,14020088513049064284205),(1909,15385147558008279416877),(1910,140754602909886),(1911,107599010140683813456879657),(1912,31133566520765789206003734),(1913,1337629569381580838),(1914,17181368501),(1915,4612194980714175078429),(1916,10330613552982870097937),(1917,950360688592978068),(1918,125908511432852),(1919,2250741493063529701382),(1921,15369437353),(1922,14094316844858177626215),(1923,14093884498193632993367),(1925,29319919442341872734969864),(1926,10330415388002196004872),(1927,4848070369274782622717381442863238),(1928,69823804974946434319433862),(1930,8744801638765309755528),(1931,76171182117838041390915780),(1934,139103321907353),(1935,16980443361),(1938,2941237),(1939,1153045214430617760),(1941,13245334269153927553118),(1942,8855477612803689660582),(1943,693269394247027544480156811270),(1944,1540282755445891091),(1945,12618036865013211799574),(1946,13134590742770001485897),(1947,140202833535157),(1948,1396163716931960851),(1949,3854113441943198152676959230550089),(1951,9482775003198496850098),(1953,9335183030162929844424),(1954,140204713033950),(1955,99143871148959455724503044),(1956,314473646385412920766806753312),(1957,122060220211335),(1959,14093884491596093415511),(1960,38386900045993434027507756),(1961,123709689569425),(1962,124809335308436),(1963,1585320401457225760),(1964,15369429161),(1966,30829305680793252013326340),(1967,140752589643936),(1968,59485244978705468047328414006407184428),(1970,10920981420936486133777),(1971,4686022490505305563183),(1972,11363649242107862130708),(1973,1153060608667254963),(1974,3542193746400837730332),(1975,103915929854108),(1976,1031427681043259561),(1977,1040457422433755271),(1978,1783478785128718412),(1979,1031424932129742981),(1980,120959769190533),(1981,990906280721301637),(1982,11437373172956055117849),(1983,963883583378350217),(1984,10920927384338698674184),(1985,1071984270166999175),(1986,11437445230550093045801),(1987,1035949974515990728),(1988,37783101318059662709833774),(1989,76775645027646455489872070),(1990,89767428043307229095829545),(1991,38387195256937462955900969),(1992,12101528030949210136644),(1994,15237433991081509568537),(1995,103367843486942513972305945),(1996,562167573940008090335714594792476649291848),(1998,15385134050510213914643),(1999,11474446833129337110566),(2001,1013431975908999325),(2002,139103322169477),(2005,124826276812127629019258942),(2006,31131795439656287464644612),(2009,34156250045217882449068076),(2010,17181368473),(2011,33249260523574189116170278),(2012,37783101291044110716018729),(2014,9298240002967956168852),(2015,123709152592029),(2016,139100570427549),(2017,1026941675414061256),(2018,108211479504872670568833097),(2019,38388006954235494054682697),(2020,12987079838376689066064),(2021,106390158108042179981795401),(2022,34156176249234388490338350),(2023,10367565622014466637846),(2024,126457260597391),(2025,17531453733450004876681220),(2026,1711436585126035507),(2027,14093884496543895789647),(2028,12618144960200965808201),(2029,7261357683376656163557300047781892),(2030,12101424440460393652249),(2031,1026935627428962436),(2032,13577312604388260651025),(2033,1711436585126060123),(2034,123323420671532149682921504),(2035,1711436585125765173),(2037,15101255863),(2038,14093884498193834369118),(2040,30829748429675369062522886),(2041,314470019017617731374681423894),(2042,1612356293946564646),(2043,114859316620751259287593005),(2044,1787976884513071108),(2045,12987016787982040137801),(2046,999908529421893767),(2047,1387141674538803220),(2049,123625283051928447866822660),(2050,1012738319093439253095324467204),(2052,10920981420936351916049),(2053,11363433064927097757716),(2054,1022608598670229528097451335705),(2057,13208364209364596613161),(2058,1010274529158620955365293539404),(2059,1783487578738401321),(2060,9335183037310225391812),(2063,15237573608719084118071),(2069,8191178622027588354190),(2070,15503630505),(2071,15385147558008749203492),(2072,1878099459092267090),(2073,12617964804669790674951),(2074,76171182104325591764861097),(2075,6494042131851214160008),(2077,12819292332),(2079,17114587340),(2080,8892375591354986168456),(2082,13577312601638340788271),(2083,1153060609606402205),(2084,13577375657532561162287),(2085,9408771817283475685518),(2086,15100813340),(2087,123622995624112820179902484),(2088,14899929235),(2089,1724939137335214118),(2090,12655038453846748413990),(2092,3800421130838347137049),(2095,125908712800453),(2096,1967628966458616865710637108477956),(2097,15975344272682642743337),(2098,1715938534814793778),(2099,115465993148859566883962927),(2100,34155954870289456265691158),(2101,140204511453359),(2102,139104328884372),(2104,1085493418036633764),(2105,72846340961487380228178089),(2106,70126184003803232857030790),(2107,1747451636101980164),(2108,108203546837467422882717769),(2109,3209972179399069605907),(2110,7342632904285098229892),(2111,17114734821),(2112,314470925933311839435676106760),(2114,13154803860),(2116,12987016787981905371153),(2117,824256600089084054),(2118,1153054010859167904),(2119,24181209932196912868540433),(2120,140200014921881),(2121,1153061706769506511),(2123,13245334264205454065726),(2124,13577312605487772336145),(2125,1085494517682479270),(2127,37783101291044111051563044),(2129,28412966742131483441569812),(2130,10330568516987066195975),(2131,2576175537922622588514282166984740),(2132,1932095923027591238),(2134,1391626030229389320),(2135,1022594089789506730268404990039),(2136,77380587588826834210005192),(2137,1049438775446929462),(2138,1153061709319626942),(2139,14765744324),(2141,16980516916),(2142,16980336836),(2143,623994323909329235073845215428),(2144,8560320698774204096645),(2145,70126220951332925597876375),(2146,15237582624166085640230),(2147,76775645027646455489609894),(2148,18135842811238431282331656),(2149,123708816654469),(2150,11363433067675876753413),(2151,7637857358011517993096),(2153,37783433282871452972195881),(2155,93997782959210404992327709),(2156,140203236565199),(2157,18135916674775919785852948),(2158,1153045214430617801),(2159,828762947488784520),(2160,100616052613256),(2161,232759023736076107084845989908),(2162,314470925933343354736255344681),(2163,69217718359799633061617718),(2164,124826203002631686776643639),(2165,950363987329343654),(2166,115462211051653),(2167,9445746396615687774361),(2168,860291444757594268),(2169,109958746873937),(2170,1769943792292634630),(2171,1017935026518900883),(2172,886403455692533120557702897705),(2173,16980517095),(2174,9335097446374094913608),(2175,4132331908230315040784),(2176,3468379716618840866835),(2177,77380587588826833874542796),(2179,628928550730809070446285496345),(2180,631425892784452860511542124566),(2182,1130507972356915223),(2183,70427677525886399354937492),(2184,1607818055877165076),(2185,77380587570808035237699741),(2186,26296350433634148407255060),(2187,1139543212782469326),(2188,1711436584522055740),(2189,3800421130838347161625),(2190,3800421132487614603289),(2191,1040455772629491847),(2192,9445746397716005118153),(2193,6641530511650326749316),(2194,8560329705974398599375),(2195,6287861441105705293721939002884118),(2196,14508622630536774728990728),(2197,17181122614),(2198,12618036865012607639574),(2200,14093884498192760496175),(2201,8486204919017993150497),(2202,12987016787980898795549),(2203,12986944719391476154397),(2205,12987070831176427577376),(2206,77380587507722451853688860),(2207,108211847827263496127111200),(2208,139101711081625),(2209,8560226109437798326405),(2210,1044949476249747465),(2211,1080967826297438376),(2214,13208377720165559361615),(2216,93695551441256352915464217),(2217,70126147051756743531069572),(2218,119860794826897),(2219,123323420617480157859676189),(2220,983009019209883096316450643986),(2221,15052980062794308763721),(2222,7221384604042746940835614601428996),(2223,1842001386330562566),(2224,8449545648294411444359),(2225,13208364209366274596947),(2226,1031445274437165220),(2228,1085493419445952708),(2229,1044949476249731207),(2230,8781663603365007376519),(2232,132505782591689),(2233,12618036868861837647879),(2234,70125372288514444963946661),(2237,8855473093254566387799),(2239,31133049917338539434254358),(2241,31133566403653505653219348),(2242,3579060206902842753046),(2244,14430118095),(2245,131406069620886),(2247,11363757328497979400217),(2248,2535452245765937192140834678652932),(2249,14020088508101261893661),(2250,15101296855),(2251,123709756727446),(2252,1085491220154384591),(2253,1031446924644434117),(2254,8560226109435851899015),(2255,77682376308364121004867720),(2258,16980517093),(2259,14765432979),(2260,17181122612),(2264,940928126220081600452744232982),(2265,17181515945),(2266,9445881515601102094555),(2269,13577312604387119833129),(2270,846789373845033079410140831769),(2271,38388006895679900456771609),(2272,8338914727846705537171),(2273,1711436584253612092),(2274,1013428127551529107),(2275,1787969185918369801),(2277,14020097521898996146268),(2278,1035951624051941576),(2279,140202833682577),(2280,12987079838376689000521),(2281,968375087236694163),(2282,1616854396015837264),(2283,15503908999),(2284,596756318056275521535634677900),(2285,14899970263),(2286,27203708975718360653381641),(2288,8523427196881815806089),(2289,70125372288515544475574439),(2290,16175079625),(2291,77380661308245835431665824),(2292,1153045214564819104),(2294,123709890969806),(2296,38387896287281848330412073),(2297,8560226112736668975239),(2299,7674777888098673107077),(2300,140204511600823),(2301,123708548292741),(2303,557140121105158536195325821085),(2304,125909182669001),(2305,7748727257969004527485739950465046),(2307,33249260523575288963399721),(2309,15089675365617135403014),(2310,905324692319314053),(2311,1026942775261200516),(2312,118210654445701),(2313,574473397017020715468198314121),(2315,100615851286676),(2316,29319919505397218072068104),(2317,12986944728737727979552),(2318,13577366650331427348521),(2321,100615448477828),(2322,855785096552194183),(2323,283758665985802284),(2325,81923415285894),(2326,623994323872435721635712270468),(2327,8191250689517230866567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14402384030165 0x24602184e9021e 0x249c49888151c45 0x43c04881b111da) (w 0x27402184e901ca 0xdc02a84c5099e 0x100c20083dd205a 0x388a021c051008e)) (q (w 0x23b449389311c5a 0x6c430a813a8123 0x40b401b80550122 0x144023840307ba) (w 0x43c07284e1077e 0x1812048c04309c6 0x2442e3860f01b2 0x144023804f0086))) (q (q (w 0x138c18c8a828087 0x417c79684cf04ee 0x171c1b68401009e 0x2efc11b8d03234e) (w 0x2a0a023c60f1e3e 0x138c18c831101ba 0xb2c8944051977e 0x23a449088ad115e)) (q (w 0x76c40c8919023e 0xa6c16d8a8303da 0x72402886d709ba 0x10ec88f847b0b6e) (w 0x11c7c58c371c7e 0x2f8454f8f1f1c6a 0xdb45df823707aa 0xdc02a85c70c1e)))) (q (q (q (w 0x10c681902d234e 0x245c4578968808f 0x3b3c062891911d2 0xf74024804f0c0a) (w 0x15436d8a9f1f16 0x113422c8bb7006e 0x1b4c1df83db086e 0x1f9467484e9098a)) (q (w 0x40b40238d03021e 0x22b2028c0050086 0x24608f8917131e 0x7242ad81e11232) (w 0x1542da85bf23ae 0x23e401f8043006e 0x2ce7bf8656813b 0x46542bd8b6b1d9e))) (q (q (w 0x396404840d985be 0xdc02a91951232 0x2ca048c55b01b2 0x46542bd8b6b018e) (w 0x235404881cb115a 0x1ff2048c5ab006e 0x245c490863510de 0x2442db88e9123a)) (q (w 0x11c681809d0db6 0xdc0a48a3d1246 0xfc0288043205a 0x1164757409191f2) (w 0x138204ec4cd1b9e 0x15ec21e86d308b2 0x16dc47f86db1c7e 0xf7445681e10b7e))))) (q (q (q (q (w 0x18d448c896910de 0x247448b892100d2 0x11c681805511d2 0xdc0a48a3d1246) (w 0x244021809d205a 0x256a048c8f9007e 0xe24297920f0ab6 0x388c64091cb1232)) (q (w 0x21343ca89a7112a 0x18d42e78851108e 0x247448b892111aa 0xf6c072843f11d2) (w 0x131436284e109c6 0x11c68180550122 0xdc0a48a3d1246 0x144928043205a))) (q (q (w 0x24647c803f00a2 0x159c1c48ed10425 0x25bc4b3915d1902 0x1e2c629884912ea) (w 0xf0408f8e230f1a 0x235448c80690786 0x23a448e89171242 0x373c27480e5013b)) (q (w 0x340c02a8091077e 0x28f44918925008e 0x10c81680370292 0x24647c803f00a2) (w 0x2747118b4d1fb9 0x39447489171232 0x122c7ef8dcf09d2 0x15400280510122)))) (q (q (q (w 0x28f449180471a06 0x10c81680370292 0x14649288f9007e 0x91c2dc81db17d5) (w 0x11ec301860b0db6 0x40b4192847708f2 0x47da048c05511f2 0x18d443788ad03c2)) (q (w 0x23a448e89171242 0xc841df843d0122 0x1b4c26784e92196 0x31c408883390dae) (w 0x340c8d380510016 0x52451e8923008e 0xfc021902d006e 0x32cc7e1405191f2))) (q (q (w 0x2460238043086e 0xb7c059c29f1835 0x1a1425a845308a2 0x261c21e8319062e) (w 0x3f7c27090b709d2 0x1d34023902d0b6a 0x15f40218d030122 0x432c21e40c78086)) (q (w 0x31c6388111099e 0xfc02180510122 0xce477d405191f2 0x388a048cc710222) (w 0x245c4908c811602 0x31e4748919123a 0x2747118baf0ba9 0x246448e89171242)))))) (q (q (q (q (q (w 0xc6c0f688e9013b 0x1b5c26680c706f6 0x32ac3c68e22818f 0x247448b89210c6a) (w 0x14bc89340d99232 0x1e343c587d112de 0x23540348e2318a6 0x47c48e89171242)) (q (w 0x2464142831b05c6 0x2740f680d906f6 0x43c0638d11077e 0x248c492816701ca) (w 0x40b46818c1f1ada 0xf6c21f8055006e 0x43c06384e111d2 0x244005816701ca))) (q (q (w 0x307c6b68923124a 0x10c681804700a2 0x40b401b8055234e 0x443a021c03f11f2) (w 0x22a2023c4d909be 0x260410f832f0fb2 0x11b436d832105c6 0x52402a8deb09fa)) (q (w 0x5fc0584051806e 0x268c302827b056a 0x1b5c3698c310db6 0xc94241805109ca) (w 0x1c005843d205a 0x15401b811f1a06 0x30c436d860280a3 0x1d1a04ec6d70da6)))) (q (q (q (w 0x430c33940b1899a 0x36a488f86db1346 0xc9436b86d309b6 0x10f4200800500aa) (w 0x388a063c53d0a8a 0x10448b80250d5a 0x16b433184870ce6 0x14f42a2843d0b62)) (q (w 0x31c67480af01ca 0x10f471e84011232 0x16b42a2853d000a 0x151c49188e90b4a) (w 0x340c02a8037205a 0x22b431a886e804b 0x31e48e89171242 0x2ac36d9147221d))) (q (q (w 0x15419284830912 0x31c0658195205a 0x13941df80230052 0x2ae003800b0222) (w 0x2743058beb048d 0x2763698055064a 0x120c0288beb0779 0x51c33980ab013a)) (q (w 0x44421e80b11232 0x1c47480250016 0xdc0a48055064a 0x151429e8d03205a) (w 0x16942d885ad0a92 0x962a389230e9a 0x268c6f2827b1a65 0xc940058f0f05e6))))) (q (q (q (q (w 0x14630785c700aa 0x3e0c20090c31be5 0x136482f8b7900a2 0x171c3078ac3156a) (w 0xc943a685b1004a 0x14f4681902d00aa 0x56a012c5470a8a 0x47c03491cb1602)) (q (w 0x23a448e89171242 0x16f449281c91232 0x154242847b0d06 0x1467188923006e) (w 0x22b431a8c0f17a9 0x12a404ec91d1242 0xa3c05040ab8916 0x45b2050c0c90186))) (q (q (w 0x248c49288e90156 0x2c620080511c62 0x25c423e804b037d 0x168c05783710b5e) (w 0x14420080b1110a 0x31c474404b8a52 0xa4190828d172e 0x176c36883bf0046)) (q (w 0x32cc2d1873b09ca 0x40b402886dd1246 0x38c4003800b0222 0x127404e40519a06) (w 0x78448b8921115a 0x249447480ab0b7a 0x248c681902d00a2 0x14a4025857b1c62)))) (q (q (q (w 0x151429e8d03205a 0x38c400385470a92 0x14f421e8e85004a 0x375c49840258a8a) (w 0x4442c38a968097 0x1c64025843d221e 0x1d6401c85410aa2 0x40b401b80250e4a)) (q (w 0x1b8c30a86e1177e 0x38c27580e080a3 0x27601b81491236 0x1b8c30a8bbf205a) (w 0xfc02180251d72 0x23e481688e911f2 0xe4266804a8157 0x2ac492875900a2))) (q (q (w 0x10c012902d006e 0x18543708bbf007e 0x23a2028c8f90dc6 0x4b4025409d813a) (w 0x27401c85410aa2 0xe68168037004a 0x379204ec0251235 0x36c42f084d9061e)) (q (w 0x183c2e387130e2e 0x133c22d8cc68157 0x84418782f115fe 0x2c9449040af8b8e) (w 0x2bc6a183bf122e 0x2d646de860f0a52 0x1d645fc809d006e 0xe471880ab004a))))))) (q (q (q (q (q (q (w 0x90201cd02d11d2 0x36bc663827d061e 0x171c30a867d0d4e 0x36f448d409d8c1a) (w 0x23a2055cbf9013a 0x246c5ac82b301c6 0x33f43a589250156 0x14401c861521f6)) (q (w 0xfc02180250a52 0x15447c902d006e 0x1462ad8e388073 0x139425580a908d9) (w 0x7240e886d3115a 0x38c33d82b31b5a 0x40b401b88e9087a 0x1d2c492861500aa))) (q (q (w 0x94294891b19fa 0x13446998de48157 0x268c005827b05e6 0x23c421e867b1f06) (w 0xdc02a832511da 0x272057c5c70c2a 0x2ac0578dbd0cf6 0x185467e874b0dc6)) (q (w 0x417a04ec025205a 0x38c455a875921b2 0xc82055c5c70c1e 0x33a4272802f072a) (w 0x1a0c53e86cd0da6 0x43c36e875908ba 0x11c6848394815f 0x2bc36d8167005e)))) (q (q (q (w 0x1d6481680ab087a 0x43c2a18553013a 0x3512023c0250aaa 0x139436786d720d6) (w 0x2bc36d8759008e 0x154c04e80ab087a 0x942aa810f0a86 0x6640ce8b04808f)) (q (w 0x1b3c36885db0642 0x2ac21e80af20d6 0x150c2a9810f013a 0xc82058c0250aaa) (w 0x1cec4c386d10bb6 0x2bc0588b310b16 0x2ac21e80470d06 0x150c2a9810f013a))) (q (q (w 0x472a023c0250aaa 0x248c48e8fcb12ee 0x12c48d89171242 0x11c49287ab006e) (w 0x154c04e80ab087a 0xe42aa810f0a86 0x40b40218529004a 0x1b2a012c03f11f2)) (q (w 0x3d4201cc5cf109a 0x39948e5403f8a6e 0x3812021c6e914d2 0x46ea023c2c903e2) (w 0x25e2023c0470f6a 0x12e2ae852b0dd6 0x15841ef896b195d 0x2ae08788f8813b))))) (q (q (q (q (w 0x2be2ae852d0371 0x330413e86851249 0x2c6331805506c2 0x10f2063cccf0b35) (w 0x1d14170871f0a2a 0x2cfc20840d98dea 0x376078805f0ec6 0x25bc7b4814b065d)) (q (w 0x1e3c3d987b1144e 0x3da2070c06905ca 0x3b0c37040e3a15a 0x52402a83250dba) (w 0x43e01282fd006e 0x1e9448c84cd0f35 0xdc0a4802505fa 0x4ee5ac8036825b))) (q (q (w 0x2e0448b83dd1675 0x33ac1df800b18de 0x476c6e78de70ab6 0x34443d58b7d13e2) (w 0x4ec48c84cd1242 0xdc0a482fd0f4a 0x4b6096802521f6 0x1c0c09689c3021d)) (q (w 0x4b685e843c821f 0x87c7f882a1218d 0xf3c81a413b8bd2 0xc941af85c7021e) (w 0x2efc01282fd00aa 0x36c20b3c0370292 0x47840b383cb1e2a 0x52402a832506be)))) (q (q (q (w 0x186401282fd006e 0x467c6d84167977e 0xd7c8f08e310c32 0x9417e8055064a) (w 0x5fe5df80370292 0x65621086ab186d 0x41cc0ccc2f9151d 0x5fc0ca84ad0016)) (q (w 0x185c1af8e7f0c46 0x2efc718816711ea 0xbf40a483250b8e 0x186401b8055004a) (w 0x24645ac82b282cf 0x138c294817f9236 0x249401b805503d2 0x158c4b04195830e))) (q (q (w 0x67648c8b59023e 0x65407280ff1236 0xdc02a83dd07ee 0x61c49284d70c32) (w 0x9843558430832b 0xd7c0ca865d0c0e 0xdc0a48055064a 0x1b8c70e802505fa)) (q (w 0x2ec0df41958c32 0x7a41cf829f017a 0x34a406f80d501b6 0x97c58e8f3f0862) (w 0x3494399825d04c2 0xc9432e86071f16 0x43c02a802505fa 0x2470e86190dc6)))))) (q (q (q (q (q (w 0x246a05dc19509ae 0x1c9405ec91901ea 0x524192835f0eb2 0xdc02a802505fa) (w 0x7a206dc6e3021e 0xfdc06d41a181fe 0x43c0ca865b0176 0x66470e861902ce)) (q (w 0x297c6f340bb887a 0x2fc0e04167899e 0x1aac30084c304d6 0x2fc6d6891a817f) (w 0xbec1b785150056 0x133c27084e501be 0x10f41e881670866 0xfec0a3800b010a))) (q (q (w 0xd7c05d8e1d07ee 0x9417e8055064a 0xdc0a486190dc6 0x8f41308840817f) (w 0x2ec1af80bf0c0e 0xdc0a48055064a 0x1864371802505fa 0x185c6fa87588177)) (q (w 0x18640878e1d0176 0xd7c46187588177 0x2f41af40bf87f6 0x52419280bf0e4a) (w 0xdc02a802505fa 0x387430c86e3021e 0xda05fc0bb020a 0xb427140bd817a)))) (q (q (q (w 0xc9405e835e805b 0xbf401b814900aa 0x150c0bf40df804a 0x59e01b80550a52) (w 0x15448d82451231 0x2c0d08025006e 0x1b8c06f81671bce 0x1b4c30c843d017e)) (q (w 0x246205fc0bb020a 0x186406d40df81ea 0x1a4c05d81051c3a 0x426c25191e28177) (w 0xc941af892107e6 0xbf401b814900aa 0x2fc30c86e3004a 0x2ee08789230176))) (q (q (w 0x372205fc10f1245 0x36e1e48dcf089e 0x41609282611c4d 0x3540ce8f3f1249) (w 0x134470f80e501fe 0x214303800b07ba 0x387401b805504c2 0x4141e485a91b5a)) (q (w 0x35630c80bb1732 0x12bc3ac872501bd 0x4141e480d50866 0x2ec30c810f006e) (w 0x2f206ace1d1732 0x2b42a983dd033a 0x36c70f84e101ca 0x2ec01b80550792))))) (q (q (q (q (w 0x2a7448d80d50da6 0x9417e8149064a 0x2b630c803700aa 0x48043048a7b0d1d) (w 0xfec11e80790876 0x15248fd8ae70bfe 0x247431988fa8177 0x1ddc44c8a690e12)) (q (w 0x2ec46a89b7070e 0xd7c68182e51242 0xbf402a83251732 0x1ba401b8149004a) (w 0x248c30c8e35124a 0x38a056c10f015a 0x294205dc0f100ba 0x3c001879702ea))) (q (q (w 0x6440c781170236 0x1e4c3b9815d02ae 0x26dc1c385350faa 0x94077805505ca) (w 0x476a001c037039a 0x15dc2668b791ac2 0x29e2007c91b1232 0x248a05ec1151936)) (q (w 0xe007810f0006 0x3e26687ab14d5 0x33a407f8d110015 0x35600784cd015a) (w 0x2c69c8a1f1751 0x2efc892835f1ee6 0x3c06a85c70c1e 0x15419288d5099a)))) (q (q (q (w 0x9417e80370292 0x1a407140038006 0x3be44a99088801f 0xe001891881ab) (w 0x36e38489d71cbd 0x27cc3c5803d1499 0x37e08d805702b6 0x1a7435182a70f89)) (q (w 0x25d44388ff71fce 0x18d43ed87df144e 0x37437f829081c7 0x41608f8ddf05ca) (w 0xf0457687d11071 0x17a408241258a62 0x1264001802500aa 0x4642082c037024a))) (q (q (w 0x220402387b711a2 0x18d408f8499020a 0x154172800301ba 0xcda023c037004a) (w 0x47c44087b711a2 0x32aa082c2e501ba 0x8c43ed80e30826 0x15c87a87670f52)) (q (w 0x37431a815b02ae 0x1bac235412585ca 0x3fdc53483c10d82 0x1e2c51389751956) (w 0x4920b3c6350f1a 0x47c0b3815701d2 0xaa47f84125820a 0x55c3c5896f065e)))))))) (q (q (q (q (q (q (q (w 0xb9400080e912e6 0x3cd424788688003 0xf9481980df09ea 0x45741548fe31eba) (w 0x25bc4b38f7d065e 0x1e343c5884912ea 0xb9406e8635023e 0x21245dc40df820a)) (q (w 0x1ea411887db01c6 0x15c18190f50ece 0x406f815b02ae 0x414092838506fe) (w 0xb942f480dd008e 0x15401b8003023e 0x245a000c635004a 0x60008047815a))) (q (q (w 0x52402a832502bd 0x37e01282fd006e 0x2d8486384810111 0x48b413c82fb04ee) (w 0x9417e810f000a 0x2b43078f0f0012 0xc942e3800309d6 0x158c507408980aa)) (q (w 0x15430d80f5201a 0x2ff2071c003006e 0x56c0ab8aed0a62 0xcbc3f08793107e) (w 0x23bc6de8089043e 0xb9424c8ddf01c6 0x1a4c02a811f004a 0xdc00180470002)))) (q (q (q (w 0x37e06f88ee8113 0x397c05883850f01 0x1e343c58a27134e 0x81c3d490f502ae) (w 0x18140198a9f0462 0xcbc10f82a91e22 0x9417285e91efa 0xc08f84eb015a)) (q (w 0x171c30d8055006e 0xa84796891a81c7 0x2c427a85251652 0x2d84302820707ba) (w 0x1f6c4ba861b0b8e 0x14c3f188a71046 0x15c0ab80e9161a 0x1f843c98c0d02b6))) (q (q (w 0x404480df01c6 0x15408f80250d26 0x2c601b8003008e 0x138c082c54911a9) (w 0x246c1068c21024b 0x55c07280b1047a 0x1f845138793136e 0x47c17280e30fb6)) (q (w 0x37c01b800300aa 0x247401280010112 0x143c3b240898002 0x7cc20f89850992) (w 0x1f144b6879916e2 0xcbc11089671652 0x2c6172811f12de 0x17147f290e90a71))))) (q (q (q (q (w 0x2c343b38769105a 0x7cc385863b01d2 0xb1c3768fe721b6 0x317463a80b106fe) (w 0x25d44b78843136e 0x1e343c58795144e 0x11c044806902b6 0x47c17285e90002)) (q (w 0x9402a80370006 0x30d41ef8f6c8003 0x407c1e38f47098e 0x1d9c3ad85c50fe2) (w 0x7cc385863b01d2 0xb1c3768fe71cbe 0x317463a80b106fe 0x289c4ba896f100a))) (q (q (w 0xb943c6878b0f22 0x11241e3408980d2 0x20144388bd90d46 0x14e206fc2cb093a) (w 0x22547f3870b0c76 0x1bb41bf81d501be 0x14c431d89b481bf 0x126404e8677101e)) (q (w 0x1fc480f84c701be 0x1e7c431882d0b8a 0x43d458687670eb6 0x25bc7be8c75074e) (w 0x3a408f806905ca 0x9cc0448e2301e2 0x1e0c83b40df8dda 0x2742958c3501c7)))) (q (q (q (w 0x13cc2e2881682bf 0xf9426391c30ece 0x1fc44158f470a72 0x1a6c12c41678e16) (w 0x1d6c1f28225194a 0x1c2c31d815f02ce 0x22343d887ff1fce 0xb941bf86ed01be)) (q (w 0x3c4074811f00d2 0x3d1a06fc0891c46 0x405c3f78b0d07ca 0x21fc3d887ff04b2) (w 0x3812058c0690162 0xb240f78c5d1502 0x3bc85689b682bf 0x3c407480b082cf))) (q (q (w 0x57c04480df1c46 0xb9408f806902ce 0xc01b80550bd2 0x46f2044c001004a) (w 0x14942958a11103e 0x166422283a71142 0xea4783888d106e 0x1ba48068563237e)) (q (w 0x3d447440b18932 0x183c6de86630162 0xc02a80250112 0x2492058c91d006e) (w 0xcc78840df9c6a 0xaec5e88afc82cf 0x431c1ee804d0092 0x8f47c1813b16c2)))))) (q (q (q (q (q (w 0x15245d4800b0066 0xe1c1c2837f11aa 0xc012803700aa 0x23a4106860f0b8e) (w 0x178456387da82eb 0x5fe10f825d065e 0x156c0f68bc71ce5 0x9dc15d81c51506)) (q (w 0x1814788804d0092 0x5d40bf8b61218e 0x37c39286e9177e 0x43c172891b11d2) (w 0x15408f84eb015a 0x171c01b8003004a 0x224058891d0c1e 0x22600081c90d26))) (q (q (w 0x9401b866b01e9 0x2d7c5e540b18006 0x1f8c4b38bc7024a 0x226444680e501de) (w 0x47c1728c8101b6 0x249437480890c6a 0xdc01280031c6a 0x59c09d40df80aa)) (q (w 0xc27580ad043e 0x1410e8900824b 0x9dc13d86871efe 0x431c30386051e22) (w 0x13ac056802505fa 0x299c6e9413b8006 0x1aa400588ad021a 0x1f7c402813b047a)))) (q (q (q (w 0x15245d48125065e 0xe1c1c2837f11aa 0x246c71a80df06f6 0x47c01282e50162) (w 0x40e4869300aa 0x2242e580370006 0x1541928a9c81bf 0x9417e80370292)) (q (w 0x394a06fc0df024b 0xea47f88a1107ca 0xcbc7fb8fe72396 0x11bc40388951efa) (w 0x213426387e30eee 0xe44288847109e 0x18d408f82e50b9e 0xe1c06d40398dd2))) (q (q (w 0x139446a80e501b7 0x1ba401c83bf1f7e 0x1542f48e35124a 0x18d40018025006e) (w 0x37c2e086d30112 0x22409280b11236 0x2c607780da8073 0xe406dc61b11d1)) (q (w 0xdfc074887e8073 0x3840af80bb001e 0xb9404480391102 0x15401b8003023e) (w 0x248c0238001004a 0x2b744c24001821e 0x3c408f8b2912da 0x1f3462e89171c46))))) (q (q (q (q (w 0x2b401282e50f16 0x2fc01b800300aa 0x24fc05d8416801f 0x403430a860f125a) (w 0x2b417285e9001e 0xe9c2b18001023e 0x9400191bf0752 0x3e02a8037017e)) (q (w 0x15c4c28add0461 0x2a5201cc11f00be 0x405410f866308c6 0xf944528afd1e0e) (w 0x261458688230066 0x13ac2f487c71652 0x46fc1d483a7023e 0x158c374888d088a))) (q (q (w 0x3c4074900d106e 0xe141438708808f 0x11c01c815880af 0x1e2c2b1811f0bd2) (w 0x15c3c087a91652 0x1ba4806888d0f9a 0x46fc1d383a905ca 0x9400780db122e)) (q (w 0xc056803700aa 0x24941b380bf0002 0xe60008920801f 0x3e000800f1241) (w 0x3c023c6151241 0x4023400f8002 0xe41af8bc0808f 0xbf40a4832501ea)))) (q (q (q (w 0x3c3928055004a 0x3a001c0370006 0x38d449c4025830e 0x40238003004a) (w 0x18bc48b4001801e 0x26fc47c40039c6a 0x961ac88f8801f 0x3fb401bc9a91901)) (q (w 0x283476f91748073 0x14a490083cf22ca 0x25d4640870b123a 0x23547f68387113e) (w 0x18bc00088f9123e 0x10a023c9230dd2 0x372c4ba885708d2 0x18d444f88a112fe))) (q (q (w 0x24743328fed0b86 0x156374891f11aa 0xe8c01e82a3045d 0x14947f38c7317e6) (w 0x25d442b88f90c6a 0x227c45087c1123a 0x1ba43328fed1eb2 0x18bc48f8925120e)) (q (w 0xc1268001122e 0xf649089230ab6 0x32747f381fb0fe9 0x18d46ee897f1b96) (w 0x1ba429288490cca 0x2267f6889f12ea 0x10a421980790815 0x15c476f843d0796))))))) (q (q (q (q (q (q (w 0x18bc48e85770af6 0x248c2ad80890002 0x448f803d1242 0x18bc0078003124a) (w 0x31bc444400f922e 0x2b62a3803d9ba2 0x3c3a991b3122d 0xefc4af400f9cae)) (q (w 0x18bc47b88be8177 0x14f485b40bf922e 0x37e3a984c081b7 0x3868ed853d1a25) (w 0x3d61ac81010df9 0x2492087c5491751 0x18d448e40038006 0x27d407041258162))) (q (q (w 0x3b42070c4cd1c72 0x159c44b863d0c76 0x11c1c380ef0162 0x2464483892111aa) (w 0x38460c80bf11f2 0xc3748703001e 0x10f42318549122e 0x9ba023c5450a7a)) (q (w 0xa4c050824b05ba 0x37ac07a842317d6 0x483450a800b09ca 0x18bc000804706b2) (w 0x12842a487031832 0x10f4241891707ea 0x2352023c5450a7a 0x2864838921024a)))) (q (q (q (w 0x18bc02385b10db9 0x1ba40504047922e 0x24846d0891c81eb 0x23e41ac82f3123e) (w 0x1e426f800b01ea 0x10c42148ea31a56 0x14a460c862f0002 0x13648a1800a81eb)) (q (w 0x3d41fa804709a2 0x151429e843d0942 0x18bc00180bf0a92 0x37440504047922e) (w 0x2c8d384d111f2 0x3d6374808500f2 0xf3c9008edf0865 0x87c660869e824b))) (q (q (w 0x342c4d3884b10e2 0x10c4468893112a 0x159c47c897f06b2 0x47c33285c30ad2) (w 0x235448e80550142 0x247c48c89071242 0x306400080f5024a 0x10e374862f01c2)) (q (w 0x3b7c4af83bf01b5 0x170c8268fa30916 0x248448e86650c6a 0x4940c08001123e) (w 0x47ec5d4800b00f2 0xc05f80470086 0x390400789170c5e 0x10f2001c9170c5e))))) (q (q (q (q (w 0x151c06f86132242 0x3c00189230ea6 0x45d48384003922e 0x3e62007c4af0796) (w 0x25444da888d092e 0x1ba42e186650c6a 0x16448ea87f28087 0x3fb47eb80430a62)) (q (w 0x199431a86e90b86 0x41d400291528087 0x1894000895d055e 0x37c2023ceb5079e) (w 0x150401640558aaa 0x1444370402d8dee 0x37e7fe840a8143 0x46d2070c4392205))) (q (q (w 0x105207ac0010ade 0x373a09dc6350c76 0x26a48e5415f8aa6 0x150407040438086) (w 0x59e82f8dce81c3 0x158c08f81cd1fe5 0x25942408aaa82eb 0x3a4067417f8b0a)) (q (w 0x61e61888f8819f 0x13920c7c58b0f5d 0x3c40ac41918d9e 0xfc403d405f80be) (w 0x2564768836280f7 0xf5c293843c832b 0x76451080931942 0xee1f1803a8333)))) (q (q (q (w 0x46620cec74d1d2d 0x368447c41a18ae6 0x6c64c591dc835b 0x23e20dcc52b13d1) (w 0x64c0e241c196aa 0x15fc7494193838e 0x1d2c74b41c78876 0xbcc47c41d591f2)) (q (w 0x7ee1ab8d7a83e3 0x81e375852b157d 0x23e2106c74b1c11 0x19343aa42139692) (w 0x8961dc8eec8443 0x23e2101c20311f1 0x83c47c422f863e 0x8c618e88f8841f))) (q (q (w 0x23e211bc35111f1 0xbf4089423d8646 0x42e08588f88227 0x23e2080c10111f1) (w 0x44447c4241862e 0x90e18c88f88223 0x23e2104c20911f1 0xd3c47c4245869a)) (q (w 0x97617788f8848f 0x23e212fc2fd0735 0x84447c420b8416 0x98617e835e8423) (w 0x86a10ac2fd0429 0xbf410e421b85fa 0x85e17e8216843b 0x23e2139c2fd073d)))))) (q (q (q (q (q (w 0x2c6c47c4279872e 0xa1e5a988f8850b 0x23e2145cad911f1 0x2b3447c428f9662) (w 0xa4e4dc88f88523 0x23e214dc37511f1 0x2f7447c429d97a6 0xa865a588f8853f)) (q (w 0x23e2157cab711f1 0x2e8c47c42b392ae 0xaee63088f8856f 0x23e215ecc5111f1) (w 0x26c447c4007800e 0xb766a288f885b7 0x3aca170cc0311f1 0x346447c42eb85fa))) (q (q (w 0xbc675488f885df 0x23e2179ced911f1 0x286447c42f99b0a 0xc3e50a88f885f7) (w 0x3dba188cf7711f1 0x312c47c431385fa 0xc667b888f8862f 0x23e218dcfc111f1)) (q (w 0x430447c431d9876 0xc8617e90f0863f 0x23e2191cbdb11f1 0x3bd447c433188be) (w 0xce617e9122866f 0x23e219dc88b11f1 0xbf41b5434d9786 0xc3618688f8869f)))) (q (q (q (w 0x27721a8ca1311f1 0x3cdc47c435985fa 0xd861b688f886bf 0x1cb21b4c2fd1945) (w 0x69c47c436b85fa 0xdb62f288f8834f 0x484a1b7cd0911f1 0x3bec47c437185fa)) (q (w 0xdd671b88f886e7 0x454a1bbc7c111f1 0x6bc47c42fd85fa 0x3f607e88f8835f) (w 0x23e20d1c1a311f1 0x24447c41eb83d6 0xe3662f88f88123 0x32a0cec19d11f1))) (q (q (w 0x7bc185438f896e 0x21844f38a108727 0xe5e0328f0c872b 0xb9419789031fa5) (w 0x199477982568737 0x187c80c8bce873f 0x2a2c5748e028747 0xf1e07890cc877b)) (q (w 0x7bc56983a70735 0x1ba4528439b83e6 0xf7e8368922879b 0x27fc1ef87031f79) (w 0x10ac039800a87cb 0xfc64c384811d92 0x23a46078cd7123d 0x14c48388ad123a))))) (q (q (q (q (w 0x261c33184810856 0x1034001800109ca 0x3d421e85790942 0xfba1f9c74d13fe) (w 0x22d408f8c0f044e 0x24cc47989431222 0x212463f891c87f7 0x241c11382590f66)) (q (w 0x23a448f8c1100c6 0xfcc1df83fb115a 0x10340018001239e 0x12842de81c91d06) (w 0x1d3407a843d0af2 0x86c05943f393fe 0x1d041e88689013e 0xb7c8fc83b90322))) (q (q (w 0x44842a4840d0006 0x27fc07a843d0af2 0x2eea04fc74d066e 0xe1c48e863503ea) (w 0x463a059c8e911aa 0x7d4635821b9c1e 0x23cc49f894311be 0x1b9c19a873e85bf)) (q (w 0xefc26c82df0166 0xfc2059c5290b92 0x27c05984e509a2 0x15241f9833704e6) (w 0x10f42bc84a12242 0x1d3400186e101ea 0x27fc1f2865b0002 0xf7c38188bf081a)))) (q (q (q (w 0x27e1bd81328007 0xc3c1b086d31c05 0xc342148433008a 0x4ce2b190c48167) (w 0x68e0d183bb051d 0x9ce1c281f9213d 0x31b2147c0411709 0x39c88042df899a)) (q (w 0x13441b5922a866b 0x4966e881251cea 0xce21b0c4cd13e9 0x2f7c21e43bb9bce) (w 0x10f21efc3f9135a 0xd8406889ad232e 0x39bc177800a81a3 0xf946f3811287cb))) (q (q (w 0xf7a068c4cd01a2 0x3de407d800b026a 0x39bc005436186c2 0x34407f8df107bf) (w 0x34626684e306c2 0x151429e91c50879 0x3d2c915436181a2 0xf7a1f2c4df0856)) (q (w 0x15cc1f284e507a2 0x133421e8edf1a26 0xd8406885450a7a 0xd860ed85ba81a3) (w 0x479a1efc0d11235 0x18842ef43e58aea 0x10ca1f8c3cb0c92 0x260a1f9c62122e2))))))))) (q (q (q (q (q (q (q (q (w 0x21647fa4037806e 0x2d5a1b2c7df06ca 0x187c4ea43fb8596 0x89c1b28f848803) (w 0x234c1c3891286cb 0x101631284328807 0x104e75a895d079e 0xf3c083862505d5)) (q (w 0x10862278558882f 0x3b7c21084171ce9 0x11a20bc4cf0826 0xd7426684170206) (w 0x1b1c64c884486bb 0xc2c18381ef03e6 0x108e1629044882f 0x10ae1c385350f9d))) (q (q (w 0x2ae221dc52d1209 0x18a44f2842f08a2 0x257426786d3079e 0x2ae2226c4131d6a) (w 0x1894369842f15a2 0x104c4ae83cf06ba 0x11a1aeceb5099e 0x1334226835d0212)) (q (w 0x3b7c634843c808f 0x37441e792010a8a 0x43b475a800b00ee 0x1294634435d808e) (w 0x11363088e6a8827 0x146c6ca8165037d 0x124261843d0a2a 0xd747018477009a)))) (q (q (q (w 0x113c8768eb50016 0x10ba0dfc0471ba2 0x2c03b81bf0c4a 0xf3c02390ed1d6a) (w 0x3ad40058077080a 0x6fe02390ed079e 0x2a1aecd8d0865 0x101602390ed1d6a)) (q (w 0x380c371816501bd 0x10f428d8515089a 0x43b41ae84a3089e 0xfe40238dd11d6a) (w 0x6fc3108077085e 0x3972023c405079e 0x9945c440778d62 0x7c046807717da))) (q (q (w 0x128c21e84cf1c06 0x10bc214844f097a 0x1de3108047079e 0x3a941e78e610259) (w 0x7c1b88e02811b 0x1b7206fc3cf010a 0xac21985e70d62 0x3bf431083cf003e)) (q (w 0x7c19c8500803f 0x7e2668efd008e 0x1b8c397800f0429 0x8483886211c2e) (w 0x156421090710866 0xfdc046801f0a2a 0x1dc31083cf01a2 0x191c3a886b2801f))))) (q (q (q (q (w 0x109424091e517f2 0x3c00090750816 0x3e31083cf00ee 0x1e41f8887b0ab1) (w 0x380c75882fd0da6 0x3c002836b06d2 0x3e3108047079e 0x1b4c26883790225)) (q (w 0xf3c00784e109d2 0x10f2007c621008e 0x2c1f880791cce 0x2ea436984cf05d6) (w 0x18841e784e10136 0x128c8b0401f801e 0x134421e82eb0016 0x47ca015c621079e))) (q (q (w 0x380a03bc43d0946 0x150c03b802b1332 0x1884007801f0aa6 0x37c1f9402b879e) (w 0x3c00f85430056 0x2a007c621079e 0x7e1e7800f061a 0xae03b84af22d5)) (q (w 0x1de18f86d305b5 0x1dc1e7802b003d 0x179a00fc621001e 0x1b7437186b10486) (w 0x2c8b584cf1c06 0x3c1868077003e 0x271a007c3cf0c42 0x480c585401f809a)))) (q (q (q (w 0x158c08f8f951f2e 0x39f2026c9a712ce 0x1cc209407781fe 0x259c4d389ee811b) (w 0x4b61e38ab081bf 0x47c1138cb902a5 0xbbc080800a82a7 0x88c43341bf9dfa)) (q (w 0x22642fa87770452 0x1ba43e7870b10aa 0x457a121c3870cca 0x3f94132d04f214a) (w 0x28dc57984f085b7 0x158433383e912ce 0x20fc6068ca685d7 0xbbe41191730f26))) (q (q (w 0x27ba17ec7c722ad 0xc7e4d389670ac6 0x37e2b1866501bd 0x37f2198c2370661) (w 0x14ac2cd435d8e9e 0xde62a4838c86e3 0xabc13e8211050d 0x1a72108c2370566)) (q (w 0x38ec55c42b3891e 0xfc636784ff0b6a 0xa8e64282a31fe9 0x3d821f9c0012399) (w 0x3c142f743f78f0a 0x2582202c6650d82 0x3942da81c90ab6 0xf8c44890b11252)))))) (q (q (q (q (q (w 0x247c2888ecb0c5a 0x43a98c1f0dba 0x93420689190a8e 0x108608f89608827) (w 0x3d0a209c3250825 0x151c550871f1566 0x104c20685f8884b 0x1a34189871e8827)) (q (w 0x18dc644444d8dea 0x113e2e985d1002a 0x662228cf2b18e5 0x8fc8454199821a) (w 0x2dec3854453828a 0xc6618c88e888b3 0x7cc20b8c3907cd 0xc2c36382e705d2))) (q (q (w 0x261c28043e7860e 0x1d346b68575067a 0xcf48c58d2c882f 0x105e0008d6d082e) (w 0x45e08b811b0eb5 0x176078805d2191 0x36421e855704bd 0x386c776827704f6)) (q (w 0x1bd40008e15216a 0x2824395411b8e8a 0xb8491181c084bf 0x9c613888e884ef) (w 0x8c2105c20b11d1 0x33d4632427b8dae 0x117651b8d9688b7 0x5b4022827b0a05)))) (q (q (q (w 0x3c0c474427b826a 0x1d603a88e888bf 0x404a231c2271605 0x11a63328fed16a2) (w 0x4ae000812b1b21 0x397a235cc230e35 0x1166513897508b2 0x2fe05f888111d1)) (q (w 0x11de1c385350e1d 0x23a223cc42b1071 0xb4689426d84da 0xb61fc84cd1cc2) (w 0x11f629a81cd1581 0x3f9c29283f71305 0x21ac4ba8a37134e 0x1a74298852b10da))) (q (q (w 0x1ba431a85c31ad6 0x3321fbc6650932 0x28840da4017802e 0x2645b540cd8b16) (w 0x15fc2c2843c836b 0x120e3a78e7688ff 0x139427085550225 0x3d63a680f4890b)) (q (w 0x3e1a1ffc58707fd 0x470a44878002 0xac60ec82b08913 0xe8a247c5490e29) (w 0x472d43a38ea2 0x12b60078fbc8943 0x4702257c67112fd 0x158490c44b581ae))))) (q (q (q (q (w 0xa8e15382a28983 0x5ea066c10d0199 0x14ac4bd417b8b06 0x68e0ec81a2854f) (w 0xd6220fc1f3083d 0x764325435981a2 0x133e3df87268987 0x23a2269c9bb0dc9)) (q (w 0xb4c47444d78c5a 0x81610288e885a7 0x23a2101c20311d1 0x18bc47444d98c4e) (w 0xd561aa88e889b7 0x23a216bc2d711d1 0x21c47442cf859e 0x22e04588e8810f))) (q (q (w 0x23a2040c08111d1 0x1c4474407d80fa 0x1e603c88e880e3 0x23a2104c20911d1) (w 0x914474435386a6 0x8d611a88e8848b 0x23a2042c08511d1 0x9447442398472)) (q (w 0x9a613488e8804b 0x23a2133c26711d1 0x9ac474426f84de 0x926126824884d7) (w 0x85210cc24d0431 0x93410b4215849a 0xb6612682d8842f 0x23a26ec24d0c61)))) (q (q (q (w 0x934130408f849a 0x178c14b8214849b 0x1e7435d82618bbe 0x24740238916852f) (w 0x13ce11c800a89e3 0x135c37144fd920e 0x974123834c8a1f 0x95c61290fe848f)) (q (w 0x94371425b84b6 0x14663f18c16869b 0xc2228dcf571561 0x4e07881590026) (w 0x254169807d0195 0xe3e16b838e8197 0x83c1b7906b062d 0x3a7448b410b8216))) (q (q (w 0xc5e490820f9246 0x2e9a1b7c001123d 0x2e9a28fc8a510b6 0x1e9c4358a37134e) (w 0x201c23a8419016a 0x199c1f0849b0a3e 0xf8626b8e40816b 0x2ed46f083f30879)) (q (w 0x179a20cc75723d2 0xaca23ac64907aa 0xdcc27342b38cce 0x148e07c800a8a43) (w 0xd6a267c635099d 0xd6e2668b851c26 0x5bc0b58d870a45 0xc22291c873026e))))))) (q (q (q (q (q (q (w 0x37c229cc0e905d2 0x150c0be45419442 0x5f616f85411ab2 0x1b8436e84dd1375) (w 0x136435d45438002 0x27e0f6809e8aa3 0x33fa2abc10d152d 0x136c371455989ae)) (q (w 0xd6a2b8c9bb0adf 0x7ec005435b826e 0x31920fdc6d709a2 0x1ddc51b88992232) (w 0x8241ba44d18f9a 0xa3e1fc828e8b07 0x11a22c6c4db0699 0x5042ad850307ba))) (q (q (w 0x2a6a2d1c4cd1c7a 0xf7412145a987b2 0x269c20288788b5b 0xf740284405946e) (w 0x33ac1ea815e80a3 0x156c10f850682bf 0x28dc4d38bf70bb2 0x3f440e243d58cca)) (q (w 0x116c7c245078a0a 0x16be397821488b7 0x16ee1e586212081 0x134e3a884d709a5) (w 0x4241ba81fb0bb5 0xc46188837586ee 0x171683e8dd90015 0xf742ad909718e5)))) (q (q (q (w 0x15ba2e3cb8514f2 0x1b4c13045cf86aa 0xae1b4802a84c3 0x9ac06282950439) (w 0x349c16b8049009e 0x135a024c005097a 0x13e6a68d47049a 0x114a062c4b70369)) (q (w 0x115c1b583911ed6 0x121467483db08aa 0x187c2668009000a 0x363a0dac7511a9a) (w 0x1145c2421d899a 0x42668d8f008b 0xda60119210852b 0x922022c0410089))) (q (q (w 0x4f48e98345056a 0x1d64708434585ee 0xd1c512826e87b7 0x8d413e44538692) (w 0x22741d882f50692 0x277c17b84f285eb 0x1994829445593c2 0x3f9c13a44579306)) (q (w 0x3ffa242c6351fee 0x482c21a45d986fe 0x17767c4863b058e 0x352a2f0c4d71d75) (w 0xb4c04b85e580e2 0x17a626b8d88812f 0x9a61a1828d04d1 0x2a2f7c98b238d))))) (q (q (q (q (w 0x17d605180a90a82 0x18941e7826109c1 0x19040fc85d084c3 0x7e61c2864116ea) (w 0x1ae22e8c57315dd 0xb66348864f05b2 0x3a9a017c02f0429 0x1ae22fbc575158a)) (q (w 0x10f22fcc4b30ca2 0x17ee5d98f5f176a 0x1b2426383c71b85 0x15ec21e45fd929a) (w 0x3b7a2bdd08d1ebe 0x22142de85b90a7a 0x204005453d9756 0x814279407580ea))) (q (q (w 0x5141b6408188a6 0x13fa0a2c2450472 0x1d043678e6d1ab6 0x29421e42458e7e) (w 0x29672c80c90132 0x10f21b6c21f17d1 0x114e3a7835d1dda 0x35c2279c0a90879)) (q (w 0x13fe29585310e0a 0x3e4420e8b150361 0x259c1f1849905d6 0xd0414682668363) (w 0x3f9c62a8d5484cf 0xd061728635090a 0x1d2242c1cd2269 0x16f60b88127824e)))) (q (q (q (w 0x9220d5c2d30355 0xae412445ff814e 0x1b5c00f87430696 0x7e09b8d810a0a) (w 0x80215cc53118f9 0x32d408b814d0f46 0x3adc2ff81bc822f 0x34bc00582f702ee)) (q (w 0x63c21e82b10816 0x102c697414d82f6 0x1fc04990cf087a 0x53409f81390016) (w 0xb9462e414d82f6 0x1cfc37d843c82f7 0x63e2ba874f06ba 0x1c1a0dec37f1905))) (q (q (w 0x32bc2fe42018c86 0x9ec0b1435d80d2 0x58e17881090e32 0x398423f802d1c71) (w 0x1c403e800a805b 0xbc61a9835a84f7 0x2a205c87109fd 0x1c403e81a502ee)) (q (w 0xb5c75085530132 0x2c04c85e4834b 0x22fa0ccc199087a 0x48bc20345059bf2) (w 0x2641c744079fa2 0xe3e46a88ad18b6 0x5f42398a2d1a25 0x387a0bec2df0a82)))))) (q (q (q (q (q (w 0xf9a239c4cd0212 0x176424c921d09fe 0x3a8427980c889ff 0x12ac21e40c983b2) (w 0x32616b8ea10192 0x2d6a279c5090f79 0x40aa2f2c2e31d5a 0x12ac0548a910b0e)) (q (w 0x3220a1c1d90286 0x180602985ff83b2 0x21744538cbf08e1 0x135c36e44719086) (w 0x445a302c7510c07 0x32344de85cd0afe 0x113432c83208aff 0x17344e6874508fe))) (q (q (w 0xc862bf8001137a 0x12d621e85c90969 0x8747098e611d56 0x133419c836b0226) (w 0xf2423f87588aff 0x1b7a303c4db0dba 0x40ec58b460989b2 0x7d48888c6a8c17)) (q (w 0x183e2c3919a8c1b 0x2432291c3570a45 0x184600084dd111e 0x177a291c1370a45) (w 0x35cc3668e43005e 0x1dd40da804e805f 0x183c6e7404f9d3a 0x379c2bf41b5a3b6)))) (q (q (q (w 0x15fe00084cd13e2 0xefc072833f120d 0xcfe2e18dcf13e2 0x1d4430f8647005d) (w 0x1d5c6f783f2805f 0x43bc309cc9f0bbf 0x128230ac1a10eae 0x15d42da909307e2)) (q (w 0xd121f8c74d01ea 0x64a004c0010012 0xd3c13e83b3014e 0xfc2053c1d9161e) (w 0xf2425a41938002 0x44c10e8e131d56 0x27c46f3836b0672 0x87600084cd1b9e))) (q (q (w 0x9f434882d50bf1 0x35bc18982d90df2 0x10f432684b30442 0x1d4c19080010342) (w 0x466430942d98d16 0x1d342ba81930b6a 0x34482f8a028327 0x1d4c0b0868b1b9e)) (q (w 0x1d46cd4161983e 0x1b8407d800b0b56 0x13348ed89f11bce 0xeec27143219376) (w 0x10f46fb81c68673 0x120c58c84b90966 0x14a4027821c868b 0xfc60c0821c8777))))) (q (q (q (q (w 0x17943948c5d171d 0x1ffc3bb89a70bb2 0x1ba4034841b1012 0x12861aa86e28907) (w 0x247c1ee848309ae 0x246c48b8923117e 0x46058dd9199a 0x27c40728dcf077e)) (q (w 0x8745d4800b1c8a 0x120e26685291bce 0xe3c24d81d10d6d 0x33ac48e89172306) (w 0x241c172860f0fd2 0x448d88bf123e 0x1141df84cd0ab6 0x2ea4072800b0906))) (q (q (w 0x373c4f88de7043a 0xeec2ad8529099a 0x14a48ed852907e2 0xf745a2851e808b) (w 0x156c24c8ecd170a 0x245a1c7c91b077e 0x248448f838f0fd2 0x379c6e791db0002)) (q (w 0x15fc3ba8529099a 0x30a1ddc0450a52 0x40da061cfd11dce 0x28cc00843f1859e) (w 0x199412f44839a7e 0x289c51b83e684bf 0x3aac27f8916896b 0x21c463f891d13c6)))) (q (q (q (w 0x228c3bb884910ae 0x2d0c453889f1142 0x1b742ad83bf01ca 0x1ba48ed8dcf13e2) (w 0x248c490891f0eb2 0x1c9400085291236 0xe4a022c0450776 0x1a46764393870a)) (q (w 0x1e1c8ed43bb98d6 0x102c3c844b98a52 0x102e86d815706fe 0x3b42022c0450971) (w 0x12e686d8973070a 0x25d44b78057224d 0x56c3c6878b144e 0x30f425c80e9238e))) (q (q (w 0x12e617286e901ba 0x13fe24689d31fad 0x96a25cc4b9101d 0x21244ba875d058e) (w 0x96e3c68791144e 0x59e2b6857302cd 0x1142bb852923b5 0x59c127891c808b)) (q (w 0x64c49291db0ab6 0x2e4a2b6c001123e 0x179c2f186330b82 0x34ac21983dd0042) (w 0xf74524402187a6 0x1a845bf85c110d6 0x842458edf1e2e 0xb62010c62507a6)))))))) (q (q (q (q (q (q (w 0x1814110864d2226 0x177c21e84b30b7e 0x241a0d0c7570342 0x6dc05a82f11da2) (w 0x5bc2e388ad0c72 0x19940988d9512be 0x248403a800b0932 0xefc07d89171396)) (q (w 0x15bc37084d30ab6 0x476c6e789f11bce 0x14b429a8923099a 0x246c00085290a66) (w 0x154448e85c31376 0x235205ac04506de 0x11429480b51d3e 0x351c30784dc816b))) (q (q (w 0x373c8ed80010dc6 0x2c09a8b8507f2 0x27c407d84cd1bce 0xcfc307891c8443) (w 0x476c6e7822106ae 0x14a446a85351246 0x2d4022891b06de 0xbc6241891c816b)) (q (w 0x1142948e9f0169 0xcfe2948320816b 0x248a241c5290ad9 0x14a4490848302c2) (w 0x448954161867e 0xb6448e8923073a 0xdbc0b08bcd0eae 0xcfc2948193124a)))) (q (q (q (w 0x29d48ff840682c3 0xe942bb8a350b02 0x2484483866506ca 0x58451886150a46) (w 0x163c0c98925067e 0x114000836f016a 0x347c6b840458a52 0x58652b8e5e816b)) (q (w 0x64e1bf83851651 0x2afc560849319f1 0x3d9c1168b0d0326 0xe5216cc6e905ca) (w 0xe4c2ec87072276 0x289c4ba875d1086 0x15943c687910f2a 0x1a44aa815d0abe))) (q (q (w 0x7d412d433f8dd2 0xe4e0a1873084b7 0x1e9a1cac5851cd1 0x101e332822714ee) (w 0x5fe235817f16f9 0x16a207dc0fb00e9 0x3c947b44107820e 0x2694367801e88d7)) (q (w 0x16ba00fc5890772 0x18842dd90710106 0x19c16584068107 0x5ac07c8074880f) (w 0x27448e840f982de 0xe1c23e44839fae 0xb141118a7688fb 0xa8c12c44b38846))))) (q (q (q (q (w 0x136436e42a38446 0x2df46e68b2689a7 0x2a8c5c28e1307ba 0x2bb433c883b022a) (w 0x2352291c4cd0932 0xe3c270455f9c32 0x24942aa8557021a 0x148c0e68b590abe)) (q (w 0xe3e02284cd0b1e 0xe3c07280ef0abd 0x24721c7c92106de 0x2484492892307ee) (w 0xdbc1c7875909a6 0x5fa1c7c8bf0b1e 0x134c0bfc6f5099a 0x29e21fbc38f0e8a))) (q (q (w 0x2a291c1150f0e 0x155c71e90510b52 0x64a2afcb590f0e 0x2c3419781ff0556) (w 0x1f8c3bb8eeb10e2 0x20e441e80e901e2 0x2bb411686791086 0x241c17285230abe)) (q (w 0xd5448f84991246 0x1c9400085cb08be 0x7fe1fb838f008a 0x25d44388d510169) (w 0x20f41bf83851092 0x12645768b2b1072 0x139205ac6350b86 0x154c6838fd108da)))) (q (q (q (w 0x22b48ed8e390aae 0x7240e88b590f0e 0x247c491891d016a 0x1c94266858f0002) (w 0xfdc1c7804503fe 0x144422f40b59242 0x2d605a88be83ff 0x210c59080510b31)) (q (w 0x12643c88795100a 0xe3e1ff800a80a3 0x156c5908aa50b31 0x12645c28a7907ba) (w 0x156c71e8d1c87ef 0x16a427283bf1992 0xfdc08a815901ca 0x133424c806900a2))) (q (q (w 0x14429f83f687ff 0x30c456405180d2 0x14664855b1c72 0x33a41df80230052) (w 0x3940e481d109ca 0x13341ff80511006 0x248403480010932 0x245c02280b5117e)) (q (w 0x8e4e084d2800b 0x1401183591235 0xe7407281608047 0x476c76685490b52) (w 0x2494374857713da 0x1d644838051899a 0x2d622f84d306aa 0x18d48e5840f1ad5)))))) (q (q (q (q (w 0x249448f80c38cca 0x405a83f7923a 0x91205ac9211246 0x15d43a683e50366) (w 0x448d89d90bee 0x1401180b5099a 0xd5422f4023808a 0x8e0118916816b)) (q (w 0x3e942a38167152d 0xf96266891b180e 0x59e2b991ed02cd 0x90a028c04500a1) (w 0x2454469890f01de 0x1ddc1f343ff9222 0x296442a889903de 0xf9e37487cf0e16))) (q (q (w 0xf740288feb07fd 0x59c8ed8e390a92 0xf94491891b07e6 0x8c0008005008a) (w 0x24d406189c280a3 0x449b89391276 0xffc7f5824c87ff 0x14426e86e30dba)) (q (w 0x40118005008a 0x1f8c5bb88bc80a3 0x1c2c2d488991816 0xe1c12186e901ca) (w 0x4541ee88b91246 0x29e471c85490a8e 0x2314465816723b6 0x248a121c0011192)))) (q (q (q (w 0x90c46383590186 0x232c46288cf07e6 0x1402280511192 0x932028c0010046) (w 0x14448b4243864a 0x16002891a80a3 0x91437084170499 0x1400085750e9a)) (q (w 0x147a002c02300a2 0x5bc1ee81c913d6 0x4c453c855b170a 0xdbc49289210932) (w 0x26ec0958075008a 0x146fc891b000a 0x14653681708047 0xc842d285b11c7a))) (q (w 0x4ac03a89bb0dc2 0x8e48b80050046 0xa545c28fd114a5 0x336c43587a70582) (w 0x774283855b0b0e 0x101c1d288ad0262 0x19941ab890706ca 0x3ac001123e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,9408920465210988494996),(2,1080982121491922997),(3,125357748543540),(4,968375087236538409),(7,16175112393),(8,38387195256940211869229097),(9,93097618525725993520513029),(11,1365185175439756402694),(12,3320765255824928448533),(14,130868728892618215167950853),(15,9408875423715948699689),(16,343044507341408455888358661155485528154160),(17,1080982121491111976),(18,12415565864),(21,72846340826362896450641973),(22,140204712845513),(23,76473450452714095794102313),(27,38388006967746293205024828),(28,38388006967746293205286972),(29,1022627332297918447693813170216),(30,77380587633869427217940681),(31,2576175533389003191000235076059165),(33,2576175538829538377219378900549704),(34,14429167669),(35,15369576601),(36,4888635187574468950867056771113000),(37,4612172460519565484112),(38,1022576859423557065249462099972),(39,9335137987015266730037),(40,828750302635163782),(42,139101711081605),(43,114859316620756203868667949),(44,1720444882952609847),(46,18135842833758628912242693),(47,10330505473188882989061),(53,402911437705313977339673357268952100683780),(54,1460477106411747793835594132537348),(56,79723788034088),(58,2676394352551495264571954428913582530267357225),(59,125907571548307),(60,110510113611816),(61,118211393167513),(62,79723788017704),(64,4705974645296384122292125110960168),(65,5152328795948144000950474522402857),(66,110510113595432),(67,84122371432488),(68,2576175538829538377217728290676789),(69,110510650499112),(70,932355636938809479),(71,7379346223155702169641),(72,120958628175924),(75,6383294111765278810152),(77,125908846616709),(78,3579060206902842671112),(79,15385435828521437896805),(80,17180196888),(82,539804727765020336780639010951),(83,42374254082576188378930440384266993717),(85,10537312308),(86,77380587633869427553485001),(87,3579078225696647258134),(88,37783433354930146722947097),(89,8560320688878599569460),(90,15369429032),(93,59543766075636484630397008),(94,1135025312054083607),(95,37783101282020968878219288),(96,7637744768020833730696),(97,38388006967746293205270601),(98,72845344517513890466168967),(99,38387453493361539474243616),(100,72845824132859806914510888),(101,7674624745369370665000),(102,9408843866630572310661),(103,1062177338641738441851440119827),(104,15101255881),(105,1153045214095081617),(106,34155733486817281222803473),(108,1148557008167354556),(109,15101288644),(110,30528070408622418444886021),(111,124826276857168573766492182),(112,1153060608935755995),(113,3689754181594427990020),(122,140203840512219),(123,732876220805404279144148254726),(124,6789122481387425939496),(125,84122639867944),(126,77077212075463598836686900),(128,10000425012),(130,15101304860),(131,125908511039621),(132,10268876852),(133,77076658781231627568717876),(135,15100780691),(136,10000310324),(137,5756068780064155664437),(139,6003840847313400187296660272111637),(141,9408979020254360879157),(146,574473397533615120672154124341),(147,84122774085672),(148,100615582834820),(149,118210923012243),(150,419244991682674206646437396249616478052370),(153,124826276857168573766492198),(157,812186593374793230411010482246),(161,8892299031259624218769),(162,968374534258720808),(166,347127895764714888141060576687565541875753),(167,110513200767121),(169,2089303607367458801631805185359880),(170,10330856742414945779720),(175,125909048418461),(176,37783433282875301598502932),(177,9482765982802283536436),(179,1031448024693031127),(186,314470019017608721424500105241),(188,8191210155471317213326),(189,11363757329598632009769),(190,1148536115969974429),(191,9445881522748598812887),(193,114852565098897933273899035),(195,846777896961876020),(197,1032472520945181810018459394054),(199,9408924968811555815614),(200,16845930644),(201,1783494176009527342),(202,7748194943147316844747545991684140),(204,4422097670079130550668317504446504),(206,140202833289268),(207,1035950524204638342),(208,9335137992517053243445),(209,77077212061951150754242612),(210,72845344517513890667569192),(211,1031425481684066356),(212,15975335260535250034708),(213,62568294459168825069862952),(214,3732404118460760474107254697328692),(215,828746454008995892),(216,4605621167195176935665122941067343998027898905),(218,15369732311),(220,4612122917624860950560),(222,1711436584052023349),(223,1031442525657808948),(224,104465886789684),(227,1148544363515273416),(234,140203907031092),(242,123707407442073),(244,14698127508),(245,8744788131264694026292),(248,12013690932),(251,13134536697924534214661),(252,4612235513113841410093),(253,950360136957984900),(255,15368257560),(256,63140865403075183620079013154968158252),(257,95118829191208),(258,95118829854760),(259,4612122919274396745760),(260,90718635196456),(261,125905154768936),(262,140203907473598),(263,16174252104),(264,9335083927878564495412),(265,103366375022644),(266,774709854475821097),(267,1026915284113858601),(268,1026915284114505769),(269,13171538247721515458585),(270,990910125991723061),(272,9335043411424903897129),(274,140754602909879),(278,31132533327436932286980103),(279,828760198978109492),(280,846777896961998900),(281,16979828883),(282,100617059360808),(283,12416639028),(284,100616522227752),(285,89464237222577360865640473),(286,846777896022474804),(288,103916265185332),(289,833249497638674473),(291,103366375186484),(292,1035923583015108649),(294,833265996822650921),(295,38388006967746293205286953),(301,695760085142772236868131094536),(302,12282388532),(303,38387896287284599861149758),(304,8449599688186773545001),(305,8412661166796424061076),(306,123622995624119417853706265),(307,472950223541218124266982146088),(308,574461306762619314506298589224),(309,8560081975006121230376),(310,8560118003803140194344),(311,8560118009300832550952),(312,8560118009300698333224),(313,4612194981816908029997),(314,567488191557648428),(315,104465886642228),(316,139100905775156),(317,80274080735272),(322,846777897297674292),(323,103366375276596),(325,828762946817654836),(326,12819341489),(327,118210989990023),(328,100616321007668),(329,140753059110964),(330,118210922987657),(331,8560320698773868322948),(333,140200014716980),(334,115461875507252),(335,118210654576692),(336,828760199582089268),(337,945894399795930544750801002504),(338,314470623701919972427928248345),(339,4612172460519565484064),(341,1657386790648406055),(342,1720444885033271343),(343,139100905914420),(344,923348435066822791),(345,13577312604388663615561),(347,6789203547829985910836),(348,12987070839973862809632),(349,139102315061300),(350,118208037281844),(355,1387177408666705956),(359,97318524297256),(361,97318390079528),(362,132503634845841),(363,132503030603816),(364,1416267478405933105984628027383019670262136836),(365,58491711198744486430295590488705859609),(366,828760199649271860),(367,140202162643145),(368,104465886666804),(373,15237519568273341603919),(374,120960105128084),(375,583945313115931872794315999952276073660434),(376,5192923325111594888389671663345705),(377,100616321081396),(378,9408668240540165390376),(380,6789122479187865673780),(381,140754468184116),(382,7139687984254185859946244645060637),(390,13154541620),(391,10000318516),(392,1031434278112796724),(393,103915594154037),(394,631424986754742959874925396121),(395,8322416712),(396,1031427681042202664),(397,139100570230836),(398,1148557008570138676),(399,15237582622516415488022),(401,1044961019980455988),(404,124825649622825273462874167),(405,309521886043794948979329105940),(408,140204712583220),(410,3468379716619109343251),(411,17181368372),(412,8117513234126059266101),(413,1139542662422175796),(415,172884213855140942534504188300632705409044),(416,284378078587810041667872835699698709071818904532361220),(418,1148550411231920343),(422,15569682472),(423,623988277066311086771828523061),(424,103366442246196),(425,101717107744808),(426,12416639016),(429,69521167628617264081068185),(430,3813873930591503994563889589158558334001160217),(431,140202833535028),(432,9445818456959444689053),(433,7748194943147316844747545991684150),(434,38387453520365542569320489),(435,16175136864),(436,14429528197),(437,702645114753835061),(438,13208620918393862283337),(439,102),(440,12987070831177568575520),(441,950360687451996212),(442,900820541056778292),(443,15570755636),(444,123709152272436),(453,2250764014361342476316),(454,120960373202996),(455,118211392716932),(456,9445872508950931685533),(457,72845713650568042718085265),(458,9445881516149851152574),(459,10330505473189151449105),(461,767561209781089096344594063385),(462,85770296074293),(463,314470925933361357588751745032),(464,9408969982263881269300),(465,1139543212245418172),(470,567488191758975020),(472,140200551833772),(473,17114325164),(477,2089338275129462904356425829654548),(478,762641190346958612566964084786),(482,3320765255824928448516),(483,11363433067675876794373),(486,38388006895661207953580057),(490,1022603459001754453713636696167),(493,9372081028507314684105),(495,14430052448),(496,16175079464),(498,139103590604896),(499,21104030014091578054031654641073463316),(502,886463599641378489965073776712),(503,14508622639543973983731729),(504,6457081081462711713832),(505,123709756727496),(507,76775276074692301088849993),(509,279807697917627077077349171217),(510,15385251158945677746236),(512,140204713058533),(513,9297978754047796494389),(514,1022603456898550889390902362162),(517,11419241673963849976011503746124245666001525587988),(520,11363649242107861958661),(521,9335079445721493610551),(522,99143871148963304418385990),(524,1085491220154343584),(527,6287762396230307252567783200038930),(528,28412966809694823700963348),(529,13577312601638340780073),(530,9445872501804441862332),(533,15385147560757058314260),(534,59152836562759460663617828604940337198),(538,224306412503116),(541,29319882571365127322697757),(545,4575211414528773963804),(546,114860939934234693262360653),(550,5192928284428276736200244093747253),(551,7220817623877865998254147981352966),(552,38387896287281850947977286),(553,1148550411231789246),(554,9408668240538688847912),(555,38388006967746291124650022),(556,126038264890353077132386357),(557,31133455732201210788618281),(558,15237519568273408647241),(559,15369437224),(560,72845898136035275568423069),(561,255039829302720546188015509512),(562,10367642179909597126688),(563,13577312605488510918735),(564,314474553079777630087809523753),(565,13245217137626236395540),(566,564563529583925776382690467982),(567,15237582624165011775561),(568,15938558893469087686688),(569,118211258556468),(570,1085495068914720932),(571,14020088505352818434077),(572,13023964319322235707412),(574,37783433305404294717218841),(575,140202699579596),(577,38387896242242555535286345),(578,12987016787980898770969),(579,122060220776648),(580,1148557009308074158),(583,1013431975439212689),(592,15570755624),(595,140753663434912),(598,1135033013870600340),(599,4686022490508392587311),(601,4169428075403597389832),(602,69294386195260629426841931939592871956),(604,172884213632017101502656220206295037509657),(608,3579060206902842753032),(609,8560212598636298780817),(615,15385147569556372758569),(616,765084727010671615886188011561),(617,17181745192),(618,130869946607429905199472669),(619,16175145000),(620,15638241320),(621,15638011944),(622,8855486620552901754921),(632,10268475464),(633,216068732338252),(634,1540298698364862486),(637,137454121574547),(638,752181410978512936),(639,314473646016451016044577366048),(642,17114521624),(646,8412152194057900466201),(647,16174743592),(648,12415467544),(649,15495837029652341907482),(651,1540284404982276118),(652,130875665854789306477371414),(653,58488121142914255228751679805364256772),(654,38388006895683748143276049),(655,15790984946377372188742),(656,8117450199125244149812),(657,14429437975),(658,14020088513050473570349),(659,986376289861664908),(668,1387137824704372755),(669,4575211414528572620828),(670,1153061707440529568),(672,113263187828869),(673,1153053461304639641),(677,16980385945),(678,8302034745000006516893),(680,15369183272),(683,122060220375189),(684,17114734632),(695,13490389032),(696,13490135080),(701,1153054010859315360),(704,14698602649),(705,824242853374230568),(710,13489307688),(718,58488323967010291819256399225711591456),(721,532355022825161518746236805161),(724,125908510998661),(726,33067122570688611876818863414048956436),(734,6789122479188268449832),(738,7932928714643803881604),(742,140204712902876),(743,13490380840),(744,9445818456959310553295),(746,13134644792563807584292),(747,9445872504553489572028),(748,1387177408666705940),(749,1049454175321366676),(750,419248647526212509642303481267949611925510),(752,139104395657256),(756,140203907285032),(758,6936898554770341732061924385153049),(759,119998505633616958197014537),(761,31133049903827740552118294),(762,905309846563332239),(763,77077507516134644034158792),(765,1153054010859249824),(766,465557455315002485479525575704118275940377),(767,8892312514568165326888),(768,8892312514568164540425),(769,17181843496),(770,16980516904),(771,623994323614154302249414205480),(772,140752857792552),(773,828762948428464278),(774,31133566403657354145243156),(775,125909048418501),(776,72543961792979406862860329),(802,37480722248671019093557292),(828,29319845686869884097708052),(832,9445881516150320775343),(837,139103322202327),(842,12987503185538090344480),(843,1153061709319733421),(850,38388006895683748143300637),(855,1013423726082072711),(858,16175079577),(862,77380587593332631719485585),(888,37783433305411991298613273),(889,59153221983015825651654621518828519460),(910,1013430876330598560),(913,1153060607928901789),(920,118211326083222),(924,1148518522240155783),(932,9408979020254294057170),(942,3481897),(943,216055242866692),(944,12282208403),(947,222652312633348),(948,224851335888900),(950,1059714759403681237967749455892),(951,12416393268),(952,15237433991081509568534),(954,139102650605702),(955,3547445),(956,29319919505397767626555414),(957,1153061709118447799),(958,12987070831177568067609),(959,213858904293420),(961,213861052039244),(963,14967038078),(964,140753663238328),(969,3514649),(970,3547417),(972,3318043),(974,15570509876),(989,3547433),(993,222657145061452),(994,222105241501740),(996,4132331908230449299472),(1003,14056905428455328612372),(1006,3137847),(1009,3547447),(1012,118211594494087),(1013,10330613570575056158737),(1014,8412278309691410784297),(1015,3252549),(1020,314470925933356879279032705049),(1021,3318087),(1025,532377689077271964643064283161),(1026,3481929),(1027,3514697),(1029,4685981958111276752969),(1030,126035128804232467466305562),(1031,217709342736460),(1032,1878068121400131634),(1033,1896082519909613618),(1037,2924887),(1039,3449175),(1041,3514711),(1043,1032519373351505834276999733268),(1047,874016801191287242530482233353),(1048,237713202851774116047855476780),(1055,3514721),(1060,3416421),(1062,3481957),(1065,255046176679795866753950859272),(1067,3449191),(1068,3481959),(1071,279805582297442758076450619465),(1076,63140865403075486146672815893079564334),(1080,3481969),(1088,4612194980714644938793),(1090,140202833862860),(1091,42207877481547381159018757182532493448),(1095,15570755737),(1099,26296424243129542303227924),(1101,13171547294508356788286),(1111,900799093062967305),(1117,7139687984254185742843306739548164),(1138,6789122479188201226372),(1139,71946229990064425484256049839284043780),(1150,980554901272057160655507292189),(1153,11437553313092724973609),(1172,77380587588826834209931424),(1190,12618036868861838114889),(1191,12618036870511105556559),(1193,2892057),(1194,240188780772654411993527296020),(1196,1720444885033271358),(1199,34156213174253781957345348),(1201,28412966809682178847457288),(1203,3383639),(1207,3383607),(1209,18740379584583234373206036),(1210,3416445),(1212,37783433354953239219109968),(1214,37783433323428041827393568),(1217,14093884498193834369086),(1219,1153061708313116883),(1220,905324690909896839),(1221,12618036865012607426579),(1227,1540282755446104086),(1229,120960373203078),(1230,16846127252),(1231,1153060608935690388),(1232,695760387853662343557095505942),(1235,3383679),(1237,10268893316),(1239,115462211084421),(1241,3121521),(1243,11363757328498918924313),(1245,12416393256),(1246,140204713017564),(1248,17249050720),(1249,17247993952),(1250,1612349146651205702),(1252,17249067132),(1253,17248010364),(1256,3137889),(1258,17114833128),(1259,3121461),(1260,17114521750),(1261,31133049917346786107006998),(1264,1148519072331612310),(1265,15637184552),(1269,15827743316089871400992),(1272,14765711508),(1273,24181209932196912868540424),(1275,13577312605488510771273),(1276,122060220735645),(1277,309521886228302928163606331430),(1278,86321931657268),(1280,886396201694690895436865437737),(1282,17248952444),(1283,14094469967244232998974),(1285,3023207),(1287,1855536379099480096),(1288,3320765255823988736044),(1291,107605761594955099728412677),(1294,139102315061396),(1296,14832746653),(1299,3416373),(1300,29319661129369800717606937),(1302,112713432014995),(1303,140204712984760),(1307,3383655),(1308,2941285),(1309,38387564223370526038982704),(1311,255046176163273525740431646761),(1312,1153061707440586905),(1313,1724940787072499760),(1314,119860861976724),(1319,1391642524783001622),(1320,37783433305389451108917273),(1321,4868332964281059952614886513688712),(1322,3121509),(1325,14020097521897922011165),(1326,8855513638850856026253),(1328,113263187828870),(1329,112713432014996),(1332,14020088513050473963580),(1334,10268876934),(1335,968384431072116881),(1340,14899929238),(1343,15569584152),(1346,84628386433217748785111057),(1347,628941247698974383220416757902),(1348,12415582232),(1350,14161658060),(1352,72845455256526777952116878),(1353,38388006895661207953637405),(1357,14430011540),(1360,1153060607593316540),(1361,3449161),(1363,29319845686892427106058248),(1364,29319919473868721944264712),(1366,38387896201690914952200230),(1367,1896059428487610376),(1368,31133160660864922755940356),(1374,1589839394113216572),(1375,37783433305411993916112928),(1376,37783433305410893599178784),(1380,178676679950412),(1381,8412661166796424061062),(1383,12618144956902162448454),(1384,9335097462319832735945),(1387,38386973855493774584840214),(1389,1661881595122647120),(1391,8560226109437798129797),(1392,24181209932196912868524040),(1393,15385071001762416197637),(1394,100617327853740),(1395,120959769223302),(1397,37782916796576829731733536),(1398,12987016787981905764384),(1400,2535581005434293304408522434519065),(1404,68625127698899583332016240310006505542),(1405,28412966863738020437475350),(1411,1144052859925233888),(1412,8892267488468502978696),(1414,218254266122244),(1416,34155733495824480477560849),(1417,99135717629532080812924953),(1418,1711436586065436741),(1423,12101573072442572193800),(1424,99136086609449551411879961),(1425,1711498158918287452),(1428,217707194990636),(1429,309519165702428384634585186336),(1430,1148555359906676799),(1434,34156213174251582665654304),(1436,34155733486834876428845064),(1440,309519165702432890982991708228),(1441,14093884496544566927454),(1443,8301940165559205372040),(1447,15237402456538739040278),(1452,85768416796697),(1454,12101519029247312207942),(1458,240188780329932554224498057238),(1459,64684246671375854973673606),(1463,1720444884026638387),(1465,250085952787434856848778534932),(1467,11437445226701668032534),(1470,16980353230),(1473,118210789040275),(1474,14430027926),(1475,1153061707439792191),(1476,15369576632),(1478,12416639000),(1479,314474553005990655443782287404),(1480,124825391327875845084078121),(1485,53499136977563338891083814),(1486,2576175538829538314154138227048489),(1487,38388006967746293204910118),(1488,38388006967746293205008422),(1490,34156213174254881670037540),(1492,14765236371),(1494,1130507972356915350),(1496,6247616059698610531864942471454761),(1506,8781474434586324025489),(1508,532377689667644336195435233305),(1510,16175112417),(1515,4685981958111478079561),(1521,17114554525),(1523,9372026932528314458153),(1525,138551150108828),(1527,1153061709118161007),(1528,37782510923150869070585881),(1529,1612349146651205670),(1532,1135030266232430748),(1533,108202661339699891323461673),(1535,8781650092566125265041),(1538,38387564200851427920691238),(1541,118209782145156),(1542,1261025489527685125),(1544,131951059410985),(1545,1153060608466002139),(1546,1720444885033402430),(1551,16980385976),(1556,463918594066161671),(1558,1153060608666992797),(1561,15385147566807594008612),(1564,31131979875570177766735876),(1566,1787959290313760772),(1567,108203546837467422882455593),(1568,1837530776884428881),(1569,13577312605488041173069),(1571,10330361346456203501573),(1572,13208364209366676987945),(1574,1022615853111144877463259627542),(1575,3023129),(1577,4685981949314176983048),(1579,12987079838376621506589),(1580,9445872502354197823694),(1581,10804756496),(1587,13208332683067693391913),(1589,13134545706772720951337),(1593,13208440776058035019846),(1594,11437373169107428777991),(1595,62871559003799854209179781),(1599,13134644792563942072388),(1600,14020097521898996146236),(1605,51177326549277879107529656045695811590),(1607,1153061709319749815),(1608,17114521783),(1609,14429184023),(1610,15975128093302922223652),(1612,13208377720165357707305),(1614,1603340847884836932),(1618,12101424440460527869977),(1620,14020088513049668231213),(1622,1004420926618452022),(1624,1819487788119474205),(1629,14508622630532926236950536),(1630,14508622630536774728974344),(1632,1720444884026351671),(1633,9298167939327006572692),(1637,15053106167432971141196),(1638,968389382095954055),(1641,1932097572630560800),(1642,31133566412661804285370376),(1645,124826276857168573564903465),(1647,89464311009554755215458329),(1649,13208364209366677250121),(1652,1026936177184374916),(1653,14967038156),(1656,140204713017532),(1657,38388006895682650913603616),(1658,2941239),(1659,1824027674583752780),(1660,1783495277937418316),(1663,17114734824),(1664,13577366650332836921392),(1673,981902929958609095),(1678,118207634522244),(1679,1711436585126076507),(1680,118211594543305),(1683,8892375589155761168519),(1690,115154353777909426801123369),(1691,999917328266616967),(1693,38387896273767753061204000),(1694,1720444885033402462),(1695,3984960646211910934569),(1696,8892267488468502978700),(1702,16980517096),(1705,140203907653857),(1706,51509674068472335329081600336944316420),(1707,14429642806),(1712,15101305038),(1713,1144052860663316671),(1714,12986944728737324933137),(1716,905324690909896837),(1718,17114603704),(1723,123709488251033),(1724,255044968012293734397047472136),(1726,38388006895661207014055961),(1727,1603411766384828484),(1729,38388006895683748747452445),(1733,37780887443024900887027720),(1735,8486470663288422318214),(1737,10537312390),(1738,101165338599559),(1740,14093884491596093440062),(1742,66796730625444760787353622),(1745,828750302635262087),(1746,37178048044889095121666070),(1747,8560226112736668483719),(1749,58491711198744486430295583891032055828),(1754,100615448576132),(1755,12282159236),(1760,1842020078028251140),(1762,33249260510085932839911446),(1763,1544791303614152742),(1770,1855527031841275912),(1773,828762948696596519),(1774,1603340847884836900),(1775,4612122917624860639254),(1780,12987070831176628543513),(1782,84628017354219986402648089),(1784,120959769223301),(1788,17114521753),(1792,255046176679795871702692831273),(1793,125908175888532),(1794,10920801280799883427865),(1797,1139548160517439645),(1798,140204713058479),(1800,17181745353),(1801,118211594543254),(1803,17114734793),(1807,14094540948),(1810,140202162643094),(1813,15101255833),(1815,1724939137335443526),(1817,125909182554260),(1818,17114661089),(1820,14899929286),(1822,14899929223),(1824,16175136993),(1826,118211594215559),(1827,240188780329932570168020672537),(1830,17114603677),(1832,279805582297442755326731616278),(1834,139103590686868),(1838,17181843657),(1839,1387141674270367764),(1841,12987016787982039588881),(1852,7932955736241568268423),(1859,4501446954581060010003),(1860,139103590686908),(1861,140754468610253),(1862,31133566345106709893292054),(1864,1153061707440586897),(1869,38387453493361538668937248),(1870,16980517065),(1877,125908847091913),(1884,17114833080),(1885,139104396050616),(1886,106390084321065883868069917),(1887,1013411083510292628),(1888,887310291930628229),(1890,125907571761305),(1892,936859236700397701),(1893,833265992460468247),(1894,14429642884),(1896,38386715538020300621275180),(1898,59243416400319521383055493),(1899,8781650092015966797969),(1902,1148541613527793821),(1903,123709689569481),(1904,9445881522748464226476),(1907,1035942826683719814),(1908,14020088513049064284205),(1909,15385147558008279416877),(1911,107599010140683813456879657),(1912,31133566520765789206003734),(1915,4612194980714175078429),(1916,10330613552982870097937),(1918,125908511432852),(1919,2250741493063529701382),(1923,14093884498193632993367),(1925,29319919442341872734969864),(1931,76171182117838041390915780),(1934,139103321907353),(1935,16980443361),(1939,1153045214430617760),(1943,693269394247027544480156811270),(1944,1540282755445891091),(1945,12618036865013211799574),(1948,1396163716931960851),(1949,3854113441943198152676959230550089),(1954,140204713033950),(1955,99143871148959455724503044),(1956,314473646385412920766806753312),(1959,14093884491596093415511),(1960,38386900045993434027507756),(1961,123709689569425),(1962,124809335308436),(1970,10920981420936486133777),(1971,4686022490505305563183),(1972,11363649242107862130708),(1974,3542193746400837730332),(1978,1783478785128718412),(1980,120959769190533),(1981,990906280721301637),(1982,11437373172956055117849),(1984,10920927384338698674184),(1986,11437445230550093045801),(1988,37783101318059662709833774),(1990,89767428043307229095829545),(1991,38387195256937462955900969),(1992,12101528030949210136644),(1994,15237433991081509568537),(1995,103367843486942513972305945),(1998,15385134050510213914643),(1999,11474446833129337110566),(2001,1013431975908999325),(2005,124826276812127629019258942),(2006,31131795439656287464644612),(2009,34156250045217882449068076),(2010,17181368473),(2011,33249260523574189116170278),(2012,37783101291044110716018729),(2015,123709152592029),(2018,108211479504872670568833097),(2019,38388006954235494054682697),(2020,12987079838376689066064),(2022,34156176249234388490338350),(2023,10367565622014466637846),(2026,1711436585126035507),(2027,14093884496543895789647),(2028,12618144960200965808201),(2029,7261357683376656163557300047781892),(2032,13577312604388260651025),(2033,1711436585126060123),(2035,1711436585125765173),(2038,14093884498193834369118),(2044,1787976884513071108),(2045,12987016787982040137801),(2049,123625283051928447866822660),(2050,1012738319093439253095324467204),(2052,10920981420936351916049),(2053,11363433064927097757716),(2057,13208364209364596613161),(2071,15385147558008749203492),(2072,1878099459092267090),(2077,12819292332),(2079,17114587340),(2083,1153060609606402205),(2084,13577375657532561162287),(2085,9408771817283475685518),(2086,15100813340),(2087,123622995624112820179902484),(2090,12655038453846748413990),(2092,3800421130838347137049),(2095,125908712800453),(2096,1967628966458616865710637108477956),(2097,15975344272682642743337),(2098,1715938534814793778),(2099,115465993148859566883962927),(2100,34155954870289456265691158),(2101,140204511453359),(2102,139104328884372),(2106,70126184003803232857030790),(2108,108203546837467422882717769),(2109,3209972179399069605907),(2111,17114734821),(2112,314470925933311839435676106760),(2114,13154803860),(2116,12987016787981905371153),(2119,24181209932196912868540433),(2120,140200014921881),(2124,13577312605487772336145),(2129,28412966742131483441569812),(2130,10330568516987066195975),(2131,2576175537922622588514282166984740),(2132,1932095923027591238),(2135,1022594089789506730268404990039),(2137,1049438775446929462),(2138,1153061709319626942),(2141,16980516916),(2142,16980336836),(2143,623994323909329235073845215428),(2148,18135842811238431282331656),(2151,7637857358011517993096),(2153,37783433282871452972195881),(2155,93997782959210404992327709),(2158,1153045214430617801),(2159,828762947488784520),(2160,100616052613256),(2161,232759023736076107084845989908),(2162,314470925933343354736255344681),(2163,69217718359799633061617718),(2165,950363987329343654),(2169,109958746873937),(2170,1769943792292634630),(2171,1017935026518900883),(2172,886403455692533120557702897705),(2174,9335097446374094913608),(2176,3468379716618840866835),(2179,628928550730809070446285496345),(2180,631425892784452860511542124566),(2182,1130507972356915223),(2186,26296350433634148407255060),(2189,3800421130838347161625),(2190,3800421132487614603289),(2192,9445746397716005118153),(2198,12618036865012607639574),(2200,14093884498192760496175),(2201,8486204919017993150497),(2202,12987016787980898795549),(2203,12986944719391476154397),(2205,12987070831176427577376),(2206,77380587507722451853688860),(2207,108211847827263496127111200),(2208,139101711081625),(2210,1044949476249747465),(2214,13208377720165559361615),(2216,93695551441256352915464217),(2218,119860794826897),(2219,123323420617480157859676189),(2220,983009019209883096316450643986),(2221,15052980062794308763721),(2223,1842001386330562566),(2225,13208364209366274596947),(2228,1085493419445952708),(2229,1044949476249731207),(2233,12618036868861837647879),(2237,8855473093254566387799),(2239,31133049917338539434254358),(2241,31133566403653505653219348),(2242,3579060206902842753046),(2244,14430118095),(2247,11363757328497979400217),(2249,14020088508101261893661),(2251,123709756727446),(2254,8560226109435851899015),(2258,16980517093),(2260,17181122612),(2264,940928126220081600452744232982),(2271,38388006895679900456771609),(2275,1787969185918369801),(2277,14020097521898996146268),(2284,596756318056275521535634677900),(2285,14899970263),(2290,16175079625),(2296,38387896287281848330412073),(2304,125909182669001),(2307,33249260523575288963399721),(2315,100615851286676),(2317,12986944728737727979552),(2318,13577366650331427348521),(2322,855785096552194183),(2323,283758665985802284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df400581351c25 0x1d6426e8221020e 0x426686e10dc6 0x246c49280750256) (w 0x248400280231c56 0x1648b80051bf2 0x2232011c4db160d 0x1ba42e191cb080a)) (q (w 0x10e021890c80eb 0x34843ba8b7d0439 0x14083c4cd0fd2 0x1406880050046) (w 0x464c15482748047 0x1f6c44c832d065e 0x294421587770dda 0x39451088d5136e))) (q (q (w 0x148c1728efd1d56 0x26dc4eb8476826b 0x38e430384e082df 0x5bc46a817d1442) (w 0x248c09a891d0c6a 0x133437185111236 0x38d4392804505be 0x1426d802313aa)) (q (w 0x173c483402385ca 0x5be2e788bc826b 0x248400280230269 0xb942358c488047) (w 0x15942e083ec826b 0x1f7c7cf83bd10b2 0x1994172840d16ee 0xf1c61e417d844e)))) (q (q (q (w 0x1f1459487fb02fa 0xea41d382e52016 0x2dda0bec66506ca 0x8864b78cdb1926) (w 0x3bf40be8d9311c1 0x13ac09a89410c4a 0x1f3426687e90cca 0x5f600089450442)) (q (w 0x3bc4f88a2111c1 0x1334690817d01ca 0x5f649081071296 0x140be81071199) (w 0x90c370417d8046 0x5f6011817d1386 0x237469087e914c1 0x13341728947079a))) (q (q (w 0xe6c67b8f9e8487 0x1c1c18487c50c76 0x3d9c44687cd074e 0x1ba4110836521a6) (w 0x249411382e50cca 0x91649080010486 0x3ee446d8d211441 0x133477e89f10486)) (q (w 0x91407280ef0002 0x8c0028921008a 0x296c45c424382fa 0x8842d1888d1b26) (w 0x23247dc88c71dfa 0x248412188cf0002 0x90e0be8023000a 0x168c4db8d9311b1))))) (q (q (q (q (w 0x88449a87cd1dfa 0x34449b893b1f72 0x2e22068c2e50002 0x3444904221849a) (w 0x3ee411088c681a3 0x5f412180d11192 0x1449080230002 0x41c49140d1864a)) (q (w 0x1c0c2c783da820f 0x7d431a832a82fb 0x344a110c6e9123a 0x2e14121c2f721ee) (w 0x387c1e88c0b0016 0x8840728a9b13e2 0x5f42e48043199a 0x24841b784eb0002))) (q (q (w 0x41c49284cd081a 0x12ec56f404387be 0x18941e980211822 0x156c7178fec8043) (w 0x1994281850107ba 0x1140688042820f 0x932021c023000a 0x3a32068cb891922)) (q (w 0x244c4a28941017a 0x27e446e40bd8002 0x5f649e8ef70b12 0x220465689f90805) (w 0x40be891d1f72 0xb44908725017a 0x333453040bd81a2 0x220416f84cd073a)))) (q (q (q (w 0x34405e891d1246 0x10c45f8921005a 0x1f5a011c0050046 0x2fc31a830105fe) (w 0xdbc48e80752396 0x3042016c921124a 0x14c12a84330962 0x7b442e839f0f76)) (q (w 0x194c2e085e70be2 0x10e1e5866515a2 0x846bb86d3052d 0x10f41e580430eb2) (w 0x241c113807b0b02 0x19947628e110c4a 0x861b78921124a 0x4d460880e514dd))) (q (q (w 0x10e4908665240e 0x1d64568c112131 0x246c1ea886b029e 0x4dc49086651e3a) (w 0x2474021890706ae 0x15c41b789250042 0x10c01689228087 0x52420685710042)) (q (w 0x27240bf89228043 0x3ee400f8906805b 0x84023891d005a 0x15c4000892106de) (w 0x1602280050046 0x2a6c766860f14f1 0x57c2ab401f8b52 0x248c1e688d5003e)))))) (q (q (q (q (q (w 0x241a010c2e50c0a 0x135c01080238942 0x2f3445f891b124a 0xb630289228043) (w 0x7240e880c91159 0x33a40f482d906d2 0x245c07280e901e2 0x132c4084043899a)) (q (w 0x55c249878d0972 0x37416c8c3d0cf2 0x64c24185c305ca 0x2f63748f6702c2) (w 0x4624054846d1535 0x34667584870aae 0x10e40d280ff0331 0x22b416b80d1086e))) (q (q (w 0x10c05e81c903a2 0x245c49283cd11aa 0xdbc17280450a22 0x247426b86e3000a) (w 0x8c0028021005a 0xd9a010c00509ae 0x1564002802109ae 0x1d7411d4021800a)) (q (w 0xf0c14087911f5a 0x432465e815d16e6 0x8e03481f50776 0x10e46a8b5901de) (w 0x363c06882950189 0x7240e88d57115a 0x22b205ec4cd0002 0x39424d82630286)))) (q (q (q (w 0x248c05e833f1006 0xa944838043009e 0x143498045123a 0x84000891f124a) (w 0x13e2668917117e 0x363c14a80c50725 0x7445ac8d57115a 0xc9426680010392)) (q (w 0xcfc072801e817b 0x35341268923017a 0x114027861f0dc6 0x8449280050d26) (w 0x68200fc917117e 0x4144f8404f8a8e 0x552062c0e501de 0x169c3ea8a790f26))) (q (q (w 0x72446a821d231e 0x39e2068c8bf018a 0x391417186d91ac6 0x17441df8acb2306) (w 0x31406885491f7e 0x17ec126804f1246 0x247437081f5099a 0xfcc5e687570b92)) (q (w 0x247c034801f1236 0x140008917117e 0xcf4712401f8042 0x13e3a586e1072a) (w 0x246c07280bd0045 0x93402785f7148a 0x247426686e1038e 0x245c45f891f20fe))))) (q (q (q (q (w 0x4010801f0e96 0x28b4675401f800a 0x1504766800b14f2 0xf343f48d2111aa) (w 0x173c266890705ca 0x1a4c2068925062e 0x28b41214021800a 0x26bc0058b831752)) (q (w 0x7d46668d7d11aa 0x1b8c2e4891d049a 0x18ac000800f099a 0x842068693062e) (w 0xf7c00f8005124a 0x18ac67f88bf003e 0x143a00fc005003e 0x187c17840219376))) (q (q (w 0x247c3a88d4d16fa 0x1344183404f8002 0xb940278923073a 0xd6a027c001123e) (w 0x241c1ab90e1036e 0x387c0728103009e 0xa547098ceb07ba 0x842668a79170a)) (q (w 0x8649281310002 0x13e22d86bf1559 0x15c4010cdf90041 0x216c67b89ea817b) (w 0x28043e280b70172 0x3e341bf87c904ae 0x24740fa80111f1e 0x160421e843f0106)))) (q (q (q (w 0x89c7b390d300f6 0x448f80bd05ca 0x1a4c18b89250dd2 0x223a041c021081a) (w 0x20c48340b78c56 0x841ef8021016e 0x7c010862b19fe 0x3b42002c045000a)) (q (w 0x225c3e6863d08de 0x14bc29b89b70162 0xe1c17286e901de 0x28dc1b68af8803f) (w 0x10b2010c3e30cca 0x228c5348fe720ce 0x2164446884710d6 0x170c010850b0ad2))) (q (q (w 0x18d4374880b20f2 0x41e451c8eee808b 0x112c223895e8107 0x253a058c53b0886) (w 0x114428f86c11046 0x3da205cc56307d2 0x1e2c51389a716de 0x440440791590f1a)) (q (w 0x2c40e680ef0a66 0x40c440e40bd8ac6 0x3df43ee8c14818b 0x147c36090a881a3) (w 0x3761f4856908a2 0x41624b8adb1885 0x3d44768866d01a1 0x3461c2837f0ad2))))))) (q (q (q (q (q (q (w 0x269c4ac82ad244d 0x125412f41358ace 0x1ba450892271f12 0x5641818e04826f) (w 0x50e03487950f76 0x394420e81510ed9 0x54608f83e30932 0x164421a915f0815)) (q (w 0x14ac08f85610b26 0x3eca0aacc290a62 0x36944bc415f86fe 0x31fa0bec49f03a2) (w 0x1e344248ae3078a 0x21a20bfc63502ae 0x19a47d988950dda 0x18d464e895f109a))) (q (q (w 0x41a40bf41998b86 0xbbc4278c9c82ff 0x18d40bf80e90032 0xc0c6194019a0d2) (w 0x18d415c8aeb1072 0x124450741a1892e 0x14c400c41b785d6 0x17ac7ce8d548033)) (q (w 0xcbc02c80570026 0x34f44ba86e905ca 0x32427987e6843b 0x176402980690756) (w 0x254c6b240c982b2 0x74457042218fd6 0x11141ae423b8936 0x25d44b388051086)))) (q (q (q (w 0x1e2c3c88795144e 0x28dc7ed42438f1a 0x1e2c36381f303de 0x72c1cb8d8b2192) (w 0x9161c380ef00d2 0x25f41c284651421 0x47c88a81571bbe 0xe9c1d485630dd2)) (q (w 0x208c8b9425fa37e 0x1f146aa87670fc2 0x13444687cd00ae 0x1ba417280f101d2) (w 0x46fc1d383a90ac6 0x3704337843484c7 0x81c5588963214e 0x7d40e8806312fa))) (q (q (w 0x2842103c5630dd2 0x11941bf82c3026a 0x3be48648cbd0f16 0xd8a13ac06303a2) (w 0x1eec4d3813508e2 0xdfc61c82570f62 0x25f413a80f1040e 0x7d40e8806320f6)) (q (w 0x170c37481f90ac6 0x265c31f8c8a826b 0x259c6358ddd22e6 0x1e343c58a271092) (w 0xb1c61c420783ea 0x10d48af895484eb 0x114a140c4930886 0xa563a783b906c2))))) (q (q (q (q (w 0x289c4b3912d060d 0xa5e0ac878d0f16 0x1a8409d86671591 0x26cc90e42a58d46) (w 0x2af442f42ad8a4a 0x13a15cc4990b32 0x13e17283e3044e 0x19c1f18b911ba9)) (q (w 0x5c72f42c38936 0x20243dd877704ae 0x48c1f18227083a 0x7cc8178800802f) (w 0x3dd43f78ff9082a 0x156c15c42c789de 0x1f7448142d9862a 0x33d45bb42dfa262))) (q (q (w 0x126c6bc42ef9402 0xed4443406780ce 0x1124114818a85e3 0x7d46358ddd04aa) (w 0xf5c25f418b9092 0x25410280c10062 0x142018c2d30196 0x3ec86f40519b2a)) (q (w 0x2561a981df1d7e 0xa52065c3e308c5 0x14d456040fb8afa 0x3bfc1844205870e) (w 0x439c4884255860a 0x238c5eb88d6852b 0x2492169c8df11ba 0xbfe48d82f7a2f6)))) (q (q (q (w 0xc0600080051232 0x4181d17b1235 0x37b408f8fce862b 0x2ce435f882e862f) (w 0x3bc00f81608643 0x22fa00fc6e9070e 0xf8c7a28663062e 0x394408f88be82c3)) (q (w 0x241c1b781610ab6 0x58600289191242 0xee422690b516f9 0x162c5be844c862f) (w 0x418b81608657 0x22fa0b0c3010e8a 0x5860b0832d839a 0x156c41b86950b99))) (q (q (w 0x1bd43a28e51189a 0xee4195433d87c6 0xcf408f88d3227a 0x22e446f87450e4a) (w 0x1448c800111ba 0xc040b088b916b2 0x1f0c6588a2882c3 0x210c19791350456)) (q (w 0x1e54057906912de 0xb946f6811f0f16 0xc5c484432b839a 0x24b446088d70656) (w 0x1d1400081611256 0x58600289190602 0x1a5c3f0852919a5 0x46c1d283b31f0a)))))) (q (q (q (q (q (w 0x1d1437085431376 0x241c24c81610602 0x30218bc92106de 0xa3414c8b1f00a6) (w 0x1f7c5be8cf1100a 0xecc7c286970caa 0x150c4dd811b074a 0x241c45683e30dc2)) (q (w 0x7240e78921123e 0xc043a28001062e 0x2354002891902c2 0xc043a281611f6a) (w 0x2462060c91b122e 0x2fc4491411b800a 0x3262146c8bf02c3 0x20dc7c48551146e))) (q (q (w 0x1afc376891d0ac2 0x6e459582b90b42 0xe1c29a820515d6 0xdbc1f184991246) (w 0x142146c28d0533 0x2aba028c0871376 0x11dc0b4889300a6 0xb1c72f863b01ca)) (q (w 0x28fc8bf84d1022a 0xe1c29a82b900a2 0xf8c45f8923115a 0x7240e681cf06de) (w 0x30408d8499051a 0x11f2043c92105ca 0x12640e68de90642 0x241a146c53507c6)))) (q (q (q (w 0x11e45764087810e 0x23244a280ef0a6a 0x1a457042c78002 0xc941468922862f) (w 0x21c415585f0851b 0x15847c48fb3146e 0x18f431d8837107a 0x168415c86bf0dda)) (q (w 0x14d410281b915d6 0xf8c14688cd070e 0x24841968499058e 0x816060811b010e) (w 0xa36060811b0532 0xe1c29a86d105b1 0xa340e489232122 0x21c180800106de))) (q (q (w 0x248406082050236 0x21e48d891711aa 0xbf2060c5631249 0x25cc3ca82a91086) (w 0x37b41be83832146 0x8160778a29023e 0xc2a02ec1f300b9 0x1ddc099815d04a2)) (q (w 0x455c42188370f2a 0x3bc871805d1b82 0x816102890684a3 0xbf2146c4db14fd) (w 0x20dc1d483a72016 0xa6666d90e50f9a 0xcbc079900322ad 0x3e7c82a8299106e))))) (q (q (q (q (w 0x89c172892519b6 0x241c060836f051a 0x21c08d80c1040a 0x14445640c19242) (w 0x8160e488bf00a3 0x31d479c841f04a9 0x3e7c3e683a9074e 0xb941138cdb21ca)) (q (w 0x158c102890704ab 0x73c1b78921124a 0x30608d80c1039a 0x1b7475c824d09b5) (w 0x136c36e42058e8a 0x1d7422782568533 0x1f4c79c8c7510a2 0x2ec40fa90d709aa))) (q (q (w 0x136c113891d0b86 0x248c70886f513aa 0x10341b789211392 0x21c060890705ca) (w 0x1b0c0d440c18236 0x6a62cd8d3b1086 0x170c0d4852d0179 0x158c0db866501de)) (q (w 0x191416290488353 0x125c296843b10e2 0x366474d80c71146 0x413c8ab40c78cca) (w 0x4cc154c78b106e 0x6a406392270446 0x9440db837d0706 0x3bc492891f0ac6)))) (q (q (q (w 0xc9400089210b9e 0x3d3c3798b42818f 0x269c426914d1932 0x170c3e687d3146e) (w 0x87c09483468353 0x215c0358bf3001a 0x229c45083eb0f76 0xb9c1748b4308a2)) (q (w 0x3da480582e30d86 0x4a60fa81a90cca 0x1eec0c582c900d5 0x1144453889f07d6) (w 0xc1436182e71686 0x1672035c1f50352 0x215c16288370a26 0x30e45f98fb70266))) (q (q (w 0xdf41c1818d030a 0x4a407580f300d6 0x247445f86650ac6 0x2e3449089251712) (w 0x31c2e7840d06de 0x42d418980d880d7 0x27241dc8c8f0912 0x22b2035c06b1246)) (q (w 0x7340e788bf029e 0x21c060806b018f 0x2fc4483406b8236 0x36602388be8183) (w 0x2484060828d0fda 0x46c0358087070e 0x1e3441c82da8183 0x24842e7842b0253)))))))) (q (q (q (q (q (q (q (w 0x295423b413381de 0x2e2448e86351dde 0x24841b78b8d051a 0x1ac08d80870266) (w 0x21c06080c70182 0x104a035c91b11aa 0x270c48b890709a6 0x1ac2c78923000a)) (q (w 0x248c60f8149049a 0x199c2b5408780d6 0x7c27b8833098e 0xa5c2f78f330652) (w 0x47c48b891f07c6 0x397c3e68967112e 0x163c000838701de 0x46c0438921120e))) (q (q (w 0x7bc25a401f80d6 0x574864878d0f16 0xdec62c8f270392 0x13742eb80691826) (w 0x245c48f892106aa 0x270c2a38c1f0dba 0x21e2c780011246 0x278c1fb80451249)) (q (w 0xd54371845f1ada 0x245c022c001123e 0x306077811b010e 0x62440483bf0039) (w 0xc5c65280db03e6 0x203c2458f53161a 0x159c29485370b6e 0x202c62983e70ab6)))) (q (q (q (w 0xa5c08e811907c6 0x761c380ef00d2 0x1d3407a8f531d21 0x22b40f0801d124a) (w 0x245c48f83e3048a 0x46c04380010182 0x1ac00f892101de 0x249412a8920803b)) (q (w 0x16fc2ad8e8b110a 0x241c45f81650b72 0x151c60f906d0a22 0x1449189c31232) (w 0x260a00fc36f0b1e 0x21e33289a70652 0x330438485691f11 0x269c44c8fed1e9e))) (q (q (w 0x3d9c18387cd0eee 0x306374866505ca 0x31e1b780051232 0x77c0b8812702d5) (w 0x35b449280c701ca 0x31e45f83870a22 0x3ac07983a711cd 0x30422b8f6710ba)) (q (w 0xf8c1c386e921f2 0x2e1c80940db844e 0x3ae4b78a371f0a 0x26ac0b484a9011d) (w 0x23e0ef8a410d5e 0x11ec1ec898709c9 0x15e43a68a41011e 0x397c0728e33087a))))) (q (q (q (q (w 0x1d3407a80eb0f9a 0x3ee448e80db124a 0x245c1f18387018e 0x22fc1b780051232) (w 0x7c483806b003a 0x305200fc06b003a 0x30441d2849d1486 0x29b40379225115a)) (q (w 0x248c0ef8ebf21c2 0x249433280951e3a 0x2e34490836f1ada 0x248400f88bf122e) (w 0x2d0a00ec06b003a 0x247c4928827113e 0x1d2405686e7123a 0x67c7bd811301ae))) (q (q (w 0x16d40b2855b06d6 0x136c0708edf0b7e 0x41b436e80e50c4a 0x44908547183e) (w 0x1ac4918753000a 0x3bc060401f803a 0x2fc278406f870e 0x38d4492806f117e)) (q (w 0x241c000891f070e 0x248400284db1232 0x47c527406f881a 0x23e17282271cbe) (w 0x2560fa821b1ddd 0x3bc1b7808f120d 0x3bdc278408f870e 0x103404780ad917e)))) (q (q (q (w 0x1be490806f0236 0x14a449285ad0851 0x4941e78e351dbe 0x448f86252402) (w 0x2472047c0ef0292 0x448f808f012a 0x1bc2e7840d015a 0x7c035801d1242)) (q (w 0x417f401d91aa 0xecc5f7401f9232 0x1264626886b0d3a 0xbd2035c6f507c6) (w 0x45408f890706aa 0x1a5c31980a100d6 0x245c4918555137a 0xdbc00f89c91236))) (q (q (w 0x7e0028919003a 0x1ae85e808d0879 0x3f2421e85090161 0xf74218848b094a) (w 0x24742e180b91b8a 0x22b4261806b079e 0x47c06f88371cc6 0x199449182330302)) (q (w 0x249403c828d0ac6 0x241c2aa89d515ce 0x173c1b7891b1246 0x246400e801f09b6) (w 0x28dc7e2401f800a 0x241c3ff8ee112ce 0x1be1f1911d194a 0x1bc45f8103133d)))))) (q (q (q (q (q (w 0x15542e686970ab6 0x248c17b84991396 0x246c48b917b123e 0x1448c801d0002) (w 0xac4035406f803e 0x21ac6358075077e 0x414096406b908e 0x3d3c5a180bd0d86)) (q (w 0x1ac51b89a718e6 0x158c06e81a90a72 0x7d42e189230cca 0x8fc36b873880d7) (w 0x1bd41029047007a 0x52403589cb124a 0x448f891b1232 0x98448e8ae7000a))) (q (q (w 0x155400f806f00aa 0x22fa00fc01d1246 0x1bc491801f2282 0xafa00fc921003a) (w 0xb3c1f880a514ba 0x7641d9817904fa 0xf60ec80970146 0x13a40148031014d)) (q (w 0x7645d4800b028e 0xd3a014c03d1b26 0x3c5a02ac0930062 0xf3c21984e10da6) (w 0x19e4245916a80d7 0xf3c25680e51b26 0x132400a875e80df 0x2a8c4a687a91f22)))) (q (q (q (w 0x20dc41d89670076 0xf8c554859f006a 0x16f407c40158932 0x98201ac10303ae) (w 0x40c90b403b9be2 0x138c6f881fa811f 0x66c49440958206 0x1d4c14c84d3084a)) (q (w 0x3c9c62c4097a0da 0x153c7448c130336 0x1c8c26e40a18ea6 0x41b404b8f1f0142) (w 0x7c49187530002 0x145c558401f803a 0xb9408f8f970026 0x2b22009c5631e62))) (q (q (w 0x3e4434e813b162a 0x159c1f186650dd2 0x1ffc446880b0ad2 0x3db4385409790d6) (w 0x223404b849501a2 0x159c1f186e9010e 0x46a043c80b0ad2 0x4c48340a1862a)) (q (w 0x25d440f883f088a 0x228445287950eee 0x158c78388a7113e 0x246c33285cf0dd2) (w 0x46c00f80a106de 0x2860e8908e8027 0x2f8c5d4827b0051 0x7c381801d000a))))) (q (q (q (q (w 0x2d9c0e240298292 0xf40d583b32096 0xe945a740a78152 0x10740bb87ff0386) (w 0x2a4053805304f6 0x288401440a7864a 0x87c4568c5b014e 0xf8c24c85f30142)) (q (w 0x47c17b891717c6 0x4002832505ca 0x741b781490302 0x282014c11b0ab6) (w 0x3422a40a187c6 0x10d405081151b82 0x7440328aa70a62 0x361aa83e3003e))) (q (q (w 0x8e427e8d9300a9 0x266a02ac27b120e 0xee402a90eb007a 0x1d8413d835517c6) (w 0x65c1f8403d920e 0x6ac0e1817904fa 0x9ec01e8a210152 0x1d8400688ad18b6)) (q (w 0xbdc48b89070772 0xdbc38181810002 0x15742ad801d003e 0x43cc014811b0ac2) (w 0x208c4028150801b 0xf8c08f84f71042 0x5600a8e508053 0x162c16081bb14a5)))) (q (q (q (w 0x15401e82a50692 0x3fec29485310a56 0x259c4028871106e 0xd5448b87031042) (w 0x241c3b0827b0772 0x11540868030807b 0xf427b811505ea 0xd54456876104f6)) (q (w 0x5448381c903a2 0xbdc48b83e30052 0x4c1b7800d0002 0x43cc00e801f0236) (w 0x5540d08678801b 0x24741df82730332 0x2b9c03c806b085e 0x15842ae84db0e06))) (q (q (w 0x562e78907023e 0x3a448e81a11561 0x154c33c806f01e2 0x1c0c1ee80150a52) (w 0x241c08f855d09b6 0x3940bf40298b9e 0x10f4176891d087e 0x5403c83f500d6)) (q (w 0x136c206870315ce 0x173c483811f0aba 0x25d47758340802b 0x3c448e87e30eee) (w 0x19e403788431072 0x5429485532112 0x1c0c01490590456 0x241c08f82e509b6))))))) (q (q (q (q (q (q (w 0x7444928be30b9e 0x21403c800a802b 0x41d41fa8a208053 0x1dc014806b085e) (w 0xa626d8001079e 0xac421e84a51b4d 0x433c0cb904a8063 0x2b9c51080a90356)) (q (w 0x22b462d808b0062 0x52018cbe30302 0x136c4928031093e 0x74400c817c802b) (w 0x47c20680310c6a 0x131c8328d1e8033 0x170c31a80190dd6 0x2494483891d05ca))) (q (q (w 0x136c2e78029002a 0xdbc3818005001a 0x46c00e801f0026 0x282c159400d9236) (w 0x457c8ad4013a29a 0x108411691850ef2 0x248200ac2e5023e 0x474586400d801a)) (q (w 0x1c1c7ea84f5078e 0x164c0de8b291f12 0x17f200cc55d05b6 0x487400c8ffb0a62) (w 0xbac43a883d1316 0x1e543bb897512ce 0x20043ff8807100a 0x1a459084b31012)))) (q (q (q (w 0xdbc48b83e30932 0x66006811b003e 0x364c06a808d1159 0x28842a984ad01ca) (w 0x24741e7803b0a52 0xc63818129099e 0x1e643b38173019d 0xf1c0de84230f8a)) (q (w 0x289c4ba8eeb10e2 0x13b43ed87df0fc2 0x47c88d8c2922a2 0xee40a6403d85ca) (w 0x1564928907115a 0x158c2ca8593007a 0x60400080050aba 0xc40e881c906de))) (q (q (w 0xf600e801f0236 0x1c9412783db1239 0x57a035c36f0e06 0x11642f88525088a) (w 0x131c446883710b2 0x1f7c36084c50d8a 0x454457d8f950fb6 0x154172811f044e)) (q (w 0x4002803d00d6 0xc40e881c906de 0x7c006811b0032 0x2a9a006c91b003a) (w 0x456a00cc5310926 0x1a46bc81b904ca 0x99489f84348063 0xf63c6883910aa))))) (q (q (q (q (w 0x22fa006c00d1241 0x740068511006a 0x1ae00688be80ab 0xe141d690631011) (w 0x14c00b8b1f0966 0xb948bf811502d2 0x6040eb9217120e 0x45ec1b783e30932)) (q (w 0x740358103122e 0x3448d801f1232 0x5e0008055000a 0x22fc0819217120d) (w 0xdbc06c891d1f72 0x7c0068055002e 0x2492006c921003a 0x245c04380179c9a))) (q (q (w 0x163c00f818106de 0x15608d801d001a 0x246400f8045120e 0x1160068917000a) (w 0x1ae45f851103c9 0x11600e800d008a 0x1ddc4ba85dd1fcd 0x4644048801026e)) (q (w 0x329415684b30066 0x26c245800b2102 0x159c826891d0b6e 0x20c4058c530ab6) (w 0x43c2a481810dd2 0x5c1b783e300d2 0x740028919122e 0x154022800d003e)))) (q (q (q (w 0x3e2443589f68067 0x28dc16483a71062 0x2e7422b85670ad2 0x19942348f6721f2) (w 0x5c1f182270dd2 0x79200bc36f0b1e 0x5c48388bf171a 0x1140198919122e)) (q (w 0x74006801f000a 0x122c05d8fbe802f 0x15347d1871d151a 0x1994044855b03b6) (w 0x247c49285c30c6a 0x15240008907123a 0x173c0148e35081a 0x1c0c00e800509b6))) (q (q (w 0xa600b800d003e 0x3b742ad824f1249 0x402445681e7091e 0x7d477788510f76) (w 0xec00f836f123a 0x342a480170052 0x25445f4029803a 0xec48e8fb9120e)) (q (w 0x152400f836f00d6 0xa400b801d001a 0x159427f400d9242 0x24c29385fe802f) (w 0x3d548b4401d80fa 0xee4106843d20be 0x1b7a00fc74b044a 0x3834823402986aa)))))) (q (q (q (q (q (w 0xc7c2f687708067 0x245a01dc56312ce 0x281436e40459cba 0xb6016800c80ab) (w 0x1f343f188a50439 0x209440e88230f16 0x3d9c08f8f970076 0x241c2b183e300d7)) (q (w 0x1ba4000891b123e 0x3426b80290236 0x9ac584824a80df 0x7b425e82d70092) (w 0x56418488ad00a6 0x1e2c3e681c903a2 0xb94131803b04be 0x1e2448e89071d96))) (q (q (w 0x246c48f800f0b9e 0x46c000806f122e 0x126016800d09ae 0x1fac0ac86011159) (w 0x24945f1876d0f26 0x1464421406f823e 0x124c89d855b1582 0x377c21a80150a62)) (q (w 0x5608f83e3230a 0x14c03285ff1159 0x8b48af801480ef 0x2ffa00ac11b05ca) (w 0x10f4204867f0956 0x17fc0d28071207e 0x140e481d1115a 0x1c65f1800d0002)))) (q (q (q (w 0x1c40ad89a10029 0x24942068be300ee 0x1bc072811f05ca 0x247c381816111aa) (w 0x241c006811b0002 0x3426b80291236 0x340228049005a 0x1ba42b1806a802b)) (q (w 0xbc4040860a8053 0x11613d82d704e2 0x44c45038fd70191 0x25d441b88a5088a) (w 0x22b462d87950eee 0x209440e89671046 0x1bc446a84f70442 0xf8c01485630dd2))) (q (q (w 0x448f874b124a 0x2a024c11b001a 0x316c022813f003a 0x7646a8761115a) (w 0x316c0868db50089 0x23543b088ad003a 0x1940e88f0a803b 0x448f83e30ac6)) (q (w 0xa44838355003a 0x3426b800507c6 0x1ba43788001123e 0x246c08d89250ac6) (w 0x564208806c803b 0x1e2c3e681d100ae 0xe9c12f83eb111a 0x98c0148f670076))))) (q (q (q (q (w 0x241c172811f237e 0x245c00785cf123a 0x247c49286e9003a 0x400a874b1236) (w 0x56016811b001a 0x41342a4857b0b71 0x390400a401d91aa 0xca00ac00d09ae)) (q (w 0x447448340298dea 0x54019c36f005b 0xb448f40458236 0x165c59186b8805b) (w 0x25d44028ca50916 0x1c2a02bc81d1042 0x226465280658b2e 0xc1c3e98777100a))) (q (q (w 0x3eac3e683c680d7 0xe140c99227161a 0x2472035c06b06fe 0x241c08f8e8d001e) (w 0x40228917123e 0x11600a811b001a 0xd72036c1c9094d 0x216c3bb88071046)) (q (w 0xe64017406f90ba 0x191c3a88555185a 0x1af40174071801a 0x255424588ad0a52) (w 0x2d640778e4700ce 0x5430f807111aa 0x343a8811b07c6 0x3f6437780c4805f)))) (q (q (q (w 0x454140834b098e 0x1a426089631af2 0x209a033c56307c6 0x27146e288550296) (w 0x22b41688bc50cc6 0xe441da806703a2 0x6042aa821f0452 0x247402185c310a6)) (q (w 0x343818751005e 0x158c1f18069008a 0xbe1b7811b002a 0xb04652814300c9) (w 0x208402b8975100a 0x10e27b8825103a 0xd2c567821f1b8d 0x19617186c70d92))) (q (q (w 0x47408c867100d5 0x3f1c33780310296 0x158c1f186e90486 0xebc16a805680cf) (w 0x19c3648065159e 0x198c1928043022a 0x90c7e3866f0062 0x10e2b183e30dd2)) (q (w 0x1fc40de8ee90efd 0x20146528f470b2e 0x17c40e882112ea 0x281a02bc06909ee) (w 0x2b3c1d28823114a 0x45403386c900ca 0x19e2b183e3064a 0x214c0fc877704e9))))))))) (q (q (q (q (q (q (q (q (w 0x3a441281f50b86 0x12427b805f00ae 0x744456804300ce 0x90c338866f0062) (w 0xbc49186e91f8e 0x1a4022800d0ac6 0xdbc08d83e3002a 0x8c077801c805f)) (q (w 0x1b7430f891d00da 0x34017891b0eae 0x56a00ec36f002a 0xbe0fa907b040e) (w 0x212441f83710079 0x4d412d4031909e 0x14c017811d1e5e 0x174c1df802b20ea))) (q (q (w 0x4002897d0062 0x7d431583250292 0x3c48e85c3002a 0x3a7449186e906de) (w 0x39743ab891b0ac6 0x1a4c00e8045122e 0x2a015c11b001a 0xbe25e8ec91a4e)) (q (w 0xf4403f810d1da9 0xbc543813f0016 0x17d4548903b042e 0x7444568761097a) (w 0x35f446a802b0392 0x248c3ab81f51236 0x3c74e8e5d123a 0x5400289170c56)))) (q (q (q (w 0x3400e8725008a 0x1e0c2639004803b 0x262c7a387f10fee 0x124c2468967100a) (w 0x574570878b0f22 0x3bc0e6802300ba 0x2352015c3e300d2 0x281449289230052)) (q (w 0xdbc00e802b0053 0xbe006811b002a 0xefc48e83a31245 0x5743c888051626) (w 0x1a408d800d0046 0x7340144023802a 0x8c07780288063 0x74017837b0062))) (q (q (w 0x10f2011c36f001a 0x11845724029a3b2 0x183410f83bf0696 0x3504014891d10a6) (w 0x10f451084b70132 0x8941dc820d18b6 0x249445688d50e96 0x3411d8297022a)) (q (w 0xf8c034801d008a 0x7a014c11b002a 0x24741dc820d1442 0x27200fc92511aa) (w 0x198c33a873d221a 0x10fc7ba806f19c6 0x8941dc820d087a 0x2c3443189250e96))))) (q (q (q (q (w 0x87c111822921ea 0x3c4074801f10a6 0x1a4c015802901ca 0x340228069003a) (w 0xa608d801506de 0x11d425b8a910429 0x187c005843d0146 0x8941dc820d18b6)) (q (w 0x22b408680ff0e96 0x7c49288d5123a 0x740228015001a 0x212450b8c388057) (w 0x32ec3d98119144e 0x214c11187c91f02 0x1a4c11d802b03ea 0xdbc1f18069001a))) (q (q (w 0x214a015c11b002a 0x3c4074801f1872 0xdfc1c2802b01ca 0x740118029070e) (w 0xdbc006804500d2 0x247200fc11b002a 0x8e492891b1aa6 0x1b3c5d68d610671)) (q (w 0x1dec1dc80fb041a 0x24943a580450292 0x87c48d800d003a 0x7c1b7802310a6) (w 0x5408d800d00d2 0x385c4924015803a 0x740068015122e 0x14740e48050802b)))) (q (q (q (w 0x22fc01a88d50d4a 0x158c288800d140a 0x1b9400280151232 0x3426b8511124a) (w 0xea43e4401d802a 0x38047c78289074e 0x1a4c51f82c31a7e 0x158c1b783e3001a)) (q (w 0x22fa00fc0051232 0xe940324023802a 0xa62b18a931b06 0x2814014808f11a9) (w 0x7c4838fb5025e 0xdbc1f1800d03ea 0x15200fc0051232 0x802014c00d0c3e))) (q (q (w 0xb7c22283a7171e 0x1ba47e3817b009e 0x22343e688370052 0x187c44789071722) (w 0x1a4c011801f123a 0x24942b1836f001a 0x7e00e80051232 0x5400685110bd1)) (q (w 0x32541d64029803e 0x2fec700828910ba 0xb940fa8a3f1a7e 0x3ed483f8907123a) (w 0x24641b783e30046 0x343a58725000a 0x230200fc029003e 0x33fc00e402982de)))))) (q (q (q (q (q (w 0x3200ec00d09ae 0x3fe2015c01f041e 0x64c3e482ef00b6 0x34fc141825706fe) (w 0x3e3416f801103ea 0x249427882271f1e 0x8c002891906de 0x241a002c00d0d26)) (q (w 0x1448b88bf016e 0x5400f800d0056 0x385c48b4005803a 0x1600f800d000a) (w 0x5425381df117d 0x1448d800d0eae 0x3611a8342800b 0x1f0a008d1c711f9))) (q (q (w 0x44dc62b8cf72436 0x2c03980a4802b 0x14c4665401d98ee 0x768aa801c803f) (w 0x8e098807b0e61 0x58a015c197219d 0xbe00291a90ede 0x9e470540319246)) (q (w 0x11c1884035800a 0x2f5c4e5403d800a 0x46a41b789211236 0x246448b90bb1caa) (w 0x42449180470062 0x9422f4031800a 0xa3c2174043800a 0xf3c0df83f90c4a)))) (q (q (q (w 0x242e24045800a 0x12608885a8808f 0x245a027c031117d 0x2f244904051808a) (w 0x133415d8b5900a2 0x13c1f28005234a 0x13a2028c0431246 0x9e450e803503d6)) (q (w 0x267400285550156 0xd600285550156 0x27cc10f805304d9 0x187c1bb4055a0b2) (w 0x13640128eba80af 0x904744405b800a 0x1760028e55183e 0x9a202fc0050b19))) (q (q (w 0xc6413b82af056a 0x1364012820b04ba 0x20dc0084065800a 0x3e5c08f896712c6) (w 0xcd440583e31222 0x132008c563039a 0x210c41b8795181a 0x250c08f84990b3e)) (q (w 0xb4c0e68011121e 0x1b92008c7250ac6 0x19448b80111386 0x16c18d832300be) (w 0x13c000802509b2 0x1449180511232 0x13600290ba8023 0x22aa032c7f91241))))) (q (q (q (q (w 0x234c8aa81cd07f6 0x2cc01a90bd0916 0x242414a8911079e 0x1942b18377000a) (w 0x429445d4067800a 0x20dc0e68335188e 0xc6c85782d30f16 0x42cc3128237125a)) (q (w 0x42e5806500ce 0x19600285630e4a 0x455408f8b111165 0x2cc1bb90bd121e) (w 0x24ac4a183cf0c4a 0x14000856300ca 0x72c16583ee80cb 0x455408f82271162))) (q (q (w 0xddc85e88d91216 0xf3c31280b3006a 0x19449c8927126e 0x196002805d0002) (w 0x1c94000840d05ed 0x7041d7821080cf 0x97411b81a71b6e 0x19c49b911d1216)) (q (w 0x4008804d00ca 0x1740288919009e 0x251a008c0051246 0x10044978293220e) (w 0x3c3a8861f00b6 0x43f202dc0050002 0x1401284d900be 0x2f9c1f788b680cb)))) (q (q (q (w 0x27544719155039a 0x18940598035217a 0x89c48b8005079e 0xd6032805b023e) (w 0x18941bb89d51229 0xcc44844065800a 0x1960028065125e 0x249c033c7451c21)) (q (w 0x251a035c05d1276 0x1ac01a892b00ce 0x15201ac00100ca 0x238c4a481cd0932) (w 0x9426c831b145e 0x16c08f911d0416 0x241a02ac00507c6 0xd402a89250662))) (q (q (w 0x2464491804f0022 0x182202ac00500a2 0xcc4485911d004a 0x17402a893b0e8a) (w 0x248c0278011006a 0x15600280511232 0x134c5b2855b0639 0xbec4879133023e)) (q (w 0x250c3a283310932 0xd402a8947126e 0x174027801100b6 0x14400089191246) (w 0x2032008c0050062 0x13d40d840318306 0x1260028048806b 0x13e53c919702cd))))))) (q (q (q (q (q (q (w 0x1df2028c00501ed 0x1ee441f913b19f2 0x5746238117187a 0x1411381cd00d2) (w 0x126c3e582cc80ab 0x9642d0801504fe 0x1d7442182a319be 0x1e443ca8a37134e)) (q (w 0x89c0e680690f16 0x5402a815a802b 0x5629a81cd00d2 0x25d44b38aa30069) (w 0x3af441c88371076 0x36aa01ac3e3015e 0x121462390a520c2 0x65202ac1cd0efa))) (q (q (w 0x20dc55f89a70712 0x5c0dc80190efa 0x7341f186e90ac6 0x11fc71e40178a6a) (w 0x1409584730016 0x187c3ce88be8033 0x34746c7405b800a 0x1334000805d8b46)) (q (w 0x6445f406586de 0x6403289248033 0x44483805b1242 0x6602180450092) (w 0x187c83f879d119d 0x6448c405b800a 0xaf41c78a208033 0x19600284cd071a)))) (q (q (q (w 0x245c48f801511aa 0x12448d8925120e 0x442e58bcd19fe 0x3c34980190002) (w 0x19e48c80430c3e 0x237a035c0050699 0x172c032805d002a 0x12448b8001099a)) (q (w 0x24e200ac011008a 0x124266801500ba 0x560088001008a 0x24dc5e480652265) (w 0x13340a480151286 0x11402489170002 0x13e766804e802b 0x121a00ac049002a))) (q (q (w 0x6d40328bf90f0e 0x11402487030b1e 0x13a00ac0150022 0x5448d40458092) (w 0x10c0338019008a 0xde200ac919120e 0x480476f4019800a 0x141e786250166)) (q (w 0x1261f189da808b 0x138407285290cf1 0x122c78b86d31c06 0x1c0c1e786250166) (w 0x380a027c0050022 0x6c20d405d8156 0x1ffc3d8806104ae 0x3f64018881c80c3))))) (q (q (q (q (w 0x124c0e98435098e 0x1e8400f85990b36 0x20dc0308ff90ed2 0xb0c5c8866f111a) (w 0xf8c37485631f8e 0x16c0908123044e 0x3c48b81ff0092 0x7e1b780150022)) (q (w 0x32a018c0d9122d 0x6bc0b68c1100a6 0xdbc45f81090ede 0x12640248115000a) (w 0x7c49081ff0062 0x247a00fc01506de 0x10c48b8049a23a 0x5400f8001001e))) (q (q (w 0x1b4c02e8b5880a7 0xf3c312804f217e 0x245c00280110e06 0x47c88e911b07ba) (w 0x10c0298015003e 0x22fa00fc001123e 0x1448d87572352 0x3c48b80430092)) (q (w 0x6bc608400f8002 0x1dbc6b68925173a 0x248400888bf0212 0x14018836f07c6) (w 0x3e007891b0086 0xc648b80451235 0x10c00a800f223a 0x241c000891f003e)))) (q (q (q (w 0x560028057001f 0x11a00fc2e10015 0x2464002823704ba 0x8dc12e81a7016a) (w 0x7a021c005001e 0x9741dc89e10272 0xbdc00fc005046e 0x2e2402180458002)) (q (w 0x8dc12e81a7002a 0x182023c005001e 0xc34071800b1bb6 0x2c4c65283bf0882) (w 0x314c01085670ffe 0x24941f180691016 0xdbc00885cb0062 0x22fc00a89210086))) (q (q (w 0x8dc12e81a7016a 0x14007803d008e 0x97411b81a7003e 0x2a007c005001e) (w 0x27f40f18da305f2 0x1fc0054011800a 0x14117401580e6 0x860028230803f)) (q (w 0x2aa018c0050479 0x14080403d800a 0x11e00282408087 0x7c2024c0050221) (w 0x140fe404f800a 0x15e002825c80a7 0xa1a02dc0050509 0x14145405d800a)))))) (q (q (q (q (q (w 0x196002829080c3 0x1e72033c0050425 0x1414d406d800a 0x1c6002829c80df) (w 0xa82039c005053d 0x1415b4077800a 0x1f600283a080f7 0x1432003c005000d)) (q (w 0x1416e407f800a 0x20e00282e08103 0x46a2042c005030d 0x141794087800a) (w 0x22e002830e8113 0xcc2047c0050715 0x1419b4093800a 0x266002833a812b))) (q (q (w 0xd7a04dc00506a1 0x140d6409d800a 0x28e00283728143 0xc6a052c00506ed) (w 0x1408440a7800a 0x2ae00282368153 0x1dba056c0050339 0x140d140b1800a)) (q (w 0x24600280908167 0x9205ac00501f9 0x1413b4025800a 0x2e60028208816f) (w 0xdd205dc0050405 0x140ea40bd800a 0x3060028246817f 0x42a062c0050a41)))) (q (q (q (w 0x140a240c7800a 0x32e00285828193 0x2392002c00508e5 0x33e4c48d691356) (w 0x922068c025183d 0x8c67440d597d6 0x1cc00281311d82 0x1600784cd0152)) (q (w 0x8e04d80850015 0x1ce02480b9003d 0x2c021813d00c1 0x15c1aa80c900e6) (w 0x167c4e88058810b 0x12405c803080b3 0x1aa04dc09b0016 0x8e4045406b89ae))) (q (q (w 0x1b8205cc061068e 0x1c940358759004a 0x476c38c809a8193 0x35e01286e11c7a) (w 0x3f3206cc00f1239 0x1bbc41b83a908ba 0x167c74d8b3500b2 0x2d6433284991e92)) (q (w 0x245c48389210b86 0x156c06c891f117e 0x29c017856f01ae 0x24642f08001010a) (w 0xbe48d80250192 0x1668ed8bf9090d 0x27c408381410115 0x170c0618529099a))))) (q (q (q (q (w 0x30e03f88be814f 0x30a064c00f0162 0x3c01780c9000a 0x77403a40059236) (w 0x247461f8a3710d6 0xbe00786930cca 0x1d61d2889b1bb9 0x2482002c0051231)) (q (w 0x202026c923009a 0x19bc76840c3876a 0x33cc0ba8ad70712 0x23546ef897d0a6a) (w 0x47c374856316b2 0x2482064c00f123a 0x1dc10c406b80d6 0x138c36b80a301af))) (q (q (w 0x1c6406dc00f1ef2 0x86438c809081bb 0x15c03280770042 0x37e00780950156) (w 0x4542628d9d0121 0x1dc03085db0432 0x294055805700ca 0x18ac0364065801e)) (q (w 0x3f64801843480ef 0x3bc44118b5d03ee 0x89c42d87ff108e 0x170c2b18bfb1722) (w 0x72403d409187c6 0x241c02b80bd00ca 0x245c7e3866f0122 0x158c05880a900ee)))) (q (q (q (w 0x3c48e8001123e 0x564251914480cb 0x1e2c3d88051087a 0x60401e8a6303d2) (w 0xec6148e8707ba 0x47c88d82270192 0x1ba431580a5120e 0x2474000891f0b86)) (q (w 0xee0078065117e 0x15c05580c31e75 0x447400b890711aa 0x22fc01d891700d2) (w 0x2474490891f00ca 0x1ac0028563009a 0x146a00bc00f0002 0xcd405790a301da))) (q (q (w 0xee41b81cd023e 0x247c181802f019d 0x1402f8302805f 0x13600080170d26) (w 0x1445f80b1005d 0x13400080170d26 0xbc3fc891e805f 0x400b8005009a)) (q (w 0x14606580bc805f 0xa6014805f1212 0x2f5c4648051121d 0xa60008029081a) (w 0x3047da80a901b9 0x2a2448688c70c22 0x37c4834051801e 0x376c60240658152)))))))) (q (q (q (q (w 0x12404580b7074a 0x22f4464805701be 0x2a24000856300ca 0x248c349802900a2) (w 0x1d6404a89128053 0x42bc07282a88093 0x241c46a80ab01be 0x1a4c04c8b590ac6)) (q (w 0xa4000891f001e 0x1c940178049009a 0x1600b8693000a 0x241a014c087117d) (w 0x1c0c3ac8095005e 0x5c3498725000a 0x15c05c40059236 0x22fc35a8920802f))) (q (q (w 0x35fc35c402f800a 0x335442a82c11092 0x2a6c1df891f18ce 0xf74240808b1dce) (w 0x471c8e3d090e 0x143ab860323ca 0x15dc20c81e1115e 0x148f287570c06)) (q (w 0x241a017c02f01b2 0x140178757012a 0x1263ab8094805f 0x2462026c3e10009) (w 0x7a017c921005e 0x1200fc00f01ae 0x1d5c0144051a3ca 0x245a032c0050053)))) (q (q (q (w 0x13401780510066 0xbe002804900ca 0x1cc00b80071b69 0x1e05580570b9e) (w 0x20c1a180d50045 0x5e05580570002 0x14a011c02f1241 0x248a017c77f0f46)) (q (w 0x22b2019c00501a2 0x21743dd8f6501a6 0x137461f82271dbe 0x1b74483891f117e) (w 0x2704000854b0d16 0x2464349858f1246 0x1406c80230066 0x2ac60f4049801e))) (q (q (w 0x12600280491246 0x17c48f80a7122d 0x12401180d90002 0x14dc2338830809b) (w 0x472c654808f10d6 0x27ec5cf8fe3146e 0x30fc2578d35074e 0x19948f88227049e)) (w 0x241c000891f00a3 0x36431a86e90b1e 0x29c023000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,9408920465210988494996),(2,1835135),(3,15302320168),(4,968375087236538409),(6,7010591510958326538280),(7,229),(8,828748653367804049),(9,34156139364759488244080713),(10,110510717673609),(11,1135011571984203817),(12,15101214877),(14,65893873552836427145953425),(15,828760197904236585),(16,103366442500244),(17,1040496),(18,1515560),(20,16175079448),(21,547232066691614918458888822920),(22,8486321976872230264857),(23,2140029502325107499012),(24,103366442385556),(25,8523841576),(26,20771479601469490906856131935374352406),(27,38388006967746293205024828),(28,38388006967746293205286972),(29,68457331111301124164777701925481324569),(30,1286293),(31,2576175533389003191000235076059165),(33,1220755),(34,8855337975920231981143),(35,12685090965),(36,8523841622),(37,4612172460519565484112),(38,118206023516200),(39,1466515),(40,21104030036377521666148477052595396649),(41,100064081977385),(42,7140101464690489066198191392923673),(43,1499315),(44,9298167941526365733020),(45,103366442541220),(46,12617965732),(47,1646632),(48,101167351906452),(51,12617965701),(54,1900697),(55,17114259609),(56,14094467225),(57,101167016222760),(58,472931483013983014053584085028),(60,110510113611816),(62,1148555906038071444),(63,1026874047126118425),(64,101167016558749),(66,14429904936),(67,2097305),(68,12282265757),(69,1220742),(70,932355636938809479),(73,17114833079),(75,1020100980378121092809144008777),(76,139104328908957),(77,103366442139688),(78,17114603703),(79,15385435828521437896805),(80,455615737116792050061920739420),(81,116010826104980),(84,1253525),(85,1515703),(86,17114603673),(88,1515673),(89,9408839363031146332305),(90,9408839364680615092369),(91,12752183428),(93,11611185192),(95,17114734745),(98,990899682510405780),(99,9408771823880813912197),(102,9408843866630572310661),(108,100),(109,8117472717122642804777),(112,1153060608935755995),(122,140203840512219),(169,2089303607367458801631805185359880),(199,9408924968811555815614),(200,16845930644),(227,1148544363515273416),(244,14698127508),(284,100616522227752),(295,38388006967746293205286953),(307,472950223541218124266982146088),(311,8560118009300832550952),(339,4612172460519565484064),(418,1148550411231920343),(426,12416639016),(439,102),(472,140200551833772),(495,14430052448),(507,76775276074692301088849993),(510,15385251158945677746236),(530,9445872501804441862332),(599,4686022490508392587311),(621,15638011944),(622,8855486620552901754921),(637,137454121574547),(642,17114521624),(670,1153061707440529568),(746,13134644792563807584292),(749,1049454175321366676),(756,140203907285032),(765,1153054010859249824),(832,9445881516150320775343),(948,224851335888900),(1029,4685981958111276752969),(1031,217709342736460),(1033,1896082519909613618),(1037,2924887),(1041,3514711),(1060,3416421),(1080,3481969),(1090,140202833862860),(1207,3383607),(1210,3416445),(1253,17248010364),(1260,17114521750),(1296,14832746653),(1307,3383655),(1309,38387564223370526038982704),(1314,119860861976724),(1322,3121509),(1329,112713432014996),(1346,84628386433217748785111057),(1360,1153060607593316540),(1395,120959769223302),(1400,2535581005434293304408522434519065),(1424,99136086609449551411879961),(1430,1148555359906676799),(1440,309519165702432890982991708228),(1443,8301940165559205372040),(1452,85768416796697),(1485,53499136977563338891083814),(1488,38388006967746293205008422),(1490,34156213174254881670037540),(1542,1261025489527685125),(1544,131951059410985),(1551,16980385976),(1561,15385147566807594008612),(1568,1837530776884428881),(1572,13208364209366676987945),(1575,3023129),(1581,10804756496),(1587,13208332683067693391913),(1600,14020097521898996146236),(1633,9298167939327006572692),(1652,1026936177184374916),(1664,13577366650332836921392),(1690,115154353777909426801123369),(1691,999917328266616967),(1712,15101305038),(1718,17114603704),(1774,1603340847884836900),(1803,17114734793),(1884,17114833080),(1899,8781650092015966797969),(1903,123709689569481),(1945,12618036865013211799574),(1994,15237433991081509568537),(2032,13577312604388260651025),(2044,1787976884513071108),(2079,17114587340),(2101,140204511453359),(2102,139104328884372),(2108,108203546837467422882717769),(2114,13154803860),(2130,10330568516987066195975),(2158,1153045214430617801),(2180,631425892784452860511542124566),(2189,3800421130838347161625),(2192,9445746397716005118153),(2225,13208364209366274596947),(2254,8560226109435851899015),(2264,940928126220081600452744232982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742961 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1ba4002858f00a1 0x132028c0230c6a 0x2a026c04900a6 0x320469b837b00ce) (w 0x93c26e8d350ab6 0x241b786e30cca 0x18d434980010156 0x3c042802301b2)) (q (w 0x2648c8049009a 0x320200dc01b005d 0x7b41bd85d514aa 0x1b5c05183bf0042) (w 0x152401e801909d2 0x10f200cc0050046 0x109455083c921ba 0x41b43a9804701c2))) (q (q (w 0x142a380230d26 0x6c5d24021801e 0x6e01186651476 0xc9c51b91631025) (w 0xe45d0888d1126 0x25a017cc81006e 0x28dc2ad85b70916 0xfdc83c880b0a52)) (q (w 0x401180090e4a 0x3c019891d000a 0x1ba40178008806f 0xbe2e180230cca) (w 0xde01b805f122d 0x1b9413785b32339 0xe601284db00f2 0x245c1fb803f1015)))) (q (q (q (w 0x6c16080370072 0xdec1c083890136 0x6446a84af005e 0x24392891d0c6a) (w 0x401180330dd2 0x247c0078005004a 0x307a004c9070002 0x1600289230042)) (q (w 0x2448e8051123d 0x241c0078001000a 0x1e00780070013 0x19c0f68075016d) (w 0x34d4640837b00ba 0x18d400380090cca 0x3c0028023123a 0x13e2002c001123e))) (q (q (w 0x1e26288230ab6 0x26005807d09f5 0xd5402b83b70019 0x2604580088017) (w 0xec405d826700b5 0x8e41a383430082 0x15c03980810012 0x5b2004c00b06aa)) (q (w 0x31c522400b8152 0x71c2ed8ce91986 0x2882006c4cd0dc6 0x660c884e920d6) (w 0x3600780010019 0xc200dc58900b1 0xff46ee837b03da 0x1b82010c6351092))))) (q (q (q (q (w 0x8e00280251396 0x3601e80250019 0x7b4799881b1bb9 0x247427380c5098a) (w 0x3c0128001123e 0x14a484280a0805f 0xf0c4078ff9005e 0x12c5a083bf0782)) (q (w 0x3448c83e30026 0x448f85c3007a 0x18d438189170932 0x241c02f8023123a) (w 0x24942f489211236 0x360078005004a 0x6e002801b1249 0x2a403886d70141))) (q (q (w 0x2484000891f123a 0x1401289250bd2 0x2d6401a402f801e 0x203c7fc802f117e) (w 0x2d041df83c10786 0x24641f180130096 0x3446a85350036 0x170c01187030c6a)) (q (w 0x448f8907123a 0x248402f89170932 0x246c01289250bd2 0x1724004800f000a) (w 0x3c00289250002 0x1401289251ada 0x3670b89208013 0x1fa009c0051249)))) (q (q (q (w 0x6200dc009001e 0xf4040801f07a2 0x5a00cc00900ae 0x6600c80178772) (w 0x3648b800d0025 0xedc34080270199 0xf4040801f00c2 0x2ac02b874b0112)) (q (w 0x18c0a9401f8012 0x4c05f88be8047 0x9e0168008804b 0x246c00d802d8002) (w 0x22012c00d004a 0x94049801f002e 0x63a00bc9210026 0xd142fd85450366))) (q (q (w 0xa400b401f93b2 0x7e3a7801e804b 0x4c00f802d1231 0x7e0128017001a) (w 0x5c00f809d0025 0x1d3426e86dc8027 0x7e004800f0002 0x103400b80131292)) (q (w 0x2b9a006c005001a 0x2d41fa80150056 0x162c0ec8ed70166 0xf40f48a63087a) (w 0x2a146278fe08027 0x94c68040178012 0x1da461988711882 0x1540738839107a)))))) (q (q (q (q (w 0x56c8528c0d02ae 0x18d40e682a70a6a 0x141448c40258012 0x7a014c005124a) (w 0x246400d891b07be 0xa40068693124a 0x2cb4199401b800a 0x2c66181150a2a)) (q (w 0x198c45684270022 0x13c6248fe100e2 0x21b417186d10dae 0x8405087db10aa) (w 0x272c06d86350a52 0x1b40438eb909ba 0x249448e80a90162 0x89c00686931236))) (q (q (w 0x140048001123e 0x2e6c00e400b801e 0x40fc00980b50cc6 0x18d400b88ad18b6) (w 0x2640f48a631246 0x170c49288d5007a 0x6c0068693123a 0x245c000891f044e)) (q (w 0x460028009001e 0x241138f950075 0x25d44b791b08027 0x14d4012878d0f16) (w 0x156c88489230c6a 0x47c88d80110026 0x89c00588bf004e 0x247c48e8925120e)))) (q (q (q (w 0x6c006891b0002 0x2e002800f0012 0x24c0558019122d 0x1400489250016) (w 0x200404f80888023 0x11459088d500ce 0x4420683e315e2 0x24c491806f117e)) (q (w 0x34349891b0016 0x247c48e89250036 0x1400780090002 0x304401188ac8017) (w 0x247c00d800d0d26 0x216a008c0090002 0x319c2da84e1000e 0x2d1c04683dd1ac2))) (q (q (w 0x3b7c000891f123a 0x22c00d811f01ea 0x7240728011002a 0x241c45f874d0a7a) (w 0x7c0018043013a 0x1a4c0058925015a 0x140078009001a 0x10f444291208003)) (q (w 0xc00083c909be 0x2b43a680f5003e 0x3434989250016 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z908 u17 17),Z1810,Z2639⟩,⟨⟨Z181,Z3840,Z181,Z181⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2841⟩,⟨⟨(R u106 Z495 106),Z4046,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1294,(R (R Z2219 u108 108) u123 123),(R Z3155 u117 117)⟩,⟨Z671,Z1510,(R u79 Z2421 79),Z3403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1845,Z2685⟩,⟨⟨(R Z298 u69 69),Z3883,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z2042,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z528,(R (R Z4075 u32 32) u96 96),Z528,Z528⟩,(R Z1339 u122 122),(R u101 Z2317 101),(R Z3209 u122 122)⟩,⟨Z717,(R Z1550 u96 96),(R (R Z2461 u44 44) u64 64),Z3471⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u37 Z1906 37),Z2771⟩,⟨⟨Z400,Z3928,Z400,Z400⟩,Z1182,Z2060,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z556 79),Z4146,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1384,(R u106 Z2361 106),(R Z3262 u123 123)⟩,⟨(R u79 Z773 79),Z1724,Z2488,Z3521⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,Z1023,Z1957,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z450 65),Z3959,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1234 u96 96),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨Z597,Z1447,Z2387,Z3321⟩,⟨(R u79 Z812 79),Z1771,(R Z2589 u122 122),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R Z1815 u97 97),(R Z2645 u123 123)⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,(R u21 Z1085 21),Z2009,Z2852⟩,⟨⟨(R u106 Z501 106),Z4053,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1312 u28 28) u58 58),Z2276,(R (R Z3180 u58 58) u64 64)⟩,⟨Z686,Z1520,(R u79 Z2427 79),Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,(R Z1865 u108 108),Z2689⟩,⟨⟨(R u79 Z335 79),Z3895,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),Z2046,Z2889⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,Z1358,Z2329,(R (R Z3232 u59 59) u64 64)⟩,⟨Z721,Z1571,Z2469,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z985 u81 81),(R u37 Z1911 37),Z2791⟩,⟨⟨Z404,Z3933,Z404,Z404⟩,Z1195,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,(R Z1392 u123 123),(R u106 Z2368 106),Z3293⟩,⟨Z777,(R u106 Z1749 106),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3545⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,Z1037,(R u37 Z1961 37),Z2813⟩,⟨⟨Z462,(R (R Z4019 u32 32) u96 96),Z462,Z462⟩,(R u57 Z1245 57),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨(R Z613 u108 108),(R u85 Z1475 85),Z2399,Z3327⟩,⟨Z821,Z1782,Z2594,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,Z1822,Z2676⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,(R u85 Z1106 85),Z2019,(R Z2858 u117 117)⟩,⟨⟨(R u106 Z505 106),Z4061,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1317,(R u37 Z2296 37),Z3186⟩,⟨Z697,Z1536,Z2437,Z3436⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R Z959 u17 17),(R Z1869 u108 108),Z2696⟩,⟨⟨(R u79 Z346 79),Z3909,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1157 85),Z2050,Z2899⟩,⟨⟨(R u79 Z545 79),Z4124,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1366 u28 28) u59 59),Z2343,Z3239⟩,⟨(R u79 Z754 79),Z1592,Z2477,Z3508⟩⟩,⟨⟨⟨Z139,Z3783,Z139,Z139⟩,Z992,(R u101 Z1934 101),Z2795⟩,⟨⟨(R u65 Z434 65),Z3944,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u121 (R u106 Z2100 106) 121),(R u121 Z2941 121)⟩,⟨Z576,(R u124 Z1424 124),(R u106 Z2372 106),(R u124 Z3301 124)⟩,⟨Z795,(R u106 Z1753 106),(R (R Z2563 u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨Z173,Z3829,Z173,Z173⟩,Z1041,(R u37 Z1972 37),Z2824⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨(R Z617 u108 108),(R u85 Z1487 85),(R u79 Z2412 79),Z3335⟩,⟨Z896,Z1796,(R (R Z2616 u52 52) u59 59),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z932 u81 81),(R Z1841 u52 52),(R u124 Z2681 124)⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,(R u85 Z1110 85),Z2028,Z2869⟩,⟨⟨Z516,(R (R Z4069 u32 32) u96 96),Z516,Z516⟩,Z1328,(R u101 Z2310 101),Z3200⟩,⟨Z707,Z1546,(R (R Z2456 u44 44) u64 64),Z3447⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u101 Z1891 101),Z2766⟩,⟨⟨Z372,Z3918,Z372,Z372⟩,(R u85 Z1168 85),Z2054,Z2909⟩,⟨⟨(R u79 Z550 79),Z4137,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1370,(R Z2351 u42 42),Z3252⟩,⟨(R u79 Z763 79),(R u79 Z1598 79),(R Z2484 u108 108),Z3514⟩⟩,⟨⟨⟨Z151,Z3789,Z151,Z151⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1938 101),Z2799⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1229 u96 96),(R u106 Z2148 106),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z589 u28 28) u44 44),(R u124 Z1435 124),Z2379,(R Z3314 u96 96)⟩,⟨(R u79 Z805 79),(R u106 Z1758 106),Z2580,Z3572⟩⟩,⟨⟨⟨Z177,Z3833,Z177,Z177⟩,(R u85 Z1062 85),(R u101 Z1986 101),Z2837⟩,⟨⟨Z486,(R (R Z4035 u32 32) u96 96),Z486,Z486⟩,(R u121 Z1280 121),(R Z2196 u59 59),(R u121 Z3138 121)⟩,⟨(R u79 Z647 79),Z1496,Z2416,Z3341⟩,⟨Z901,Z1800,Z2630,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3654,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z920,Z1811,(R Z2641 u123 123)⟩,⟨⟨Z182,Z3841,Z182,Z182⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2849⟩,⟨⟨(R u106 Z498 106),Z4048,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1305,(R (R Z2220 u108 108) u123 123),Z3158⟩,⟨Z674,Z1517,(R u79 Z2424 79),Z3408⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1848,Z2686⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),Z2043,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z532,(R (R Z4077 u32 32) u96 96),Z532,Z532⟩,(R Z1340 u122 122),(R u101 Z2320 101),(R Z3210 u122 122)⟩,⟨Z718,(R Z1552 u96 96),Z2463,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u37 Z1907 37),(R Z2776 u53 53)⟩,⟨⟨Z401,Z3930,Z401,Z401⟩,Z1188,Z2061,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z557 79),Z4150,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1389 u123 123),(R u106 Z2362 106),(R Z3263 u123 123)⟩,⟨(R u79 Z774 79),Z1728,(R u57 Z2490 57),Z3522⟩⟩,⟨⟨⟨Z158,Z3820,Z158,Z158⟩,Z1026,Z1958,Z2806⟩,⟨⟨Z455,Z3960,Z455,Z455⟩,Z1235,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨Z599,(R u21 Z1449 21),Z2388,Z3322⟩,⟨Z814,Z1773,(R Z2591 u122 122),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3661,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z924,(R Z1817 u97 97),(R Z2646 u123 123)⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,(R u85 Z1103 85),Z2011,(R Z2853 u117 117)⟩,⟨⟨Z502,Z4056,Z502,Z502⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z687,(R Z1521 u32 32),(R u79 Z2428 79),Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R Z1866 u108 108),(R u124 Z2690 124)⟩,⟨⟨Z336,Z3902,Z336,Z336⟩,(R u21 Z1142 21),Z2047,Z2893⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,(R (R Z1363 u28 28) u59 59),Z2332,(R (R Z3233 u59 59) u64 64)⟩,⟨Z722,(R (R Z1574 u15 15) u32 32),Z2471,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3778,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u81 81),(R u37 Z1913 37),Z2792⟩,⟨⟨Z405,Z3936,Z405,Z405⟩,Z1201,(R u57 Z2083 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z566,Z4167,Z566,Z566⟩,(R Z1393 u123 123),Z2369,(R u124 Z3295 124)⟩,⟨Z788,Z1750,Z2541,Z3550⟩⟩,⟨⟨⟨Z163,Z3826,Z163,Z163⟩,Z1038,(R u37 Z1969 37),Z2814⟩,⟨⟨Z465,Z4024,Z465,Z465⟩,(R u57 Z1248 57),Z2170,(R u57 Z3111 57)⟩,⟨(R Z614 u108 108),(R u85 Z1481 85),(R Z2406 u15 15),Z3328⟩,⟨(R Z829 u96 96),Z1785,Z2607,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,Z1831,Z2677⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,(R u85 Z1107 85),Z2022,Z2859⟩,⟨⟨Z506,Z4063,Z506,Z506⟩,Z1319,Z2299,Z3187⟩,⟨Z698,Z1543,Z2439,Z3437⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,(R Z962 u17 17),(R Z1870 u108 108),Z2753⟩,⟨⟨(R Z349 u69 69),Z3911,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z2051,Z2906⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,(R Z1367 u59 59),Z2344,Z3245⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2481,Z3509⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,Z1001,(R u101 Z1935 101),Z2796⟩,⟨⟨(R u65 Z437 65),Z3945,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R Z586 u28 28),Z1428,(R u106 Z2373 106),(R u124 Z3302 124)⟩,⟨(R (R Z798 u15 15) u32 32),Z1754,(R (R Z2565 u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,(R u21 Z1050 21),(R u37 Z1974 37),(R Z2829 u53 53)⟩,⟨⟨Z476,Z4030,Z476,Z476⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1488 85),Z2413,Z3337⟩,⟨Z897,Z1797,(R (R Z2618 u52 52) u59 59),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z933 u81 81),(R (R Z1842 u44 44) u52 52),(R u124 Z2682 124)⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,(R u85 Z1111 85),Z2029,Z2875⟩,⟨⟨Z520,(R (R Z4070 u32 32) u96 96),Z520,Z520⟩,(R Z1336 u122 122),(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨Z709,(R Z1547 u96 96),(R (R Z2458 u44 44) u64 64),Z3449⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u101 Z1895 101),Z2767⟩,⟨⟨Z383,Z3923,Z383,Z383⟩,(R u85 Z1170 85),Z2055,Z2910⟩,⟨⟨(R u79 Z551 79),Z4140,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1372,(R Z2354 u42 42),(R Z3258 u123 123)⟩,⟨(R u79 Z768 79),(R u79 Z1599 79),Z2485,Z3515⟩⟩,⟨⟨⟨Z153,Z3791,Z153,Z153⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1939 101),(R Z2800 u117 117)⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1230 u96 96),(R u106 Z2150 106),(R u124 Z3096 124)⟩,⟨(R (R Z590 u28 28) u44 44),(R u124 Z1436 124),Z2382,Z3317⟩,⟨(R u79 Z807 79),(R Z1761 u97 97),Z2583,Z3574⟩⟩,⟨⟨⟨Z178,Z3835,Z178,Z178⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z2838⟩,⟨⟨(R u106 Z489 106),Z4038,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1282 u81 81),Z2207,(R u121 Z3143 121)⟩,⟨(R u79 Z648 79),Z1500,(R u79 Z2417 79),Z3351⟩,⟨Z903,Z1801,Z2632,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R Z1813 u97 97),(R Z2642 u123 123)⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2850⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2221 u108 108) u123 123),Z3178⟩,⟨Z677,Z1518,Z2425,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z1851,(R u124 Z2687 124)⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,(R u21 Z1131 21),Z2044,Z2886⟩,⟨⟨(R Z533 u15 15),(R (R Z4078 u32 32) u96 96),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1341,(R u101 Z2322 101),Z3211⟩,⟨Z719,Z1553,Z2464,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u37 Z1908 37),(R Z2778 u53 53)⟩,⟨⟨Z402,Z3931,Z402,Z402⟩,Z1189,Z2064,(R u57 Z2926 57)⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,(R Z1390 u123 123),(R u106 Z2366 106),(R u124 Z3291 124)⟩,⟨(R u79 Z775 79),(R (R Z1734 u33 33) u42 42),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3524⟩⟩,⟨⟨⟨Z159,Z3821,Z159,Z159⟩,Z1029,(R u37 Z1959 37),Z2811⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R u57 Z1239 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨Z603,(R u21 Z1452 21),Z2390,Z3323⟩,⟨Z816,Z1774,(R Z2592 u122 122),Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,Z925,Z1818,Z2674⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,(R u85 Z1104 85),Z2016,(R Z2855 u117 117)⟩,⟨⟨(R u106 Z503 106),Z4057,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1315,(R u37 Z2281 37),(R Z3183 u58 58)⟩,⟨Z690,Z1532,Z2429,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1867,(R u124 Z2691 124)⟩,⟨⟨(R u79 Z343 79),(R (R Z3903 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1144 21),Z2048,Z2894⟩,⟨⟨(R u79 Z543 79),Z4110,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1364 u28 28) u59 59),Z2333,(R (R Z3234 u59 59) u64 64)⟩,⟨Z723,(R (R Z1577 u15 15) u32 32),Z2475,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u101 Z1932 101),Z2793⟩,⟨⟨(R u1 Z408 1),Z3938,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1206 u32 32),(R u121 (R u106 Z2093 106) 121),(R u121 Z2939 121)⟩,⟨Z567,Z1422,Z2370,(R u124 Z3296 124)⟩,⟨Z790,Z1751,Z2560,Z3563⟩⟩,⟨⟨⟨Z164,Z3827,Z164,Z164⟩,Z1039,(R u37 Z1970 37),Z2815⟩,⟨⟨Z470,Z4025,Z470,Z470⟩,(R u57 Z1251 57),Z2181,(R u57 Z3112 57)⟩,⟨(R Z615 u108 108),(R u85 Z1482 85),Z2409,Z3331⟩,⟨Z883,(R Z1787 u33 33),Z2613,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z930 u81 81),(R (R Z1839 u44 44) u52 52),(R u124 Z2678 124)⟩,⟨⟨Z285,Z3877,Z285,Z285⟩,(R u85 Z1108 85),Z2023,Z2862⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1325,(R u101 Z2304 101),Z3188⟩,⟨Z701,Z1544,Z2444,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2764⟩,⟨⟨Z359,Z3914,Z359,Z359⟩,(R u85 Z1166 85),Z2052,Z2907⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,Z1368,Z2345,Z3246⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),(R Z2482 u108 108),Z3510⟩⟩,⟨⟨⟨Z149,Z3786,Z149,Z149⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1936 101),Z2797⟩,⟨⟨(R u65 Z440 65),(R (R Z3946 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R Z587 u44 44),(R u124 Z1429 124),(R u106 Z2374 106),Z3304⟩,⟨(R (R Z801 u15 15) u32 32),(R u106 Z1755 106),(R (R Z2567 u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1983,(R Z2830 u53 53)⟩,⟨⟨(R Z481 u42 42),Z4033,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1274 121),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1490 85),Z2414,Z3338⟩,⟨Z898,Z1798,(R (R Z2619 u52 52) u59 59),Z3639⟩⟩⟩,⟨⟨⟨⟨Z61,Z3718,Z61,Z61⟩,(R Z934 u81 81),(R (R Z1843 u44 44) u52 52),Z2683⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,(R u85 Z1112 85),Z2030,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z521,(R (R Z4071 u32 32) u96 96),Z521,Z521⟩,(R Z1337 u122 122),(R u101 Z2313 101),(R Z3206 u122 122)⟩,⟨Z713,(R Z1548 u96 96),(R Z2459 u64 64),Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768⟩,⟨⟨Z394,Z3924,Z394,Z394⟩,(R u85 Z1171 85),Z2056,Z2911⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,Z1373,(R u106 Z2356 106),(R Z3259 u123 123)⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),(R Z2486 u108 108),Z3517⟩⟩,⟨⟨⟨Z155,Z3792,Z155,Z155⟩,Z1017,(R u101 Z1940 101),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z447 65),Z3954,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1232 u96 96),(R u106 Z2152 106),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨(R (R Z591 u28 28) u44 44),(R u124 Z1440 124),Z2383,Z3318⟩,⟨(R u79 Z808 79),Z1765,Z2586,Z3575⟩⟩,⟨⟨⟨Z179,Z3837,Z179,Z179⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1988 101),Z2839⟩,⟨⟨Z491,Z4041,Z491,Z491⟩,Z1288,Z2214,(R u121 Z3144 121)⟩,⟨Z651,Z1506,(R u79 Z2418 79),Z3353⟩,⟨(R Z904 u17 17),Z1808,Z2633,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R Z1814 u97 97),(R Z2644 u123 123)⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2851⟩,⟨⟨(R u106 Z500 106),(R (R Z4050 u32 32) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1311 u28 28) u58 58),(R Z2222 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨Z684,Z1519,(R u79 Z2426 79),Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1860,(R u124 Z2688 124)⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),Z2045,Z2887⟩,⟨⟨(R u79 Z539 79),Z4105,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1352,Z2325,Z3231⟩,⟨Z720,Z1566,Z2465,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z983 u81 81),(R u37 Z1910 37),Z2790⟩,⟨⟨Z403,Z3932,Z403,Z403⟩,Z1194,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z562,Z4153,Z562,Z562⟩,(R Z1391 u123 123),(R u106 Z2367 106),Z3292⟩,⟨(R u79 Z776 79),(R (R Z1737 u33 33) u42 42),(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,Z1036,(R u37 Z1960 37),Z2812⟩,⟨⟨Z460,Z4018,Z460,Z460⟩,(R u57 Z1242 57),(R (R u106 Z2168 106) u122 122),Z3105⟩,⟨Z605,(R u21 Z1467 21),Z2394,Z3325⟩,⟨Z818,Z1775,(R Z2593 u122 122),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,Z926,Z1819,(R u124 Z2675 124)⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,(R u85 Z1105 85),Z2017,(R Z2856 u117 117)⟩,⟨⟨(R u106 Z504 106),Z4058,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1316,(R u37 Z2291 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z694,Z1533,Z2435,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z957 u17 17),(R Z1868 u108 108),(R u124 Z2693 124)⟩,⟨⟨(R u79 Z344 79),Z3906,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1156 85),Z2049,Z2896⟩,⟨⟨(R u79 Z544 79),Z4113,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1365 u28 28) u59 59),Z2339,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z753 79),(R u79 Z1591 79),Z2476,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3782,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R u101 Z1933 101),Z2794⟩,⟨⟨Z429,Z3939,Z429,Z429⟩,Z1214,(R u121 (R u106 Z2096 106) 121),(R u121 Z2940 121)⟩,⟨Z570,Z1423,Z2371,Z3298⟩,⟨Z792,(R u106 Z1752 106),(R (R Z2562 u52 52) u58 58),Z3564⟩⟩,⟨⟨⟨Z172,Z3828,Z172,Z172⟩,Z1040,(R u37 Z1971 37),Z2823⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,(R u121 Z1265 121),Z2188,(R u57 Z3117 57)⟩,⟨(R Z616 u108 108),(R u85 Z1484 85),Z2411,Z3333⟩,⟨Z894,(R Z1788 u33 33),(R (R Z2615 u52 52) u59 59),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z931 u81 81),(R Z1840 u44 44),Z2679⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,(R u85 Z1109 85),Z2025,Z2863⟩,⟨⟨Z515,(R (R Z4067 u32 32) u96 96),Z515,Z515⟩,Z1326,(R u101 Z2307 101),Z3198⟩,⟨Z706,Z1545,Z2450,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R u101 Z1889 101),Z2765⟩,⟨⟨Z370,Z3917,Z370,Z370⟩,(R u85 Z1167 85),Z2053,Z2908⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,Z1369,Z2349,Z3251⟩,⟨(R u79 Z760 79),Z1597,(R Z2483 u108 108),Z3512⟩⟩,⟨⟨⟨Z150,Z3787,Z150,Z150⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1937 101),Z2798⟩,⟨⟨(R u65 Z441 65),Z3949,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R (R Z588 u28 28) u44 44),(R u124 Z1430 124),Z2375,(R u124 Z3307 124)⟩,⟨(R u79 Z804 79),(R u106 Z1756 106),Z2579,Z3570⟩⟩,⟨⟨⟨Z176,Z3832,Z176,Z176⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R Z2832 u53 53)⟩,⟨⟨(R Z484 u42 42),Z4034,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1277 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨(R u79 Z645 79),(R u85 Z1493 85),(R u79 Z2415 79),Z3339⟩,⟨Z899,Z1799,Z2626,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R (R Z1844 u44 44) u52 52),(R u124 Z2684 124)⟩,⟨⟨(R Z295 u69 69),Z3882,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,Z2031,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z522,(R (R Z4072 u32 32) u96 96),Z522,Z522⟩,(R Z1338 u122 122),(R u101 Z2316 101),(R Z3207 u122 122)⟩,⟨Z715,(R Z1549 u96 96),(R (R Z2460 u44 44) u64 64),Z3470⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,Z979,Z1905,Z2770⟩,⟨⟨Z399,(R (R Z3925 u32 32) u96 96),Z399,Z399⟩,Z1180,Z2058,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z555 79),Z4144,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1375,Z2358,(R Z3260 u123 123)⟩,⟨(R u79 Z772 79),Z1712,(R Z2487 u108 108),Z3519⟩⟩,⟨⟨⟨Z156,Z3810,Z156,Z156⟩,Z1020,(R u101 Z1941 101),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z449 65),Z3957,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1233 u96 96),(R u106 Z2161 106),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨Z594,(R Z1441 u96 96),Z2385,Z3319⟩,⟨(R u79 Z810 79),Z1770,(R Z2588 u122 122),Z3577⟩⟩,⟨⟨⟨Z180,Z3839,Z180,Z180⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2840⟩,⟨⟨(R u106 Z492 106),Z4043,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1293,(R (R Z2217 u108 108) u123 123),(R u121 Z3150 121)⟩,⟨(R Z669 u69 69),Z1507,Z2420,Z3401⟩,⟨(R Z906 u17 17),Z1809,Z2636,Z3652⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
