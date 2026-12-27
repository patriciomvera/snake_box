import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2755816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 57349) (lf 57349)) (lf 53328528777233) (lf 35738356260913) (lf 6510338139)) (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (lf 97318121824421) (lf 127008023044231) (lf 468430992672604198)) (node (node (lf 29139004465171) (lf 2031736) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 16040730831) (lf 1007699)) (node (lf 119307817394313) (lf 8254890043) (lf 135804653068439) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 869299194305118384) (lf 123710025162959)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 468418346611146760) (lf 66527500738633)) (node (node (lf 86321931657363) (lf 126457259802696) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 15101206735) (lf 1126035161941164210)) (node (lf 102265051635858) (lf 33539064504349) (lf 136903762043033) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3244381) (lf 4764917767) (lf 4764917767)) (lf 99517145063557) (lf 117111747322053) (lf 1013431976446263456)) (node (node (lf 44533509398543) (lf 136349911810076) (lf 44533509398543) (lf 44533509398543)) (lf 15906250925) (lf 181425459019852) (lf 139104127590605)) (node (node (lf 6641530511650192507012) (lf 139652339056726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 32988905898004) (lf 6107603027) (lf 8523849851)) (node (lf 846764701413228692) (lf 139101174472891) (lf 778331) (lf 3277077))) (node (node (node (lf 40133852209159) (lf 3244399) (lf 40133852209159) (lf 40133852209159)) (lf 127005338443943) (lf 47833655336967) (lf 486445941139456036)) (node (node (lf 5570207763) (lf 109963242962996) (lf 5570207763) (lf 5570207763)) (lf 4058562945784431820814) (lf 13758931085) (lf 17114718383)) (node (lf 18143619768341) (lf 136902151184565) (lf 119311307415701) (lf 8389500989)) (node (lf 423372451980984334) (lf 9298023808194401632412) (lf 6510256205) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 292768064666468384) (lf 69825498701903)) (node (node (lf 110512261111943) (lf 125353990062096) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 1035945575462789254) (lf 1108016365720846534)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 8781650092566125265038) (lf 679987)) (node (lf 7969822186296669536392) (lf 8254873627) (lf 9076770979996205891734) (lf 1148553160883421374))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 869298094524989600) (lf 140202699579599)) (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 12483674284) (lf 119311039013061) (lf 1941613)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 14027432137) (lf 17114783975)) (node (lf 33537051025429) (lf 68723839311925) (lf 136903762026697) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (lf 125906229502117) (lf 125907571875973) (lf 123709555343520)) (node (node (lf 2951695233922430500872) (lf 1376296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 15906349229) (lf 14631420108) (lf 1135037413527748780)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 103915996995733) (lf 12470404365078758055954) (lf 8255135803)) (node (lf 6375612443) (lf 106115557138605) (lf 6376087635) (lf 3326235))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 126455515504774) (lf 12027664488512367419398) (lf 129757741859012)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 5436465223) (lf 131407143362735)) (node (lf 13745371906056) (lf 106115288604825) (lf 117112082825364) (lf 139105000063164)) (node (lf 4362346525) (lf 69823350956091) (lf 6510190621) (lf 3260715)))) (node (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 35738289045536) (lf 6376087639)) (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 828759099802173604) (lf 57729259987013) (lf 1108016365720617126)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 11879686313) (lf 53331750395977) (lf 2023635)) (node (lf 1946378259) (lf 16845873339) (lf 119311441764553) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 55531042054213) (lf 6510338129)) (node (node (lf 5301739535) (lf 1277980) (lf 5301739535) (lf 5301739535)) (lf 7315267629) (lf 7969930299079227113608) (lf 1639370194458083372)) (node (node (lf 117108525703317) (lf 136353669906516) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14027432081) (lf 2039929)) (node (lf 1946329101) (lf 33538661785629) (lf 123709622395033) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (lf 1026919682631049348) (lf 954875284611965060) (lf 15504023779)) (node (node (lf 7674638247921714299016) (lf 123156577386536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719399) (lf 7315529805) (lf 69826438094895)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 14698602707) (lf 16980598971)) (node (lf 6375612431) (lf 139101174472877) (lf 16846119067) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3309947) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 127007486189767) (lf 129757741613220)) (node (node (lf 14161207443) (lf 139650057355316) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 6375989319) (lf 16040960177)) (node (lf 101715631349911) (lf 864792845361676440) (lf 51682885648454) (lf 2089087)) (node (lf 6509830169) (lf 8523341883) (lf 8389304349) (lf 3211569)))) (node (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (lf 123708011454621) (lf 106115691389089) (lf 8523604055)) (node (node (lf 110512261243017) (lf 105563317338136) (lf 110512261243017) (lf 110512261243017)) (lf 828759099802157192) (lf 44535120437257) (lf 57731273498665)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 12396644407632502292496) (lf 2056371)) (node (lf 10404369013426366930962) (lf 1548349) (lf 136904298930391) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3162451) (lf 4764803079) (lf 4764803079)) (lf 10773348923201055662084) (lf 55531042021381) (lf 53332622835744)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 3984766962290204639244) (lf 972891882211803272) (lf 15906676909)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (lf 33538661720085) (lf 15101206673) (lf 136905708208312)) (node (lf 103914654638235) (lf 95509714830349899919622172) (lf 8265118743802991411352) (lf 3326223))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 56627600613383) (lf 1630279) (lf 59930162520101)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 630797) (lf 17114718439)) (node (node (lf 118207768879239) (lf 139654620758136) (lf 118207768879239) (lf 118207768879239)) (lf 846776247694688404) (lf 5704933397) (lf 1144052860663316666)) (node (lf 6375858199) (lf 139100905971869) (lf 6510305309) (lf 3162407))) (node (node (node (lf 79791760533807327459983364) (lf 92368640737296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372964) (lf 127007083520135) (lf 56631493189671)) (node (node (lf 1220629) (lf 1753174) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 7449731087) (lf 130857723101360)) (node (lf 101715631349909) (lf 1531963) (lf 119311441748167) (lf 69827176415294)) (node (lf 18143888220177) (lf 140200686117039) (lf 12839492371139302883356) (lf 3162419))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 155653) (lf 155653)) (lf 53330676293661) (lf 35738356260897) (lf 53332690001999)) (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (lf 101716168335525) (lf 1035945575865450695) (lf 495453140528185382)) (node (node (lf 46731190509587) (lf 2064508) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681342992) (lf 14966972615) (lf 1007667)) (node (lf 6789122479188201341064) (lf 4228341811) (lf 9076798002144061571270) (lf 1148555360443678910))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 864779649611399312) (lf 869299194305118368) (lf 140202833862871)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 114912455614661) (lf 66527500738601)) (node (node (lf 99516071190675) (lf 136352864600136) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 123709085573265) (lf 17114800375)) (node (lf 119859250954395) (lf 68723570860085) (lf 123709622493385) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (lf 125906229469349) (lf 125907840344261) (lf 123709958062240)) (node (node (lf 18143082815497) (lf 138548935098396) (lf 18143082815497) (lf 18143082815497)) (lf 12684992677) (lf 1695949) (lf 139104127590573)) (node (node (lf 7822122132367603810436) (lf 125359358771296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447603) (lf 5704933395) (lf 8389615675)) (node (lf 846763051944411276) (lf 103916399665309) (lf 745555) (lf 3326229))) (node (node (node (lf 40134925950983) (lf 3285391) (lf 40134925950983) (lf 40134925950983)) (lf 127004935774343) (lf 56629748359175) (lf 468429893160960036)) (node (node (lf 3422740499) (lf 116560312827956) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 15906480269) (lf 16040714415)) (node (lf 13745439023113) (lf 101716973658265) (lf 118761551708356) (lf 68727664902204)) (node (lf 423372451980951566) (lf 9298010295745849426076) (lf 8389402709) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 35738289143856) (lf 6510338127)) (node (node (lf 84122371432581) (lf 126453501706256) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222821) (lf 1035945575865442438) (lf 1108016365720846502)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 1712209) (lf 67076786634802)) (node (lf 7969822190145161576584) (lf 4501284810151336230938) (lf 9076798002144061472918) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (lf 55528357437477) (lf 1613893) (lf 1144037465621479630)) (node (node (lf 918828891648401540) (lf 139648178307096) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 119310502109321) (lf 68726792429645)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 114912724066449) (lf 17114783959)) (node (lf 1946378261) (lf 35738221912093) (lf 119311307448473) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (lf 125906229436549) (lf 125908377247941) (lf 1859683)) (node (node (lf 2951695242168969052172) (lf 105564391079976) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906218125) (lf 1679437) (lf 1957999)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447589) (lf 14430150867) (lf 13946306041455445753914)) (node (lf 2214780943) (lf 106115557138589) (lf 8255168603) (lf 3244321))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 12027736546106405347334) (lf 129757741858980)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 6376005711) (lf 140203773255855)) (node (lf 17593863946248) (lf 136902151184553) (lf 118761551593620) (lf 16980590780)) (node (lf 6509830173) (lf 4362592303) (lf 8389402653) (lf 3309867)))) (node (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 35738154827808) (lf 8523604059)) (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 29139004465157) (lf 136352327729216) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 53331750363153) (lf 2023603)) (node (lf 3959660571) (lf 12819325083) (lf 136903762043093) (lf 3227907))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 46734143692805) (lf 6510338081)) (node (node (lf 9961593105863934074886) (lf 105563585773596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094009381) (lf 936859236700815496) (lf 1639378441399271468)) (node (node (lf 99516071190661) (lf 138552693194836) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834789) (lf 15101206729) (lf 136905775325369)) (node (lf 4093878293) (lf 68723570810925) (lf 136904298930329) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1026932878649892996) (lf 15436906723)) (node (node (lf 7674638256168252850316) (lf 125355600674856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 630853) (lf 1648386740300070990)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 846777897163571364) (lf 14430134419) (lf 17114816731)) (node (lf 6375858209) (lf 139101174472861) (lf 1126021967331868826) (lf 3260709))) (node (node (node (lf 40134926016521) (lf 3342715) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 113812943986823) (lf 1892455)) (node (node (lf 12013756563) (lf 1572928) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 7449731143) (lf 15973843152)) (node (lf 119307817394327) (lf 1116998273120764072) (lf 51682885648406) (lf 69826438225983)) (node (lf 4362346513) (lf 8523341871) (lf 8389238813) (lf 3244337)))) (node (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 106115557171361) (lf 8523604047)) (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 385069) (lf 468418346611163204) (lf 66527500755017)) (node (node (lf 83417800140907063963435012) (lf 117661166649416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460905) (lf 123709085573321) (lf 1859795)) (node (lf 102814874558611) (lf 35738222026805) (lf 123709622509721) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3277139) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370608644) (lf 11953868503918762827780) (lf 123710025179297)) (node (node (lf 113261375774854) (lf 123155772080156) (lf 113261375774854) (lf 113261375774854)) (lf 11879686309) (lf 647245) (lf 16980484301)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 32988906012708) (lf 8265082710607389065360) (lf 136905708208312)) (node (lf 103914654638229) (lf 95509714816837451367415836) (lf 9150593986187843240088) (lf 3178773))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 13745036271623) (lf 13745036271623)) (lf 1324083581899038726) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 14027432133) (lf 16040911055)) (node (node (lf 83573018345606) (lf 139654889193596) (lf 83573018345606) (lf 83573018345606)) (lf 846777897163456660) (lf 5704818709) (lf 2072701)) (node (lf 279240770828025870) (lf 139100905906333) (lf 8389353557) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 98965710602256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468396903785332744) (lf 127008023109831) (lf 61029808136231)) (node (node (lf 15944596496403) (lf 1835104) (lf 15944596496403) (lf 15944596496403)) (lf 26941055115281) (lf 4058707078566841466894) (lf 15973613744)) (node (lf 119307817394325) (lf 4228358203) (lf 122610110881991) (lf 69826371108926)) (node (lf 35736342732825) (lf 105565935583406) (lf 1826911) (lf 3227955))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (lf 35736342700049) (lf 35738356162593) (lf 69825498701911)) (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 963883583378350214) (lf 127008828350631)) (node (node (lf 46732801122323) (lf 2080894) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 16040714439) (lf 811091)) (node (lf 7969714099905612644488) (lf 8254906427) (lf 8191327264458147414166) (lf 1148555360443547838))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 1008894837687255184) (lf 869299194305052832) (lf 140202833862863)) (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 119310502125765) (lf 57731139051561)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 14027448465) (lf 16712130791)) (node (lf 119859250946194) (lf 35738221977645) (lf 136904298930389) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (lf 125905424130181) (lf 125908377215173) (lf 123709957996704)) (node (node (lf 26940249612297) (lf 139648446742556) (lf 26940249612297) (lf 26940249612297)) (lf 11611185293) (lf 1794253) (lf 130307497500845)) (node (node (lf 7822230218758660702340) (lf 126458870415456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101716973740181) (lf 6107619411) (lf 8523833435)) (node (lf 846764701413179532) (lf 139100906021045) (lf 1007707) (lf 3244315))) (node (node (node (lf 13745036271621) (lf 3309935) (lf 13745036271621) (lf 13745036271621)) (lf 127005338427527) (lf 56630687948871) (lf 486445941139210276)) (node (node (lf 5570224147) (lf 117659824472116) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 1062963875027648652) (lf 140203773452495)) (node (lf 18143619751945) (lf 136901614280873) (lf 118761551708308) (lf 139105067180221)) (node (lf 1318945) (lf 1564735) (lf 6510256157) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (lf 87046201075363972785569808) (lf 35738289143840) (lf 8523620447)) (node (node (lf 92919001325701) (lf 138548129792016) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 1646665) (lf 1071983720075411622)) (node (node (lf 29138736029701) (lf 123158187999296) (lf 29138736029701) (lf 29138736029701)) (lf 11879702673) (lf 53331750412361) (lf 2056439)) (node (lf 7969822190145161560200) (lf 12819341499) (lf 9076798001593970114710) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (lf 29139809902597) (lf 46734412161093) (lf 1144036915530088654)) (node (node (lf 918828892453707908) (lf 92369446043676) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 119311039013001) (lf 68726792429613)) (node (node (lf 86321931657349) (lf 125358553464916) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 15101206733) (lf 16577781975)) (node (lf 2214830101) (lf 68723839311917) (lf 136903762026649) (lf 3260685))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (lf 810742502202318980) (lf 117111747289221) (lf 6913040483)) (node (node (lf 2951695242168969052168) (lf 109962437656616) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 8707709976289488437388) (lf 5436448837) (lf 69826438291535)) (node (node (lf 1677910023) (lf 126459138850916) (lf 1677910023) (lf 1677910023)) (lf 103916265447573) (lf 14698586323) (lf 17114833147)) (node (lf 4228128791) (lf 139101174472885) (lf 14967070931) (lf 3326241))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 12027736550504854511622) (lf 125909249589412)) (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (lf 12819226767) (lf 7449747535) (lf 1144045712428351662)) (node (lf 17593863929864) (lf 136902151184537) (lf 1761367) (lf 139105000063164)) (node (lf 2214797329) (lf 69823350956079) (lf 8389304397) (lf 3326251)))) (node (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 106115691421881) (lf 69825364418639)) (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 828755251310133384) (lf 57729796874311) (lf 66527500755045)) (node (node (lf 46731190509573) (lf 138551351017536) (lf 46731190509573) (lf 46731190509573)) (lf 12953460909) (lf 12396644407632502292552) (lf 2056419)) (node (lf 6107144219) (lf 12550824091) (lf 119311441764505) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 55530236715013) (lf 53332689952801)) (node (node (lf 96216999387271) (lf 109961632350236) (lf 96216999387271) (lf 96216999387271)) (lf 7315234853) (lf 972888033719779464) (lf 16980484325)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 33538661834773) (lf 123709085524113) (lf 16712122584)) (node (lf 2213753419977885646860) (lf 68723570810909) (lf 136903761928345) (lf 3260687))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (lf 25841275035655) (lf 1026937276696404100) (lf 1876069)) (node (node (lf 7674638256168252850312) (lf 126455112319016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719375) (lf 7315497029) (lf 1648378493358686254)) (node (node (lf 5838659591) (lf 138553901154406) (lf 5838659591) (lf 5838659591)) (lf 846777897163571348) (lf 14698569875) (lf 17114816699)) (node (lf 1812127759) (lf 103915996946589) (lf 6510305365) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 83572547584016) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 127008023060679) (lf 61029942616135)) (node (node (lf 14161240211) (lf 1638472) (lf 14161240211) (lf 14161240211)) (lf 26941189333009) (lf 5302181903) (lf 15973843120)) (node (lf 119307280507017) (lf 1116994424494424216) (lf 47834259308566) (lf 69827176546398)) (node (lf 6509830161) (lf 11732696719620923932718) (lf 12839366270349736509468) (lf 3260721)))) (node (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 106115557105825) (lf 123710025195735)) (node (node (lf 7379454317793297612932) (lf 116558433779736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 483373) (lf 468414498119122952) (lf 66527500754985)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879653521) (lf 14027448521) (lf 1859763)) (node (lf 120407060603027) (lf 35738222026781) (lf 136903762043081) (lf 3326211))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (lf 99517413531813) (lf 11953940561512800755716) (lf 123709622460577)) (node (node (lf 9346855575561) (lf 125354795368476) (lf 9346855575561) (lf 9346855575561)) (lf 12685025453) (lf 745549) (lf 16980484269)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 32988906012692) (lf 1728595) (lf 16711876792)) (node (lf 103914386137229) (lf 106115557187765) (lf 9150593986187843141784) (lf 3195157))) (node (node (node (lf 22541129293831) (lf 3162479) (lf 22541129293831) (lf 22541129293831)) (lf 1324114368627269638) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 1812111379) (lf 1474612) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 15906513101) (lf 16040911023)) (node (lf 117657878806662) (lf 106115288703145) (lf 46734747664404) (lf 8389615725)) (node (lf 423355958903881742) (lf 7084401006900703232156) (lf 6107602973) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 1179664) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 468400752277372936) (lf 118211393151111) (lf 495453140528414790)) (node (node (lf 29138736029715) (lf 1867876) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605713) (lf 14027448519) (lf 15839396016)) (node (lf 119307280490633) (lf 4094124083) (lf 122610110881943) (lf 572024230268092478)) (node (lf 53328528777241) (lf 139650796044462) (lf 53332690034775) (lf 3309875))))) (node (node (node (node (node (lf 141838207991812) (lf 3326269) (lf 141838207991812) (lf 141838207991812)) (lf 53328528744465) (lf 35738221944865) (lf 6510338135)) (node (node (lf 110511187370119) (lf 123154966773776) (lf 110511187370119) (lf 110511187370119)) (lf 101716705222823) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 15944596496389) (lf 109964048269376) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 16040845519) (lf 811059)) (node (lf 7969822190145161576596) (lf 3959840795) (lf 9076798002144061571222) (lf 1148555359906676926))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 869299194036617376) (lf 140202699612375)) (node (node (lf 112711552868493) (lf 136349643374616) (lf 112711552868493) (lf 112711552868493)) (lf 1532079) (lf 119311039013063) (lf 66527500509225)) (node (node (lf 99516339626131) (lf 139651399532616) (lf 99516339626131) (lf 99516339626131)) (lf 1378133375302656018) (lf 123709085556937) (lf 16712130775)) (node (lf 1286173) (lf 35738221977629) (lf 123709622493337) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (lf 99517413499013) (lf 117111478853765) (lf 1013431976446263456)) (node (node (lf 2951623176328392572936) (lf 98967321215016) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 15906218149) (lf 1794255) (lf 139104127393965)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 103915996995749) (lf 5839151123) (lf 8523833403)) (node (lf 2214813719) (lf 139100906021021) (lf 745499) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 3342703) (lf 22541129293829) (lf 22541129293829)) (lf 95668787273862) (lf 56630687883271) (lf 130307497435301)) (node (node (lf 3025491222364862709779) (lf 123157382692916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040468655) (lf 1695823) (lf 140203773452463)) (node (lf 17593863946260) (lf 136901614280857) (lf 972894631594852500) (lf 16980590828)) (node (lf 2214830105) (lf 4362592315) (lf 8389402701) (lf 3244331)))) (node (node (node (node (lf 9798992004) (lf 3178821) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 292768064666468384) (lf 69825364451415)) (node (node (lf 110511187370117) (lf 139647641436176) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 44535120453701) (lf 1108012517094375590)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 53331750412305) (lf 2023651)) (node (lf 1269787) (lf 12685107355) (lf 123709622509781) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 55530505183301) (lf 1843297)) (node (node (lf 3154255887) (lf 98966515908636) (lf 3154255887) (lf 3154255887)) (lf 4094042157) (lf 972891882211819716) (lf 1639378441399468108)) (node (node (lf 99516339658901) (lf 126458065109076) (lf 99516339658901) (lf 99516339658901)) (lf 102266662445202) (lf 123709085556881) (lf 1144050661371723990)) (node (lf 4093911069) (lf 68723839311901) (lf 136904298930377) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (lf 1026915284316102788) (lf 125908377182341) (lf 194620404039779)) (node (node (lf 2951695242168969035784) (lf 117659019165736) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1433647) (lf 663629) (lf 69826438291503)) (node (node (lf 5838675991) (lf 138553766936676) (lf 5838675991) (lf 5838675991)) (lf 101716973625493) (lf 14295916691) (lf 16980599003)) (node (lf 6375612439) (lf 106115557073053) (lf 14967070875) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 118211393167559) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 5436465167) (lf 16040960209)) (node (lf 88520954929301) (lf 136901614182553) (lf 52232641372183) (lf 16980476092)) (node (lf 4362346521) (lf 8523358271) (lf 5704884253) (lf 3178801)))) (node (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (lf 123705863938193) (lf 106115691421857) (lf 6376054863)) (node (node (lf 110512261177481) (lf 1245208) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802173576) (lf 44535120453641) (lf 57731273498697)) (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (lf 11879686289) (lf 12396576851988690042896) (lf 2056403)) (node (lf 6107389979) (lf 16845856923) (lf 123709622509769) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (lf 10773132750418941878276) (lf 55531042086981) (lf 6510223393)) (node (node (lf 113809185431687) (lf 116558702215196) (lf 113809185431687) (lf 113809185431687)) (lf 7315365933) (lf 972891882211819656) (lf 15906676941)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 14027399313) (lf 16712122552)) (node (lf 88521223397525) (lf 95507501207548606221221916) (lf 9150593986187843240136) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 1026937276964839556) (lf 59930162520133)) (node (node (lf 7674638256168252833928) (lf 136350717116456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 893005) (lf 1648386740299874350)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 828761849185206420) (lf 1744981) (lf 16846119099)) (node (lf 4228046863) (lf 139100905971885) (lf 8389402715) (lf 3326245))) (node (node (node (lf 79790579942186610048679940) (lf 85771570872336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 216195324652584968) (lf 118210990497927) (lf 61029808365639)) (node (node (lf 7748434236364146507923) (lf 1736788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 7449862223) (lf 130857723101360)) (node (lf 88520954912905) (lf 1116998273120665752) (lf 51682885550102) (lf 69827176546366)) (node (lf 6510092321) (lf 140200686117051) (lf 12839492374438240419868) (lf 3326257)))) (node (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 7121298999747529801888) (lf 140202833862875)) (node (node (lf 9887797121271134789636) (lf 117657945423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 483375) (lf 468418346611163144) (lf 57731273269289)) (node (node (lf 83418980840616371454885892) (lf 125357748158536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460881) (lf 114912858284177) (lf 1728691)) (node (lf 120409073885339) (lf 68723839311931) (lf 119311441666201) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3195229) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 11953940565911115702276) (lf 123709958062288)) (node (node (lf 26939175854089) (lf 126454307012636) (lf 26939175854089) (lf 26939175854089)) (lf 11879686285) (lf 745551) (lf 15906480301)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 29140413874196) (lf 5839167571) (lf 2056315)) (node (lf 720662262378037388) (lf 106115557187741) (lf 1794139) (lf 3227925))) (node (node (node (lf 22541666164743) (lf 3211631) (lf 22541666164743) (lf 22541666164743)) (lf 96218610196615) (lf 56630687899719) (lf 486445941139456068)) (node (node (lf 3422724115) (lf 105565196386356) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 15906480325) (lf 17114718415)) (node (lf 1253401) (lf 106115288703129) (lf 117112149942421) (lf 8389615677)) (node (lf 423372451980984342) (lf 9298023808194401697964) (lf 8389353501) (lf 3309863))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 468400752277356552) (lf 127007486173319) (lf 495453140528414758)) (node (node (lf 46730922074131) (lf 1884262) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 14966989007) (lf 1007715)) (node (lf 119309428007061) (lf 4094124059) (lf 119311441649815) (lf 140203773386943)) (node (lf 35736342732817) (lf 1581121) (lf 69825498701915) (lf 3178813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15c24aec45f0ae1 0xd6a4afc4650c06 0x1de24b0c1390482 0x14fc2b949638e82) (w 0xfdc1fc82a892cb 0x259e380877887ef 0x15da4b4c4e10155 0x44419e496b8c0e)) (q (w 0x25be1af835492db 0x25c639586290b05 0x25ce389871d0d15 0x132405680b701a1) (w 0x1c4438b8780815b 0x1ad4017845292eb 0x1d3c3b385630aca 0x3ac0d049778a9a))) (q (q (w 0xe3c0d241b7836e 0x15ca4bcc1bf038a 0x1c5c2b2497b8e12 0x1d343b3497d8ece) (w 0x2606395858692ff 0x16162c287110b15 0x159a2c5c62108de 0x25aa4c1c13f088e)) (q (w 0xba4134496b829e 0x244c1b788ca930b 0x23bc35a88e8930f 0x262e38687669313) (w 0x26361b1835f1195 0x24624c7c64d0cf9 0x24c24c8c5ad0b6a 0x26464c889230b56)))) (q (q (q (w 0x229c44d85a91139 0x16cc48e49919322 0x16c449149938b6a 0x22824a3c993128e) (w 0x251c453889b0b5e 0x264e3a6876a928f 0x261a4cac1370ac9 0x1ad44bf499786da)) (q (w 0x245448b890f1333 0x23644cc88d29337 0x21b4413499d91b6 0x265c1b488d6933f) (w 0x14cc31f48d7930e 0x265e1e68992930f 0x268648e85ab1255 0x26842d885a71231))) (q (q (w 0x111435a86689343 0x241c2d589089347 0x269e1b488c8934b 0x26ae44b89a991e6) (w 0x229a4d6c4750b11 0x235c449889906d6 0x26be380877491af 0xd7444c49b18ae2)) (q (w 0x158a4d9c98d1126 0x1d343b449b58882 0x26e611e82a8936f 0x26ee47a85ab11ed) (w 0x250a3ccc7990f69 0x4dc45b47b58d2a 0x1c4c1aa49bd915e 0x270618782a8937f))))) (q (q (q (q (w 0x270e45983691159 0x10a24e2c4410ad5 0x14cc32449c78636 0x22d42d888ba9393) (w 0x237409b88f69397 0x23b409b8930939b 0x274637f8662939f 0x231a4e9c6b50edd)) (q (w 0x26364c688df06d2 0x13043f588491059 0x1c9c39c49d58542 0x2766491891b13af) (w 0x4ac4edc32b06a9 0x277e095800e93bb 0x13e627a84f91361 0x3a4d8c31b0841))) (q (q (w 0x1b8437a49e188ee 0x27961e6876a93c7 0x1fb24f3c3990ed5 0x15923f6c2a10f3e) (w 0x15414a49e98a96 0x27b6383866293d7 0xaa24f7c3d90ed5 0xf9420849f18ea2)) (q (w 0x4bc09888e293e7 0xd8c46449bd937a 0x136c25b49f591ba 0xaec15449f7896a) (w 0x27ee35d876e93f3 0x27f622081290ad5 0x1cda4ffc74d13dd 0xd9439b4a018e46)))) (q (q (q (w 0x239c10f88de9407 0x281e18d8298940b 0x282610982111219 0x1572505c6a90edd) (w 0x1d143bc4a0d8a7e 0x284635a86f2941f 0x1bd2509c74f0ba5 0x1c242ae4a158d6a)) (q (w 0x1fae3f582a0942f 0xff250cc7230e71 0xa5a50dc38d05d2 0x14143764a1d84c6) (w 0x288626f86f2943f 0x6762aa819d0ba5 0x288e35e83110df9 0x3a512c9670ae5))) (q (q (w 0xa5a513c15902ae 0xf4c2144a298636 0x4fc4ef4a2b8422 0x28be092800e945b) (w 0x2540c24a31826a 0x28ce02c84b8812b 0x238e44e836711c5 0x225c51ac36711b9)) (q (w 0x28e6096818c946f 0x1c8251dc4450cd9 0x14a425c47578eae 0x3a51fc441147b) (w 0x267c42f4a4181d2 0x290e36a899f8982 0x7dc522c3ef0821 0x99c14386fa948f)))))) (q (q (q (q (q (w 0x292e3a687809493 0x21d2526c2e30df5 0x21a43c94a4f80e6 0x294e00387e714a3) (w 0x29561e283d70551 0x13040038a511051 0x295e434882894a3 0x1d8a52cc6ff0cc1)) (q (w 0x18142b84a5b8732 0x297e360866894bb 0xf6e1e383db0551 0x1e72530c22f0cc5) (w 0xcac07b479d8f3e 0x298e382865e8f3f 0x276a532c05504cd 0x1cfc3bc49db824e))) (q (q (w 0x8bc13c4a6787ca 0x29ae3a7872094d3 0x1d4426486c70551 0xf6c3b7876b0e9e) (w 0x29b628586fa8d8f 0x1bea537c6bb0991 0x29c624284a7894e 0x29ce4878431120d)) (q (w 0x132253ac57b0e69 0x1bec37a84fd0d7e 0x1bec16086f294ef 0x29d653a878894f3) (w 0x1b2253dc5930e69 0x99a53ec6f314f2 0xaa253fc2e3050e 0xea42094a818eaa)))) (q (q (q (w 0x13f45268a489507 0x13f437d4a49890a 0x2a162538485149b 0x2a1e02a826705c6) (w 0x7c4544c14f02d5 0x2a3617884129517 0x2a1c39a4a8f8df6 0x2a12543c6870e4a)) (q (w 0x1a1c02a8a87050e 0x23da543c7250e6a 0x1c945438a9194f6 0x2a4e0a3816a950f) (w 0x2a1c54ac7250e6d 0x2a5e08588ae950f 0x1e4e3ca8793000d 0x10823cac5e3150d))) (q (q (w 0x22d2543c2e905c6 0x1b2254cc8bd0862 0x2a6e37a86fb09ba 0x127254ec6a50939) (w 0x1d43528a9f8862 0x2a8e037816a9543 0x1d5a552c4db08a1 0x1d454e4aa78aa2)) (q (w 0x238421888e8953b 0x2aae3f688669553 0x23d2556c14702cd 0x2372557c8fd0862) (w 0x44446e4ab186ca 0x2ad613082a89567 0xa8255bc3d50786 0x137c2284a5394a6))))) (q (q (q (q (w 0x1f9e3f382a09573 0x127255dc6ff0cbd 0x20a42604abd80ea 0x2afe1de82a89053) (w 0x2b061ea83c30551 0x19aa561c2a507f5 0x285c19f4ac58d6a 0x2b261618354958f)) (q (w 0x22c2565c111067d 0x9843638acd8bca 0x44454b46c788f6 0x3ce079832e952f) (w 0x19aa567c0a30599 0x15e439a4ad18d86 0xd8407985d28af3 0x1d3c02a8267054e))) (q (q (w 0x8240fe88b281e7 0xdc41a1876a95a7 0x13243a7872101e6 0x1c942bd86f50d76) (w 0x99c171847b0d0e 0x1a143638a9500aa 0xd0e381877881e7 0x15e439280f30e69)) (q (w 0x1e3400340f38e4a 0x3cc48145798f1e 0x53c0b340f38f2a 0x23e422c896a8d0b) (w 0x1e0a079c89701e6 0x79434246c78e9a 0x1e3e2d484848f1b 0x1545268a911252)))) (q (q (q (w 0x1c9439a80f30d0e 0x1e542b68a848f2b 0x1cd4343805505c6 0xfa455547958e4a) (w 0x1dd43bc82df0daa 0x2b5e035816c95ab 0x1541438a911509 0x1cdc39a80f30d0e)) (q (w 0x1543ca82670e4a 0x1e562d4873a81e7 0x19b2542c54f001d 0x1d40b54a91889e) (w 0x2b6e086816c95b3 0x2b7611786a504f5 0x15aa56fc31701a5 0x1d456e4ae1889e))) (q (q (w 0x233c30288da95bb 0x1cd453d878e919f 0x16842da8a488f1f 0x15439287350e6e) (w 0x1cea079c0f30d0e 0x45c19e4a498b5a 0x2aae55586d495c7 0x1c82572c54b0b0d)) (q (w 0xf7a1cac397072a 0x2640c643df871e 0x2ba617f841295cf 0x2afa575c3670e75) (w 0x16b439a4abf8792 0x140c538873495db 0x99c1748a750f12 0x1912538c05514fe))))))) (q (q (q (q (q (q (w 0x29dc5404a7583ca 0x16bc39a4aef8ea6 0x1e04281848515e3 0x29fc538826115de) (w 0x23ec02a86870e4a 0x188c47d4af381e6 0x2bd4577878095eb 0x29fc538826115e6)) (q (w 0x3cc34380550e4a 0x29c62d788fa8d0f 0x241439286870e6d 0x2bbe215856a8d0f) (w 0x104a579c54b0acd 0x1de257bc3af03f6 0x198257cc61907de 0x2bf619f8afb8e0e))) (q (q (w 0x1bd257fc36d1491 0x1cea580c6fb09ba 0x18642bb4b038b26 0x1c1433e4b0588be) (w 0xc2455f4b078aea 0x22c2184c4270846 0xc4c1fb4b098216 0x275a585c4230852)) (q (w 0xaec1a949d78b32 0x2c3616087690e32 0x109a587c1ed10f9 0x6544ea4b118616) (w 0x28c0e241958326 0x154430e85829627 0x10a415d835a962b 0x1d40378880962f)))) (q (q (q (w 0xefc1e782a89633 0x2c7618a84289637 0xd4a408c86d1021 0x2c7e1528329049e) (w 0x2752590c2190851 0x1a02591c6cd0d9e 0x14cc25c4b258e0a 0x2ca62d7873c964f)) (q (w 0x192258ec3c91639 0x1aa43b445278a4e 0x2cb629086469657 0x2cbe29086210c8d) (w 0xd52598c5b30e79 0x3e43b58b338e32 0x2cac3324b358aba 0xd6c1aa82270e32))) (q (q (w 0x2cde22f85769657 0x198a572c58f15c9 0x941ad4b398856 0x1a744904b3b8046) (w 0x1ad43b44b3d8d4e 0x2d0630c8962967f 0x27e25a1c45f0ae9 0xd6c19489f985ca)) (q (w 0x159a5a2c42906aa 0x1c543c14b47826e 0x2c461fb8b109693 0x1e025a5c71d06a5) (w 0x1c741ab4b4d8db2 0x2d1e2a58b468e3b 0x19225a7c2e70f05 0x14cc37d4b5189ba))))) (q (q (q (q (w 0x1e763ce800696a7 0x1a3a5aac61d0b09 0x12825abc6510e5a 0x2d044824b5980e6) (w 0x19fa5adc3e507ee 0x2b241ab4b5d8c9a 0x260631189809593 0x2d7e005800902b9)) (q (w 0x7125b0c53901ad 0x19343404b638052 0x1db25b3c45f16cb 0x1d0457c4b698e7e) (w 0x2db6540878296d7 0x12da5b7c445049d 0x240a14b718a66 0xf041544143801a))) (q (q (w 0x19443444b7387a2 0x2dde3a0877696eb 0x22c25bcc47916e1 0x2a025bdc903075e) (w 0x2df63c487850dc2 0x10f42608a571025 0x2dfe38a866e94af 0x2d142114b818ece)) (q (w 0x1c343c44b45879a 0xcac0ae47878f0e 0xa4162824e8f13 0x25a601589688053) (w 0x29ea2c5c5970b15 0x1c9c5814a7b8e4e 0x2d1e2ca8b469607 0x2d9a50ec0891439)))) (q (q (q (w 0x53c5824b678d2e 0x2c361eb8b0c9707 0x1a27cc61509f1 0x1e44003479b8f36) (w 0x1e3cb80068f23 0xa823cbc7e30541 0x1fa415047e38fca 0x1f963fd83268543)) (q (w 0xc9a3f4c7fd064d 0x209426043278ff2 0x1fee41384c08ff3 0x13023fec82b0981) (w 0x20bc2604825905a 0x209e41d85488983 0x193a2a4c8390a91 0x2144327482b909a))) (q (q (w 0x20be427864e905b 0x1d2a327c84b0c9d 0x21cc3a5483990de 0x1d2e438874a9077) (w 0x1f623d7c86b0f5d 0x21ac40d47d990d6 0x212e435885c9037 0xc9a3cbc86b0f2d)) (q (w 0x21ac3fc432790d6 0x152643585488ff3 0x1ef2327c86b0c9d 0x21b440047bd90da) (w 0x20fe436883e9003 0x1e42426c86d10a9 0x21b43f1479190da 0x1fee43687fa8fc7)))))) (q (q (q (q (q (w 0x1efa3d2c8690f49 0x21a43e847bf90d2 0x1f7643487dc8fa3 0x207a409c8691025) (w 0x21a43f2481f90d2 0x20ae434882a8fcb 0x20523e9c8630fa5 0x218c3d6481590c6)) (q (w 0x1fd643187f48f5b 0xa82003c863000d 0x218c3fe42a190c6 0x1e9e42487a68ffb) (w 0x205a3dbc8490f6d 0x212441048179092 0x20d642488349043 0x1e6a422c8491089))) (q (q (w 0x2124412479b9092 0x1ee640687b8904b 0x1f223ebc80d0fad 0x20343f047c9901a) (w 0x1ea640687a88fc3 0x201a3e1c80d0f85 0x20343e64807901a 0x1fde40687f68f9b)) (q (w 0x2b2406c4c512ed 0x8bc57e40ad8012 0x25d436f84c89093 0x21461178664909f) (w 0x215611789ed0675 0x213c42ec6250991 0x15944be854d0d76 0x218e0438b78909f)))) (q (q (q (w 0x153c434c447001d 0x230a435c5650ad6 0x247a436c3a70752 0x294a437c6a70d46) (w 0x8b4438c3230642 0x12e2439c341067a 0x2bf62998977888a 0xd5c5648025049d)) (q (w 0x1d4418883dc970b 0x1ad43b787670dfa 0xca435c83e0970f 0x1c741ad83570cd6) (w 0x14b43794b898486 0x187c42e4b8b8d6e 0x2e3e164876a971b 0x1d5456483e106a9))) (q (q (w 0xcac1ab4b918e32 0xfbc2064b938486 0x2e5e1d38412972b 0x27525ccc3a71729) (w 0x198433182b109aa 0x238422f88ea9737 0x2e7e36c86f4973b 0x292c3c282ef07f5)) (q (w 0x11843c94ba18e9a 0x2e8e2b985770a8e 0x2e9630b86111049 0xd5a5d3c3ef1209) (w 0x1a844a84ba98482 0x1a8447a4bab924e 0x148431f4bad91fa 0x26525d8c625175f))))) (q (q (q (q (w 0xfe42134bb3950a 0x2ede2158568976b 0xca45dcc02d06a5 0xa40e24b1f963e) (w 0x15045284bbb86b6 0x42c0b645418a86 0x2efe50b833c977b 0x1dbc3b582c113e1)) (q (w 0x95c12c8a528583 0x2f063a6878493e3 0xd5401682c7049d 0x1dbc3b5871906a6) (w 0xca458f83549787 0x17fe2ff8a0e963f 0x5b2507c7170b11 0x17ec3c04bc5820e))) (q (q (w 0x8544584bc78d96 0x7945564bc990fa 0x2f363958bc09797 0x3fc5e7c14902cd) (w 0x2f4e31384c897a3 0x2f5607c822706b1 0x20125ebc7510ed5 0x2f6e1dd8bd98542)) (q (w 0x10ea5eec0070f81 0x2f7e32f86610462 0x137c5f0c03108a5 0x2f9609e856497c7) (w 0x1e6a5f3c13f0ac9 0x10c42504be981f6 0x1de25f6c07517d7 0x5340b54bef87e2)))) (q (q (q (w 0xac2294bf180be 0x4f40e2856909c2 0x2fd62c8856497e7 0x9fc33280690875) (w 0xb4c16b877697ef 0xb4c16b877a97f3 0x2ff60a68a5097f7 0xd6a5ffc7fb1065)) (q (w 0xfc13d4c0186ee 0x1aca601c05f02d6 0x1344602c7f910a6 0x1a413d4c078562) (w 0x302e1588c049813 0x1934606c6d50ee9 0xa741568b9b0dfe 0x1fec3f8885f0606))) (q (q (w 0xc0c3cb87ee981f 0x304e00e86649823 0x160a60acbff0a2d 0x1aca60bc72d08ea) (w 0x11bc2644c198562 0x10ec3ce88189837 0x5b260fc01d183b 0x1b543bb4c21803a)) (q (w 0x180630089d49847 0x47a612c6590e15 0x1043404bdd97ba 0xb5c1688b5c984f) (w 0x1a4087816c9853 0x30b632686609857 0x13c4617c4f70cf9 0x30860348c209863)))))))) (q (q (q (q (q (q (q (w 0x5b40b580db0f39 0x230a619c2730462 0x309a61ac3cd0796 0x1e4c3f94c27807e) (w 0x30e6266843a986f 0x1994268c4d11831 0x1e7442b88191872 0x1b6437d4c3b8f26)) (q (w 0x30fe326865e987b 0x304a620c19903c1 0x30cc6044c138462 0x3026429885b0af2) (w 0x20a2621ca5506b1 0x5243c84c458a1a 0x31265f8816b188f 0x2ca619cbf11865))) (q (q (w 0xfd40f18c4b89de 0x1ecc3f98303053a 0xa741fa41e39012 0x1e643f7880b0606) (w 0x77427780b30f5e 0x78c3c980dd03be 0x2fc40b5816700d2 0x78e4cb890483bf)) (q (w 0x1ebe481879991e6 0x313626984d70cc9 0x313e07f80fb0bf1 0x20a43fe87931086) (w 0x170c070854898a3 0x152c5fa40e18ab2 0x2f7c2ad865e8ab3 0x303c2ec8bc897bf)))) (q (q (q (w 0x1dd41f284ed084a 0xf343b5873f0ef2 0x2fec178890311e6 0x1daa607c639099e) (w 0xf34629c3590e32 0x3e448188f318ab 0x30ea62bc06f02da 0x30ee60986650ab6)) (q (w 0x214c2ff83f10f2d 0x300c61d84d1180e 0x144c17d8c57044e 0x5ac0b680db0a1e) (w 0x2fec31c8c0f00de 0x302a268c1f10c1a 0x217c6114c0f89ae 0x1bfc4ea87fb07d2))) (q (q (w 0x308e6268661185a 0x306461dc7ed10b5 0x17542ec811e98af 0x316e37f877498b3) (w 0x275428684ed17be 0x1fb43e0881918b2 0x10341f48c570542 0x3e406d8c010732)) (q (w 0x9cc118816b02da 0x9ac198815f044e 0x133c17c82f307fe 0x17fa5efc2090c72) (w 0x317662b8c0f07d2 0x198461686ff15a9 0x315c3304c5d98ba 0x1dec3ba83e90dfe))))) (q (q (q (q (w 0x2f7c2678c5d09da 0xbcc104860d0c72 0x1de2268c4d105f2 0x2f725efc3e90e8e) (w 0x17842f48c5d829a 0x304c5fe4c5f81b6 0x318606d85c1181e 0x1e72631c55b183d)) (q (w 0x17042608c51179e 0x319e26b865e98cb 0x17e2634c6d90f0d 0x10ec07d88131082) (w 0x1eba631c55b18c6 0x31840b644d189a2 0x11d43444c6182d6 0x309a636c6d918d7))) (q (q (w 0x182c6304c6f8c9a 0x3186268820904e6 0x20cc3de8c590ff5 0x152c2b447bd8a2e) (w 0x1f0462c84c098e3 0xcc45f88c33000e 0x5ac0b680db0462 0x782619c20904e6)) (q (w 0x1f9c1f3840d06fe 0x13bc62ccbf10f26 0xbcc63086391866 0x5b406d823105f2) (w 0x1344104827302d6 0x8c40b5816d18be 0x1344104833104e6 0x317e6268c649867)))) (q (q (q (w 0x213421d8c190cc9 0x145c07f88331022 0x300c62f86390f7a 0x1a403a8167189a) (w 0x211462747bd82d6 0x199460c88591812 0x9c43de84bf18c6 0x5ac0b3807500d2)) (q (w 0x1fea138cc4d1806 0x30643328c390baa 0x145c4198811109a 0x30b412e47bd989a) (w 0x1e4442d87db1832 0x9ec0b680db0f3a 0x317c3de86389023 0x302629b84b28f7b))) (q (q (w 0x103261cc39d0369 0x52462c4c4f8732 0x182c31c84ef18bf 0xbe440880750f7a) (w 0xbcc1388c4d1806 0x9c6198820905fe 0x1ef642987d904b9 0x19943318c190c9a)) (q (w 0x9c40348c2104f6 0x8246198c03189a 0x5a2138c4d105e6 0x1c2c2a480e101ca) (w 0xe0c1bd87630cb2 0xc0c4b187ef1822 0x175c2f182070c66 0x386156874117f2)))))) (q (q (q (q (q (w 0x31c318850f1819 0x1eb43fa809f0606 0x31bc3dd87c11096 0x36c5ee811f0076) (w 0x8c4070816b02da 0x179c2f182ad04e6 0x3863a08bf90bd6 0x258a268c075093d)) (q (w 0x1fec3f1860907e2 0xac4326825d0fb6 0x2f746108c130cc6 0x9ec0b5816d01b6) (w 0x1966601874117f2 0xc0c21d86ad0cc9 0x1dd2408c7ef101e 0x212e304863909da))) (q (q (w 0x303635682af0ec5 0x1fbc181806f0cb1 0x3840f8884b0ff2 0x175c2f385e30662) (w 0x1d046068bf90bd6 0x47c3fc87ba81c3 0x8c40b5816d01b6 0xfa4206465984e6)) (q (w 0x308c4ea87611867 0x384104884b0cb2 0x175c2f385e30662 0x1d046068bf90bd6) (w 0x31c28787f881c3 0x308e3ae8c248cb3 0x308c612cabb0ec5 0x143424f4c618876)))) (q (q (q (w 0x1fe419383b718c2 0x27c32c8303053e 0x20543d687f51006 0x1efc020803b0a92) (w 0x47c5ee87bb0f82 0x7c40b5816d01b6 0x17ac2eb85e70662 0x8c413982ad0bc6)) (q (w 0x5b406d8c5c8077 0x8c401d820902d6 0x178c2f5833104e6 0x47e06d8bdc8077) (w 0x182c62c84ef0c71 0xc9e104879d0982 0xc9a1dbc031001d 0x300c2eb85e70292))) (q (q (w 0xf9c3f143278412 0x1d8412e840d0fb6 0x9ec33186650c9a 0x5b22a4c0691842) (w 0x1524193465980ea 0x23d2193c2091806 0x1eb647b85498ab2 0x1fd61cf83e70819)) (q (w 0x182c31c84ef03b9 0x3740eec7f513aa 0x5ac0b3806917ba 0x175c2f38331064e) (w 0x82460185e30bd6 0x9c401d82f305f2 0x310616a8c40864f 0x2044305829f05a6))))) (q (q (q (q (w 0x1e742bc87c70982 0x5b403a8149000e 0x1fca3e3c331023e 0xac412e83030fba) (w 0x198c33282d10c9a 0x1f1c0348c2104f6 0x143c05880c68f8f 0x193412e87db0ff6)) (q (w 0x2f7400b8c210cc6 0xbd413d816d01b6 0x5e19887c700de 0x1fe430581df0c71) (w 0x1bc03480751022 0xb540ed40b182d6 0x2f7406e80b105a6 0x5c0b5816700d2))) (q (q (w 0x5e19881f11806 0x3032058c5130941 0x5a0efc6ad14b2 0x17ac070803b064e) (w 0x9c42f185e70bae 0x11dc4ef401791fa 0x16442c489830aca 0x2fd448f403b8a96)) (q (w 0x5ac0b3807501f2 0x1af412740e18a96 0x300c5ea816c84e3 0x6c13d432780be) (w 0x2fdc1188c5e8f8f 0x76431c850d09de 0xdec4ea8797101e 0x1e2a277c4130822)))) (q (q (q (w 0xfac27748118db2 0xfac0ee44ef8822 0x1a402f8bdd01ba 0xcc4277816b02ce) (w 0x1d8420983ad0822 0x104c2f385d70bd6 0x9743f0881883bb 0x1a413f44ef97ee)) (q (w 0x3ec5e749df8462 0x1fac3ff879b0776 0x1d42774bcf8f2e 0x9e413f8c4d185a) (w 0x2fc45e7822b056e 0x277c209841106f6 0x152c2c889ac89df 0x2f561f58410979f))) (q (q (w 0x77619881dd09de 0x300c12e8c470fb5 0x1994616855b02ce 0x2f6c11582b704f2) (w 0x17942f189df06f6 0x104c20883eb0662 0x47a0eec01703ba 0x9f40b5816d007e)) (q (w 0x23dc09e87ac89df 0x18344b14bdb9162 0x13bc03a8bda97eb 0x2fde19885eb13be) (w 0x1d419889df09dd 0x1d3c05644ef97b6 0x1dbc3b5800f0d7a 0xf3409f812b136a))))))) (q (q (q (q (q (q (w 0xc7c29b854b0b22 0x23dc48188f50f5a 0x59a056c8f310fa 0x1bc05647ad81f2) (w 0x3142056c05900ea 0xc9c0b689df1096 0xf343b587190e7e 0x2b447989030f5e)) (q (w 0x13bc0d385d90bd2 0x89c13f40ad97ee 0x13be3068778864f 0x2b60ee80170159) (w 0x1ebe39586d90d21 0x35421282ed0551 0x14dc18f87510d7a 0x21f45e489ef0ede))) (q (q (w 0x30d448188b111ea 0x2f6e02c807500de 0xc9c61a8c531205 0x23cc5ed816d01f2) (w 0x17942f181dd002e 0x2c0d24017815a 0xa412780ad8386 0x1af43a8874f03bb)) (q (w 0xc9e3b789ef18aa 0x2f6e2a5813d0ad1 0x199200bc1f1002d 0x183449a4bf7844e) (w 0x303618f887c9807 0x972610c8610da9 0x5245fe4c478fba 0x31563a3877697fb)))) (q (q (q (w 0x26da62cc6df1495 0xea62ec3d70d7a 0x1ac201dc0e1028e 0x23f2070c82510b2) (w 0x142c25b4017802e 0x2fc45e88a5298bf 0xbcc3fa8c619856 0xbc461e4c6385f2)) (q (w 0x18e43d88c4a98cb 0xfbc5f88c4903c2 0xa40e1818f0c1a 0x178c4a783d91802) (w 0x5b407c810b117a 0x14dc63289511856 0x9d417f82f31112 0xec496826b02be))) (q (q (w 0x1a744a6872d121e 0x2952014c6a310de 0x253c4c986c705d2 0x1cb43d786d90bc6) (w 0x63c5228950831f 0x1cb401d892d0052 0x21bc34e894d08ea 0xa600b86a3121e)) (q (w 0x3c34782650551 0x49c38a87510d7a 0xc9c4f7876f0272 0x17944a78c35117a) (w 0x9ac01d892d0bc6 0x253401484750e5a 0x5c43786a30d3a 0x1b8452a401783e2))))) (q (q (q (q (w 0xee4c980299496 0x1faa0c7c39f1865 0x23e20e1c2f305f2 0x1e2a00bc901002e) (w 0x152c2c642758e2a 0x1ebe5ef89d4864f 0x2df23d8c7510ed9 0xfdc5b64c0187ee)) (q (w 0x12725b6c3150616 0x1b645804c33886a 0x305a624c6d916da 0x1dd260bc5910a96) (w 0x56c2c64c4b8d96 0x1a2417582a898cb 0x1af438a87510d1e 0x1322639c76f0ed6))) (q (q (w 0x3405d4c758db6 0x31e623a84b698ef 0x56c63dc12b0ac9 0x164c2c3858300a6) (w 0x23d263ec7270a96 0x1b743484c7f80ea 0x160c029815a9903 0x178c4814c838b0e)) (q (w 0xf945d38bcd190b 0x318e6318410990f 0x321c631803b1205 0x1e4a01dc0170e4e) (w 0x2fc65f88bd11856 0x143428885ff1052 0x24143068c638c72 0x31f447b8c870076)))) (q (q (q (w 0xee00b88f502be 0x23ca63ec42b0939 0x17ac458403b8076 0x24145d38c62990f) (w 0x17ec2f1890313fe 0x29ec47b8bbd1162 0x5c47a803b11e6 0x1c54345403b98fe)) (q (w 0x1a225dec6d90f02 0x3cc3c08c638e2a 0x15925decbbd0db2 0x5aa63fc54b0b26) (w 0xc2c1544c8983b2 0x144c31c4c8b862a 0x323e3938736991b 0x31741fb4c9186c2))) (q (q (w 0x5c648803a98bb 0x51c22c858c8077 0x325618f84289927 0x12d201dc1f10075) (w 0x99a64bc9f708ae 0x3266347868905d6 0x20e0418537096d 0x326e25b8027095d)) (q (w 0x159a64ec457095d 0x2ee41aa4c9f8256 0x32864f788b09773 0x1c9c39a4ca38bca) (w 0xec653c59d194b 0x154c0074017802e 0x32a63a087748077 0x712655c6df14f9)))))) (q (q (q (q (q (w 0x1b843c14cad814a 0x32c635d897e995f 0xd5200bc01711f1 0x1cd2659c13d1582) (w 0xf945fa4cb58e46 0x2ee41388352996f 0x9c638687130ed2 0x2f52058c0710161)) (q (w 0x30a42084bb985ee 0x32e622e8c2e97ab 0x32ee21786ab0cbd 0x18e265ec4df08a5) (w 0x18e2305c50d0c16 0x9a41494c319862 0x13b4274867c997f 0x1b5a618cc311983))) (q (q (w 0x1b6437b4cc390be 0x331e17e8412998b 0x160a664c69511fd 0xad411b4ccb8c4e) (w 0x31b63958c6c846f 0x1dc434486870d15 0xea43b146878e46 0x333e2828486999b)) (q (w 0x334639385a10e71 0x3232669c5a90e79 0x146c3234cd5840e 0x3366281848a99af) (w 0x2c5a66dc087001d 0x1d9a58bc3f70792 0x1ad41274cdd8d6a 0x337266fc769058e)))) (q (q (q (w 0x1b645b64ce18e9e 0x117c54f4b6d8e52 0x339629684c899c7 0x197a673c6b70df9) (w 0x1bc44db4ce98d52 0x1b1c3708b730842 0x33b635e876e99d7 0x4b4677c08b0319)) (q (w 0x33ce22d882899e3 0x2c7467ac3f70845 0x233434d88d499ef 0x61c023818c99f3) (w 0x2dbe2238b6e99f7 0x33f62bc880f0879 0x19aa592cb2512b9 0x1a2a67fc6b90492))) (q (q (w 0x18e2079c68901e6 0x19aa680c1f70c0e 0x19443344d038ca2 0x341e2a585889a0b) (w 0x15aa684c127001d 0x31746754b6f96de 0x342e1e9899299d7 0x3436392865101e5)) (q (w 0x1e72687c2b51809 0x2e8c688c14b02a2 0x13ea689c8290982 0x262c39b44f989f2) (w 0x10c433144fb8d6a 0x345618584209317 0x345e2d184450ac5 0x27a25b7c5a316dd))))) (q (q (q (q (w 0x2dbc1ab4d198b1e 0x346e29986fc96df 0x191a684c1391a11 0x347e2cb8d1d8a66) (w 0x27e24e3c35d138d 0x348621484230726 0x348e2b1802f0ac9 0xeda692c0ef02b5)) (q (w 0xede1ad83550656 0x15a2693c10902cd 0x169c4ca4d29876e 0x14cc2cb863e9a57) (w 0x4ec223856a9a5b 0x34c629c86449a5f 0x1a22408c7291021 0x1ca43728d3388e2))) (q (q (w 0xd8c121835a9a6b 0x2d363948b4c9a6f 0x31aa69cc50b0c81 0x18943c34d3b8e5a) (w 0x162269fc6df1a7b 0xb1c1264d418e5a 0x35161e9876e9a87 0x26b26a3c31b1455)) (q (w 0xf4c3b549ad8e5a 0x3486690835a9a93 0x352e121835d06b5 0x159a6a6c6670ad1) (w 0x326c64e4d4f888a 0x14cc2cb86bb193b 0x1b043b64d519a36 0x1cee1b7873a9aa7)))) (q (q (q (w 0x4b40e280210309 0x355629186468043 0x355e2c385030b11 0x356639385930b0d) (w 0x18aa6adc36706a9 0x35762c385890a06 0x33426afc36106a9 0x1c9439a4d6186da)) (q (w 0x35962d285649ac7 0x19f26b3c2ff0821 0xe4c3c24d698d96 0xdb439e4397872e) (w 0x19126b6c5b31ad7 0x7bc0b54d6f8432 0x160c02985869ae3 0x11f623e85849ae7))) (q (q (w 0x35ca6bac1f70821 0x35de393854b0b26 0x35e639385990e69 0x2ef26bdc52d0c91) (w 0x1b643434bbd8e4a 0x35f61a5866a8d0f 0x35fe35a86bb08a5 0x1bea6c0c07102d5)) (q (w 0x16d439d4d83863a 0x2141b482968e77 0x361e2c889b49b0b 0x4c42b24d898a96) (w 0x36362a585951b17 0x115c6c7c51d0971 0x364e38b876a9b23 0x365638687171ae5))))))))) (q (q (q (q (q (q (q (q (w 0x190a5a8cb510edd 0x188c68f4d97843e 0x36660f7840c9a3f 0x274a6cdc31b0df9) (w 0xf344e34d9d879a 0x368617386f29b3f 0x15aa6d1c0490135 0x188c31f4da5888a)) (q (w 0x36a62a785649b4f 0x1be26d5c6b50f61 0x56423e4dad85ca 0x153c6a7447d8c42) (w 0x36c6328866c9b5f 0x10a26d9c61d1425 0x1d4c2e94db58632 0x14043c34db78c3e))) (q (q (w 0x15346db4db989fe 0x36f62a88d729b77 0x36fe393859d0e71 0x35a4d6c5531359) (w 0x370e2988dc1814a 0x274a6e2c3610e6d 0xf6459f4dc787b2 0x147437d4dc98e9a)) (q (w 0x1bf428086f49b97 0x373e37186f49b9b 0x10326e8c471096d 0x13fc2584dd38406) (w 0x37560ac8585010e 0x160a6ebc6df0df5 0x4bc0e04dd9890e 0x16544f44ddb8422)))) (q (q (q (w 0x15442c349e9826e 0x19b46a186689bbb 0x36ba6efc71b1a87 0x84c0c34daf824a) (w 0x378e10584129bc3 0x1b5a6f2c6b90ce1 0x26425c4de785ba 0x37ae09b83569bd3)) (q (w 0x2e626f6c4c50c55 0x48c1ab4b9983d2 0x2640c54def8486 0x189462c4df18b62) (w 0x37ce1c2840a98b3 0x37d628c88350fbd 0x10326fbc5610cd9 0x137c22b4df98752))) (q (q (w 0x32aa64dc4af1936 0xea655c4c30a42 0x1cb42c285870902 0x90c19483528077) (w 0x270618289c09bf7 0xf6c36e83070de9 0xc1c14b4dfd8ede 0x16d439c4dff84c2)) (q (w 0x14fc2ba4e018e4a 0x1414025848a9c07 0x1a22702c4af0972 0x17042604e078e52) (w 0x1cb45e74e0989ae 0x1b643948690979f 0x38362d287349c17 0xb0c707c0310499))))) (q (q (q (q (w 0x384e3358e118cd2 0x1ad44e987670e2a 0x385e1ec88b29c2b 0x386614c82e30529) (w 0x19f434082dd04b5 0xaa41ed87b09c37 0x41408c879c8f63 0x153c095879e9c3b)) (q (w 0x36ce2a88db28f3f 0x1d9c164838d0551 0xd141974e1f8ed6 0x79c693434581da) (w 0x21c6438833c9c43 0x332e39585511995 0x144c711c1f50c71 0x1b16362866e9c4b))) (q (q (w 0x389e30c83ef1449 0x2a2a714c53f1685 0x4fc5d44a8b80ea 0x38ae0f4840c9753) (w 0xe645ca4e2d875e 0x38c60a78e269c5f 0x1982719c5ab1305 0x11d45ab4e358d52)) (q (w 0x26be4d785729c6f 0x5b2636c65118d9 0x1c7c1ab4e3980de 0x152c2c88d4e9c77) (w 0x1b6439486c69c7b 0x31ae3288c6a9c7f 0x114a720c7fd104d 0xd9c6684e438012)))) (q (q (q (w 0x39162cc8a1899a3 0x2922723c21f084d 0x1c4c6f54e4986ce 0x18143ba4e4b9492) (w 0x1ac43b14e4d8e82 0x32061308c809c9f 0x37ea728c6d91535 0x5b2729c35d077a)) (q (w 0x2c4455f4e5583f2 0x1212588ccf7163a 0x192267bc68b0a0a 0x14cc2d18e578432) (w 0x372e36f8dca9cb3 0x292272dc5a91969 0x16c44e44e5d8e4a 0x39861cc8a0a9cbf))) (q (q (w 0x16da573c5b115cd 0x398e0c381830132 0xee421e88151009 0x399638b8568900b) (w 0x2dca577c0f915dd 0x2640c24e678dc2 0x169c6c985649cd3 0x39b627f86489cd7)) (q (w 0x1922737c4cf0bf1 0x18e2738c5330b46 0x1c0452e4e7383e2 0x18e273ac84b09d2) (w 0x55c4d64e778a16 0x39e60188450935b 0x39ee35d852d0df9 0x87473ec5390c8d)))))) (q (q (q (q (q (w 0x3a061e989fa9cff 0x36ba6acc54b1ab1 0x1c8c6e24daf8b56 0x3a1639487369d07) (w 0x2bf24d6c59f1359 0x16c44314afd8b46 0x2d9634a8b6490c7 0x31ba743c69516b9)) (q (w 0x1c940794e898d2a 0x376e1e58dda81e7 0x392a6f7c3631bdd 0x168c4354e4b86ce) (w 0x2e463a68b9090d7 0x2ee2745c6951859 0x1a945f64bb983e6 0x31263948c4897db))) (q (q (w 0x77a746c52119c9 0x2b245b741df855a 0x1a34387869096df 0x1a461958dee8d1b) (w 0x325a63dc54f18f5 0x25326f7c4b5005e 0x1302747c69d0d46 0x2982748c5d50bc2)) (q (w 0x41c5f44a618c9a 0x314c38b8d4c97d3 0xf64749c76b0ede 0x1b8c2644e95827a) (w 0x114c14584a90df6 0xaa401884df049e 0xb1c2b2856906aa 0x1c5c38c87510e9e)))) (q (q (q (w 0xf644f78c530ede 0x2cf467c428b827a 0x2c64527889a8953 0x2c6634a8a60949f) (w 0x33e642a8e6110a1 0x218436b4e978d42 0x3a6e11a833e9d33 0x3a7612c805f04f5)) (q (w 0x1c8274fc74f13dd 0x137c3b74ea18ca6 0x29b63658a6c9d47 0x3a42752c5350c91) (w 0x15d2753c55d1c3a 0x3aa622f85470296 0x3a61bcc370601 0x117c33e4eab810a))) (q (q (w 0x2eda757c64d1d5b 0x3ac62b8849b0a7a 0xf5e35e83d70edd 0x3ace29985a30c7d) (w 0x307a75ac03704b5 0x3ade0b6816b01b6 0xe2a75cc14b0ae5 0x65e3a4819703ae)) (q (w 0x29423a4c6a311b5 0x15c40a58ebb88ca 0x12942b24ebd92ca 0x163275fca2d0ad2) (w 0x46a760c72b0aa2 0x398a761c5790f76 0xab411d4ec586c6 0x33be0998cee9d8f))))) (q (q (q (q (w 0x3b260ab8123030d 0x3b2e2d3821f0319 0xd7c5d4871f1a45 0x23420e82989753) (w 0xd7c09b824106b6 0x3b345af81829d9b 0x4dc0468ba90b2a 0xc6c1474ba986be)) (q (w 0xd5c195800f00a2 0x3b3e22985689d9b 0x2c443ac8ed1898a 0x2502769c3bd079a) (w 0x3a8276ac60d0c0e 0x2afc5888dff0e5e 0xd1c0b985951da6 0x16ac2d681751d9a))) (q (q (w 0xd1e09b835f1752 0x3c028831b1b09 0xd1e5d483470a9e 0x3c02889c1051d) (w 0x5d41a386910486 0x5d61de8ba906be 0x1074147825f157d 0x90c00780850306)) (q (w 0x2ea41af81370d22 0x97c6c2434782ea 0x2ea44e08abf001e 0x3b440d14ea1877a) (w 0x4dc750854f0f3e 0xf2c1de85ab1752 0x22320bac34702ea 0x3b3a0d1c8770bd6)))) (q (q (q (w 0x3c02b84830986 0x5cc0c082ed1bfe 0xaa44e38421150e 0xcac194823d0636) (w 0x352c1aa835b0e3e 0x2ea41af813702ea 0xa3a0b9c5950b56 0x3614007417584be)) (q (w 0xa340c641819752 0x31ec0c04347883a 0x4dc1af8173068e 0xaa41758a9a8303) (w 0x27040ba82a8868f 0xef4195800f010a 0x4dc1ad83570792 0xd1a0bacba906be))) (q (q (w 0x8f412183cd077a 0x1e22140c1750502 0xa041aa83b7168e 0x4dc142818900a2) (w 0x5ce0ba817306be 0xcac00780851451 0x2ea41af813706aa 0x5d40b9818102e6)) (q (w 0x7ac0fa887682e7 0x606736864282eb 0x158a140c52d0c89 0x189432243478b1e) (w 0x44442443b78a36 0x120e2e48826877b 0x16122e4c205198d 0x2c523c4c0470096))))))) (q (q (q (q (q (q (w 0x1dd23cfc72d08ea 0x26ba413c7450c1e 0x15ca58ac14f0c32 0x11aa5a3c14f0c22) (w 0x18544ea4ba99046 0x1a8424d4cc78c1e 0x25b6190896c9a97 0x148e29785230991)) (q (w 0x35c2297c71b0ad1 0x133c31c4d71829e 0x3a8628689d49cdb 0x24f26ccc3ef1b31) (w 0x227a766c8a70b2a 0x3b3676685930b5a 0x2272768c72511fd 0x23f2769c9290b42))) (q (q (w 0x1ff44214ed79992 0x96a76dce6f1db3 0x36c613879b0fbe 0x305417e89d49dbb) (w 0x3b8631c8e6d1dbf 0x3b4a771c0b303c1 0x1032769c7311d9a 0x3b9e1f78ee583ee)) (q (w 0x1e82774c0990531 0x3bae03d87a18af2 0x3bb611c879b0fa9 0x1e4c3f587c51881) (w 0x1c8c4824c418f36 0x96a778c7371ddf 0x1dea779c7e70fba 0x18143bd4ef58c2a)))) (q (q (q (w 0x62a41cc70b1072 0x19344c54ef7810a 0x2c8658d8b209df3 0x1bf277dc2150849) (w 0xcfa77ec5330d6a 0x399c3634eff845e 0xa5c01282908d8f 0x44408488b69ccf)) (q (w 0x87c2cd86489e03 0xb2c16481c49e07 0x3c1655a868c8597 0x3c1e0ac87890309) (w 0x17d63fc883d0be9 0x3c2630a845b0ae1 0x117c2308e1d1059 0x3c360f786849e17))) (q (q (w 0x3b0a787c14d0f25 0x17f44144f1181b6 0xb5c36a45fd8c06 0x2b8e1d38ae29e27) (w 0x15aa78ac42d14a1 0x111c09a8f178b56 0x18640a785729e33 0x3c7602584849e37)) (q (w 0x1a2278fc22f04fd 0x11aa790c68b00aa 0x5b2791c829103e 0x184c5914f2583da) (w 0x5aa793c77712c6 0x4440b44f2983da 0x3cb611783409e57 0x1922765c1351d95))))) (q (q (q (q (w 0x1ca43c14f2f8442 0x2ea63ce8ba89e63 0x3cce3358e0f0cd1 0x3cd60ab81250311) (w 0x3a79bc3ef0815 0x2912075c02f01d6 0x1d46b84f3983de 0xd1e2a583469e77)) (q (w 0x15a279ec54b1a45 0x14c2454b399672 0x3cfe0a9879c80a7 0x3d0615982b70cc1) (w 0x27c27a1c1111e19 0x10427a2c3210646 0xeb44ea4f478412 0x3d2e2188a609e93))) (q (q (w 0x2c927a6c22d04fd 0x1e8403c4b2588be 0x3d3e15984128f43 0x17ec7a8c14f12c9) (w 0x3d5638983529ea7 0x9e27abc07504fd 0x1541344f5993e2 0x3d7602a84869eb7)) (q (w 0x3b9a7afc7410ec5 0x1e6c3ef4f618752 0x175c5914f639c36 0x3d9e11383409ecb) (w 0x3da64ae87051d59 0x25727b5c111177d 0x4c40c34f6d8e12 0x3dc603f818a9edf)))) (q (q (q (w 0x15727b9c22f0675 0xb41264f758862 0x198c11b865e9eef 0x3de607e8a50846f) (w 0x1dd27bdc3210675 0x2efa7bec6090d9a 0x36627bfc1110862 0x183c2b84f818752)) (q (w 0x9ea7c1c45f0a8a 0xbe413f4f858cf6 0x2ffc28c4f878456 0x52c07f816897ff) (w 0x8c421c86629f13 0x9642338b649f17 0x3e3e30a84c09f1b 0x31527c8c3991b31))) (q (q (w 0x1a43cd4f9387d2 0x1d42504f9582da 0x3e6629a86409f2f 0x3e6e3a183a30ec5) (w 0x28327cec3990edd 0x8246fc4f9f8856 0xfb41f487ea9bf3 0x3e8e27984c09f43)) (q (w 0x71209dc13b15c1 0x2645b84ae18056 0xbcc7368ea096e3 0x7dc68085ff05f2) (w 0x3b127d2c3ef148e 0x10c442a4ec5825e 0x3ea637f867e9f4f 0x127a7d5c4ed13a9)))))) (q (q (q (q (q (w 0xb7c33f4fad80e6 0x143c4ea4faf85b2 0x142c2584fb19772 0x3dbe1088f6e8963) (w 0x3ece02f815102d1 0xe47dac04304f9 0xeac7d04fb788d6 0x1047884fb98826)) (q (w 0x3eee29f89650ae2 0x8c6008823104fd 0xdec7dec2b30fd5 0x9f413f879b05b2) (w 0x58c0a884110826 0x3d3c11d4fbf82c2 0x59613e827902ca 0x34443ce84670ae9))) (q (q (w 0x9f401a8e029e9f 0x3bd27e0c25908ce 0x10f452b88171f42 0xe0c1be840a9f87) (w 0x382432f4fc58fd2 0x13c42e58829086e 0x14fc7df89650aea 0x3f1438580ff021e)) (q (w 0x14fc7a7879b0f26 0x19347e080ff021e 0x319e21b8c668b97 0x2d745b284f30dad) (w 0x219c60c8e8b04da 0x2f7a7e0cc2910b6 0x1b343f584c10c1e 0x3064745826d16ba)))) (q (q (q (w 0x3d3c3cd885b1f82 0x3f1e7c682f305f2 0x193463380ff021e 0x13dc5ae4fc98a7e) (w 0x198c4148ebd04da 0x193429f855b0bb6 0x3f2e07f810f0f26 0x19347c68c671f92)) (q (w 0x3f3636b867e9f93 0x30ba7e7c5c50e15 0x2c8a617cebd08ca 0x3f465ae82790456) (w 0x15c47e9c4f31951 0x30bc4144fd58c2a 0x17da617c53f0f26 0x17da7ebc7fd1086))) (q (q (w 0x15c468885c1108e 0x14fc2ae84d30aea 0x12cc29985ba9fb3 0x12fc2fb4fdb896a) (w 0x17dc25f846a9fbb 0x34440fd8823108e 0x1640b4816d02a2 0x57c2b684591fb6)) (q (w 0xcc42e58f0c9fb7 0x338e03a8ce29fbf 0x3f267868fc91fbd 0x1e742ba805f1f69) (w 0xeec2044fb59a22 0x9f412e829f05b2 0x3f7e0b081631f0e 0x3f862ba84f108d5))))) (q (q (q (q (w 0x25942ba84f11f6d 0x3ed44118fbf0a7e 0x3efe07f810f0a7e 0x176c2e08fdf12c9) (w 0x1e4426088030fb6 0x2a74230845b0f26 0x3efc5f68431099e 0x42c198853f1f6a)) (q (w 0x3f827dfc0ff021e 0x1e744118f51029e 0x3f7e07f810f0a7e 0x3f7e7ef805f1ae1) (w 0x116c3ce88370a31 0x10c42678a9d08c2 0x3fc0878fdf17da 0x314254ecfbf05fe))) (q (q (w 0x2fb423084cf0b82 0x2a727dfc4f1021e 0x3f1a54ecf0d1f92 0x3e342e58c671f96) (w 0x3fc087853f0c9a 0x13a42ea88288b97 0x14fc31c85711cda 0x3f1c3018e909f8f)) (q (w 0x8240a88d110f26 0x17c03a8ba89f93 0x25942ba816b0c06 0x172c104853f1f92) (w 0x3fc0878331153a 0x176c26045cb9e1a 0x264c71888da953b 0x1e7454e4fc987b2)))) (q (q (q (w 0x3f7e35687629f97 0x17b47e580391ae1 0x15d42788fc911b2 0x43c29f814f12ca) (w 0x3c3408588ad01fe 0x1e7474845cb8b96 0x3efc2678fca9f93 0x43c2788ba917da)) (q (w 0xf3470b4fbf81fe 0xe0e1c187e89c2f 0x9ec13f82d104b9 0x14d629a86449f97) (w 0x3f8647a887d11f6 0x1bc31981e50bf6 0x30bc0a58f8902ce 0x338c7c68f510b82))) (q (q (w 0x338e3268c671f16 0x338c07f8b47185d 0x19347c68f8b18ce 0x13c43fc4ce38a7e) (w 0x17042fb8fd9107a 0x3e2629f855d09a6 0x5a27eccd111d21 0x3f8e688879d00be)) (q (w 0x20742ba800508d5 0x13043fd8d111fc6 0x10c426985c10c2e 0x3f9629f855d0872) (w 0x9ea7f3c3e516ed 0x17c2ba8fe98086 0x58c7e54feb82a2 0x3efc3c885750fb6)))))))) (q (q (q (q (q (q (q (w 0x3fc087853f1fd6 0x3fb630388fa9f7f 0x22c41ac871913dd 0x7947f04fef9c2e) (w 0x9cc230816b03da 0x34447da879d0aea 0x14fc30b85fb0982 0x17042f680ff021e)) (q (w 0x3e41138fef1206 0x178c7f2810b1f7e 0x3efc1138fef1206 0x338c7f280f90216) (w 0x2f0a2e5c5cb1ea2 0x172c4644ce3879a 0x3efe41e85f68b97 0x3f8611d829d0fd1))) (q (q (w 0x3f963b6873f0ee9 0x24127f7cdc712a1 0x23f47f8c8b11b92 0x3fd63a18e4e9fe7) (w 0x176c3fc89d510a6 0x3fe63a187629fef 0x8ec13e829b04b9 0x3f2a7fdcfcb1d8e)) (q (w 0x13cc2608ffd8fc2 0x13ac2604fff8cf6 0x52c6888cfd09a2 0x3fdc7df50018ade) (w 0x1a452b4fbf8ff2 0x15d40b484f100ea 0x15742e084d3029e 0x400e7a885cb0a7e)))) (q (q (q (w 0x3faa7fac39f1fe9 0x1f5c7da879d1d8e 0x24544ff89169f6b 0xdfc0ed4feb9166) (w 0x70c05983e7081a 0x1d2c385500585e6 0x3f141bd8679200f 0x4014209841102ca)) (q (w 0x1ecc3cd8ba90faa 0x35c45f8805f00de 0x133c7cb8feb03de 0x15d408584c10bda) (w 0xcc408780ff1f6a 0x170430c855b0a7e 0x53c7a8857509e2 0x59629f85cb2006))) (q (q (w 0x1e6c3ed87d51ff5 0x3fbc4624feb8f22 0x78c4814fef92b6 0x3ed426085ed03c7) (w 0x43c29f8b470662 0x3b1c13e4fb581fe 0x372c264500984f6 0x13c430c8fb4a017)) (q (w 0x240a7dac53f0aea 0x3ed40b2500d9fe6 0x172c7a89003029e 0x542498cfc82cb) (w 0x542498a568b97 0x3ed62ba816909e2 0x157426989650b82 0x59446450038a7e))))) (q (q (q (q (w 0x8bc3b0834082cb 0xb7413e500f877a 0x70c7dc8410a023 0xd02809cbdf1f73) (w 0x2f641dc5015874e 0x405e33d877a97b3 0xd0480cc2b70d65 0x32a427989d4a037)) (q (w 0x407e23289d4a03b 0xd047c481af0d09 0x3c3446f5021845e 0x3ed2810d0212047) (w 0x40847dacfb32002 0x14fc2ae84d30b82 0x40048079022a003 0x3ed2800c1651ea2))) (q (q (w 0x14fc2ae84d30b82 0x14d629a887a9f6b 0x5a40b3806f03ca 0x17ec4738aa9029e) (w 0x3ed432a853f0aba 0x3f8c42d86b2a043 0x2b2c1a083231e82 0x40841de822f0cae)) (q (w 0x3ed429f855d09a6 0x5a40378534877b 0x239c5548219029e 0xef42f8900f115e) (w 0x15747da86552002 0x3d442fd81650a7e 0xef40b28ab2877b 0x1f6c33e8fca82cb)))) (q (q (q (w 0xb444ea87e309ee 0x5a21dec27b04fe 0x43c0348c2b039e 0x3d420b2cf5102ca) (w 0xd020b2c1650c0e 0x3e8a29ac3a50466 0x195e3bc877b0b8a 0x2ace3cd8aa99f42)) (q (w 0x32a44b182df2039 0x3ed60b288c89f47 0x9e27efc3ad1fbd 0x2aa40e1825d0456) (w 0x3f12554cbdf0fbe 0x38c3cd879d1f82 0x102a7e0c64d0e16 0xa7c14d82d90776))) (q (q (w 0x1e417f827904ba 0x1f843d4865b1f96 0x2074411870b1002 0x3f045d4846b01c6) (w 0x149c26443bb8082 0x200679f84c08cb7 0x2d727e0cfb5112d 0x302c36b8e8b04da)) (q (w 0x3f1629984ae9817 0x10ac5578fe38b62 0x195429f857108b2 0x23ec29f855d1f82) (w 0x403e5028e5ea003 0xd7c09783cb1775 0x187c2644bbb9162 0x408633b870aa03b)))))) (q (q (q (q (q (w 0x12fc2e2882708d6 0x3fec0ff807888d7 0x295c2fb84652026 0x1f5c3d4884108d6) (w 0x205c40987d91036 0x10f4071880f1032 0x15c402084d319fa 0x1f3c3ee8ffa9037)) (q (w 0x972811c7f91052 0x33f2812c2790cf6 0x1f847fd502782a6 0x124c22f9022a053) (w 0x117c7fd502b88b6 0x1f843eb8a570926 0x3e14791502d8982 0x40b42198015003e))) (q (q (w 0x3e162ed8ca909e6 0x193c41687cf2051 0x1714815881aa053 0x15c402084d315f2) (w 0x206e29f896511e6 0x1f9412e846b203d 0x20843f187db0fce 0x23cc5ef82f90386)) (q (w 0x7c13f827b05a2 0x206c0018433002a 0x14fc2b8804109a6 0x1042698f8512ca) (w 0x11ae4b2853f0ae2 0x1f9602084d3204d 0x40a438585c52045 0x117c40dcfeb01c6)))) (q (q (q (w 0x1f963f2845b0926 0x3e1602084d30a7e 0x23bc478899911d1 0x40362ee900ca03f) (w 0x7a40ca83e703c1 0x20f43dc85f70166 0x408e3fc84c113aa 0x9ec33c8ffd1059)) (q (w 0xf9c0c981e09ffb 0x20fc3f185f703d2 0x13d42328fcb0fb6 0xb44020900d2046) (w 0x9fc17c82ff04f6 0x252c70589448327 0x23cc0c9901ea01b 0x25947c28015003e))) (q (q (w 0x11ac29f857109a6 0x27541cf8fbe8327 0xe7c7fc446b8bb6 0x21347fa87e29f0b) (w 0x11ac2328fcb0fb6 0x9fc13d82d105f2 0x1f942698015003e 0x104269853f11e6)) (q (w 0x10cc22d8a508fcb 0x64c2f887e4909b 0x259429f85710aba 0x40220c9cfb52002) (w 0x206438587d70cf2 0x295c21e80e30b8a 0x1f9602084d319fa 0x87c21483cd1205))))) (q (q (q (q (w 0x36744a44fbf86be 0x23827dfcfbf1286 0xbc47df88e7201e 0x1f947dfc01f04fe) (w 0x119422f83ff12ca 0x209a3f2c53f0ae2 0x38c2e2870b0cee 0x1f9400a85cb14ae)) (q (w 0x104269845f08ca 0x1f964b2853f0ae2 0x20643ec87d71ff5 0xffc7df843d101e) (w 0x10cc22d881a8fb3 0x104269853f0fb2 0x1f640a985ca8fb3 0x15c402084d30fca))) (q (q (w 0x23723ecc9650a7e 0xf3421447e583c6 0x1f663ec87e49f7f 0x4bc6ed83cb1a41) (w 0xd7c4588a091a43 0x17c46edc8dd07fe 0x3ed444b81930fb2 0x64e800853f0aba)) (q (w 0x3bd23ecc79d1565 0x13a42798639080a 0x10165ef82f313aa 0x2ace232825713a9) (w 0xfb4623cc470fcd 0x2acc79184f31dea 0x2f7c7c3840504fa 0x14fc2b8804111e6)))) (q (q (q (w 0x10127c3c5d512ca 0x378c03c440585f2 0x3a4455987a91e82 0x175432684651fa2) (w 0x1ea43d38aa89bc7 0x3bd410583ed00f2 0x3c8c27484f30c72 0x23cc5ef84051bc6)) (q (w 0x259429f85710082 0x10e42698f870baa 0x219460547a78862 0x1ea617988251e46) (w 0x1ea4554c4e91a01 0x1d2c1c08df28f53 0x1ea455488250776 0x1c2a1ddc04111e6))) (q (q (w 0x134c1dd474b8702 0x17544b2853f0ae2 0x10c421c85e50bc6 0x206a1ddcfb50f4e) (w 0x2574219845b0926 0x1e9e02084d30a7e 0x134c2ea8405148d 0x1016479853f0ae2)) (q (w 0x24544598dc9122d 0x145a3d4c8df121e 0x7c680827f05fe 0x1fe452b8831002a) (w 0x2aa440dc5d509a6 0xeec3d384050f52 0x178c4b2853f0ae2 0x3cfc74843bb8bca))))))) (q (q (q (q (q (q (w 0x7945dd44058082 0x15c420284e90c72 0x237432a85e50a7e 0x10e44b28fb5112e) (w 0x10481344058776 0x84445847a98ae2 0x3c8a5ddc41f1063 0xf943bd84f30cf6)) (q (w 0x9fc13d82f11776 0xd7c3d48015003e 0x15c40208897186a 0x178c0f147a991ba) (w 0x23c468588ae9777 0x1e9c3d48bbb11de 0x25947da83bb080a 0x1754269853f0ae2))) (q (q (w 0x15740c985e50bc6 0x13cc7f241938a7e 0x1dac53384228777 0x314c3548bf6880b) (w 0x17bc52847a78ede 0x1f1a3d4c1150bba 0x6c13f47c78022 0x274c47e48af8022)) (q (w 0x3f2c1f7901691df 0xbcc17c87e70fba 0x4400d88af04f6 0x6cc5ca4bbb8082) (w 0x2f7c5dd8f11035a 0x1040c98fb511e6 0x2fde4b2853f0ae2 0x2414605c74d1941)))) (q (q (q (w 0x116c5ff84a09943 0x84c72f88f51b93 0x17b42ed88fb1162 0xbfc65088971206) (w 0x156c7dd8011115e 0x1e2650c53f0ae2 0x9740e1827d0196 0x11940f083eb07ce)) (q (w 0x1ea427484f508b6 0x1e443cd87a30fb6 0x4540d681b10356 0x15c402080db1942) (w 0x23cc0d5c9650a7e 0x6c60c98fb517ee 0x13a46038c131fe5 0x28aa5fbc9031a02))) (q (q (w 0x301e44b88b106be 0xf346ce87a71145 0x176c7ff8ca89943 0x9ec02089030bda) (w 0x64c7dd80110036 0x259429f85710662 0x22bc1788c071f6a 0x6c40c98fb51f76)) (q (w 0xd7c59a4c078662 0x156c07c83cd1942 0x16c44924ca18a7e 0xd7c3d4818708b6) (w 0x32844a488a9043e 0x15c40208c070be2 0x25940d8814701b6 0x64c07c8fb50a7e))))) (q (q (q (q (w 0x7a480941b18662 0x328617a87e6980f 0x36761af821f1f7d 0x378e11483a50681) (w 0xd0413f84010685 0x37ce00a801f067e 0x3bd61cc89d31145 0xe9413c82dd0fcd)) (q (w 0xfbc205877b0672 0x4143c9879b0386 0x37cc3ec4f3f8232 0x1f662ae8de309a6) (w 0x2eec788879b180d 0x237c5ef80db0082 0x15c40d88fb50326 0xd025ddc9650a7e))) (q (q (w 0x2fba603c229055e 0x2fec3f34bef8e8e 0x3d042e54df3980e 0xcfc1a0827f0e0e) (w 0x195c1f987e70452 0x9fa6f9cbef1be6 0x134c6f94f878562 0x1043ce87930aba)) (q (w 0x37ce4b2853f0ae2 0x195a7dfc9d3121d 0x3f4617984010fda 0x1dec3a284f31fad) (w 0x97413e4ff38ef2 0x1f7421e849308be 0xfb47d087e7102e 0x2f7c5718fd11fe6)))) (q (q (q (w 0x8a41cc8fbf1fa3 0xc8c19f833d045e 0x25942b880411be6 0x14fc2ae84d30eb6) (w 0x3fd61cc89d29f7f 0x10e43ec8341121e 0x15747df8003045a 0x259429f85710082)) (q (w 0x3ffe1ed89d29f7f 0x8a448787e7059e 0xadc1dc5001845e 0xd0a807c66510aa) (w 0xee43f3833b07e6 0x1ad437c50139006 0xbc417d887f0a72 0x405e14d86cb204a))) (q (q (w 0x1dd43818ff50675 0x403c4879013202e 0x1042ad8bef2002 0x1d6c4b2853f0ae2) (w 0x3fd608b88b31006 0x3fd479fcbdf1e7d 0x4143c887db0f26 0x259429f85710082)) (q (w 0x24327facfbf0232 0x2eec7df8ff51e7e 0x259429f85710082 0x742188fea9777) (w 0x6c60d888dc9e7f 0x3efe117901b1091 0x21341e985dd1121 0x3efc451843d13a6)))))) (q (q (q (q (q (w 0x1043ce881910b6 0x134c3ad89650ae2 0xd027f5c53f0aba 0x3fac11684391dea) (w 0x14fc2ae896502a6 0x8bc2ad86649deb 0x1aa41e989d31146 0x3bd408b88911a8a)) (q (w 0xb5c8084ef59f6a 0xc843f383f30efa 0x20b42e282290e16 0x172c22f884d1f96) (w 0x15742698fbf19fa 0x1f6c3ce885b0f26 0x14fc2b880410f22 0xe64477477d92ca))) (q (q (w 0xcfc19e822f105b 0x3fae3ad877d0646 0x8b421c882d0681 0x20b629f855d1fd6) (w 0x87c0c285b1155d 0x9fc60c8e8a9fd7 0x10dc7f580591f96 0x8bc67c865510b6)) (q (w 0xf4c4584feb8eb6 0x1f6c7f5811711de 0x387408281190f22 0x14fc2b8804101f2) (w 0x3f2a7f5c965028e 0x20b27fac49308be 0x32c3d0482d9fd6 0x3a5e2188e969fd7)))) (q (q (q (w 0x6c45dd882d1de9 0xcfc191877c905b 0x14fc2ae822f0872 0x20b641688fa8efb) (w 0x15c40208fd11229 0x14fc2ae84d312ca 0xe8c7d14bbb867a 0xc8c19e8bbb0bb6)) (q (w 0x8b411782291be6 0x14fc2ae84d30ae2 0x176c1d98fa29777 0xc8c19087d9122a) (w 0x1045dd833f0682 0x157426989650ae2 0x54c4b24bbb8a7e 0x32a42ee83b89deb))) (q (q (w 0x1ffc7e5867b1566 0x301c3f387970fba 0x9ec13f832105a2 0x8b400a833f0682) (w 0x134c4b285710082 0x37ca7d1c53f0aba 0x2eec1ff8fa31dea 0x3bd62ed88289777)) (q (w 0x240c65485ed09e6 0x2eec08c81050f26 0x259429f85710082 0x20920d8c82d0362) (w 0xd0c3ba838309e6 0x1f747e543838e06 0x20b613d87e71566 0x1dec5ddc1cd0c71))))) (q (q (q (q (w 0x257c4ae867b182a 0x195c2748bba9fa3 0x1f6c3f087fb1777 0x20b417d8fd11f96) (w 0x17545fd85e117de 0x4400d88af04f6 0x15c402085e51f76 0x3ed40c989650a7e)) (q (w 0x257452b4fd18362 0xdec3bc500192be 0xb743bd50118e8e 0x2fec1dc827d1f42) (w 0x20944ea88070926 0x17842ea8e911e46 0x2012809d0110bc6 0x404c279845b1f86))) (q (q (w 0xc8c19e90012022 0x10411682291be6 0x15742f289650ae2 0x178c3be85e10baa) (w 0x3e8c6f9477d8a7e 0x1df419f83230fb2 0x259429f85710082 0x17845dd8e908efb)) (q (w 0x15c4020877d1c3a 0x6c47e889650a7e 0x24144cc8aae8363 0x1b643288e068efb) (w 0x70c1f5840a8fb3 0x1c2c19083330fce 0x117c426882f0b8a 0x8bc3c9879b19fa)))) (q (q (q (w 0x104269853f045a 0x3fd43d0827e900b 0x1f9c3ed81c31772 0x1043c987910f36) (w 0x12fc2e38ee29777 0x1004203882d0f6e 0x9fc16881c305fe 0xc845dd801504f6)) (q (w 0x378c402833f0682 0x240a200c04109a6 0x21342ed84078efa 0x8b41178cfd091a) (w 0x1d8435944bf89a6 0x3fd467e88491e82 0x1e743c8885b0fb6 0x15c4020855d09a6))) (q (q (w 0x1c1c1a089650a7e 0x176c1dc477d867e 0x1e5c41687ff0bba 0x9ec13f8c0705a2) (w 0xd04190877d002a 0x134c20084bf067e 0x14fc2b880410aba 0x116c21e44bf92ca)) (q (w 0x20f442187f9102a 0x20ba3bec4d30bee 0x116c22f87b7904a 0x203c232864e8fff) (w 0x1c2c3ff843d14ae 0x1df6269877d0ebe 0x9f403c85150195 0x1ffc4129006900b)))))))))) (q (q (q (q (w 0x54c25f4bbb88b6 0x6c47da819312ca 0x1e840f98408897f 0x70c3f3827d07d6) (w 0xe2a6f9c79b0f26 0x20bc33c8df307ce 0x17142e3870b1e16 0x464082879b0a7e)) (q (w 0xce419b8229045e 0x37ce4f88df29f47 0x20ea7e1c2131cbd 0xcec385839b0b8a) (w 0x3fd680c88549fa3 0x401e45883d311e5 0x328277ac5ed1de9 0x1ad433842fb85f6))) (q (q (w 0x70c15c8df29943 0x37ce3cd8321066a 0x9ea809c20d1dc5 0x1f9c17d82d10f42) (w 0xe8c7bd50178f26 0x40663d08fca9ef7 0x406e1f383eb0fcd 0x2bc16d87a104f9)) (q (w 0xe740d487e703c2 0x1e4c80d81e90812 0x22647f189068353 0x124c79f5023921a) (w 0x1f944794f3f88be 0x133c13984a0a04b 0x3e8c80d85f70816 0x211c08b82290672)))) (q (q (q (w 0x972813c55b1c3a 0x70c13c840b07d6 0x3f44814c321066a 0x117c70e853f204e) (w 0x3ea41c54fd19e16 0x70c0e38ba90dae 0x103425d826d05e6 0x3e8c80d85f70816)) (q (w 0x1e4c11483370672 0x219c06d81190f36 0x45c0208e1d108e 0x12ee25d8fdc9f47) (w 0x7cc38583350825 0x9fc13c87a10cf2 0xe6c190838a9fbb 0x3f7417c81c32036))) (q (q (w 0x1e6c3c985c50b8e 0xe6c0e18f589fbb 0x135c6f9833b074a 0x1e6c7ee85f709b2) (w 0x3f447d184bb1752 0x1e6c3c981170a7e 0x1e443ed8e1d108e 0x37ce06d80410232)) (q (w 0x1ac42058ff90385 0x40a419d4f59a036 0x13042328f590452 0x37cc1d485db0bda) (w 0x387442d879b0f26 0x10408c87910fb6 0xdf381b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8412530502476195242009),(16,65288930955623952536486021),(20,9408979023552425992373),(29,8523395679932774531204),(41,1035945575865442455),(65,972888033719361671),(74,65289410570967669760229521),(86,65893393982524857099845765),(88,3837359656632179695633),(112,4021840617514677665836),(117,108312298430598),(121,1121527164602957921),(143,25389360799404313821626372),(157,1031443076219117701),(161,954848893111279751),(178,50779349004302458756079641),(185,959372835650085017),(186,85771571437601),(192,123709555335328),(199,572025876515348512),(201,3407744426338527382975780057587732),(202,2878034374362090676251),(203,3357577669831729274895),(206,1126021967331434643),(209,1134992877668802576),(212,9500808875687322531972245601630848591288881692676),(213,2018388960061860836579449611054378009279791125),(216,415986241059241028724246356009),(219,102265387180181),(225,1819489987478298665),(238,4624929188316085767854326434472084),(239,563007134804353069),(241,106115019817084),(280,3837377657284981858309),(283,722988418740655753939327975428),(312,76473671809121789301661864),(314,9408947493957323702462),(320,123709957972128),(325,1139536064345972893),(336,220455974060076),(352,139100838830254),(357,1067448230181314708),(381,1783457341564592145),(388,7121298997548305088657),(403,9076798001594171441302),(417,69825297104947),(418,102266997989525),(419,123709488275652),(449,314465183056003779485535461394),(458,1108009767241474203),(459,1148553159809392795),(475,1148541613930782880),(477,76473265800574641451425863),(478,1159772156797833466235783947336243416435589126),(491,16980025517),(493,139100905914525),(495,9298023808193998979227),(507,140200686117036),(512,9500808896107588083775340839508711285533786144786),(514,76471679380615642940956766),(515,900789203028844613),(565,20771215912809855775658588500188823580),(574,8302007728900203028615),(577,14757823148216879308818),(595,1071976021816303792),(596,1035937876733272169),(600,7969898772232433369169),(605,1567320846488952860),(607,415984427043277268429660561428),(608,224306412503116),(616,3837283095438648746009),(631,69827176439870),(636,38387453479846891496267846),(637,139104932896952),(657,123709689569425),(659,1013428677173125280),(663,124808865546388),(666,454899300049461268),(672,3136320334185749331972),(676,118211795386440),(684,118211795820692),(700,213856219611140),(706,999917878962077846),(709,1013428127551529110),(740,292766964148019217),(741,30225949715258441121996806),(762,3542180232303420735516),(766,1783478785128718412),(767,69825498669118),(768,29319956358351318570876972),(773,53331616145440),(807,213861857525859),(811,15053115172981817532478),(812,328785314934104084),(813,8302016736649146867872),(834,47830903496724),(835,140204444541154),(838,130857387475110),(840,1031423831812808851),(866,8449626711987856973988),(867,9408979023550479843517),(910,1022418282630906004),(925,1121531560635736217),(932,9371702663459204046949),(933,441397847553171506),(939,9076816018191502762162),(958,136128899329957095056909733520793298763780),(963,140203706269886),(964,999917878961578119),(966,88516524711956),(967,9187586551327504261254),(968,216055242866692),(969,218254266122244),(970,1121531561441304760),(971,213858904293420),(972,139100368650304),(973,222652312633348),(974,224851335888900),(975,8523409192380991725769),(976,21761550277852453192908804),(978,3252489),(979,76471494881629913486237764),(980,3136297789245886709766),(982,81915763957782),(983,314465183056012789434441646124),(984,1139540459775164573),(986,8412724170455587283040),(987,3763586205431351590988),(988,3350799),(990,1643869942170574854),(991,3252501),(993,3350805),(995,468396903785209861),(996,3350811),(998,3350817),(1000,3252517),(1001,3285285),(1003,3350821),(1004,140203236565190),(1006,3252519),(1008,3350823),(1009,216057927548972),(1010,106111328813108),(1011,217707194990636),(1012,1819486138784964626),(1013,222105241501740),(1014,224854020571180),(1018,68723839295520),(1019,3350833),(1020,213861052039244),(1021,216060075294796),(1022,220458121805900),(1023,30226798351064124178899015),(1024,27204041026120535813177348),(1026,16874467857841361336077452936325797195027180967784073895395332),(1027,3350845),(1030,1139531116745236680),(1032,1148555359436914878),(1033,3252549),(1034,3285317),(1035,3318085),(1037,17281992426350936409030090912361357353),(1039,3252551),(1040,3318087),(1042,222657145061452),(1043,69826371084375),(1044,217709342736460),(1045,218259904036963),(1046,1159761266432580034302558510024558872509874182),(1047,222108194734179),(1048,106113677860892),(1050,3318097),(1052,544472392338743929706584993514618278592562),(1053,15053110685878018850874),(1055,3219805),(1058,3318109),(1060,3984965149811403989012),(1061,572024229395554336),(1062,1825632291587963895034968969199622),(1063,9408979012007151444116),(1064,3984965149812410720297),(1066,3837377668281373466665),(1070,1148541615004664012),(1073,1040455222470844551),(1076,959377234770149510),(1077,1013427027636813958),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1081,18135842856281025699545094),(1111,468400752277233669),(1127,9371909852130196578344),(1131,833231906056503320),(1137,9187433413538822389784),(1143,16980082788),(1187,977347096280104984),(1198,463922444504809545),(1199,463924093772251215),(1200,6936804533563372576901),(1201,69827377741886),(1202,51682885672982),(1203,69825297276990),(1204,108313439240333),(1205,53332152991769),(1206,382838957635182617),(1207,7121289988699581522068),(1208,9408812373322977894598),(1209,130857387319462),(1210,140203706269907),(1211,8449581680390435315848),(1212,8043501078399339872396),(1213,51682885394454),(1214,1139540462594072724),(1215,17114833132),(1216,9408852906269715611798),(1217,7969952822025367494789),(1218,126456656355462),(1219,123709958062281),(1220,1067452076055625780),(1221,3837377684775725768740),(1222,833250047998459944),(1223,495453140528439366),(1224,977347095474798616),(1225,17114833084),(1226,972894631594729625),(1227,140204712665269),(1228,17114833125),(1229,864760406010003520),(1230,756674014953111592),(1231,201766424133708),(1232,977365238222061640),(1233,1139536614974464201),(1234,8006751703236677795904),(1235,106115288473640),(1236,101715093749800),(1237,101709120864280),(1238,1040449724912705683),(1239,572017632124526614),(1240,869299194305118377),(1241,833265441161150488),(1242,972894631594926281),(1243,140204713017532),(1244,837769048171552933),(1245,119307279958088),(1246,689132662241525788),(1247,1112492474403037332),(1248,106115355779241),(1249,6825997952931338715164),(1250,972894631259349140),(1251,869298094323605664),(1252,123709555286176),(1253,8006589573650897764380),(1254,84122639433780),(1255,9150274193224595308596),(1256,553999935549767716),(1257,16980418748),(1258,3320765255823988736044),(1259,136904298913976),(1260,7969894260931123920968),(1261,846777897163399315),(1262,959370087072440467),(1263,3837377657284981891077),(1264,968384434159108228),(1265,140203571675311),(1266,139104999710901),(1267,16980590653),(1268,118211795656857),(1269,7342632896587577229447),(1270,468429891147554852),(1271,139104999612573),(1272,31131979875570177766735876),(1273,105007722922016),(1274,101715093651496),(1275,972890232944377992),(1276,105015844151461),(1277,16980222140),(1278,7969952819276588228755),(1279,140204712566941),(1280,17114800312),(1281,136905707921577),(1282,6641553030194527731764),(1283,869295894495002760),(1284,725165861937872960),(1285,16980082797),(1286,47834460618772),(1287,9261373529272213880982),(1288,139104194699472),(1289,1139532766213980314),(1290,139104194699440),(1291,46733808001044),(1292,140204444418232),(1293,139650796069031),(1294,8523301086745796616327),(1295,1144045712428294318),(1296,130855844028613),(1297,139102180974761),(1298,572008835561537558),(1299,118207768879236),(1300,869295894495019144),(1301,9334921797191997825177),(1302,117110136283270),(1303,959350843269759108),(1304,117108257235078),(1305,972891882211803145),(1306,136901614051380),(1307,136901613223960),(1308,65288783381671362859958405),(1309,1031448573777617060),(1310,972890232944361608),(1311,972894631259349128),(1312,83023128215684),(1313,4095636601008770613294),(1314,69823350833184),(1315,69825498456112),(1316,1121531561441165465),(1317,1148557009711120606),(1318,130855776870576),(1319,900803498021822473),(1320,3320765255821304053764),(1321,2140029502323630850052),(1322,139100905971886),(1323,30226466255621554296102916),(1324,554002134774620196),(1325,103912238432364),(1326,572010484829143110),(1327,1139536614974398660),(1328,3837386693623106936873),(1329,486445941139333188),(1330,109413085282471),(1331,138001528119390),(1332,3837377660034230853670),(1333,9335160511064878760114),(1334,11812069457),(1335,139104127500494),(1336,136903761928288),(1337,8412616123095850721344),(1338,123709957996577),(1339,1071976571437711533),(1340,15973613741),(1341,16711868629),(1342,1135037963283595468),(1343,101716705206406),(1344,140204578291884),(1345,562985691106377760),(1346,117112149426308),(1347,869298094524981415),(1348,47830903496712),(1349,436896997510029337),(1350,97311141625888),(1351,1071971064886034464),(1352,1031448573777313925),(1353,83015275585544),(1354,16711999672),(1355,810733700538114069),(1356,8412616103304641421340),(1357,1135037963283333292),(1358,1837537373148790860),(1359,3837377677628094857224),(1360,3726625148994528288793),(1361,184665178586136593),(1362,954878033391034500),(1363,9076816018191838306482),(1364,436896997912928321),(1365,4095636594410358423596),(1366,83015275585556),(1367,125357748035653),(1368,136901614182452),(1369,2089311044680134223620899460161575),(1370,1040433780048076967),(1371,8523247041900530950301),(1372,1067469673342738564),(1373,554002134774620228),(1374,3837251568591855493145),(1375,106115557138606),(1376,103915996954781),(1377,105565935485101),(1378,139103590695076),(1379,382843355278901268),(1380,828761849185280148),(1381,382835108740366361),(1382,10469777493),(1383,71333560125763489279221905),(1384,1139536614974136484),(1385,864776896871931929),(1386,38387896237737305700835372),(1387,328780366661976069),(1388,328785314934104086),(1389,238708374114467845),(1390,3726571094801937383449),(1391,7674624745369370738828),(1392,7268863929742976516229),(1393,382841706011574301),(1394,9076811516241478590614),(1395,68009493773195773224362132),(1396,292766963879641105),(1397,1121531561642467481),(1398,136905708183705),(1399,118761550553109),(1400,136905708282057),(1401,972895731307806868),(1402,140202699579488),(1403,562985690770677785),(1404,69827176357953),(1405,486445941139071012),(1406,1031448024021803144),(1407,1121531561441239193),(1408,15973589168),(1409,136903627808952),(1410,572013783363952662),(1411,4058752127208035762198),(1412,85767611424789),(1413,9408708775686396182673),(1414,1139511872942645421),(1415,9663946777),(1416,1148524020201070752),(1417,6936754982421794029713),(1418,69826371051545),(1419,77076142303933757819977876),(1420,4464575992129231691817),(1421,106115557081245),(1422,869295895300382880),(1423,8412562077158187901096),(1424,8301904129064263073949),(1425,38387490413869084560539692),(1426,3837386689776091471910),(1427,1013428676904648840),(1428,136904298799288),(1429,626454486181141358698677706820),(1430,1013431976446255264),(1431,1013428677844263072),(1432,136904298659993),(1433,1130506872912519316),(1434,76471494895158853034983492),(1435,463922444504735766),(1436,64383048193579887799058468),(1437,846777897163235461),(1438,1035937873579024425),(1439,139105000005820),(1440,69827377684542),(1441,463918595878494230),(1442,9334921797192333394068),(1443,50033618206745),(1444,1148553160883462334),(1445,1022420481855627428),(1446,140204511650014),(1447,9408965512751396298927),(1448,9335065929974206136480),(1449,130856984846512),(1450,8302021240249378193558),(1451,1040457422433992870),(1452,3837283095438514528273),(1453,869299742986707031),(1454,495453140528439334),(1455,14362534021),(1456,8301827554674377588872),(1457,6936718953624775065733),(1458,544992186539229222),(1459,463926292795432998),(1460,139104060145787),(1461,69827377684545),(1462,140203236270257),(1463,557137400394735482188583993492),(1464,8302007721203017785497),(1465,139101174472878),(1466,1108016365720871110),(1467,69827377872958),(1468,8523409190730717003911),(1469,138548934615101),(1470,1148553159809417388),(1471,1130533264211607716),(1472,1139540463466348708),(1473,572013783363952665),(1474,68915560935102388437680265),(1475,76473007636265341965115548),(1476,623990997887383082222459519124),(1477,130857253478605),(1478,140202833862860),(1479,139105000071341),(1480,77078282130749907755303060),(1481,8449437547607555735699),(1482,69823350931488),(1483,292763116058705949),(1484,69823350874141),(1485,2109620692289712716710386317246500),(1486,8486403092793753395252),(1487,140203572125872),(1488,9408979023552426016954),(1489,14647138180724011745284),(1490,222657480679500),(1491,17046183999),(1492,30830486416546749686530052),(1493,9371972920119112179817),(1494,125357748330601),(1495,123709958062287),(1496,140202833805519),(1497,7969952806079227281540),(1498,9408708773486836179104),(1499,117112082432069),(1500,4362461201),(1501,171522917990551467650971406959234030977074),(1502,1148554809681100897),(1503,382843355748802580),(1504,1148557009710989502),(1505,9335079425378516115624),(1506,144131132672245765),(1507,1148555360442638431),(1508,106113676836880),(1509,88520819679252),(1510,1148557008100319422),(1511,1040449725718405270),(1512,46731391868947),(1513,1148540514956067020),(1514,31435871794158843363450912),(1515,16980082875),(1516,37479061866046405432672284),(1517,968391031027835037),(1518,25389360799403214108672004),(1519,69825297129531),(1520,1026932878649893029),(1521,1067478469435760805),(1522,972894631594729629),(1523,972894631594729605),(1524,1823973793681547270),(1525,3837377677628564643848),(1526,3726625152843020312601),(1527,8523595835),(1528,1787975784061992985),(1529,564565040962561218607280554141),(1530,69827377766462),(1531,135451790442911191988505561191017594015796264702222341),(1532,69827176046639),(1533,69825296998447),(1534,3320765255821773955076),(1535,3542180230654153293840),(1536,1148553159809441964),(1537,1144030860094988372),(1538,4575283472122610548780),(1539,238717721305751572),(1540,905332389907144840),(1541,140204712566812),(1542,12953460752),(1543,558506283218092081),(1544,2361444477154332344336),(1545,3984965149810598518789),(1546,3320778767723590647824),(1547,1040453574143418569),(1548,1639378441399271473),(1549,981902929958609095),(1550,25390246441303524050518020),(1551,25390246441303524251942918),(1552,1783486482179801134),(1553,4612176966317611827237),(1554,4612172464368527114300),(1555,468430992672219143),(1556,468430992873758767),(1557,382828510462550021),(1558,486445941273698340),(1559,141574580437455128254835408601861110939652),(1560,3837386691975785865248),(1561,3837377671030823256069),(1562,869298644079050780),(1563,121332028120386467543837097988),(1564,19647221428669554555518988),(1565,200664764760108),(1566,140203236393136),(1567,486445941273698372),(1568,127961125034878453847724438508667156873220),(1569,9334867750697800335508),(1570,14610258205025279508553),(1571,3763397025106856566790),(1572,140203236368577),(1573,131400163344478),(1574,57181383270436),(1575,103908211408928),(1576,307036333451750000147088588804),(1577,1139514071965794452),(1578,69826370846779),(1579,37480722140567033904218156),(1580,1148557009711014095),(1581,69826371149918),(1582,1148557006153965749),(1583,972888033719287889),(1584,25691813696313195137073177),(1585,1130538762374013126),(1586,609133602644441523648273203334),(1587,468429893161099341),(1588,140203236507838),(1589,9076870067985376272585),(1590,1148544913942175945),(1591,468430992873545735),(1592,118211795779732),(1593,1139545961158721724),(1594,131407143452876),(1595,113261375807631),(1596,8523368657784785150088),(1597,118761551470739),(1598,887266306096152584),(1599,136903627808916),(1600,1108012515215138985),(1601,74357129233564152391467154),(1602,16912228437),(1603,10470006881),(1604,427876601364160520),(1605,12953534641),(1606,436900845800652817),(1607,16711868600),(1608,136903627645109),(1609,9076798001593969074199),(1610,869298094524858513),(1611,68916741666347340694356100),(1612,9076838540037124849798),(1613,71637267500358471861739718),(1614,68916741666351189388239046),(1615,7969952822025031950483),(1616,139103590449316),(1617,1139548156825706581),(1618,16711876823),(1619,16711868617),(1620,69827377872990),(1621,1148556458747240655),(1622,7564011834922329342097),(1623,1148555360443285679),(1624,17114833101),(1625,7859141737249454276765),(1626,17114800344),(1627,105011884302433),(1628,3837386691975651647561),(1629,4612154448320548937801),(1630,1067478469435760772),(1631,69519728665474378209755270),(1632,468430992672694351),(1633,1765480330611507246),(1634,1148547662855405744),(1635,38386900045993434027507756),(1636,126451958227045),(1637,1148538315999994054),(1638,563017030878896181),(1639,1076486768202145926),(1640,136903627546777),(1641,136903493492920),(1642,436900845800595473),(1643,8302034751047723458720),(1644,1035950524204638342),(1645,905307647540011140),(1646,16980590821),(1647,9335178504569244393604),(1648,16980418779),(1649,9335079428127295185064),(1650,123709689569486),(1651,125908041703600),(1652,1067410293070250052),(1653,9408979023550479794357),(1654,16980082861),(1655,65288783476248604302254213),(1656,65288783381671362860032133),(1657,14610226678178284904519),(1658,9408708775686396280992),(1659,609136323133382041686701817990),(1660,9334520931188180688937),(1661,7969822190145161560199),(1662,30225949719762040749342724),(1663,125909249466541),(1664,53332153073729),(1665,129757876101284),(1666,129757876101316),(1667,9076770979996407218326),(1668,99516339626118),(1669,140204712665245),(1670,1121527164602982497),(1671,4575283472122610548773),(1672,1842020078028251140),(1673,232759931426677612220204130308),(1674,869299194305118383),(1675,1031448024021876937),(1676,123709488275604),(1677,129757473218736),(1678,1013431976446206112),(1679,1148541614467653792),(1680,7121271974299864113305),(1681,118761551708293),(1682,85222352937094),(1683,238708374383042582),(1684,64383048373767858728108166),(1685,1013427028241064089),(1686,123709958054089),(1687,972894630990553221),(1688,123709957603473),(1689,9076870067985174880457),(1690,1148544913740783817),(1691,8449455562006065258644),(1692,1013431976445870161),(1693,1071983720075550921),(1694,1148548761964372158),(1695,140202833731774),(1696,8523368657784919343254),(1697,8449626707038980866180),(1698,139104060186781),(1699,9334921797191528063129),(1700,139104999710877),(1701,4464566973385440542788),(1702,8744788132365077880980),(1703,8449581680390569533588),(1704,626466576952123676612821041328),(1705,1139548160047816892),(1706,8302034751047723122833),(1707,9076770979996205965462),(1708,1121518367436087446),(1709,9187325324955051303060),(1710,628947897160002727845331353750),(1711,9187347846801680384148),(1712,136903627645081),(1713,16711999704),(1714,1121520016569286804),(1715,292768063391268881),(1716,1076417492459208774),(1717,136903694753945),(1718,136904298733721),(1719,1013431975909269661),(1720,47833118089224),(1721,9076798002144061571207),(1722,53330676531248),(1723,1121518367436087431),(1724,16711950551),(1725,123709555318944),(1726,8707894651363075236021),(1727,1139541011276013700),(1728,328780366661992465),(1729,130855843733649),(1730,7121235938906178003079),(1731,968391031967555785),(1732,118211795853513),(1733,972894631594533017),(1734,118211795460249),(1735,972891332455989384),(1736,564565947730744439868826386564),(1737,16980271292),(1738,1130525566757953671),(1739,1013431976446140569),(1740,69823350931481),(1741,129756332302505),(1742,9335065917328211706009),(1743,1139516820744904864),(1744,129756332171439),(1745,7379449814194140029060),(1746,1031443076219478164),(1747,1148541614534877392),(1748,118761551200403),(1749,139103590383803),(1750,1071986467646464175),(1751,1031441426146336915),(1752,127008962543780),(1753,1139534415481462938),(1754,7121289990348245041297),(1755,1148541614736162970),(1756,140201759989950),(1757,1148541614736187546),(1758,9076798003793396162695),(1759,136903627710648),(1760,62871706577752443885592712),(1761,7563957791726800871560),(1762,136905708019893),(1763,139103590326429),(1764,17281911279381360920289159400036368392),(1765,140201625723056),(1766,15839387824),(1767,129756265054383),(1768,8523368653936427344008),(1769,436884902144081949),(1770,534855084371945943980223701127),(1771,140201692881072),(1772,4990042282019735149658621567631494),(1773,869278847164907548),(1774,9076798003793396162710),(1775,8449559153044570308740),(1776,68010047175511386971357332),(1777,292763115857453076),(1778,125907236135076),(1779,1648386740299874343),(1780,7969930299079092674713),(1781,7859141737249454194841),(1782,1144037465621381325),(1783,68916741666347340694462600),(1784,68009493773195773224362134),(1785,11510485168860083342362289076021050284735084027925),(1786,10884011393588319059984),(1787,8449626718586067517589),(1788,4612122903329531928601),(1789,8449455565305607004329),(1790,1139540463600345245),(1791,1040432680737775752),(1792,1121523314298650777),(1793,47834460635158),(1794,72241804197143180798927044),(1795,1148548762367180998),(1796,224307687710798),(1797,140203236311206),(1798,136905708282069),(1799,887308094182588581),(1800,71335072983966311997833381),(1801,8707894651363075195048),(1802,139103590318248),(1803,1139514621720789020),(1804,828758550046343304),(1805,88859885128367218314510342),(1806,1842018980395655174),(1807,139104999694510),(1808,29139004497942),(1809,53332622835729),(1810,53332622778385),(1811,69824827367446),(1812,463918596079820822),(1813,35738289143837),(1814,68723839320093),(1815,103912372183072),(1816,69824827367449),(1817,7859258841835083341957),(1818,1067410293070250020),(1819,1040457422434017446),(1820,184665178586120209),(1821,950360688592978068),(1822,1031442526463664276),(1823,140204712976574),(1824,27204004159657838140555282),(1825,1026932878649892999),(1826,1148554809278390456),(1827,8301904132363334844569),(1828,1121531561441140889),(1829,1121513417351659673),(1830,572025879535558743),(1831,110016861820443817507520556),(1832,9408974511706863960236),(1833,1031430430090764457),(1834,130618134431408136),(1835,1013428677374386333),(1836,1013427027637182621),(1837,140204444393673),(1838,1121523315103957145),(1839,123708548317337),(1840,16979435581),(1841,41210611658986026705938331489403060372),(1842,138003005079700),(1843,828759099802173573),(1844,65289410611503914898604180),(1845,9335065928323797557396),(1846,53332622811168),(1847,12839492371139302924316),(1848,123709353959584),(1849,53332622835737),(1850,4685909891720273322016),(1851,114905475432480),(1852,954875284611965093),(1853,139103322087600),(1854,1013431976445870225),(1855,1013431976445812881),(1856,139101979811997),(1857,140204444229813),(1858,140204444541112),(1859,544996034964398118),(1860,544992186538844167),(1861,544994935452770340),(1862,15101280465),(1863,1035953266741813289),(1864,224306882322510),(1865,9335083942722307268756),(1866,1139536614101786781),(1867,76469022657601429519638569),(1868,1783494729120989230),(1869,454892702778163205),(1870,3837386660635610390535),(1871,139102919237789),(1872,240187571441019956135555612716),(1873,139101979844796),(1874,1013428676904353937),(1875,29319587441485343072100358),(1876,463918595274121235),(1877,761192459464155268),(1878,4058752127208774099017),(1879,4058752127208975425609),(1880,527407190828243891917175726150),(1881,123709958037705),(1882,1324083581899038729),(1883,207996898847158476719700115462),(1884,423386199231766547),(1885,255042852133805447216663412740),(1886,17115717215089039464917264092310323204),(1887,7859258841836291530886),(1888,9408839397120100843670),(1889,15717068780756244143063044),(1890,41210611658986026595257867047414210710),(1891,10773348927599706152964),(1892,65289927187903518518485139),(1893,68009936535594184767242373),(1894,977398225181523992),(1895,68916630976877348584063108),(1896,16712130662),(1897,1121515609998917656),(1898,139652338819167),(1899,126459139006569),(1900,191870819483724),(1901,37480021200333676290342940),(1902,2109625644048246373605766527623172),(1903,1825617434191872281639170223775790),(1904,16118796218247631997453358877349625888),(1905,5476483349289677751891024563798022),(1906,53330676531260),(1907,69825498456124),(1908,7416419876731041906841),(1909,21762140573662811898560516),(1910,30224768984008543076139012),(1911,16712130686),(1912,16711614590),(1913,2140029502325107515398),(1914,217711691604046),(1915,65288783422205408773849223),(1916,3837386693624247951396),(1917,7121298999746992775313),(1918,1139536614907257008),(1919,454892702778335252),(1920,954848886466486293),(1921,1013428127618572441),(1922,8781690619463803961513),(1923,67103352950413652806238343),(1924,572004986935435337),(1925,247617931981227831982626873365),(1926,47833118089236),(1927,1787942797505085444),(1928,15717068780757343856017412),(1929,1648378493358686257),(1930,222854899623056136557652131844),(1931,959377234703098004),(1932,117111478493317),(1933,69824827506713),(1934,963883583378350217),(1935,3837377660034230853640),(1936,1108016365720846471),(1937,30830929165428868883472390),(1938,13745237663752),(1939,314474553411819013518439956524),(1940,13745371881480),(1941,382835107062530056),(1942,454896551270359060),(1943,1013428677374386321),(1944,1148555359906750654),(1945,8707894651362471149736),(1946,65289927318509556509859976),(1947,69823350931504),(1948,69823350833177),(1949,391853304118059033),(1950,118761685950597),(1951,141571921717750138777988500200609546387462),(1952,468429893160902701),(1953,391859901187923993),(1954,31131795439656287464644612),(1955,436884902143983641),(1956,309512213530320782689804173358),(1957,31435871794169839217975337),(1958,3837161484502867968005),(1959,123616465476733266517180420),(1960,51682885672985),(1961,122601385664537),(1962,1112492474403037348),(1963,3837251556495415607321),(1965,126457193283751),(1966,1035941177416278183),(1967,69827377856572),(1968,572025878662881333),(1969,257522661627091286292695138308),(1970,314474553005990655442641436716),(1971,90713736257556),(1972,4058752127208505663561),(1973,382843355748802585),(1974,463922444504735795),(1975,65289853441461269392728214),(1976,65288783381669163635449991),(1977,454896551270432809),(1978,454910297112125460),(1979,810742502202318997),(1980,222852783928994738480156295172),(1981,68723436593188),(1982,572024229798355023),(1983,3726625148993857298457),(1984,572025876515299353),(1985,572013783632502857),(1986,68726725025851),(1987,4021858607171692167176),(1988,2515256504055548257719871319736324),(1989,3837377684775725506565),(1990,4464575992130506661895),(1991,15053115173532513001548),(1992,103912372183065),(1993,69826370871355),(1994,122405252013124181435760646),(1995,3837283095438514528281),(1996,8302034751047320469649),(1997,68726724976693),(1998,16980475965),(1999,108307734503444),(2000,1819524072808636460),(2002,314466089897991983743378079785),(2003,31435797935129352399659049),(2004,554003234286264358),(2005,33551012273072582468943916),(2006,3837283095438648746001),(2007,468430992672546863),(2008,240187571441019951737509085201),(2009,391835709247488007),(2010,6198651001501764984857),(2011,807168341448865030987638505513),(2012,122106193546838133239447581),(2013,232759024658408804971605827588),(2014,1819487788455018533),(2015,901257829137542566309928443924),(2016,6198790622437203173461),(2017,123708548292761),(2018,1013428676904665284),(2019,14610258207224705490976),(2020,3579051199150140997636),(2021,88859885123832280323784710),(2022,906210193757602914019672703014),(2023,53882177339442),(2025,572025878461669447),(2026,572025877991931983),(2027,4575224925327454732316),(2028,29319661241972433906491396),(2029,1520394232134984153813761259759732322619469025425339088900),(2031,563017030409134125),(2032,1000343807017002160010809196548),(2033,1013420430366113945),(2034,9335115454171709292638),(2035,105011884302446),(2036,3837242545447534395399),(2037,108902321440297268943149516860191005523972),(2038,15033163863),(2039,9371761210254561148956),(2040,1139536611953852444),(2041,314474250221092885632207274012),(2042,7383104137806016770796299418509353),(2043,309515236103133249541176148012),(2045,48855051566222284086320996748709904388),(2046,257521754969624567618824372230),(2047,139103590269085),(2048,17115838926879937729609419262651834372),(2049,3689740674640413638676),(2050,67131490230869530513710367312277798918),(2051,139100905013276),(2052,722988418703555085364703068164),(2053,1148537765438759088),(2054,8265033149016020140128),(2055,430137516931621567235545261637282111455260),(2056,69825297096763),(2057,26310040203242103070567701192208623209058383560710),(2058,292763115253374996),(2059,141569428867573553478963633728785825710084),(2060,400189345531952892270221690553292030001156),(2061,217707664891948),(2062,1148541615004565708),(2063,810717210481557556),(2064,4501505510174121058354),(2065,59849060059344948137820184),(2066,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755816,get4 s2755816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31341d483a50d65 0x37cc117885110aa 0x10470e885b0ab6 0x128403990129be7) (w 0x17dc14f8385099e 0x211c2e2883b0712 0xb6416d81e09eb3 0xb5416981e085b7)) (q (w 0x3b8a7d1c2db04f2 0x662771cfa307ea 0x1cc1068ee30b8e 0x1c2c19083371f96) (w 0x117c7858ef51eb2 0x387429f857108b6 0x1f2c3e287b31012 0x4643c887db0f26))) (q (q (w 0xb82785c55b022e 0x1e840578805039a 0x3d663c887a304fa 0xb54169820d03c1) (w 0x1f9c7ac82d585f6 0x1e4c3d5809f0f96 0x145406383029eb3 0xe2c0e6880504e6)) (q (w 0x19dc7ac829f032e 0x17142e3870b0cf2 0x1fcc3d585f7013e 0x2ea43c887a30f26) (w 0x32a0cbc0410976 0x1e8405782e1039a 0x19dc16a80af84fa 0x27c43f381990e16)))) (q (q (q (w 0x1e4c3e587c51076 0x3fac13e42d58082 0xe2c33c81d5038e 0x32228ac0410e16) (w 0x2ca064c20d0396 0x9bc06481e1019e 0x145437f83890cfe 0x2ea43c987cb0f66)) (q (w 0x9f2059c29f0082 0x32c38587a10cf2 0x2cc0e681d7070a 0xa7c0208ba90dae) (w 0x32e14f8fcc8167 0x33e0e681c70715 0x31c0eb81d50715 0x32c37f8303019e))) (q (q (w 0xa7c059826d04e6 0x12f426c84cf05aa 0x8a419b8339032e 0x1e4c3f98867106e) (w 0x10442384bb1752 0x405c13c40b381b6 0x1abc15c40c793e2 0x32a061c0c30197)) (q (w 0x1e8406181e1017a 0x83477140bd84fe 0xfd405e80c385f6 0xc8419a80c70536) (w 0x1e4c3e587b31012 0xdec0f040bd9752 0x9e406280bf05f6 0x1c2c7fe86790f42))))) (q (q (q (q (w 0x17142e380bd0676 0x12ec5d487930bee 0x31c06182b8817b 0x202419083350332) (w 0x1e4c3e587c50f66 0x1c2c33c82788187 0x31e1dc883b055e 0x9e406280bf03c1)) (q (w 0x1c2c7fe86790f42 0x31c1c0837b06fe 0x136426b80c30676 0x2ea405980bd097a) (w 0x200c42d88470976 0x2ce02080db0f26 0x2bc13780c905b5 0x3102057c7930f96))) (q (q (w 0x2bc17d82d3041a 0x1c2c3a181990fce 0x1eac1148337013e 0x36c3c987cb0f8a) (w 0x397c70588a4813f 0xb6c80681e511ea 0xbec13c825304ba 0x1e4c3e284590332)) (q (w 0x1f6c7e587a1120a 0x14fc2b880410f22 0x20bc04f8f7b12ca 0x3bd427484f308ca) (w 0x3c2c05985ed0bb6 0x4643cd87931c3a 0x15c46f9804101b6 0x27e08b89650a7e)))) (q (q (q (w 0x171c14f837b2025 0x31342fb900f00e6 0x10c47d38ef51f96 0x1f2c3d9845b08be) (w 0x12ea057c22f1006 0x298442a8ba90ec2 0x46408b855b10a2 0x37cc0578e1d108e)) (q (w 0x387442387910fb6 0x27c08b81190f26 0x36c2b880410362 0x14fc7da84bf12ca) (w 0xbfc2678df4813f 0x6c45784a11f96 0x3cfc3d48fbb0022 0x1032057c45b08be))) (q (q (w 0x6a480d81c3073a 0x2ce0f4879b0f26 0x2f617c83ab0825 0x36c7dd81e90166) (w 0x259429f85710082 0x16c410e80948167 0x239c44a88e110f6 0x2cc45782ff0356)) (q (w 0x3e40d88fb5015e 0x10425f80db028e 0x27c4b2853f0ae2 0x23cc2f887e4815f) (w 0x1f8412e40b39f76 0x2fe22d845f0982 0x23cc061cddb112d 0x6c47da80b3022a)))))) (q (q (q (q (q (w 0x27e057809f097e 0x2be2ae84d319f9 0xc8c5dd874b0679 0x2ce29f87ff109a) (w 0x17847488e1d0aba 0x31622d853f0baa 0x14fc4b285710082 0x193c41c40c78bc6)) (q (w 0x203c40a839b0806 0x13cc21e833d0c72 0xc191895f09d2 0x14fc2b884011036) (w 0x156c2f085d512ca 0x172c7a640c9818e 0x400441740cb99fa 0x201c1dc83810e16))) (q (q (w 0xcfc40c88170452 0xc191843d067a 0xc84168882c819f 0x8b4603833f04f6) (w 0x33c67e85cb0196 0x1042f2855b0192 0x31c4b2853f0ae2 0x3f1a064c5e10baa)) (q (w 0x36c08c879303ee 0x32e29f85710082 0x14fc064855d12ca 0x9e47d1825c819f) (w 0x65e19083370332 0x20ec1c4838503c1 0x20e20cbc1970e16 0x9fc12e8337053e)))) (q (q (q (w 0x7340fa87a104fa 0x1e4c3e28007032e 0x20bc06d87910fb6 0x1e6c4af84f309ea) (w 0x65e2b8804101b6 0xc8419b82fb2031 0x6a63c887db0f26 0xa7c0f081f50605)) (q (w 0x20ec1c48385053a 0x1e4c3f981a90e16 0x65c06d879b105e 0x33c748895f09ea) (w 0x3242ae81191c3a 0x15c402085e50baa 0x27c06389650a7e 0x27c2f18fb50362))) (q (q (w 0x15c45fb901e818f 0x3eec008801b04fe 0x17540d88fb50a7e 0x64c04f85e50bc6) (w 0x84446140c9818e 0x225c1af8429166a 0x14fc80f88f3186a 0x4400d827f05e2)) (q (w 0x64c2ad8fb51f76 0x17942f180c9018e 0x3efa063c1b1013e 0x10e4191879d10b6) (w 0xcfc2f085e30193 0x2142067c22f0aba 0x216c2f0855b1fea 0x259402080cf1c3a))))) (q (q (q (q (w 0x31c04f853f0ae2 0x3062067c09f0bc6 0x193416880410f7a 0x8c47c58c1304f6) (w 0x17947dd80110036 0x31c04f8fb50bc2 0x15c44b280cf0326 0x310c48a40c78a7e)) (q (w 0xd7c1ad40cf91be 0x27c2f180c68327 0x8b480a85f6813f 0x13043fe879d1086) (w 0x31e30b815302aa 0x2234492850b1f59 0x65e6988e5f0c8a 0x2ca0d4c99911f9))) (q (q (w 0x3f8c059c92508c2 0x11640d489491152 0x134c2e080c70aea 0x181c29f855d0856) (w 0xe647b38b80818f 0x25440d5c6b513a6 0x157421580c712b6 0x89c65040c78a7e)) (q (w 0x10b4230884c8363 0x15d40aa8e1c838f 0x14fc21681c70982 0x16c468e41cb820a) (w 0x185c30881ca83ab 0x22342858b588397 0x24940e58d310c8a 0x230c2fd821303aa)))) (q (q (q (w 0x181c4a441cb822e 0x6a40ebc8a90396 0x8c67da809f018e 0x148412ec74f0991) (w 0x84c14086450ece 0xa6c76a894a8537 0x256c4a888c50d6a 0x31c08b82311156)) (q (w 0x27c2fd8fb50ada 0x180c42284ba818f 0x1acc60283a710b2 0x17046f18341189a) (w 0x3fa2118c22f1092 0xa6e0aa85750072 0x185c30884c11c3a 0x8bc21b829f8a7e))) (q (q (w 0x8c40ebc1d719f2 0x31e0638fb5013e 0x31e0638619013d 0x65a118c1ab11f9) (w 0x252410f81d50166 0x10ac11889151152 0x15742e084d30c0e 0x2522059c5fb0a7e)) (q (w 0x24140d488a90396 0x2ce30c80b30c0e 0x157419f8c4d0191 0x8bc14d81d7045e) (w 0x3ed404f80c70166 0x5542ba40b38a7e 0x326031849e818f 0x65e11483b10681))))))) (q (q (q (q (q (q (w 0x10e470483230f39 0x8bc2ae8849067e 0x3cc20e5c53f0c2e 0x183c7c741d78db2) (w 0xae630b84c08463 0xb8216ac3230f3a 0x2002139c27304de 0xcf43be85750c2e)) (q (w 0x17b42f185f105aa 0xb5629f855d0b82 0x127c13e82f50a31 0x1184031883304aa) (w 0x95652b87fb13aa 0x10f440b88591c9d 0x13ac2ba8035093e 0xc84199825509e2))) (q (q (w 0xb6e14d82290e06 0x1a0c21e8817105d 0x13dc01a803f093e 0x954385857509d6) (w 0xcf41d1875f0efa 0xb5414d822905b6 0x17042f685e30be2 0xef212ac53f0aba)) (q (w 0xc841d982d1105a 0xd0413d827f0e0e 0x41168015067e 0x15742e085ed04aa) (w 0x17b414f42558a7e 0xb6e12a833705ab 0x1ca432886d90d15 0xae670e82b885c3)))) (q (q (q (w 0xbee23080630939 0xcce2f682f31fed 0xcd620581d30825 0xcde30b83338666) (w 0xbd4169820d03b5 0x1c2c3a189d50332 0x119c01e827d1056 0x5542ba80390086)) (q (w 0x3bd426087cd0f92 0x17b42e085e30a7e 0xce415c83370c2e 0x17042f682d50452) (w 0x3ed412a810505b6 0xf605985f1013e 0x17b414d829f0395 0x27c29f803d045e))) (q (q (w 0x185c77a403d8166 0x2d0c2498ffa8167 0x10f43ce80e30aea 0x76e30c90248397) (w 0x210c2fb81b503d2 0xe1c1be86070ffa 0x72c00180190fd2 0x13043ea87df101e)) (q (w 0x134c2e088250ff2 0xe30b853f0aba 0x3220dac7d51fc1 0x209421e84f109d6) (w 0x414d81b5102e 0x17042698003000a 0xf404f853f0aba 0x6440a980e68007))))) (q (q (q (q (w 0x70c0ca8c388193 0x9ec13f825705f2 0x7c00a80191f96 0x1f7c0f480c90f3a) (w 0x134c41284c11fae 0x27c2e080030c2e 0x31a001c53f0aba 0x452b801988c2)) (q (w 0x10f440b87d4818f 0xd401f849f2012 0x427884eb0aea 0x402401f85748193) (w 0x295c3ea846100c6 0x32600080c9104a 0x134c064800303b5 0x27c01e855d0b82))) (q (q (w 0xe04f86070a7e 0x3b1c2ba84671f6d 0x1ea414d82fb02aa 0x1f5440e8103022a) (w 0x14fc41287fb1fae 0x6a47f740e78ab6 0x4542f780e6822b 0x39e80f86170b82)) (q (w 0x184430b80c914a1 0x39e0738902822b 0x1ea20c8c7150cd1 0x186407341038206) (w 0x181c001803d013e 0x1b9c5254003813e 0x4425040e78e52 0x87c58b8422832b)))) (q (q (q (w 0x6b420641a986be 0x133c0ca41b38366 0x9ac303809e832b 0xfc01a9008836b) (w 0xd7c44b41db8aea 0x1f4c27881da841b 0x46c3dd87c10ff2 0x22ea0edc0050002)) (q (w 0x22c212ac211043e 0x17c4061429f825e 0x23cc135803d02ca 0x9ac00180c38bc6) (w 0xccc17c833485ab 0x9e433c882e85b7 0x1d7c0e1823b0e16 0x1f4416d839f075a))) (q (q (w 0x15d42788ef5104a 0x14fc7618f1101be 0x170416a8165007a 0x8ee2f6826b013e) (w 0xbcc17c861708d5 0x76c11d88af05eb 0x27c29f85c10bda 0xb541358165007a)) (q (w 0x15d20edc5f1036a 0x54c40981cb0efa 0x20a426087d50fbe 0x32430b8ba5022a) (w 0x32430b82da8193 0x27c2e0855d007a 0x76c2f685f10bc6 0x32613582d50a7e)))))) (q (q (q (q (q (w 0x7c00a82f504fd 0x17b42ae85f10bc6 0x9ac04f82d503b6 0x9ac00180c90a7e) (w 0x2acc61482788007 0x3e2c3268fca8193 0x46c00080110036 0xc9406487ea822b)) (q (w 0x19843ae86ad0e16 0x1e413e40c98c9a 0x27543d281c31772 0x3c8c5598829104a) (w 0x324115865d1f0a 0x20940a985751e46 0x14fc30b80050b82 0x9ac2f6809f02ca))) (q (q (w 0xc21884390186 0x3edc7c281c280f3 0x3e3414d85750cba 0x209440f879302aa) (w 0x10c403c86171052 0xc2f6853f0872 0x9ac04f80c30b82 0x324611865e80f3)) (q (w 0xb6405f40c98c9a 0xe2a08dc2790816 0x46c80281c303a6 0x3f2c3ae876100e6) (w 0x20a43ee88250cca 0x13c479184c10f72 0x1b4c139411b8b82 0x2ee420881d11b92)))) (q (q (q (w 0xe7c4ea81c307d6 0x46c1158c23184a 0x209443280c91e46 0x37c06e857509e2) (w 0x3262e0800501b6 0x2cc3df87dd0229 0x14fc03c855d0192 0xc2f68165007a)) (q (w 0x9ac04f80c30bc6 0x17c4135809f0c32 0x2ce381876280f3 0x9ac01e80792049) (w 0x30e135809f0c32 0x240a064c1030ab9 0xf9c0e1407980f2 0x4562d8898681bb))) (q (q (w 0x193432f811b955e 0x1aa45d0872911fe 0x1d344c98767078a 0xffc32a85fb120a) (w 0x30c001807911f6 0x59404f81b5112e 0x9ac01e88dd04d6 0xf6698887c8007)) (q (w 0x9ac04f86190005 0x1e636586fa8007 0x10a404fc3c907ed 0x2afc67a40c3884e) (w 0x30e0618305061e 0xfda0b2c0031191 0xc6c2138429079e 0x72e04c8b26836b))))) (q (q (q (q (w 0x108c214830f07ed 0x76e11f8de483a3 0x127a115c56d1da9 0x31744d8423b806a) (w 0x27042134273879a 0x7441e883c107ee 0x1c4c1948ba085ab 0xbd6088889685b7)) (q (w 0x309c70d42fb91ba 0x2abc0498c08864b 0x8e2199c42b10fa 0xe42ba43358cba) (w 0x1c0c19d43378f3a 0x53c19b8d7086fb 0x29f219bc53f01fe 0x24c440437f8db2))) (q (q (w 0xe162d88e688703 0xe1e1cd83a50fd5 0x2dc219bc3370981 0x379c5b243898b62) (w 0x46c47d43bd931e 0x72e2d881ca8237 0xd5a200c64d0cc5 0xcda216c24305b6)) (q (w 0x185c2e08f0d021e 0xd7410c80c2866f 0x225c47d833711e6 0x240c45885ed1f82) (w 0x11ae0f381668187 0x30c249c5f11205 0x23cc2f783368187 0x30c4cb88971816)))) (q (q (q (w 0xcde21c855c8187 0xfea061c6070185 0x2b043c381c10726 0x23fc3948c810db2) (w 0x51c2ba8b4308b2 0x4bc57388f50a7e 0x84c69080031192 0x12842858644897b)) (q (w 0x2140078691155e 0x12f40c18059011a 0x4bc1098ae711ea 0xc46489f51162) (w 0x12fe1218db0897b 0x30c2fd85f10979 0xb946dc44bd9fda 0x97c26e828f0992))) (q (q (w 0x3c31f84d99b6e 0x5dc0bd8351036e 0x10020dbc1230266 0xd5c47e811b044e) (w 0xb6c00188c9085a 0xf145d0872911fe 0x136208dc5fb1326 0x3c0d08645010a)) (q (w 0x48c0998351036e 0x29545d087110236 0x264c0d38767078a 0x240c0f1874d1816) (w 0x17ec00188c913ea 0x12f47f680c30c0e 0x46e07c8f0c8187 0x6de04c85b10311)))))))) (q (q (q (q (q (q (q (w 0x5aa0f1c3db1325 0x30c46e442d80b6 0x10e401c807a8187 0x15d40b481ed0862) (w 0x1e940a781672006 0x1ee29f855d1dea 0xaa2063c65d018d 0x388225ec3070622)) (q (w 0xfac4ea44d9829e 0x104c2068321055a 0xe9c08b8ae30682 0xcdc7c4451583d2) (w 0x4440a7900300f6 0x18bc06180030a7e 0x1ee44b86171fda 0x225c2e3c14f08d5))) (q (q (w 0x1ee061807b022e 0x232445881b511e5 0x26a431788b11412 0x87c10988b2836b) (w 0x6d600181b48bef 0x22c2308c07b1fda 0x36dc264464f8426 0x27dc28d80ef01e2)) (q (w 0x16c41c284b702ba 0x116423088f50132 0xae401981550aea 0xae629f856d01f2) (w 0x7c3b180c70f39 0xcf41a087030646 0x185c26082b90aba 0x170429f85ed0752)))) (q (q (q (w 0x3fb403d86110c9e 0x31e00188c90186 0x117c0f180e711fd 0x142c47a84070936) (w 0x240c32186450b62 0x1ec32785fb018e 0x23ca063c8b11fda 0x1ec7f680e7843e)) (q (w 0xae630b851483c7 0x17bc06185c103c6 0xb5448141e3818e 0x26a4464840791e6) (w 0x31c2f8807b0006 0x31c2f782b903c6 0x386a03dc0c30b82 0x1ec48240c38c9a))) (q (q (w 0x31e7a8889680f7 0x16425841e380f6 0x31215cc16d0c72 0x1f6c06140c58862) (w 0x14560f28e628963 0x26ac481883105a9 0x23cc00188c902be 0x15d60f185e30bca)) (q (w 0x14fc22d80c51d4d 0x27fc46e40c58bc6 0x178c48186119162 0x82c73b46af8bca) (w 0x26421583330966 0x32c2ae88f51332 0x31429f857108b2 0x14fc2b889650082))))) (q (q (q (q (w 0x78c03d85750d5e 0x1dba062c165190a 0x2c2444b43338586 0x1abe614840e8aeb) (w 0x1bea369cd091121 0x60c36c8e0b0512 0x128410988ff0a16 0x116447a88b108be)) (q (w 0x3c4400888c9036e 0x1040af80f90ab6 0x51c00189f50be2 0x1ca437386888513) (w 0x34dc47f871d1582 0x2abc458845f0486 0x232422c81b711ea 0xa242ae829f0006))) (q (q (w 0x51c001853f13ea 0x1a4400742898be2 0x214049808d1112 0x1d0e17889f2853f) (w 0x14fc2b8828911f5 0x4072144c8dd12ca 0x23fc3948b4d18b2 0x23d43a6845f1962)) (q (w 0x1d2e22c83891206 0x15c23aec42b0395 0x23ec0b2853f0e96 0x78c03d80c50512) (w 0x116c0e380c88513 0x2ba064c5dd0a7e 0x7c0e387630cba 0xd042ae87030646)))) (q (q (q (w 0x19762ed853f067a 0x6d2062c0c511f5 0x6d60f180c50be2 0x26a446480e7080d) (w 0x78c06281b50006 0x101e22d8ef4836b 0x104c20682fd2035 0x16c404a474b83e6)) (q (w 0x22b446688790426 0x84c10e8876812b 0x1d7c1c288f48ebf 0x3e40a3874b012a) (w 0x41408c8793080e 0xc2f883a90cba 0xe1c3a540958082 0x9841ed44079772))) (q (q (w 0x1ca432889930d1e 0x1d2e6408e1e8cbb 0x117c47f87291c7e 0x116448188f50e9a) (w 0xc464864f070a 0x45c07c8095028e 0x1ec4b2853f0ae2 0xa2406281e3036a)) (q (w 0x1fac17b80cc8c9f 0x14d403e84e909ea 0x1e4c05787a31052 0xd0400f87910f36) (w 0xe9c2ee80c90642 0x22b443c815315c6 0x14fc2ae84d30082 0x6ac0e58a9880fb)))))) (q (q (q (q (q (w 0x14fc2ae842b1186 0x72c44040cd8426 0x1fac80d840905ee 0x1e6c3c980af0a6a) (w 0xc841a081c7003e 0x2b8c1d385dd0646 0x84c10e807d019a 0x1040af800303ca)) (q (w 0x14fc2ae842b012a 0x190c293901c80fb 0x33647a85b1076e 0x22c4557865d11fd) (w 0x334246845f1206 0xede29f855d08b2 0x177419181c70199 0x1f40b283b715c6))) (q (q (w 0x1ec4b28571012a 0x193c2ae80c503c6 0x1ee14481b50a7e 0x241203ec5e51189) (w 0x25630c807b80f6 0x39b468884e90981 0x58408786390baa 0x53c44d40c58c0a)) (q (w 0x6d604a80c6819b 0x71c38586771e45 0x13cc02081530706 0x157429f85710eea) (w 0x1d044b285ed0bb6 0x27920f1c07b0a7e 0x1c2a144c3cd1666 0x84456643838ffe)))) (q (q (q (w 0xede0da821f11f6 0x30d476284051185 0x178c4b285e5028e 0x1cc42b685570c5e) (w 0xa3420f440980f6 0x117c521428d86b6 0xf2c2f889cb0bb6 0x32a427982df051a)) (q (w 0x17b40c181870ae2 0x258c4b283e5028e 0xedc204807b0a7e 0x6d4001898d012a) (w 0x367c48141b582ca 0x5941db81b5051b 0x97c042828e836b 0x3e40f1828c8813))) (q (q (w 0x2540b283b7036a 0x3c520dac8dd11e6 0x43c3ce41e38866 0x2dac03d428d81fe) (w 0x13d616f86d4876f 0x3fca327c4cf0941 0x78c0818f11032a 0x10457c83ef0e8a)) (q (w 0x259406d83b70ae2 0x57c03d853f1e12 0xa7a081c1b5012a 0x18e42898af913a2) (w 0x156c0c481e50036 0x17942db8e631e22 0x15b42ab81030c5e 0x15c402081470e62))))) (q (q (q (q (w 0xd8c0af809512ca 0x6d429f848d02ca 0x176c1c1410380f6 0x3fca0cac53f0e82) (w 0x2dac1f781530192 0x145431c43838082 0x134c24783830c5e 0x15b42ab81030aba)) (q (w 0x51c29f85710e62 0x1ec0da809512ca 0x15c2081c16506c6 0x157426989650706) (w 0x340403d80f90a7e 0x40c07c855d091e 0x6d429f80950ae2 0x23ec0db88f48207))) (q (q (w 0x51c0b2838386c6 0xede04a89650206 0x103c1cc8d3711f9 0x78433180c10a2b) (w 0xfbc0cc85170dfe 0x1fec3e4883315f2 0x6c31c84e91d22 0x398c788855b03ca)) (q (w 0x18bc2f285e10baa 0x15b42ab80db076e 0x1040a38bdf0e62 0x2544b2853f0ae2) (w 0xd8c0af807b036a 0xe0a060c10302ca 0x3d042074199828e 0x1dec3678b231dc2)))) (q (q (q (w 0x3b8428a41e18c9a 0xfbc3bd81e10d9e 0x79431c84e91e46 0x66431785d51cc6) (w 0x155c060855d09a6 0x51c5ef87310ada 0x259429f85710082 0xd8c03d81b5012a)) (q (w 0x23d2060c10302ca 0x337448f41999be2 0xd8c0c585b11206 0x8741c4888083c3) (w 0x23ec14f845903c2 0x2c8c1d5840f05fa 0x7a43ce8f230872 0x1dec7f9865709e6))) (q (q (w 0xfbc0a9873f0e8a 0x51c5ef8b6b15f2 0x259429f85710082 0x157456684d300f6) (w 0x40c06080f9025e 0x6d429f809502ca 0x1ec71888968183 0x319a060c0c1036a)) (q (w 0x30446e41038c9a 0x59615a833a8183 0x6d63bb8f130815 0x19120f0c2fb0ab9) (w 0x2fe4205429f8a42 0x71c191819485fb 0x7c19a41958862 0xea43b18341056a))))))) (q (q (q (q (q (q (w 0xe0e3c98ef4866b 0xede2ae81050232 0x225c12a819911f5 0xcd40a789ab2046) (w 0x3bd42f181950fa2 0x17b40a3855b0bb6 0x10ac22c85f10e82 0x10465484f3076e)) (q (w 0xc4b2853f0ae2 0x65604a80c100f6 0x133c0c184a10701 0x101c32b80770ebe) (w 0x6660db815f07de 0x71427182cb0155 0x24c47990071a8a 0x84c0c18199011a))) (q (q (w 0x1dc32741999162 0x26a41f784070cae 0x1e8c1c288f50332 0x1e6c3c9879d0426) (w 0x46402088b10f22 0x15c407c8105022e 0x14fc4b281470aba 0x254060807b0006)) (q (w 0x1de0ca890302be 0x26ac47982111cc5 0x51c2ae80cb01f2 0x23ec2f289651162) (w 0x15b42ab815f00ee 0x30400187310a7e 0xcc429f81e1012a 0xfbc7f940778182)))) (q (q (q (w 0x642065c4d31732 0x1ea0ccccdd0d6a 0x25429f85710196 0x66445140cb8182) (w 0x340406541e19152 0x25429f8571091e 0x3e84591877a8197 0x9541d28ee684ab)) (q (w 0x9562698fd7104a 0x952165c74515f1 0x351c45a425588ca 0x3c8a19ac907124a) (w 0x401a12ac2551552 0x10140a981550192 0x26a4479821f0ae2 0xc29f89650196))) (q (q (w 0x240c03b809500f6 0x3bdc00740c9832a 0x401c06c82110042 0x17942b881c71162) (w 0x23cc47d85b70baa 0x32c06481471352 0x15b42ab848d12ca 0x25400187310a7e)) (q (w 0x860ca890300ee 0x1da064c7dd1051 0x32e01088f50eba 0x17542698bdf04a9) (w 0x240a0e3c0410bca 0x26a412ac8f31a8e 0x25944588571038e 0x8406588fb0bca))))) (q (q (q (q (w 0x30403d80030a7e 0x31c03b8195012a 0x84c1c24021812a 0xc01088c880ef) (w 0xcf415982388007 0x1ee267849a8043 0x15c204accf70d1d 0x30629f8965018a)) (q (w 0x2b42062c4d31fad 0x1b7434540c7847e 0xc1c12f82968197 0x71e29c8648832b) (w 0xaa21c0c6e30df1 0xc480438595a2 0x2644f58388876f 0x101e10f8d9e880b))) (q (q (w 0xe12207c4791bdd 0xb8c52a8dfb1696 0x2641c2c2950532 0x85420f44e38486) (w 0x145e59883b68a2b 0x240c32bc5e311f5 0x3aaa28bc5170cbb 0x1c4c39b4677811a)) (q (w 0x1d76121868f86ae 0x19aa3bec5f11161 0x2b041ad47a19572 0x130c6c847a3825e) (w 0xb8c7ad8dee8f4b 0x264774829506ae 0x1cec39287130b6a 0x1ea62da873c8e77)))) (q (q (q (w 0xd5c389802906b5 0x5f470c8a548053 0x1a3c39b8f550e7a 0x1a3e39b83b682fb) (w 0x1c941138ef911fd 0x1a3c47a83b70f57 0x23f41db851702fa 0xe16121838482fb)) (q (w 0x5f433bc6910cee 0x5f61db87a90a2e 0x3dd228bca03076d 0x3e447a868f8a7e) (w 0x23f428b871306ae 0x1a443d588f48d23 0x145e47e83b70a2e 0x2ae2348c3d91655))) (q (q (w 0x1eae336866b005e 0x1d743d5870f0e6d 0x1ece2ab875d8486 0x1c3c38987ab06ad) (w 0xedc3d985168f73 0x1ece1db8b290a2f 0x1ef61ec89bf0e6d 0x225a3dfc7231405)) (q (w 0xca44dc47c182fa 0x2b043e2c35506b6 0x1f2e3d9865c8f93 0x1ef607c87bd0ae9) (w 0x178419bc3371d79 0x1f3629f85d50c0a 0x3c0198a9511fe 0x22c41ec896113b6)))))) (q (q (q (q (q (w 0x1ef447d88fd0bca 0x1daa3dfc7bf120a 0x1efc3e547d38e1a 0xedc0be87b30f82) (w 0x1ece5c9800e82fb 0x179400781271161 0x24459488fb0f66 0x5f43e583850112)) (q (w 0x49e46e83b70a2e 0xc09383651201 0x5f610b8d30824f 0x19c2093c12711b9) (w 0x2b121c2c6b70886 0x4bc34845178ca2 0x1ece30389648d23 0x1a1a3aec3650eb9))) (q (q (w 0x2ad406547bf8ca2 0x1f0638a87510552 0x15c217ec3ed05f9 0x7c5df47cb88b2) (w 0x1fa629f895c8fcb 0x4440b381510f99 0x1a023e6c209024e 0x9a23f9c49d006e)) (q (w 0x3d8448247fd85c6 0x17b42ed89d48fff 0x200e61d86b09003 0x406a402c52d08a1) (w 0x14a437e48098f26 0x206e1b78b30902b 0x241440fcb6b11e5 0x20b640d88969057)))) (q (q (q (w 0x3d0c479482f876e 0x346a417c127105e 0x44434248319936 0x20e61b787a8906f) (w 0x195a41dc36f1401 0x742417c903105e 0x3a1448241d19636 0x2c6c214484391fe)) (q (w 0x8440e848478422 0x20e641c88f483a3 0x7441fc8305084d 0x213641c889683a3) (w 0x252347c1110d1d 0x2ca447d40958e4a 0x20b447d487991ea 0x14fc4ae88fe905b))) (q (q (w 0x2a54426860510f7 0xdac778488186d6 0x22041db882f11cf 0x22061db882f105a) (w 0xdac54a8b8311fd 0x21e444083b7105e 0x239c1db882f06d6 0x240c2f183b7105e)) (q (w 0x22060f88166905f 0x3aea0e8c21103a1 0xe9411c48e788ce 0x15724afc33d067e) (w 0x10e47ec4961818a 0xae24d8c53f0aba 0x142c24d42b988b2 0x272e35e82a89373))))) (q (q (q (q (w 0x274666e87151589 0xf1c1ed84bd1b9d 0x36ac25e8dcc878f 0x3a321e3c6b5078e) (w 0x27ae66e8b870e9e 0x1b0422181910ecd 0x27fe009834093ef 0xdec159c2b317b1)) (q (w 0x1cf42d989449413 0x31ca54cc36f152a 0xeda559cc8107b6 0x2a5443d4ab9905a) (w 0x18641db836f15c7 0x2b9e0938111112e 0x225c5738839076d 0x2ae2573c1270222))) (q (q (w 0x2b8a55ccae71e1a 0x337447e4ae38c0a 0x225c39a868f0e1a 0x155c571836f0b72) (w 0x20bc1db81270ada 0x1a3e2468ab90c5e 0x1c94559845914b9 0x97466e4ae38a7e)) (q (w 0x23f41e389f793ee 0x22c457188ff0f9a 0x1a3c42685e511ea 0xf1e55c882f076e) (w 0xedc0938f431059 0x241441d88968d1f 0x20be65a89048f9b 0x18bc3e6815f0b72)))) (q (q (q (w 0x15b42ab848d0d1e 0xeda1e3c3c7076e 0x1daa1e3c3c7109a 0x3d0c1e3468f87b6) (w 0x45c46243c7824e 0x179412a88b08f9b 0x9ac46b88970eb6 0x3d4212ac82d0e62)) (q (w 0x3ca416cef10c0a 0xdac479483b9896 0x1fa2416c82d11af 0x20b443c87e98c32) (w 0x2a5447f425584aa 0x20b412a8ef0905b 0xb94160425591ae 0x214246bc4290846))) (q (q (w 0x191255cc76f0d52 0x1cd2573c50309fa 0x20b2584c7250b6a 0x23d258bc89706da) (w 0xdb439e8b2b8b6a 0x181429f895d1667 0x1daa58bcb17112e 0x23d259ac70d200e)) (q (w 0x35b447d4b599652 0x2c5e4798897162e 0x3bbc5b8c36d0e6d 0x2c5e4798b17112e) (w 0x2a8a5c9c3cd11b9 0x53c4404aa3840e 0x38e25ddc1111103 0x14dc37e4bf7840e))))))))) (q (q (q (q (q (q (q (q (w 0x30265dd8b16980f 0x3024605cdc511b9 0x23f47ba88f49813 0x3854088853f1827) (w 0x302c39a833114e2 0x95658b82551812 0x9c61b083cd04e1 0x2c5c59a810b0b8d)) (q (w 0x65c439425584aa 0x2c5e0a78b4294e3 0x212259ac36111b9 0x23ca604c3411cc2) (w 0x1b6c346425584aa 0x12ce22b84b29817 0x1daa60cc6bd07ed 0x16bc47a4c258e9e))) (q (q (w 0xdac4644c3591f6 0x30ee27d88fc9873 0x383c22883d11d45 0x1ad4334866b0062) (w 0x9541db4c418ca2 0x8440978b44876f 0x95612a89009887 0x1b6471f8c190de9)) (q (w 0x92c3364c4b96da 0x3a8c2284c678892 0x1daa640c24b18e7 0x3c8c27987750e7e) (w 0x259402085e10baa 0x33de29f860514ba 0x110c264851d0df9 0x33e6334874f1916)))) (q (q (q (w 0x23ec67ec21f1cbd 0x2334620886e9a13 0x225c67b8d089a3b 0xedc12a83311a3a) (w 0x1b7450a4d218aae 0x22b43518b73117a 0x1a8c4a14d4787a6 0x14cc35a8d9191a2)) (q (w 0x2dca6cfc6fb0dea 0x1a8c4644dc98dba 0x17946cf4dcd91fa 0x2dcc64586dd1a8e) (w 0x155c68e8d210782 0x348612a8331076e 0x10a410f8cf711f5 0x94267bc3690636))) (q (q (w 0xa4473386f50d6a 0xf045b98ab50dba 0xcc418d8cf707a2 0x270414b4cf786d2) (w 0x225c67b8d209bb7 0x36ac38a8cf899ef 0x251267cc6b5167e 0x22fc68d8d218bca)) (q (w 0x33e41e083d31916 0x379646a8e8f0d6a 0x254267bccf711fd 0x33e462587498e92) (w 0x1ad44a84de79a3a 0x236c36e86a30dea 0xf046458c4b16e6 0x312c4824de79bce))))) (q (q (q (q (w 0x1b9e373868a9bdf 0xf045b98c8b13c5 0x1d3474786b5167e 0x37c66f788fe93c7) (w 0x1a8c4514cf799ee 0x226c4498cf91be7 0x263435188e89beb 0x1a8c463498d86be)) (q (w 0x26345e18dfb91d2 0x19a464088e0931b 0x194435a8cf90cd6 0xedc2ab8df5131a) (w 0x1bd24c6ccf704aa 0x2dcc35a8c8b0dba 0x26341e083cd1bf6 0x263667b8255076e))) (q (q (w 0x1b4e2f286d30511 0x1b74154875113c9 0x22842998b531446 0xc6c44d8a1d0da6) (w 0x5dc207800e8da7 0xcd4099812302f6 0x1d6c2ab85e50512 0x3c0918354881f)) (q (w 0xa641fe82410652 0x247404c8a1d1bfe 0x10843698d9d081e 0x33dc46e89b3138e) (w 0x263418d826b0ee2 0x103c1218516881f 0x103e4c68cf711ba 0x23841b480991bb5)))) (q (q (q (w 0xf041e68ab5112a 0x33dc4c6840f07a2 0x1b4e67c8e8e881f 0x1b4c46a84071a41) (w 0xd7c62183cd117e 0x103c452892111d6 0x101e67b8255076e 0x236c67c86a312a1)) (q (w 0x2352207cc4b124e 0x103a369c95713c6 0x103e3698de7079a 0xda44ab827311d5) (w 0x101c44b840f1bde 0x9541db855719ee 0x19a41e68c80880f 0x194435a8c410cd6))) (q (q (w 0x19a2207c4a911a6 0x2b1435a824518e6 0x2b344a146d38ca2 0xda45158429043e) (w 0x155c18d86d31146 0x26344e9894c931b 0x123435386a1081e 0x3614242498d8aae)) (q (w 0x3c1435a84fd1146 0x2dcc36e86fb0dea 0xf041e88ab50636 0x103c4c688ff0ada) (w 0x101c24686a70d42 0xede12a83b70aae 0x954001869511dd 0xbac37a4407876e)))))) (q (q (q (q (q (w 0x2645b986b51bb6 0x22b419a88bd1382 0xcd61e983c10eb6 0x23344698efd11a1) (w 0x1bd435a894291df 0x2646ed82eb16a6 0x322c2f288ef11ea 0x225c19a83c116e6)) (q (w 0x1a5434e84071356 0xcd61db82550006 0xcd412a869b0005 0x9ac1ba4335876e) (w 0x3464c43b78662 0x9ce1ae8272880f 0x23f2477c323015d 0x24824c6c8f519f2))) (q (q (w 0x271e34e826b1a3a 0x278e00186a31319 0xf0445f8c8b1a8d 0x1b746cf4a1d87a6) (w 0x9ac6f28c419916 0x1a742f28557138e 0xf345b98a1d0006 0x9ac34e89e30782)) (q (w 0x148426449c78006 0xc34a8df093c7 0x310e30c8f50943b 0x263419a8255143a) (w 0x23542f28c40931b 0x287634a88cd115a 0x23ec47f86dd16a5 0x1a544408c41975a)))) (q (q (q (w 0x28744e080030caa 0x6624e0ca970006 0x23f454b8a0d0856 0xf4c1e08b731382) (w 0x9544c689c7079a 0xb3c5384335866a 0x27066e486f4931b 0x23f447f86b50da6)) (q (w 0x103c34d85570636 0x123400186a10d4e 0x95619a82550aae 0x302a19acdab1915) (w 0x2ad4373440f88e2 0x297a369c7290552 0x1aec37e46e78886 0x95612a88f2938f))) (q (q (w 0x2c2450ec3711529 0x297e12a83ff1202 0x1d4407986dd0551 0x23d254bc6bd0e2a) (w 0x3c3412a4a5f94be 0x1af415e86f49613 0xe6477382549817 0x32061cc8ee698e7)) (q (w 0x1bd267bc6db1a65 0x2cac1b84d1d85c6 0x24145008cb51a43 0x30b2699c25507fe) (w 0x8bc47f8c2d8d32 0x1da435488fd1a8f 0x1cd42da83709b0b 0xffc6c2870d0e6e))))) (q (q (q (q (w 0x3f0c47d4d8584aa 0x44408b88971162 0x297c6c288f49b3b 0xbac68e4a5f91ba) (w 0x23f46ce8f2c9a3b 0xe6469988f518e6 0x3e2c6174a5f94be 0x17540a8814b0bc2)) (q (w 0x30be326869902ce 0x297e4808a5f11b9 0x1c343878e13167d 0x7ec45d4c738d6a) (w 0x9541ff8d209a67 0x297c63987350e6e 0x3ccc15d866a94bf 0x297e52f89008577))) (q (q (w 0x2322639c74f0ed9 0x3d2c4ab4a5f94be 0x3dd447e4d2192a2 0x2a5e54b876a9b0b) (w 0x1d3c4fd8c7501e5 0x31d654b87690e2a 0x23f435289931a41 0x1a947d34d2198ea)) (q (w 0x3486690839911fa 0x34843028c7510f5 0x21ee12a8d211902 0x1bd263ac2530d19) (w 0xaa41728c8199d2 0x38fc3258c0b071a 0x2372605c6870db2 0x127243dca5f10f6)))) (q (q (q (w 0x1f4c39a4a4f949e 0x3dd408888970b66 0x21523e9c8fb0a7e 0x10c43e98d218732) (w 0x23f452f887b0d4a 0x3a8c73c47d391ba 0x2cfc38a86690cd6 0x38543e9487b8d6a)) (q (w 0x2be23e9c9011192 0x1cfc41d4a5f8e7e 0x1c94578483b8e2a 0x367e36087669b3b) (w 0x37263b387151e65 0xf726edc05f02d5 0xccc5684de5871a 0x8a419d43338d86))) (q (q (w 0x6962e781a495a3 0x1e7a031c06304f9 0x189c76045cf8b2e 0x31ae3968c6a8f3f) (w 0x29826f3c58f1e79 0x165479a4a618d32 0x315e1588c569bdf 0x3d2a5a3c545168d)) (q (w 0xd8c2714df18d4a 0x7461b481d089c7 0x354233bc3630ced 0x118405f4d519dfa) (w 0x11861ec89da817f 0x137c22984ab0329 0x93c19482a90aca 0x199c6948009058e))))))) (q (q (q (q (q (q (w 0x1c643b6871f0ad2 0xf6409e835b06aa 0x12ae2d2873c832b 0x3aba145ce950515) (w 0xe42e54d298d2e 0x37d61b38e008b97 0xba417284a71c15 0x38fc2dc899314aa)) (q (w 0x155c1b38cb50db2 0x367447a44a78ada 0x129e4828a95094e 0x380632886871209) (w 0x2abc3528c0b1325 0x24143df848d11fa 0x129e3e988c9094e 0x1efe1ec812f137d))) (q (q (w 0x225a605c5af1969 0x2cac50c4e099612 0x1f4c4828e0906ce 0x2c5e29f8b169433) (w 0x23fc58b8a371401 0x129c50c89050662 0x20ec65144a78fa6 0x23d46ce88fb0c0a)) (q (w 0x30bc6e388fc9077 0x23fc56682550412 0x1efc39b483b9076 0x225c51b85e51162) (w 0x2ca241dc3311076 0x20ec47d8b09146e 0xaa241dc33111ea 0xd9c3d44a1985ce)))) (q (q (q (w 0x1f4c41d84a69657 0x2c2459588929077 0x20ee3e9883b119a 0x1ad443d834b1a05) (w 0x12342ab8a951b0a 0x1234557849c985f 0x36160fd816c9947 0x1a7c6518dc71162)) (q (w 0x14fc61788ff08be 0x2572617c07504aa 0x2a5447d88ff0c0a 0x30bc1988a370a7e) (w 0x328c59888969947 0x23246178331146e 0x129e3e984a71076 0x9541b78f0d112d))) (q (q (w 0x30be2538ef11077 0x1dac3b787511395 0x1bea651c3db1397 0x383e28e8e098dc6) (w 0x384e3b589fb04b9 0x14fc2f085d5066d 0x1814104816702a2 0xcdc4fb88fc866f)) (q (w 0x23fc65183071c1e 0x23d42f288b115c6 0x20ec5ac88fb04aa 0xcde61784a7109a) (w 0x225a41dc2431589 0x1c40b6484d86de 0x20b2571c20513ef 0x2c244268c3b0d2e))))) (q (q (q (q (w 0x129c19b8255078e 0x1c543b643379202 0x10ac0c8876c894f 0x2c2604384b68323) (w 0x59a5acc79b1f79 0x8b419f4c2f83f6 0x80c10488909c9f 0x30630280c09cc3)) (q (w 0xcdc47d8897120a 0x398c59587d29cc7 0x1a7c3488acc9657 0x23d447f88fd155e) (w 0x23241b384fb152a 0x398c59587d311f6 0x181c2b946919202 0x14fc39b8a37029e))) (q (q (w 0x1a443e987230662 0x2cae1e28b1e8d23 0xb82348c6911201 0x22c0c24e6385d2) (w 0x1a4634888fa9cd3 0x314c3a882c703b9 0x27bc1ec8e9f0ede 0xcdc07c87d30aea)) (q (w 0x6245af824e83bb 0x1c4c5c283571592 0x7741b385b30e72 0x1a4419b80f90ada) (w 0x371c2ba41dd8fa6 0x1a460ee87d3066e 0x774348836709f5 0xb9437d41dd8fa6)))) (q (q (q (w 0x45c45846919c3e 0x1f34478473991ba 0x23ac08b88be8f9b 0x7760ee89008fa7) (w 0x30ea5afc2fb066d 0x95441683c70d2e 0x2d7c0ee836f1072 0x1ef61b287bc878f)) (q (w 0x20e60ee83c7066e 0x9043d28053192d 0x26427181890e76 0x23d41b285b51bea) (w 0x3e40ee85570ada 0x14e41c83c7066e 0x22f4093c697024d 0x250a271c5e5117e))) (q (q (w 0x1efc2718a99024e 0xd941988a950e6e 0xf1c2ab848d0eba 0x14e029883903ba) (w 0x14c19b881b0f79 0x14e48081dd078e 0x2332093ca550f89 0x1a5446a41dd90de)) (q (w 0x283219bce8f11a6 0x82415c41918322 0x224a15cc60514ba 0x1a8446943c79be6) (w 0x255a0eec86f03ba 0x2972271c8db0d3a 0x3c8a2dac53f1552 0x15cc02085e10baa)))))) (q (q (q (q (q (w 0x29742da873b8a7e 0x13222dac53f0c0a 0x249c67b86e718e6 0x3ccc16188db0d4e) (w 0x340c32880530006 0x13cc56a475d8d6a 0x14fc3028a5d1fca 0x1e963b6873f04aa)) (q (w 0x194467b86e70991 0x128e2518aa48dcf 0x19d43dec3ef0ef5 0xc29f860514ba) (w 0x17ec3e58e068f7f 0x14c6e680028f8b 0xaec5cf875c8f97 0x1d763e586510d6a))) (q (q (w 0x1d74161870d167d 0x1ad43288d031e66 0x1c34065475d8f96 0x295468e8cdd1073) (w 0x2a6635a865113a6 0x1d72552c6a71239 0x138a3aec7cb1532 0x14c001875d1332)) (q (w 0x1b9c552475d8f96 0x1e94386874f11a2 0x19cc15582c3167e 0xc3e586b51a06) (w 0xeea373c0530eba 0x1044588f2307b2 0x17942ea85e10ae6 0x14fc339860514ba)))) (q (q (q (w 0x1d7424688fb0777 0x1ad432886e71e66 0x1a9c46447a58f96 0x1f2c35a83bb1553) (w 0x23421ddc0530006 0x3ccc3d283bb154a 0x14c00186510dce 0xeee3ae87cb0d6a)) (q (w 0xc27986750e75 0x23fc34e88c88dcf 0xeee02980030776 0x1e963288e111a05) (w 0x12a477e82f11e6d 0x2a961cc86b50f4a 0x12a42998da11df9 0x274c5528a9914aa))) (q (q (w 0x1f2c35a83bb0eba 0xeee029800304aa 0x1cea3aec479001d 0x1cee680857109d2) (w 0x15b44a88ed50d42 0x1f2e4a580030a7e 0x29de25e8a770da5 0x1d3436c87c51699)) (q (w 0x19cc12a853f0f96 0x11643a547c580a6 0x2a662fd874b8ae2 0x1c543e58e3f169a) (w 0x95429f87c50e1e 0x1f1602986730776 0x1f340888fc31155 0x72c45547cb91e2))))) (q (q (q (q (w 0x1f2c5068f0d0856 0xeec12a80031756 0x1ca454c47cb80a6 0x1f2c3a68e3f169a) (w 0x1f161dd853f0f8a 0x1f2e474869511d5 0x1a544a286070e75 0x1cee001853f0d42)) (q (w 0xa3dac7b51289 0x1f1447e80531992 0x15c468882308f8b 0x134c21c8fdb1c06) (w 0x155c0888a0d0856 0xc35087310a7e 0x19cc2da88fa8463 0x23f400186a10b6b))) (q (q (w 0x1f3602982550f8a 0x11642b885fb0c7d 0x225c2d883891533 0x18bc29f85330462) (w 0x2374118c003175a 0x9543e283bb0eb6 0x23f43e6867300a6 0x25343df89428f9b)) (q (w 0x9543e287cd0e76 0x1a54118473b80a6 0x9541dd80030eb6 0x1f2c39d88fd00a6) (w 0x14c00187c50f9a 0x1cee4cc89048463 0x125468047bf8462 0x14fc2da88fb14ba)))) (q (q (q (w 0x14c12a87bf0006 0x27ac35a8dfc8b6b 0xeec12a83ff0b6a 0x125437345b58462) (w 0x29741f78d010ef6 0x954001853f0c0a 0x6c41a046e780a6 0x6442ae83990856)) (q (w 0x15c20c8c6b50a7e 0x18643bd81b18cea 0x14fc373894507de 0x16d402982550006) (w 0x3f0c47a46e78f7e 0x23fc45888970d36 0xc0c881170222 0x1b9c2da823100a6))) (q (q (w 0xc1c7ff89ea8323 0x23ac34d88e11dfa 0x8c42da86e70322 0x14c12a83ff0006) (w 0x4bc3e441918776 0x14fc3a542319bfe 0x17ec3948e3f0776 0x16d6482874d169a)) (q (w 0x1b9e45186951149 0x14c00185b51dad 0x2abc15c88968b6b 0x15b42dd8a0d0856) (w 0xae6398853f0aae 0x2abc45880990461 0xae41b185e5141a 0x16d40c883bb11f6)))))))) (q (q (q (q (q (q (w 0x225a118c05304aa 0x2645d642558182 0x9541b181271bfe 0x14c0c883bb0006) (w 0x37fc093425581f2 0x95447d42b98132 0x26c2118c5b50462 0x297431c85cb09d2)) (q (w 0x59c0a585e102da 0x181429f8209141a 0xc1188ed684ab 0x15d4506423180a6) (w 0x1c542158b3f07b2 0x19dc1218ac51942 0x8c60c883bb0462 0x16d652a8bd70551))) (q (q (w 0x16ee35086951241 0x16ec48f869b1299 0x19cc1838c408b77 0x18bc1dd80030b6a) (w 0x8c40c8805307ae 0x14e02980031dae 0x1b746ff8f1d1e09 0x90c4e84231854e)) (q (w 0x14e1dd819100a6 0x1cd20c8c7150ed5 0xe9c77343bb8b52 0x1d2e24b86388b97) (w 0x2b523dfc22f1811 0x52c0b347c59096 0x1f360a881668f93 0x14d41a0823510e1)))) (q (q (q (w 0x26c67d0840c929b 0x274a4f5c45918f9 0x36a2552c6b50f4a 0xeec47b4b5f8252) (w 0x2e7e3928053170b 0x2e7c0f8865911e9 0x23dc70688fa973f 0x14c5cf8bd78e4a)) (q (w 0x1bea5cfc8971192 0xb42b54c098dba 0x31062278a911877 0x25fa5cfcb9f1201) (w 0x2dca5c7c74d171e 0x26361cc9007131a 0x2d62629c4f31751 0x22425acc37b0026))) (q (q (w 0x220444b4c7383d6 0x31f635188489103 0x2422664c22d1f95 0x3a9267bc0531e1a) (w 0x241c43f8da18b46 0x33dc0f28f0d121a 0x1bc03a86851102 0x232a440c14f02d2)) (q (w 0x198a440c8811e1a 0x263267bc7070876 0x1e3446b498d87fe 0x23741ba8fb3131a) (w 0x2e7c39888811192 0xb1c128478d912e 0xaa2440c2911cce 0x1b2c4d742e585ca))))) (q (q (q (q (w 0x2e7e1b58a94931b 0x36a632882451521 0x30226e6c2c30551 0x37ce651831d0a72) (w 0xeae1ce83ab0fd5 0x37d61d083b10fd5 0x37fe1a0823310e1 0x8d474d843513d9)) (q (w 0x384626d845293db 0x1d9a733c0150cc5 0x3a1635d89b50e2e 0x2c3a74acf0d11e5) (w 0x1bea587c1e51b42 0x34c429c85fb131a 0x23d4038887d0636 0x59c0b481e5161e))) (q (q (w 0x14c47b8c4b120a 0xb7c5ac498d829e 0x259c01c833d067e 0x15dc4bd89af0a8e) (w 0x342c48286050ae6 0x59c0b481fd1162 0x3a544c688fb029e 0x2be23c6c78d11ba)) (q (w 0xc8419e498d8e06 0x1e363c68896961f 0xe941a082ad0825 0x34c639283ba96b3) (w 0x98474acca31161 0x3a9e25e8e7a9d4b 0x1d3c34586db0992 0x3aae38687150ea2)))) (q (q (q (w 0x18b26d2c5a31b49 0x3acc20785650a9a 0x112c264440f8b46 0x3aee71888f29d5f) (w 0x26bc5d184f31841 0x1840b54c218aee 0x235e10c88d69d7b 0x22c447d900706ea)) (q (w 0x1dac7528eaa9d83 0x3b041ff88fb200e 0x3aec1ff878d0212 0x1b2c25286889d83) (w 0x15a42b287750b7a 0x1dac38687170e7e 0x181445883d30322 0x3e42b68ec10c5e))) (q (q (w 0x23dc75d878d0212 0x14f42b94ec180a6 0x3b16407843e9d87 0x314a763c4cd0939) (w 0x15dc4d7807500be 0x5446ed405f82d6 0x376e0a88ebc98a7 0x26bc27985451829)) (q (w 0x18142bb8aa30ae6 0x15cc16f89669547 0x23724d7cc21135e 0xf4c46b4c219d82) (w 0x1dac1308eaa91af 0x1e3a755c3d31946 0x14bc27e84530012 0x32c35d86b50df6)))))) (q (q (q (q (q (w 0x2acc36e878f860e 0x3a944588ca31bfa 0x1c9407c8d630b52 0x23dc610878d0212) (w 0x28746104ea580a6 0x2a5c6a24a1d9d4a 0x2f5c4589007152f 0x30840298a1d07fe)) (q (w 0x2a3a50ec78d0212 0x9843c74a8f8732 0x16a43928dfd1566 0x1e3e65186dd1ac6) (w 0x360254bc3d3152d 0x16946b14ab3840a 0x2a5c3c7837097af 0x10341f481c28f1f))) (q (q (w 0x287446e4a978826 0x30861f28c4e943b 0x13221bac37511ad 0x1aec80e4dfd833a) (w 0x1ca44bf8b4d18b2 0x231445d8ea58e9a 0x236c6f9888e9d7b 0x245a6f9c07500e2)) (q (w 0xdd2760cdf31ae2 0x42475e8ec11d56 0xdd67528a1d0f1a 0x21ac6518265081d) (w 0x23ec1ba8ea5124e 0x42407c856d1d7a 0x14c47b8a1d0f1a 0xe42748c5086eb)))) (q (q (q (w 0x2d1c0b586391cda 0x3b540a781f112d6 0x313c479440f8ada 0x22c468581f10ed6) (w 0x103c3a68e3f07ca 0x1e3408681090eb6 0x1e3c54a437586ea 0x3e45eb88b111f6)) (q (w 0x23dc1ba878d0212 0xf721bac8dd00a6 0x1c34631440f871e 0x15e43dd811c8f1b) (w 0x1e4c0aa8ba28f1f 0x18e42ec8c448f77 0x1c2419d4a1d9cda 0x313e1ba8896988b))) (q (q (w 0x22c2752c5e913a9 0x297c3b54eab9732 0x3b065ca8ebd8732 0x19240c0880d19c9) (w 0x39a72fc5a71cbe 0x241472f82131d56 0x3dca770cc4f01cf 0x250c354822f15f6)) (q (w 0x2eda57dccdd0ece 0x3b8e3df885501f2 0x2bbe42a8aef0681 0x3b8646e8ee111f5) (w 0x3dca229c4530ac5 0x3b8447b498d931a 0x4942b24ee980a6 0xd041918c1e9ddf))))) (q (q (q (q (w 0x3be62a685629def 0x30664db8c190841 0x22c2782c1091161 0x342c785c89709b2) (w 0x1aa42158c3e9e23 0x25fc2b188fd1e27 0x285476b4f159332 0x9440bb8e18942b)) (q (w 0x1c444cc8d230aca 0x105c1e88b730d8e 0xc6c1b482d51832 0x1b1c3888f1482ef) (w 0x3a2a20bc3d107ee 0x26dc47e86a9045e 0x232434e8417167e 0x1d341988f1102ee))) (q (q (w 0x28a20bbc8f311fe 0x1e9220bc3690132 0x1c142b847a58d6a 0x223c29286f8967f) (w 0x26a458c88fc9833 0x5fc2b4842b11fe 0x36e429d821b084e 0x1b1c38889990df6)) (q (w 0x2dcc1fb8c8b0dc2 0xffc31783d10782 0x3c444c98cb10b56 0x6c76e4e199896) (w 0x1c24382833b067a 0x117c592895d0aee 0x14f43828b389dbb 0x3c465c989929673)))) (q (q (q (w 0xff2342c6850419 0x1b1a78ac2a3054a 0x2bb2363c3d107ee 0x2c65e4f2d8e46) (w 0xd161a2832f0ad2 0x22c2799c14f15b1 0x1cda79ac8f3074e 0xa8c5614f3786d6)) (q (w 0x3cf665e85629587 0x35aa79fc7671a46 0x2a2c47a4d6b8b5a 0x3d2e1cc87689e87) (w 0x3d364558a8b124d 0x1c3438887331e7d 0x6643a78eae8e67 0x3384757419999ba))) (q (q (w 0x1ad46868d050db6 0x1c8c724889699c3 0x16b41b3873c9a1b 0xd9c68688aa86cf) (w 0xeec7a188c89a1b 0x3712686cd0d0e46 0x23cc1b084fb04e2 0x392610f8e5e84e3)) (w 0x2bee771871715f5 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,220453289377796),(11,8412530502476195242009),(12,47834259333127),(16,722987208043732520057752944644),(20,77078356052834191414689940),(29,8523395679932774531204),(30,123709957603344),(41,16979255381),(47,21103563471624134987736432544797835268),(49,3837251556495415623687),(59,68009493705635181274251412),(60,13960085615),(61,468416697343721540),(62,1144000075715584085),(65,972888033719361671),(74,75264155684703896891342982),(79,1148524020670898357),(86,65893393982524857099845765),(87,247613700556333164107648778244),(88,3837359656632179695633),(89,68726724984883),(94,292758717542432797),(95,27204041017111690512547879),(96,4685909891720541315093),(97,88859885128368867581952006),(98,4575224925327454674972),(99,1139536614974136489),(100,162184005533772),(101,1108012517094187174),(102,900803494196871191),(103,475422778704764485921533329460),(110,1819489987813842985),(112,4021840617514677665836),(115,9372085523859530522677),(117,108312298430598),(121,1121527164602957921),(129,468430992874053709),(138,123709957939353),(141,81919455272985),(143,25389360799404313821626372),(147,9334881263145949929620),(157,1031443076219117701),(161,954848893111279751),(178,490925348289396781),(185,959372835650085017),(186,85771571437601),(187,5172640916112258941139915029086261),(190,123709957578897),(192,123709555335328),(199,572025876515348512),(200,16980402364),(201,7121289988698641997972),(202,1139527816062607517),(203,238715522013962260),(204,139103590588622),(206,1126021967331434643),(209,1134992877668802576),(210,122608030015634),(212,77077322904563873509220500),(213,1139536612959887380),(216,4095650118955552137298),(217,35738288889877),(218,906210496653136089734894305340),(219,68009493773195772754575508),(225,1819489987478298665),(227,123709554950289),(229,1013420430231675033),(232,1148524019194241177),(234,1013431975439237273),(235,140204511649982),(237,125907236135081),(238,1026930677478531177),(239,563007134804353069),(240,882789098170646552),(241,27203967239142594794635270),(262,106115288703000),(277,139644487065687),(280,571992983282154449124866752681),(283,722988418740655753939327975428),(285,3837283095438648598535),(298,38386973832974677137629204),(302,139105066926284),(312,1139547607070474304),(313,1148557006153883817),(314,9408947493957323702462),(320,123709957972128),(324,1139516820946329748),(325,139102516584605),(326,1842018978516606982),(333,3837314625581896466439),(335,123709957988512),(336,220455974060076),(345,37479061866046405432614940),(348,626467482760905043413617025172),(349,8707894651362471190696),(352,139100838830254),(357,69825095983169),(362,9408978994412817555616),(365,9408979010356273127603),(368,140203236565158),(370,105015844151468),(378,83568588398613),(381,98966247743509),(382,572024227247915055),(388,7121298997548305088657),(402,88859885128367218314510359),(403,9076798001594171441302),(409,139103590695085),(410,1139536612759666865),(411,1035953269896061033),(417,69825297104947),(418,4807495641106408451693006592311475),(419,123709488275652),(435,136903493329049),(442,9335092931777203462169),(446,67623992074276),(447,9408974511706864222412),(448,1062963875161702575),(449,4612068867277875888132),(450,125907840344228),(451,1819489987679658030),(452,1013420430365892761),(458,1108009767241474203),(459,1148553159809392795),(469,1819489987679600669),(475,1116994422614433833),(477,136905708183753),(478,906210194384796718875747663942),(483,8412471985919958523928),(491,16980025517),(493,139100905914525),(495,9298023808193998979227),(507,140200686117036),(512,468430992873914404),(514,68009493773195773492797575),(515,9076838540037124849811),(516,55617081744409742328144007),(519,7084401003601631346843),(523,905329639316308121),(534,144128933447737351),(553,68916741670855888527229060),(560,1139511872942481555),(565,15944596504596),(574,8302007728900203028615),(577,14757823148216879308818),(585,16912130077),(593,954878033323925636),(595,139104060465340),(596,1035937876733272169),(597,136904298897592),(600,118478567708927282362253318),(601,564564738657337360201624387716),(605,1567320846488952860),(606,12483698857),(607,1040457421158785193),(608,224306412503116),(616,3837283095438648746009),(620,47832312815641),(625,9371981909726180876393),(631,69827176439870),(634,1648378493358686271),(636,38387453479846891496267846),(637,139104932896952),(650,58337681405931764137042065),(651,139103724937380),(657,123709689569425),(659,1013428677173125280),(663,124808865546388),(666,454899300049461268),(672,3136320334185749331972),(676,118211795386440),(684,118211795820692),(698,85772108210197),(700,213856219611140),(706,999917878962077846),(709,1013428127551529110),(730,139100369043628),(733,1035953272043544681),(739,47830702170132),(740,292766964148019217),(741,572010483352510493),(743,1040455223679312073),(762,3542180232303420735516),(763,1013398437112578076),(766,1783478785128718412),(767,69825498669118),(768,29319956358351318570876972),(773,53331616145440),(776,140204711510044),(807,468416697343705096),(811,15033409621),(812,328785314934104084),(813,8302016736649146867872),(814,16913268821),(827,1139536611954204825),(834,7121276477894591512596),(835,140204444541154),(838,130857387475110),(839,139104999555229),(840,1139548160651821247),(855,257522661737749244834262409248),(866,8449626711987856973988),(867,1148557009710751933),(873,9408879933363091505321),(883,8486529178192438960152),(910,1022418282630906004),(921,76473745681688469238775993),(924,98966516178965),(925,16980418686),(929,105015239254048),(932,9371972902526926135401),(933,3579091728801565245449),(939,9076816018191502762162),(942,1040442028197036164),(943,1013398437112283152),(958,10470006869),(963,140203706269886),(964,999917878961578119),(966,138004683088070),(967,25388475337673277540712452),(968,216055242866692),(969,218254266122244),(970,1121531561441304760),(971,213858904293420),(972,139100368650304),(973,222652312633348),(974,224851335888900),(975,1148538315932745878),(976,69219342056131922356371588),(977,6789217066326187810969),(978,9335092958717722132648),(979,76471494881629913486237764),(980,136902688047257),(981,8449626715836416032917),(982,81915763957782),(983,314465183056012789434441646124),(984,1139540459775164573),(985,53332153114646),(986,8486529217774857560160),(987,3763586205431351590988),(988,74659618924862195027583140),(989,14647138180724011712516),(990,69826371108929),(991,9334520931187173957652),(992,9335183040058936885417),(993,3350805),(994,314473645979557527896218501152),(995,468396903785209861),(996,391830761445163027),(997,8486529193585601749044),(998,391830761445163015),(1000,3252517),(1001,8486313007608073199637),(1003,3350821),(1004,140203236565190),(1006,3252519),(1008,3350823),(1009,216057927548972),(1010,3136216737647807332357),(1011,217707194990636),(1012,572013783364051017),(1013,222105241501740),(1014,224854020571180),(1017,31435871780652443064893447),(1018,68723839295520),(1019,3350833),(1020,213861052039244),(1021,216060075294796),(1022,126455716831366),(1023,1143983031338934325),(1024,4612068867280560570412),(1025,4021840609816753848364),(1026,8301989711202689261700),(1027,3350845),(1028,2398360480549229871108),(1030,1139531116745236680),(1032,1148555359436914878),(1033,3252549),(1034,129756131041456),(1035,3318085),(1037,136904298537113),(1039,105561640116311),(1040,3318087),(1042,222657145061452),(1043,69826371084375),(1044,217709342736460),(1045,139650862653527),(1046,16711614566),(1047,16711876734),(1048,564568667961435045571306504368),(1050,3318097),(1051,391859900382445593),(1052,1130530515231039654),(1053,1139536614974202025),(1055,3219805),(1057,136901546721382),(1058,3318109),(1059,7121271971552024567961),(1060,3984965149811403989012),(1061,572024229395554336),(1062,136901614182424),(1063,9408979012007151444116),(1064,3984965149812410720297),(1066,3837377668281373466665),(1070,1148541615004664012),(1073,1040455222470844551),(1076,959377234770149510),(1077,1013427027636813958),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1081,18135842856281025699545094),(1084,136901546475592),(1085,1139536614034833596),(1088,71637267356225689452093606),(1111,468400752277233669),(1127,9371909852130196578344),(1131,1139534413736378525),(1137,9187433413538822389784),(1139,31133160660864922755940356),(1143,2028451434957481429006789376000004),(1187,977347096280104984),(1190,30527775292244086690578438),(1198,463922444504809545),(1199,722987208486467894123423760388),(1200,307038147283241843596432998420),(1201,69827377741886),(1202,51682885672982),(1203,69825297276990),(1204,108313439240333),(1205,53332152991769),(1206,382838957635182617),(1207,7121289988699581522068),(1208,9408812373322977894598),(1209,130857387319462),(1210,140203706269907),(1211,8449581680390435315848),(1212,8043501078399339872396),(1213,51682885394454),(1214,1139540462594072724),(1215,17114833132),(1216,9408852906269715611798),(1217,7969952822025367494789),(1218,126456656355462),(1219,123709958062281),(1220,1067452076055625780),(1221,3837377684775725768740),(1222,38387121406916271362449449),(1223,495453140528439366),(1224,977347095474798616),(1225,17114833084),(1226,972894631594729625),(1227,140204712665269),(1228,17114833125),(1229,864760406010003520),(1230,756674014953111592),(1231,201766424133708),(1232,977365238222061640),(1233,1139536614974464201),(1234,8006751703236677795904),(1235,106115288473640),(1236,101715093749800),(1237,101709120864280),(1238,1040449724912705683),(1239,38387158331941711673212932),(1240,14905541204448148553760),(1241,833265441161150488),(1242,972894631594926281),(1243,140204713017532),(1244,941309501624598596),(1245,119307279958088),(1246,689132662241525788),(1247,1112492474403037332),(1248,9335115477815639122096),(1249,6825997952931338715164),(1250,972894631259349140),(1251,139102181236912),(1252,123709555286176),(1253,16980082862),(1254,84122639433780),(1255,9150274193224595308596),(1256,16980418724),(1257,16980418748),(1258,3320765255823988736044),(1259,136904298913976),(1260,7969894260931123920968),(1261,846777897163399315),(1262,959370087072440467),(1263,3837377657284981891077),(1264,968384434159108228),(1265,123709689569484),(1266,139104999710901),(1267,16980590653),(1268,118211795656857),(1269,896324634721984520),(1270,3837377671029682503685),(1271,139104999612573),(1272,31131979875570177766735876),(1273,105007722922016),(1274,101715093651496),(1275,328780366661976081),(1276,105015844151461),(1277,16980222140),(1278,7969952819276588228755),(1279,270245116042616837),(1280,17114800312),(1281,136905707921577),(1282,6641553030194527731764),(1283,869295894495002760),(1284,37479061875055253954797596),(1285,16980082797),(1286,47834460618772),(1287,9261373529272213880982),(1288,139104194699472),(1289,1139532766213980314),(1290,9335124484463996641385),(1291,46733808001044),(1292,131404123218092),(1293,139650796069031),(1294,14610258207223765532701),(1295,1144045712428294318),(1296,130855844028613),(1297,139102180974761),(1298,572008835561537558),(1299,118207768879236),(1300,869295894495019144),(1301,9334921797191997825177),(1302,117110136283270),(1303,959350843269759108),(1304,117108257235078),(1305,972891882211803145),(1306,136901614051380),(1307,136901613223960),(1308,65288783381671362859958405),(1309,1031448573777617060),(1310,972890232944361608),(1311,972894631259349128),(1312,83023128215684),(1313,4095636601008770613294),(1314,69823350833184),(1315,69825498456112),(1316,1121531561441165465),(1317,1148557009711120606),(1318,130855776870576),(1319,495221960208428173594758512681),(1320,3320765255821304053764),(1321,2140029502323630850052),(1322,139100905971886),(1323,30226466255621554296102916),(1324,554002134774620196),(1325,103912238432364),(1326,572010484829143110),(1327,137997232824385),(1328,463926291520200745),(1329,486445941139333188),(1330,109413085282471),(1331,138001528119390),(1332,3837377660034230853670),(1333,9335160511064878760114),(1334,11812069457),(1335,139104127500494),(1336,18135842856279375626797062),(1337,8412616123095850721344),(1338,123709957996577),(1339,631421359645224706064170565801),(1340,15973613741),(1341,16711868629),(1342,1135037963283595468),(1343,101716705206406),(1344,140204578291884),(1345,562985691106377760),(1346,117112149426308),(1347,869298094524981415),(1348,47830903496712),(1349,436896997510029337),(1350,97311141625888),(1351,1071971073207574560),(1352,1031448573777313925),(1353,83015275585544),(1354,16711999672),(1355,14905541204448148529184),(1356,8302007725051374919762),(1357,1135037963283333292),(1358,1837537373148790860),(1359,3837377677628094857224),(1360,3726625148994528288793),(1361,2576106206328508799085913691070486),(1362,1139537714687148200),(1363,9076816018191838306482),(1364,92367097765961),(1365,4095636594410358423596),(1366,83015275585556),(1367,125357748035653),(1368,136901614182452),(1369,328798508603850769),(1370,1040433780048076967),(1371,8523247041900530950301),(1372,76471494534826901239144489),(1373,554002134774620228),(1374,3837251568591855493145),(1375,106115557138606),(1376,103915996954781),(1377,12886466733),(1378,139103590695076),(1379,382843355278901268),(1380,828761849185280148),(1381,382835108740366361),(1382,10469777493),(1383,71333560125763489279221905),(1384,270245118056177705),(1385,864776896871931929),(1386,38387896237737305700835372),(1387,328780366661976069),(1388,328785314934104086),(1389,238708374114467845),(1390,3726571094801937383449),(1391,7674624745369370738828),(1392,7268863929742976516229),(1393,328798508603834385),(1394,9076811516241478590614),(1395,123708951290016),(1396,292766963879641105),(1397,1121531561642467481),(1398,136905708183705),(1399,534854476108556421642831863844),(1400,136905708282057),(1401,972895731307806868),(1402,140202699579488),(1403,562985690770677785),(1404,69827176357953),(1405,5132004291240609739784487472373801),(1406,1031448024021803144),(1407,1121531561441239193),(1408,15973589168),(1409,136903627808952),(1410,572013783363952662),(1411,4058752127208035762198),(1412,7969930299079226761351),(1413,9408708775686396182673),(1414,1139511872942645421),(1415,32989308690452),(1416,1148524020201070752),(1417,6936754982421794029713),(1418,69826371051545),(1419,463918596079820825),(1420,4464575992129231691817),(1421,106115557081245),(1422,869295895300382880),(1423,8412562077158187901096),(1424,8301904129064263073949),(1425,38387490413869084560539692),(1426,3837386689776091471910),(1427,1013428676904648840),(1428,136904298799288),(1429,9335079424828760301736),(1430,1013431976446255264),(1431,1013428677844263072),(1432,136904298659993),(1433,136902150922312),(1434,136902151184436),(1435,463922444504735766),(1436,7858979565326503141412),(1437,846777897163235461),(1438,1035937873579024425),(1439,54432134520902),(1440,69827377684542),(1441,463918595878494230),(1442,9334921797192333394068),(1443,6107619353),(1444,1148553160883462334),(1445,1022420481855627428),(1446,140204511650014),(1447,9408965512751396298927),(1448,9335065929974206136480),(1449,130856984846512),(1450,8302021240249378193558),(1451,1040457422433992870),(1452,292763115857379348),(1453,869299742986707031),(1454,495453140528439334),(1455,118761551274131),(1456,8301827554674377588872),(1457,6936718953624775065733),(1458,544992186539229222),(1459,463926292795432998),(1460,139104060145787),(1461,69827377684545),(1462,140203236270257),(1463,557137400394735482188583993492),(1464,136905708019865),(1465,139101174472878),(1466,1108016365720871110),(1467,69827377872958),(1468,8523409190730717003911),(1469,138548934615101),(1470,1148553159809417388),(1471,1130533264211607716),(1472,1139540463466348708),(1473,572013783363952665),(1474,136905708085332),(1475,76473007636265341965115548),(1476,623990997887383082222459519124),(1477,130857253478605),(1478,140202833862860),(1479,17114833069),(1480,77078282130749907755303060),(1481,139101174472756),(1482,69823350931488),(1483,292763116058705949),(1484,69823350874141),(1485,2109620692289712716710386317246500),(1486,8486403092793753395252),(1487,136904701386921),(1488,9408979023552426016954),(1489,14647138180724011745284),(1490,222657480679500),(1491,17046183999),(1492,30830486416546749686530052),(1493,9371972920119112179817),(1494,125357748330601),(1495,123709958062287),(1496,140202833805519),(1497,7969952806079227281540),(1498,9408708773486836179104),(1499,117112082432069),(1500,4362461201),(1501,436896998315434009),(1502,1148554809681100897),(1503,382843355748802580),(1504,1148557009710989502),(1505,9335079425378516115624),(1506,144131132672245765),(1507,1148555360442638431),(1508,106113676836880),(1509,88520819679252),(1510,1148557008100319422),(1511,1040449725718405270),(1512,46731391868947),(1513,1148540514956067020),(1514,31435871794158843363450912),(1515,136904701649109),(1516,37479061866046405432672284),(1517,968391031027835037),(1518,25389360799403214108672004),(1519,69825297129531),(1520,1026932878649893029),(1521,1067478469435760805),(1522,972894631594729629),(1523,972894631594729605),(1524,1823973793681547270),(1525,3837377677628564643848),(1526,3726625152843020312601),(1527,8523595835),(1528,1787975784061992985),(1529,564565040962561218607280554141),(1530,69827377766462),(1531,436871705521192977),(1532,69827176046639),(1533,69825296998447),(1534,3320765255821773955076),(1535,3542180230654153293840),(1536,1148553159809441964),(1537,1144030860094988372),(1538,4575283472122610548780),(1539,129755862401169),(1540,127007553093807),(1541,140204444491977),(1542,12953460752),(1543,558506283218092081),(1544,2361444477154332344336),(1545,1026930671908175892),(1546,3320778767723590647824),(1547,1040453574143418569),(1548,76775571258671361665515536),(1549,981902929958609095),(1550,25390246441303524050518020),(1551,25390246441303524251942918),(1552,105016044560416),(1553,4612176966317611827237),(1554,16980336828),(1555,468430992672219143),(1556,468430992873758767),(1557,382828510462550021),(1558,486445391383175204),(1559,292749920375586836),(1560,3837386691975785865248),(1561,3837377671030823256069),(1562,136903761068104),(1563,121332028120386467543837097988),(1564,136902151184424),(1565,972894630655074437),(1566,140203236393136),(1567,486445941273698372),(1568,1031448573979041925),(1569,69824827531289),(1570,45633759518756),(1571,3763397025106856566790),(1572,140203236368577),(1573,140204712976577),(1574,57181383270436),(1575,1139537711398584407),(1576,307036333451750000147088588804),(1577,391835709717291015),(1578,69826370846779),(1579,4575283464424686755886),(1580,1148557009711014095),(1581,69826371149918),(1582,1148557006153965749),(1583,972888033719287889),(1584,25691813696313195137073177),(1585,1130538762374013126),(1586,609133602644441523648273203334),(1587,1031448572972146821),(1588,140203236507838),(1589,1071983720276877513),(1590,1148544913942175945),(1591,468430992873545735),(1592,118211795779732),(1593,702645111263338520),(1594,130857387474983),(1595,113261375807631),(1596,8523368657784785150088),(1597,118761551470739),(1598,4464598510126361813012),(1599,136903627808916),(1600,8781442869801547219012),(1601,74357129233564152391467154),(1602,16912228437),(1603,10470006881),(1604,427876601364160520),(1605,12953534641),(1606,436900845800652817),(1607,16711868600),(1608,136903627645109),(1609,9076798001593969074199),(1610,869298094524858513),(1611,68916741666347340694356100),(1612,9076838540037124849798),(1613,71637267500358471861739718),(1614,68916741666351189388239046),(1615,7969952822025031950483),(1616,139103590449316),(1617,16979968157),(1618,16711876823),(1619,16711868617),(1620,69827377872990),(1621,1148556458747240655),(1622,7564011834922329342097),(1623,1148555360443285679),(1624,17114833101),(1625,7859141737249454276765),(1626,17114800344),(1627,105011884302433),(1628,3837386691975651647561),(1629,4612154448320548937801),(1630,1067478469435760772),(1631,69519728665474378209755270),(1632,468430992672694351),(1633,1765480330611507246),(1634,1148547662855405744),(1635,38386900045993434027507756),(1636,727940178934488086356751859717),(1637,1148538315999994054),(1638,563017030878896181),(1639,1076486768202145926),(1640,136903627546777),(1641,136903493492920),(1642,436900845800595473),(1643,8302034751047723458720),(1644,1035950524204638342),(1645,905307647540011140),(1646,16980590821),(1647,9335178504569244393604),(1648,9335174024613211054177),(1649,9335079428127295185064),(1650,123709689569486),(1651,125908041703600),(1652,1067410293070250052),(1653,9408979023550479794357),(1654,16980082861),(1655,65288783476248604302254213),(1656,65288783381671362860032133),(1657,14610226678178284904519),(1658,9408708775686396280992),(1659,6571758233639788917043015822114820),(1660,1139536613296578748),(1661,7969822190145161560199),(1662,123708548587673),(1663,125909249466541),(1664,53332153073729),(1665,129757876101284),(1666,129757876101316),(1667,9076770979996407218326),(1668,110513871855712),(1669,140204712665245),(1670,631424683526943170164935106647),(1671,4575283472122610548773),(1672,1842020078028251140),(1673,232759931426677612220204130308),(1674,869299194305118383),(1675,1031448024021876937),(1676,123709488275604),(1677,129757473218736),(1678,15839125671),(1679,1148541614467653792),(1680,6973337689753358082089),(1681,118761551708293),(1682,85222352937094),(1683,238708374383042582),(1684,495452590638293065),(1685,1013427028241064089),(1686,123709958054089),(1687,972894630990553221),(1688,136904701550793),(1689,8264843959344669401113),(1690,1148544913740783817),(1691,8449455562006065258644),(1692,1013431976445870161),(1693,1071983720075550921),(1694,1148548761964372158),(1695,140202833731774),(1696,8523368657784919343254),(1697,8449626707038980866180),(1698,139104060186781),(1699,1035887294701543465),(1700,139104999710877),(1701,4464566973385440542788),(1702,8744788132365077880980),(1703,8449581680390569533588),(1704,76472860093848946206097584),(1705,1139548160047816892),(1706,8302034751047723122833),(1707,9076770979996205965462),(1708,1121518367436087446),(1709,9187325324955051303060),(1710,628947897160002727845331353750),(1711,9187347846801680384148),(1712,136903627645081),(1713,16711999704),(1714,1121520016569286804),(1715,292768063391268881),(1716,1076417492459208774),(1717,136903493427353),(1718,136904298733721),(1719,1013431975909269661),(1720,47833118089224),(1721,9076798002144061571207),(1722,53330676531248),(1723,1121518367436087431),(1724,16711950551),(1725,123709555318944),(1726,8707894651363075236021),(1727,1139541011276013700),(1728,328780366661992465),(1729,130855843733649),(1730,292749920375570440),(1731,968391031967555785),(1732,118211795853513),(1733,972894631594533017),(1734,118211795460249),(1735,972891332455989384),(1736,8412724196295184293984),(1737,16980271292),(1738,1130525566757953671),(1739,1013431976446140569),(1740,69823350931481),(1741,129756332302505),(1742,136904701649097),(1743,139105000005837),(1744,1013427027636912273),(1745,7379449814194140029060),(1746,1031448024021803156),(1747,1148541614534877392),(1748,1040457422299537541),(1749,139103590383803),(1750,1071986467646464175),(1751,1031441426146336915),(1752,127008962543780),(1753,1139534415481462938),(1754,7121289990348245041297),(1755,1148541614736162970),(1756,140201759989950),(1757,1148541614736187546),(1758,9076798003793396162695),(1759,136903627710648),(1760,62871706577752443885592712),(1761,7563957791726800871560),(1762,136905708019893),(1763,139103590326429),(1764,9335115476715254939816),(1765,140201625723056),(1766,103916332499109),(1767,129756265054383),(1768,8523368653936427344008),(1769,436884902144081949),(1770,534855084371945943980223701127),(1771,140201692881072),(1772,4990042282019735149658621567631494),(1773,391853301903335431),(1774,9076798003793396162710),(1775,8449559153044570308740),(1776,68010047175511386971357332),(1777,292763115857453076),(1778,7084410015749225414812),(1779,123709488275589),(1780,7969930299079092674713),(1781,7859141737249454194841),(1782,1144037465621381325),(1783,7933059319581075726472),(1784,3800484189480675614761),(1785,5152358506811170514814120549883913),(1786,1819487788119474205),(1787,8449626718586067517589),(1788,4612122903329531928601),(1789,8412526037911579992116),(1790,9224371949235441213587),(1791,30527590793274302167826436),(1792,136904701681790),(1793,47834460635158),(1794,72241804197143180798927044),(1795,1148548762367180998),(1796,114363102265519),(1797,140203236311206),(1798,136905708282069),(1799,113812943798447),(1800,1026935627428962436),(1801,16980230332),(1802,139103590318248),(1803,1139514621720789020),(1804,5172640912183139256855936077848629),(1805,88859885128367218314510342),(1806,1842018980395655174),(1807,139104999694510),(1808,29139004497942),(1809,53332622835729),(1810,53332622778385),(1811,69824827367446),(1812,463918596079820822),(1813,35738289143837),(1814,68723839320093),(1815,103912372183072),(1816,69824827367449),(1817,7859258841835083341957),(1818,1067410293070250020),(1819,1040457422434017446),(1820,184665178586120209),(1821,950360688592978068),(1822,1031442526463664276),(1823,140204712976574),(1824,27204004159657838140555282),(1825,1026932878649892999),(1826,1148554809278390456),(1827,8301904132363334844569),(1828,1139534415078629529),(1829,1121513417351659673),(1830,572025879535558743),(1831,238718270792957957),(1832,9408974511706863960236),(1833,1031430430090764457),(1834,130618134431408136),(1835,1013428677374386333),(1836,1013427027637182621),(1837,140204444393673),(1838,1121523315103957145),(1839,1139534415078359193),(1840,702645111263600673),(1841,1148544913941979311),(1842,138003005079700),(1843,3837377684772436910085),(1844,65287897906426778783719557),(1845,9335065928323797557396),(1846,53332622811168),(1847,12839492371139302924316),(1848,123709353959584),(1849,53332622835737),(1850,4685909891720273322016),(1851,114905475432480),(1852,954875284611965093),(1853,139103322087600),(1854,1013431976445870225),(1855,1013431976445812881),(1856,139101979811997),(1857,140204444229813),(1858,1139529467276402889),(1859,544996034964398118),(1860,544992186538844167),(1861,544994935452770340),(1862,15101280465),(1863,1035953266741813289),(1864,224306882322510),(1865,9335083942722307268756),(1866,16979968028),(1867,76469022657601429519638569),(1868,1783494729120989230),(1869,454892702778163205),(1870,3837386660635610390535),(1871,139102919237789),(1872,240187571441019956135555612716),(1873,139101979844796),(1874,29319771890900685065388061),(1875,1139534414541701289),(1876,463918595274121235),(1877,85770430324789),(1878,4058752127208774099017),(1879,1031444175731146949),(1880,527407190828243891917175726150),(1881,123709958037705),(1882,1324083581899038729),(1883,207996898847158476719700115462),(1884,423386199231766547),(1885,105561639804953),(1886,1139480530552102973),(1887,7859258841836291530886),(1888,1139480530552102944),(1889,116004785676310),(1890,14315123807345938309124),(1891,3837287601237500936200),(1892,65289927187903518518485139),(1893,68009936535594184767242373),(1894,977398225181523992),(1895,68916630976877348584063108),(1896,16712130662),(1897,1121515609998917656),(1898,139652338819167),(1899,126459139006569),(1900,191870819483724),(1901,37480021200333676290342940),(1902,2109625642840833335635516124938280),(1903,1825617434191872281639170223775790),(1904,76776124638478873618284631),(1905,626462042926397838951132340265),(1906,53330676531260),(1907,69825498456124),(1908,9372085527155850346583),(1909,21762140573662811898560516),(1910,30224768984008543076139012),(1911,972894631594500243),(1912,16711614590),(1913,2140029502325107515398),(1914,217711691604046),(1915,1703910595355922367403968960954374),(1916,120411020501188),(1917,7121298999746992775313),(1918,1139536614907257008),(1919,454892702778335252),(1920,954848886466486293),(1921,1013428127618572441),(1922,85765463941141),(1923,67103352950413652806238343),(1924,572004986935435337),(1925,85772108226613),(1926,47833118089236),(1927,1787942797505085444),(1928,140204712665140),(1929,1067461420562309221),(1930,17047216301),(1931,959377234703098004),(1932,117111478493317),(1933,69824827506713),(1934,963883583378350217),(1935,3837377660034230853640),(1936,1108016365720846471),(1937,30830929165428868883472390),(1938,13745237663752),(1939,314474553411819013518439956524),(1940,13745371881480),(1941,382835107062530056),(1942,140204444393625),(1943,1013428677374386321),(1944,1148555359906750654),(1945,391853302507372569),(1946,105563585749045),(1947,136905708019881),(1948,69823350833177),(1949,391853304118059033),(1950,71637267500359021751763076),(1952,468429893160902701),(1954,31131795439656287464644612),(1955,436884902143983641),(1956,309512213530320782689804173358),(1957,139105000063037),(1958,76774168927774855517626409),(1959,123616465476733266517180420),(1961,122601385664537),(1963,3837251556495415607321),(1965,126457193283751),(1966,1035941177416278183),(1967,69827377856572),(1968,572025878662881333),(1969,257522661627091286292695138308),(1970,314474553005990655442641436716),(1972,4058752127208505663561),(1973,382843355748802585),(1974,463922444504735795),(1975,65289853441461269392728214),(1976,65288783381669163635449991),(1977,454896551270432809),(1978,454910297112125460),(1979,810742502202318997),(1980,222852783928994738480156295172),(1981,68723436593188),(1982,572024229798355023),(1983,3726625148993857298457),(1984,572025876515299353),(1985,572013783632502857),(1986,68726725025851),(1987,4021858607171692167176),(1989,3837377684775725506565),(1990,4464575992130506661895),(1992,103912372183065),(1993,69826370871355),(1994,122405252013124181435760646),(1995,3837283095438514528281),(1996,8302034751047320469649),(1997,68726724976693),(1998,16980475965),(1999,108307734503444),(2000,1819524072808636460),(2002,314466089897991983743378079785),(2004,554003234286264358),(2005,33551012273072582468943916),(2007,468430992672546863),(2008,240187571441019951737509085201),(2012,122106193546838133239447581),(2018,1013428676904665284),(2020,3579051199150140997636),(2023,53882177339442),(2025,572025878461669447),(2026,572025877991931983),(2031,563017030409134125),(2033,1013420430366113945),(2034,9335115454171709292638),(2035,105011884302446),(2040,1139536611953852444),(2047,139103590269085),(2051,139100905013276),(2052,722988418703555085364703068164),(2053,1148537765438759088),(2056,69825297096763),(2061,217707664891948),(2062,1148541615004565708),(2064,4501505510174121058354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a4428c42b10a1 0x1dac3b787170d52 0x3e457d8f3f8732 0x38d43b34afb8f7e) (w 0x3b8c7b987170e0e 0x1efc07c8f3f045e 0x34a453684d09c6b 0x23a446388eb173a)) (q (w 0x23a647088ed1bf6 0x240447e86a31c69 0x3e40d548ed9192 0x3ddc2b44a6d8ad2) (w 0x322c1c0466f8cde 0x2d321c0c3c116e6 0x1a443c343c18c3e 0x1a4629086250dbe))) (q (q (w 0x338a4b7c13712dd 0x7943d6420d841a 0x2e762d18e710aca 0x1c5c1e68bb70f4d) (w 0x171c45847a793ca 0x1a8c10687a701f2 0x2412106c8c90516 0x171e09b85a7109e)) (q (w 0x2f8c0144bb7912e 0x13242a6861f0ad2 0x1d34348884f0b46 0x1322014c97f1962) (w 0xa2c34881a11b76 0xa40958cb10e9a 0xa60af83771656 0x15942d18f3b124d)))) (q (q (q (w 0x17ec75989268d23 0x53c0b5857300ea 0x46c3484b2b8a7a 0x236c46281fb1656) (w 0xa61458029122e 0x1aec5b78be106ad 0x15944be856b0e3e 0x272e5b989ca8d23)) (q (w 0x31c25e8dcf0551 0x2cae35a87150ea2 0x2dbe18d8dcf16e5 0xd125f0c3f91a79) (w 0x220400680ed10d6 0x15343b38721065e 0x7e46c040ed8e9e 0x3b639780ec83f3))) (q (q (w 0x225c26c90071c25 0x25f2197ce4907fe 0x13221a2c80d14de 0x14b431f48819962) (w 0x2204264862d17c7 0x2412440c5a7101a 0x3acc0e58441171a 0x22062b688971102)) (q (w 0xf4671c0711ae1 0x69c0dc900711ea 0x187c6db838f07ba 0x13245c789930a9a) (w 0x117c4ab403d9962 0x35c446285771be6 0x36062fd84d9029e 0xf740be8ce3111d))))) (q (q (q (q (w 0x1af46c085d3071e 0x1d3c2a687670ed6 0x3a9a1eec8f1122e 0x132435d87670ea2) (w 0x220401e892707ba 0xf76658901c807b 0x684005812b1d9d 0x32c4264854d1b6e)) (q (w 0xf5c2da82a70516 0x169c09b83448017 0x2e0058904868b 0x34ac2b2811b1155) (w 0x1b8426489170a9a 0x2c2d18b531cf6 0x2e1eb85b5060e 0x4940bc8405001d))) (q (q (w 0x18b4128854d0aca 0x241208dc5a31e32 0x15a2202c5a71762 0x14240dd84891c86) (w 0xa7c70f82ed1bca 0x189438887290f0e 0x264c62c86df171e 0x122629084c30e9a)) (q (w 0x2314038817d111d 0x23c46c084d91ae2 0x15b44798489124e 0x3822202c405112e) (w 0xf5c29085b5060e 0xf6c1114405880a 0xe24183831d0582 0x3acc283850316a6)))) (q (q (q (w 0x114a160c4051ce2 0x2cac0cc44059a46 0x169c10f864888a7 0x34ac6c5840e8913) (w 0x169c4c9854d1b6e 0x1bae3758be0881f 0x36e44ba8d2b1bc9 0x60431f82130a02)) (q (w 0x1a4a595c6250b4e 0x996374826508fe 0x18fa02bc0b500ad 0x3a40a040b58a36) (w 0x385438a8d7c88ff 0x1ad466e84fb13a6 0x33743868e0c8a37 0x10bc7a08c048d27))) (q (q (w 0x8bc5308f731d16 0x16d2217c64d0d42 0x135421d46e987ae 0x5de70c817697c3) (w 0x301662583ff11a2 0x312c1ff81771289 0xb7465c8e9899c7 0x1e4c6948b6712ba)) (q (w 0x1c2406f801d183e 0x26dc1cc8f730682 0x298433084d50d52 0x14c326822f1f1a) (w 0x5dc4a140df8ee2 0xffc6028ce301be 0x23cc7888c4b0952 0x12a406f88c8936f)))))) (q (q (q (q (q (w 0x279a602c8fd0ce6 0xa6c3cd4cb98e9a 0xc84191801d0386 0x3dcc42a83410e12) (w 0x102c46486a3045e 0x23fc71f83e51972 0x301647e89b7180a 0x9b4178807916b9)) (q (w 0x1aa41cc8c2d0826 0x3404285897f0ed6 0x232434a874d03ee 0x16d203cc9b711f6) (w 0x38fc47586fb0dc2 0x103420983e505e2 0x142c5c7876b0732 0x1e43a681f71a02))) (q (q (w 0x23f44db8c0511f6 0x1514366842e80f3 0x10be4ae8d290e12 0x203c3df88af0875) (w 0x176461887f9181e 0x241c6a288b503d6 0x1934029875b085e 0x3a2c26a86a90d2a)) (q (w 0x23244828b19045e 0x1eea217c56d1daa 0x28743df81010226 0x299c6a4410183d6) (w 0x86c80388b1084a 0x404457cc0d10fa 0x3b5447f8c4f1c4a 0x23cc19889050ada)))) (q (q (q (w 0x10bc46488f50d46 0x23446c88afa8203 0x40647e80790202 0x2632217c6051f49) (w 0x1e448288c91d7a 0x2f7c21748d18202 0x234c4a8842f8c0a 0x4044688943123e)) (q (w 0x4dc3d3410180f2 0x1c5c09f8f3c91a3 0xf344f287a70ede 0x23ae46888f291a7) (w 0x22cc44c81eb1e65 0x23ac2de828b11a6 0x1a8c398856d11ba 0x234e47a81011192))) (q (q (w 0x5aa475c1fd1161 0x234c47d498d83ce 0x26de179841091a7 0x299e2ec88251f71) (w 0x231e463842f11e1 0x1984247870514b9 0x104c62b82ad0cca 0x16d416789d50756)) (q (w 0x18e4286882507ae 0x2f7c10185d90bd2 0x1d6c46d88cf115a 0x104a247c6a10ada) (w 0xb3c1d5840d01ba 0x176441283d70b6a 0x80c2f486390a1a 0x123c2b688c51daa))))) (q (q (q (q (w 0xa2c247842f0516 0x1e408088d3118e 0x18e473a8a6681bb 0x2f7c45a82031cda) (w 0x2384493828b0c0a 0x40403c80dd119a 0x104a03cc8fb11a6 0x1e447e40dd8756)) (q (w 0x6142a78cda80f3 0x1943ce41018aca 0x1f243e684c1182a 0x39b42ec810902da) (w 0x2ae2217c6050c72 0x123e0298e6d183e 0x2442332cc4b11e5 0x1a8c06f866502ee))) (q (q (w 0x123c60f8d2081bf 0x2ce42b9829b01b6 0x14c73687bf01f2 0x2412247c22f0d46) (w 0x3c4446f40df81be 0x1e6446480df120a 0x16ac78c810081bf 0x51c0b081e5112e)) (q (w 0x1efc07c8b390ae6 0x22ba080c22f0d46 0x404247466583d6 0x3992080c48d0c0a) (w 0x1e663df876701f2 0x2a8a3e6c8d111b9 0x1a12456c895029e 0xf343d38bc301f2)))) (q (q (q (w 0x39b424687cd115a 0x1a1630286a30c72 0x7c444b81f50cc9 0x232408086050d0a) (w 0x23f403c80df11e6 0x7dc24740df91f6 0x1e424688c90c0e 0x16ac584410181be)) (q (w 0x30543268c30891f 0x38fc45885d911fe 0x104c73683e505fe 0x7dc3038d01081a) (w 0xe6446e828b0d46 0x1234482874d0ed6 0x37c08080791192 0x4061368e8680f3))) (q (q (w 0x299c165c2cb1db5 0x1d6c31c8e6d1cea 0x23243028bdf00a6 0x23f406f807903ee) (w 0x1f247ca407991f6 0x70c06e40df97d2 0x3e340a8805e81bb 0x37406f80050002)) (q (w 0x4045cd400597be 0x104c20683e90ee6 0x9bc5b2405f8c9a 0x59c0b68e8b0ade) (w 0xeac3b78be90d52 0x18547c6805f0732 0x26da002c0050c1e 0x117c4dc405f87da))))))) (q (q (q (q (q (q (w 0xf346e440dd8702 0x37e35a89d307a2 0x111475780dd124d 0x19bc4ab84e30856) (w 0x1d3c1e883cd0f4a 0x33744e987150e2e 0x19543ad899b1332 0x7ac46240dd8d6a)) (q (w 0x14940ba86388203 0x23cc6a283810a16 0x1c5c35a8a6d1d5e 0x181466e89d30e9e) (w 0x1494757438181ba 0x4dc18685690df2 0x2b4c100889910fe 0x18e428586f28adf))) (q (q (w 0xa2c3748e170ade 0x1b2c1c080df11be 0x1c5c39f874f0eea 0x181435a8cdd13a6) (w 0x311206ec07901ba 0x3b54592895d04de 0x255c493845f093a 0x12a44648ee70ada)) (q (w 0x1e94536842b088a 0x337438b89990662 0x15a206fc9d30732 0x30621a8cb8106a2) (w 0x1b8c20982f105fe 0x3fc410183511d5e 0x1d6c4ce88f10dd2 0x1c5c4cc86b50caa)))) (q (q (q (w 0x274c1cc8cdd0e9e 0xe0452f8cdc8703 0x23ec03c80dd01be 0x37618682a880f3) (w 0x401a06fc1e91c5d 0x16ac2b1430d83d6 0xa844054381888a 0x2e8c0a987ba8543)) (q (w 0x17e676c85f88adf 0x19960d781ad0681 0x8bc7b98ef710a9 0x1a160348d108cdf) (w 0x2b6a3b9c0691789 0x39d431c47a580d2 0x1dd23ddc6050f4f 0x1c044b384f589ea))) (q (q (w 0x15cc0208f228f9b 0x21943e6480b8ae2 0xc942bb47cd904a 0x22b64ae845f0e0a) (w 0x23d2457c4451e2d 0x22bc47a48c78d4e 0x18bc03c48af8262 0x1bec36e89ca919b)) (q (w 0x234631c88cf8a16 0x24140bbc3ff02ed 0xda416a810091a7 0x44c4f6410183ca) (w 0x40446888d285ab 0x23341b4831b1456 0x23f416a856e8203 0xc6c51588b1143a))))) (q (q (q (q (w 0x44c67b48d386d2 0x37d411983410676 0x20a441289d51026 0x2fbc47e88b10bb2) (w 0x39b446989cb059e 0xc6c51580530f4e 0x7ac3c7411386d2 0x15c406d801b0082)) (q (w 0x259c512833d0676 0x109c1cc83e50686 0x40408981e50852 0xc6c1b4815f00a6) (w 0x23340b988dd119a 0x44e1f9877a8203 0x10a421382ed16e5 0xffc18642ed81aa))) (q (q (w 0xc346da8174861b 0x22c20bac1e506d2 0x15143e6430d83d6 0x1f3608088f28687) (w 0x20a2469ce3f11fd 0x234c4a882d50ade 0x103416983e51dba 0x9ac2ec83a7172e)) (q (w 0x18e42868e6d119a 0x1f6c41f8e6e91b7 0x20fe4ae88ad0a8a 0x1d344698c210ed5) (w 0x236c41f88d3920a 0x233413580530eb6 0x1f340fb86390f9a 0x1f7445688fe91b7)))) (q (q (q (w 0x10341f288291c7e 0x24143a6876b0732 0x184448248f184d6 0x39b428688f10bb2) (w 0x1f3446d81f71a02 0x2fec1d54611919a 0x17644128b95148a 0x39b41658e6d0f4e)) (q (w 0x23cc0fb87a70c72 0x404029875b0c22 0x253460f865e8597 0x15c40a981550e0a) (w 0x23f476f84e90aee 0x14c3ad83e718ae 0xb4c2ec8e6d0c72 0x23cc1d3840d172e))) (q (q (w 0x1fe20a9c1010596 0x39bc41e864d1862 0x26ec04c84b682ab 0x15142b8845911ea) (w 0x2334029875b02aa 0x234c31c850b1cda 0x40416588f311fa 0x40447981f702a6)) (q (w 0xc1c37086fa82a7 0x237409b8127120a 0x9ac4fa86390a16 0x2334479815303ee) (w 0x2fec76f41278202 0x2fbc1f78a470bfe 0x1e9c31c8e6d11e6 0x49e09382cb0202)))))) (q (q (q (q (q (w 0x40409381f711e5 0x142c6cd8b868203 0x19dc35a81a70c72 0x49e08088cd03d6) (w 0x1b2c1d28a8d0ded 0x23cc482882715aa 0x23744cc85f90b8a 0x142c286883f1b36)) (q (w 0x14c3ad86391cda 0x54e33b86b504d6 0x23cc18d8a2b02e9 0x54c13581559352) (w 0x7dc4668101024e 0x49c08088cd02a6 0x26942228de8824f 0x54e35a8d9b120e))) (q (q (w 0x5d622285ab1bd1 0x14ac77c851f0991 0x21dc22285ab02ea 0x5d447a42cb916a) (w 0x49c0bac6390a16 0xb2a1d5c8cd0202 0xeac0f581f5115e 0x4064668101024e)) (q (w 0x241a093c173121d 0x330a165c8e102e6 0x34a45b387fb05ba 0x126c00a843e8757) (w 0x204c2fe451f893e 0x181c080452b8a3e 0x43407e879c8203 0x13a42ec8c508b8b)))) (q (q (q (w 0x184631c8e6d0aee 0x1e4c30885e90bf9 0x225a2fec01101f6 0x119476d46118202) (w 0x1d6c26c8b4712d6 0x18e4736861100a6 0x17f42a38bdc8f9b 0x15cc2bb80110072)) (q (w 0x23722fec16b02ce 0x8d473347cd8f9a 0x1f3447f423595b6 0x4063038101189e) (w 0x18423e6c27311e5 0x14c3ad85fd029e 0x181c30881010662 0x3c42080c61103e2))) (q (q (w 0xbac7ad417782ee 0x111404c8a29096a 0x3b5c47a89bb142a 0xda418d869b0ce6) (w 0x404466805306d3 0x226c22281e08c23 0x19cc3ad86110dce 0x786080869b0d2a)) (q (w 0x14742948ef90991 0x243c4838153088a 0x14c0f08899134a 0x40434d8695119a) (w 0x5de625817682a7 0x23fa0f0cc4f1149 0x15b418d8ed511a2 0x1d7425a4611919a))))) (q (q (q (q (w 0x16ac04c8daf088a 0x5dc308475d9b52 0x6620a9c8f302a6 0x26244708cf916de) (w 0x1a6c34a875b0f96 0x1bec36588268333 0x39b4217850b0bf2 0x66430287a70c72)) (q (w 0x14c3ad831b120a 0x1a6c0af8375119a 0x23fc0bb81530202 0x23cc0a9815f06ea) (w 0x19cc4cc8ed682a7 0x39dc37d41778202 0xf942fd841105e2 0x23fc36c8e3f169a))) (q (q (w 0x19a20a9c74d02a6 0x54a0ccc4dd09b6 0x19cc76b415382ee 0x8ac0ba88cc8c23) (w 0x225c080869b0c22 0x1534777417582a6 0x11e423884c9001e 0x12e425b8f190882)) (q (w 0x16ac04c86390a16 0x23fc4828bad0c0a 0x7840a98101119a 0xd0c2b8422b82ea) (w 0x1eec31c8e6d092a 0x1d7448288f50c0a 0x404466822b11fe 0x54e0ba81e102a6)))) (q (q (q (w 0x1514413867514b9 0x1eec736842f0bf2 0x14c3ad89050c0a 0x5dc080869b02a6) (w 0x57c1ba88ff11ba 0x49c451415382a6 0x22641e68b4a824f 0x49c33b82431076)) (q (w 0x3282093c26b1366 0x3b5c47a8243088a 0x40446686730d36 0xb2c44d417582a6) (w 0xd8c09b82b882ef 0x23fc33b8bad03c3 0x54c08088cd112e 0x53c2fe417582ea))) (q (q (w 0xcc4029875b0c0e 0x243a0a9c15302ea 0x23aa0bac9110d2a 0xda435a88971a8a) (w 0x14c47988ff1dae 0x8ae0a98101119a 0x6540bb81e118e5 0xcc409389b30d42)) (q (w 0x554627412784d6 0x404466826b024e 0x54c0f8822b02a6 0x241a080c15303ee) (w 0x3022093c9110d36 0x226a0a9c6e9060e 0x3bb20aac8a50d36 0x2d641a0832302a2)))))))) (q (q (q (q (q (q (q (w 0xe9c084833d02ce 0x7864ff816c82ef 0x5de1d3810902ee 0x28144658e35121d) (w 0x2252115ce5f1c92 0x8ac44988a31c6a 0xae672488f28457 0xae444c820d1145)) (q (w 0xb2e08080790456 0x272c18588ed11d1 0xd0e19b82cb0e62 0x232c4878e3511bd) (w 0x9721a1c3370686 0x101431e86fb0dc6 0x9761858e7b0e2e 0x109417789e30df5))) (q (q (w 0xc2c3a78e7b04ba 0x1ba447983cd13ca 0x23f212ec0790686 0xd0e46e88c91c6a) (w 0x40447d4369866e 0x39ac0f28a8e86eb 0x4dc72f85210dc6 0x1447e4345868a)) (q (w 0x232447f88b103f6 0x1cc41a288970052 0xcdc1ba828b07fe 0xda437482cf06d2) (w 0x3b0c5ce400584ba 0x9760a78eb30bf6 0x8ae08080790456 0xc2c3a78e0f0c59)))) (q (q (q (w 0x23cc1a2c9e5132e 0x1e4759822b0dd2 0x1e600283370ada 0x153424784730c59) (w 0x4dc695886b109e 0x8ae75985330b46 0x3814397855f0e41 0x346c37d87650dc2)) (q (w 0xd2454685330b46 0xddc5e186910732 0x39c437481e50456 0xffc1b483750b46) (w 0x1cc42b6800500f2 0x83447940058ca6 0x2e542e3407991fa 0x79409b8e6b0732))) (q (q (w 0x225c2158abc841b 0x237422f80e714da 0x25fc46488ff11ea 0x1d9c38b8d170952) (w 0x39e1ba80050d6a 0x225c19bc45f1579 0x10ac46488ff11ea 0x12a40738d2b06a2)) (q (w 0x1dbc3b387171a2e 0x1600286b506ea 0x2be430c870112b9 0xd262d18e8481cf) (w 0x12ba1a8cd111031 0x225a025c4b90096 0xcba1b4c3750572 0xcbe48289cb0dd6))))) (q (q (q (q (w 0xcbc217cb8311e9 0x11c63e688dc865f 0x2412247cb0511e9 0xda41978471085e) (w 0x18b2197c375000a 0xf7415382eb01da 0x194c398856d1396 0x3b628380050636)) (q (w 0x2d4c07683450dd1 0x15b418d832f1d66 0x3b64798375000a 0x2202175c3a71c55) (w 0xb04005432f8582 0x3acc66c83888017 0x397c0f28ec086d3 0x8ac08d43dd81da))) (q (q (w 0xe241b48a2308e6 0x46e72f85331d66 0x1d9c22c8f13095d 0x1cfc2b885a30a66) (w 0x39c57c89671136 0xf7445183ef0c32 0x3b41ff8005065e 0x2e3408d40e786ea)) (q (w 0x16ec37383491d66 0x142b6837501ce 0x2c12e803c81cf 0x39c1ba83ff0582) (w 0x30ca005c00501da 0x7424e403d80d6 0x39c718800a8237 0x151c75c400b81da)))) (q (q (q (w 0x117c7548f6281cf 0x8ae10b8f9881db 0x33720bbc1fb02ed 0x103c264425d88a6) (w 0x1b0c36089931656 0x97400242c192fe 0x2632002c8ff0016 0x154242400b829e)) (q (w 0xd2629786890d16 0x313a1b4c3ed0815 0xae61ba80050572 0xdd40af8771065d) (w 0x313c080832f9dd2 0xae41ff8343000a 0xb2e0af82ca8573 0x397a1a1c2650991))) (q (q (w 0xb2c1ba82b9041a 0x1e603c82b8841b 0xdd43988029176d 0x22441f78e2a8053) (w 0x83452f876b0732 0xa471882b90516 0xa615c807907fe 0x1e6a03cc1fb0cb1)) (q (w 0x1a42106cbe915ae 0x1ba2165c5a306ee 0x14cc0a942a7854e 0x3c741a5829287bb) (w 0x1b74290868d0462 0x1dac3748153097a 0x54e1eb82a7156a 0x1c3438a80cb0b69)))))) (q (q (q (q (q (w 0xf5c1538ab502a6 0xdd4002856d02a7 0xa41ee80290572 0xa61ba80050572) (w 0x4046278e49065d 0xa40ee8375000a 0xdd4002856d02a6 0x21aa014c02903ba)) (q (w 0x54e78c8863145e 0x141ba8029189e 0x1a3423c8a2c8463 0x1b7416586fb05c6) (w 0x3acc29986e9068a 0x8c41ee873102a6 0x141ba80290ada 0x54e06d878e8053))) (q (q (w 0x1c6438f8d4d0ed9 0xf341af896f06b6 0xa455280048463 0x33c333876c8573) (w 0x3c264826514aa 0x153c2a6844b089e 0x15ac38887170e3e 0x169c09b8d2b0462)) (q (w 0x33e19886510eb6 0x2264118c0750015 0x33c74983cd1196 0x1401483750572) (w 0xb2c70b8e928597 0x3a165c0290572 0x1b0436182a90686 0x1dbc38687510e9e)))) (q (q (q (w 0xcbe32883cd13ca 0xcbc44c82311165 0x4ac09f813d1192 0xdd415c80cf0596) (w 0x16d2067c0050052 0x1b0c00784c904ca 0x1d3c095813f0d82 0x2794749876f0e1a)) (q (w 0xae40678907079a 0x33e00280290ca2 0x40462782c11dc1 0x20e2080c029000a) (w 0x194466e86b51a3a 0x404014800514aa 0x274c1ba80cf07fe 0x33e014825d0052))) (q (q (w 0x1406786511345 0x1a643cc40058052 0x33e00289008053 0x30b421586a90051) (w 0x1a7c326822f0cc6 0x237446488f511fa 0x1764260402991fe 0x4060b681071a22)) (q (w 0xa40678367112d 0x57c6868f4c820f 0x5ac08088b084bb 0x181431c85110a1a) (w 0x974080c0750412 0x232447d80290516 0xa40678271020e 0x41e3b88d0c8053))))) (q (q (q (q (w 0x3832014c02911e9 0xa406784ab0e66 0x2a540808a368053 0x232447a8c4f0662) (w 0x1c945768c4f0516 0x40606788fb0052 0x40447d81071209 0x33c3928aed189e)) (q (w 0x2bb462741018052 0x33c080872504e2 0x2f5c01441018052 0xa600289010202) (w 0x40611786a51315 0x19f2083c1f10cb1 0x163c2c1425d8d3a 0x1b6c5ba42718a96))) (q (q (w 0xb0608881668573 0x1e3a165c6a91999 0x1e4c4148ef50bbe 0x33042758b3e865f) (w 0xd1610586388687 0xd2e3458a650d11 0x3bc1c781b90341 0xf5e299880c86eb)) (q (w 0xf762188697187d 0x329448d893b1272 0x1d9c3548d6319ba 0x2034494440f8e9e) (w 0x103e299840f194a 0x6842c2800d090d 0xdd63b5838f06ea 0xe3e5ca8f3511b9)))) (q (q (q (w 0xe3c4838a730935 0x6841538bad120a 0x37742c180ef08b2 0x36cc1ba872d169a) (w 0x365c28581e50aa2 0x18fc3218cdd0426 0x3be4c3874f098e 0x45e08b83a7177d)) (q (w 0x24e45a68c3f1275 0x6863b386a919ba 0xe640d08b951281 0x24e435084310ed6) (w 0x3374077890b1236 0x190c0f2874f1b2e 0x5b2077c98700a6 0x246c47280710222))) (q (q (w 0x1daa0d0c885113e 0x1d3c3218db30372 0x6e402981a08373 0x190c0f2822313de) (w 0x14e43a780ef130e 0x35cc69241a18c7e 0x36cc1ba872d1bba 0x131c44f838f8aa2)) (q (w 0x8643a7898700a6 0x10be07786430342 0x8643a784c7071d 0x1a845f5438f8c86) (w 0x221449c891b00e2 0x14e40d0842f071e 0x18fc285874f19ba 0x3be4c380ef00a6))))))) (q (q (q (q (q (q (w 0x190c29c838f0445 0x24f20d0c1b90c7e 0x14c31f81a1081e 0x68631f853301de) (w 0x37740b8873d1201 0x23e46d983750e5a 0x3bc0d08213130e 0x190c3a784c700a6)) (q (w 0x18fc1eb88f681df 0x324c24f40ef81de 0x2b6c5fe417182d6 0x7b443f41a182d6) (w 0xf4467641b983de 0x2d631080b486eb 0x335a1c7cfa90eed 0x3ca21e8c5970c42))) (q (q (w 0x1cac52543d780de 0x10be59784c8881f 0x3c0a229c4fd0991 0x190c30e818119ca) (w 0x35520c0c59b043e 0x2d5426444718c42 0x3be30e80ee892b 0x162a25cc70d141d)) (q (w 0x18aa25ec3d11796 0x14462c285890b9a 0x14be372847b1c0d 0x460b5801102cd) (w 0x157e17c83ad0825 0x188c5e045b58412 0x1c945ba45c78e56 0x1f6402a82e08b9b)))) (q (q (q (w 0x17e61d98ad08bbf 0x17f6125871d1521 0x1a02308c5d70981 0x3a240b580370072) (w 0xbde17b8c148c57 0x23da316c13d1a31 0x19d647c866780a6 0x19de5838bc70aed)) (q (w 0x1a4610c8b1b0845 0x19c2360c20515d1 0xcf411387030596 0x30ba165c3a90682) (w 0x1449546e78212 0xea419d46eb80a6 0x4043828f748e5f 0x1d763148bd28203))) (q (q (w 0x17d203dc4d300f5 0x188c207476589ae 0x330422e849a8f33 0x27523ddc9d50f4f) (w 0x80464647cb89e2 0xdb61b687a88403 0x1f3633f84f118b5 0x2b92080c1110201)) (q (w 0x81471c480d8c46 0x20e65738484904f 0x197a41dc03702d1 0x43c3cd465f9416) (w 0x163c2b3483d81fe 0x108c4fc8428907f 0x15142e0857090c7 0x22062d3856a90d7))))) (q (q (q (q (w 0x35ca442c6211ae5 0x29dc70348938c3a 0x1b6438a87530eaa 0x14e47974895969a) (w 0x233609a8566915f 0x3a468c13706a9 0x3f43c848d380fe 0x19347d786ae91b7)) (q (w 0x19347d78bd48d5f 0x23861058ae891bf 0x239617f81f30825 0x3b6035806101d9) (w 0x30ea15cc47b0571 0x180c2bb48e98062 0x23b60f3865891d7 0x23c6030803f02d5))) (q (q (w 0x104a4b3c1fd1a4d 0xd024c3c2b70562 0x327a4c4c109076a 0x10b4180498b8a9e) (w 0x1f8c3cd87f102a2 0x104c20682d30fd6 0x26363538f56885b 0x6fe0df83df0389)) (q (w 0x10fa1efcb1f1915 0x7fc2094993899a 0x1c1432f41ff875e 0x197e7b5855d0732) (w 0xa424cbc61d1bb9 0x3f124cdc35d0636 0x111c466499d88ea 0x22060988880888f)))) (q (q (q (w 0x233615782ad0681 0x6342b280271509 0x268e109888119f6 0x20524d2c1f31acd) (w 0x26f42b248158d7e 0x15aa4d4c5570bd6 0xe341fe49b38896 0x1cdc2d083709373)) (q (w 0xbbc15449bd8e6a 0x271e29889c693db 0x13224ffc2151929 0x28160778b2f1af6) (w 0x282e324861d1d19 0xb244f64a0f8c86 0xb261c686fd0df6 0x258a4f6c58f141d))) (q (q (w 0x2d240794a15839e 0x2c6c2124a238e46 0x28be2ce8cb4944b 0x211e1088bb5108d) (w 0x20e2523c6cb1951 0x19442e6868b00aa 0x29fa2e6c72515e2 0x20e6344868b00aa)) (q (w 0xe5439085d10eb1 0x2ddc0ec8ca8872b 0x17462948ce683b3 0xcd61858b730669) (w 0xae207bc32d01ed 0x1adc68242b98e5a 0x121a52fceaf0eb3 0x1e4a532cccb1b7a)))))) (q (q (q (q (q (w 0x1212533c06b00c2 0x25c2536c7d90bbe 0x13f628084fd12ea 0x39ca280c60d0f79) (w 0x23c66d47bd8c1a 0x86405a865a92e3 0x37b205ac59701de 0x14dc6c1465b8986)) (q (w 0x29ce55d877892eb 0x103a53bc31f1df5 0x1de2207c6df0c52 0x13cc24d44f589ea) (w 0x1826304850d0eea 0x11b253fc2090825 0x11b624d84a10072 0x3502542c72b1801))) (q (q (w 0x1e4c50e4a8d8902 0x86c18f80d6951f 0x35dc5208d589547 0x158c07585d29483) (w 0x174e31084c881d7 0xabc2084ab98c3a 0x104c1f58f489577 0x2af610487f51e8e)) (q (w 0x1e1470f82ef1495 0x290463f42ef8e9a 0x29062a585931a46 0x5343c9860b1051) (w 0x18ac5294a4b8292 0x31a529c64d1852 0x138422840c78ca2 0x43446d44e18056)))) (q (q (q (w 0xd0e274834291b7 0xaf61c682bd05c9 0xc92172c0150875 0xc962bb85710e0a) (w 0xbe40a4814d1011 0x7bc206841302d6 0x20260a48f0e8877 0x2b461f583e70f2d)) (q (w 0x1d5a56bc2171b41 0x38c448a45558aaa 0x1d4353849c8eaf 0x29ae2a88a6a95cb) (w 0x227a362c2490d89 0x290a44fc89d00a6 0x1ddc16b84f70b82 0x333426b840b0ef2))) (q (q (w 0x7fa573c3a90e82 0x42472a41ff85fe 0x1dcc629879295d3 0x2e2455b868a95db) (w 0x90c3d587b91a6e 0x267a55bc3630ca2 0x1d043b181b509ae 0x2ddc4b184f70b82)) (q (w 0x1c543aa86d2836b 0x1b4e44a88ca8b83 0x3a82406c72b1019 0x232e73686390bae) (w 0x15e441e85431ee9 0x18403587cf0faa 0x1bfc6b4878a8a87 0xac43b1478b8e7e))))) (q (q (q (q (w 0x126a205c3ad0816 0x209427686b1086a 0x13b411d8792933f 0x15142a389d5133e) (w 0x216c65485770ae2 0x1fac3f687e7198e 0x258c16f8ca88477 0x275e1b089d6933f)) (q (w 0x26d22fec13f0bf9 0xdac50349b58b46 0x224e2a88892940f 0x20fa4cec5971339) (w 0x18a427e483f8a96 0x2a7e3508a9e89fb 0xcda3e0c70d0f81 0xaf416443378d3e))) (q (q (w 0xb2622d88ea857b 0x3b7a076c07501d9 0x1d421d42f785ee 0x18ae34a862a8877) (w 0x294a32fc1110cbd 0x1a6c4aa48eb8d2a 0x1a544a74a53924a 0x14cc61e4af992aa)) (q (w 0x23d434d88fe95f7 0x2c260298902960b 0x266a58fcf9f0595 0x33fc1218e53156a) (w 0x1864405499b8ca2 0x1d662218758956b 0x17b4339848d1569 0x2cae2ed853f1faa)))) (q (q (q (w 0x34d44824b2f9612 0x2ce659786510992 0x1bdc34582e30695 0x1d663ac8b38967f) (w 0x24141e0c7530781 0x207a3accb2f0eb2 0x14c44b890319fa 0x2242597c9051886)) (q (w 0x7fc45f4b398be2 0x39fc0ea888b0426 0x75634e88a50b62 0x5ac0328bd10705) (w 0x35bc0be887d0372 0x240c29985f11162 0x1194233861f00a6 0x1d6447f8b2f1c06))) (q (q (w 0x16c431f4383829e 0x2cbc30f8383112e 0x6c465443838a66 0x237458f88f28363) (w 0xe14121831b05f6 0xe0c8058904870b 0x27cc3c345d18ba2 0x21f436f8625040a)) (q (w 0xe0c48288f30992 0xf940f98410963f 0x21d436f86250f0e 0x2c7c45584c91132) (w 0xbc418d831d070a 0x232458483830ba2 0x17261d685c8870b 0xc6c30c8a4716a5))))))))) (q (q (q (q (q (q (q (q (w 0x225c58488c91d76 0x1a7447f4385870a 0x1d6400183850ba3 0x291e5d884c8870b) (w 0xe247f184e30886 0x14fc2b881b108b2 0x16c458483830eb2 0xe12271c003070a)) (q (w 0x45627185fb022a 0x1dc0db83630fa5 0x380c506814701f2 0xe240e584590856) (w 0x138e08a83850eb2 0x57c00185fb03a9 0x45427188d5070a 0x202a0eacb090eb2))) (q (q (w 0x110c26485ed09ce 0x7542b884591fc6 0xe0c246853f0bb6 0x75608a83851612) (w 0x4540ea8cfd1221 0xa08ac759070a 0x1ce20eac1151dae 0x3e403b81b706c6)) (q (w 0x10ac7018a0d028e 0x1de1c481cb08b2 0x22640f989f31e61 0xbc45b688750b82) (w 0x1b6461e897514f2 0x19cc55a41b78a66 0x22ac7ea85ed0bb6 0x14c45481d5036e)))) (q (q (q (w 0x1de24680770a7e 0x176c7ea85ed1569 0x72e59581d4836f 0x7ce4a786a311b1) (w 0x1b643798a991935 0x16c40f981cb0e92 0x14c2ab8077078e 0x45429980030a7e)) (q (w 0x288453e407783aa 0xe0e5b68c3c86c7 0xc6c5a986cb1629 0x6dc0f9438580ee) (w 0x14fc0298003070a 0x7543398115091a 0x14c0e58756822b 0x1a2a08ac11500ee))) (q (q (w 0x1ca438a8a8105c6 0x72c7a98b4c8397 0x1dc29986d9187a 0x454482407783aa) (w 0x29e203bc077022b 0x75403b81150db2 0x3a3453c40778a66 0x32fa08ac6d90782)) (q (w 0x14b42288009004e 0x1ae40ed823f0dfa 0x45425485bb0622 0x2c1400141158546) (w 0x2eb20edc07703ab 0x15b431281db14da 0x2a020edc00300ee 0x2d343c381dd1cc6))))) (q (q (q (q (w 0x22fa0eec6d9112a 0x2c120f9c8b50d36 0x155c08a81db03ba 0x1c2a08ac0770006) (w 0x90c3d041db8f6e 0x23d20eec651097e 0x41419742e39552 0x38c0f141058232)) (q (w 0x12442ed8e0303b6 0x1a842f6853f141a 0x183c27a40e38006 0xa0edc8670982) (w 0x620f1c077175a 0x6dc49340198a7e 0x45429f8019036f 0x6da00cc67300ee))) (q (q (w 0x1dc33981150a7e 0x3f543a080e2865f 0xa340ed40e38a7e 0x14fc7ea867301c6) (w 0xcbc00c87410bda 0xa620edc115120a 0x2adc33580270de2 0x194425f824303ba)) (q (w 0x77608a8904804f 0x225c46e89f5004d 0x155c071810505c6 0xc353867300a6) (w 0x9e2f6853f1faa 0x414171899b11b9 0x3f54001867301c6 0x77401385ed0a7e)))) (q (q (q (w 0x1dc0f181db0032 0x1dc08a853f036e 0x2c1402989030ce6 0x132200cc0770006) (w 0x267415c85cf0886 0x1de029892c804f 0x35ca071c2ad0cc1 0x2cfa082c72b0c46)) (q (w 0x1a2412582430946 0x341468186510e5a 0x14c002892e822b 0x76e10b81c6836f) (w 0x13240eec621175d 0x92e2788fd283c7 0xb8e27684eb1951 0xcbe16c82df0d05))) (q (q (w 0xe1624f89930939 0x288a1c4c6a51e3d 0x153469543c78db2 0x12461f789a488a3) (w 0x2602251c35f1621 0x12a62cd81570aa6 0x12fe2ed85ed17fd 0x138e0b3868502d9)) (q (w 0x3d7a275c1310319 0x267a2a9c6ad1e82 0x3b1c24f45718c0a 0x217c43087fb14ce) (w 0x206417245c18dae 0x314c60f8eb709c6 0x2ffc0f68bf085cb 0x53c2bb45cf9052)))))) (q (q (q (q (q (w 0x37618b80dc8c1f 0x318218bc50514f9 0x143431c468580be 0x1ce643284f48d13) (w 0x2b7a268c6a709a1 0x1c1411b40a38146 0x5b47ba806b0a86 0x5ac0a6828c8a87)) (q (w 0x13044148a6702da 0x17542f0860b17a2 0x1d260968e68851b 0x1a0a3abc3430981) (w 0xcbc20882d105ae 0x1e2e1f2878a8eb3 0x53c073801111cd 0x1e8630381f112d6))) (q (q (w 0x2632146c1f10519 0x166c50247b785e2 0x150e0fd85428fa7 0x1282405c04904d1) (w 0x7b40b8489580d6 0x23663658fe691ab 0x1572473c0711e51 0xcd41ef45418a82)) (q (w 0x2f0a1efc31b079a 0xabc7d5497593a6 0x17fc5f78e6d0c72 0x10445ca850117f6) (w 0x114a280c3ef03ee 0x1894596445389ba 0x17fe19a8efc89bb 0xa7a251c4a311b9)))) (q (q (q (w 0x187c6cb429f8c4a 0x264e55f88dc9303 0xe0a4cdce651a91 0x1448143838a66) (w 0x198426a82e493e7 0x221426442e58cc6 0x194467f48859126 0xf2418984249127)) (q (w 0x2d2c6fb835a8627 0x28362f28932940b 0x2a3203bc00500ed 0x2e4446e4a2182b2) (w 0x2a3664885b89447 0xf361e683df0851 0x23ec54cc5e311ed 0xf3455ac9031553))) (q (q (w 0x1cf42d785a906c2 0x2ade46e836111ea 0x373255fc36b1b7d 0x12b45148a0705d2) (w 0x109c214838d057a 0x12b61b5831b0e7a 0x23da503c6751205 0x350a56fc8f91776)) (q (w 0x11146a78a3b005a 0x1c4447e8a3b8b52 0x2c7e19883bb0e1e 0x3e42b3842b14c1) (w 0x159e302897b1dfe 0x81c43e8c0d180d 0x1a6461682e50d52 0x159c0a5822f0c9a))))) (q (q (q (q (w 0x2c7c38885a90aae 0x2b7c72d83bb120a 0xeec7688ab7095a 0x12b44648ab715be) (w 0xaea172cca711f2 0xb9447a42bb8de2 0x9da172cb33112e 0x30d44e442778672)) (q (w 0xb9647a82e511f6 0x2c7a256c5570ce9 0x1aa44648d311a8e 0xeec20d870d0ed2) (w 0x106e653867519a6 0x2bc447d83bb1531 0x1c9c47c46999206 0x53c0f282c08de3))) (q (q (w 0x1c4451d86f111ee 0x106c19886990e1e 0x1df234cc2e511ea 0x23dc2f188fb0432) (w 0xb9447a841b1206 0x8644c488b08de3 0x53c2b34769845e 0x23fc47c876911f6)) (q (w 0x241438885a911fa 0x29ec69883bb1cb6 0x1a6437889031192 0x106e47a82e50836) (w 0x53c1b587b310f1 0x334c55f88f911ee 0x225c47a841b06d6 0x32144a3441b9666)))) (q (q (q (w 0x334c39e889d113e 0xd84398889b1b7e 0x1a663658a9a8acf 0x1bc60f287ad06a9) (w 0x1bc41e585f11175 0x2ca42b385e3029e 0xd844818dc50e26 0x19d41b08cd311ee)) (q (w 0x15b446e836119a6 0x106c59982e511ea 0x275c5818a8c85cb 0xd84398891b13b2) (w 0x159c6df88f88acf 0x106c46e836105ca 0x6744f042e59666 0x190a0cec7530c4e))) (q (q (w 0x21442b5441b8432 0x189c6ee45678ec2 0x4dc4e246f18e56 0x11cc25745b18b62) (w 0xe43d08ba88ed3 0x25ac31c8e6d09d2 0x440b586070bae 0xc5440a47ad83e2)) (q (w 0x22e400c88b68f67 0x227e2d189c490a3 0x251e49d8019125d 0x1ad465e802b0159) (w 0xae4cd87510e9e 0x3d7c056c2b50681 0x17ac45b42b58766 0x6dc49d499b8bc6))))))) (q (q (q (q (q (q (w 0x24de3758936836f 0x3d9203bc0771271 0xea41a049c98bce 0x93446e836b11e6) (w 0xb1c113834f005a 0x3e42b08d051b62 0x51400680948ac3 0x16bc3d5802d0506)) (q (w 0x5fc32885e311f6 0x121204ac56111ee 0x19a464c8505094a 0xa8c163800d0696) (w 0x1c94016824d028a 0x101c0a2402d8ca2 0x36c43d5802f094a 0x19443928095005a))) (q (q (w 0x1572016c56102fe 0xb41a78db10856 0x23dc07c856d0a7e 0x166432b402d8ac2) (w 0x158447b802d11f2 0x3cdc6e28aa4805b 0x1f0466e402f8e4a 0x139c2644095818e)) (q (w 0x1c9404a89bc818f 0xbe6708675005e 0x1c940178a030a35 0x16a42ce8674805f) (w 0x16942cc8674812b 0xbe6b1802f11f6 0x240c32886871055 0x23ec2cc88f9005e)))) (q (q (q (w 0x20e437d41459ac6 0x67c10c81c082ff 0xaa426488b1077e 0xd2e35c86b70be2) (w 0x19ac37e80311009 0x1b7415d834b0cd2 0x371401685af0db6 0x169447b8a950ca2)) (q (w 0x1c946b1802f1206 0x173431e817e805b 0x1c9454a8145005a 0x358c47d85990ca2) (w 0x1a1c79b882a805b 0x23ec2cc88f9005a 0x240c6b186510e4a 0x4347bc402d805e))) (q (q (w 0x23e47268e00828b 0x358c2f188f70b26 0x3cc365802f1206 0x25b2016c651005a) (w 0xe1c54b402f8736 0x1554264417f80be 0xd2e3818ccc8577 0x304a1a7cb211161)) (q (w 0x2abc53183bf85f6 0x3e42b3440791fa 0xeb43f644859092 0x14161a5833c894b) (w 0x243c4848101120d 0x15561178aee8a37 0x232a2b0c10b1b09 0x1fd420982f905e6))))) (q (q (q (q (w 0x22f22b3c60703ee 0x23722e6c8b50202 0x1734448463d802e 0x146e28d88988b9b) (w 0x225c1b8810105c9 0xd8446488dd04d6 0x14fc1df436186d6 0xefe2d98d6286d7)) (q (w 0x23e2343cd9d11f5 0x57c6bc88f706d6 0x1a1c39288fb1c1a 0x2b040e2436b805a) (w 0x201679d88f88f83 0x280c6bc88f31192 0x1a1c47a836b1b8a 0x225a1b5c72511f6))) (q (q (w 0xdae47d836b077e 0x168444b81010c79 0xdaa1dfc8fd11f2 0x5c44b46879532) (w 0x2b7200bc8f919a2 0x225a41cc45918ea 0x32d42d6896d9516 0x29724dec36b120a)) (q (w 0x26f401688fd1072 0x3934365836b0d0e 0x20e634389bd06d6 0x23cc4ebc3a90aa9) (w 0x20e444b85ad15fe 0xb447e86a50e4a 0x29ec47c48398d0e 0x20e6343883913b3)))) (q (q (q (w 0x25b200bc01711b9 0xb4343801706ce 0xd9e1b5883911ba 0x2a2c44b8a371cb9) (w 0x1a1c016836b002e 0x1a240868a50802f 0x1d40b685e71bb6 0x151c2a2860503e2)) (q (w 0xd9c343836b137a 0x20e634389d9002e 0x2bfc47983a91ee5 0x1c2400b8839112e) (w 0x23f4392868706ce 0x213454a4017805a 0x23221b3c0171192 0x2532343c017173e))) (q (q (w 0xea441cc40d07da 0x1e6c7d08df8909b 0x376c426810d01fa 0x23e4426cfdf0412) (w 0x1d042f188f71606 0x253450188dc929b 0x1a1c47987251086 0x23f400b88c906ce)) (q (w 0x210e339836b005a 0x24141e383e51bf1 0xb447e884d078f 0xd9446e836b06ce) (w 0x23cc00b88c91086 0x1d041e3484d8d0e 0x23741b58367109a 0x5c464884306ca)))))) (q (q (q (q (q (w 0x1ffa1b3c68711e6 0xd9c47c8593196a 0xd9446e85e311ee 0x232434388f31086) (w 0x23d200bc36b002e 0xdac00b8a991a62 0x16b41b28c4e802f 0xb42b686750052)) (q (w 0x358c04a87250e6e 0x3b9a014c0171206 0x23cc482836793ce 0x189c5de43c78e9e) (w 0xdac47e8361078e 0x16843928737005a 0xa447c859311ee 0xf1e00b89031ac6))) (q (q (w 0x1a3426482871601 0x2ef436c86290af6 0x23dc1df88c90e6e 0x23d401488f90b26) (w 0x5c4818d63012a 0xf1c392802d06d6 0xc74571887c850f 0x1ffe4fb887c8d0f)) (q (w 0x210e1048687138e 0x132436d878d06cd 0xd9e482857b1086 0x3cc38d8aad0b19) (w 0xd9c10486db08f6 0xd9417d83c7050e 0xd8447983bf1192 0x168444b802d11fa)))) (q (q (q (w 0xa447c859311ee 0x1cdc6b1809511ea 0xdac00b89030e4a 0x1b742f28e9481e7) (w 0x3cc26486871602 0x23241b282fb078e 0x225c1b083bf11e6 0x23e42c985a111ee)) (q (w 0x358c04a88f50052 0x23f400b89030e6e 0x5e1b5802d0e4a 0xa656a845b0475) (w 0xd62016c4f31555 0x234a04ac32b0256 0x34f2079c1850e92 0x17dc321423b8dca))) (q (q (w 0x2c2c04f8308850f 0xbee2a68564813f 0x3332184cd5b11b9 0x23a471d436194b2) (w 0x240a1b2cbe7027e 0xcb415d4367895a 0xcb617289068577 0x1d8a1b5c7f91d89)) (q (w 0x346a0b2c3b302ca 0x287c17382a30d92 0xefe2998c9d14fa 0x23721e3c0530925) (w 0x3abc2b143cb8796 0x13ce09889c4895b 0x17de10a831f1b81 0x39e073814f0f59))))) (q (q (q (q (w 0x1a1e035810d02d1 0x1322364cbe90fd5 0x11bc6ea46db81de 0x1b964048e2088df) (w 0x2f4a280c60d0a01 0x103c17787259962 0x181c07347498e56 0x1e36273846881cf)) (q (w 0x2372316c62d11b9 0x2f8c26447ad827a 0x1b846d687829087 0x234e1558b7c909b) (w 0x2372344c6030d11 0x189c532412f825e 0xcac46e48e9898e 0x59638481648657))) (q (q (w 0x237209ec13d0f81 0x4245ac435f86be 0xab41be47c183f6 0xe944c38413199a) (w 0x25360ac8bce86fb 0x23721eac3d511b9 0x8f446e4247848e 0xd4e1a988dc847b)) (q (w 0x23721abc35711b9 0xf2446e435586aa 0x4de09b88dc8793 0x23721acc35911b9) (w 0xcc40a0435b86b6 0x4e609c88dc8283 0x2372091c12311b9 0x4cc46e412b8256)))) (q (q (q (w 0xd361a688dc8267 0x237209fc13f11b9 0x90446e435d86ba 0xf8e19883e28483) (w 0x2372194c32911b9 0xf1446e43c38786 0x90e12188dc878b 0xdc2124c24911b9)) (q (w 0xcc41b943718662 0x936198824c86e7 0x2372128c33104a1 0x265446e43d987b2) (w 0x265656088dc92db 0x23724decb1d11b9 0x2c3446e49c79676 0x279e56488dc93b3))) (q (q (w 0x2372501ca5511b9 0x1c7446e4a1f9696 0x28ee5a288dc8e3b 0x2372528cbb311b9) (w 0x2fcc46e4a5597b6 0x298e63d88dc94b3 0x23724c1c98311b9 0x32cc46e4a2d945a)) (q (w 0x29f667588dc94cb 0x2372546cb1111b9 0x357c46e4a9598ba 0x27964f288dc952f) (w 0x237254dcd2b11b9 0x37ac46e49e993d2 0x2ab61988dde954b 0x237255bce3311b9)))))))) (q (q (q (q (q (q (q (w 0x371c46e4abf9d7e 0x2b2674f88dc9583 0x237256fce4b11b9 0x3b2446e417382e6) (w 0x2bc667788dc95df 0x2372145c28b11b9 0x27bc46e4aff9d06 0x6a60d488dc93df)) (q (w 0x237216dc2db11b9 0x26fc46e42898512 0x9ce13988dc937f 0x23723d1c7a311b9) (w 0x276c46e47b98f72 0x6560ca88dc93b7 0x2372230c46111b9 0x25bc46e4b0398ce))) (q (q (w 0xa9e15388dc92df 0x2372374c6e911b9 0xcc462745fd8bfa 0x11fe198847e9617) (w 0x23720c9c19311b9 0xcc40df48d191a2 0x262e4c588dc837f 0x23724eec9dd11b9)) (q (w 0x33fc46e46c58d8a 0x114622888dc961b 0x237208ac11511b9 0xc4c46e43cd879a) (w 0x281650288dc8627 0x237204ac09511b9 0x25d446e43df87be 0x16c62d888dc92eb)))) (q (q (q (w 0x101a449c89311b9 0x2bac46e43318662 0x27e04f88dc880f 0x23721b2c36511b9) (w 0x4f446e4aeb97ca 0x10e450b8e9a827b 0x15743848aca8873 0x5600a801311bb)) (q (w 0x285e4988017125d 0x127a588c59b11d1 0xd0258ec2e30496 0xd023f2c1190fca) (w 0x42c2354b1f8452 0x2ba60388ae888d7 0x1adc37e84db0ce1 0x2cae0868e4e89b7))) (q (q (w 0x1cce39a87330e79 0x1cd650b80531275 0x1c863aa83290e41 0xd62596c59718f1) (w 0x12b2597c3290786 0x268a256c58f0a96 0x1cac19349a38b4e 0x12961cf84a4864f)) (q (w 0x1f22599c61f02f9 0x1f9c629879317d2 0x17c3b983e91f42 0x80e1018dd3017a) (w 0x26d207dc0fb0f91 0x3ac26449b58a96 0x1c34691847f0b16 0x3ae4da854b0b2e))))) (q (q (q (q (w 0x56c4cb8c1b0b11 0x12520adc597110a 0x11fe23b85970b16 0x125623f85811d65) (w 0x165c0ad8d23001e 0x37722c0c9b50a96 0x162c264861d01d6 0x165c0068a6301d2)) (q (w 0x11fa074c581136a 0x3c64092800f02b2 0x26d424a40eb936a 0x4a42cb8d2f001e) (w 0x4a40ad80eb01d2 0x26d42a580eb01d2 0x3a62a585970aca 0x2462075c7411e4d))) (q (q (w 0xac4071412992ba 0x1d4c313878081c7 0xac47af415b8e56 0x11fe11483b304f2) (w 0x1dbc6f38d7f068d 0x39b4414449581d2 0x58608681610f26 0x3e1a2c0c027121d)) (q (w 0x188c6cb45898452 0x110c35b86688b17 0x167c0ac8184910b 0x3d146234997810e) (w 0x1745348eff0642 0x8bc351827f00ce 0xee4403885a80bb 0x135c35840678d66)))) (q (q (q (w 0xf6409783548773 0x201e19583548d67 0xee242dc12f0319 0xa747bd8f9b045e) (w 0x22c41da89028773 0x25c42d58976876b 0x176475249779b5e 0x19a422984b4936b)) (q (w 0x153438d85ab088a 0xe044bb8daf12e2 0x114e07488fa8703 0x1c6c2a78c410281) (w 0xe0422285630ad6 0x2246c784c88283 0x1534556800f110a 0x158c09d8b5f0e36))) (q (q (w 0x1da209dc141088a 0x3a0a0c4c90a3a 0x1da6222813b1316 0x5060a085290095) (w 0x25c6581871b1305 0x25c422281410ed1 0x53c47c413b8276 0x111477c813a8283)) (q (w 0x11162a684c88277 0x153609d85a311f5 0x1c543a988850991 0x9d638782748ed3) (w 0x225c00280e71205 0x16441c0848d11f2 0x22622a6c13b0a9a 0x1534480497181ce)))))) (q (q (q (q (q (w 0x171209dc13b0b52 0x1e82271c4e318a6 0x3d1419f454d968e 0x91c1ac426f84de) (w 0x9241ac424787aa 0xd1628983448493 0x1fbc4ea850f0601 0x175c3fa8ad105a6)) (q (w 0xdf4541840d1cda 0x181c1d481f71a02 0x1e863068bee8a1f 0x1fbe2f485d91495) (w 0x5e672f81791ac9 0x2c3a021c0431de5 0x3e444e949778736 0xf045c584c89317))) (q (q (w 0x89c46e4a4b8db2 0x444334866b0856 0x11b640e846c91bb 0x3e4a556cabb0819) (w 0x2aee070880309ee 0x2b46309861b0981 0x2c0e5fc82d11f51 0x1aec4fd884d07b5)) (q (w 0x103c3a684c90a52 0x67c5d0484d8e56 0x67e2a886271426 0x1fec236484d909a) (w 0x46608c843888db 0x1cfc37f8ce90ed9 0x1f4e10987d28873 0x128625084e9153d)))) (q (q (q (w 0xbba274c3d90edd 0x284e311876f8e56 0x18a2a1c10b0a85 0x107475140638d4e) (w 0x10764ce86bb1a36 0x5fa35dc5970db5 0x147a0bfc7a50f36 0x1b6e4148bff1026)) (q (w 0xb8c366861509f1 0x26767c2880089f3 0x2a7e45186a11135 0x1806465860b0c01) (w 0x230a59dcc8511ed 0x23da506c99b141a 0x14c4a04b3f959a 0x6447c4053926a))) (q (q (w 0x23ec5a4c8f7168b 0xa1e2cd82869697 0x1552238c59b08e1 0x27a447c46a58d4a) (w 0xa6614c88c896ab 0x23dc4e383cb0ef9 0x28ec2cd818d1206 0xd7c09988fb043e)) (q (w 0x3a51dcb5511f2 0x166c1af821f15de 0x2dbe1e5835a96ab 0x23ea5b9cb9306a9) (w 0x28ee47c8a3b16aa 0x23225aac31b1191 0x282c3c442438486 0x87c2cd81590316))))) (q (q (q (q (w 0x23e451d88fb06be 0x28ee4d6800e9417 0x2dd6091832b06ad 0x23e43ad89e91675) (w 0x179445a4b819416 0x2e4c1af8974970f 0x266a4bacb811206 0x5cc139890303a2)) (q (w 0x35720e8ca0b12ea 0x5bc38687170e9e 0xd7c14489e502f6 0x107a0b7c35f079a) (w 0xf2c1088935196e 0x5bc4818a0d0bc6 0x5cc47c835f0636 0x744505862f12ea))) (q (q (w 0x5ce5c3891882df 0x10a4211832913f1 0x48e091880682f7 0x10220e8c21b1ee1) (w 0x18144b14273860a 0xc6e38c83548513 0xfdc1548b4f0841 0x128c1088c868813)) (q (w 0xd7c4df8a7d1206 0x24aa0d4c1a911f6 0x15b45a544238c0e 0x201e48084a38c5e) (w 0xc24468897582de 0xa2447d430986be 0xca4645841f07ca 0x16de2db896f120a)))) (q (q (q (w 0xf3448181a90ada 0x3a4fcc16f06be 0xd7c4fc8cfb0246 0x2a5a012c193004a) (w 0xf94144417b82f6 0x16dc0c64289883e 0xf34481817b004a 0x64c1af816f0ada)) (q (w 0x389445a40258352 0x3b543ad85eb0346 0x86c108856d11f6 0x960b781a9004a) (w 0xc6c012876b1205 0x1c7c4d4402586be 0x178c47b896f0b56 0x19d20bdc02511f6))) (q (q (w 0x2a1c20b8cdf156e 0x108438f832907fa 0x5ec48183df16e6 0xc6c0b7856d004a) (w 0x960d4819306be 0x87c43183290611 0x961af8193004a 0x201a0bdc0191201)) (q (w 0x15b40ae80f10aca 0x61c67d8d6d02de 0x25d2078c21f06be 0x3c66b680f10b4e) (w 0x2e4c48183cb190d 0x9601280f111f6 0x3c630a82e31d61 0x9409b84a302dd))))))) (q (q (q (q (q (q (w 0x35b40bd89ce82bb 0x5760ae802502de 0x2c220c6c9cd0049 0xf1c45d41939336) (w 0x9409b812f0326 0x960b7815d031a 0x23fa042c0851191 0x1c8c5b8415d802e)) (q (w 0x63640d88c882df 0x241400b87e911fd 0x5be1b6816f11ea 0x5be0b78d6111f1) (w 0x5be0b78d6b11ed 0x64e47e838111e9 0x240a0d1c1311345 0x22c42f581a99962))) (q (q (w 0x1bc46ab84c911f6 0xc2600781590e56 0x17218dce2511e9 0x21240cb84d518ae) (w 0x94413988c914c2 0x272c01282a3059e 0x3e42f58bef1206 0x3dbc45888ff0312)) (q (w 0xe0476b848d0326 0x74443e860d0636 0x24040c5821f11f6 0x37bc007815902de) (w 0x62c10f8309120a 0x37bc00781591ede 0x1766f7800f1442 0x23220c4c2951191)))) (q (q (q (w 0x2db452641d19452 0x9ce3ec86d914da 0x18a429787151699 0x1d0c58042958992) (w 0x8bc1b043098f06 0xd861bd8c5486bf 0x2f6419f87071e81 0xc54166436d8566)) (q (w 0xff627b8aaa87bf 0x10343e082d310e1 0x5b40b38413006a 0x54a20bc109074e) (w 0x168c697401b8036 0x7dc0f788a082a7 0x398469988a0883f 0x3c622d80f08947))) (q (q (w 0x19d22dbc5331421 0x3c5230ac8f9000a 0x23ca378c5a71302 0x175c3d747438a02) (w 0x4468947839096 0x7c40a78607168e 0x1f0679b88c88023 0x1cd23f4c025112d)) (q (w 0x130c52f41b7836e 0x201e2d185268e6b 0x23a2237c59f08dd 0x16cc203481b8e56) (w 0x17de29885f6880f 0x162a223c5ab088d 0xfe468a458b8b36 0x218e1fc8cae9097))))) (q (q (q (q (w 0x2c4245dc5e31611 0x3a46a848e98e56 0x25d616b8b0292df 0x19a282c3a90a09) (w 0x1a541de4067856e 0x12fe2f184be877b 0x3ca17ec74105f9 0x1a8425040f3841e)) (q (w 0x119623284f88943 0x52158c2b101c1 0x19343154015821e 0x1216242855489f3) (w 0xdbe39e836f1191 0x2322187c30f1191 0x8f446443118622 0xc1618288c8847b))) (q (q (w 0x232218cc3191191 0xc74464435d86ba 0xc1e18388c8863b 0x2322049c0931191) (w 0x2644644097812e 0x23604688c88133 0x2322040c0811191 0x90446440898112)) (q (w 0x97e12f88c88483 0x2322130c2611191 0x8fc464426384c6 0x91612288c8847f) (w 0x2322048c0911191 0xa1446442838506 0x18ae55888c8850b 0x2322148c2911191)))) (q (q (q (w 0xa5c464428f851e 0xa4e14988c8852f 0x93a133c26b04cd 0x9ac126424f84d6) (w 0xdde1358376849b 0xdc204ec26b0139 0x9ac1b9437184d6 0xecc2c48f5e84d7)) (q (w 0x19b6121866c86e7 0x12d2464c14914cd 0x1cba4cdc59f0132 0x269c423434b8696) (w 0xf8a4d1cb550e5f 0xba413349cf871a 0xf743b08f7e85d3 0x8142e489b093f3))) (q (q (w 0x440f8860a9363 0x1c2414d401181ce 0x42505c33b0cde 0x3d3c43340118bce) (w 0x117c1d583bd0a8a 0x7f432c4a119d52 0xc7410b8b609453 0x4c19f4a5f8142)) (q (w 0x23ba009c10d02d2 0x134c21e48ef8e12 0x2cb253ec55d087b 0xdc7954a878a66) (w 0x186c4b04a979d12 0x1c0638087450ef6 0x105a085c10b1ca9 0x78608483a703c2)))))) (q (q (q (q (w 0x1b64631441783f6 0x4e41234745969a 0x329c48342478e32 0x35224b0c2e51216) (w 0xd742104ab18e9e 0x2c0e366898e956f 0xaa2588c3110531 0x12da596c311060e)) (q (w 0x16643214b4f8132 0x1adc22586708c87 0x2db65d287ea96c3 0x11606b804501a5) (w 0x23e447f8b3711e9 0x2dbe3d68b6e96e3 0x3b2a5b9c0230139 0x140db4b81811a))) (q (q (w 0x33220dbc56d1616 0x1f742b7800100da 0x2c2e002891880db 0x1725c3c3ef15cd) (w 0x277c60e4b89810a 0xcfa4c6c6a3131a 0x5a24efc0fd0646 0x332a01cc0390082)) (q (w 0x275a020cd2f033a 0x66c07b419d8d46 0x44471e892a81ef 0x98c346419b81f2) (w 0x914548447988f2 0x113c57942458ca2 0x152c4d38b8893af 0x110c51e4a918012)))) (q (w 0x28f651a873c8887 0x4ce099824106b5 0xa4c06882c504a1 0x20c18e804f00aa) (w 0x2472027c0090a6e 0x1ff40c44b898276 0x1898532 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,139102516093015),(3,220453289377796),(5,47830702170120),(8,68725987008537),(9,238718269719232517),(10,382835107062423557),(11,2040039),(12,123703179010133),(13,25388807397082652425232390),(16,722987208043732520057752944644),(18,12953264180),(19,1040457423105220809),(20,95044101807840116536703393396551173586330705983815724),(21,5132071147260307904124873769984148),(22,4095636590562067726380),(23,382841706414252057),(28,39034340671495),(29,8523395679932774531204),(30,3837377671030823395333),(32,77077101647232625978974365),(33,2619698892536864374823),(34,7674638256168252833927),(37,972891882211803271),(39,564565947324636809682494070824),(41,1144053407936053374),(43,59848285179029953738506375),(46,4381532852988701921376667887009924),(47,571992889958408224),(49,4464440855001540378631),(51,37480722140570333244506140),(54,982955827027461095863823540265),(59,1139536064412590180),(60,2693517391279308349460),(61,57179772624966),(62,1144000075715584085),(64,79723788034088),(65,972888033719361671),(66,84121834545192),(68,110510113611816),(70,84121834528808),(72,110510113595432),(73,84122371432488),(74,959370085729984564),(75,110510650499112),(76,110511187370024),(78,7379382251952721133609),(79,9408708773485762191412),(81,7674624745370176069774),(86,490925348289355796),(87,247613700556333164107648778244),(88,3837359656632179695633),(89,68726724984883),(90,9335065929424181928093),(94,292758717542432797),(95,27204041017111690512547879),(96,4685909891720541315093),(97,88859885128368867581952006),(98,4575224925327454674972),(99,14631403599),(100,162184005533772),(101,1108012517094187174),(102,900803494196871191),(103,139104865656919),(110,12483698833),(111,103912372183069),(112,4021840617514677665836),(113,468429893160804397),(115,563003285574320153),(116,123709488275657),(117,38388006922695450907066412),(118,31435871780660139847262217),(119,1139534415481471191),(120,527407191676933740242582233161),(121,65287787225962336526418065),(123,7748474770410060284051),(125,391830761713639443),(128,3726625148993387438105),(129,468430992874053709),(130,9408852906269715611783),(131,436889298781020180),(133,382821912922955784),(137,69826371108911),(138,71939794170730649237487668),(139,382843356084346909),(140,55531041890309),(141,3837251568588701106181),(143,25389360799404313821626372),(145,846777895284269108),(147,8486403099393105141824),(148,64080447601127274584899666),(149,117107988783156),(151,86321931657268),(153,6936804518167793008680),(155,117108257234996),(156,86321663090740),(157,15369674953),(158,7859096689706898915380),(159,117107988668468),(160,14361501719),(161,954848893111279751),(162,27203708975707365537128454),(169,1013427027636887685),(170,8486403077402872586264),(173,140203706245335),(174,2039910),(176,16118796218247631296296920847959080966),(178,563017029201076269),(183,16711688345),(184,40878264097695863098152565067800059912),(185,954873082635100232),(186,8486529200182671515712),(187,30226355516597670351446041),(188,76473745582601030897967257),(189,136354542051413),(190,123709957578897),(191,314456416978594864540265103366),(192,123709488111769),(196,8486331026406911295528),(198,136904298405928),(199,572025876515348512),(200,16980402364),(201,117108256833608),(202,1139527816062410804),(203,238715522013962260),(204,125909249695949),(205,567044245771607813137906212885),(206,534854476883409767271974215721),(207,77078356160939826206998685),(208,27203708975707366006923272),(209,1013427026496037017),(210,122608030015634),(212,17114439804),(213,1139536612959887380),(216,38388006931717495716503634),(217,35738288889877),(218,4686036000755103023164),(219,9334737114967692730421),(220,105562780213273),(223,623979814585573784367605579829),(225,1819489987478298665),(227,123709554950289),(229,9408970011955728621740),(232,869295894293446696),(234,1035937873578877013),(235,140204511649982),(236,69827377872919),(237,123709554925713),(238,123709555400911),(239,563007134804353069),(240,292763114984939545),(241,1013429777423065292),(249,8486403079601895841820),(252,328778717394550801),(255,562985690300915729),(256,436900845800628241),(257,314466089639638480371205775385),(262,122406432604747098205863942),(277,8302034751047320445073),(280,391853302507347993),(282,31435797993665150559920133),(283,722988418740655753939327975428),(285,1148544913673674942),(286,95118829191208),(287,125905692565544),(288,90718635196456),(289,125905154768936),(290,1040457422299242536),(291,1130498624762978356),(292,8449455560357066211380),(293,69827377619015),(294,774709854475821097),(295,1026915284114505769),(296,1026915284114505781),(298,38386973832974677137629204),(302,4464607518428148318249),(303,96218475716648),(304,127005338427432),(305,127004801294376),(306,9076838540037728886919),(307,95668719894569),(309,1116998273119723561),(311,255031667983396377978766172164),(312,9076811516241478590662),(313,9408879935014238224577),(314,1148548762098712766),(315,18438074320190232779202568),(320,123709957972128),(321,101716034101288),(322,91820295004200),(323,8302034750494342643740),(324,3914970574576625371637837124608087),(325,139102516387892),(326,53332018798617),(327,6789194543930004275240),(328,828759099600830504),(329,792724804889280552),(330,1148544913203978444),(331,828759099600601128),(332,828759099466383400),(333,3837314625581896466439),(335,140202833731744),(336,175375997321260),(339,16980074548),(344,4021840617514677665841),(345,37479061866046405432614940),(346,572025875709927444),(348,127008962699471),(349,9076816011044274528403),(350,13960208573),(352,382835107532316694),(356,436896997912944662),(357,8449491560009778503700),(362,3837377671029682577413),(365,9408979010356273111092),(368,140203236565158),(369,69827377635407),(370,16711688264),(372,105014568730665),(373,35738289086493),(374,626460531142294351367126524040),(375,140204713099486),(378,83568588398613),(379,222853690697250034379781521457),(381,120411020501140),(382,572025876515356719),(386,106114751782952),(387,11879702568),(388,77078245480485828638023712),(390,10469777441),(391,106114751766568),(392,11879686184),(393,7121298991499581726772),(395,9298185948227756982471),(396,106114751537192),(397,109957673107473),(398,11879456808),(402,88859885128365020432351272),(403,9408839394920943370390),(404,12550823988),(405,12013690932),(406,136902620020800),(407,468430990793498671),(408,68916151100269870747131957),(409,139103590695085),(410,139103590424753),(411,3800421132488487018521),(417,468430991934496847),(418,436900845800923153),(419,123709488275652),(420,4990062091780373013890242077819028),(421,563009331411722276),(422,103916265185332),(423,8301904129064263073820),(424,1463717709329129476),(425,846777896962129972),(426,846777896961998900),(427,828760198978109492),(428,846774597487591476),(429,846777896022474804),(430,106115287646248),(431,37782916828106973918961705),(432,69826370838587),(433,1135037963283595461),(434,972894629849505844),(435,14362312789),(436,571992890830880815),(437,30226466282644251840389124),(438,20605143555348208803257764455995637780),(439,136903694426152),(440,864792843481686057),(441,38388006927186405009727496),(442,16980123821),(443,1116998273120534569),(446,562985691106353184),(447,9408974511706864222412),(448,125908377215129),(449,1148544913673625793),(450,802216581217963555740656402436),(451,1819489987679658030),(452,3726571094802407170056),(455,4685968447862754230310),(458,76776087812551869449257115),(459,1148553159809392795),(469,311992023466418580665611681865),(474,138548934582325),(475,1116994422614433833),(476,1639378987799453737),(477,136905708183753),(478,110621361619237330831917126),(479,5152356030628971475908617729310921),(480,140203236532443),(481,103916399468596),(482,139100906020916),(483,5839167517),(484,106115557072948),(485,106115556941876),(486,1139516820946157620),(488,1013428127551529120),(490,103915459944500),(491,22541666271249),(492,139100905775156),(493,139100905914525),(494,486445391383535689),(495,8707732500884695056524),(497,9298010295745312423989),(507,140200686117036),(510,4095636603756207259692),(512,468430992873914404),(514,8412688192243150454984),(515,1121531562246217780),(516,631424986975937236881731158188),(517,563017027993190445),(519,140204712845519),(523,35737684910105),(525,1013431976446140573),(526,626467483646488383736411332769),(527,123155503390753),(529,1008922871139590228),(534,14456672959355533238530143528209760260),(535,8302016736649750872224),(540,9334899245653924028484),(541,2693517401725474119684),(542,1459221259681832964),(545,1031443075682607240),(546,117112150016204),(547,959382182840967301),(552,1013430326977044532),(553,118211795820640),(560,1139511871331786804),(562,572025879065714767),(565,46731190542358),(566,2109623165751792083307284272848964),(567,7933032307332046069895),(568,8302003220899375030417),(572,1071983718397173800),(574,8302007728900203028615),(575,38388006927186405009727526),(577,14757823148216879308818),(578,534854476883351222128501760041),(580,1013427028106944665),(583,900789751375388694),(584,69823350775825),(585,16912130077),(586,1139534415213011132),(592,36573732668494825799581704),(593,1008892088639037473),(594,1842040971433844782),(595,139104060465340),(596,1148541614467260563),(597,136904298897592),(598,8449622215536330580174),(600,118478567708927282362253318),(601,564564738657337360201624387716),(604,1130522268155822230),(605,1567320846488952860),(606,8302003220902125445140),(607,562996688101949456),(608,224306412503116),(616,4464472393944773500953),(620,47832312815641),(621,125907840139428),(622,1148541614534811808),(624,116561655931021),(625,15089828494601804316697),(628,139104059891764),(629,65289853400915678606860424),(631,69827176439870),(633,7969952819276588228761),(634,13503588686185123004494),(636,4464575992126815543303),(637,139104932896952),(638,1148536666665394383),(640,8523620417),(642,563009331411722260),(647,4612122915424361160744),(648,628947897159993720095716720790),(650,58337681405931764137042065),(651,139103724937380),(653,564564738362135384879714967593),(655,802216581217963559589350285382),(657,123709689569425),(659,1013428677173125280),(661,17281992426353354334483322461829537862),(663,1148544913740849359),(666,454899300049461268),(672,25692551701197325070286852),(673,17282012679045747250234880761578889241),(676,118211795386440),(678,463924093772202009),(681,4686036001857030864941),(682,65289853040595266313822249),(684,118211795820692),(687,562985690569449504),(688,382841704400756744),(691,37782510923160765480796201),(695,1787980734951661572),(696,572025878663061551),(698,85772108210197),(700,213856219611140),(704,69823768085962437826478144),(706,999917878962077846),(708,4021858611570007154696),(709,1148541614467588249),(728,8301994212603360124980),(730,4612122903328390979609),(731,1139541562978214089),(733,1035953272043544681),(736,20937592538597162213973322437239185426),(738,1842001386330562566),(739,1148557008301646014),(740,562985690569318417),(741,572010483352510493),(742,564561109961182881686277660700),(743,237711691510045668923557617689),(744,126451958226985),(745,1013432526336352460),(751,140203236565127),(762,3542180232303420735516),(763,923344037020311688),(764,562979093835259945),(766,1031441425005322292),(767,1139536614907257025),(768,309514329076704617347842146336),(772,38387896246746154290192452),(773,53331616145440),(775,51682885550105),(776,1837537373954097228),(778,16980295801),(789,136901613223976),(790,1013428127953821748),(798,8412152194057900466201),(801,1121520017173307552),(807,468416697343705096),(811,15033409621),(812,328785314934104084),(813,139653010940109),(814,16913268821),(815,76468395468302923059339289),(818,29139474325533),(819,16980279383),(822,1031448572635545640),(823,2109620688057955812204622354128902),(826,16980295892),(827,631424986975536369779006291990),(834,314462462050491363246976794649),(835,328791911534084101),(836,436896997912944672),(838,130857387475110),(839,139104999555229),(840,8301904132363334828189),(841,1139547610292166869),(844,1135032462235500655),(850,65289853027069074268921897),(855,31435871794158843229233184),(857,9334881261495541506100),(861,9335065929424517562569),(864,292766963879583761),(866,8449626711987856973876),(867,1148557009710751933),(868,17531121683041232512786438),(873,9408879931164470018088),(877,17281992423875962987930555386316767248),(882,1787958191070584836),(883,292763114783580182),(884,16979968052),(885,1139533859148005463),(888,68010157986600012182036633),(896,2576173065972032587387836752429076),(910,1022418281489924148),(912,9408947487359112798260),(914,1148557008167428302),(919,9408708769087514419240),(921,9335174022963071197384),(922,1040457422635442381),(924,14905541235787048927310),(925,16980418686),(929,12885942369),(930,1148553160413659334),(932,17114833111),(933,3579091728801565245449),(939,123314270987379752888311884),(940,3837386676580475330592),(942,140202699579596),(943,1013398437112283152),(946,4021822603116570853404),(948,1148555909058379977),(951,140204712902871),(953,184665178854596613),(958,10470006869),(961,21104030036372685446239567487525290016),(963,140203706269886),(964,999917878961578119),(965,631423777164358608555522703423),(966,12028209428465325760518),(967,25388475337673277540712452),(968,216055242866692),(969,218254266122244),(970,1121531561441304760),(971,213858904293420),(972,1148557009174143191),(973,222652312633348),(974,224851335888900),(975,1148538315932745878),(976,8523620411),(977,6789185535630768283700),(978,238713322386694149),(979,3837386691974577856580),(980,136902688047257),(981,8449626715836416032917),(982,117108525670452),(983,314465183056012789434441646124),(984,1139540459775164573),(985,112713432309933),(986,8486529217774857560160),(987,6530692377783019274265),(988,74659618924862195027443764),(989,17282053276056533804912920751124103212),(990,69825498578969),(991,9334520931187173957652),(992,136905708019752),(993,3350805),(994,314473645979557527896218501152),(995,468396903785209861),(996,391830761445163027),(997,28715308972093318854197292),(998,38387453524891683795820582),(1000,3252517),(1001,1139534415212552345),(1003,3350821),(1004,140203236565190),(1006,3252519),(1008,3350823),(1009,216057927548972),(1010,46733271146501),(1011,217707194990636),(1012,12952436760),(1013,222105241501740),(1014,224854020571180),(1015,29319144494420651753529348),(1017,31435871780652443064893447),(1018,68723839295520),(1019,3350833),(1020,213861052039244),(1021,216060075294796),(1023,648558480663453716),(1024,4612068867280560570412),(1025,4021840609816753848364),(1026,963810456794112025),(1027,1013427027905683616),(1028,218254736023556),(1029,126455515504777),(1030,1148541614467752086),(1032,1148555359436914878),(1033,3252549),(1034,112713432170669),(1035,3318085),(1037,9408875425917187055816),(1039,105561640116311),(1040,3318087),(1042,222657145061452),(1043,292756517445337105),(1044,217709342736460),(1045,139650862653527),(1046,16711614566),(1047,16711876734),(1048,564568667961435045571306504368),(1050,3318097),(1051,391859900382445593),(1052,314467297753778833910128607238),(1053,175654130839355399),(1054,1824004580007124998),(1055,1013428127954141332),(1057,1013431976580546766),(1058,3318109),(1059,9408708773486836031641),(1060,3984965149811403989012),(1061,1148524020469530799),(1062,77078356160937626244219037),(1063,9408979012007151444116),(1064,8301998720048258031644),(1066,3837377668281373466665),(1069,65288783381671362859958324),(1070,1148541615004664012),(1073,1148555360443310255),(1076,959377234770149510),(1077,6107619398),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1081,18135842856281025699545094),(1084,136901546475592),(1085,1139536614034833596),(1088,1013427027301343385),(1090,125909249663177),(1097,127008962355252),(1098,3837283095438514397189),(1103,1013427027905683604),(1110,88859885128365020432375848),(1111,123709555220625),(1117,6510272597),(1123,109959283810345),(1124,1787969185918410761),(1125,309514329740787404001386004512),(1126,29140346839060),(1127,1139537712271196241),(1128,7859159753297231028276),(1129,1148553159809417261),(1130,40878264097695863098152565067330232328),(1131,1139534413736378525),(1132,131404458352765),(1133,1769943792292634630),(1134,8707894651356094832665),(1135,3837386693622905561120),(1136,436884902009708561),(1137,9187433413538822389784),(1138,35738154770449),(1139,40133852315665),(1140,77077507516136843392909465),(1141,20106662774517447867734071207283277828),(1142,328785314732777492),(1143,247613700187312731283102154756),(1144,328784215422476295),(1179,1139533865389334624),(1187,8486515701484524347494),(1190,8523364153085175996551),(1198,463922444504809545),(1199,722987208486467894123423760388),(1200,136894969610304),(1201,69827377741886),(1202,51682885672982),(1203,436878302859436054),(1204,108313439240333),(1205,53332152991769),(1206,972894631594500148),(1207,9335065929424181969072),(1208,58034047714703893663907904),(1209,130857387319462),(1210,572014334193311791),(1211,35738087759892),(1212,8043501078399339872396),(1213,51682885394454),(1214,1139540462594072724),(1215,17114833132),(1216,9408852907919050023065),(1217,7969952822025367101492),(1218,126456656355462),(1219,59927746158624),(1220,562979092895604761),(1221,1139536608329474073),(1222,164713448797091595327621874425272618598406),(1223,495453140528439366),(1224,977347095474798616),(1225,106115557081140),(1226,103915527053364),(1227,7933005263191407755399),(1228,17114833125),(1229,7933005284085014405160),(1230,37782916742525936615145516),(1231,69827377741871),(1232,977365238222061640),(1233,1148524018388901928),(1234,35738288988177),(1235,106115288473640),(1236,65289853518005418479853620),(1237,101709120864280),(1238,1040449724912705683),(1239,38387158331941711673212932),(1240,122106193817057960447385617),(1241,1031443076219510932),(1242,3579019662959512485917),(1243,292768063793995808),(1244,139650796069038),(1245,119307279958088),(1246,869295894763405364),(1247,1112492474402766900),(1248,9335115477815639122096),(1249,6825997952931338715164),(1250,972894631259349140),(1251,846777894210412596),(1252,38388006958739093681815596),(1253,16980123822),(1254,84122639433780),(1255,9298019304593834606645),(1256,16980418724),(1257,16980418748),(1258,3320765255823988736044),(1259,8449581681490282053765),(1260,1139511872674177076),(1261,846777895552704564),(1262,959370087072161844),(1263,29139474259987),(1264,968384434159108228),(1265,123709689569484),(1266,139104999710772),(1267,828760199582089268),(1268,118211795427380),(1269,896324634721984520),(1270,123709488275616),(1271,139104999415860),(1272,31131979875570177766735876),(1273,117106310848599),(1274,101715093651496),(1275,328780366661976081),(1276,37782732347146642385182745),(1277,16980222140),(1278,7969952819276588228755),(1279,869298094524833937),(1280,17114800312),(1281,139100905914420),(1282,69219010019235597269631028),(1283,14363033724),(1284,37479061875055253954797596),(1285,17282012684000832248559776867069272100),(1286,138552693456993),(1287,123709555400864),(1288,20937795360220643530174656215439843332),(1289,140204712927447),(1290,572025876313808919),(1291,116556286443604),(1292,131404123218092),(1293,139650796069031),(1294,14610258207223765532701),(1295,1022420481855488052),(1296,8523368657784918974599),(1297,77078282130749906077515828),(1298,7121298993149788815517),(1299,118207768879236),(1300,3578997135614385790996),(1301,9334921797191997825177),(1302,117107988676660),(1303,140204444410057),(1304,117108257235078),(1305,972891882211803145),(1306,136901614051380),(1307,136901613223960),(1308,65288783381671362859958405),(1309,8523364146484884848772),(1310,136903694426164),(1311,972894631259349128),(1312,136904097587413),(1313,4095636601008770613294),(1314,69823350833184),(1315,1148541614669103308),(1316,1121531561441165465),(1317,1148544913942257870),(1318,130855776870576),(1319,495221960208428173594758512681),(1320,7969952790684789407796),(1321,9298194951023394496617),(1322,968391031027638324),(1323,30226466255621554296102916),(1324,564565040962561218605871243316),(1325,103912238432364),(1326,572010484829143110),(1327,8301741978034516303912),(1328,463926291520200745),(1329,118761551192116),(1330,7859141735599918260276),(1331,1787969185918369801),(1332,3837377660034230853670),(1333,9335160511064878801074),(1334,9408879935014238273736),(1335,139104127500494),(1336,18135842856279375626797062),(1337,38387379737914290452594750),(1338,123709957996577),(1339,869299194304897169),(1340,15973613741),(1341,16711868629),(1342,97926681120450758196756484),(1343,436884902009765913),(1344,140204578291884),(1345,562985691106377760),(1346,1148539965200146604),(1347,1040455223410761864),(1348,47830903496712),(1349,436896997510029337),(1350,1148524020200898612),(1351,240188780071493483009832697860),(1352,65289927318514504312086568),(1353,83015275585544),(1354,1148557006153965620),(1355,299612623073542241224168251399),(1356,14228103265),(1357,1013427028240834612),(1358,1837537373148790860),(1359,8412616101108034379800),(1360,3726625148994528288793),(1361,7674714813513627435144),(1362,7859141735599247138868),(1363,9076816018191838306482),(1364,15034122365),(1365,4095636594410358423596),(1366,35738289020960),(1367,125357748035653),(1368,139102919336093),(1369,328798508603850769),(1370,16913268948),(1371,7121298999746991915048),(1372,123710025162956),(1373,2576135920818977133846715372519468),(1374,309514329593235979306726195225),(1375,7859258841836291145780),(1376,139103590129716),(1377,12886466733),(1378,139103590695076),(1379,382843355278901268),(1380,139102919041076),(1381,382835108740366361),(1382,10469777493),(1383,71333560125763489279221905),(1384,224308895670348),(1385,864776896871931929),(1386,38387896237737305700835372),(1387,1013427027636887697),(1388,328785314934104086),(1389,238708374114467845),(1390,3726571094801937383449),(1391,1121513416210718772),(1392,7268863929742976516229),(1393,328798508603834385),(1394,4464440867097980248089),(1395,4686036000755103023157),(1396,328791911802544145),(1397,972894631594532916),(1398,119989097514885949906165778),(1399,65289927187891973176582196),(1400,65288783381669163299807284),(1401,972895731307806868),(1402,140202699579488),(1403,562985690770677785),(1404,9298194966416557285481),(1405,1148544913673625776),(1406,1031448024021803144),(1407,140204444229684),(1408,15973589168),(1409,4685941425715100115014),(1410,126457259958377),(1411,4058752127208035762198),(1412,8322211925),(1413,9334953287748799856712),(1414,125909249400884),(1415,32989308690452),(1416,828757450198941736),(1417,6936754982421794029713),(1418,69826371051545),(1419,463918596079820825),(1420,4464575992129231691817),(1421,106115557081245),(1422,4686036001855554265096),(1423,270245117720600596),(1424,8301904129064263073949),(1425,38387490413869084560539692),(1426,3837386689776091471910),(1427,1013428676904648840),(1428,136904298799288),(1429,238718270792998917),(1430,12483698728),(1431,842263300809064500),(1432,136904298659993),(1433,1148541614735728785),(1434,136902151184436),(1435,463922444504735766),(1436,702645113142812696),(1437,16913170529),(1438,1035937873579024425),(1439,14228357217),(1440,69827377684542),(1441,463918595878494230),(1442,123709420413013),(1443,6107619353),(1444,123709421158521),(1445,117661972242528),(1446,140204511650014),(1447,7969930299079226761256),(1448,9335065929974206136480),(1449,130856984846512),(1450,12953460776),(1451,1040457422433992870),(1452,292763115857379348),(1453,869299742986707031),(1454,495453140528439334),(1455,118761551274131),(1456,125908377247908),(1457,6936718953624775065733),(1458,544992186539229222),(1459,463926292795432998),(1460,139104060145787),(1461,69827377684545),(1462,3505273228957730586668),(1463,7859182271294428389428),(1464,1035945575461928982),(1465,7379382258549992243241),(1466,828752501658509364),(1467,69827377872958),(1468,8523409190730717003911),(1469,138548934615101),(1470,1148553159809417388),(1471,1130533264211607716),(1472,68009936535594184767217704),(1473,572013783363952665),(1474,136905708085332),(1475,572025878998425653),(1476,1031447474265129032),(1478,140202833862860),(1481,139101174472756),(1482,69823350931488),(1483,292763116058705949),(1484,69823350874141),(1490,222657480679500),(1491,17046183999),(1493,9371972920119112179817),(1494,125357748330601),(1496,140202833805519),(1500,4362461201),(1503,382843355748802580),(1508,106113676836880),(1510,1148557008100319422),(1511,1040449725718405270),(1512,46731391868947),(1516,37479061866046405432672284),(1518,25389360799403214108672004),(1519,69825297129531),(1520,11953981098307493601284),(1521,123709958062285),(1526,3726625152843020312601),(1527,8523595835),(1528,1787975784061992985),(1530,69827377766462),(1531,436871705521192977),(1532,69827176046639),(1533,69825296998447),(1534,3320765255821773955076),(1535,3542180230654153293840),(1536,1148553159809441964),(1537,1144030860094988372),(1540,127007553093807),(1541,140204444491977),(1542,12953460752),(1544,2361444477154332344336),(1546,3320778767723590647824),(1547,1040453574143418569),(1549,981902929958609095),(1551,25390246441303524251942918),(1553,4612176966317611827237),(1554,16980336828),(1555,468430992672219143),(1557,382828510462550021),(1558,486445391383175204),(1560,3837386691975785865248),(1562,136903761068104),(1563,121332028120386467543837097988),(1564,136902151184424),(1566,140203236393136),(1567,486445941273698372),(1569,69824827531289),(1572,140203236368577),(1573,140204712976577),(1574,57181383270436),(1577,391835709717291015),(1578,69826370846779),(1580,1148557009711014095),(1583,972888033719287889),(1586,609133602644441523648273203334),(1588,140203236507838),(1589,1071983720276877513),(1590,1148544913942175945),(1591,468430992873545735),(1592,118211795779732),(1595,113261375807631),(1596,8523368657784785150088),(1598,4464598510126361813012),(1600,8781442869801547219012),(1601,74357129233564152391467154),(1602,16912228437),(1603,10470006881),(1604,427876601364160520),(1605,12953534641),(1606,436900845800652817),(1607,16711868600),(1611,68916741666347340694356100),(1617,16979968157),(1618,16711876823),(1619,16711868617),(1620,69827377872990),(1621,1148556458747240655),(1622,7564011834922329342097),(1624,17114833101),(1626,17114800344),(1628,17114832957),(1629,4612154448320548937801),(1630,1067478469435760772),(1634,1148547662855405744),(1635,38386900045993434027507756),(1638,563017030878896181),(1639,1076486768202145926),(1641,136903493492920),(1642,436900845800595473),(1646,16980590821),(1650,123709689569486),(1654,16980082861),(1656,65288783381671362860032133),(1657,14610226678178284904519),(1658,9408708775686396280992),(1660,1139536613296578748),(1661,7969822190145161560199),(1662,123708548587673),(1664,53332153073729),(1665,129757876101284),(1666,129757876101316),(1667,9076770979996407218326),(1668,110513871855712),(1669,140204712665245),(1671,4575283472122610548773),(1672,1842020078028251140),(1673,232759931426677612220204130308),(1676,123709488275604),(1677,129757473218736),(1679,1148541614467653792),(1683,238708374383042582),(1684,495452590638293065),(1686,123709958054089),(1687,972894630990553221),(1692,1013431976445870161),(1693,1071983720075550921),(1695,140202833731774),(1698,139104060186781),(1700,139104999710877),(1701,4464566973385440542788),(1705,1139548160047816892),(1714,1121520016569286804),(1719,1013431975909269661),(1720,47833118089224),(1721,9076798002144061571207),(1722,53330676531248),(1724,16711950551),(1725,123709555318944),(1731,968391031967555785),(1732,118211795853513),(1733,972894631594533017),(1734,118211795460249),(1737,16980271292),(1738,1130525566757953671),(1739,1013431976446140569),(1740,69823350931481),(1743,139105000005837),(1745,7379449814194140029060),(1746,1031448024021803156),(1747,1148541614534877392),(1749,139103590383803),(1752,127008962543780),(1753,1139534415481462938),(1755,1148541614736162970),(1761,7563957791726800871560),(1765,140201625723056),(1768,8523368653936427344008),(1771,140201692881072),(1772,4990042282019735149658621567631494),(1773,391853301903335431),(1776,68010047175511386971357332),(1777,292763115857453076),(1779,123709488275589),(1784,3800484189480675614761),(1790,9224371949235441213587),(1791,30527590793274302167826436),(1797,140203236311206),(1798,136905708282069),(1800,1026935627428962436),(1805,88859885128367218314510342),(1806,1842018980395655174),(1809,53332622835729),(1810,53332622778385),(1811,69824827367446),(1812,463918596079820822),(1814,68723839320093),(1816,69824827367449),(1819,1040457422434017446),(1820,184665178586120209),(1824,27204004159657838140555282),(1826,1148554809278390456),(1827,8301904132363334844569),(1830,572025879535558743),(1832,9408974511706863960236),(1835,1013428677374386333),(1836,1013427027637182621),(1837,140204444393673),(1842,138003005079700),(1846,53332622811168),(1852,954875284611965093),(1853,139103322087600),(1854,1013431976445870225),(1855,1013431976445812881),(1856,139101979811997),(1859,544996034964398118),(1862,15101280465),(1863,1035953266741813289),(1864,224306882322510),(1867,76469022657601429519638569),(1870,3837386660635610390535),(1876,463918595274121235),(1877,85770430324789),(1878,4058752127208774099017),(1879,1031444175731146949),(1881,123709958037705),(1882,1324083581899038729),(1885,105561639804953),(1894,977398225181523992),(1896,16712130662),(1897,1121515609998917656),(1899,126459139006569),(1906,53330676531260),(1907,69825498456124),(1909,21762140573662811898560516),(1912,16711614590),(1913,2140029502325107515398),(1914,217711691604046),(1918,1139536614907257008),(1919,454892702778335252),(1920,954848886466486293),(1922,85765463941141),(1923,67103352950413652806238343),(1924,572004986935435337),(1925,85772108226613),(1926,47833118089236),(1930,17047216301),(1932,117111478493317),(1933,69824827506713),(1934,963883583378350217),(1936,1108016365720846471),(1938,13745237663752),(1942,140204444393625),(1948,69823350833177),(1949,391853304118059033),(1952,468429893160902701),(1954,31131795439656287464644612),(1957,139105000063037),(1963,3837251556495415607321),(1966,1035941177416278183),(1967,69827377856572),(1968,572025878662881333),(1972,4058752127208505663561),(1973,382843355748802585),(1974,463922444504735795),(1977,454896551270432809),(1981,68723436593188),(1982,572024229798355023),(1983,3726625148993857298457),(1984,572025876515299353),(1985,572013783632502857),(1989,3837377684775725506565),(1992,103912372183065),(1995,3837283095438514528281),(1997,68726724976693),(1998,16980475965),(2000,1819524072808636460),(2004,554003234286264358),(2007,468430992672546863),(2008,240187571441019951737509085201),(2020,3579051199150140997636),(2023,53882177339442),(2031,563017030409134125),(2034,9335115454171709292638),(2047,139103590269085),(2051,139100905013276),(2052,722988418703555085364703068164),(2056,69825297096763),(2061,217707664891948),(2064,4501505510174121058354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a23fec4cd17fd 0xe8c5874a698d46 0xfb43678b76961f 0x32a47d787ca87db) (w 0x19345918777131e 0x8cc33047cb8e82 0x1a6c5c44b8b8d5a 0x42a3dac9450f6a)) (q (w 0x269c515410b80de 0x1cac3634a2b96aa 0x67e395819e8d8f 0x280c26486e102b5) (w 0xfea5c4c40f1962 0x343a1cbc6e1072e 0x19341ee84010f4e 0x1e9e11e83f687f7))) (q (q (w 0x2a1402386b90965 0x278426486270f3e 0x36377800d0012 0xa62023c6d908f1) (w 0x97c02482a9047a 0x1bbe161825088f3 0x1bea5c7c15b0991 0x294a27ec6df09fa)) (q (w 0xd6a5c8caf90276 0x1e9e1ae8ab70f4e 0xcd435a89c113a5 0xf4c0158d44866b) (w 0x3e408488c51a92 0x270613080ca8057 0x23f444b8aaf0cbd 0x2b1473d8e788cbf)))) (q (q (q (w 0xe4438a8b2d0cd2 0xe4635a89d319ba 0x2704183864b1901 0x10ac7b5464b8dba) (w 0x4444e981ab0732 0x1aa47ce8f7e8357 0x225c0d5833111fa 0xc4126433191ea)) (q (w 0x45635a81148063 0x23a46d38bb119c9 0xc4437e424d8b36 0x90c33843118d72) (w 0x188c0828dd89737 0x188c6964b9d8e56 0x127c1a18a10973f 0x117c0768cbb007a))) (q (q (w 0x2e6a01ec64d0d36 0x72a24fceaf0d6e 0x1b6461e81cb94f2 0x8e011809a8d6f) (w 0xc4a04fc221013d 0x87c21443138442 0x98c1484a11934e 0x2e6e4d38e4694f3)) (q (w 0x23dc47f89f911f9 0x2e8e10c82809743 0x13845df839907bd 0x8fc35c86710856) (w 0x19c647b82f51742 0x1e145d4c7530991 0x2ebe39586231a7e 0x154443e850b11a9))))) (q (q (q (q (w 0x1cac3118b331ade 0x2ece2908dd691ab 0xf8c37884dd0991 0x28445cd8d7b071a) (w 0x944d3821f108e 0x28921c6cb550b4e 0x239c44543e38432 0x26a378c921114a)) (q (w 0x11e4148409b84be 0x35ec4c084c888f3 0x1912445c5a7043e 0x2c044f149818c3e) (w 0x1b641e08b55187a 0x188c394874493c7 0x14b435f86f88e8b 0x11ee3a2847b0992))) (q (q (w 0x109c21283b70699 0x137c2b485630c76 0x322c29684890df2 0x8ec38b87550992) (w 0x1b641e08c6903ae 0x2ce444e448993c6 0x169c6cb45699152 0x15145958d128c77)) (q (w 0x2e6a37cc95d0e12 0x269c50882911436 0x1ae4681474596aa 0x21743234a1b847e) (w 0x168c40385331302 0x201e2cb86488c8f 0x2ebc13484190521 0x2a143d982c7001a)))) (q (q (q (w 0x372c68d83830c46 0x14cc5aa86fb0dc2 0x15d471c887c801b 0x19aa134c89711ee) (w 0x3a163c6c3047e 0x1b0e0428419811a 0x1ece47b800311f1 0x1c5c6ca8ccf0b05)) (q (w 0x1c5e39587850f0e 0x23f455785d507f5 0x17843ad88ff1332 0xfee5828c8511ea) (w 0x3f3a42ec209112d 0xfec47b45c38b86 0x11e420c829887f7 0x4bc3d18b2f060e))) (q (q (w 0x1e8e12189f516ea 0x2e321fdc3fb11f5 0x197c3a682ef1b3e 0xfd232fc72b1206) (w 0x37f463242a18542 0x13143a98551090e 0x20f21fac72b098e 0x299c0b6816b029a)) (q (w 0xfac80d87eb17a2 0x23a4421448783de 0x240c32f8c590b36 0x29ba262c72b0c46) (w 0x13141fd419f833e 0x16ec1c88a52898b 0x6447c84c507f6 0xe4c6d944c587f6)))))) (q (q (q (q (q (w 0x33b437084c90552 0x171c3cc840f13f6 0x2e8421582ca8727 0x93444b82f51ed6) (w 0x23d426283a907f6 0xb2e1fd862f1696 0x121a17aca131205 0xbd41fd448787ce)) (q (w 0x131e12683fa898b 0x10341f288d3090d 0x197e395862303de 0x132435f80a90599) (w 0x2df43c2823d0ea6 0x2a639586231a7e 0x15440ad83971b6d 0x1322166c72b0c46))) (q (q (w 0xe5e12184db1766 0x176c32688df0f75 0xe5c47e8aaf0bda 0x104417880a9059a) (w 0x2dec1cc81ef090e 0x197c1cf83ad0eb6 0x131416588ff112e 0x2c1447a84c707f6)) (q (w 0x2a647b83fb1692 0x1702165c2dd1de5 0x2d1c58387590c2e 0x1a6c0a781ef0c1e) (w 0x23ca1cbcea908be 0x6e44fb40a98152 0x444459817d10fe 0xc3c67a43fb8be2)))) (q (q (q (w 0x269c4238b3e890f 0x131647d80a916aa 0x131447a828d112d 0x121c21444c591f6) (w 0x121e1ae82190796 0x240a263c6c70725 0x188c54288970ce2 0x2a4262858b098e)) (q (w 0x2614011828e89b7 0x27c21087a70286 0xd7424383c9047a 0x8e0548b55004a) (w 0x2a1401184db11e9 0x23dc05484c50c46 0x50e1088a388047 0x75601181d511f1))) (q (q (w 0xc9473685450191 0x108c0f5860b0252 0x117c495872f116e 0x2272064c9190d36) (w 0x117c5aa80c912d6 0x246449789291256 0x2d2401180a903aa 0x213448140238046)) (q (w 0x23ec2f288b10bc6 0x2132054c72b0046 0x5440440c98e56 0x3bac5dc87e68253) (w 0x545e8814d1012 0x7560888b59005e 0x2a60118b9f0151 0x108e58788030a09))))) (q (q (q (q (w 0x200c3e882390695 0x4341be87f52036 0x103416985e70846 0xea4104837d14fe) (w 0x2a605488f68697 0x108e47d88bb11f1 0x2a60548b450152 0x121e68084cf0a99)) (q (w 0x386a054c0a911ed 0x131632684f908d2 0x2c4216dc2db14d5 0x165c11544db847a) (w 0xbd63be82f48457 0xa62282c21310b5 0x342c59d454d860e 0xc6618c85148aa3))) (q (q (w 0x86421383050d21 0x30c427c8fc8860b 0x7c45e8864d0232 0x2cfa213ced711fa) (w 0x145605488fb0aa2 0x14545a2800d1a3d 0x3647b80a90046 0x1bec5a985370449)) (q (w 0x9454689930dc2 0x112451d40238796 0x38dc13184751336 0x98e4cc865c8153) (w 0x103c0ad83090991 0x23ec48181f70e9a 0x2aa400686d90e52 0x3392211c42311e6)))) (q (q (q (w 0x2d3438a86b70a5e 0x2d1428ac3c10c46 0xa52211c00d0846 0x321214ac6d902b6) (w 0x108c00688fb1896 0x21f40388f248a5f 0x108c4f1852e8aa3 0x32c45c74423801a)) (q (w 0x244007452f881e 0x98414b40918112 0x18544814297860e 0x1b6458082948b17) (w 0x108c47b429596aa 0x18e12c80628847 0x32b230bc1e9172d 0x33c443e465d841e))) (q (q (w 0xaa232fc26b1162 0x2d8c1ac46718e42 0xcac0d241398272 0xf5412441a58652) (w 0x89c3db84248493 0xf2c124835907ee 0x22c42ba88ec8d23 0xca455346c791ea)) (q (w 0x1ede2f386008f33 0x23ec0fb8cb90825 0x3a0445847bb9206 0x189c2f284c911e6) (w 0x23e45e6840f107b 0x1eec47d89031612 0x31b447e47bb87ca 0x1eea421c8f511fe))))))) (q (q (q (q (q (q (w 0x23ca3ddc8fb0bc6 0x103c392484d8fd2 0x17b44014725979a 0x171c481485b8ec6) (w 0x6447c87bb07ca 0x10ac52748d38f76 0x2244362845d02fa 0x267445188a51136)) (q (w 0x18fc696859b17e2 0x216c66683af0806 0xf9c1f5901b1006 0x104a1d7c52d0996) (w 0xebc21146c594ea 0x1cfc38a8b7d11a6 0x1d4c26487870db2 0x34fc311872b0f0a))) (q (q (w 0x226a1d7c7bb07ca 0x166c5f888a507ba 0x406c3b0863f1a5a 0xebc29686c50806) (w 0x1e1c3a986d90992 0x108c39586230f0a 0x234c1f287bb1a7e 0xebe3dd801911f2)) (q (w 0x1b640eb81cb15f5 0x2e8c44841cb8a66 0x166c0f28bf11132 0x1ac431f864510ae) (w 0x14b426587630be2 0x2dfc27083de8d63 0x1c5447e88f3110a 0x2e8c2b443df8d7e)))) (q (q (q (w 0x89c1ef44e19132 0xdec15082d904f2 0x1cfc3b886b10732 0x34fc3c287530992) (w 0x1cac3118b7d1206 0x6447c83e50b8e 0x9e621187bb075e 0x22cc272824708a9)) (q (w 0x1bf418a82bf0a36 0x17c431f8d2d0b36 0x23fa123c6bf0a5a 0x195412342a19d0e) (w 0x1d4c264842304f2 0x2df44818d3f0f0a 0xf942e3872b0c46 0x1eec1d7801911f2))) (q (q (w 0x3a3c3b48b3c848f 0x1cac31185150f0a 0x246a13ccd3f0846 0x1a9c13c89470396) (w 0x2df20e5c4230d3a 0x23e413cc72b0c46 0x640e582470556 0x23ea123c3e50f76)) (q (w 0x2a12155c2471aea 0x103c41e88f306ea 0xaac15fc8fb1206 0x177c17442d98cae) (w 0x14bc48142e985c2 0xc16c88f886f7 0xb3414f84c885b3 0x10440f28281175e))))) (q (q (q (q (w 0x91c16c862307fe 0x91e16c862f1696 0x34b4126851b1711 0x131c1c98b4d1332) (w 0x240c126c6230e9a 0x188c14342818846 0x2e7c1fd8906850f 0x22c21c9c623059b)) (q (w 0xa1c27083931746 0xa04211824d0be2 0x2132126c623175e 0x91c479439382be) (w 0x10940f28268875f 0xc545d183c90626 0x108c1268393075e 0x23e43118baf04f2))) (q (q (w 0x9a616c8003048e 0x9e631182cd1131 0xfe418a83b7069d 0x1cc4143827907ee) (w 0xa042f882810846 0x1d446a84c884f3 0x2e7c5d188f51766 0x1df4143c3150c46)) (q (w 0xa041d783f70fd2 0x23e4134842304f2 0x91e16c82470006 0x2ea2134c5d10845) (w 0x31243ec81d70a06 0xa0647988fd18d2 0xa04166c2e911f9 0xaac13484230d46)))) (q (q (q (w 0x9a41234281848e 0x72c21186a3059a 0x72e14082470032 0x23d2123c75b1909) (w 0x240c4588df10192 0xffc2f288ff11fa 0x1dfc16d40c98846 0x1c94658852f0992)) (q (w 0x23ec0648903081e 0xffc13186530e56 0x195c15f40c98cae 0x32613487b30192) (w 0x1ecc06486d906f5 0x210a123c8fb048e 0x108c35186a70ce6 0x91c0648b0911f2))) (q (q (w 0xf0423d40c99552 0x2e7c47a42478db2 0x9a635c8d1a84c7 0x188c43e817d05e9) (w 0x32421181cb05fe 0x932140c0c91692 0xa1c363424d84f2 0x21341c988f3150a)) (q (w 0x188c211824d091a 0xa04064801911f2 0x6413188f8849b 0x2a12126c24d0192) (w 0xbc44798623048e 0x6414088f90396 0x9a454242478192 0x1a747478b3d1222)))))) (q (q (q (q (q (w 0x23e43118247049a 0xbc406480190502 0x32647b84230396 0x282a0e5c3e70c01) (w 0x179c5fe4247845e 0x7c42eb8ad90c16 0x7c403a8adb049b 0x125c549832684c7)) (q (w 0xe1c438426988b2 0x5340a4806b0f36 0x9e65ac816702da 0x23d416985e70395) (w 0xea4541837d081a 0x1dbc48181f70397 0xa044f488968503 0xa0647988fb0192))) (q (q (w 0x23ec10481cb1205 0x240a0e5c2810ede 0x1442c642878ede 0x90c14942ab9eba) (w 0x237c0ef8600857f 0xafa166c7f50bce 0x3abc1fa80810556 0xafe52a854b0e56)) (q (w 0x2ab43b184590f15 0x2e430084a50a12 0x1bdc35c82a9059e 0x2cbc15f86df0a4a) (w 0xb3447e82b10486 0x295421580b110fa 0x1eb42608abd05e2 0x179c30585d70fea)))) (q (q (q (w 0x23fc58288f51162 0x17ac064815f0e56 0x9a408d40b98412 0x5ac0b68171023e) (w 0x3242a5872b0aae 0xa0405c82868237 0x23ea08fc8fb0396 0x263c4a74281990e)) (q (w 0x78447942b192aa 0x113473241e19162 0x22c40fd81e0857f 0xb66533849c83c3) (w 0x23ca16dc37d0f6d 0x27f460d411f823e 0x1644697804113c2 0xbd614089028083))) (q (q (w 0x47c2c885830082 0x3243b7854b0e56 0x147c28583108627 0x155c3b883bd11fa) (w 0x3f40b343158192 0x16340b8814714ce 0x217c18a845904d2 0x179c41487fb1026)) (q (w 0x225c0f8860b0bae 0x152c39588ff11ea 0x1dbc39789030192 0x5c63958c0116aa) (w 0x1dbc0b88c871205 0x1b2c14082b082e3 0x306c22c804102b6 0x164409d88150b06))))) (q (q (q (q (w 0x2d5460088fb02e2 0x1dbc2a5872b0626 0xfac16d415b8192 0x5c60fb8ee507ce) (w 0x9a647a88f30752 0x305c14a876f1206 0x56e0ad88fb0192 0x16446b98abf0b05)) (q (w 0x47c158c54b0e56 0xa3a08fc0c902b6 0x1e0404086df0556 0x89409f8719001e) (w 0x27743d38b6f06a6 0xd741e4823d137a 0x1cac08f8b551802 0x56c15889e90a96))) (q (q (w 0x2704540411f8192 0x9d636c881104ea 0x3c07b857f0ac9 0x9041418e0b0902) (w 0xaa41948b2f06aa 0x10341cc84a5059e 0x152c395827507ca 0x1c6440840f78f5a)) (q (w 0x8f456183d506b2 0x179c3d684c101ee 0x17ac458860b0bae 0x240c47a88f310ba) (w 0x56c4f4876f052a 0x23ec064811f182e 0x3dc0e5812681ef 0x56e09d8ed6823f)))) (q (q (q (w 0x47e06480f7023e 0x17ac0f98b1b159d 0x1bd45b086df0a76 0x16ec35c823f0622) (w 0x3243da876f1722 0x1cac60082a316aa 0x3dc064811f02b6 0xf2450f8b0c823f)) (q (w 0x2e40938c0106ba 0x27a42dd81550486 0x2e44395811f0562 0x32407b87b50ede) (w 0x3c1228bac8173 0x1654510858702ae 0x32460b854b0e56 0x23d4350834a823f))) (q (q (w 0x32405c8c1701ee 0x2e4143811f112e 0x2e414a88f301ee 0x984338411f91f6) (w 0x2eb417086511126 0x3dc05c8c17023e 0x2e6064854b0e56 0x3de14e80e11f35)) (q (w 0x1e043aa8b2d09f9 0x163c28a8b9d0dbe 0x152c39580b901d2 0x4d42b240b98192) (w 0x161c6b98157001e 0x3242a5872b0b2a 0x98c05c411f912e 0x47e143811f11ea)))))))) (q (q (q (q (q (q (q (w 0x160c020876f05e9 0x152c395811f0b22 0x674459411f8192 0x47c47d4127917a) (w 0x225c2ca89a8823f 0xa1c08f80c90a96 0x72e3e1881882b7 0x93400087730235)) (q (w 0x2e4353807503e2 0x23d4143811f02b6 0x10441f584a48237 0x130441281c30826) (w 0x179c2eb87f50c16 0x324158811a82b7 0x23ca08dc8fb023e 0x1a941da83a90836))) (q (q (w 0x3c09a89d711fa 0x152c08288970952 0x32408d875b0b1e 0x34e208fc0b9050e) (w 0x1d40b584d103ca 0x51c2c780b9023e 0x46c1388459101a 0x346205cc0c90e56)) (q (w 0x152c08280b9145a 0x23d4064811b0b1e 0x2e6064811b01d2 0x18a431381a90991) (w 0x4c432e41058172 0x47e7578c708237 0x2e4311826911f5 0x321a09ac105091a)))) (q (q (q (w 0x188c47d88970e5e 0x1640d041a98172 0x7c42fb860b0bae 0xc6c43e81a90502) (w 0x132c31185fb11f6 0x2e431486270992 0x4d45aa8105091a 0x68657a80b8826b)) (q (w 0xfac1f3837d0c01 0x2a7a0d4c3a91dca 0x22ca0aac1550e6a 0x6a60d481f38bd6) (w 0x5ac07e814d02c1 0x104a0b0c1f102da 0x229416688df094a 0x31c418e84df198a))) (q (q (w 0x1eb443a84c10a16 0x389430585d70c72 0x228c0fb85eb1122 0x132c2fd889902aa) (w 0x127c4f48105091a 0x18a431384c9026a 0xa820aac0c90172 0x1fac66282d105ae)) (q (w 0xc7452a81df09be 0x23f44588abd104a 0x127c26587f510fa 0x32431486270992) (w 0x18e428585d70bd6 0x23cc05c85fb03e2 0x4142fd8cd50c16 0x5540f880b9026a))))) (q (q (q (q (w 0x132424f8bac82ab 0x32405c86290c4e 0x23ec09a848d02aa 0x2f220aac0b90c46) (w 0x79431c85130bd6 0x2e408285fb151a 0x4d609a815506ba 0xf2c65641558342)) (q (w 0x68643a88910f5a 0x47c1cc8555121d 0x6a443f81310236 0x18e428984cb02b6) (w 0x13240aa86a70bf6 0x165405c86290c4e 0x70c209411b8192 0x46c44c41a98752))) (q (q (w 0x209442983b90352 0x189c26484cb0ff2 0x175c31c850d0c52 0x41405c85fb02aa) (w 0x16546c588b08237 0x6a62f580c90a96 0x2745b982bf10c5 0x29406980450176)) (q (w 0xc7c2fb8215008b 0x46c0d4889110ea 0x18e42f5850b0a26 0x13242fd872b0192) (w 0x123405c86290c4e 0x28a04ec10502aa 0x6fc4bc82a318ee 0x22cc29880a50262)))) (q (q (q (w 0x38940f581f710fe 0x28e2fd81e50992 0x28e051841f1131 0x152c2ca8d8b0619) (w 0x1142fb40a58192 0x21d44488531063e 0x28c0528e2503d6 0x17ec395809d03ca)) (q (w 0x32c40aa848d0c46 0x2e431486270992 0x56c44c40458192 0x21d410a8a58813b) (w 0x1eb41e58e25023e 0x152c04e85eb1122 0x27a40aa848d0bf6 0x132465880451206))) (q (q (w 0x32405c86290c4e 0x7ac0d08898813b 0x2740f2841f03ea 0x188c064804513d2) (w 0x2e431486270992 0x1e941268104808b 0x18f204ec155008a 0x196404e80f9023e)) (q (w 0x3242b6804503e2 0x55405c86270c52 0x11605c862311f6 0x28fa04ecd891135) (w 0x24942ca80a38132 0x11447a40a5813a 0x13242ca80a30177 0x32405c86290c4e)))))) (q (q (q (q (q (w 0x12bc020828081a7 0x226c2c884410a52 0x32465880a501a6 0x18a431384c90c46) (w 0x247a020c0450172 0x29609889b3033a 0x294069c5eb1169 0x2e431486270992)) (q (w 0x2960648595008a 0x46e59e873510dd 0x41402280a5120d 0xe042f58126814b) (w 0x13242ca80a509e6 0x32405c86290c4e 0x11404e40a5820a 0x2e431486270992))) (q (q (w 0x27602080a50192 0x1142a58d8b01a5 0x23f2052c0c90b2a 0xe0427983b50aaa) (w 0x32c40208105014a 0x18a431384c90b2a 0x3a3a052c0c90172 0x29408d83811892)) (q (w 0x18a431384c90192 0x225c04e80410172 0x27a46c3889a8083 0x1324064854b0082) (w 0x11405c86290c4e 0x3e4519816c8083 0x17ec31c850b0ad6 0x132422085910082)))) (q (q (q (w 0x32405c86290c4e 0x23ec02081f10176 0x24d2020c0b90c46 0x12642a0404580fa) (w 0x241203ec6390a1a 0x296306809d8082 0x1ebc7d08bfb0821 0x118c3f940b9904a)) (q (w 0xcec381870709ea 0x104c70e855b055a 0x130405c83a516b2 0x18e4286882510ca) (w 0x10a205cc5e10baa 0x2845138183037a 0x28ac44680931546 0x23cc4d38b550422))) (q (q (w 0x29ca05dc6390a16 0x1aa445183e50862 0xf4c6a289d314ee 0x2ec44c88751152) (w 0x144c28684bf0172 0x2ee04e80a50c72 0x289c18c81bd0305 0x28ac499896307ca)) (q (w 0x2842808909134e 0x24c107831d01ae 0x18e428585131106 0x27405d889d0c1a) (w 0x1f6306807c8143 0x23da05dc3d314ed 0x28647a80a1051a 0xc74069c21b05d9))))) (q (q (q (q (w 0x22cc4e188c30126 0x143425f889110ee 0x179405c850b0a26 0x28404e80a50c72) (w 0x178403e8044814b 0x3c040b6806b00c2 0x1160508041014a 0x22da03ec0411805)) (q (w 0x29602089350b96 0x29448489a701a5 0x144c4418093063a 0x24cc03e86390a16) (w 0x1fba03ec8b70bd6 0x3c044b3816d00d6 0x11445b807d113a 0x11605081730142))) (q (q (w 0x28ac59d407d83ee 0x7c444b807d11e6 0x116022830d008a 0x1ec203ec5010139) (w 0x194435a82c71382 0x2c14481872d0143 0x1160228a99175a 0x29647983351205)) (q (w 0x11647b80451599 0x23fc47e8aaf1631 0x34e1b08bd88173 0x23cc48183d313a5) (w 0x2e628080b90bc6 0x240c0528e9711f9 0x11428080b90bc6 0x1bfc12e40a5813a)))) (q (q (q (w 0x2e67be86cd08ba 0x35e591811313a9 0x29659f80a511e9 0x41619e8a09067d) (w 0x38440b843f0c11 0x3dec7b98859045a 0xc847cd83a30772 0x175c2f38741053a)) (q (w 0x103c0cf897e81c3 0x27ec06389d48237 0xe6c6128399074a 0x3b9c65182cf0732) (w 0xffc08d8904823f 0x1b8c0cc84c88237 0x49e37e86f50e2a 0x17542f0811f0235))) (q (q (w 0x46c53d88f68237 0x172c4ac411b9202 0x47e08d88c10e92 0x47c53d811b167d) (w 0x46c53d8b3a8237 0x1ad446e411b9202 0x23c40bf411f8ca2 0x2b14018866882ab)) (q (w 0x3292018ccdd0e2a 0x1ad401841738b42 0x27b40dd84948063 0x35e447d41839a32) (w 0xc408089428333 0x46e08d8198833f 0x250c3b387150665 0x24740cf81010d7a))))))) (q (q (q (q (q (q (w 0x46c4804199994e 0x2f8c07781e28237 0x13241e0881a833f 0x369c5d885330a5a) (w 0x6a661c873c8343 0x132427f85070df5 0x272c1858e811562 0x6f62f285cc8377)) (q (w 0x22dc084869f0f7d 0x6f47698a17125a 0x16742c980310376 0xdd42b6811b12c2) (w 0x22840cc892a8377 0x46c47987c10376 0x66665285930e4e 0x66447d85931675))) (q (q (w 0x1ad40934199994a 0x40444b412799ba 0x1f041ba803111fa 0x15b44b088f311ee) (w 0x66452087270236 0xc60cc8a41156a 0x5120ccc3b3163d 0x24020ddc45d08c6)) (q (w 0x1d3c09340318062 0x187431084ac824f 0x6fe2198894837b 0xc64808d790061) (w 0x24040e1c16f11e5 0x9f2018c11b0062 0x6f40cf411b9822 0x306c4b741df8b1e)))) (q (q (q (w 0x78e2cb80ef1cf6 0x1b0a0f5c31d0445 0x4843614125824a 0x50a0fac18b030e) (w 0x7d40ab8a270d86 0x8562cd847c83eb 0x8fe12b897504f9 0x976148880b0531)) (q (w 0x40647b810111f9 0x23ca134cf611205 0x9d6246827185ca 0xb2426085c502cd) (w 0x82469342819bb6 0xa1e60483e28507 0x287214ec61912c9 0x18140b682a194ce))) (q (q (w 0x1b9c0a581090412 0x34440358ada8297 0x3df42f384c10502 0x1d8a155c2090e82) (w 0x20e2156c7410eca 0x1e6c4d842b1874e 0x13aa15fc3a900ca 0x105458942c78b56)) (q (w 0x1a7c59242cd87ee 0x35ec5c68e7e85a3 0x2e1216bc21d0b4e 0x5bc44b42db8e46) (w 0xb860c9889682df 0x2c82176cc390609 0xbb41fb83f9061e 0xc447c42ed9872))))) (q (q (q (q (w 0xc160a0816685eb 0x1c346a488b103fa 0x240c47d88f30f82 0x3522185c9010062) (w 0x23cc45887c10e1a 0x240418581091206 0xc1601883048617 0x23dc2558c3911e5)) (q (w 0x512185c9010616 0xb240b385d70bce 0x23ec0a781f11bb6 0xc2c480827105ea) (w 0x6a42d288f6828b 0x5160a288f31202 0x22c2164cc4305e9 0xb241e3890505da))) (q (q (w 0xb940d4848d0b72 0x155c480815f0062 0x5160a288f305ea 0xc120d4cb6b1205) (w 0xb260a288fb0412 0x3372176c6971649 0x96c17688fd024e 0xc1c16488db0fb6)) (q (w 0x52c4588ca3059e 0x82400b88ff1bb6 0x23ec3028901028a 0x944149412785ea) (w 0x3c151830704be 0x34bc5af868f0122 0x544158414b8276 0x52c45881090506)))) (q (q (q (w 0x4ec1dd88fd0e1a 0xbd409388f50b52 0x24040a288fb0412 0x52e39182ee824f) (w 0x117c0a585fb0c1d 0x49c48282db11ea 0x5c47f88f71206 0xafa093c2f51202)) (q (w 0x3e443e816d0f92 0x3c2b28033009e 0x34bc5af87110122 0x23d42d4813b0776) (w 0x17ac2eb88b10556 0x82400b88ff05ea 0xa02027c1451202 0x23d42eb85e70282))) (q (q (w 0x13c48287230776 0x23ec47b8209024e 0x240417a81450062 0x5147c8876a809f) (w 0x32d44828e0d0e1a 0x24140d489010b4a 0x13c47b85a5196a 0x20dc0a2890105ea)) (q (w 0x13e0a281ef05ea 0x13a093c15d1201 0x9c40a2c2f51516 0x50456c414b9202) (w 0x21f20aec04f0062 0x7942d281ed038e 0x71c62188f6838f 0x240417a88fb02ba)))))) (q (q (q (q (q (w 0x2ca4486415d8296 0x574172890706e2 0x13c0af89010296 0x52c79d82f48297) (w 0x334c47b415d809e 0x240417a88bb11ea 0x57c1ff837102ba 0x57443c804f0296)) (q (w 0x13c0a583ff06e2 0x5aa0a5c90102be 0x23ec0aec1c70282 0x94458b88f684a3) (w 0x24040188145024e 0x49e027807505ea 0xb941b8814b1de1 0x57c0278901024e))) (q (q (w 0x49e29884c8809f 0x1a020a2c2fd10e5 0x16b41b7414b85ba 0x13c44b4251912e) (w 0x70e48081c30503 0x22c41cc8d931b15 0x24042d685cb1dce 0x70c47b828104d2)) (q (w 0xa0e318852a84d3 0xa02134c2691209 0x23dc13489011e5a 0x6360c6889684d3) (w 0x169448186930e65 0xa4e47d848d1202 0x23e4149816f1055 0xc402782691202)))) (q (q (q (w 0x9a447d85a5196a 0x2dac417416f9202 0xeec38881791206 0x9c444b88f51652) (w 0x23ec47c85a502de 0x2404018804f04d2 0x23e445d804f91ee 0x2dac0e1416f8062)) (q (w 0xc447c804f1612 0xa042d98cb5120a 0xc60b788fb1202 0x12e257804b0915) (w 0x23fa027c1091451 0x1164683416f8e5a 0x10ac0b48ae5028e 0x163c68c834701f2))) (q (q (w 0x1f9a0bcc72d00ea 0x2c3c0b681671192 0xfc40e4838a8387 0x1d041d1832117de) (w 0x19f4021867e8393 0x3b638280ec8087 0x2d0a134c3510709 0x21f2076cd7101da)) (q (w 0x23f2138c8b115d2 0xcf2140c8ff1a06 0x78447942938166 0x58e0b1826883c3) (w 0x5a40e6c1cd1429 0x25d413c426982da 0x27541978b7684f3 0x3e0c03d82b51646))))) (q (q (q (q (w 0x2c3c22f869b08ca 0x4242fa42a38062 0x11947c1807b0546 0xaae018845f0d36) (w 0x5b2158c7010eed 0x1ef215fc071040e 0x21f43a1831d119e 0xb2215fc2bf0593)) (q (w 0x3e4638842b0162 0x240c47f8045057e 0xc424688fb11f2 0x9c445781e08163) (w 0x23da0f0c58f0306 0x240c0f0c1e10662 0x2c624680b111f2 0x2c4164c09d11f1))) (q (q (w 0x10449d40b18062 0xafc47d42db92ae 0x2eb480389d2857f 0x123401882bf0212) (w 0x28445842bf91fe 0x123415f8417175a 0x2c447f872d0062 0x2cb2050c8f91206)) (q (w 0x38443b386fd0ea2 0xd1c6f381df197a 0x240c15fc48d11f2 0x12341c88bac85db) (w 0x28417689030062 0x140c3ec40a18162 0x1d3449c8b4d14da 0x24fa176c9050082)))) (q (q (q (w 0xbb44a4895b026a 0x4d601886a1091a 0xbb64ad8041127d 0xafc02083911755) (w 0xb6c09a82ed11f2 0x2c4050848d0062 0x2c60db89028143 0x552050c0310142)) (q (w 0x11645ab41358412 0x10ac13d8ae504a6 0x1ad428b8d05044e 0x13ba0aac0750d4e) (w 0x3524210873f07ca 0x4d445888f3200e 0x8bc1c489df05e2 0x13c03a88fd15ba))) (q (q (w 0xc439883b711f6 0xc405081550142 0x402027c8f911fe 0x23e4018817902aa) (w 0x240c05088ff009e 0x13e47c8031013a 0x13a04ec687135d 0x290a027c0310162)) (q (w 0x258c2eb82e305be 0x18343de85e71952 0x2c67208c228143 0x4061d986ad1ebd) (w 0x4d602780a111f5 0x23da0bcc50b1a95 0x88413840a5814a 0x236414341b78432))))))))) (q (q (q (q (q (q (q (q (w 0x14e42a842718df6 0x4442f888b104e2 0x2d540db89ed11ee 0xa1c5c388f2850f) (w 0x4d402788f911fe 0x4444f688f6850f 0x9a447981b7836e 0x1d409a804f11f2)) (q (w 0x4d60278f81050e 0x4d40a786190139 0x245c020890a813b 0xa1e1648030826b) (w 0x1d2c0b542bf813a 0x53c4b5860703e2 0x116c2658d1285b7 0x17ec31285770992))) (q (q (w 0x23fc1e089e30da6 0x1a1c48282db11f6 0xafc04e8b47029e 0x3f41f58c3685bf) (w 0x184206841306fa 0x7bc78686871566 0xb7c1d4814f1ae2 0x33ca16fc2bf009e)) (q (w 0x13242b7860f0996 0x2ccc0be829f0bf6 0x255c4a288bf0de2 0x5f60a78b47091a) (w 0x27fc24483cf16b5 0xedc4798f0b10fa 0x23ec01880c90e62 0x5ac0f2817d120a)))) (q (q (q (w 0x53c16d88e70d0e 0x1d404e804f09b2 0xb7c79d82bf05be 0xa84458404f857e) (w 0x7c40b3816d0292 0x2ea04ecf050c1a 0x1cfc43e877907ca 0x183466a809d1a92)) (q (w 0x27647d88f31206 0x13c34d848d03c1 0x27447c89030062 0x35a04ec0310592) (w 0x3df430685d70bce 0xad458780bb8e82 0x5f604e804f0293 0x3e6c2eb80b101ed))) (q (q (w 0xb62058c3211ef6 0x175c0dd882906d6 0x4340888f7d0202 0x1a6c3a085e701fa) (w 0x3df405880bb0062 0x1d042f380fd0222 0x13c04e817d0163 0x1b3c1f98b768177)) (q (w 0x2ee05d88fa8203 0x27b411c89f911ed 0x70c53381e513be 0x1f9c3e8826900d6) (w 0x6dc15a8b0f0202 0x27402780bb11f2 0x13242df87ca8177 0x8e405b864d1976))))) (q (q (q (q (w 0x277c6e180d5001e 0xc7429c8a5f01b2 0x6e43e88a671166 0x16403581e503ce) (w 0x40413481c30fce 0x2c3c15a8149121a 0x243205bc0310d36 0x44405889091a32)) (q (w 0x2ec48580b701f2 0x27b204ec09d009e 0x27414340b18432 0x7bc13c8f38813b) (w 0x13c04e80310d36 0x118c27c8384816f 0x1f9c40b879b14ce 0x1e6c23183848177))) (q (q (w 0x2ec3f540d5902e 0xfcc20840bb8d36 0xc434d80bb12ea 0x4440f78d990736) (w 0x366206cc0fd021a 0x2dc06c8149874a 0x276143804f013a 0x23da05bc6eb1291)) (q (w 0xe1206cc03113e6 0x1f542bc881700c2 0xfc16540618f9e 0x1c2475686811686) (w 0x1a6c11c833f0e0e 0x3620bec03108be 0x366018869b0006 0x1c1c75682cb0d01)))) (q (q (q (w 0x7c1a0833f0766 0x1a6c000806b093a 0x7e0188b0f08be 0x1ae1d980ad0525) (w 0xf400f806102fa 0x1a6c001845f161e 0x2e0c06c80311d52 0x13dc0a585c0803f)) (q (w 0x2d0c58387050a8a 0x3aa422f869b166e 0x236c25840618062 0x434030815102c6) (w 0xc22f8b83003e 0x13c04e80310d36 0x2764668bd8803f 0x2b611488cd1ead))) (q (q (w 0x3665ec81cf2021 0x21cc0b4865911da 0x1d411f80ad08c6 0x19640f780310d36) (w 0xcf43838c268297 0x6bc32c415190e6 0x1d40b480ad02a2 0x196406c80310d36)) (q (w 0x5a4056823f02a2 0x366018869b00ea 0x20d442284bb0a31 0x36420b8ae3070e) (w 0x52c2688ae5099a 0x2b411f8151020e 0xc434d807502d2 0xc4164807504d2)))))) (q (q (q (q (q (w 0x2ea056c01f009e 0x1a6c03a823f0f42 0x27c408d40d98062 0x1dd4241870a820f) (w 0xc0c13e867b0cf2 0x118c46d80070fe2 0x41c3a383210222 0x1d408680fd047e)) (q (w 0x18a08dc0310d36 0x20642bc87f70606 0x40447b98385101e 0xc8408d84d10c6a) (w 0x44406c8207020e 0x1d411f80fd021a 0x4082031c0310d36 0xfc45f78c550906))) (q (q (w 0x1d1c1908463000e 0x2fbc2e28ad0800f 0x134457284cd029a 0x4440b580bb000e) (w 0x1d411f80fd021a 0x352003c0310d36 0x1a6c4f887eb15ba 0x43408880750062)) (q (w 0x1ff457240bb81fa 0x46c309861b09a2 0x18c00381ed17de 0x1a6c03a823f0176) (w 0x74c64440078062 0xe1433d87770eea 0x171419d88190e06 0x3a7413d8c2d055e)))) (q (q (q (w 0x1c11485891eae 0x1a6c03a810d0222 0xe6c6cc40078062 0x8a417c8f5680c7) (w 0x8fc00380630176 0x1e03a80310d36 0x24d409a802b05d9 0x44401888f90082)) (q (w 0x2c44a582630057 0x4d402088c5126a 0x424088848d11f2 0x9f2031c031000e) (w 0x1a6c05d89f105e6 0x3f408680750062 0x2c41cd843a8163 0xcea031c10d00c6))) (q (q (w 0xbe4157802b0166 0x18c11485891eae 0x1a6c24680ad000e 0x7c03a8031009e) (w 0x138c53a80b6800f 0x3e0c30284c10556 0x1be42fd850b0006 0x13441a18337099a)) (q (w 0xae018845f0d36 0x1c015814f00c1 0x1e44b804f003e 0x200c66386a10051) (w 0x18cc0c7401f8e82 0x3df42eb87af13aa 0x19345c540298e82 0x3e840d982ac8057))))) (q (q (q (q (w 0xfb415188250052 0x117c232807b1f06 0xea4018869b0006 0x2cdc03d82828053) (w 0xc434d800308be 0x1861418f6c809f 0x1a6c001845f067a 0x59452e40638062)) (q (w 0x6b415640ad8e82 0xc2328f830546 0x2c61d480310d36 0x2ce01886a701c1) (w 0x2aac12581cd0aed 0x181472680b31196 0xc435380030ae2 0x29b4174823a816f))) (q (q (w 0x15c405987ea8177 0x2ce01886a70006 0x3dc039823f13a9 0xc4353807b0db6) (w 0x8bc7bd87ca81ab 0x1ec41280b301aa 0x1a9c0018f8308ca 0x1d5a059c45f0062)) (q (w 0xc4001851f10d6 0x3563f6881908be 0x36601886a70bce 0xa0c00d82591649) (w 0x2c3c7bd85e70bd6 0x117c01886a70006 0x2b403986da81c3 0x1ec059802b06e6)))) (q (q (q (w 0x1a9c0018f8308ca 0xf42015c45f0062 0x23e445886bb0432 0x1ce47a890311f6) (w 0xcf2059c60d0225 0x5b207bc3210742 0x23d2083c167006a 0x3e42a44109979e)) (q (w 0x4240a381f102ce 0x23dc47f800711f2 0x5b409487e68213 0x4440f887a102ce) (w 0x1b4400a8fc88237 0x2f44059816d020e 0x424088811b03e2 0x9c5aa88308213))) (q (q (w 0x165c074853311e6 0x23fc47a847511f6 0xb24003810911f2 0x3e42ac41098062) (w 0x59c0ea816c8237 0x60c48c811103de 0x4a6492891d116a 0x3ce417881e311f5)) (q (w 0x23e420b81291206 0xa1c08480070a02 0x46e08d81668213 0x1dec05987030209) (w 0x34ec30686cb0eea 0x46a082d0070322 0x39ea08dcbcf028e 0x10140c189ed03d6))))))) (q (q (q (q (q (q (w 0x15b42c541298a96 0x4260188109026b 0x23ea0a5c00711e9 0x51c074816703e2) (w 0x3e42b24151979e 0x152c2c8815102c7 0x10ac6d888fc82a3 0x89c11988f7177e)) (q (w 0x4140b2c3b10682 0x2d4458410591fe 0x59408288fb11e6 0x44447b40b591fe) (w 0x52c0a88149016a 0x15b4164810911fe 0xc42c589030062 0xfe01f8276816b))) (q (q (w 0x305427680b30fcd 0x7c43d087bd17e2 0x4445fb85e10baa 0x1922059c00711ee) (w 0x12f429986bb083a 0x44447988fb0b2e 0x2ce0a880b311ee 0x3a447d82090235)) (q (w 0x2d428080b2820b 0x76a084c8ff0296 0x24ac441811b8b2e 0x7bc3424149916e) (w 0x209c4bb814902cb 0x5fa0bec105082e 0xbfc360816b007e 0x3f40a4806f040a)))) (q (q (q (w 0x105c084817d0222 0x23fc0a580b3020a 0xbac0a4403f816a 0xb22059c3ef134a) (w 0xfe2b68031007e 0xd0415b8c7d11f9 0x54447b8111023e 0x23fc0a582290062)) (q (w 0xfe481803f016a 0x2d60178de302c9 0xfe018803f0b15 0x176437285e91051) (w 0x1a540fe8c31046a 0xc409d88fd0c9a 0x278462f87bc820b 0x22c45af8d2f0122))) (q (q (w 0xfc47a8591020a 0x41601882c9000e 0x19cc8038cf9084d 0x3d2c19e41098062) (w 0x47e46e87150222 0x295c3b683990fc9 0x3df42ae84d30baa 0x1c5408f87030e12)) (q (w 0x44447e86b511ba 0x1f8440e84c48293 0x30c42f08e910ff6 0xc40a4864d0baa) (w 0x23741cc84a68297 0x5d447786b5067a 0x5401a814b0d2a 0x4240f882c102da))))) (q (q (q (q (w 0x19cc47b81110bca 0xfc082800711ea 0x23e401882c90062 0x42600288f6820b) (w 0x41601881051612 0x3bfc4ba83211821 0x307c4c68f4117ee 0x277c61684d50cde)) (q (w 0x8bc530864d1d3a 0x1a7447a813b11fa 0x1c01f81050aae 0xc400282c90062) (w 0x10dc19080668297 0x298477f88490682 0x4442f28149045e 0x52c018869d11ee))) (q (q (w 0xb24003803f020a 0xc42c580310ada 0xc42b682c90a02 0x246c584891880cf) (w 0x5262c58030820b 0x5220a5c0c900a5 0x114c47a406780ce 0x23bc0108aca8293)) (q (w 0xfcc12d40218222 0x1b3430d8b5d0ef6 0x1f7c40e8021098a 0x2f443cd87910faa) (w 0x4440b68107002a 0x23dc2b681e70062 0x6ac47e41518292 0x5f6018869502eb)))) (q (q (q (w 0x15e440b80e514f9 0x44401087cf0faa 0x13c408982b28043 0x3143a38b231606) (w 0x40c38582330b86 0x3944ef833d0aba 0x31632681110646 0x210440e84bb0989)) (q (w 0x1e6c3c987910fbe 0x41c00a8021018a 0xc4088816702da 0xe454b8b64818b) (w 0x221a081c0310222 0x2cb40f186fb0a6e 0x34c1b686cb06f2 0x193447a8dff1e82))) (q (q (w 0x1b3c1f982b081a7 0x5d408c810301a6 0x5f40a880c503da 0x52447b81110ada) (w 0x23e400c8108818b 0xc406280d3926e 0x295c3e68682818b 0x15742ee85ef1646)) (q (w 0x1b3c33f40e581ca 0x2bc3cd87050fd6 0x41c3d2826f01ca 0x3dc0cb8d2702da) (w 0x79c018869d0222 0x314069814911ee 0x23ac53440af8062 0x3bfc4ef86651e8a)))))) (q (q (q (q (q (w 0x2bc117864d1f16 0x23dc088819701ee 0x31434e80d30292 0xc8404e40af8062) (w 0x2cac3f2823f04fe 0x44434e8069045a 0x205c21e409d8062 0x3965ec87eb1ed6)) (q (w 0x1a7474e88ef1595 0xe3a07bc0310222 0x1a74367825707e6 0x23f435a811e820f) (w 0x3dc11480e50642 0x23dc057809d020e 0x31401880d30292 0xd04190836c813b))) (q (q (w 0x2bc04e822f1dfe 0x34c0a488f70222 0xc4062869d020e 0xc4069856d0592) (w 0x1941808f38813b 0x1b34234406582da 0x192057c0431c36 0x25dc3f187f103de)) (q (w 0x309c41d868080cb 0x1c1c191879b0072 0x1e5c3e7806512be 0x3ce2032c9770fd6) (w 0x2ba032c065119a 0x1f8c3ed87eb1042 0x316032809c815f 0x39648e819b1285)))) (q (q (q (w 0x39468c898b1259 0x31604e80c501f2 0xe40b4803716c9 0x25dc29a80af18de) (w 0x1934018809d0ada 0x10045f08660806f 0x19341c38339102e 0x31401b810d1b32)) (q (w 0x1c01f8067013a 0xe64ba8f38806f 0x40c057c535015d 0xbe01780650c9a) (w 0x15b401c80370222 0xfc0038067013a 0x19344bb80ae806f 0x11143c680c280cb))) (q (q (w 0x15944e287db103a 0x24e403280f911b6 0x244007803315fa 0x22e42d18b5f02a6) (w 0x24dc48d8b991252 0x274718809d0062 0xba032c09d0072 0x19400c81110072)) (q (w 0x2740188037126e 0xbe003803f00ce 0xde07481df0251 0x1c03384170139) (w 0x1ed44954039807e 0xde2c7803680cb 0x78c057c3071ffd 0xdc48c88b7125a))))) (q (q (q (q (w 0xffc33980650072 0x1a540038067013a 0xde01f8031005e 0x5b400a80350041) (w 0x7bc010c11102ce 0x1c033809d006e 0xfc018802f0d2a 0x21440578efc806f)) (q (w 0x23e40028177020a 0x1a5401b893700ee 0x19c04e8031005e 0x2ca017c007007e) (w 0x27447d88f501d2 0xdc08880b4806f 0x2c2c48d4037813a 0xdc71888f88073))) (q (q (w 0xfc033802f013a 0x3a449a402f800e 0xde02089271296 0x14cc31f8cb11719) (w 0xe400285a31282 0xc401b814b126e 0x219c25d86d6806f 0x1fac3f68043108a)) (q (w 0x2d6434a864d11be 0x25dc20b81ef0042 0x27401b81110062 0x252c08d888e8043) (w 0x14c4628827124e 0x44420b80210192 0x27401780370aae 0xc401f800700ce)))) (q (q (q (w 0x95c7d487748043 0x84481402f8d9e 0xc416480a10043 0xe60648934806f) (w 0xdc010800701cd 0xad402d85c4806f 0x35c0b084c1182a 0x1ef43d085d70bce)) (q (w 0xdc3a08f7d0c1a 0xc416480070042 0xfe2f38610806f 0x10e30183430c71) (w 0xda009c97b0025 0xde003802101ce 0x14e26986ab187d 0x23da02dcb550df5))) (q (q (w 0x22c2032c8f901d2 0x23fc03285f104e2 0x23ec29988f316aa 0xdc010800711ea) (w 0x1de10c880680cf 0x8e204ec5331162 0x10ac22c8ac716ca 0x5475a8b27096e)) (q (w 0xc4088853300b2 0x1f9c3e887dd04d2 0x23e40808597161e 0x23d4032811100d6) (w 0x84003806711f6 0x11d44184015806e 0xc400a82c880cf 0x1e6c23384f4802b)))))))) (q (q (q (q (q (q (w 0x1fb43f5824b10ce 0x2be72c88b08143 0x15b447d8b4b11e6 0x5426c803111ea) (w 0x10b200ac037000e 0xea40f787f506fa 0x8400a80fd021a 0x5201bc0151e1a)) (q (w 0xdc14380211f02 0xde2f88064802b 0x1a7435185811221 0x92c36686828167) (w 0x2444080826f1002 0x9a402c806918f2 0x2c3c03585970166 0x1a629980310222))) (q (q (w 0x14cc0348e571161 0xdc47c80650b2e 0x23d401080151f02 0x1bc0b04037800e) (w 0x179c2eb860d182a 0x1c47d87bd05c6 0xde0108037002a 0x282034c3a90289)) (q (w 0xfc41f9860f0bf2 0x1864009897b0a8e 0x1d040a78f1b1682 0x4e01b80150042) (w 0x2b5c4594037850e 0x53c1eb80af10fe 0x168c117819d1312 0x1ae01880190072)))) (q (q (q (w 0x4ec45e8ad71111 0xe40a784d907ae 0x1ae03580310032 0x2861af84d7048d) (w 0x4c01b806b11e9 0x4e0038021002a 0xea401886a30141 0x8bc6268246802b)) (q (w 0x23ea035c0310d46 0x8400380a181ce 0x1e44b80370026 0x25c11584431571) (w 0x27ec26440138b2e 0x8607783db03ba 0x2445938b7910d1 0x27f411140378b46))) (q (q (w 0x32ac2648647063a 0xe0c57d85a3006e 0x6c201bc13b0782 0x25e58480030a7e) (w 0x104c3fa85e705ed 0x7dc68080430bae 0xb9c37640438752 0x23e454388fa815f)) (q (w 0xc45d680070132 0x2a447c40b391fe 0x273c50840b5800e 0x269c5aa81a31736) (w 0x1adc5a640c3800e 0x3c4d982ba818b 0x152c1548a211462 0xae42cd82451436))))) (q (q (q (q (w 0x39639686511382 0xc40208ba715cd 0x2e6c4dc8a1081ef 0xb2407b88f316aa) (w 0x27040188041000e 0x2cc47d872d0ca2 0xe4448140fd91f2 0x23ec072c00701ca)) (q (w 0x2cc05a88f901fa 0x1bbc3a240b391fe 0x2d65aa8b811422 0x346207ec099150d) (w 0x166c2a58a211462 0x844584101800e 0x23dc21881170c96 0x166c47a88fd1206))) (q (q (w 0x40400380fd0e5a 0xc405982c901ee 0x23cc0c080068043 0x3f60c088f28167) (w 0x23fc47c80210165 0x92c1718d4a8043 0x8601088fa8203 0x312081c9a703e9)) (q (w 0x2ca062c5210c4a 0x1c05480e501ee 0x23fc16488f90042 0x40c00340218062) (w 0x8601088fa8167 0x84002890316d6 0x842b68b4b0062 0x2d447940e58062)))) (q (q (q (w 0x57c4d5877111f6 0x15b40728b4b000e 0xc2205ac0310042 0x14b46bd86b703ca) (w 0x1ca436c8cab0992 0xe42d389050782 0xe40028031000e 0x8447d8019016a)) (q (w 0xe3448240f78062 0xc401c800711e6 0x6405a8039000a 0x3dc01088fb0062) (w 0x2d610f86468033 0x1450d80c311e5 0x8447d80190062 0x31452540c381ca))) (q (q (w 0x23ec00c8905018b 0x4940c540198186 0xc2061c007030e 0x842b680191696) (w 0x865b6856e8033 0xb2200cc01911fd 0x6401880e58a02 0x143c2c540f78ce6)) (q (w 0x3dc33980190ada 0x6c19e40f78062 0x6e003815f0676 0x23ca081c211058d) (w 0x268c482410581ee 0x646438105000e 0xc400289030ce6 0x6414480310592)))))) (q (q (q (w 0x57c07b89ab0ce6 0x414003821116aa 0x1a345268f1c820f 0x2c6c14b86dd04c2) (w 0x26ac2b688b1020e 0x2d54003815f01ee 0x19cc00c85eb020a 0x2640818c86820f)) (q (w 0x26ac3398019020e 0x414003815f01ee 0x41601880051206 0x23e2059c2110165) (w 0x28c42b24105820a 0x16542a58a91020f 0x3dc47981050213 0x19d459d40f7800e))) (q (q (w 0x3dc3398019020b 0x269c0a18b3e821b 0x11d464b82c90e86 0x1142cf80a90132) (w 0x6407b810d0ada 0x2a600380310ce6 0x2a400c81711241 0x72c08e40f78752)) (q (w 0x36c0008035070a 0x4030801a8003 0x117c02785e700c6 0x23ca000c00702be) (w 0x5e4324401b8a1e 0xc444082130856 0x1ac0070b4e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,170158465513750242141675420395302306619420),(1,66527433515093),(2,139102516093015),(3,1245237),(5,47830702170120),(6,1148544363044741160),(8,68725987008537),(9,69219305176155120890683432),(10,309515538408402148892384600105),(11,2040039),(12,56081535901736),(13,7084112727590041985064),(15,1416267481396939510178965362391270855507558444),(16,982950688133402450320028958724),(17,77076437460848885408071732),(18,12953264180),(19,1040457423105220809),(20,314474552710770679474372911148),(21,38388006922701498959175721),(22,4095636590562067726380),(23,4685941425714630090793),(24,983093),(26,68009936373418963080101941),(27,631425590885588850918009536552),(28,116556689252436),(29,8523395679932774531204),(30,311998673296354778566795796505),(31,224308761469006),(32,17114521721),(33,309516445693121225264934166581),(34,64987585124560023427915816),(35,1148544912062472232),(37,69521204585165703364550852),(41,563007134938996813),(43,59848285179029953738506375),(45,130855843930152),(46,4381532852988701921376667887009924),(47,571992889958408224),(50,123708547711060),(51,4685801187111497316490384728727728),(52,314474551308664991540586905606),(53,30528587057080167267999785),(54,982955827027461095863823540265),(57,61662337802057675920965660),(59,8302003221451882635421),(60,2693517391279308349460),(61,57179772624966),(62,118205620953153),(64,79723788034088),(65,972888033719361671),(66,84121834545192),(68,110510113611816),(70,84121834528808),(72,110510717607976),(73,84122371432488),(74,959370085729984564),(75,4686017986908295716949),(76,110511187370024),(77,495228912380657396922425835560),(78,1013428127148810268),(79,9408852893623250985012),(80,1008875041846788121),(81,7969952819276588195880),(82,7933054824775393484853),(84,15502581800),(86,38388006895679900993626157),(87,1144045712428351665),(88,2576175535806965510702183295131681),(89,65289927228422720554704936),(90,9408852904619508506777),(91,2576175535504770949286672615178281),(92,38387859348754407243718697),(93,77077544427642687789269033),(94,292758717542432797),(95,27204041017111690512547879),(96,4685909891720541315093),(97,65289853400915678136279080),(98,140203236565217),(99,14631403599),(100,17114497145),(101,1108012517094187174),(102,900803494196871191),(103,139104865656919),(105,139102583201888),(106,17282053281007387267689725380945887276),(107,314467903286734919235539517484),(108,170158299299396109553169408890705451253801),(110,12483698833),(111,103912372183069),(112,170158299299396109553169413394304742916119),(113,468429893160804397),(114,66526963744833),(115,563003285574320153),(116,123709488275657),(117,38388006922695450907066412),(118,31435871731112846827921430),(119,1139534415481471191),(120,527407191676933740242582233161),(121,65287787225962336526418065),(123,7379260635516697485352),(125,391830761713639443),(126,123709487784000),(128,38388007003773989236056132),(129,64382716354892528482459784),(130,14363033697),(131,972894631594500230),(132,968391030826278952),(133,382828510261223441),(138,76473339781261803480842292),(145,846777895284269108),(147,119860794867857),(149,117107988783156),(151,86321931657268),(153,6936804518167793008680),(154,8322490455),(155,117108257234996),(156,6936777500419930759220),(157,15369674953),(158,7859096689706898915380),(159,117107988668468),(160,14361501719),(169,1013427027636887685),(170,626467483794062290138008199193),(173,4612122907727779668000),(174,9187491976285553631240),(177,118761551708181),(178,38386531012022871490109465),(183,16577650790),(185,16711868569),(189,136354542051413),(196,8486331026406911295528),(198,136904297480216),(199,572025876515348512),(201,117108256833608),(202,1139527816062410804),(203,238715522013962260),(204,562979093499682836),(206,534854476883409767271974215721),(207,1139534415682797783),(208,140202833805527),(209,1013427026496037017),(210,122607560253492),(212,138546988638273),(218,4686036000755103023164),(220,105562780213273),(222,1031448024693006549),(223,3837305617285277491205),(227,1121520016567836697),(228,572025876112646177),(232,869295894293446696),(235,140204511649982),(236,69827377872919),(239,1139536614907371733),(241,1139534415212912816),(249,864776898751504448),(252,328778717394550801),(255,562985690300915729),(256,436900845800628241),(257,314466089639638480371205775385),(262,122406432604747098205863942),(266,1013428127551135879),(280,391853302507347993),(283,722988418740655753939327975428),(286,95118829191208),(288,90718635196456),(289,125905154768936),(290,1040457422299242536),(292,8449410521610939695156),(294,4612122907726168924164),(295,1026915284114505769),(296,136903492173848),(298,38386973832974677137629204),(302,8486331033006531444776),(303,96218475716648),(304,127005338427432),(306,9076838540037728886919),(307,95668719894569),(308,572025873830674440),(309,1116998273119723561),(313,9408879935014238224577),(314,16711753792),(320,129753378766948),(322,91820295004200),(325,139102516387892),(326,53332018798617),(327,6789194543930004275240),(328,828759099600830504),(330,1148544913002471464),(331,1040432680737505320),(332,828759099466383400),(333,3837314625581896466439),(334,69824827531286),(339,16980074548),(342,314474552452529779289507725340),(348,127008962699471),(350,13960208573),(356,8456708182),(358,631407757753829836115812712593),(360,3800452665382795550758),(362,3837377671029682577413),(363,1148541614333042833),(365,53332153016345),(368,117104699834392),(370,16711688264),(373,35738289086493),(381,120411020501140),(387,11879702568),(391,106114751766568),(395,9298185948227756982471),(396,58337681405931762861875240),(398,11879456808),(402,88859885128365020432351272),(403,9408839394920943370390),(404,12550823988),(405,12013690932),(406,136902620020800),(411,3800421132488487018521),(418,436900845800923153),(420,4990062091780373013890242077819028),(422,103916265185332),(426,846777896961998900),(427,828760198978109492),(428,846774597487591476),(429,846777896022474804),(430,106115287646248),(433,1135037963283595461),(434,972894629849505844),(435,14362312789),(436,571992890830880815),(443,1116998273120534569),(446,562985691106353184),(447,9408974511706864222412),(448,125908377215129),(458,76776087812551869449257115),(459,38085627893845251989184537),(469,311992023466418580665611681865),(474,138548934582325),(477,136905708183753),(479,5152356030628971475908617729310921),(480,140203236532443),(481,103916399468596),(482,139100906020916),(484,106115557072948),(485,106115556941876),(486,1139516820946157620),(492,139100905775156),(494,486445391383535689),(502,572025879065534511),(507,140200686117036),(510,4095636603756207259692),(515,1121531562246217780),(516,631424986975937236881731158188),(517,563017027993190445),(524,689131016531525672),(527,123155503390753),(535,8302016736649750872224),(540,9334899245653924028484),(546,117112150016204),(547,959382182840967301),(552,1013430326977044532),(560,1139511871331786804),(562,572025879065714767),(565,46731190542358),(566,2109623165751792083307284272848964),(567,7933032307332046069895),(568,8302003220899375030417),(572,56221839806623085169639464),(575,38388006927186405009727526),(578,534854476883351222128501760041),(579,463924093772111897),(583,900789751375388694),(584,69823350775825),(585,16912130077),(586,1139534415213011132),(592,36573732668494825799581704),(593,1008892088639037473),(594,1842040971433844782),(597,136904298897592),(601,564564738657337360201624387716),(604,1130522268155822230),(606,8302003220902125445140),(608,224306412503116),(621,828757448319205416),(622,1148541614534811808),(628,139104059891764),(633,7969952819276588228761),(636,4464575992126815543303),(637,139104932896952),(640,8523620417),(642,68010047175511386971242548),(648,628947897159993720095716720790),(651,139103724937380),(657,123709689569425),(659,1013428677173125280),(673,17282012679045747250234880761578889241),(678,828758549710569512),(681,4686036001857030864941),(682,65289853040595266313822249),(687,562985690569449504),(688,382841704400756744),(691,37782510923160765480796201),(696,572025878663061551),(698,85772108210197),(706,999917878962077846),(709,14362312825),(728,8301994212603360124980),(730,4612122903328390979609),(731,1139541562978214089),(740,562985690569318417),(743,237711691510045668923557617689),(744,126451958226985),(745,1013432526336352460),(762,3542180232303420735516),(764,562979093835259945),(766,1031441425005322292),(767,1139536614907257025),(773,53331616145440),(775,51682885550105),(778,16980295801),(779,35737685065757),(789,136901613223976),(790,1013428127953821748),(797,1013431976244813977),(798,8412152194057900466201),(801,1121520017173307552),(803,1148541614333436064),(805,74357461090248864230309928),(807,468416697343705096),(812,328785314934104084),(813,139653010940109),(815,41210449345224118584502896648593309712),(819,16980279383),(822,1031448572635545640),(826,16980295892),(827,631424986975536369779006291990),(836,436896997912944672),(840,2843656743531990093587150332565665203116908569),(841,1139547610292166869),(844,1135032462235500655),(855,31435871794158843229233184),(857,9334881261495541506100),(861,9335065929424517562569),(867,7379400274594278744089),(868,17531121683041232512786438),(877,17281992423875962987930555386316767248),(884,16979968052),(907,77077507502624395243356350),(910,1022418281489924148),(912,9408947487359112798260),(924,14905541235787048927310),(925,16980418686),(929,12885942369),(932,17114833111),(940,3837386676580475330592),(942,140202699579596),(943,1013398437112283152),(953,184665178854596613),(958,10470006869),(961,21104030036372685446239567487525290016),(964,999917878961578119),(967,25388475337673277540712452),(970,1121531561441304760),(972,9076816018191838306356),(974,224851335888900),(975,1148538315932745878),(976,8523620411),(977,1031410636598706216),(980,136902688047257),(981,8449626715836416032917),(982,117108525670452),(985,117661972242536),(988,74659618924862195027443764),(994,314473645979557527896218501152),(995,468396903785209861),(1000,3252517),(1001,1139534415212552345),(1003,3350821),(1008,3350823),(1009,216057927548972),(1011,217707194990636),(1013,222105241501740),(1014,224854020571180),(1018,68723839295520),(1021,216060075294796),(1023,648558480663453716),(1025,4021840609816753848364),(1026,963810456794112025),(1027,1013428127618637984),(1028,218254736023556),(1039,105561640116311),(1042,222657145061452),(1044,217709342736460),(1046,16711614566),(1055,1013428127954141332),(1059,9408708773486836031641),(1061,1148524020469530799),(1062,4295393304),(1063,9408979012007151444116),(1066,3837377668281373466665),(1073,1148555360443310255),(1078,1134992872366907445),(1081,18135842856281025699545094),(1085,1139536614034833596),(1088,1013427027301343385),(1093,9408852904619844051097),(1097,127008962355252),(1103,1013427027905683604),(1110,88859885128365020432375848),(1117,6510272597),(1123,109959283810345),(1128,7859159753297231028276),(1131,1139534413736378525),(1135,3837386693622905561120),(1136,436884902009708561),(1137,9187433413538822389784),(1138,35738154770449),(1139,40133852315665),(1190,8523364153085175996551),(1198,463922444504809545),(1201,69827377741886),(1204,108313439240333),(1205,53332152991769),(1206,972894631594500148),(1208,58034047714703893663907904),(1209,130857387319462),(1212,8043501078399339872396),(1214,1139540462594072724),(1217,7969952822025367101492),(1219,59927746158624),(1224,977347095474798616),(1225,106115557081140),(1226,103915527053364),(1227,7933005263191407755399),(1231,69827377741871),(1232,977365238222061640),(1233,1148524018388901928),(1234,35738288988177),(1235,106115288473640),(1238,1040449724912705683),(1241,1031443076219510932),(1242,3579019662959512485917),(1243,292768063793995808),(1245,119307279958088),(1247,1112492474402766900),(1248,1108012517094187048),(1251,846777894210412596),(1252,38388006958739093681815596),(1254,84122639433780),(1256,16980418724),(1257,16980418748),(1258,3320765255823988736044),(1260,1139511872674177076),(1261,846777895552704564),(1262,959370087072161844),(1265,1148544913673560104),(1266,139104999710772),(1267,828760199582089268),(1268,118211795427380),(1269,896324634721984520),(1270,123709488275616),(1271,139104999415860),(1274,101715093651496),(1277,16980222140),(1280,17114800312),(1281,139100905914420),(1282,69219010019235597269631028),(1283,14363033724),(1286,138552693456993),(1287,123709555400864),(1292,131404123218092),(1293,127008962355240),(1295,1022420481855488052),(1296,8523368657784918974599),(1297,77078282130749906077515828),(1302,117107988676660),(1303,140204444410057),(1304,117108257235078),(1306,136901614051380),(1307,136901613223960),(1309,8523364146484884848772),(1310,136903694426164),(1311,972894631259349128),(1313,4095636601008770613294),(1314,69823350833184),(1315,1148541614669103308),(1316,1121531561441165465),(1320,7969952790684789407796),(1324,564565040962561218605871243316),(1325,103912238432364),(1328,463926291520200745),(1329,118761551192116),(1330,7859141735599918260276),(1336,18135842856279375626797062),(1340,8523224521153279221800),(1341,16711868629),(1346,1148539965200146604),(1348,47830903496712),(1349,436896997510029337),(1350,1148524020200898612),(1351,240188780071493483009832697860),(1354,1148557006153965620),(1356,14228103265),(1357,1013427028240834612),(1358,1837537373148790860),(1360,3726625148994528288793),(1362,7859141735599247138868),(1366,35738289020960),(1367,125357748035653),(1368,139102919336093),(1371,7121298999746991915048),(1373,2576135920818977133846715372519468),(1375,7859258841836291145780),(1376,139103590129716),(1378,139103590695076),(1380,139102919041076),(1384,224308895670348),(1385,864776896871931929),(1386,38387896237737305700835372),(1388,328785314934104086),(1391,1121513416210718772),(1392,7268863929742976516229),(1394,4464440867097980248089),(1397,972894631594532916),(1398,119989097514885949906165778),(1399,65289927187891973176582196),(1400,65288783381669163299807284),(1401,972895731307806868),(1403,562985690770677785),(1404,9298194966416557285481),(1407,140204444229684),(1408,15973589168),(1410,126457259958377),(1412,8322211925),(1414,125909249400884),(1415,68723436593172),(1418,69826371051545),(1422,4686036001855554265096),(1425,38387490413869084560539692),(1428,136904298799288),(1430,12483698728),(1431,842263300809064500),(1432,136904298659993),(1434,136902151184436),(1435,463922444504735766),(1437,16913170529),(1439,14228357217),(1443,6107619353),(1445,117661972242528),(1447,7969930299079226761256),(1448,9335065929974206136480),(1450,12953460776),(1451,1040457422433992870),(1455,118761551274131),(1458,544992186539229222),(1459,463926292795432998),(1460,139104060145787),(1461,69827377684545),(1463,7859182271294428389428),(1464,1035945575461928982),(1466,828752501658509364),(1467,69827377872958),(1469,138548934615101),(1477,4612154448320548741165),(1478,140202833862860),(1481,139101174472756),(1482,69823350931488),(1484,69823350874141),(1490,222657480679500),(1491,17046183999),(1494,125357748330601),(1512,46731391868947),(1518,25389360799403214108672004),(1519,69825297129531),(1526,3726625152843020312601),(1527,8523595835),(1528,1787975784061992985),(1530,69827377766462),(1532,69827176046639),(1535,3542180230654153293840),(1541,140204444491977),(1542,12953460752),(1546,3320778767723590647824),(1549,981902929958609095),(1557,382828510462550021),(1558,486445391383175204),(1562,136903761068104),(1577,391835709717291015),(1578,69826370846779),(1589,1071983720276877513),(1592,118211795779732),(1601,74357129233564152391467154),(1602,16912228437),(1603,10470006881),(1606,436900845800652817),(1607,16711868600),(1611,68916741666347340694356100),(1619,16711868617),(1620,69827377872990),(1621,1148556458747240655),(1626,17114800344),(1629,4612154448320548937801),(1630,1067478469435760772),(1638,563017030878896181),(1641,136903493492920),(1646,16980590821),(1660,1139536613296578748),(1661,7969822190145161560199),(1662,123708548587673),(1664,53332153073729),(1668,110513871855712),(1677,129757473218736),(1684,495452590638293065),(1692,1013431976445870161),(1698,139104060186781),(1705,1139548160047816892),(1714,1121520016569286804),(1724,16711950551),(1734,118211795460249),(1739,1013431976446140569),(1740,69823350931481),(1745,7379449814194140029060),(1746,1031448024021803156),(1749,139103590383803),(1768,8523368653936427344008),(1773,391853301903335431),(1776,68010047175511386971357332),(1777,292763115857453076),(1797,140203236311206),(1809,53332622835729),(1810,53332622778385),(1811,69824827367446),(1812,463918596079820822),(1814,68723839320093),(1826,1148554809278390456),(1830,572025879535558743),(1832,9408974511706863960236),(1836,1013427027637182621),(1837,140204444393673),(1846,53332622811168),(1854,1013431976445870225),(1855,1013431976445812881),(1856,139101979811997),(1862,15101280465),(1877,85770430324789),(1879,1031444175731146949),(1881,123709958037705),(1885,105561639804953),(1894,977398225181523992),(1896,16712130662),(1899,126459139006569),(1914,217711691604046),(1918,1139536614907257008),(1923,67103352950413652806238343),(1924,572004986935435337),(1926,47833118089236),(1930,17047216301),(1932,117111478493317),(1933,69824827506713),(1936,1108016365720846471),(1942,140204444393625),(1948,69823350833177),(1949,391853304118059033),(1957,139105000063037),(1967,69827377856572),(1972,4058752127208505663561),(1977,454896551270432809),(1982,572024229798355023),(1985,572013783632502857),(1995,3837283095438514528281),(2000,1819524072808636460),(2008,240187571441019951737509085201),(2031,563017030409134125),(2034,9335115454171709292638),(2051,139100905013276),(2052,722988418703555085364703068164),(2061,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac80d83e70041 0xb7401a88b105aa 0x2e2c6948b671976 0x34e2010c45f0c9a) (w 0x10ac225849b171a 0xd62d388810426 0xb4c1be85f301a9 0x185c17581e90fea)) (q (w 0x23f401a88b1009f 0x8422f8007120a 0x6c47d8b0511ea 0xc405488f301ee) (w 0x10a00dc0310b16 0x2e347594021891a 0x2414051802111f6 0xc405488ff1dae))) (q (q (w 0x1c00d83810b56 0x6e018858b11e6 0x8600389a3190d 0x51c59b85fb1b2d) (w 0x23ec10f85a70186 0x23fc48288f50042 0x1c00d89a70152 0x23ea010c0310b16)) (q (w 0x22c405a80358bd6 0x2640818007120a 0x1c00d89a70042 0x6e47c80310b16) (w 0x11943568f8313a9 0x2f7c58288f50002 0x23cc1d480f7199a 0x18142f585710bce)))) (q (q (q (w 0x1d0401885570152 0x2c44c340018036 0xea447a8f5f0052 0x6c000801911e6) (w 0x601880051206 0xc943ed8f830ff5 0x32a422f86cd00f6 0x181447f8b0511ea)) (q (w 0x123a010c0a90062 0x87c2d380c3028e 0x6c010801911f6 0x240c0038001134e) (w 0x6a000c031000a 0x321c6844019903e 0x26400c89a70206 0xc42c580070002))) (q (q (w 0x34482400191f2 0x3601880a90002 0x181447f809711ed 0x3401880010152) (w 0x601880011696 0x2b440e4840b0fd9 0xea43a083ef172a 0x600088f8801b)) (q (w 0x135c1f7800d12c5 0x2006c741199a 0x66479803100fa 0x22c41098a0f11f5) (w 0x447d859b1732 0xb244798019000e 0x66000856d0062 0x6e00080b3000d))))) (q (q (q (q (w 0x23dc2a5844700b9 0x26400d88b10bca 0x1c00c89a70b3e 0x424022401b8002) (w 0x400380190036 0x3f447d401b8062 0x1c00c83ff0036 0x1d0c16440018002)) (q (w 0x6647d80310ada 0x6e00082f306d1 0x860008de310e6 0x1cc400384910cbd) (w 0x3c16480310002 0x9ac0c38cfb02ae 0xc42b680010e62 0x6410981a70b36))) (q (q (w 0x2d444814029800e 0x62c3c4861d0992 0x84c2cd873104d6 0x841cc8159042a) (w 0x378c007803300d2 0x48409680310002 0x6401480f9000e 0x66018856d0592)) (q (w 0x6c5cc800d1185 0x64755400d90da 0x23cc0188041120a 0x6e0478a3a8033) (w 0x32a458781991391 0xf4c67c40218002 0x265c07c80211206 0x16142fd80190422)))) (q (q (q (w 0x1c2cf847702b2 0xa666e8a0c8043 0x10e0208e23111d 0xa4021802111fd) (w 0x20c1c085fb0972 0xc404384b70a16 0x167c23b81590b0a 0x325a010c8fb000e)) (q (w 0x6410889970262 0x167c23b80870012 0x23f2014c021000e 0x4579842b14c2) (w 0x240a021c0070b3e 0x17ac53886a91e96 0x23f4458822f185a 0x23ec02180f90002))) (q (q (w 0xbc01084b90066 0x5642c285fb0002 0x325c003859f08ee 0x11dc04380090052) (w 0xb2401080070b3e 0x8647f80310ada 0x178c481900719f1 0xe0400c83ff11ee)) (q (w 0xe0459f81a7000e 0x28c45794029800e 0x10e003859f0067 0x23dc2f18d451205) (w 0x10e35480190086 0x22c42f2803311ed 0x2984616842b0086 0x167c01488fd045e)))))) (q (q (q (q (q (w 0x8447f8001000e 0x31ac22b402191f6 0x144432d850708de 0x240ac894d0076) (w 0x2623a872d0b3e 0x8440968ae10969 0x179448188b1200e 0xffc47d88f70bc6)) (q (w 0x3c78c84750032 0x84004801b135a 0x1c01880410b3e 0x86003801919fa) (w 0xa601880010ba2 0x6c25a844911f9 0x26b423a8009001e 0x1c2cf80410052))) (q (q (w 0xc400080210d46 0x6e29988068013 0x640038009043e 0x159407c81968013) (w 0x152c6c688b1136a 0xc2010c001000e 0x82014c009014a 0x1e8401780290b2a)) (q (w 0x3f447d80b90c1a 0x400c83ff000e 0x23d40188041120a 0x41a010c8ff0012) (w 0xa42ca854b1442 0xffc00380fd11f6 0x2446380210032 0x162c004c0310002)))) (q (q (q (w 0x540c940198062 0x23e42ab8001000e 0x641d485670012 0x56000800911f2) (w 0xc8c21a829b0f1d 0x3dcc42a83410e12 0x4003815f045e 0x5600a88f28043)) (q (w 0x13c48280bb11fd 0x23e43ad8001001a 0x68c45888fd0012 0x67447e81930702) (w 0x5447d85a711e6 0x4398800704d6 0x222a006c0190062 0x175c05f401589ba))) (q (q (w 0xac05b80ad08fe 0x1212014c5710002 0xbe4dd806b0ec2 0x23ec2f380290326) (w 0x23e42ab8001000e 0x3c22014c0190012 0x1f9c36a85f90e12 0x267c015806d10c2)) (q (w 0x44b183f11952 0x39641da85548057 0x17ec01588f50326 0x1c01485a70c76) (w 0x3400c875b0002 0x362014c00911f2 0xb7407087090bf2 0x3da45b8895d05a2))))) (q (q (q (q (w 0x23e400c800102be 0x9cc47f819311f6 0xe0401489050012 0x181c006800711fa) (w 0xae00488fb11f2 0x642ab802f0001 0xac004800711f2 0xe641668424805f)) (q (w 0x22c40108131108e 0xa448288f90aae 0x21f410d8c0d005e 0x24006802b000e) (w 0x643038e25006a 0xbc00488fb11f2 0x87c2d380148033 0x1c01489050032))) (q (q (w 0xc400487b3001a 0x1a9c0c98006801b 0x4018800d0d46 0x2d2c00481050003) (w 0x601880010012 0x5cc480400793d2 0x36003858a8013 0x5600085ad1479)) (q (w 0x1e62006c00d1202 0x19b475782a90002 0x194444982b91382 0x23ea00cc0010e5a) (w 0x2e4c16480218e86 0x1ad456287150eda 0x4121800503be 0x23d2014c58b1206)))) (q (q (q (w 0x2e4c4e9402b8276 0x22ac2808899005f 0x3448180010082 0xc40ef88a08063) (w 0x1f1a018c903001a 0xf645ee8fe50cf6 0x2a3a019c001034e 0x2b9401988b30ee6)) (q (w 0x36c0a68c710856 0x183432c8ad901f2 0x2444353855703e2 0xba019c1550d6a) (w 0x1404019402f8002 0xac0148031005e 0xa602089051206 0x240c01481df11f5))) (q (q (w 0x29ec014c9010b16 0x412189d0805f 0xce54589248063 0xd600083c51b55) (w 0x21f428580dd0df9 0x23ec3028c8d0c72 0x23cc25188f5006a 0x4ec27d828b166a)) (q (w 0x3400086930d6a 0x240c014802f11f2 0x43158736801b 0x240c006873a8053) (w 0xa64110809a801b 0x27b42fe829104ba 0x4ec121801916aa 0xbe000835d000e))))))) (q (q (q (q (q (q (w 0x43d18b0d07c1 0x2a9438e835b0652 0xcac09583568077 0x41ae8b6e8087) (w 0x16144f5883e808b 0x7e40b6814701f2 0x10a027c58f00e2 0x134c32740438002)) (q (w 0x404f405d8bea 0x290c34d88ac80c3 0x15c401f85d70fc2 0x181472685e70d12) (w 0x944fa803a80c7 0x90c006875b026e 0x225a01dc8970002 0x23ea034c00112da))) (q (q (w 0x442682c90a02 0x1ac2c7806880d7 0x56a034c8f90a96 0x213447d806b83ee) (w 0x3432a82e10076 0x99447f406d8002 0x25a424e813d08be 0x4dc0c280f300b2)) (q (w 0x438d87110856 0x2ac291864080b3 0x51c2b989790bf6 0x1c7c29e824900b2) (w 0x2d7c2278a9b14a2 0x26cc26482131102 0x422885a7026e 0x1fc0458a5080b3)))) (q (q (q (w 0xb5c482407d8002 0x51c0ff887d1c4e 0x21f410e807d030a 0x169c02c88b103fe) (w 0x213409b86a700da 0x3432a889705c2 0xee00080690076 0x16600087ad1b49)) (q (w 0x3e0c03d818f13a9 0x1a622f875908ca 0x90c47d80450e85 0x3464380010592) (w 0xb6c47a406d91f6 0x1b403fc13b00fb 0x2b92036c8fb0076 0x9343e3801d0cf6))) (q (q (w 0x2b6432c86a703b2 0x179c412860d0e72 0x1a9c03a8b1d0e82 0xb2409d88f50bae) (w 0x18dc7cb401d801a 0x23e4638842b003a 0x1eb409d88f50d4e 0xec47d806d0002)) (q (w 0x1fc47d800d190e 0x200a00ec03b11f6 0x63c7af85f3130e 0xfb40fd8b7b00db) (w 0x6401788ff11e6 0x18b4458875b0caa 0x4164800d11f2 0xab200cc03b003a))))) (q (q (q (q (w 0xbe7c18069075a 0x1b741cc897306b1 0x1aa41548f5f04c2 0x195447f82811436) (w 0x90c3d68b2f001a 0x81436d40698002 0x3e0c22f802f00f6 0x342ab865500d2)) (q (w 0x90c02288f3034e 0x3431780f10002 0x402c88f50f5a 0x3141cb88fe805f) (w 0x114479805911ea 0x1ee00089050486 0x1fe2b6814101d9 0x1b2017c02f00f5))) (q (q (w 0x2bdc0fd8b7b17f2 0x1b63a088b10eb6 0xa442fe8049001d 0x1265aa80430532) (w 0x195403688f306ba 0x1b60008243001a 0x2414062807f11fd 0x4ec47a802f00da)) (q (w 0xa442fe8da280f7 0xd745aa80610532 0x90c0af807b11e6 0x4ec017806d120a) (w 0x2d5453c402f8002 0x254479800f06ba 0x3d7c034839916f6 0x91406286a9120a)))) (q (q (q (w 0xbc34d8b050502 0x90c00c813b11ea 0xec006875b0caa 0x200a00cc001003a) (w 0xbcc0c78f5f0be6 0x2bdc0fd8b7b05f2 0x13a017c8b10eb6 0x794110887d037a)) (q (w 0x195401788f313da 0x18b445882c9001a 0x19447a86a711f2 0x7401d80010aae) (w 0x1d402e402f8032 0x17679d88f4809f 0x2d1c027406180b2 0x34317855701e2))) (q (q (w 0x16447a87ad034e 0x117c33b404f8002 0x23fc0a087130e32 0x13c48280bb0d22) (w 0x15b403088f30432 0x402c88f50f5a 0xbc01d8019003a 0x22c4118802a803b)) (q (w 0xbc01d8019003a 0x74353802a803b 0x1fd436440198032 0xae179801d9e1a) (w 0xbe00082430091 0x25aa00cc0191201 0x18ac39e403b88be 0x62024c0010032)))))) (q (q (q (q (q (w 0x11e2027c8f914f6 0x44ca83c3060e 0x3c47d85eb1162 0x10c50285fd0b4a) (w 0x34121862b0092 0x2baa006c0010032 0x28dc39e40498002 0x400c88970b5a)) (q (w 0x10342da8fa080b3 0x1b3c41284c1094a 0x39347be85d70bce 0x172030c7410412) (w 0x164006804f0276 0xbc545832c801b 0x644798b350276 0x4006884d009e))) (q (q (w 0xbc25588fa805f 0x6400688f3166a 0x2340c4400d8002 0x3944804019801e) (w 0x13e0648900805f 0xbc02cc0011099 0x2142a68a02805f 0x145c5628019143e)) (q (w 0x66000824316ea 0x15b400686151675 0x952017c901005e 0x32447b89050182) (w 0x1a6006802f01ca 0xf2c4ed89c7001d 0x3459d406d8002 0x33e414688f480f7)))) (q (q (q (w 0x23dc479807b1726 0x4034800d005e 0x1b404487aa805f 0xd741ad8a1f0532) (w 0x90c00683cb16aa 0xbc48040698002 0x240c51b84fa805f 0x23da036c001005e)) (q (w 0x1b403dc5e3001a 0x33ec578800e80db 0x1fe000812f041e 0x344818ca70ce9) (w 0x2b4c32c4083805e 0xf645c9862b0aea 0x23d4481887b09f6 0x57c006808311ee))) (q (q (w 0x1ec000802f00da 0x44fa8018805f 0x1b600083568033 0xf2203dc00106a9) (w 0x41ac40838002 0x21e000835a810b 0xd32045c0010f59 0x409f408d8002)) (q (w 0x2560008328811f 0xf6204bc0011725 0x44b6409b8002 0x29600089cc813f) (w 0x28da054c00111c5 0x44ca40ab8002 0x2c60008992815b 0x279a059c00113b1))))) (q (q (q (q (w 0x450140b58002 0x2e60008a22816f 0x298a05dc00114b1 0x44c140bf8002) (w 0x30e000863c8183 0x2a32062c00114c9 0x454a40d58002 0x36e00089e481b3)) (q (w 0x2b0206ec001157d 0x456440e18002 0x3b60008ade81cb 0xa2a078c00115dd) (w 0x457f40f38002 0x3f6000900881ef 0x26fa081c00113dd 0x43dc41058002))) (q (q (w 0x42600089da820f 0xa9a086c00108c1 0x437441118002 0x45e00088d08227) (w 0x8da08cc00113b9 0x4516411b8002 0x47e00083cc823b 0x224a090c0010b61)) (q (w 0x40ca41258002 0x4ae00084508253 0x28d2096c001080d 0x409741318002) (w 0x4de0008136825f 0xf2a09dc00106c9 0x4597413d8002 0x50e0008720827f)))) (q (q (q (w 0x18aa0a2c0010d65 0x412141498002 0x9600080248297 0xd720a6c00113e9) (w 0x409141518002 0x55600084e88247 0x8f20abc0010481 0x42a141598002)) (q (w 0x5860008a3c82b7 0x4520b3c0010f45 0x409941158002 0x5a60008ab68267) (w 0x8a0b6c0010a09 0x426d40238002 0x5d6000847882e3 0x69209cc0010271))) (q (q (w 0x1c8c09640018002 0x5de0988b30825b 0x12947af85db1575 0x2dc5b44179953a) (w 0x45436586dd0eee 0xff205bc00d0d6a 0x258c5bb839f075a 0xb3c1334115836a)) (q (w 0x1b2c3458f21022a 0x3d41ca417d96ee 0x25409c81c1001e 0x32c24082a9015a) (w 0x1cb4092865116ae 0x132439f8d52815b 0x32e2fd861d0ef2 0x3ae2f685c901d5)))))))) (q (q (q (q (q (q (q (w 0x1eac3548a5b0109 0x3438787130cd6 0x3bf40598a1881eb 0x2ca201ac0350b6e) (w 0x41c01440b38292 0x2cc0a5800d0292 0x41e3be89028053 0x3447b801902ce)) (q (w 0x17b40bc4019912e 0x2ddc4b1840b0d9a 0x240c1f68ba70e82 0x23dc3b8865501c2) (w 0x32c73f4167801a 0x21f41cc821d08e2 0xfbc0f489a5081a 0xbc47d88970b36))) (q (q (w 0x124c0b388b10032 0x3447b81671162 0x5f405b89028197 0x23fc0b7865107de) (w 0x3aa00cc0190196 0x6e443e83ef0fea 0x22c4013801311fe 0x240c1ff80190be2)) (q (w 0x23dc01788fb0062 0x1fd45914013801a 0xfbc0f7840b16ee 0x642f685db0e82) (w 0x3447b80311206 0x1eac09f82a8804f 0x23fc32881251382 0x22c400980f5004e)))) (q (q (q (w 0xc448187410be2 0x4e00688f70296 0x22c42ba807911e9 0x3447b80e1006a) (w 0x9e0af802f11f6 0x7bc20587f502c9 0x9c481874107de 0x640af801306ee)) (q (w 0xbc47d8d7907fe 0x41a009c00d11ee 0x4c479803100d2 0x1b1a00cc00d11ee) (w 0x23dc48180e10bfe 0x23cc02c815f001a 0x9a2013c02f11f6 0x8842ba887d00de))) (q (q (w 0x57c479801b0432 0x9c02c800d11ee 0xbc47d80130032 0x1e7412c80fc8037) (w 0xc608780ff0fae 0x3f447f82530159 0x9a407c810f0062 0x1f5c3ad88f30432)) (q (w 0x1d458e85ed153a 0x9c00d88f50d4e 0x4c02c80190ee2 0xbc47d8d791202) (w 0x1df432a800d11ee 0x23dc0098019004e 0x4f403d4013801a 0x225c0a0829c8033))))) (q (q (q (q (w 0x23e45a5890102ee 0x23ec00688f70026 0x20144794013805e 0x32d407b8897186a) (w 0x24046bc81770052 0x23ec00989050192 0xaa2006c02f001a 0xe44984013812a)) (q (w 0x86429380728037 0x9e47d848d034e 0xa60688525024d 0x1b2017c3f118a9) (w 0x1de2018c08f02ae 0x2ab40b240358872 0x1a65ef803987de 0x9b4411846916c9))) (q (q (w 0x13e43318bed0f3a 0x1b5421b84cf0c9a 0x184c4308829005e 0x2f445f880390c36) (w 0xbe02f8c2b1e72 0x74201cc3ff00b1 0x564147405f82a2 0x5a2039c151061e)) (q (w 0x21a03cc09716aa 0x46408e800f02ae 0x22412f805e810f 0x1de439f80da80bf) (w 0x240c306807907ca 0x17c154408f8042 0x22c03d809502b2 0x4240228157001e)))) (q (q (q (w 0x21f202fc151027a 0x2fd41f283191c4a 0x183409e805f11ea 0x23dc2f581511162) (w 0x6202fc021011e 0x17c47d40198116 0xffc061805880bf 0x3402f802100f7)) (q (w 0x1474259405f91f6 0xa6460d84c902ae 0x2445aa8e8101ca 0x23e0068151021a) (w 0x2eb403c83e50069 0x3447e8097155e 0xd40478b3e806b 0x17c2ab8c850c1a))) (q (q (w 0x1ea01ac8fb0042 0x8401a88fb001a 0x23e2010c90111f2 0xd60108149191e) (w 0x8202fc0c3112d 0x17c01a402182e6 0x23e447d800d0042 0x1114239800e8043)) (q (w 0x3c645a7809f017e 0x132201ac5ab0146 0x4c062405f862e 0x2402009c29702e2) (w 0x23e010807b826a 0x32a41f485531391 0x181434a864d12c6 0x27e00688fd012b)))))) (q (q (q (q (q (w 0x18a051c00d11f9 0x26443e88f50416 0x53447f80130126 0x225c54c85eb1162) (w 0x23c48088f3013e 0x3f7c3e240638042 0x23cc47e8209012a 0x18c00687410c0a)) (q (w 0x18e480808f0042 0x34a204fc25111ed 0x21f418e86fb0d96 0x23d431c82010a16) (w 0x3b4466988fd1162 0x240c094873715a6 0x3401081490c0a 0x18c2b68367013e))) (q (q (w 0x15b41b388f70042 0x1c44024409f8042 0x321c0a485a90f2a 0xfc3f088ac815b) (w 0x23fc47a86971efa 0x5c05187410c0a 0x27c0318021015a 0x240a01fc09f1532)) (q (w 0x2f2031c021019e 0x26dc3f3409f8412 0x27c1048203073a 0x244c0028914815b) (w 0x18c2808908816f 0x2b52031c0211612 0x3f7c17d84f3018e 0x23f444b89bb012a)))) (q (q (q (w 0x22c2ab87410c0a 0x1e0a05ec00d091a 0x1d042f385710abe 0x2f447a40c58c0a) (w 0x2547ef801f190e 0x31420188fd1ebe 0x15c44b18bdf0bce 0x343a080210c0a)) (q (w 0x18c01f88f31202 0x7e03180210022 0x15b447e86a30f65 0x24c204ac00d0042) (w 0x18c00f80950bc6 0x2d4127401f807e 0x236046876a80c7 0x225a04ac0151135))) (q (q (w 0x159200ac01f002a 0x334c3868711011a 0x2d62d489030776 0x8345768fa10159) (w 0x22c46ed80fb013e 0xcc079820911ea 0xfc0108015016a 0x292200ac8f3003e)) (q (w 0x93a019c131020a 0xcc38882c30182 0x4c42d48a4901da 0xfc44b800d026e) (w 0xd1443e4033803e 0x2fc64388f500fe 0xcc05588970b5a 0x5400f80210c0a))))) (q (q (q (q (w 0xcc03088fe8067 0x7c00b803f0042 0x281a00ac8f3002a 0x5454c801f8ada) (w 0x162c48040158042 0xfe38f85648067 0x1860a8808b0032 0x5404780110071)) (q (w 0xec47f40118042 0x441728039002e 0x4647d8021002a 0x560f181111659) (w 0x1cf2010c10f1011 0x1a5402940398292 0x1fe0a681a280a7 0x1e47c8007112d))) (q (q (w 0x84c0cf80010381 0x53404d8145025e 0x85400740018b36 0x27ec09981230992) (w 0x3e2cd80ef029a 0x22c2047c0ef085d 0x44000800f01be 0x27ec0474001912e)) (q (w 0x103443e8399043a 0x166c1f789a503d2 0x225c00887d31162 0x648188f90002) (w 0x5b478380f10831 0x166c0a6812f0426 0x38b44b185fb1162 0x3e000801107de)))) (q (q (q (w 0x184c08a805313a9 0x2ddc4b18bf909ee 0x3f7c0c783ef148a 0x2d2a047c0a30e82) (w 0x1c008862f001e 0x17ec73e887c801f 0x269471689630ebe 0x4008859b07de)) (q (w 0x443178b4b001e 0x3782000c897000e 0x2444b4007825e 0x16a000c00111f2) (w 0x3c540b440098a66 0x2fc641400f8106 0x402c405b8a96 0x26e1788f388003))) (q (q (w 0x26c04fc1e31205 0xbc034409b8022 0xf7447f402f83de 0x44c38686a90c96) (w 0x56c458810302aa 0x125447b8aaf11ea 0x446cc83991206 0x404d800d0146)) (q (w 0x125401788f680d3 0x446cc83991206 0xbe03480a30002 0x1a8c48180151759) (w 0x340518011005e 0x40f7808e805f 0x2d54033402f805e 0x14cc00a88f315f2))))))) (q (q (q (q (q (q (w 0x19e00688f50b2e 0x23cc48180970929 0x762034c01111ee 0x3c43e88e70d32) (w 0x1d6c3b889ed0442 0x23dc0068b550022 0x1962034c06911e6 0x163c4f681e502c6)) (q (w 0x23d403488f70a96 0xbc000801100ca 0x545aa891480d3 0x8843ff4015813e) (w 0x235c08f857503ca 0x23cc0a8815f1206 0x2ffa00ac01511ea 0x1aea047c10b0bba))) (q (q (w 0x25c2ba89fb097a 0x18bc2cb8903004e 0x1a4479801102be 0x1912013c001005e) (w 0x27ec10c8ab10ba6 0x23c48188b1012e 0x2fb4250850b099e 0x9c47a843100ea)) (q (w 0x44317801511e6 0x403480a3005e 0x11b4326811a802b 0xbc4794027837e) (w 0x2fb408085ce811f 0x1b2c0ec40978bb6 0x4404e800908d6 0x1a404780150002)))) (q (q (q (w 0x239c01082688013 0x20cc013851900e2 0x40477a87fb0fa2 0x2447a84310bb6) (w 0x542f680110c5e 0x2603480a30002 0x4429980770ef9 0x23d421880968043)) (q (w 0x17b404780090042 0x443178069002a 0x19a000c0a30002 0x194479809d0be2) (w 0x1a8435188f501d2 0x28c008802f0002 0x446bc890111f2 0x2dac2c5400191f2))) (q (q (w 0x2602c80010ada 0x4ec65e85330069 0x169c0a6856b12fa 0x440d4800d026e) (w 0x5645380251226 0x24c4000817b0021 0x560048001002a 0x240a010cebb0001)) (q (w 0x9e2b6862f01a6 0x43ad86991629 0x1dc40108b55001e 0x2fbc06b400f801a) (w 0x154c0008619168e 0x28c326805308ca 0x267c01640218002 0x186458a860f17de))))) (q (q (q (q (w 0x1c142a9402d8002 0x40108f1b005a 0x3c01340218146 0x240400a80010022) (w 0x5609a8000801f 0x9e44880251165 0x4e404282c5049d 0x28c3518020805b)) (q (w 0x22c01681c48043 0x84004402d801a 0x26480800f002a 0x396405d871f0059) (w 0x3e0068219027a 0x56006806300d9 0x86004818d0021 0x23dc016ce2911e9))) (q (q (w 0x2cc0a4814f105a 0x2401080390b4a 0x2ca2010c0110002 0xbe00880090156) (w 0x242d28161112d 0x1c45840398022 0x16cc71481470be2 0x225c47b88ff0156)) (q (w 0xbc47a86751206 0x42b680110072 0x3592017c009002e 0x1c3438881a9011a) (w 0x240008b290776 0x84000805d0022 0x7c0004039805e 0x2bc68d401f8072)))) (q (q (q (w 0x130c02584df06c6 0x7c3ad804b877e 0x15b43b885af0a66 0x4400480170002) (w 0xcda00fc00d0072 0x23dc47a88ff155e 0x5c0008039003e 0x3401780210012)) (q (w 0xe60048275003f 0xcb403a81c71511 0x4400480010072 0x8600f802f0042) (w 0x1dc42d785330095 0x460068011002e 0x23dc47f81411c51 0x843338011065a))) (q (q (w 0x42b6802f003e 0x2d3a000c009002e 0x14cc095812100be 0x229a004c00d0b46) (w 0x2562008c913004a 0x7e00088f90e92 0x240c03d80010592 0x53401f81168043)) (q (w 0xe600082c8805f 0x147401a403f9202 0x16ac27982fb0992 0x175c1d540358116) (w 0x32ec00081f70c16 0x68c47d803511ea 0xc00d80210c9a 0x5340518695007e)))))) (q (q (q (q (q (w 0xc92025c001112e 0x117c65d87db174a 0x23d407187e30fd6 0x2446f84130fea) (w 0x2dec2f588fb03d2 0x193444b804b1162 0xc00d80210eb6 0x401f80a30d2a)) (q (w 0x227c17d8a468013 0x241401e88f50b46 0x121c47d80010116 0x13e4071801c8097) (w 0x2dec0fd8af70d5e 0x6c004804b1162 0x1d6c32686950006 0x401f80a30042))) (q (q (w 0x448240099202 0xa1406e8e0a803b 0x11c048854f0086 0x225c0a680c90026) (w 0x13242998dd08043 0x17ac47d81210256 0x26ec04c80211162 0x2424688ff112e)) (q (w 0xe400289030aae 0x4a010c01d0192 0x181c1a2887d0126 0x22c403f88fb029a) (w 0x2447f889711ea 0x8400e80c90072 0x3a3415e81d68027 0x23ec2d3812b005e)))) (q (q (q (w 0x53405280b90bd6 0x4c0d388ff112e 0xffc01c80051206 0x7406485570012) (w 0x57c01b80a08027 0xcc24680c9000a 0xe4020800911fe 0xd22010c013003a)) (q (w 0xf047468cab06c6 0x10436c807d11f6 0x3240458729000a 0x4c01c88b1001a) (w 0x8400e800911fe 0x3a34580837e8043 0xbc400686d90782 0x842f58af711f6))) (q (q (w 0xe400288ff0066 0x7406480410026 0x72004c9010012 0x24009c1491402) (w 0x241c01a81f28013 0x2405b89710012 0xfda010c0010036 0x21c0b4808902e2)) (q (w 0x9444d80238046 0x8a017cb5502a2 0xba011cb5502a2 0x14010890301ce) (w 0x6c00e804111f2 0x8c49140218002 0x7400480211226 0x23ca010c0010036))))) (q (q (q (q (w 0x17ac013402f8012 0x240c2de806105b6 0x23e4002802f004a 0x18bc00e80090082) (w 0x5642044025891a 0x6409e80450e32 0x29c3ae401982a2 0x1343cf83270052)) (q (w 0xaa4039805500a2 0x544043884b0102 0xa54329814316aa 0x7439580091226) (w 0x15a013c00d0a96 0x15ec2be808104be 0x32f46388563023a 0x1d7401885310de6))) (q (q (w 0x1b844318a850e32 0x89401380b10106 0x1cac32981430032 0x440af854b052a) (w 0x244c0a8801d01aa 0x1e200cc00d0012 0x5d4043402781b2 0x3944152808302b2)) (q (w 0x24f4013803b12a6 0x244c0a88b550032 0x7400480250022 0x84006848d0c5e) (w 0x28fa008c0010036 0x187c26480bf0122 0x241c2d18eb30c4a 0x23d200cc009121a)))) (q (q (q (w 0x7400880190046 0x23fa00cc0010036 0x278c02c80a3007a 0x2402088f911f6) (w 0xbc4818001003a 0x10447c80050032 0x4008801b003a 0x155c02740099202)) (q (w 0x26009801d0012 0x462b68041003d 0x4e39183bb0129 0x7400980110065) (w 0x2a43d440119206 0x400d889d1232 0x34042eb8fb08027 0x24470839f0bce))) (q (q (w 0x4164820b0abe 0x39b460a40198012 0x7dc3038d010bae 0x13cc26484e70032) (w 0x2942f588b105f6 0xb2444b88f51376 0x4447d890100b2 0x32d2008c0010026)) (q (w 0x7400887311322 0x48465584c88023 0x4dc427800d0256 0x4431789a111ea) (w 0x1c7c00a4011803a 0x22c024815306ee 0x5600485a31cb2 0x460098011112d))))))))) (q (q (q (q (q (w 0x30c39880e70065 0x4400680090082 0x30a009c8fb003a 0x240200cc009001a) (w 0x23d4009801d1cb6 0x22c40158af68027 0x1462989030abe 0x5432381e500ca)) (q (w 0x24040048e5b02be 0x4c00e80111cb6 0x21f411088f2802b 0x7940a0816b00de) (w 0x5400480e90c8e 0x23d4009801d0022 0x1ac481401191ee 0x2447d8039000a))) (q (q (w 0x3cb448040138022 0x4e00e8013112e 0x4403a8a890185 0x107c47d8009001a) (w 0x4e02c801302be 0x4c47d82db0031 0x682009c8f70022 0x5601c88f91d9a)) (q (w 0x400d812d1139 0x2dec472887c8033 0xb5c74686490426 0x24002812b0b4e) (w 0x2402002c015112e 0x640028897025a 0x1602c8013003a 0x5600480411009)))) (q (q (q (w 0x163c311872b00b5 0x640ae89008033 0x2403a815f002a 0x74002801111ee) (w 0x2c45840158026 0x2403a88f3001e 0x23dc0af801911f2 0x140098011003a)) (q (w 0x2e2ab8005802a 0x254435180030591 0x3400480050002 0x2c027800112b2) (w 0x2e45d80048007 0x5cc44b80c311f5 0xc00680090ada 0x85c4d2887c801b))) (q (q (w 0x23d403a85611162 0xf943218e450156 0x188c00b8a2f0e2e 0x3400480050b32) (w 0x364798003003a 0x3447d800b11f1 0x3e00688f88017 0x51c2f880071189)) (q (w 0x16cc09888f51c52 0xc0068367025a 0x1e00280010016 0x24140058c0b0005) (w 0x1c44b40018002 0x2a82005c00f0002 0x3c00580a308be 0x1c06680050012))))) (w 0x4016800f0002 0x5c47f8005001e 0x7400180f70006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h46 h58 h59 h64 h91 h116 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u110 := (R u46 Z2329 46)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,(R u1 Z3 1),(R u1 Z3 1)⟩,Z792,Z1608,(R u15 Z2386 15)⟩,⟨⟨Z173,Z3906,Z173,Z173⟩,Z1016,Z1811,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z465,(R (R Z4062 u27 27) u91 91),Z465,Z465⟩,(R Z1205 u56 56),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨Z609,(R u21 Z1456 21),Z2215,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,(R Z1654 u128 128),Z2413⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1844 u44 44) u164 164),Z2661⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z665 u69 69) u79 79),Z1506,Z2259,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R u1 Z103 1),(R u1 Z103 1)⟩,Z923,Z1749,(R Z2483 u110 110)⟩,⟨⟨Z363,Z3958,Z363,Z363⟩,(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2796⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨(R Z720 u110 110),Z1530,(R u46 (R u37 Z2278 37) 46),Z3417⟩⟩,⟨⟨⟨Z150,Z3821,Z150,Z150⟩,Z969,Z1774,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1154 u151 151),(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨Z566,Z1433,Z2158,(R u46 Z3178 46)⟩,⟨(R (R u15 Z748 15) u143 143),Z1550,(R u46 Z2340 46),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,(R (R Z1627 u28 28) u160 160),Z2390⟩,⟨⟨Z177,Z3910,Z177,Z177⟩,Z1021,(R Z1815 u97 97),(R Z2641 u116 116)⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,Z1216,Z2009,(R u57 Z2928 57)⟩,⟨Z615,(R u21 Z1467 21),Z2220,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,(R Z1658 u128 128),Z2425⟩,⟨⟨Z293,Z3938,Z293,Z293⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1855,Z2753⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,(R u121 Z1268 121),(R u120 Z2049 120),(R u121 Z3036 121)⟩,⟨Z677,Z1513,Z2263,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,Z927,Z1754,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R Z376 u136 136),(R (R Z4018 u27 27) u91 91),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2804 u117 117)⟩,⟨⟨(R u15 Z513 15),Z4139,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1320,(R Z2086 u33 33),(R u57 Z3124 57)⟩,⟨(R u15 Z728 15),Z1537,(R u37 Z2287 37),Z3449⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,(R (R Z988 u81 81) u91 91),(R Z1787 u33 33),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),Z2851⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1437,(R (R Z2168 u110 110) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u15 Z780 15),Z1557,(R u46 Z2344 46),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,Z815,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2395 15)⟩,⟨⟨Z183,Z3918,Z183,Z183⟩,(R Z1037 u116 116),Z1821,(R Z2645 u116 116)⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,(R u120 Z1221 120),Z2022,(R u121 Z2937 121)⟩,⟨(R u15 Z619 15),(R u85 Z1482 85),Z2251,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1726,(R u46 Z2437 46)⟩,⟨⟨(R u15 Z309 15),(R (R Z3945 u27 27) u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u21 Z1080 21),Z1866,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,Z1288,(R u120 Z2053 120),Z3052⟩,⟨(R u46 Z689 46),Z1517,Z2267,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z934 u81 81),(R Z1760 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z402,Z4025,Z402,Z402⟩,(R u21 Z1130 21),(R u37 Z1908 37),Z2826⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,Z1331,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R u15 Z733 15),Z1541,(R u101 Z2322 101),Z3491⟩⟩,⟨⟨⟨Z159,Z3871,Z159,Z159⟩,Z995,Z1797,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4049,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,(R u37 Z1969 37),(R u120 Z2889 120)⟩,⟨Z597,(R Z1441 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u15 Z784 15),(R u15 Z1569 15),(R u46 Z2348 46),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,Z819,Z1638,(R u15 Z2401 15)⟩,⟨⟨Z187,Z3925,Z187,Z187⟩,(R Z1041 u116 116),Z1831,Z2651⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,Z1225,(R Z2035 u56 56),(R u121 Z2941 121)⟩,⟨(R Z643 u5 5),Z1500,Z2255,Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z906 u17 17),Z1732,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,(R Z1102 u150 150),(R Z1870 u116 116),(R u120 Z2792 120)⟩,⟨⟨Z502,Z4125,Z502,Z502⟩,Z1305,(R u120 Z2057 120),(R (R Z3101 u122 122) u128 128)⟩,⟨Z700,Z1524,Z2271,Z3390⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,Z946,Z1765,Z2548⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,(R u21 Z1140 21),(R u46 (R u37 Z1914 37) 46),(R u120 Z2837 120)⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,(R Z1339 u122 122),(R u46 Z2124 46),(R Z3155 u117 117)⟩,⟨(R u15 Z743 15),Z1545,(R u46 Z2333 46),Z3498⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R (R Z1011 u28 28) u148 148),Z1801,Z2610⟩,⟨⟨Z459,(R (R Z4055 u27 27) u91 91),Z459,Z459⟩,Z1193,(R u37 Z1974 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z603,Z1447,Z2198,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z788,Z1588,(R u46 Z2354 46),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,(R u1 Z5 1),(R u1 Z5 1)⟩,Z793,Z1609,Z2387⟩,⟨⟨Z174,Z3907,Z174,Z174⟩,Z1017,(R Z1812 u97 97),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z466,(R (R Z4063 u27 27) u91 91),Z466,Z466⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨Z612,(R u21 Z1458 21),Z2217,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z824 u79 79),(R Z1655 u128 128),Z2414⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,(R u85 Z1060 85),Z1845,Z2662⟩,⟨⟨Z488,Z4111,Z488,Z488⟩,(R u57 Z1245 57),Z2046,(R u121 Z3026 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1507,Z2260,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,Z924,Z1750,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z364,Z3959,Z364,Z364⟩,(R u85 Z1107 85),(R u101 Z1889 101),Z2797⟩,⟨⟨Z507,Z4133,Z507,Z507⟩,Z1315,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨(R Z722 u110 110),Z1532,(R u46 (R u37 Z2281 37) 46),Z3420⟩⟩,⟨⟨⟨Z151,Z3823,Z151,Z151⟩,Z972,Z1775,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨Z567,Z1434,(R (R Z2164 u110 110) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z749 15) u143 143),Z1551,(R u46 Z2341 46),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2391 15)⟩,⟨⟨Z178,Z3911,Z178,Z178⟩,Z1026,(R Z1817 u97 97),(R Z2642 u116 116)⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,(R u120 Z1217 120),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z616,(R Z1470 u157 157),Z2221,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,Z896,Z1712,(R Z2432 u79 79)⟩,⟨⟨(R Z296 u69 69),Z3939,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,Z1859,Z2770⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,(R u121 Z1271 121),Z2050,(R u121 Z3037 121)⟩,⟨(R u46 Z678 46),Z1514,Z2264,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,Z929,Z1755,Z2488⟩,⟨⟨(R Z377 u136 136),Z4019,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1112 85),Z1905,Z2806⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,Z1325,(R u121 Z2093 121),(R Z3129 u53 53)⟩,⟨(R u15 Z729 15),Z1538,(R u37 Z2290 37),Z3471⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,Z989,(R Z1788 u33 33),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z437 65),Z4043,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),(R u37 Z1960 37),Z2852⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1438,(R (R Z2169 u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u15 Z781 15),(R u15 Z1561 15),(R u46 Z2345 46),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2398 15)⟩,⟨⟨Z184,Z3922,Z184,Z184⟩,(R Z1038 u116 116),Z1822,Z2646⟩,⟨⟨Z476,Z4076,Z476,Z476⟩,Z1222,Z2029,(R u121 Z2938 121)⟩,⟨(R u15 Z621 15),(R u85 Z1487 85),Z2252,Z3321⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,Z901,Z1727,(R u46 Z2439 46)⟩,⟨⟨(R Z323 u5 5),Z3946,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1081 21),(R Z1867 u116 116),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z499,Z4122,Z499,Z499⟩,Z1293,(R u120 Z2054 120),Z3088⟩,⟨(R u46 Z690 46),Z1518,Z2268,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R Z1761 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z403,Z4026,Z403,Z403⟩,(R u21 Z1131 21),(R u46 (R u37 Z1910 37) 46),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u15 Z525 15),Z4151,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1336 u122 122),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u15 Z734 15),Z1542,(R Z2325 u110 110),Z3493⟩⟩,⟨⟨⟨Z160,Z3872,Z160,Z160⟩,Z1001,Z1798,Z2594⟩,⟨⟨(R u65 Z449 65),(R (R Z4050 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,(R u37 Z1970 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z598,(R Z1442 u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u15 Z785 15),(R u15 Z1573 15),(R u46 Z2349 46),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1644,(R u15 Z2402 15)⟩,⟨⟨Z189,Z3928,Z189,Z189⟩,(R u21 Z1044 21),(R (R Z1839 u44 44) u164 164),Z2655⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,(R u120 Z1226 120),Z2042,(R u121 Z2942 121)⟩,⟨Z650,Z1501,Z2256,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3703,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z908 u17 17),(R Z1734 u33 33),Z2468⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3952,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1103 85),(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2059,(R (R Z3102 u116 116) u122 122)⟩,⟨Z709,Z1525,Z2272,Z3412⟩⟩,⟨⟨⟨Z146,Z3817,Z146,Z146⟩,(R (R Z957 u17 17) u27 27),Z1770,Z2551⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4167,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R Z1340 u122 122),(R u46 Z2135 46),Z3158⟩,⟨(R (R u15 Z745 15) u143 143),Z1546,(R u46 Z2335 46),Z3500⟩⟩,⟨⟨⟨Z164,Z3901,Z164,Z164⟩,(R (R Z1013 u28 28) u148 148),Z1808,Z2613⟩,⟨⟨Z460,(R (R Z4056 u27 27) u91 91),Z460,Z460⟩,Z1194,(R Z1983 u167 167),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z604,(R u21 Z1449 21),Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z789,(R (R Z1600 u79 79) u91 91),Z2382,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,Z794,Z1614,Z2388⟩,⟨⟨Z175,Z3908,Z175,Z175⟩,Z1018,(R Z1813 u97 97),Z2636⟩,⟨⟨Z469,(R (R Z4064 u27 27) u91 91),Z469,Z469⟩,Z1213,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨Z613,(R u21 Z1462 21),Z2218,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z825 u79 79),(R Z1656 u128 128),Z2416⟩,⟨⟨Z288,Z3933,Z288,Z288⟩,(R u85 Z1062 85),Z1846,Z2663⟩,⟨⟨Z489,Z4112,Z489,Z489⟩,(R u57 Z1254 57),(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1511,Z2261,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,Z925,Z1752,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z370,Z3960,Z370,Z370⟩,(R u85 Z1108 85),(R u101 Z1891 101),Z2798⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,Z1317,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨(R Z723 u110 110),Z1533,(R u46 (R u37 Z2284 37) 46),Z3445⟩⟩,⟨⟨⟨Z152,Z3824,Z152,Z152⟩,Z981,Z1782,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1157 85),(R Z1957 u110 110),Z2849⟩,⟨Z576,Z1435,(R (R Z2166 u110 110) u122 122),Z3193⟩,⟨Z777,Z1553,(R u46 Z2342 46),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,Z803,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2392 15)⟩,⟨⟨Z181,Z3916,Z181,Z181⟩,Z1027,Z1818,(R Z2643 u116 116)⟩,⟨⟨Z473,Z4070,Z473,Z473⟩,(R u120 Z1218 120),Z2016,(R u121 Z2935 121)⟩,⟨Z617,(R u85 Z1475 85),Z2222,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,Z897,Z1723,(R Z2434 u79 79)⟩,⟨⟨(R Z298 u69 69),Z3943,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),Z1862,Z2771⟩,⟨⟨Z496,Z4116,Z496,Z496⟩,(R u121 Z1280 121),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨(R u46 Z684 46),Z1515,Z2265,Z3376⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z930 u81 81),Z1756,(R u57 Z2490 57)⟩,⟨⟨(R Z378 u136 136),Z4022,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1128,(R u37 Z1906 37),Z2823⟩,⟨⟨(R u15 Z517 15),Z4141,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1326,(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨(R u15 Z730 15),Z1539,(R u101 Z2313 101),Z3475⟩⟩,⟨⟨⟨Z157,Z3868,Z157,Z157⟩,Z990,(R Z1791 u33 33),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z440 65),Z4047,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1169 85),(R u37 Z1961 37),(R Z2858 u117 117)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1439,Z2170,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u15 Z782 15),Z1562,(R u46 Z2346 46),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,Z1633,Z2399⟩,⟨⟨Z185,Z3923,Z185,Z185⟩,(R Z1039 u116 116),Z1824,Z2649⟩,⟨⟨Z477,Z4077,Z477,Z477⟩,(R u120 Z1223 120),(R Z2032 u56 56),(R u121 Z2939 121)⟩,⟨(R u15 Z622 15),(R u85 Z1490 85),Z2253,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,Z1728,Z2444⟩,⟨⟨Z332,Z3949,Z332,Z332⟩,(R u21 Z1083 21),(R Z1868 u116 116),(R u120 Z2790 120)⟩,⟨⟨Z500,Z4123,Z500,Z500⟩,Z1294,Z2055,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R Z692 u142 142),Z1519,Z2269,Z3386⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,Z942,(R Z1762 u97 97),Z2541⟩,⟨⟨Z404,Z4027,Z404,Z404⟩,(R u21 Z1132 21),(R u37 Z1911 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u15 Z530 15),Z4152,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1337 u122 122),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R u15 Z735 15),Z1543,(R u46 Z2330 46),Z3495⟩⟩,⟨⟨⟨Z161,Z3895,Z161,Z161⟩,Z1008,Z1799,Z2600⟩,⟨⟨(R u65 Z450 65),(R (R Z4053 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1188,(R u37 Z1971 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z600,(R Z1444 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z786 15),(R Z1575 u27 27),(R u46 Z2351 46),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1646,Z2409⟩,⟨⟨Z191,Z3929,Z191,Z191⟩,(R u21 Z1046 21),(R (R Z1842 u44 44) u164 164),Z2656⟩,⟨⟨Z481,Z4105,Z481,Z481⟩,(R u120 Z1227 120),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨Z651,Z1503,Z2257,Z3327⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,Z920,(R Z1735 u33 33),Z2479⟩,⟨⟨Z354,Z3953,Z354,Z354⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u120 Z2794 120)⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2064,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨Z714,Z1527,Z2274,Z3413⟩⟩,⟨⟨⟨Z147,Z3818,Z147,Z147⟩,(R (R Z962 u17 17) u27 27),Z1771,Z2560⟩,⟨⟨(R u1 Z411 1),(R (R Z4034 u27 27) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨(R (R Z564 u79 79) u91 91),Z1431,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u46 Z3166 46)⟩,⟨(R (R u15 Z746 15) u143 143),Z1547,(R u46 Z2336 46),Z3501⟩⟩,⟨⟨⟨Z165,(R (R Z3902 u27 27) u91 91),Z165,Z165⟩,(R (R Z1014 u28 28) u148 148),Z1809,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z462,(R (R Z4057 u27 27) u91 91),Z462,Z462⟩,Z1196,(R u101 Z1985 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z606,(R u21 Z1452 21),Z2203,(R (R Z3237 u59 59) u191 191)⟩,⟨Z790,(R (R Z1605 u79 79) u91 91),Z2383,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3604,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z795,Z1620,(R u15 Z2389 15)⟩,⟨⟨Z176,Z3909,Z176,Z176⟩,Z1020,(R Z1814 u97 97),Z2639⟩,⟨⟨Z470,Z4067,Z470,Z470⟩,(R u120 Z1215 120),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨Z614,(R u21 Z1464 21),Z2219,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R Z1657 u128 128),Z2420⟩,⟨⟨Z289,Z3937,Z289,Z289⟩,(R u85 Z1066 85),Z1849,Z2667⟩,⟨⟨Z491,Z4113,Z491,Z491⟩,(R (R Z1256 u17 17) u27 27),Z2048,(R u121 Z3028 121)⟩,⟨Z671,Z1512,Z2262,Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,Z1753,(R Z2486 u128 128)⟩,⟨⟨(R Z375 u136 136),Z4017,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z2799⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1319,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R u15 Z725 15),Z1536,(R u46 (R u37 Z2285 37) 46),Z3446⟩⟩,⟨⟨⟨Z153,Z3825,Z153,Z153⟩,(R (R Z983 u81 81) u91 91),Z1785,Z2586⟩,⟨⟨(R Z429 u137 137),Z4041,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1159 85),Z1958,Z2850⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1436,(R Z2167 u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u15 Z778 15),(R u15 Z1556 15),(R u46 Z2343 46),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3632,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,(R (R Z1630 u64 64) u160 160),Z2394⟩,⟨⟨Z182,Z3917,Z182,Z182⟩,Z1036,Z1819,(R Z2644 u116 116)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,Z1219,Z2020,(R u121 Z2936 121)⟩,⟨Z618,(R u85 Z1481 85),Z2250,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,Z898,Z1724,Z2435⟩,⟨⟨(R u15 Z308 15),Z3944,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1078 21),(R Z1865 u116 116),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨Z497,Z4117,Z497,Z497⟩,(R (R Z1282 u81 81) u91 91),Z2052,(R Z3050 u91 91)⟩,⟨(R u46 Z687 46),Z1516,Z2266,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z932 u81 81),Z1758,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z379 u136 136),Z4024,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1129,(R u46 (R u37 Z1907 37) 46),Z2824⟩,⟨⟨(R u15 Z519 15),Z4146,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1328,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u15 Z731 15),Z1540,(R u101 Z2317 101),Z3488⟩⟩,⟨⟨⟨Z158,Z3870,Z158,Z158⟩,Z992,Z1796,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),(R u37 Z1962 37),(R u120 Z2888 120)⟩,⟨Z592,Z1440,Z2188,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u15 Z783 15),(R u15 Z1563 15),(R u46 Z2347 46),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,Z818,Z1635,(R u15 Z2400 15)⟩,⟨⟨Z186,(R (R Z3924 u27 27) u91 91),Z186,Z186⟩,(R Z1040 u116 116),Z1825,Z2650⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u120 Z1224 120),(R Z2034 u56 56),(R u121 Z2940 121)⟩,⟨(R u15 Z634 15),(R u85 Z1493 85),Z2254,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z904 u17 17),Z1729,(R u46 Z2450 46)⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,(R u21 Z1085 21),(R Z1869 u116 116),(R u120 Z2791 120)⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,Z1296,(R u120 Z2056 120),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨Z698,Z1521,Z2270,Z3388⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,Z943,(R Z1763 u97 97),Z2547⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,(R u21 Z1133 21),(R u46 (R u37 Z1913 37) 46),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R Z1338 u122 122),Z2117,(R u121 Z3150 121)⟩,⟨(R u15 Z741 15),Z1544,(R u46 Z2332 46),Z3496⟩⟩,⟨⟨⟨Z162,Z3896,Z162,Z162⟩,(R (R Z1010 u28 28) u148 148),Z1800,Z2606⟩,⟨⟨Z455,(R (R Z4054 u27 27) u91 91),Z455,Z455⟩,Z1190,(R u37 Z1972 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z602,(R Z1445 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z787 15),Z1583,(R u46 Z2353 46),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,Z1653,Z2411⟩,⟨⟨(R Z272 u5 5),Z3930,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1050 21),(R (R Z1843 u44 44) u164 164),Z2657⟩,⟨⟨Z484,Z4106,Z484,Z484⟩,(R u120 Z1228 120),Z2044,(R u121 Z2944 121)⟩,⟨Z654,Z1504,Z2258,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3743,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R Z1737 u33 33),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z359,Z3954,Z359,Z359⟩,(R u85 Z1105 85),(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z3105⟩,⟨(R Z719 u110 110),Z1529,Z2276,Z3415⟩⟩,⟨⟨⟨Z149,Z3820,Z149,Z149⟩,Z968,Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z414 1),Z4035,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u120 Z2840 120)⟩,⟨Z565,Z1432,Z2152,(R u46 Z3168 46)⟩,⟨(R (R u15 Z747 15) u143 143),Z1548,(R u46 Z2339 46),Z3505⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,(R (R Z1015 u28 28) u148 148),Z1810,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z463,(R (R Z4058 u27 27) u91 91),Z463,Z463⟩,Z1199,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨Z607,(R u21 Z1455 21),Z2205,Z3257⟩,⟨Z791,Z1606,Z2385,Z3598⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
