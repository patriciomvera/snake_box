import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2680955 : Store4 := (node (node (node (node (node (lf 57349) (lf 123708011454617) (lf 13758931085) (lf 16846119099)) (node (lf 112710479093893) (lf 7315234853) (lf 990910679573102740) (lf 3350935)) (node (lf 117110136283269) (lf 837769598330101906) (lf 123710025195679) (lf 86871887822876)) (node (lf 120407060603027) (lf 4228243487) (lf 13429734148748914294828) (lf 1867876))) (node (node (lf 2508919334607006007301) (lf 125906229436549) (lf 16040714439) (lf 999486)) (node (lf 2951695233922430500872) (lf 11879702695) (lf 123709622493337) (lf 3277139)) (node (lf 30238650327059) (lf 30239925518358) (lf 123709890961569) (lf 105563719991326)) (node (lf 990879889489035404) (lf 35738289045536) (lf 7449927727) (lf 126458870415456))) (node (node (lf 4765048839) (lf 127004935774343) (lf 132506252353741) (lf 3350935)) (node (lf 1220629) (lf 35737416572945) (lf 68725987057755) (lf 3285391)) (node (lf 118209782161559) (lf 12550824091) (lf 130307497435301) (lf 125355600674856)) (node (lf 35736342749209) (lf 125907840311429) (lf 1153054011731837104) (lf 35736342749209))) (node (node (lf 9740061023700435124228) (lf 792726454291169416) (lf 14698602707) (lf 3162407)) (node (lf 83418980840616371454885892) (lf 132504104607913) (lf 123709890977949) (lf 126453501706256)) (node (lf 17593863929864) (lf 95507501207548606221221916) (lf 1108016365720617126) (lf 123157516910646)) (node (lf 88521357631633) (lf 745551) (lf 2056371) (lf 88521357631633)))) (node (node (node (lf 1106053) (lf 29139809902597) (lf 1695823) (lf 68727664902204)) (node (lf 9961593105864873598982) (lf 11611185293) (lf 47834259308566) (lf 3227975)) (node (lf 7822230220957683957892) (lf 32988906012692) (lf 122610245099679) (lf 105563585773596)) (node (lf 981886983818403986) (lf 106115691372719) (lf 139104396091597) (lf 117661971955796))) (node (node (lf 13221568645) (lf 1368103) (lf 16040714383) (lf 141304224555201)) (node (lf 7674638256168252850312) (lf 11745419407) (lf 123159866671256) (lf 3342685)) (node (lf 47832446984199) (lf 135802505322663) (lf 9445746397716005126304) (lf 123155906297886)) (node (lf 122606352326811) (lf 141300197744801) (lf 132507191861423) (lf 131956697071716))) (node (node (lf 11208351879) (lf 127005875298439) (lf 1008921229322190992) (lf 3277077)) (node (lf 29139004465171) (lf 106114751783081) (lf 68725987057749) (lf 3219847)) (node (lf 100615985488007) (lf 35738222026781) (lf 1062975421309026468) (lf 105565196386356)) (node (lf 18143888220177) (lf 1630279) (lf 1153054011597390000) (lf 18143888220177))) (node (node (lf 84122371432581) (lf 385069) (lf 51132995510293) (lf 3162411)) (node (lf 99516339626131) (lf 1466419) (lf 123709890928845) (lf 86871619387416)) (node (lf 119307817394313) (lf 35738356244511) (lf 843817) (lf 138550679928886)) (node (lf 106113677910169) (lf 1794255) (lf 1126035161941164210) (lf 106113677910169)))) (node (node (node (lf 1089541) (lf 99517413531813) (lf 5302181903) (lf 139105067180253)) (node (lf 96217938927759) (lf 1433647) (lf 8191327264458147414166) (lf 3195211)) (node (lf 30238247673875) (lf 12148162724) (lf 1843297) (lf 123155772080156)) (node (lf 51129505521685) (lf 105015642808479) (lf 1080994217999302828) (lf 131955623329876))) (node (node (lf 13221666949) (lf 56628540203047) (lf 53331750412305) (lf 3162371)) (node (lf 3422740499) (lf 8781505959783715618958) (lf 16846135515) (lf 3342691)) (node (lf 87421443301523) (lf 1107986125593821334) (lf 15504023779) (lf 138549069316126)) (node (lf 8191075032088930599054) (lf 1153027620231053472) (lf 1974385) (lf 8191075032088930599054))) (node (node (lf 13356032135) (lf 26940786663461) (lf 6107603027) (lf 3326231)) (node (lf 46731190542357) (lf 132503030849681) (lf 68725718556749) (lf 92368640737296)) (node (lf 6715326495144419672198) (lf 35738221977645) (lf 6912794663) (lf 123157382692916)) (node (lf 53328528777233) (lf 127008023109831) (lf 679987) (lf 53328528777233))) (node (node (lf 684626317392527492) (lf 1532077) (lf 50583239688212) (lf 3309867)) (node (lf 99516339658901) (lf 3959873587) (lf 123709890863261) (lf 1245208)) (node (lf 972861642219094152) (lf 4362592311) (lf 925737) (lf 123158187999296)) (node (lf 123708011454623) (lf 6241755205) (lf 2056315) (lf 123708011454623)))) (node (node (node (lf 2483134469) (lf 125906229469349) (lf 14966989007) (lf 139105000063196)) (node (lf 113811198828687) (lf 4228243495) (lf 9076798001593970114710) (lf 3342667)) (node (lf 47830836387863) (lf 12148048020) (lf 53332488618016) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 1581121) (lf 7584211047) (lf 126458199326806))) (node (node (lf 2617319431) (lf 96218610196615) (lf 12396716465226540220432) (lf 3252619)) (node (lf 10403111059) (lf 62126769446959) (lf 16846119067) (lf 3309933)) (node (lf 100615985504407) (lf 4228358203) (lf 7315693637) (lf 1376296)) (node (lf 18144022470681) (lf 55531042021381) (lf 132507192107185) (lf 18144022470681))) (node (node (lf 22541666164743) (lf 3288670217) (lf 12470404365078758055954) (lf 3195173)) (node (lf 29139004465157) (lf 106114751766673) (lf 105180088500219139439820828) (lf 1179664)) (node (lf 13745439023113) (lf 68723839311917) (lf 1108016365720846534) (lf 105565330604086)) (node (lf 53330676293657) (lf 126458200178887) (lf 2023635) (lf 53330676293657))) (node (node (lf 86321394720901) (lf 3288703013) (lf 990910679573217476) (lf 3277117)) (node (lf 117110136316053) (lf 12148170899) (lf 139103053717661) (lf 125354526933016)) (node (lf 87421711769747) (lf 4228341815) (lf 68727060930637) (lf 138551351017536)) (node (lf 106113677893777) (lf 14832771277) (lf 1007707) (lf 106113677893777))))) (node (node (node (node (lf 155653) (lf 123708011454609) (lf 15906611405) (lf 138555311210682)) (node (lf 112711552966797) (lf 7315365933) (lf 1761367) (lf 3178821)) (node (lf 6641530511650192507012) (lf 1482805) (lf 123710025162959) (lf 92369446043676)) (node (lf 102815008776339) (lf 96111964126363120197550110) (lf 139104396091621) (lf 1884262))) (node (node (lf 9463472261) (lf 810742502202318980) (lf 13893165199) (lf 901182)) (node (lf 6493974569610265067656) (lf 12819243183) (lf 123159866687700) (lf 3178845)) (node (lf 47832446984211) (lf 34088551759894) (lf 9445746397716005191888) (lf 1294366)) (node (lf 1302559) (lf 35738154827808) (lf 13503521126143398363182) (lf 131956428636256))) (node (node (lf 10134560903) (lf 100617059360903) (lf 123709085556881) (lf 3178761)) (node (lf 15944596496403) (lf 62126769446929) (lf 53332555816989) (lf 3342703)) (node (lf 100615985488019) (lf 16845856923) (lf 129757741859012) (lf 126455112319016)) (node (lf 53328528793625) (lf 125908377182341) (lf 1085498367919390896) (lf 53328528793625))) (node (node (lf 84122371432583) (lf 92919873962120) (lf 14430134419) (lf 3211559)) (node (lf 86321931657363) (lf 132503030800529) (lf 139103053766869) (lf 131951059927056)) (node (lf 88520954929301) (lf 95509714830349899919622172) (lf 9076870067985174806694) (lf 125356540198966)) (node (lf 106113677910173) (lf 181425459019852) (lf 1859795) (lf 106113677910173)))) (node (node (node (lf 1204357) (lf 55528894308389) (lf 5436465223) (lf 68727664771132)) (node (lf 87420906365063) (lf 15906218149) (lf 5839044630) (lf 3293511)) (node (lf 7822230220957885309060) (lf 29140413874196) (lf 122609976598687) (lf 1277980)) (node (lf 981886983952621714) (lf 106115691372703) (lf 139104396091565) (lf 123159530176596))) (node (node (lf 11074117765) (lf 30239724216359) (lf 8781650092566125265038) (lf 141303419248833)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 6241869907) (lf 3318163)) (node (lf 84022336846697872777953286) (lf 855784546461073558) (lf 9445746397715736690848) (lf 125354929586206)) (node (lf 87421577519247) (lf 106115624206496) (lf 131407143362735) (lf 131956831289446))) (node (node (lf 13355835527) (lf 819750800968704134) (lf 1080978823360118928) (lf 3162391)) (node (lf 46732801122323) (lf 132503030849705) (lf 53332555767837) (lf 83572547584016)) (node (lf 118208171532423) (lf 68723839311931) (lf 129757741613220) (lf 1474612)) (node (lf 35736342732825) (lf 56630687948871) (lf 1007699) (lf 35736342732825))) (node (node (lf 92918464454789) (lf 483373) (lf 50583239802948) (lf 3195179)) (node (lf 117108525670547) (lf 3691421747) (lf 139103322218709) (lf 92369177608216)) (node (lf 720660063086346376) (lf 4362592315) (lf 925797) (lf 1572928)) (node (lf 123705863954585) (lf 14631420108) (lf 16577781975) (lf 123705863954585)))) (node (node (node (lf 1409359877) (lf 95119098552453) (lf 7449731087) (lf 1153060609606910172)) (node (lf 113810124972175) (lf 3288719399) (lf 9076798002144061571222) (lf 3244363)) (node (lf 47830433718291) (lf 12148162708) (lf 6510313552) (lf 125354795368476)) (node (lf 86322065875085) (lf 864796144299327662) (lf 1135039063399170220) (lf 138552693194836))) (node (node (lf 13221798021) (lf 56628540137479) (lf 62128917192781) (lf 3187075)) (node (lf 10134659219) (lf 1450033) (lf 14832853147) (lf 3228009)) (node (lf 100615582834835) (lf 1107989974220062870) (lf 15436906723) (lf 98967321215016)) (node (lf 8191210140627843104918) (lf 140750441808032) (lf 7584211053) (lf 8191210140627843104918))) (node (node (lf 7305658333200028598407) (lf 22542605918217) (lf 5704933395) (lf 3293467)) (node (lf 29138736029701) (lf 106114751766697) (lf 51132995575837) (lf 98965710602256)) (node (lf 7896026205551422750854) (lf 35738221977629) (lf 56631493189671) (lf 125356405981236)) (node (lf 53330676293661) (lf 118211393151111) (lf 67076786634802) (lf 53330676293661))) (node (node (lf 756683911430455428) (lf 1532079) (lf 121510599237781) (lf 3326251)) (node (lf 117108525703317) (lf 3691405331) (lf 139103322218653) (lf 116558433779736)) (node (lf 972865490711134344) (lf 35738356146207) (lf 1621357445350457384) (lf 125357211287616)) (node (lf 88521223381137) (lf 7315497029) (lf 1024123) (lf 88521223381137)))) (node (node (node (lf 2483200005) (lf 125905424130181) (lf 16040730831) (lf 140754468831452)) (node (lf 783713206245908614) (lf 7449468967) (lf 123709622509781) (lf 3178833)) (node (lf 30238247673863) (lf 1499191) (lf 123710025212065) (lf 92369580261406)) (node (lf 990879889489084564) (lf 35738356260897) (lf 7584211023) (lf 131955757547606))) (node (node (lf 4764803079) (lf 127005338443943) (lf 132506252353743) (lf 3260675)) (node (lf 12013723795) (lf 35737416605737) (lf 9224371956933029675162) (lf 3342701)) (node (lf 118208171548823) (lf 4094124083) (lf 7315693605) (lf 116559507521576)) (node (lf 35736342749213) (lf 1459221259950268420) (lf 141303419363537) (lf 35736342749213))) (node (node (lf 13745036271621) (lf 216195324652584968) (lf 14430150867) (lf 3227941)) (node (lf 46732801187861) (lf 132504104607917) (lf 105181121517887267174711324) (lf 116557896908816)) (node (lf 17593863946260) (lf 68723839311901) (lf 1108016365720846502) (lf 1490998)) (node (lf 53330676293649) (lf 117661570228358) (lf 2023603) (lf 53330676293649))) (node (node (lf 95118293082253) (lf 4094042157) (lf 990910679573217428) (lf 3211583)) (node (lf 99516339626117) (lf 12550856883) (lf 139103053652125) (lf 126454038577176)) (node (lf 102815008792731) (lf 4228341791) (lf 68727060930605) (lf 1736788)) (node (lf 123708011454621) (lf 15906513101) (lf 1007675) (lf 123708011454621))))) (node (node (node (node (lf 155655) (lf 1351717) (lf 14832738445) (lf 2072701)) (node (lf 918828891648401540) (lf 11879686309) (lf 5839142982) (lf 3227973)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 123710025162911) (lf 98966515908636)) (node (lf 981871590655615122) (lf 106115691405495) (lf 132507057823949) (lf 1966192))) (node (node (lf 10000343173) (lf 1026915284316102788) (lf 16040845519) (lf 141304224686305)) (node (lf 7674566190327676371080) (lf 16040468655) (lf 119311374647448) (lf 3277149)) (node (lf 30238650327047) (lf 105015642841239) (lf 8302034753247350751392) (lf 116558836432926)) (node (lf 34636831121435) (lf 106115691323553) (lf 132507192058063) (lf 138553498501216))) (node (node (lf 11208302727) (lf 127005875364007) (lf 132505178579089) (lf 3293455)) (node (lf 29138736029715) (lf 91882494649641645491191848) (lf 68725718605909) (lf 3252619)) (node (lf 118208171532435) (lf 1126004372998078618) (lf 129757741858980) (lf 131952670539816)) (node (lf 35736342749201) (lf 116561924366468) (lf 9445818464107209818288) (lf 35736342749201))) (node (node (lf 92918464454791) (lf 96768366002312) (lf 14698569875) (lf 3227943)) (node (lf 99516071190675) (lf 132504104607889) (lf 121510733455517) (lf 138548129792016)) (node (lf 88520954929289) (lf 95509714816837451367415836) (lf 843877) (lf 126456051843126)) (node (lf 123705863954589) (lf 1695949) (lf 1859763) (lf 123705863954589)))) (node (node (node (lf 1204359) (lf 55528894275589) (lf 7449747535) (lf 563017030879117372)) (node (lf 96216999387271) (lf 15906218125) (lf 122609976533143) (lf 3342663)) (node (lf 1237015) (lf 270245118056103956) (lf 1008928926708973774) (lf 116558702215196)) (node (lf 1286173) (lf 106115691307167) (lf 139104127590605) (lf 125358553464916))) (node (node (lf 13221601413) (lf 30239321546759) (lf 1712209) (lf 141304157569248)) (node (lf 1543675923) (lf 16040583343) (lf 549489738181656602) (lf 3228003)) (node (lf 84023517438318590189256710) (lf 1107989974220161190) (lf 9445746396616225063072) (lf 126454441230366)) (node (lf 105014032031887) (lf 140750441922736) (lf 131957436039342) (lf 138553901154406))) (node (node (lf 11208417415) (lf 1035927981531652230) (lf 1728595) (lf 3211543)) (node (lf 15944596496389) (lf 106114751783057) (lf 68725987057741) (lf 85771570872336)) (node (lf 118209782210711) (lf 33539064504349) (lf 1892455) (lf 116560312827956)) (node (lf 53328528777241) (lf 56630687883271) (lf 1007667) (lf 53328528777241))) (node (node (lf 92919001325701) (lf 163831125229612) (lf 50583239802900) (lf 3244331)) (node (lf 117110136283283) (lf 3959857203) (lf 123709890928797) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 7584129065) (lf 116561118134336)) (node (lf 106113677910161) (lf 6241787981) (lf 16577781943) (lf 106113677910161)))) (node (node (node (lf 2483101701) (lf 125905692598437) (lf 495439944778039310) (lf 140754468946156)) (node (lf 96217938911367) (lf 4228259887) (lf 9076770979996205891734) (lf 3260747)) (node (lf 17044108140551) (lf 99517749035156) (lf 6510313504) (lf 126454307012636)) (node (lf 121506572230797) (lf 864796144299262110) (lf 1135037413527748780) (lf 123159664394326))) (node (node (lf 1105927) (lf 10847144907794660253702) (lf 53331750395921) (lf 3195139)) (node (lf 12013707411) (lf 35737416622121) (lf 16846151899) (lf 3342697)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 1876069) (lf 100066832859176)) (node (lf 8191210140627843072142) (lf 1613893) (lf 62129856946257) (lf 8191210140627843072142))) (node (node (lf 1122313) (lf 2751782949) (lf 6107619411) (lf 3293473)) (node (lf 46730922074117) (lf 97318390276241) (lf 68725718556701) (lf 100065222246416)) (node (lf 1253401) (lf 68723839311925) (lf 61029808136231) (lf 126455917625396)) (node (lf 35736342700049) (lf 127007486173319) (lf 2056439) (lf 35736342700049))) (node (node (lf 756688309476966532) (lf 12483674284) (lf 119311307415701) (lf 3178801)) (node (lf 99516071190661) (lf 12282405043) (lf 139103053717709) (lf 117657945423896)) (node (lf 972865490711117960) (lf 4362592303) (lf 1941613) (lf 126456722931776)) (node (lf 106113677893785) (lf 7315628109) (lf 8389615707) (lf 106113677893785)))) (node (node (node (lf 4630683653) (lf 99517413499013) (lf 14027448463) (lf 999534)) (node (lf 927837190414786694) (lf 4228243471) (lf 119311441764505) (lf 3293521)) (node (lf 47830433718279) (lf 34088551858214) (lf 123710025179297) (lf 98966650126366)) (node (lf 990879889489084556) (lf 35738289143856) (lf 7584210991) (lf 138552827412566))) (node (node (lf 2617434119) (lf 100616656707719) (lf 123709085573265) (lf 3293443)) (node (lf 12013756563) (lf 35737416605713) (lf 1810525) (lf 3211631)) (node (lf 100615582834823) (lf 12819325083) (lf 6778560549) (lf 117659019165736)) (node (lf 53328528793629) (lf 125908377247941) (lf 132507191877809) (lf 53328528793629))) (node (node (lf 22541666164741) (lf 792726454291169416) (lf 14698586323) (lf 3309861)) (node (lf 46732801122309) (lf 132503030833297) (lf 123709890978005) (lf 117657408552976)) (node (lf 13745371906056) (lf 68723570810925) (lf 1071983720075411622) (lf 116560447045686)) (node (lf 87046201075363972919820304) (lf 126457663250566) (lf 2056419) (lf 87046201075363972919820304))) (node (node (lf 112710479126669) (lf 7315267629) (lf 972894631594852500) (lf 3309887)) (node (lf 117108525670533) (lf 12282388627) (lf 8265136760400524181660) (lf 131951596797976)) (node (lf 120407194837147) (lf 4228309039) (lf 68726792429645) (lf 1753174)) (node (lf 106113677861009) (lf 14832738501) (lf 16980599003) (lf 106113677861009))))) (node (node (node (node (lf 141838207991812) (lf 29140078370853) (lf 15906480269) (lf 68727664902236)) (node (lf 918828892453707908) (lf 15906250925) (lf 5839142934) (lf 3293509)) (node (lf 7822230220957885309074) (lf 32988906012708) (lf 123710025097375) (lf 100066027552796)) (node (lf 981886983952629915) (lf 106115691405471) (lf 132507057823917) (lf 2064508))) (node (node (lf 11074084997) (lf 1026919682631049348) (lf 14966972559) (lf 141304224686273)) (node (lf 7674638256168252850316) (lf 12819226791) (lf 123159866687640) (lf 3293533)) (node (lf 47832447049751) (lf 105015642742935) (lf 9445746397716005191840) (lf 117658348077086)) (node (lf 105014166282395) (lf 141300197744817) (lf 132507192058031) (lf 126459138850916))) (node (node (lf 13355786375) (lf 127005338427527) (lf 132506252353681) (lf 3178773)) (node (lf 46730922074131) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3187075)) (node (lf 118209782145171) (lf 35738222026805) (lf 125909249589412) (lf 100067638165556)) (node (lf 53330676293663) (lf 125358017388676) (lf 1153054011731607728) (lf 53330676293663))) (node (node (lf 92919001325703) (lf 96768365985928) (lf 1744981) (lf 3309863)) (node (lf 117108257235091) (lf 8855234388183685070992) (lf 139103053766813) (lf 85772107743256)) (node (lf 88520954912905) (lf 1564735) (lf 925799) (lf 131953610063926)) (node (lf 88521357598865) (lf 1794253) (lf 1728691) (lf 88521357598865)))) (node (node (node (lf 9798992004) (lf 10773348923201055662084) (lf 7449731143) (lf 68726725247036)) (node (lf 113809185431687) (lf 1062946280693858444) (lf 9076798002144061571270) (lf 3162443)) (node (lf 17044108140563) (lf 32988905898004) (lf 1008928926708908190) (lf 117658213859356)) (node (lf 33537319477269) (lf 105015911309471) (lf 139104127590573) (lf 126458065109076))) (node (node (lf 11074183301) (lf 30239724199943) (lf 62128917192783) (lf 141303352131776)) (node (lf 5570207763) (lf 16040452239) (lf 14967087323) (lf 3309923)) (node (lf 84023517546408279781031942) (lf 1107989974220161174) (lf 194620404039779) (lf 131951999451166)) (node (lf 7010483411371519295630) (lf 140750441922720) (lf 131407076245678) (lf 138554572243056))) (node (node (lf 13355901063) (lf 1384489) (lf 5839167571) (lf 3277079)) (node (lf 29139004497941) (lf 132504104607919) (lf 68725987057693) (lf 86871082516496)) (node (lf 118209782145159) (lf 68723570860085) (lf 7449927751) (lf 117659824472116)) (node (lf 35736342732817) (lf 1468229558850871302) (lf 811091) (lf 35736342732817))) (node (node (lf 92919001391241) (lf 1433773) (lf 46734747664404) (lf 3260715)) (node (lf 86321931657349) (lf 3557187603) (lf 139103322218701) (lf 105563317338136)) (node (lf 972865490711134356) (lf 35738356211743) (lf 827433) (lf 117660629778496)) (node (lf 123705863954577) (lf 7315529805) (lf 16577650871) (lf 123705863954577)))) (node (node (node (lf 4630585349) (lf 99517145063557) (lf 14027448519) (lf 140754468946140)) (node (lf 113810124955783) (lf 7449485359) (lf 9076798002144061472918) (lf 3293515)) (node (lf 30238650343447) (lf 99517749035156) (lf 6510215200) (lf 131951865233436)) (node (lf 720662262378037388) (lf 860289795624386718) (lf 1957999) (lf 125358687682646))) (node (node (lf 1543577607) (lf 100617059377319) (lf 62128917192721) (lf 3227907)) (node (lf 14161191059) (lf 35737416622097) (lf 14967070875) (lf 3178861)) (node (lf 87421443301511) (lf 1531963) (lf 6778806309) (lf 105564391079976)) (node (lf 1318945) (lf 46734412128261) (lf 62129856946225) (lf 1318945))) (node (node (lf 13745036271623) (lf 26940786647049) (lf 5839151123) (lf 3178789)) (node (lf 46732801155093) (lf 132503030833321) (lf 68725718491165) (lf 105562780467216)) (node (lf 18143619768341) (lf 35738221912093) (lf 131407143297191) (lf 131953475846196)) (node (lf 53328528744465) (lf 127008023044231) (lf 2023651) (lf 53328528744465))) (node (node (lf 1155085) (lf 1417261) (lf 121510330671253) (lf 3178813)) (node (lf 117108257235077) (lf 12550840499) (lf 121510330736797) (lf 123155503644696)) (node (lf 10404224882845128286226) (lf 4362592287) (lf 68727060930661) (lf 131954281152576)) (node (lf 123705863938201) (lf 14027432133) (lf 8389615675) (lf 123705863938201)))) (node (node (node (lf 4630814725) (lf 125906229502117) (lf 14966972615) (lf 8188182590)) (node (lf 927837191354310790) (lf 7449600047) (lf 123709622509721) (lf 3227987)) (node (lf 47832447000599) (lf 34088551858198) (lf 141302345490593) (lf 100066161770526)) (node (lf 990878240020267148) (lf 35738289143840) (lf 7449927759) (lf 125359358771296))) (node (node (lf 4764917767) (lf 127005875314855) (lf 132505178595473) (lf 3326211)) (node (lf 7748434236364146507923) (lf 62126769446957) (lf 53332555817045) (lf 3244399)) (node (lf 118207768879239) (lf 16845889723) (lf 59930162274341) (lf 123156577386536)) (node (lf 18144022437905) (lf 117111747289221) (lf 1153054011731837136) (lf 18144022437905))) (node (node (lf 22541666230281) (lf 96768366002340) (lf 14295916691) (lf 3326245)) (node (lf 83418980732527781374738436) (lf 106114751733905) (lf 139103322218715) (lf 123154966773776)) (node (lf 17593863946248) (lf 68723570810909) (lf 1108012517094375590) (lf 117659958689846)) (node (lf 88521357631641) (lf 745549) (lf 2056403) (lf 88521357631641))) (node (node (lf 95118293049477) (lf 4094009381) (lf 990909030104334484) (lf 3326271)) (node (lf 117110136348821) (lf 12550824083) (lf 123710025195735) (lf 138548666662936)) (node (lf 102814874558611) (lf 4228309023) (lf 68726792429613) (lf 1835104)) (node (lf 123705863905425) (lf 15906480325) (lf 16980598971) (lf 123705863905425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec60dd836f073d 0x1ece3b285670ecd 0xcae19585db0665 0xcce07d821d0631) (w 0xc623dac2f5065d 0x17cc31047b7842e 0x121a3ddc37f0f73 0xa240cb47bd889e)) (q (w 0x1efe2e586208513 0xc223e0c4010109 0x1f1617587c381ae 0xc723e3c0d702b5) (w 0x83c136837d0456 0x18cc31c86570cda 0x1f2600386310c6e 0x1f2e2ed85e50ab5))) (q (q (w 0xf1a3e6c11f02b5 0x11e423d85830062 0x1f3e22e85fd0c26 0x18843e8c5cd063d) (w 0x1f562e884868fa7 0xc7a3ebc0eb001d 0x1f6e09387d985d6 0xe4e17f82fd0725)) (q (w 0x3a3eec44f08d9 0x182a3efc0e501ea 0x4dc00747e18be6 0x49c24347e38262) (w 0x176424b47e5889e 0x33c18444918922 0x1f9e08c848a892f 0x1e443c985830f19)))) (q (q (q (w 0x1fae0f581728fd3 0xe1e1c3838d04e9 0x1a421c6c1e902e5 0x7a439446918d92) (w 0x1dea3f6c1730402 0x1df23f7c77f0942 0x1dc23f8c77f093e 0x7ac39047ed8fda)) (q (w 0x1fb60b987ed0402 0x18723f9c5ef065d 0x1fde20987f58be6 0x12143fcc5cb0c39) (w 0x1ff62f9861e8ff7 0x17cc3ffc3710c41 0x200e2b2879e9003 0x4aa402c1f50e01))) (q (q (w 0x77c0d748078c9a 0x202e10882749013 0x9d2406c5db0625 0xbac185480f85a6) (w 0x204e1b883a09023 0x187240ac2e10765 0x3e43a548178b9a 0x186a40dc77b1033)) (q (w 0x178430a481d8b06 0x19c43558696903f 0xcc2410c26d07c6 0xbe41894823847a) (w 0x3a413c0ed104b 0x104c3fd482981da 0x190433944118822 0x116c23d441384da))))) (q (q (q (q (w 0x1fee11e832a8ce7 0x9d2415c23d00a5 0x13e423d482d8bfe 0x139427b83ea905f) (w 0x20ce17a83129063 0x9d2328c6410ca1 0x162430d4835850a 0x1be241cc4fb106f)) (q (w 0x143a41dc6fd0ad6 0x8dc195483d896e 0xb4c1088266907f 0x210e26486fe9083) (w 0x21163a882010e91 0x185a423c2e104cd 0x113c237451f8a3e 0x212e0fb816c9093))) (q (q (w 0x1882426c5050921 0x179c198484f8bf2 0x173431048518bb2 0x21562fe84ba90a7) (w 0x9b242bc5d108dd 0x90413246718ce2 0x11940c084ba90b3 0x216e2cb86228303)) (q (w 0x121a42ec2e10b8d 0x4d4007485f8f7e 0x1f8c3934861827e 0x17bc198486390c2) (w 0x4f4099800e90cb 0x21a6170826490cf 0x20a2435c1f50765 0xdc41cf48298202)))) (q (q (q (w 0x21be175830890db 0x1822438c4cf0c15 0x17343ff48738be6 0x21d61b8831c8fff) (w 0x3bc43bc0e3001d 0x21ee077817490f3 0x6bc20f84b70a19 0x18042f4450d836a)) (q (w 0x21f60e386e88c03 0x168c1f186910d79 0x71c1bb83a08d23 0x1a4c362863690ff) (w 0xc1a440c3e3000e 0x1b14349488385d6 0x221e17a8314910b 0x22260be84e70975))) (q (q (w 0x18fa445c2eb0639 0xbdc188463f8c82 0x11ac1da85428c83 0x20960748824911b) (w 0x223e1b385f10c41 0x20ca448c2fb04e9 0x17cc303489381f6 0x225e1b8888a912b)) (q (w 0x11b244cc5fd0bd1 0xeba44dc4cb01b6 0x78c1d9489d870a 0x2286086815e913f) (w 0x9b2451c5cb08d9 0x18dc31c866d8cda 0x18dc00348a5800e 0xa841d646378c72)))))) (q (q (q (q (q (w 0x17442364639854e 0xec2454c30b114f 0x1652455c2a70542 0x16562e085c707f6) (w 0x57a456c17b0365 0xfdc1e248af80be 0x22ce23086009163 0x170a45ac4130d85)) (q (w 0xfcc30348b78aea 0x22ee448832e9173 0x8fc39c48bd848a 0x1d2a460c75b117f) (w 0x30423848c39066 0x231e17a8310918b 0x17a2464c0d70e95 0x9d445e82fb067e))) (q (q (w 0x8ec13a48cb848a 0x1d2c419875a919b 0x234606b8810919f 0xf12469c21f118d) (w 0xed42a348d587fe 0x173418448d7840a 0x11b42e5860691b3 0x1a4e34983e291b7)) (q (w 0x182a46ec3670755 0x1c2a46fc46b0b96 0x35c18540d181a2 0x238e08b87c691c3) (w 0x151205ec0bd0601 0x73438443018b1e 0x18c400348e583b2 0xe2c1d546318c66)))) (q (q (q (w 0x239e26585148c67 0x122a474c1cd0a29 0xed423548eb821a 0x23be17d834491db) (w 0x22d2478c1190e3d 0x188414f85a306d6 0xbac19048f38c3a 0x23de25e847a91eb)) (q (w 0x23e627a84e307d5 0x3a47dc029001d 0xf0c2a348fd88be 0x24062e8848891ff) (w 0xeaa481c0d302c1 0x1441ed490583c6 0x24260bc819a920f 0x2fa485c07b014d))) (q (q (w 0x243e075890d82f2 0x1832488c45f05fa 0x5fc1ca460d8be6 0x4340b5417f82f2) (w 0x244e0be819a872b 0xd7c48ac0db0611 0x1aac34e8438922f 0x24660de85148d3b)) (q (w 0x168a48dc41f07b5 0x116c24948b5916a 0xd0c1a085e8923b 0x1236246891a8687) (w 0x246e2bd835d0c11 0xe8a04ec2a90139 0x172c242491f8582 0x248e22d847c9243))))) (q (q (q (q (w 0x182a492c3770c41 0x27a493c35f09aa 0x2cc08249298552 0x178414283109257) (w 0x1872496c2870c2a 0x140c24745998b32 0x51c2318494925f 0x51c00749318bde)) (q (w 0x126428e84949267 0x24de02f86d8926b 0x152249cc1190e49 0x894188493b876a) (w 0xcc249ec27105ee 0x16b249fc04f00a2 0x168441049418842 0x14c42ad49438b3e))) (q (q (w 0x251e0228172928b 0xb6c167889d04e9 0xb6c1c3489d8766 0x14aa4a4c3af0766) (w 0x140c295494b8a0a 0x1384293494d8876 0x15dc304494f89fe 0x25461e485628aef)) (q (w 0x940b749538b2e 0x3c418c495582e6 0xecc16c838692af 0x2441584959875e) (w 0x185c2f0831292b7 0x11bc25e80c112bb 0x914196495f88d6 0x13ac279810492c3)))) (q (q (q (w 0x9d24b1c6290c2e 0x5ec1a24965870a 0x25a6290849292cf 0xc624b5c49b1239) (w 0x66a012c025004e 0x15a43c1496d82f6 0x25c62c1861492df 0x157a41ac2a31069)) (q (w 0xbdc41a4973808e 0x25d61d983130632 0xc424bbc0f908f9 0x179418a49798bca) (w 0x25de22d897692f7 0x1a4bec3fb0a59 0x17ac2af463f8c7e 0xd9c1d7497f8a62))) (q (q (w 0x15c42b787a89303 0x261612483309307 0x261e3b381270e5d 0xc524c4c0910369) (w 0xa9c198498b8442 0x171a4c6c2f50f6a 0x263413a498f8876 0x1ed24c6c5d50bfe)) (q (w 0x12405149918bda 0x240824993808a 0x13ac23d4995801a 0x26662988558932f) (w 0xcaa4cdc02908f9 0x17cc492499d8716 0x1e1c1ad870a924b 0xf8c4428684933f))))))) (q (q (q (q (q (q (w 0x15c43c246858776 0x25d64ba83ae910b 0x268617a82f902a5 0x24a23e0c02d0f81) (w 0x12404e49298092 0x2761a080bc8093 0xc4a05ec49d12ed 0x17b445e434181e2)) (q (w 0x25660f68958917b 0x232a4bbc4cf1231 0x18f400348cb8bda 0x18d631a80068c7b) (w 0x9b2003c63b000d 0x19ac136463b8cd2 0x9b6337826c8cd3 0xf8a335c68f07c5))) (q (q (w 0x1a5c1f1466f8d2a 0xf8e34c83e28d1f 0x116234ac69f08b1 0x1ab429744598d42) (w 0x1a66358852e8d2f 0x192a297c6af0a5d 0x1b1c330464b8d8e 0x18ee363863a8cc3)) (q (w 0x1962335c6c70cd5 0x1b2431a46598d92 0x19a636486688c6b 0x199232dc6c50cb5) (w 0x1b1434446658d8a 0x1a7e36286b28d13 0x1a5a34ac6c50d29 0x1b0400346978d8a)))) (q (q (q (w 0x9b6360826c800f 0x1912337c6c10cdd 0x1aac32946458d56 0x195635586548ca7) (w 0x1a2a343c6ab0d0d 0x1aac353468b8d56 0x18f6355863c8d43 0x19fa347c6ab0d1d)) (q (w 0x1a0432f467f8d02 0x1a0645e832a8cbf 0x1522353c3e70f9d 0x12f42f1860f0aea) (w 0x1c622a4c48108fa 0x1e02355c35306aa 0xbb445246ad8ade 0xc2410486af85de))) (q (q (w 0x49c18f46b1861e 0x17b42af46b386de 0x185a362c23f0d83 0x1b2623d86c78bbe) (w 0xdfc3ed47cf89d6 0x86417c83148fb7 0x268e1bb839e917b 0xbac35949a586a6)) (q (w 0x1d8c2b58766934f 0x26ae2b587809353 0x26b62b2856b0f55 0x2146428823d001d) (w 0x156a4d7c35b0f61 0x13e430d49b1847e 0xb3416c89649367 0x187a4b2c3b3075e))))) (q (q (q (q (w 0xbc18849b58b2e 0x24f649e82f7136f 0xebc49682a304ea 0x1642151c9750766) (w 0x185c18884030516 0x100e2ea85db0c2a 0x20b24dcc8570611 0x20b630d8617050e)) (q (w 0x8924ddc8d90c15 0xc44189802f0516 0x26f630d86170bc2 0x24f617b893d0625) (w 0xb6616c82cd04e9 0xf8a4dfc1110c6d 0x22224e0c42f0866 0x22262fe850908c2))) (q (q (w 0xbe42318145017d 0x264a4e1c0e902f2 0x1c32749938326 0x11c24e2c12f0c9f) (w 0xbcc18f49c787e6 0xcba4e5c1111393 0x17bc17a814d0716 0x273e25f846a939b)) (q (w 0x56a4e8c4bf0a29 0xc7a063c0c7021e 0x17fc30b49d38ba2 0x19e6136867893ab) (w 0x1c324436586ca 0x19262618514800f 0x275e36b81e10e11 0x11ea4ecc37f0c45)))) (q (q (q (w 0x18f24edc4f901fe 0x173418e49dd8186 0x22c03d80a293bf 0x10ce219851893c3) (w 0x26fa4f1c37b0c41 0x45c18f49bf8236 0x15de2f9857693cb 0x182a1b0c67706c1)) (q (w 0x52c00746778bee 0x53c4994145828a 0xa5414b861e9267 0xa5414b862293cf) (w 0xa4c4ef89e6852f 0x19ac34d49df852a 0xe444ad44398872 0xa5414983228d37))) (q (q (w 0x1e00380e092b7 0x1da43ac86270ecd 0xc5c2f0861681c3 0x27ae2fd862093d3) (w 0x116c23f49ed86d6 0x145c206861c93df 0x27ce1b5839e93e3 0x8924fac033001d)) (q (w 0xdd41d042258b16 0x27e6129832093ef 0x27ee22d80ff08fd 0xcd24fec3670c41) (w 0xb742e249ff829a 0x28061b983a08b8b 0x1c02501c5fb0c3d 0x1712502c72509f2)))))) (q (q (q (q (q (w 0x10fc05345c58b2e 0xf442154a078126 0x142c049843f0b4a 0x1b3427c86e49413) (w 0x1a3c35c85808dcb 0x27ce1a589f29417 0x283615a82bb0ce1 0x283e2d382450ab5)) (q (w 0x28462f789330925 0x11aa509c9ed1041 0x17fc30c4a1588a2 0x1ffe3ff831e942f) (w 0xec250cc0ff1065 0x187250dc2e503da 0xaac13a4a1d8b2e 0x17742ff855f0ab2))) (q (q (w 0x287e30d86170b16 0xf1a510c5a507d5 0x288e23d847d07fa 0x1852512c00b01da) (w 0x169c2b04a278bfe 0x28ae2c586149453 0x11444e74a2d84ea 0x28be2648514939f)) (q (w 0x145221ac4350a31 0xb3c13a4a31899e 0x13243b44a3385b6 0x28de0ec876a946b) (w 0x28e639289590db5 0x1ffa51dc5f50c0d 0xaac12547ff86e2 0xc4a51ec55f0ab2)))) (q (q (q (w 0x118c00749b7936e 0x290603e81a0947f 0xc4a4b0c39112c1 0x45c3934a4381fe) (w 0x26dc1128310948b 0x8962ea85db0c2a 0xf1a15bc2b71401 0x1a1c35c4a0187fe)) (q (w 0x74523c5810776 0xc72524c46d0506 0xdb61b68a4b8462 0x18f44df82330641) (w 0x29a119c6710cda 0xe8a526c0a90046 0xd543044a4f857a 0x13a426e83ea94a3))) (q (q (w 0x1236027848c94a7 0x29c0548023010d 0x29560e988e6810f 0x147a52bc62912e9) (w 0x13ac240451f8a36 0x296e2c1861294b3 0x5cc084800d00e5 0x2612084c95502de)) (q (w 0x11c1ee49858bda 0x297624984950a06 0x25ca52fc5750a95 0x16142a54973808a) (w 0x298e01388fe94c3 0x2996198804502e1 0x299e3a0856b0e89 0x29a6267835f0fc1))))) (q (q (q (q (w 0xf72535c6271139 0x29be2498a6d883e 0x5d2112c2250805 0xeea201c16f0086) (w 0x1862341c6310d06 0x87c2a24a718b1e 0x71c28b4a738b0e 0x29de298854494eb)) (q (w 0x15d453cc5310a85 0x29f60a4800e94f7 0x116c24a4a7f8286 0x166e2cd861c9503) (w 0x19ca208c4110829 0x13ac30d44158936 0x259610189649507 0x1452542c14f1501))) (q (q (w 0x47c2444a878982 0x2a2e1b8831e9513 0x2a3623c803108f5 0xd6e26a835b0fc1) (w 0x1462547c06d10f5 0xbe44fa4a91839a 0x56a549c3190626 0x2a4c23f4a95819e)) (q (w 0x2a6615781b4952f 0x2a6e1a981d310d9 0x68254ec2190631 0x10740da4a9f8102) (w 0x2a862f58494883b 0x5ba551c2e110d5 0x13e430c4aa583d2 0x2aa632d820e954f)))) (q (q (q (w 0x125252fca5f0c1d 0x143a555c493083e 0x2792287c495083e 0x1bc0b549e585d6) (w 0xff423e4aad83ce 0x71c28a4aaf88f6 0x27961bf89e49563 0x124a559c4e90901)) (q (w 0x124255ac48f009e 0x10942d64ab787a6 0x2ae62af8559048e 0x151255dc14b0931) (w 0x7942934abd8b06 0x160c2c483c6957f 0x81406085489583 0x9922a4c3070612))) (q (q (w 0xf4c24c4ac380ce 0x1274079882e958b 0xe1c1d54ac788b6 0x2b2e1af83089593) (w 0x144a566c37f063d 0x70c28a4acf885a 0x17542ef8ab495a3 0x25f64be861a95a7)) (q (w 0xe7a565c2eb1595 0xb842e44ad58382 0xbe423180be95af 0x289a56cc13501ca) (w 0x4fc55b4a278b06 0x151a56dc503156f 0x13fc42a4add8a62 0x2b7e1b8839c90ab)))))))) (q (q (q (q (q (q (q (w 0x11e4570c5df0c25 0x14aa571c3f707f6 0xbac5454ae58402 0x2ad2573c11f1517) (w 0x17cc4934ae988c2 0x2bae1428300924f 0x2ae222807d0155 0x1702222c2050a95)) (q (w 0xf742474aed8b52 0x3e424e867295df 0x2bc623084928ce7 0x2072532c13d14c9) (w 0x17bc19a4af38c4a 0x2bde275847895eb 0x5c257cc23f0661 0x247257dc0290062))) (q (q (w 0x6ec4d2491d8bde 0x2bf625e8618934b 0x2bfe10c80e50629 0x221a0c1c1830689) (w 0x1f541904b018432 0x124c1eb8a3e9607 0x16b251fc5eb0922 0x8643204b05854a)) (q (w 0x203e164880e8c83 0x2c1e11d82cb04c9 0x1222584c5ed0659 0xdf44104b0b889e) (w 0xcc1114b0d86f2 0x2c4629886c4961f 0x186a43ec1d910f9 0x285c13a4b138c4e)))) (q (q (q (w 0x32c06e863e942f 0x2c5e26488de962b 0x215626f846110a9 0xc7a0c4c33d0311) (w 0x2a5258cc11f0faa 0x8c12e4a958372 0x1abc18440238056 0x6260c481b08057)) (q (w 0x5ba357c35f10e1 0xa0430748718946 0x122258dc35d060e 0x122609483210082) (w 0x217a58ec40b079d 0xddc42f4b1f86e2 0x2c8e02182649643 0x208a592c0f51315))) (q (q (w 0xe2441f4823829e 0x2ca608c8b20964f 0x1afa4a2c2451289 0x7fc0544b2b8d12) (w 0x1fe42434b2d888e 0x2cbe02f81608ff3 0x2cc627785910c29 0xeba599c21f0601)) (q (w 0x17cc2cc4b3583d2 0x1f7626487dc8b33 0x2b22514c23b1451 0x7240b04b3783d2) (w 0x156c21083da8393 0x2cee0ab848a9673 0x164259ccb390d89 0x11fa59ec407051a))))) (q (q (q (q (w 0x10642964b3f8bbe 0x2d061f684da8833 0x24825a1c1d90a29 0x2d164f889218816) (w 0x259a4a2c5ed1289 0x254c3fc496785f6 0xcb408685e50916 0x16424a9c5ed0656)) (q (w 0x10dc28b4b47850e 0x2d2e03681749693 0x17042e4841b0b5d 0x2d3601983c48b5f) (w 0x2d3e2c484410b91 0x14aa4bec4ef12f9 0xf1a5a8c1ff088e 0x13b423d4b538802))) (q (q (w 0x2d5e1d4832a96ab 0x25825acc6271071 0xfe457149618bda 0x2a162f78a8495c7) (w 0x1a9a411c5ef1045 0x71415b46a789c6 0x25963148964856f 0x41e083800b0215)) (q (w 0x42e2ae85d70ac1 0x28922aec2f915fd 0x15bc3d3456188be 0x82c4084a258ad2) (w 0x2d6e10888c695ff 0x2d7625f84c707c5 0x20724eec0cd13b9 0x25bc39c4b5f89e6)))) (q (q (q (w 0x2d8e49b86f096c3 0x186c59ecb3d0341 0x836106830a96cb 0x186a299c5330bd1) (w 0xff45a64b6787fe 0x2da62528526969b 0x5725b5c067001d 0x162c30d4b6d823e)) (q (w 0x2dc6089848696df 0x2dce033823d04c5 0x1254249841f1079 0x48c1798320907b) (w 0x134445c846a96eb 0x4d4072816e96ef 0x1284100817496f3 0x1ede07c87b696f7))) (q (q (w 0x3a5bec9ab0f09 0x3e418982f91586 0x8e40074ac38592 0x2b0c07c831305f2) (w 0xc4c17b82750f6e 0x1ede07c83190422 0x217e093837f10bd 0x149a561c131001d)) (q (w 0x13c429444198832 0x172c2cd4b7f8882 0x2e0e24d8af69703 0x4b2527c1d5149d) (w 0x4b618f831d007a 0x6c25c2c5f90c39 0x46424341b183de 0x1f463e8861e970f)))))) (q (q (q (q (q (w 0x11b25c4c68d079d 0xbb43e14b8b897a 0x110c21e83ea8f87 0x145c1f68514971b) (w 0x2b561bb8ad487db 0x2e3e033823d04c9 0x199e31e86670469 0x2e463b185650ec9)) (q (w 0x2d04337c66f0d49 0x143e271850e8d4b 0xaf621c82bd1041 0x26c25a0c51707da) (w 0x18c432149b18a62 0x18f432e406180c2 0x74c5184643841e 0x2e561be888a9727))) (q (q (w 0x51c2494b978462 0x6825ccc4630bde 0x2d9a0d4c19f0352 0x17f427e4b6787fa) (w 0xc2a27ec6150c36 0x9c12f4b9b8416 0x6e44714b9d84ca 0x1d2c391870b0ef6)) (q (w 0x127c2964b9f8eb6 0xa340d04ba18402 0x2e96466810a9747 0x136248ec1411239) (w 0x1242335c66b0d46 0x190a351ca3f07ba 0x2e9e18383090036 0x20843fe829b1115)))) (q (q (q (w 0xd3c26884c5161a 0x18d44034ba986ba 0x24561a98914900f 0xf14014803102e9) (w 0x2be62f68af89757 0x2eb6175811f063d 0x26c25d7c2290ab5 0x11c1ed4bb18bda)) (q (w 0x2ed61e4810a9767 0x2ede2ad80510ab1 0x2ee63498689079d 0xcc255dc3d71575) (w 0x2cc0ba4bbb8282 0x6fc0b04bbd82e6 0x6fc0af4bbf96c6 0x2f0e06b815c9783))) (q (q (w 0x5d25bdc0f716f5 0x80c2964bc581ee 0x2f2608f8b02978f 0x2e225e5c11f0915) (w 0xf244754b898c7e 0x17b42b188eb866a 0xc842e88a88979b 0x15145878542979f)) (q (w 0x2f4622b85d2961f 0x251a5e9c123090d 0x39c0b8404d809a 0x5040b94947826a) (w 0x5fe0bf80be97ab 0x2a225ebc8530639 0x2e0a4e9c11f13a6 0x116c5464b8388b6))))) (q (q (q (q (w 0x7041d04bd989d6 0x4e43f54bdb86ee 0x2f7e09c832a97bb 0xcaa5f0c4bd1685) (w 0x85c1314be3829a 0x7641d04be580da 0x2fa632d866c97cf 0x2fae2fa84c50c0d)) (q (w 0xc425f6c1410655 0x1441ee4bef8bb6 0x2fc6159881287bb 0x5ba5f1c38b17c5) (w 0x255451f4bf381e6 0xc1a5fac1eb0276 0x26fc3364bf78416 0x2fee176830697f3))) (q (q (w 0x1ada5fec59f0c39 0x50c4874bff8c76 0x1212487c45f05fa 0x18da600c40b1702) (w 0x18fa116c66d045a 0x1822601c113023a 0xf6a602c5f7069e 0x133c4744c07809e)) (q (w 0xec01c8bce91d3 0x19a43314bcf823e 0xdac3384c09846a 0x113c5bb4c0b86ea) (w 0x18a4279861a981b 0x30461148322981f 0x21c2609c02d0341 0x10344104c1581e2)))) (q (q (q (w 0x10d62668434982f 0xe744458251060d 0x193e327812c9833 0x24325f9c1f517e5) (w 0x174444d490d85fa 0x4740ae4c1b922a 0x63c1ce4c1d80b2 0x103c3fa4c1f8742)) (q (w 0x1212611c4851843 0x17d43054c25963a 0xbc0824c27898a 0x2d72614c833118e) (w 0x18a44de4c2b9806 0x18a42798b68985b 0x17c430e4c2f83f6 0x18945af4c318c32))) (q (q (w 0x78c0fd872896bf 0x30d61b8861e9867 0x58261bc0170d05 0x19e41b14c39802e) (w 0x19e614f838286c7 0x42a61dc0f11065 0x18a41d94c3d90b6 0x1944001812a987f)) (q (w 0x12fc1f88b5d0d0a 0x19462078bb88257 0x157a5aec40f1861 0x223c1d74c418492) (w 0x27f41974c438c2e 0x9d2622c5d50be2 0xcbc623c3850712 0x312e1008c3e9893))))))) (q (q (q (q (q (q (w 0x31361038351061d 0xf8a4f1c5fb13c5 0x18842078c4f8bf2 0xde44f54c518c46) (w 0x14e045805293d7 0x17ee2fd83390c41 0x314e26884c50d25 0x31563bf84f30e15)) (q (w 0x2fea62bc5830a95 0xdcc3364bfb869e 0xfc43414c5986d2 0x22262dc46d08de) (w 0x189c3b84089853a 0x1a1c32e429d8c4a 0x4f400743bb8776 0x1a1e2ee85428cbb))) (q (q (w 0x88a4e4c1231391 0x2b44034c5d8b1e 0x7d41008710900f 0x3186315889c98bf) (w 0x1a6a1b0c63b06c1 0x1a6e12282d10b4e 0x1b32631c58b0c5d 0x275e4eb81ed03c6)) (q (w 0x2c54632c2eb0911 0x1c440f8870098cf 0x161c2a54c339866 0x203c1d54c69842a) (w 0x7a44024c6b870e 0x2cdc10a8266900b 0x19042ff8b3098db 0xb24496880f105a)))) (q (q (q (w 0x203a598cc3f102a 0x31be1d983af070a 0x4dc04b81890369 0x1d1c06b86ec812f) (w 0x319e2278c668313 0xc1a307c3550c1d 0x9e41ce4c718b9a 0x19c2639c307174e)) (q (w 0x182a63ac34706a2 0x35c3ab4c7798e2 0x35c37c4c798dfa 0x86456e4c7b8ea6) (w 0x31f602b815e95bb 0x9d23fdc13d0ff5 0x9d263fc2cb05ae 0x6840cd807b02f6))) (q (q (w 0x320e0f8871e9903 0x9d2642c219118d 0x31ba643c391071e 0x3744034c8983f6) (w 0x30560ef8c14900f 0x3a645c1190e01 0x12b2646c0e901f6 0x2c443cf4c8f8bea)) (q (w 0xbf457c4c918f42 0x325617a8af89927 0x1b1264bc96d04e9 0x8d264ccaf90bca) (w 0x102c1f14c9b8532 0x145c4e883ed1806 0x31aa4e8c15701aa 0xeac169819b02f6))))) (q (q (q (q (w 0x320e641876098d7 0x3222598c6291661 0x7c46374c9d8c52 0x4dc0b54c9f8c52) (w 0xb4c1c34ca180ce 0x2cd659a83b31947 0x3a2cec59d0c3d 0x321c5ef4ca580da)) (q (w 0x20fe1c8883e97bf 0x17b458889411361 0x329e28383ea9363 0xe72654c281060d) (w 0x246c605861f0b6e 0x32ae2f983550c12 0x32b6312843b0a51 0x22b664388ad04e9))) (q (q (w 0x2a62657c9e70739 0x1b142ad89410722 0x296c2c186868d8b 0x2e74113825e9533) (w 0x1c2c3138aa29963 0x2a8e3b587870f0a 0x3142659c27f041d 0x18fc31b866d06fa)) (q (w 0xfc42fd801f04fe 0xbac237830b0612 0x32de51983b0996b 0x32e609c81eb02dd) (w 0x250265dc9410ab5 0x2be43e5832b055a 0x121265ec23f1932 0x274622787bd13a2)))) (q (q (q (w 0x2cc004813d0209 0x33065d98264997f 0x156a661c2150601 0x110c1f54cc58b4e) (w 0x33262838cac998f 0x2782665c11f0f79 0x189452d49e180ca 0x333e2c78274999b)) (q (w 0x2cc2180c30104e9 0x25e41804cd18402 0x98c13382a10c82 0x334e0368b6a8603) (w 0x2352180c2190601 0x23562a385450062 0x33562eb85db062a 0xc4c18c82f71015))) (q (q (w 0xb5616a89e09017 0x2afa30fc29b0c3d 0x334c18049e189e6 0x25e446a4abf8aba) (w 0x3312669c219153a 0xfaa66bc275119a 0x330266cc4df09de 0xbec3e5842118fe)) (q (w 0x326611f8af91932 0x42a657c375195d 0x7c4dc4cc18b2e 0x175e2eb854699b7) (w 0x93266ec93f001d 0x3044384cdf8542 0x2ffe5ff858099c3 0xfaa53dc3b514f5)))))) (q (q (q (q (q (w 0x30942894ce38876 0x339621d8bb2984b 0x56a673c4410a59 0xf2c4404ce98382) (w 0xf246604881879a 0x316c00f846e9983 0xe9c5c74ceb8616 0xd4410743a78ff6)) (q (w 0x83a5c7c3090616 0xee46154be997d2 0x30ae227846f08da 0x9d259ac1e91669) (w 0xcd42f282fb198a 0xfaa676c5ed190e 0x541874cef8882 0x33ce13f836299e3))) (q (q (w 0xb842c58c470759 0x33a608c8ce899eb 0xeba67bc387075d 0x78c44f8ca39946) (w 0x7c465183b299f3 0x12e02583da9947 0x33ee15185211379 0x30fc1d7892d070d)) (q (w 0x22be0eb88ae987f 0x33f608c81c302b5 0x56a67fc1d7165d 0x33da680c1190372) (w 0x14f42374d0383e2 0x341e1b383ac9a0b 0x18541d6858b070d 0x342e5b383c49a13)))) (q (q (q (w 0x160c2a185450066 0x2bac6234d0d8a62 0x7d4078897495d7 0xebc57583b292eb) (w 0x31742a34aeb8a62 0x113c44d4c5d8a86 0x342e1108d0a9a1f 0x1a32688c2c90759)) (q (w 0x113c2368c25162a 0x18742f88616962b 0x131c25f8bb9081e 0x1ef401f8b15097a) (w 0x1ab2612c44f090a 0x1e7a689c7391a1a 0x344a68ac73f0ade 0x260c5334d1788ce))) (q (q (w 0x299e44287389307 0x15c438b4d179a2e 0xbec5844d198e06 0x31bc3f2875a9a37) (w 0x1dfc59a82010e46 0x345e3788d17184a 0x1e0a68ec80f04c9 0x15ac3cf4d179a2e)) (q (w 0x15bc3994d1f8f46 0x8043bf47538ea6 0x6dc25e85151a43 0x1d4e3a982a3137a) (w 0x15142a18d0b0e95 0x1bc43a985310b06 0x1bf23a9cd1708ce 0x1cca37ec6eb0ae2))))) (q (q (q (q (w 0x1ef2685c7570ae2 0x2bac1c38987930e 0x348e2988b33075e 0x1452692c0c11065) (w 0x348e6918d27836e 0x2b401f8c011711 0x12143de8513003a 0x132c691895f08da)) (q (w 0x25d468c8983089e 0x340c575898692bf 0x14c459987a30402 0x1c6c3f28734930f) (w 0x1cfc1008d0315d6 0x2ccc4af89870ae2 0x1bf468589830a62 0x246237ecd170ea6))) (q (q (w 0x132c55147538996 0x1dfc0db86050a2a 0x16c440a86f11896 0x97a40ac6fd05c2) (w 0x864661880f119a 0x1c5a320c5310c82 0x1c4a4afc72f0ea6 0x257c2b5872b0ea6)) (q (w 0x334459a89751a3e 0x20543a586411076 0x1bf63c186fd1a2e 0x1eaa3a9c62714cd) (w 0x1bf240ac7430ae2 0x338465a495f8ea6 0x1ef458a810d0246 0x119c1758489090a)))) (q (q (q (w 0x1ef2091c44f0906 0x119c0718871021a 0xe9c00749758906 0x2a3c09189750eb6) (w 0x1dfc687870b03ea 0x18a424184670946 0x19045be41238e96 0x1bf431386f10246)) (q (w 0x1722091c78312be 0x160c40e84fd07f2 0x1c4c473879e8dfb 0xecc0db82010dfa) (w 0x1e1423382e110d6 0x1e1237ec6f10e72 0x159c2b286fd0c4e 0x2232091c1230ad2))) (q (q (w 0x20744b884bd0bba 0x17fc47746fd8b06 0xa944a2479f82f6 0x23be65d855e911b) (w 0x8fc5ad8c471611 0x2d6c623495f85ea 0x12fc328861c92eb 0x11b42e68485076e)) (q (w 0x113c4248ceb18b6 0x1e0c6898884876f 0x19462338569049e 0x32da4c3c5e11889) (w 0x33d43ad4aa3870e 0x33e43974aeb8e72 0x186c57587450e2e 0x11b43de84bd023e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c227889b19fa 0x194439c4aeb93a2 0x2e7402180709667 0x259464c82651803) (w 0x1e0c460875b0efe 0xb840aa84831996 0x172426f8ce2988b 0x2d3c3c08583103a)) (q (w 0xb8462285650efe 0x1cba599c6511666 0x327464f87171a02 0x31146658766988b) (w 0x35c59987450f46 0x1944575874b0ca2 0x25d4665875a95d7 0x2cce39c82e1075a))) (q (q (w 0x32144af89ad0f51 0x2ccc3a28ccb0ece 0x47c08c8c829667 0x19445998aea988b) (w 0x44c008868295d7 0x1ef462e83f1023a 0x14c442483b508da 0x1ccc3a0881501ae)) (q (w 0xe246884815889e 0x31ec0c487551362 0x1d1a0c4c15501ae 0x6dc0ad49b1984a) (w 0x212461c86829667 0x2ccc08e81130d07 0x31bc0db8515098e 0x15ac66581891362)))) (q (q (q (w 0x310a4d8c5b10ace 0x11b43de84bd188a 0x134c2364b33889e 0x464619844f0d06) (w 0x6dc0ad811d0226 0x6244d88b3318de 0x15ac2b385b1102a 0x19044d441899996)) (q (w 0x257c3d344d38f66 0x62439c84d3190a 0x332c2b585670b62 0x1f120c4c65115d6) (w 0x2122328c8d11966 0x48a341c8110a7a 0x8dc65841898312 0x307408983b69353))) (q (q (w 0x342c3d18c790f7a 0x93c2b785710ad2 0x159c40a49b182aa 0x26c44c187450a6a) (w 0xe2c11f8952902b 0x33f4665872f01c2 0x15ac4d687a318f2 0x32443b049b182aa)) (q (w 0x173430e854f076e 0x47408983c919d6 0x1d2c22787bd090a 0x26c466588151192) (w 0x189c0918605102a 0x26421dbc1890c52 0x1ef4070838b021a 0x274467e8ccb0e5e))))) (q (q (q (q (w 0x15c42b487a30f56 0x257c66580e0902b 0x14d42b589ad1306 0x62431381230c0a) (w 0x159c3d340e1876e 0x32144af87a78f52 0x384665873909a6 0x48c30283b7102a)) (q (w 0x3860c486290c4e 0x2882091ca271465 0x2d9c4b885c10bfa 0x15145878543050a) (w 0x1ddc3ba85830a62 0x15bc2b885690ee6 0x35c3414189849e 0x386070876a876f))) (q (q (w 0x9d2269c4bd08d5 0x283c30d88158b16 0x232630b85dd0bfe 0x18624afc96704e9) (w 0x3302273c5fd09ce 0xa340cb49678452 0x26c66438680851b 0x31d2218c4310a2d)) (q (w 0x17fc6674a218c7a 0x163c643895e95d7 0x13ec309495f8c32 0x205c18344fb8b1a) (w 0x205e02c815e8c27 0x2bae30b8aeb0c35 0x2452599c58f0c35 0xae463a491585d6)))) (q (q (q (w 0x309610383068573 0x247261cc3d50abd 0xbd4592491d893a 0x2f6624d8bd8964b) (w 0x251a5a7c625169d 0x17b45074947893a 0x312e22a8b86941f 0x2fd2403c0d7100d)) (q (w 0x3404b4bf58a0a 0x316e3138cf4812f 0x31aa62ec62919f5 0x245004c6b83c6) (w 0x179c23f8541152e 0x13e418985e10c32 0x30da54bc0ff0632 0x78416a4c378076))) (q (q (w 0x2fd624f8bf485ab 0x328a04bc3e9012d 0x13cc4de43e98c52 0x1e8452a8714937b) (w 0x31ee145861498f3 0x185c30d85ff1029 0x17fc6618274902b 0xeca641c95f0bba)) (q (w 0x1b625a3c615168e 0x17b43624c91887a 0x178419a46c5847e 0x177430c4c9d8baa) (w 0x32642108c069947 0x18625d8cbb11622 0x1a1e25e83b50d0e 0x22b664389891159)))))) (q (q (q (q (q (w 0xc2a4c4cb2b0b45 0x7643734b2b8412 0x1a40b64c0783a6 0x34606886f09963) (w 0x32ce38580db0e95 0x1ce265ac2010545 0x15bc3954cb78d5a 0x1d0a65dc71b0e57)) (q (w 0x1d0651287410aca 0x113c424868708d9 0x1cfc2b487a08d0f 0x1cfc2b887a28e87) (w 0x1cbc2b8871a944b 0xe6e1cd88d8999f 0x145c30e8623100e 0xfc205840f14ea))) (q (q (w 0x23662278487090a 0x2c5426384bf1771 0x12fe2278487007e 0x29d6227848511b2) (w 0x12145eb89670c45 0x160c2698618962b 0x33462b8876689a7 0x1d8e39a856f0ec5)) (q (w 0x2ee2670c3711629 0x131c243803f16ba 0x12f42a68485139e 0x150c1da844f08d6) (w 0x1dfc65b85830a62 0x153c25f8754939f 0x273c5b044bf881e 0x273c31286fc939f)))) (q (q (q (w 0x29d24e7c44f196e 0x299a53ac44f19c2 0x15943c149cf939e 0x200e40187a096bb) (w 0x33ae2a68a750efd 0x165c19a83670c45 0x4342af810b0bca 0x17b424284870792)) (q (w 0x33ee670874699eb 0x33ae0708ceb0e95 0x113c23684bd1191 0x162c5ef4cfd8bda) (w 0x35c62a86f10c36 0x18942888cfd01b6 0x33ac3a589cf047e 0xa442c58c9697bf))) (q (q (w 0x199c0f58c550c36 0x30406d80dd1966 0x1a0c63289c90de2 0x1d6c1b883b7112e) (w 0x15344e7824f089e 0x2f7c67586250a22 0xede3c0874b01c2 0x315424283c9143d)) (q (w 0x3842278723134a 0x1d2c2f686250a22 0x1c8a341c3b719d6 0xedc341875b0fca) (w 0x1d821dbc78116ba 0x15cc53a86b518ce 0x8fc67a46838a9a 0x93c22788490d06))))) (q (q (q (q (w 0x1a0c5d88cfa8d07 0x14d4070844f0906 0x150c1da89cf0b62 0x1a0e1db85830a62) (w 0x189440e84ef0789 0x29dc2a1821b0d06 0x160c4e784670a62 0x35c3434683876e)) (q (w 0x11b4095846e8d6b 0x188a095c03f100e 0x121c0958377097e 0x113c35a848511b2) (w 0x1a1a095c0e10a6a 0x153c24244bf8b06 0xc6c095877e8a9f 0x154414d86668d0f))) (q (q (w 0xfc1b888970c46 0x113c242812b0ffe 0x4ae07089cf049e 0x31941188a2118e5) (w 0x1d841b8889705d6 0x374343812b0f42 0x93c22784bf0196 0xedc2c18535139e)) (q (w 0x4ae3a580e10d06 0x18941db844f0df9 0x159437d412b8256 0x113c67a42318df2) (w 0x1d6a1dbc9cf047e 0xedc070844f19c2 0x30dc2058c2a876f 0x131c0b084850a2e)))) (q (q (q (w 0x21240ad85150226 0x1c4a25fc44f03b2 0x8c461d8c790aca 0x200c0708a55097e) (w 0x12fe1db812b1a4a 0x154438a8c150e59 0x8c4086848514aa 0x332c3de87e517ae)) (q (w 0x200c25f8b9106e2 0x113c2338483076e 0x134a070c12b01c2 0x2af462b85dd076a) (w 0x273c22780e10432 0x275413a40e18256 0x12fe5ae87808463 0x2c1c5d28ce50b8d))) (q (q (w 0x9ce13982cb0b4e 0x2e2c269cb6f0462 0x384312844f0906 0x9bc1394551939e) (w 0x12fc2a880c11016 0x189409589cf0906 0x17744b8427381c2 0x9cc10c8551957a)) (q (w 0x273c09580e10c4a 0x4ae4d687a681c3 0x1d52139c5dd0c2d 0x2e9a341c7570ace) (w 0x1e12343c26b068e 0x159c3c140e181c2 0x1e12070c0e10d6b 0x159c3c246f98d6a))))))) (q (q (q (q (q (q (w 0x1d5e580875a8dfb 0x2052070c3b701c1 0x1b7c38884f90d36 0x44c0ad43b78e52) (w 0x1e9e08e815a8d37 0x1a3c58e84ab0909 0x47424347bd8d16 0x1a3c3de84ab0fcb)) (q (w 0x302c1cf4807885e 0x236621e85249093 0x26b6075845f105d 0x20b24e7c2e50761) (w 0xe824eac3b1059a 0x27b45068a1f9816 0x95c1874a758c7a 0x44c53a42578746))) (q (q (w 0x5840ad8c4d00ba 0x185a580c74b183a 0x4345a184bd130e 0x2c06580873502b6) (w 0x1b641c581ed13a9 0x2702583ccff0e46 0x2e2424284550c7e 0x56a58ec517085e)) (q (w 0x2c1c0c44b8b8232 0x2e2c5808515097a 0x256436a4b078e72 0x1d6439a8cff0dab) (w 0x2c045c58b070e3e 0x2c060ec81888e6b 0x2c1e3c889cf0db5 0x13e437289cf0e2d)))) (q (q (q (w 0x273e1c58605160e 0x1c341d8879f05b1 0x273a16cc38b0db6 0x38450280e10ae2) (w 0x273e4ea86e28f3f 0xb3e40a82cf0761 0x273e2b8838b139e 0x2754447c88f0c2d)) (q (w 0x2c043cf89cf0d9e 0x7340eb81c3036e 0xe2c27c89d48f3f 0x1cdc38d86d10e06) (w 0x6dc070879f0e76 0x7340eb81c303b2 0x1d6436a871e8f3f 0x7640e181d70f3e))) (q (q (w 0x12f428a46d58e6a 0x17846318aa68e6b 0x1e7e2f68681065e 0x273e4d8858b0c31) (w 0x1cd44c3c9870c5e 0x56c08686d50a22 0x31d415a8a1e940b 0x287e626863d04ae)) (q (w 0x44c50287210e3a 0x30740b0815b00ba 0x2f8439b4a059716 0x2c0428889869603) (w 0x281438d815b021a 0x1e124c3cb8b0daa 0x145a502c54d163a 0x44c5024b01968a))))) (q (q (q (q (w 0x30740b0815b00ba 0x19e430e4a058c4e 0xc2c2fd85cd10a6 0x1ef400a867d061e) (w 0x145c01b842f163a 0x5840ad851507da 0x281439987450d36 0x15344c383990c4e)) (q (w 0x19e63ad8b8b0daa 0x2212399c5710f21 0x1b5433c8a370c4e 0x1d143a987368e8b) (w 0x1bc433c81d90daa 0x1b5650f876c8cf3 0x1dc4388835304ad 0xe8212bc4eb09f2))) (q (q (w 0x1784197836704b2 0x95c0c485ed0c2e 0x434070805d0daa 0x95e0b0811d0226) (w 0x9662c5858f1305 0x1c6c39f89b11506 0x46407082570e76 0x287c14e4257821a)) (q (w 0x1d162b887768dab 0x44c02e86d51109 0x44e12b8161023a 0x95e1cf82b90741) (w 0x44c39c42b99816 0x56c3ad874b0cf2 0x1b562b7878c8227 0x1c3413784f315d6)))) (q (q (q (w 0x1db439281cb1362 0xedc51247538f16 0xcc412c88ca8f7b 0x9cc30b85df0bc2) (w 0x1ef427585ed1506 0x1d4c0c481d50396 0x1e2c31287328313 0x28c2ee897284b3)) (q (w 0x6b44e782dd001e 0x6840ce862f01fa 0x13e43cf891100f6 0x1ca436f87111362) (w 0x82c3d4419d8bda 0xba42f0830b12be 0x3f400782490662 0x9bc371807b0342))) (q (q (w 0x6b648885ed1362 0x18946678d190ae2 0x7540e5819d09d6 0xa743a246e3836e) (w 0x19e40c482590dc6 0x434089811901c2 0xa1c4b980a28313 0xcc42f085e50c32)) (q (w 0x3f400782490116 0x28e488807b0342 0x13ac4d886d30e0a 0x1d4438e81d50396) (w 0x4640c4874d0e92 0x6dc0708679021a 0x1dea0c4c5ed0226 0x33a43b5425981c2)))))) (q (q (q (q (q (w 0x9d42c58884850f 0x185c2f085ff12c2 0x1c8c3bf84eb1506 0xa1e33c8259050e) (w 0x3f41988249001d 0x1ec4af81a10bc2 0x6b42b689370f02 0x13ac2f6805f1222)) (q (w 0x1c2c39189b104de 0x6dc0e5819d0c4a 0x3f40d0419d80be 0x24dc00781ad80f2) (w 0x1c8c0a4814309d6 0x72c0ce877f0e16 0xa1c12c876b19d2 0x57408981b70cf2))) (q (q (w 0x26c20c4c74b0312 0x28e27585ed0146 0x5f40d58b8d0149 0x3f402a8199033b) (w 0x43453f815d00f2 0x1c6c36887030146 0x33a40ea81cb09d6 0x62439d87370e7e)) (q (w 0x44c0db80e10cf2 0x24c0da40a38eb6 0x91464e41138a0e 0x6261d88617105a) (w 0x1caa0d5c6790efd 0xe1413a8a830b1e 0x4640c4838b0712 0x62631484eb021a)))) (q (q (q (w 0xa1e31484eb13a9 0xa1c3c0858f188d 0xc2c1058a8316c6 0x18a40c4815d0faa) (w 0xec5c441898e96 0x6260c48738850f 0x46438d805f0d9d 0x7c4101816102b6)) (q (w 0x9640d58189036e 0x31140ad41898146 0x13ac3148c43036e 0x28c0c4875d0ec2) (w 0x28e378867901c2 0x97c5ce828b044d 0x8fc2f68b388313 0x89e145825e8357))) (q (q (w 0x23fa14ec2bf1815 0x23aa15fc5310436 0xd9c2cb810b0f96 0x33d42e587bf0c3a) (w 0x8fc33cc5ed0adb 0xfaa051c0a30da3 0x1b4e30b8cc90bfa 0x1c32371c4eb1191)) (q (w 0x2da2382c4eb09e6 0x162438dc3eb0a02 0x79466c86250c36 0x1e40f2819c8e57) (w 0xd241ab8670833b 0xe7c14e83a28e9b 0x11542fc84ac853b 0xa741348c74895b))))) (q (q (q (q (w 0xa7631e82698572 0xc22051c0a30eb5 0x179458442b985da 0xf242cb83670ac6) (w 0x121c24587f90f7e 0x254424245f98bda 0x1d4e31187bf0b2e 0x1f442cb8bb513a5)) (q (w 0x1e7e08f8c11023e 0x115c33347a986e2 0x9fc19c8c088f7b 0x2db44378299179e) (w 0xbac4088bad0642 0x259c3fc47d1823e 0x1f42416cbcb1606 0x47c175881113f2))) (q (q (w 0x28c2a68b6d0e96 0x3ae07589088147 0x2c0c243837d0f79 0x1fe23dec11f1632) (w 0x9e41d148c99982 0x20b2465c351061e 0x28c378482d823e 0x23ae3df8b148147)) (q (w 0x2052484c4f90c2d 0x31fc5a749118476 0x17f42ad85a507d6 0x25462ea85dd0bfe) (w 0x1c8c0f284eb16c9 0x254430b495f8e16 0x1b124b0c91112a3 0x14c458881ab009e)))) (q (q (q (w 0x156c21083ea8d8b 0x11fc46683bd0abe 0x17542ef85ff0bfa 0x79436249678a62) (w 0x257c3ad870b0e46 0x13e4363882e8d8b 0x260e241895f894e 0x17842f88a1d1799)) (q (w 0x223c30b89878bba 0x261a447c707047e 0x2d924c3c5f113fa 0x33c24186c50a3a) (w 0x147606087cf09d6 0x223c28e8b290ed5 0x1b1627580cf0a6a 0x1dcc3898b290a39))) (q (q (w 0x259c30b451d819e 0x259a389c4eb1666 0x1c4c28e47cf89d6 0x147605180c10d8a) (w 0x2542362c8c90915 0x13ac28e891109d6 0x8fc4c389088a3b 0x33c28e87610e22)) (q (w 0x2dfc369451d8146 0x2bcc65d84eb03ca 0xef41f546d389d6 0x140441c83ea8e27) (w 0x2bcc3698cbb0a0e 0x91440a46d389d6 0x2ca43ac85f9111f 0x1c2c27586d30232)))))))) (q (q (q (q (q (q (q (w 0x1b4e05180cf14ce 0x17c0ea88a11361 0x289440a83b704de 0x1dc427c8b290e52) (w 0x1b4c3b0873f0e22 0xede05180cf0a3a 0x2d92252c4a513c1 0x14044c383eb09f6)) (q (w 0x79424184a50a0e 0x8fc0708b290e4a 0x1294664872a894b 0x2ca439281e50906) (w 0x20e438d44a581c2 0x1cec2b887911992 0x2ca439281e5094a 0x1e2c3b6870d0e0a))) (q (q (w 0x38424183b70eba 0xede05180cf0182 0x145c1f6880704d1 0x239438b84a59686) (w 0x76425244fb8e12 0x1b443ac8767094b 0xb2c0c4451d8a9a 0x186c40a89110b06)) (q (w 0x1474368870709f2 0x14761db80a3019e 0x13ec06085111305 0x19e227dc54d019e) (w 0x160c3b14679911e 0x145c2d3842d0b7e 0x19e43ac881503b2 0x147427d870b09f2)))) (q (q (q (w 0x13ee1db80a3019e 0x1e4428a84bd0cf1 0x1d743b681d9094a 0x153407083b709f6) (w 0x4740ab829c876f 0x1b1214ec0c501a6 0x122a252c23f02ae 0xa7431e815f0076)) (q (w 0x1e1413480c501a6 0x28c3ad876b094a 0x15c439d426994ce 0x9a4312877e853b) (w 0x103c1434269876e 0x34c0ac848b0ff2 0x1b443ad4159818a 0xfb41b38c50850f))) (q (q (w 0x4340ab8c03065e 0x179c2268485090e 0x120c253870b105e 0x144406980cf0182) (w 0x29d21dbc75b0bda 0x43408e89b104ee 0x2ca4392815902be 0x1d743b6873b03b2)) (q (w 0x3841348287076e 0x28c06280d30a9a 0x30cc08c85f884d3 0x1f3a143c23f18de) (w 0x7ec30b8b650b1e 0x1c1c3b084f9181e 0x310a1dbca67050e 0x1d8427c84a583f6))))) (q (q (q (q (w 0x3041db44fb8e0e 0xede13480a3019e 0x1c1c3b084f912c1 0x2bcc3564287850e) (w 0x38438187110e0a 0x147427c86788a3b 0x33c13483b7050e 0x28c06784fb0146)) (q (w 0xe2c645428784d2 0x2c721dbc9530bf2 0x314069811d02ae 0x14444af870a89f7) (w 0x33c0608483050e 0x10942ac42878146 0x12dc20383eb083e 0x30bc139819b0342))) (q (q (w 0x1c3438281fb181e 0x17e467c8938880f 0xb6439244b7847e 0x57c45781b70386) (w 0x33c070815909f6 0x18142b787e882b3 0x75c16c44fb81c2 0x2b4428a8725036e)) (q (w 0x1e4427d8b13097a 0x1e2c25b873b02b2 0x1d7438685ed080e 0x15340708483050e) (w 0x9a405180cf0182 0x346411f83b682b3 0x2e8a143c0cf0e0e 0x254c5538c470752)))) (q (q (q (w 0x299c27c823f130e 0xa1c3ad86270182 0xe2c49c42878c4e 0xb6611f89530bf2) (w 0xa721d4c179001d 0xa1c3ae879105b2 0x56431380a301c2 0x205a051c74b04d2)) (q (w 0x1045e54159823a 0xc84127866704d3 0x2eb41be82eb023e 0x2c0c13487bc850f) (w 0x18a42524269823e 0x28e41680a2853b 0xe8c1cf836b1419 0xede08f88f085b3))) (q (q (w 0x1bc2203c455090d 0x94411a44a58146 0xd4c60f830713be 0x18d4323866301be) (w 0x225c1b882eb0c62 0x18c432380de84a3 0x12de22b8bd281bf 0x121227dc1e11901)) (q (w 0x188c114851d9982 0x191e1b888750f7e 0x198e1be822b1115 0x1c8a333c1331925) (w 0x19e608681391642 0x129433c8cbd14cd 0x1b163148c428cf3 0x13ac36287450e6d)))))) (q (q (q (q (q (w 0x1b4c100876a8da7 0x3dc43384a5197a 0x299233cc4a50cf2 0x2bec00746d38bda) (w 0x117c2f38a590da6 0x121a369c4a1132e 0x11343698705821a 0x12942508679132e)) (q (w 0x17941b387528cf3 0x1b4e2f683310656 0x1b4c38dc23f1449 0x43438d85f88da7) (w 0x21ba2fcc6790da6 0x22c052467986a6 0x1c0433c871e814b 0x217c4d287068cf3))) (q (q (w 0x1c6e0338a668da7 0x3c36986790fd6 0x39c07b80f30e57 0x94239bc4a10182) (w 0x1c7c01a80d90192 0x1cac369800f0e02 0x7dc0aa854d01c2 0x5bc22f8afb03d6)) (q (w 0x17e439b899714b2 0x5ca128c4a50942 0x1f6c390471b8e36 0x1c6c10081eb0eb2) (w 0x94425085f9001e 0x1c6e25280f701ce 0x117c52c88fb02d9 0x1c82395c4a1132e)))) (q (q (q (w 0x7ac39bc75910be 0x25cc395473f8402 0x265c2f185d902da 0x94438d873f0942) (w 0x1ffa128c5f9094a 0x9443a54127824e 0x4dc369867884a3 0x39c07b80f3001e)) (q (w 0x106c2ac46798182 0x265c22687048e37 0x129425086790e0b 0x1cda33cc2510bf2) (w 0x58c00781370d8a 0x4de27580e701ee 0x19e409b84a10e09 0x1d2c12884a50bf2))) (q (q (w 0x1a9c67741378efe 0x1284275852d0832 0x189437141638c4a 0x17e609b82518bda) (w 0x1cfa33cc20114d5 0x7ac0fb871f0da6 0xd4c43646c582c6 0x1cfc17586b30e02)) (q (w 0x7ac0db85f90d8a 0x129409b816303ee 0x1ace62386808bf3 0x186c2ff858b1545) (w 0x17e43bf46c58c2e 0x49c12887468bf3 0x12940b181eb0e3a 0x17e43a88163108a))))) (q (q (q (q (w 0x49e12c84a5026e 0x3a09bc5751275 0x16a4158425181ce 0x17e617083ac8b53) (w 0x1702369c1191529 0x78c36246e38b4a 0x84418846c589f2 0x34241c385e10e0b)) (q (w 0xe5a38ec2e10bf2 0xfaa1cbc26f04e2 0x17f4389472b8b1a 0x9d239fca5b1532) (w 0x17fc6618c7f15da 0x21ba3a2c5830bba 0xb844d44751819e 0x1d1439f475384de))) (q (q (w 0x128410084188e8b 0x91c1ea85628ec7 0x178418842478b56 0x11fa1eac6170432) (w 0x2cc08147bd8bb2 0x1c142c88a828f9f 0x164627586170bc2 0x1c4c3958ae115ed)) (q (w 0x7f453547db89d6 0x9bc16880868fd3 0xad615a83a0810f 0xf8c21c805b0c7d) (w 0x33c0b0869b0f4e 0x1a6e28b83ed0c92 0xa6c2078989079d 0x214c18e84850aaa)))) (q (q (q (w 0xdc409487bf0c46 0xd5c5274129963e 0x2d143d3c4391042 0x27b428b83ed0c92) (w 0xad61ba82b48fd7 0x17c413a85c50c39 0x24c0438971144e 0x2d8437183ea8b8b)) (q (w 0x207427184f50246 0x1b8e65b85830ed6 0x23e438085c50dc9 0x10b40db81d303b6) (w 0x181455885130a2a 0x13d427c84bd0b06 0x171665b86e3103a 0x1dfa371c2d104e9))) (q (q (w 0x7343e645c58b8a 0x201e09c899c8dcb 0x1ce22e2c5c514cd 0x2d1434e48178ae2) (w 0xe7c28b83ed1816 0x1a761d182bb0582 0x2f9a417c0f91065 0x16c43f58375052e)) (q (w 0x19bc26d47eb83a6 0x13e459e8aa689b7 0x20e602e89028cdf 0x1a72043c091010d) (w 0x1e9a048c1d306a6 0xb041d0836b06ea 0x76432485170872 0x1a760e983ec86d7))))))) (q (q (q (q (q (q (w 0x168e30e829f0b45 0x2ee23d3c5cb0f7e 0xfe2428487007e 0x171453386270ed5) (w 0x177c55348458a22 0x206c467485393b6 0x38438580910252 0x24639c85b1108a)) (q (w 0x2a9c13b85f111e5 0x4a43ad8c3b161e 0x160c2d888451602 0x2445b085310a9a) (w 0x139c1f5486d996e 0xb442d385c3087e 0x76c39186d909f6 0x150c1de886d038e))) (q (q (w 0x13e40798b610a62 0x211465b85830122 0x1fac381409194ce 0xb4604888450dd6) (w 0x1c2c34e8b0106d5 0x21141688c070de2 0x1292168c5b10122 0x120c5b084a710a6)) (q (w 0x32dc288858305a2 0x14442e2862f0122 0x2052048c8450732 0x10b425e85c70b4e) (w 0xb4631385170a2a 0x145c28a84c31381 0x130e1c0862286d7 0xaf2128c0f704a1)))) (q (q (q (w 0xddc43f884f052e 0x3cc55642bd93c6 0x1d6c09c86d90e16 0x17163138ad689cf) (w 0x2e612080b902a5 0x54e2c185c50ed5 0x54c34ec5b10251 0x2c0415e41538122)) (q (w 0xaf61f685170b62 0x1c8c09c883f1905 0xb7c63642bd857a 0x1edc3b546eb80de) (w 0x206c3ab47038e96 0x139c39147578e96 0x139e0e381d303b6 0x1fae06980c50c7d))) (q (q (w 0x1f4238ec6270e39 0x103c2aa8b8901a6 0x24412787f90082 0x10608f848b096e) (w 0x12de4ba86270bf1 0x1d6c41fc85f0e45 0x1bc43138091166a 0x214e37e88458ed6)) (q (w 0x1cb237dc4a50df5 0xb443b2886d90be 0x1bec1708627166a 0x214c3c2888f8122) (w 0x1bac5a486d89143 0x1d6c0488b7d107e 0x214c44786fb1142 0x10458146fb8ed6))))) (q (q (q (q (w 0x165c5c24041823e 0x1a6c21684db0b8e 0x2c0428b851507da 0x181417086270e96) (w 0x1a6e2b3809101c2 0x1a6c34180410f65 0x1a0e37d81550146 0x1f4406980c5050d)) (q (w 0x93c34187650eaa 0x1bec0aa80a30122 0x1d240208758850f 0x150a020c6fb050e) (w 0x2e42143c3fb07ee 0xfde2b3854d0252 0x145c21681530eb5 0x54e37e804107ee))) (q (q (w 0x1d921fbc2eb0c8d 0xfdc3ad41298252 0x54c020812907ef 0xdc447543fb8b62) (w 0xfec3a387550c8f 0x1020a9c1530082 0x1d2c0a986f907ee 0x11542a78b848083)) (q (w 0xfde08f87fe82a7 0x24425f8abf0de1 0x1c7441f43fb8a9a 0xfdc3ad80910ed6) (w 0xfee3ad804107f6 0xc0c04887030de1 0x1c7443646838082 0x1a6e048882d0eea)))) (q (q (q (w 0x1d643b282e105a1 0x10404886830d36 0x16c409442d187f6 0x1d6c16883fb0c8e) (w 0x1be4320876a8253 0x15745b5830085a3 0xafc41683018de2 0x1d6c0488b7d0df2)) (q (w 0x1dca020c0410252 0x2cd441f41298aca 0x2443b586f10c4e 0x1c2c31389b287f7) (w 0x160c1fd81cd0ed6 0xfee3ad8041097e 0x20b43ac871d0e3d 0x21140aa80a30386))) (q (q (w 0x28e020809107f6 0x139c37643fb8d3a 0x28c04883fb03b2 0xfee37c80a38082) (w 0x1c8a320c0a316f9 0x6f40e886d90dd6 0x31b405c8264837b 0x21403782df02d6)) (q (w 0x6840cd8aa70b1a 0x1c2c27c80f312ce 0x1294661876b037a 0x19041688531057e) (w 0x6dc048848307f6 0x185a05cc0a30082 0x13e407989670c5e 0x2df42988cc30e16)))))) (q (q (q (q (q (w 0x1be40e983990a22 0x24405180410172 0x20ec15f8300837b 0x76437c81bd094a) (w 0x24402080a30172 0x1cfc27a84488083 0x17143f485c10836 0x1dac2c182e10c4e)) (q (w 0x1040488511097e 0x2b8c20d83ea8147 0x189c2e285c10d4e 0x129c3b5858305c2) (w 0x144424180a3097e 0xb843b540a38122 0x326409e800f173a 0x1daa05cc667047e))) (q (q (w 0x120c05c84a5096e 0x28e04880410146 0xa5c4f681531681 0x1e0c3ab83530746) (w 0x2e62d881d31602 0x1c2c27384f90579 0x12fc18d80e10172 0x2e604880410146)) (q (w 0x170c13c85970c25 0x1a3c21682b31816 0x145c1f683a3073e 0x74c1a986491602) (w 0x1a940a98782837b 0x2c0428a851707da 0xaf40ec86f0857b 0x18143a580b9037a)))) (q (q (q (w 0x12fc2c180a301c2 0x10404884bf190a 0x28e04880410da2 0xc3c177811d0c85) (w 0x33c184815b1196 0x33c40b040b986a6 0xd4c06780b9037b 0x28e05186f88173)) (q (w 0xaf668e83851a35 0x28c02086d10121 0x2460f785288083 0x122a051c9dd0e99) (w 0x2dc2168c11d079a 0x72c05c430188ae 0x13ac3a28ccc8173 0xfee37c877f0c4a))) (q (q (w 0xfea1eac62907a9 0xfee25f8b610082 0x156a224c2ed0d0d 0xfea273c559120e) (w 0x1dfa093c041024e 0x13ac26940418082 0x1041fd84830c4a 0x37a269ccb716fa)) (q (w 0x150418b40ad815a 0x2bcc53340df8c32 0x1506269804109d6 0x3c38982411871) (w 0x29642ec845f08ba 0x3e415f8531132e 0xa9413046138942 0x233413a89730f96))))) (q (q (q (q (w 0x176c17c82f7001e 0x9844b380de84c3 0x10410c84eb057e 0x15040938add1986) (w 0x37e1fd84d30a62 0x72c64287cd0eb5 0x37c06080ff0e16 0xf5430986f10ed6)) (q (w 0x1042758541024e 0x19d2020c3fb09a6 0x262a06fc2c70c76 0x126c24741278202) (w 0x118c52e426188b6 0xf562d28998854b 0x1492115c22b0459 0x2362116c50109ba))) (q (q (w 0x107429243fb8a0e 0x26fc190441d8a0e 0xbac06280d30456 0x1564028824a89a7) (w 0x1043bd40518ab6 0x17f426f86168a83 0x19062b5879a8c27 0x18fa321c0e10ef9)) (q (w 0x1a0e1f1810f022a 0x1cca343c6290c25 0xa8a34dc73b0cf2 0x311c1d742a398de) (w 0x205234ec8c7043e 0x13ac31484b70ea6 0x1b4640783ac8d4b 0xcac2ea80b312c5)))) (q (q (q (w 0x48c1738639065a 0x18a410f8c47075a 0x20cc463802f05ea 0x2e6461442e792ca) (w 0x3174275851b0f12 0xb9c15189bd185a 0x1cea151c5410c52 0x280454142e78daa)) (q (w 0x2c31482e71706 0x1cf42b787968a37 0x146e2a0851b0dab 0x126c5ec8103132d) (w 0xa7436a810388b6 0x150428d82e709d6 0x140c3ed429d8546 0x116c24d8bd91422))) (q (q (w 0x15c440e879a8547 0x13ac34382a30e7a 0x150414e877b0c52 0x18a4151877c853b) (w 0x1902151c5410d0e 0x15043cb829d0d4a 0x2d9c2c842e78546 0xfaa25bc629096e)) (q (w 0x40c5cc850316ce 0x126c5c184b71912 0x1a1c31482a305ce 0x51c6244103853a) (w 0xa7617a8b5b1852 0xa72081c1030ef5 0xe140c3429d8bde 0x118c0a3832f017e)))))))))) (q (q (q (q (q (w 0x4aa0c3c5ef05fa 0x186c095c58f18b6 0xf7428184930a42 0x18a463785ef126a) (w 0x177c09586148547 0x2be462483310546 0x185a095c6290bde 0x17842f3851f12d2)) (q (w 0x18a463785ef0256 0xbec19286d08257 0xeb41a2880e8547 0xe94193822685cf) (w 0x31bc30a82e7188e 0x1a1c64f8c89030a 0xa3a0c2c6290546 0x184400782130046))) (q (q (w 0x186c2c781888047 0xeb462383270046 0x18a40c285ff101e 0x18a46448187029e) (w 0x8e0958687193e 0x4ae5ce807104c9 0x322414e81070045 0x8e08184670c52)) (q (w 0x8e01186430205 0xe042ce4107996e 0x299c6868b60830b 0x119c08381878c52) (w 0x2f02011c1030046 0x1a6c011410380be 0x15c433c879a820f 0x112a0c4c0230e7a)))) (q (q (q (w 0x18a420c852d12fa 0x8c4b286790402 0x41c07087f08427 0x18a42888c6f0426) (w 0x84a083c0230402 0x41e01181070942 0x18a463780e10311 0x32d20c4c0230402)) (q (w 0x8043148c6f0d3a 0x6243c442138046 0x62608384eb04b2 0x62424f81410211) (w 0x13cc63789650426 0x8c100810709d6 0x178c2b140238c52 0x123a083c5eb091e))) (q (q (w 0x4262a385d70bc6 0x32da0c4c41707d5 0x84e2338187830e 0x61a113c50319b1) (w 0x2b8c225418789d6 0x13fc663877b02c6 0x61c5d085270832 0x127c10086290426)) (q (w 0x18a424f897c82c7 0x18a430983eb0402 0x13ac5d58108830f 0x25341f28b470832) (w 0x140c100852b082e 0xcfc314849f030e 0xebc5a5802f101e 0x4fc0b1800f0766))))) (q (q (q (q (w 0x14ac20b8491026a 0x61c28182010c52 0x434566402f893e 0x54600481508213) (w 0x2a920b1c35f0ea1 0x2f9443341878276 0x3a109cc95047e 0x157410c8b2516e6)) (q (w 0x1fd2109c213097e 0x4c0ad42598a3a 0x18bc30d401382be 0xa8e10180a8853b) (w 0x11e2173c38b0fe5 0xc961f5871309d2 0x23fa193c35d1849 0x10521a2c22112f6))) (q (q (w 0x256c1d0438581fe 0xbc401c88a4874b 0xc7c191801302be 0x123a1d2c9cb074a) (w 0x1d7220ac5db0bce 0x1e2a225c75f01c2 0xc1a25bc0e10082 0x160c53b451b86aa)) (q (w 0x147e1fa866a8a3b 0x50448e8a6d0929 0x14ae24e845b0bde 0xbac06580dd0c9d) (w 0x32c229846c8a5b 0x15761bc8a028197 0x236a2b1c4c11475 0x13b424045918992)))) (q (q (q (w 0xfe61fc85268b3b 0x13fc2ebc4dd0a4d 0x18460ea8b2e8bcf 0x1f921c2c4ed0709) (w 0x31426c863d08aa 0x1a8406980d7019e 0x193e0a688ac8c2b 0x19ae24f813b1099)) (q (w 0x157c2ac82ab0b59 0xebc41a83b28557 0x19e60e187c68b5b 0x1672343c5cd0c15) (w 0x7ac04b459d8942 0x140c55a40978a0e 0x1a7627f8ab48d37 0x1a963158447178d))) (q (q (w 0xc3207cc0f90625 0x76c48f430d914e 0xf561e883d48da3 0x9bc142828b0b5d) (w 0x16be2c28542850b 0x312236ac50915e1 0x107c38946eb9122 0x116c51f8495095e)) (q (w 0x109424846fb8bd6 0xf4449744258842 0x2c8c24a46fd8bd6 0x1c0e2f583d70482) (w 0xe8a38ec4e919cd 0x399c28304fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389360799403214108672004),(9,17593863946245),(17,139103321989303),(18,12147826821),(21,18135842856281024290144260),(23,1139534415212847257),(31,3763541162837471248460),(32,16980287575),(36,113260906021007),(37,117661570228367),(38,972869339471618183),(40,74357719596934550942761128),(41,59847953106111429574983815),(48,1475820599486753849348),(67,596749970605233053198351302801),(68,9961593115210722435078),(72,77379554490089513994674321),(75,8301967165713808564359),(78,100067639189659),(81,19647295278696244109811718),(82,62870046294216368882516103),(85,72845344589573134576918664),(86,25388475337674377253666820),(92,30226355516597670351446041),(94,968391031027835033),(99,382823562593116179),(101,50583239565331),(104,85772108210197),(111,33852062992223840661471248),(112,16979255381),(117,8117526747124434444435),(124,117110136520857),(129,184664628830322705),(131,71939609662750368669941926),(132,83016819294239),(133,130857387475110),(137,68009715161141307633746065),(145,9445872508951535820977),(147,1031441424804364421),(148,125357211312192),(149,6494015113552454615174),(150,688320656035437137980463185938),(155,1031448570488528965),(162,118208171532420),(168,6715326495144419672197),(169,6912958551),(172,391835709717291015),(177,562980193548083225),(191,4259781443474712086255924619149459),(192,9224371956933029240979),(193,9224227823600260079763),(194,67077792981023),(195,7969961819875954598036),(196,119860794851527),(206,557121078272726585324201902213),(212,8228238736214193242252),(213,8523413693229625057414),(214,8117526747124300128389),(216,68010268423848631332905102),(222,2213847997219260760069),(228,130618134431408136),(262,454892702778163205),(265,100617462030489),(274,9445872512250003497128),(275,1139534415749947607),(277,17531453724441157293981700),(278,68010158000121807321170079),(280,1153060607593136300),(281,2089231806845254059076751080964100),(291,9076838540037728886919),(296,117108257235078),(299,14905478154053499658272),(300,1040422781777010770),(304,9076811516241478590662),(308,3763527634443584086020),(310,220455974060076),(313,140754468757724),(322,1153054011194450085),(323,125909249695949),(324,6383316631413488566420),(326,8744535901645330137236),(331,401455),(334,9335133494965008302272),(337,68009752068149049088393352),(338,609136020865042665324292497545),(341,9076879075184429613254),(346,35737282355232),(347,35737282273297),(348,32989308690452),(350,8523265057398552051848),(351,1040457422299537541),(359,77380587593326033643225248),(360,56630687506439),(362,6383334645262242160775),(364,1819489987612450848),(371,7932969247040450322582),(384,5838675987),(390,3394583748519789887508),(402,69219305189674169868632270),(403,562979093835259945),(405,104465886920854),(409,99517413433477),(416,99517748977817),(417,1108009767241474203),(418,1031441424804118661),(429,68725181521949),(432,19345063877848428137775132),(433,37479061866046405432672284),(434,37478951172067865758367772),(437,1837530776883953693),(438,463906499438460975),(450,1013428127954018461),(451,106115691282591),(454,7969862721992052097160),(457,864796143829500051),(458,720660062952030231),(459,105015575683230),(461,4538191810746502094868),(466,19647332212725034982252566),(467,9482495749231448629383),(468,716158662817661060),(475,819741999438700567),(477,1319609671501783044),(490,9076883578784258384079),(494,126457663250599),(497,224306412503116),(500,1139534413736255647),(502,6510190624),(507,47833118335001),(508,77379554490087315038904480),(509,68010194893606652984156305),(513,972865490711117959),(515,6107619350),(520,495443793135919174),(521,224854020571180),(522,999917878962077875),(524,9445746396616225054880),(526,557139516568425717738950090902),(530,1076479072627450006),(536,53331615809553),(537,508960090381459488),(538,563003284902903825),(540,4132476041012858945552),(546,129757741613093),(548,30225543832836829366861830),(549,1139528367697477686),(556,14757800630218742456338),(580,391858251249369095),(582,14966907031),(584,999917878962077846),(587,270245118056046617),(594,1139537711398584407),(598,50583642497050),(603,139103254085719),(607,1884388),(609,7382360095),(617,982941922646356913473246666773),(621,37480131907821365579317276),(627,9076870067985174937806),(637,8117351106189076889745),(638,77380587570810235804811420),(646,554661822473859659052858130574),(647,344406633628672050464643844893978744045718),(653,562985691106394148),(654,1139543212379906212),(655,32946770778245046251143196),(661,8486470664936548933766),(662,1744497694461101755688331256176646),(663,222108194734179),(665,9224480048822248685746),(672,16979255380),(676,567041827846159105529970335794),(679,61029808267346),(680,1153060609002872996),(686,7382458423),(688,1026939476591943827),(689,68726725288027),(694,1108012514208432215),(699,68727060865084),(712,563009333559468052),(714,77380550699847784177467564),(716,8389533799),(717,8188207183),(718,8301994207652605010068),(721,13503566162689427882047),(724,72845418439608621499465870),(726,1153027619962527904),(727,1085493419445952708),(738,9335137998563561709737),(747,77379554490088964776173728),(755,77379554476576516559511712),(764,1153054008711561385),(765,499771),(768,9076816018191502762162),(774,68726725247036),(775,563009333223759925),(776,292756517445337105),(777,140754468741339),(778,1002760449472315026431040233493),(783,67074370428967),(792,213856219611140),(793,869295345208918175),(794,216055242866692),(795,218254266122244),(796,140750441799847),(797,213858904293420),(798,222652312633348),(799,224851335888900),(800,131955757457494),(801,16980295765),(802,3318031),(803,126999432011831),(804,53332421115933),(805,3186967),(807,549710363957796166458557046929),(808,722987209224346665920328048644),(809,3318043),(810,3318049),(812,3219749),(813,3252517),(814,824242854582960260),(815,3350821),(816,3186983),(817,30240126918697),(818,3252519),(819,1040432130579177619),(820,216057927548972),(821,1013428126947205273),(822,217707194990636),(823,626473226597592426626728304788),(824,222105241501740),(825,990910129817165977),(827,68725651243067),(828,3579051185407118221334),(831,3350847),(832,1040435979809554582),(833,27203708975695270909239300),(834,3689754181594427990020),(835,68725651243059),(836,3252551),(837,3318087),(839,222657145061452),(840,33854018585810625662386222),(841,217709342736460),(842,14647120165776485146642),(843,218259904036963),(844,224307217989731),(845,74357239914028594649227399),(846,74357239927539943622721671),(847,3252585),(848,3318109),(849,67103352950438941372235908),(850,8892344074404938391697),(851,9445872508950864920789),(853,1134992872366907445),(854,1867817),(855,563017030140600349),(856,18135842856281025699545094),(857,1040437629076996246),(858,1884273),(864,1040455772025577638),(866,77380587593322185352274077),(867,140754468700371),(868,9445872497405791477908),(872,436884902009708561),(873,391842306719981593),(874,9076784491345179041942),(881,1085469776657350801),(882,3579060193705750372372),(885,9076667379610174193814),(892,1966310),(893,4685803661782650067636854369468548),(894,8523409190731657134287),(897,69823436044574057783697543),(898,99517749108905),(905,1031444175731146949),(909,9076838540037863366854),(910,77380144799408472895103136),(917,1139541013222342862),(921,59927746158624),(922,14831853600),(923,864791194617176128),(927,77380587593330983257678030),(928,15436906664),(929,126458870956128),(945,77379554481078466382405785),(975,1040379346839592985),(979,1648379043114541134),(980,1040379347040919577),(984,292766964819157021),(986,1107989974220185750),(987,959372835650085017),(988,1024062),(989,8389058591),(990,1112510068535361684),(991,679998),(992,108313439240333),(993,382838957635182617),(994,382838957366747161),(995,382835107532316694),(996,2028384578034299038793861311807492),(999,6641530511650326749316),(1000,30830818381368988665061396),(1001,4161200150),(1002,5838888982),(1003,959353042293014660),(1004,34088551882774),(1006,563003285574426644),(1007,99516071190662),(1008,8389361724),(1009,87421443301508),(1011,47833453682713),(1013,1842001386330562566),(1014,65287639638491247896166430),(1015,119307280056404),(1016,119307280056406),(1018,1024110),(1019,8389255183),(1020,7382687766),(1021,855784545856987271),(1022,8389509182),(1023,4362526742),(1024,8389140535),(1025,126459139850336),(1026,869283249036443676),(1027,869295344537821337),(1028,57429843203460139597349006),(1029,99517480640660),(1030,16577372308),(1031,106115355779241),(1032,30240126828564),(1033,35737819283488),(1034,1153060609002799278),(1035,1376369),(1036,117108257234996),(1037,84122639433780),(1038,1153060609002873052),(1039,140754468831411),(1040,3320765255823988736044),(1041,968374537145360519),(1042,12147990675),(1043,14295670931),(1044,117110136283270),(1045,59848580340445931772117127),(1047,117110270763161),(1048,121510330744989),(1049,12282405012),(1050,105015844151461),(1051,1153060609002799309),(1052,238713322386694149),(1054,609134207144267343705889005718),(1056,869294245496037512),(1057,9297843613625530097688),(1059,1085473624411111560),(1060,1819489987612475424),(1061,68010047053911997807755400),(1063,745534),(1064,7785350250756039655556),(1066,1139534415481462938),(1067,46733808001044),(1068,1040428282288341127),(1069,1957950),(1070,9445818464105330647209),(1071,5838921759),(1072,118207768879236),(1073,689133764974657566),(1074,968374537145335958),(1075,100615582834820),(1076,1085473624411127944),(1077,1153027619291373721),(1079,32989040254996),(1080,67707742059733873673289876),(1081,8389492796),(1082,35737819299878),(1083,707149264137011332),(1084,86321931657350),(1085,7969714102104837128325),(1086,711652310518341665),(1087,53330676416543),(1088,31133160660864922755940356),(1089,32989040255012),(1090,1966121),(1091,100617461989524),(1092,1139531116677685405),(1093,34088551882790),(1094,1040457420286337199),(1097,100617461932165),(1098,8389492828),(1099,35737819324454),(1100,9335160511064878760114),(1101,436895898602479645),(1102,1153054008711504032),(1103,1153027619291390109),(1105,67626139820052),(1108,414377898519330836),(1109,1153027619224346784),(1110,549700692145356836058130727057),(1112,116562259910788),(1113,9076816018191838306482),(1114,33854018585804027250196524),(1115,1085498366040080493),(1116,563017029805252677),(1117,9076653868811292082326),(1118,1031423831812767891),(1119,127005875298344),(1120,127004800630824),(1121,12282134580),(1122,81919790981188),(1123,12282405028),(1125,292763115857379348),(1128,382836208453320729),(1129,125906363785389),(1130,1031448573710205077),(1131,125909248548901),(1133,563009333223923732),(1134,106114684551231),(1135,563000536661000252),(1136,382835108740366361),(1137,3136194219649335025689),(1139,53332018462749),(1140,68725986533401),(1141,126999431987255),(1142,108308070047826),(1143,9076879075184429351078),(1146,30240126844950),(1147,972894631594459229),(1148,139103053717710),(1150,117112149426308),(1151,1031448573777313925),(1152,47833453846550),(1153,238708374114467845),(1154,869299193499607197),(1157,62870636653085369849487502),(1158,63475357754257671850197139),(1159,959367336615452819),(1161,8117553768722198667412),(1162,382841706145816605),(1163,562996686222671901),(1164,53332488216605),(1165,563017031214342189),(1166,999917329071923353),(1168,67625804243023),(1169,972895731307806868),(1170,8389140511),(1171,68725181423645),(1172,113260906135695),(1173,7822122132367738052740),(1174,1153060604975915181),(1176,972895730301067411),(1177,118209782145156),(1179,79167588868105),(1182,125356876406952),(1183,1107994922022486151),(1184,131957435981998),(1185,4095641104608263618604),(1186,1071983720276615343),(1187,968391028141875336),(1188,1153054008711315615),(1189,77379554463065167451390111),(1190,77380144799408473029337248),(1191,77379554476576516559077533),(1194,972865490711134341),(1195,99516809453721),(1196,140750441668753),(1198,1153060607593193620),(1205,9076811516241478590614),(1206,8117409653534122811540),(1207,1884201),(1208,1153060609606951141),(1209,1108012517093875847),(1211,68725986549789),(1212,15235195044),(1215,1040457422433992870),(1216,140750441676863),(1218,1040432131183132807),(1221,1031423832416747653),(1222,9335183005420965167254),(1223,9445818464106471612592),(1224,1040435979809628310),(1225,435805372385088021483240956039),(1226,954848893111279751),(1229,7969952822021810364549),(1231,138548934615101),(1232,7896021713497137275014),(1233,35738154696735),(1234,35737684926493),(1235,391848905400557599),(1237,1867889),(1238,1139529467276009619),(1239,562985691240456221),(1240,1040432130780553366),(1242,16040017982),(1243,12148162693),(1244,382843355748802580),(1245,563000534983155732),(1247,1787959290313760772),(1249,968373436358566035),(1250,25993897505195122300600324),(1251,490942942623146004),(1252,47832917008403),(1253,34088551653395),(1254,968380035039142047),(1256,436896998315204629),(1259,725166955476254736),(1260,7382425631),(1263,3691388975),(1265,483359),(1266,30240126787609),(1267,8187682863),(1268,9445872497403442266260),(1269,483383),(1271,990910129817288852),(1272,67076719501344),(1273,68723839295520),(1274,108312969494662),(1275,35737349513248),(1277,8117535783463230546077),(1278,1564794),(1279,74356870862035935812698271),(1283,72845418376549429549342860),(1284,8892371093253319286929),(1285,33853944789827131569438764),(1287,1085494518957400239),(1289,3320765255824458498092),(1290,50583642480708),(1291,1139540462862188716),(1292,117110270763165),(1293,9445818439365110784145),(1296,19647295310230786880356356),(1297,8412688192243149996164),(1299,1153060609002873019),(1300,9076883578782177681577),(1301,1153060609606951085),(1302,9445872513900143394990),(1303,68725986992160),(1304,68725986557981),(1305,132504104681649),(1306,9297978721614351212598),(1308,9445687834968802443280),(1310,74357461319984127709347974),(1311,8523395679932774531204),(1312,8117490718327281189009),(1313,117110136520861),(1314,7895918079571503816727),(1315,33853944789819434383802372),(1316,2271899776764091374508365482336317),(1317,463904850171019311),(1318,7674638256168252850309),(1319,292766964148019217),(1320,563017030878896181),(1321,123709890928846),(1322,53332018733085),(1323,9335065917328211574932),(1327,8449491581454282096700),(1328,1085493418036592804),(1329,1031448573777092741),(1331,1966248),(1332,68725986730013),(1333,1139543209829392544),(1335,609136020532996765652402487430),(1336,1139548160047939757),(1337,1085493419445756077),(1339,129757876101284),(1340,129757876101316),(1341,127008961830981),(1342,824246153117843588),(1343,100615985488004),(1344,9076770979996407218326),(1345,1153060608667295957),(1346,7969961830873688367239),(1347,68725987041312),(1348,391858252256043033),(1349,35737819324438),(1350,990910679573217413),(1351,7969754636151019479173),(1352,436899746758762521),(1353,108314043252870),(1355,139102516584605),(1357,436884901674262557),(1358,125906229469332),(1359,8117490718327281188997),(1360,8523368657784919343254),(1363,1139548160517644445),(1364,14647165178680061501444),(1365,9076770979996205965462),(1367,972894631594926228),(1369,8302007727800557535380),(1370,9076798002144061571207),(1371,8191327264457945718919),(1372,74357793383910848532627591),(1373,74357461301979076927676551),(1374,1139543212245663908),(1375,1139536611954204825),(1376,1139543212782297220),(1377,716156463525970052),(1378,74357129229057803783684231),(1379,1139528917520195737),(1380,869291496649785503),(1381,562980193548083220),(1383,14026547292),(1384,53332488216601),(1385,1130525566757953671),(1386,35738154688537),(1388,968373436022988947),(1389,8302007728900203028615),(1390,1040457421158785193),(1391,35738154885168),(1394,77379554490087314971697305),(1395,391848905400557593),(1396,9076798003793396162695),(1399,609136020754362200886062203014),(1400,9076798003793396162710),(1402,7932955736241568268438),(1405,972885831676248197),(1406,139105000063069),(1407,454893802491289620),(1408,53332153065504),(1409,47832447107094),(1410,131957436039345),(1413,47834460635158),(1414,3320765255824324354092),(1419,563003285440069692),(1421,563000534513369133),(1427,869295345141883030),(1428,47833118138393),(1429,238718270792957957),(1430,72846082459332233862955144),(1432,9335065917328211648672),(1433,1153060608197492909),(1435,869291496649777305),(1437,391851652703002645),(1439,1130524467044843668),(1441,53332488495129),(1446,121510263562405),(1447,1139543211977056432),(1448,77380144799411771630887057),(1449,125357547167876),(1450,8302007727800892760212),(1451,9482495749231247368342),(1452,1139543210634780829),(1454,1884261),(1455,1139543212245655709),(1456,1884328),(1457,83572547723273),(1459,140754468577477),(1462,391843405828882440),(1463,1153060609002799277),(1466,47832447107091),(1467,563017029335531597),(1468,7969961813278951940243),(1469,8301994206003068993669),(1470,1966308),(1471,77380144799411770892746909),(1472,7583981647),(1473,1139534415213011140),(1475,47834258989081),(1476,3763487110841554223108),(1478,123709689569425),(1479,722987208486467894123423760388),(1481,68725986828317),(1482,30240126918694),(1483,56628540252207),(1484,999917878961954963),(1485,454892702778335252),(1487,7822239241351682293785),(1488,77379554481079565961142425),(1491,247606143699950350403966746630),(1492,37782363340203725060235317),(1494,391847256133115929),(1495,1108016365720846375),(1497,117661570228361),(1499,1108016365720846471),(1501,9076766458802244731033),(1502,972865490711109768),(1503,45944493992313765820006417),(1505,382835107062530056),(1506,7969952794534355206277),(1508,47832447107097),(1509,47833453879321),(1511,391843405828792327),(1512,549493036447842323),(1514,7969961814378463568008),(1515,4161200166),(1516,1139534415213011077),(1517,35737349382169),(1518,8302007711304795758728),(1521,968380035039019167),(1523,436884902143983641),(1524,30225285519868054475153412),(1525,68726725238869),(1526,968378385771577497),(1527,16577372324),(1528,97311141584928),(1529,7969952812676565639318),(1530,1040455223410417817),(1531,454896551270432809),(1532,17531453733450004876681220),(1533,68723436593188),(1534,8188125263),(1535,33853944789819433645621292),(1536,53198971810221708677349513),(1538,68726724976693),(1540,30829748429675369062522886),(1541,222105711403052),(1542,563017029469773901),(1545,8117454689530262225029),(1547,33551012273072582468943916),(1548,19647332235249081842548777),(1549,436895897461628957),(1550,391835709247488007),(1552,8389255239),(1553,68725315878991),(1555,68725584339004),(1560,139104060407918),(1562,67077591801911),(1565,100617461932185),(1566,127006881923134),(1567,77380587521253595392770207),(1568,9076838540037124972679),(1571,106115691372716),(1572,9076667379610442629270),(1573,50033617788953),(1575,224308627095628),(1577,1783494178157273166),(1578,139103052759068),(1580,1783461190794838047),(1583,869283249036984348),(1584,1085491218207924384),(1588,1085493417432424617),(1589,66498041377793905100300436),(1592,67623992074276),(1593,2028401911310838193864330094723078),(1594,1819489987679658030),(1595,563000534983155748),(1597,1153060609606394021),(1598,144128933447737351),(1602,125906363785385),(1603,105015642783903),(1606,99516339626118),(1607,563000537063768090),(1608,123709085573136),(1611,66497340320449363042345108),(1612,8892371092701952942230),(1613,10847144917140509089798),(1614,1130507972356915350),(1616,6235720160275651002503),(1617,139104060465372),(1618,761192459464155270),(1619,1013432526336262303),(1620,490925348289396781),(1621,1819522976518250549),(1622,76473450434700800018735264),(1623,67074571862063),(1624,65287897906426778783719557),(1627,1867944),(1628,8302007711304795758740),(1631,7822243731756700311687),(1634,9076883578784056729766),(1640,131953609588777),(1641,125908309942441),(1642,1112515016270454948),(1643,74357830277398993468489897),(1644,139103322218702),(1645,3136216737647807332357),(1646,9076694401208206639236),(1647,1035927981732978822),(1649,1085491219885859020),(1654,72846303851796762539057302),(1657,37479061866046405432614940),(1659,1153027619022962847),(1663,436871705521192977),(1666,454910297111830548),(1667,140750441807935),(1670,9445872508951670333652),(1674,125359359328352),(1679,131956697989216),(1680,106113677860960),(1683,10805321820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2680955,get4 s2680955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2680955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3a39dc5310d81 0x62a39ec0cf06be 0x28cc316418b8966 0x1d1627f8af08967) (w 0x11ea284c5090e25 0x3cc2ce474789ca 0x117c076847a8b3b 0x1a8e28286a28e93)) (q (w 0x5d423d802911f9 0x7dc276859d0806 0x125609a84948e9b 0x2a7a3a8c3bd1565) (w 0xabc04f475389e2 0xabe0a28a3e813f 0x1d562f7814d12d5 0x8aa3abc3d71509))) (q (q (w 0xdf41b0422b85e2 0x78c4a442f186f2 0x17a425c860286c3 0x12d42f443438686) (w 0x2d605980b50926 0x12c437d80bb0bd1 0x116c05a847b08fa 0xf5205ac5310bd6)) (q (w 0x161453c40bb8bd6 0x2d223ec71307ab 0x17bc24c40b58016 0x10a404f4499829a) (w 0xbc61b882f0813f 0x10a61bf81170fa5 0x48a258c3770c45 0x7434241238c4e)))) (q (q (q (w 0x12e60e18516896b 0x193a2d1c5a30c41 0xf5c550460383c2 0xbf40a383308c9f) (w 0x3dc4cd46858bde 0x1ece079884a8df7 0xe0a274c4e907d5 0xa7c2fd882106b2)) (q (w 0x19f42f986210fea 0x18ac38e45fb8d1e 0x1f2e1e189ee8cfb 0x1d4e0fb80ef0ea5) (w 0xf123e6c1e910e1 0x1bc23e9c02d0802 0x1f6e3a5870b01e2 0x20423f2c5650f19))) (q (q (w 0x1fa648180d3002a 0x43e08781150c6d 0xda61b983690c75 0xcd21b9c4650c01) (w 0x17b41228945055a 0x2de05b8832855b 0x2642232c14707b5 0x17a419f88330166)) (q (w 0xbd429885ed016e 0xc5c07688d4816f 0x14c41228275043e 0xcc2122c0b705ea) (w 0x17b412282f50166 0x1fce10f83168c03 0x1fcc13a84650559 0x1b042ad84210c02))))) (q (q (q (q (w 0x17b400680b7048a 0x262a05bc2f50a62 0x1b02122c22111aa 0x14c42f68249127e) (w 0x91405b800f05ea 0xfaa122c2f50a62 0x17a422e87130b5e 0xf6c0278335067e)) (q (w 0x29cc13a82f50aae 0x17b41228531141e 0x88400743358b4a 0x3a232c249067f) (w 0x924232855791fe 0x2dc19a855f08cb 0xcd62f682450a62 0x155e00782210aad))) (q (q (w 0x2dc29884650ab5 0x2502232c5ed048a 0x924360804f055a 0x2dc17a85310aae) (w 0x119419a8465048a 0x17b41eb8c40848b 0xc44fa8316855b 0xcfc2a34335801e)) (q (w 0xab405b82f5066a 0x226205bc531048a 0x14040d8424588c2 0x4f44c241b182fa) (w 0xcfe0a78984866b 0x1c3a232c7130a85 0x1e243a7879d122e 0x11442628c8e8aaf)))) (q (q (q (w 0x16be17d883488a3 0x30fa2f4c85f0e49 0x722300c1f10c52 0x2d3428e41c9819e) (w 0xc82360c58314f2 0x18223a7c31f1936 0xe761ac839d04fa 0x1fce3dc829f0fe9)) (q (w 0x44a3aac5050ea9 0x7a4650411383de 0xd160808344905b 0x1a72173c14d05cd) (w 0x118c24a446188c2 0x1a762f789fe892b 0x20523d9c4a10f65 0x189c36248158c4e))) (q (q (w 0x20ce0f088ac8d8b 0x252241dc6271039 0x189c167483f8c56 0xc60188c12859f) (w 0x1112109c2130e95 0x11a43078c770aea 0x682222c355076a 0x12d423644698f82)) (q (w 0x292450a44b588d6 0xf7c2628c2717d6 0xa8402843df889e 0x12d2028c5c30ab6) (w 0x1fd2150cc0d1846 0xd6452744b58a9e 0xf7c29c8a148a9f 0x202a1efc4c517d6)))))) (q (q (q (q (q (w 0x10aa262c5ed1452 0x23b456e442b8876 0x2df453389270e96 0xc5a307c4d50df2) (w 0xbac3a58219191a 0x202e5be8a6705d2 0x1a3c62981770959 0xde429786970ca6)) (q (w 0x2dd4405831d0ba6 0x153429a844f0452 0x1d6c3dd870b0be6 0x14c453384830356) (w 0x3843c386f916fa 0x303430786f904b2 0x3843c38c230be6 0x90412c4177889e))) (q (q (w 0x299c37c878702ee 0x1e1a0bbc44f01c2 0x7c441f41ab81c2 0x2de05b874a84b3) (w 0x1b0c2d144ad8eb6 0x16c41ef803e8a5f 0x17cc606854d02ee 0x113c07087871846)) (q (w 0x14be627852e82ef 0x5dc3c384b50f05 0x220a0bbc0e1089e 0x12d61ae88730502) (w 0x183e5be82e1196d 0x1e32329c4c90c15 0x20fe3cb880b81c2 0x21163b681770edd)))) (q (q (q (w 0x344238853911b5 0xd7c24b4539831a 0x212e09f800e892f 0xce619d8339063d) (w 0x2a0a19dc0f50631 0x26d42e1484d8c4a 0x864458805090a7 0x29dc29885eb0442)) (q (w 0xfe44a5405194f2 0x11c35143f98a0a 0x127c0f5895502e6 0x1e3a351c13b0cd6) (w 0x2bba436c0e10082 0x177c2ea83e515a6 0x103620687f4911f 0x22461aa81c5073d))) (q (q (w 0x1cfa44cc3550745 0x189c2e0841b11f2 0xb8425f85830b8a 0xeaa20dc6f916c2) (w 0x175a166c7c1059a 0x138425d45c18a02 0x15543fc44bb82fa 0x171643b887089c3)) (q (w 0x9d22ebc3db1479 0x18fc1b5473f80f6 0xbd44324007800e 0xaf611f82bc8f83) (w 0x1b8a432c901063d 0x1f8c0b742dd85ba 0x21de39988728dc7 0xa3a450c4cf1521))))) (q (q (q (q (w 0x4c44047d38fa6 0x144c1f78606914b 0xc0445248a7899a 0x22960e187e70232) (w 0x31a2456cc210d21 0xb842c382150fa6 0x936022824c915f 0xc4a456c4551159)) (q (w 0x28ca458c2f901ca 0x48e1708123127a 0xfb428b827b182d 0x12c414b884f13c6) (w 0xddc0e383a11346 0x12c606d8aca838f 0x338a1f8c3f11171 0x1043c344dd89ba))) (q (q (w 0xe1c10f8318909f 0x232608882329173 0x1186230869b07d5 0x179a34dc53114e5) (w 0x10440545e78936 0x233627289129017 0x1d2a467cacf014d 0x1043be48d98632)) (q (w 0x23b623e83ea91cb 0x1d12478c64f001d 0x4fc32748f3826a 0x8ae179822a91f7) (w 0xeca01fcc23007d 0x15545e542f38246 0x2406264846c91fb 0x96a3ebc0fd0fad)))) (q (q (q (w 0x140425d425b860a 0x12ee1be8a4a860b 0x240e02080e10f21 0x241e0fd84ed0a4d) (w 0xc7c19c829919e5 0xfcc52342998642 0x7c29f8a468673 0xfce40888db08e2)) (q (w 0x2b0a117c22f1729 0xc6410b87cd105a 0x239e0e688e68f9b 0x1a1a484ca931245) (w 0x1a1e24b835f099e 0x102c01d88a51711 0x2a1c3f3851707da 0x4e0e1801302be))) (q (q (w 0x2e6c10483f1148d 0x2c6c30388a908e2 0x240426485d10b96 0x6cc21381ae8077) (w 0x102e0eb85148367 0x1c32213c2ef17a1 0x1e3a452c70f02ee 0xa8a454c79902ee)) (q (w 0x2d8c0af42a385ca 0x3002488c6f10e72 0x2442489c2bd047e 0x46410181b71932) (w 0x80437881f10e46 0x311c2fc49178efa 0x1b4c3a582f50e0a 0x1b4e378862b16c2))))))) (q (q (q (q (q (q (w 0x244448b82e11225 0x1c2c39181190da6 0x7ec0f882030de2 0x1b4e3be81b70402) (w 0x3182488c3670f71 0xfaa369c7850da6 0x126c4a6871d0bce 0x2e64546800e8bcf)) (q (w 0x118452983eb09fe 0x244e22d849b0bde 0x984210885d16c1 0x244c21d85030dfa) (w 0x18ac22d849b0bde 0x1c0c11f812a84c3 0xc9465b82e1097e 0x80c13083e507ce))) (q (q (w 0x126c22d85e70402 0x4ae3c2862b0da6 0x1e1211fc4d50a71 0x2efc36c426198c2) (w 0x7ec13043e78de2 0x8c493878684c3 0xf9c39144d58ef6 0x1d2c63089cd0406)) (q (w 0x5dc3be873909aa 0x8fc3c043e78ef6 0x8fe0118787190a 0xf9c11f89270e95) (w 0x1e14130870b01a2 0x4ac3bd80230f0e 0x344100889c81a3 0xeca068c7850c56)))) (q (q (q (w 0xb6c38584cb1a4e 0x8fe48c87228257 0x32da130c4cb0272 0xf9e18d8927095a) (w 0x199c15e83a71949 0x189c3c383e7057b 0x4ae38586b30256 0x119c1f3c8af097d)) (q (w 0x4ac2f78b270dd6 0x84a26ac12b16c2 0x1df42278b611136 0x1c2c130812b09aa) (w 0x2a3c43385c48257 0x119c2518b61074e 0xf9c375421383ea 0x17bc0a08b61164e))) (q (q (w 0x7d444e84670426 0xeaa109c77f0256 0xe2c09c89b105b6 0xe0420688b484c3) (w 0x1c8c3dc87f50a26 0x182c1a7835d04c2 0x132418d8cb7095a 0x7d453587870be6)) (q (w 0x84c2a6877f0256 0x84c15e878501a2 0x1e1409581f5113a 0xcaa095c0d10efe) (w 0x219c00782491222 0x684130818a8427 0x62e138807f032e 0x122c45388ad090d))))) (q (q (q (q (w 0x5043be87f30fea 0x1c2c0c586b3021a 0x3443bf854d14d2 0x3dc53587870be6) (w 0x62e3c2812b0ef6 0x84c0c5882f0e95 0x29ac3c3812b0ef6 0x2444197418b8f0a)) (q (w 0x17b40c582fd0266 0x62e3c28a6b0f0e 0x17845348a2b0f0d 0x219c00786b3130a) (w 0x5c2109c1f50e16 0x127422d81410df6 0x1e1a15ec0f711ca 0xaf615e83a792ee))) (q (q (w 0x3c109824916ad 0x7a439182bd10ce 0x1e1a109c1f50e16 0x1cc4a388e514d2) (w 0x84c005800d0cce 0x7f4385882f0e96 0x1dfc3c2818b03ea 0x36095877b01a2)) (q (w 0x116c0a0850f1239 0x239440a85ef093a 0x1dfc1c48a690f0e 0x62e0fa870b03d2) (w 0xbf400787fb16c1 0x1c8c15e8867065e 0x7f60fa870b03d2 0x7f42f788e5074d)))) (q (q (q (w 0x7d438581e90e46 0x2d820c5c77f0316 0x1dec0c5874b0f6e 0x7f60068b608317) (w 0x17cc4fe82e10755 0x62c535878703fa 0x3443c2812b001a 0x4ae50c874a801b)) (q (w 0x189c2c587350c35 0x1c8c0e189110f0e 0x1b620c5cc470716 0x70c0eb87231436) (w 0x1bc40c585150c4e 0x207435641fd8efe 0x189c2fc86270e72 0x1bc40fe84bd0316))) (q (q (w 0x10c434941fd8efe 0x1b645b1815f021e 0x6dc0f181f90e46 0x1c2c26084cd0de2) (w 0x16a2109c739099e 0xac2047c243011e 0xc3a046c243011a 0x90e1ae88730502)) (q (w 0x1c8c36c805b0d05 0x7e40b0815b13e2 0x1ce2140c1b703c6 0xb9417086d919fe) (w 0xa040c583aa857b 0x1304267870b0be6 0x7f43c382bd099a 0x3443bf800d0de2)))))) (q (q (q (q (q (w 0x6dc1d542818f0a 0x1b6408a8c7c8713 0xeac63581f90e46 0xe244f883e30c7e) (w 0x133425e818b05c2 0x17cc267870b0982 0x1dfc3c281fd0f0e 0x31406980c101a2)) (q (w 0x7e600686f10502 0x243c00787cb196d 0x57c3be81150e46 0x18fc01a805902b2) (w 0x16639c89f107c6 0x6d40bd873f0351 0x524045808d035e 0xb942cb81ad001e))) (q (q (w 0x1c8c36c87f5121e 0x84c02c81c303ae 0x30406980c503f2 0x1dec38585f30502) (w 0x133426484cf0982 0x7f43c3818b097a 0x1bc4068877f0f0a 0x1fcc3384059801a)) (q (w 0x17cc305834f06ba 0x28ca046c0350c7a 0x6d20d4c1e312da 0x129c2858099029a) (w 0x5ec13a848107d6 0x233403f802d0102 0x3c03fc1a10336 0x3143bd890f011a)))) (q (q (q (w 0x1dfc378818b01ae 0x1c8c0f181fd0f0e 0x9d404783ea8103 0x1b64007807b00fa) (w 0xec3bd8cff00fe 0x66c0bd817d02f2 0x78c0d480810342 0x7f43c3818b0e46)) (q (w 0x1bc4068877f0f0a 0x2b4439c8059001a 0x3437880d10efe 0x2b44378407f80b2) (w 0x129c28583ea8103 0x120403d807d1066 0x1dec67f83b50db2 0x3c0a4803b0042))) (q (q (w 0x66c03b817d02f2 0x20439181e30342 0x44069805d0412 0x1e140fe878700fe) (w 0x3437880d10efe 0x233a010c73900b2 0x22c0a481af0326 0x243c07e86d9001e)) (q (w 0xec3bd82bd19fe 0x304040872303c6 0x1e140fe87870316 0x3437880d10efe) (w 0x6ca02ec73900b2 0x29340ca80750292 0x10fc0498a070152 0x233427b83eb00eb))))) (q (q (q (q (w 0xaf467f877b0db2 0x1ce437887850076 0x102c36c403b83c6 0xb9403a40778de2) (w 0x233427b83eb00ee 0x62c01d80d70ef6 0x1dfc3c281fd0f0e 0x16400686f101a2)) (q (w 0x1c8c0f1805d0042 0x1bc4068877f15a2 0x1c8a010c059001a 0x841708ad1120a) (w 0x62c02c86870e16 0x340fe87870de2 0x86068877f0f0a 0x1df401dc9d10fb9))) (q (q (w 0x13245688723139a 0x1663bf8a190ef6 0x1d2c02c88e90e15 0x1bc40fe87870042) (w 0x3443c2877f001a 0x8610e833a801b 0x16626484cf0e19 0x1e6202ec3ed09b5)) (q (w 0x12dc3ca407590da 0x19a433d838280ef 0xa24146854480ff 0x2361a387c28103) (w 0x23e15a8c7505b1 0x2e9a04cc37307d5 0x1df2054c309018a 0xf041f54149894a)))) (q (q (q (w 0x62e2e68a5082fb 0x104a0cac14b0c9d 0x62c18441b586b2 0x7e649988f08317) (w 0x1c1a0fec1d11461 0x5243c342139726 0x16941e8810a8293 0x876646870c8217)) (q (w 0xa0617c80ed062d 0xa263a580ff0631 0x20c0d081a7033d 0xf4296408389ee) (w 0x2a2c44b830b033f 0xc720d3c2eb06e2 0x67e175831f033e 0x8ae18f822b0645))) (q (q (w 0xd54146c2eb1831 0xaf64258a3e856b 0x28fa16cc9090e95 0x1d1a15ec2bd026a) (w 0xdc415a42e588ba 0xc4e189874a856b 0xc5e2fe84e30c31 0x1c6a18cc11f1489)) (q (w 0x3843b74373882e 0xafc2eb43898eda 0x23ba15fc5310012 0x15341148c090522) (w 0x26617f8098874f 0x56a17fc35d0cd9 0x32a430443c1818a 0x134c33643e786ba)))))))) (q (q (q (q (q (q (q (w 0x102e175832710de 0x11e2218c6430ef5 0x15f4349443f8e26 0x3642448637174e) (w 0x18342e585f50192 0xd7c58d860b10de 0x248430540c985d6 0x4a064c35f0192)) (q (w 0x5ba009c3010232 0x1d2a06cc0f3093a 0x11444104479936e 0xa0c1c081a5081a) (w 0x182c28a8513114e 0x13242f988950f72 0x14fc23841a593c6 0x1ee458685fa88a3))) (q (q (w 0x12260f188cc8903 0x122e5b080bb196d 0x302a252c6c11075 0xe143a544a790ee) (w 0x3fe07f874a870b 0x12b62c1871314f1 0x1d2a222c445162d 0xd544dd40f181e2)) (q (w 0x79e0f38cb0896f 0xf9a17cc2f90e95 0x15dc05444d58ba2 0x17cc48d834f05da) (w 0x136e3138b6e8153 0x188c3df85550909 0x72c06788ca8a1f 0x294413c8c708a5b)))) (q (q (q (w 0x14e61a887330746 0x1c3410e808b1215 0x846108874a843b 0x1d2a188c3110e95) (w 0xccc3a54315862a 0x16a63da874a8667 0x1d2a07dc0fb0e95 0x3943a540e981d2)) (q (w 0x3b6076874a81cb 0x1d2a07ac0f50e95 0x85c3a541018202 0xbd617a874a842f) (w 0x1d2a17bc2f70e95 0x87c3a542198432 0x886110874a843f 0x1d2a111c3030445))) (q (q (w 0x231c3a545c59082 0x17d6449874a8baf 0x2722fcc8870e95 0x943a5409d8606) (w 0x2f605e874a804b 0x1d2a2fdc92d0e95 0x25e43a5460d9316 0x199e4e1874a8c7f)) (q (w 0x1d2a33dc93d0e95 0x22f43a546839342 0x1b4e4fd874a8d67 0x1d2a2b0c5610e95) (w 0x27a43a546fb939a 0x1cce521874a8e07 0x1d2a39ac8290e95 0x234c3a54225844a))))) (q (q (q (q (w 0x1d1e54e874a8e7f 0x1d2a3daca930e95 0x1f7c3a547dd95b2 0x19ce339874a8fbf) (w 0x1d2a3fdc80d0e95 0x2de43a547b78f6e 0x20a61818b9e901b 0x1d2a417cbef0e95)) (q (w 0x30ec3a54833931a 0xd061a0874a9077 0x1d2a412c8250e95 0x2cc43a54841990a) (w 0x21de52b874a9097 0x1d2a443c95d0e95 0x33543a5489392ae 0x227655f874a9137))) (q (q (w 0x1d2a456ca970e95 0x3e43a548af99a6 0x1c16382874a81f3 0x1f3a1a2c3450e95) (w 0x1d243a547cf8606 0x209e413874a8e93 0x1d2a300c6010e95 0x29cc3a544c5898a)) (q (w 0x155e1818556917b 0x1d2a463cc8d0e95 0x1443a54127824e 0x1f063e0874a80a3) (w 0x1d2a19dc33b0e95 0xbcc3a547cd8f9a 0x22e645c874a85e7 0x1d2a140c2810e95)))) (q (q (q (w 0x48c3a540218042 0x22c6458874a8247 0x1d2a0a4c3030291 0x8743a543038d36) (w 0xee442b820c843b 0x11bc2e888e08773 0x5e00b80150d37 0x5723a5c5e90f11)) (q (w 0x8244084857937e 0x336c18748cb81ba 0x198c5fc48cf81ba 0x2caa469c2eb0642) (w 0xde446948f181a6 0x81e10482071116 0x32626780c90a25 0x10fa104c2f70629))) (q (q (w 0x1d3221fc49b08b6 0xd2c0da45138942 0xd2e0f28b7e836b 0x21345ec8ac11705) (w 0x18dc1f686928e9b 0x321f6c0d302ae 0x176c18a484d8ae2 0x11c41f883f291a7)) (q (w 0xfca1f8c5f30992 0x30221f9c8db138e 0x11262248c7306a2 0x2944484c3f50b01) (w 0x2082485c3550c16 0x189c4a4491393e2 0x24761748314922f 0x132425b83550889)))))) (q (q (q (q (q (w 0x247e0788174888b 0x100a490c63f11a9 0x82c484492d8946 0x9ae1358bfb180a) (w 0xd5435584ed0f49 0x10dc0e885189213 0xedc18c875e83a3 0x10de22e83ea8633)) (q (w 0x2f245e584e104d1 0xe7a22ec0d3023e 0x47c1c144a7894e 0x14bc22a867f090e) (w 0x27cc48943838d22 0xe8c26684c104fa 0x1f8452881d9195e 0xae213ec5f306aa))) (q (q (w 0x111c0484487868e 0x9e613c88828123 0x15141da82050d35 0x11c2270c0d70a86) (w 0x35c0cf4137826e 0x148c4478188833f 0x1f62247c5df091e 0xc5228cc88b007a)) (q (w 0xbac084452f918a 0x37606e83b88213 0x5421dcc4ef106d 0xc640ad400b8016) (w 0x6dc18d850302a3 0x18a4275841903e2 0x6dc18d81508633 0x1f3c248415183e2)))) (q (q (q (w 0x105c0a88bd90923 0x7ec3b183190a46 0x30431484eb0832 0x54631484eb0d92) (w 0x5460a8849b11c9 0x148c23d84170921 0x2f6422d849b120e 0x54402086f50a06)) (q (w 0x54631484eb0ec6 0x1bc40a8802f0861 0x183c2d2898e8633 0x299a20bc4bf16fa) (w 0xfa60f8891707d2 0x7ec0df8c910a51 0x1c8c41488e309e6 0x1dec321850307d2))) (q (q (w 0x18a418d81510632 0xfa44f2872282a3 0x2df43078b4e837f 0x126c309832507d6) (w 0x18a4020877d08b6 0xbc0df86f08633 0xc643bd80e10efa 0x274122415182a2)) (q (w 0x20643a541bf90aa 0x804321860110ee 0x1dea18cc151005e 0x1184007432591ca) (w 0x2f6424d8b670e92 0x17542ef83251706 0x18a43bd84eb0c2e 0x1bf424743e982a2))))) (q (q (q (q (w 0x10662ef85d50a06 0x186c1f5858d16f9 0x16241f544318c52 0x185c30d84190862) (w 0x89c20cc6290c26 0x10c617c8312844f 0x124c2ea89710449 0x10c4059842510ba)) (q (w 0xfac21d815108c6 0x184c20c84ef044e 0x105418940b38c52 0x2cc082800f07a6) (w 0x13cc1f4846702a2 0x1064277822707d6 0x2ce18c86290c26 0x171a082c21711b1))) (q (q (w 0x2cc00584250246 0xc6418d83eb0876 0x13bc314861302a2 0x253466c400b8832) (w 0x1064314800b03e2 0x22bc20b400b94ce 0x106427783eb0016 0x54423386290c26)) (q (w 0x18e4132400b87d2 0x11e4407823100e2 0x26542f085ff0e0a 0x80c29088870c2e) (w 0x119c314884b03f6 0x2c18c83e902a2 0x1ce424588848017 0x13bc26f83eb0016)))) (q (q (q (w 0x32dc2c18a668167 0x18a400580b30c36 0x2e1f480e10efa 0x2ce1be861f1115) (w 0x48e41c863d011d 0x1ce40358065001d 0x10342cf8410844b 0x8c62b5800c844f)) (q (w 0x18c218cc8410e71 0x1d3a1e9c1110236 0xf4c47a8bc30072 0xfa632886570cc2) (w 0x1d7a208ca350eb9 0x298220ac75d02ee 0xfa220bc3eb02fa 0x12440443e985d6))) (q (q (w 0x1d7a024c1df0366 0x27da0d9c00b0046 0xf8c25381b513ce 0x76c21a8a870d1e) (w 0x1ed405e41b58be6 0x1fec54044199032 0x206409f8171008e 0x1ce2212c419093a)) (q (w 0x940ba426784ce 0x3d43bf8201093e 0x203400744318efa 0x203221ac201093e) (w 0x1df4218800f0fe2 0x118c3f8883c8877 0x1f7421d81e90ff6 0x10d400780e510c2))))))) (q (q (q (q (q (q (w 0xc4a218c77d0862 0x86439c44358bca 0x1ab44bf896e8433 0x19c39c8047009a) (w 0x80424f813f02e6 0x10c63be84310efe 0x161401484190789 0x17ac4b98a770a8e)) (q (w 0x1e14356896f0a62 0xbe418a40298ae2 0xa439c43c581ca 0x118c1a187dc8053) (w 0x17ac4b9800f05f2 0x9c356896f0a62 0x181439c877d0052 0x1066006875a8053))) (q (q (w 0xed43568a7912dd 0x30446d857508e2 0x10c4078881900b2 0x10ee39c88190ef6) (w 0x1c8a230c4250ef5 0x5ac09d848b834a 0x7a4245448f88c2 0xa421d8461091e)) (q (w 0xbca014c4310efa 0x246439742f38c4e 0x2464385443b8e2e 0x88419d44618e46) (w 0x122e252896e8677 0x109439c86ad110a 0xa63be80290f0e 0x211a212c8af16f9)))) (q (q (q (w 0x2cdc230448f842e 0x1edc17080590b8a 0x5aa248c4310052 0x124407881f510c2) (w 0x123e3be8029091e 0x22c40078859097d 0x85c3c3889d05c2 0x178417b8a2c8923)) (q (w 0x124412e8311054e 0x123c3c38627075a 0x1f72153c02905c2 0x1fec0078463107a) (w 0x7a40b3816502d2 0x59603680670a22 0x84419e8cd7097d 0x1fec46c84350756))) (q (q (w 0x39435987dd05c2 0x1b4033800f02ca 0x10c43be8029054e 0x1dec265870a81cb) (w 0x3943db842482cb 0xbdc41a40298052 0x224c1a083b3075e 0x1edc3e640e583ea)) (q (w 0x24b20b3c0290906 0x28cc316800f0082 0xc4c59b83af05ee 0x7a465b821f1172) (w 0x59c46c80290906 0x209c0988870854f 0xa424181e9054e 0x10433d84b2854f))))) (q (q (q (q (w 0x2cdc0ba83af0946 0x8419d8025070e 0xa424181e9054e 0x1784189402182ce) (w 0x6ac2a0802882cf 0x10ea153c7870052 0xcee3d18717099e 0xcec5be8747102d)) (q (w 0x18b407242a7854e 0x17a43ae40e5854e 0x39407088c3115a 0x1dea070c029054e) (w 0xa9e01480e582ee 0x100c0b786830625 0x38410080290906 0xcec25082a68677))) (q (q (w 0xbe40c140e181c2 0xe1c59b800f101e 0x59c1088105105a 0x38653380e111b2) (w 0xbdc51989110755 0x120c07cc4a301f2 0xa407082f30f0e 0x1c8c3dd875a820b)) (q (w 0x5bc007813302cf 0xbcc3c381050806 0x2364013802101c2 0x8407c81748043) (w 0xa424182f30f0e 0x7a40b3402181c2 0x1502010c2f50042 0x843c380f98356)))) (q (q (q (w 0xc4a010c3130052 0x80431585ad05ee 0x8646c80e10042 0x8401481771035) (w 0xa603387388043 0x2e82033c2f50669 0x144a070c4f10882 0x98c39c410581e6)) (q (w 0x1e1c534870a8307 0x2fcc47d80210836 0x34840b94263827e 0x1ce2131c263027e) (w 0xb6c14742a790d2 0x14b414a802a851f 0x56c1d18037073e 0xae067835302c2))) (q (q (w 0x1464056c01b0159 0x73c0dd86ce852b 0x1c9c0bb872485b7 0x1ca40e086f685e7) (w 0x6ec179433590fa 0xbce250849f114a 0x3c0e780690d9d 0x1a4366433b8e02)) (q (w 0xcec0dd81c5001e 0x5bc20181750266 0xb6c4524069836e 0x1340b987c100c6) (w 0x1a440c87df197e 0x1b6a026c1b705e6 0x73c034c6dd02ee 0x18c1898819114a)))))) (q (q (q (q (q (w 0x13404b86a305ea 0x22c4158b6080c7 0x206445281cf00d2 0x1a8c1ec806302d6) (w 0x6dc17a8097130a 0x1fc2031c04d0272 0x12843bd851102ee 0x13403187df1972)) (q (w 0x3943be404d9076 0x136026877e80c7 0x230c0e981550fb5 0x704378804d809a) (w 0x110c05241cf8e46 0x44c0d783eb0326 0x17541828329008a 0x872089c08b0bb2))) (q (q (w 0x20bc0bb8835171a 0xcac643838f0efa 0x1bc40ea80690226 0x3ec0748a7f001e) (w 0x17bc182812b0ff6 0x1340db85d50bb2 0x65a074c1cf031a 0x16a403c8025033a)) (q (w 0x9607d8333190e 0x209400780450149 0x16a41988c8700f6 0x9617a802514fe) (w 0x3c53f808b0361 0x110c1f588250bea 0x6dc0348025087a 0x1bc40ea80e9039e)))) (q (q (q (w 0x9617a8733009a 0x337424c8851196d 0x16a464383330e7e 0x940a685050cce) (w 0x9617a81cf01d2 0x1e636581d90dbd 0x1ee0ea81db0ded 0x3c19f88230e81)) (q (w 0x16a464383330e7e 0xbd42f7814d0cce 0x2960268025066a 0x3c16a89850e85) (w 0x16a46438333104a 0xf2426240e985ea 0x2c2c68f88031a2a 0x44c399878a8227))) (q (q (w 0x43453f80fb0c1a 0x1d0a074c2f501d2 0x3a42f688031082 0x29437881d90f2a) (w 0x9419a807b00f2 0x72c3854025809a 0x9602686f1004a 0x112a026c6250771)) (q (w 0x1c9203cc75f0082 0x2a1c509407b838e 0x50c48640a593e2 0x44e22382a281d3) (w 0xfea0a1c3e508f9 0x28bc0d5419383de 0x6c60f48260833b 0x62a0e7c3df0355))))) (q (q (q (q (w 0x17cc657418b86aa 0x5fe1c9817e83a7 0x6aa0edc3cb044d 0x35400b403b8076) (w 0x3561698738802f 0x1ce20f7c2d70e71 0xb2439c42118422 0x89e16f8738843b)) (q (w 0x1ce2130c2e10e71 0xb2c39c42a385c6 0x1be03787388593 0x1ce2036c06d0e71) (w 0x19439c406b80d6 0x85e10b873880cb 0x1ce211bc2370e71 0x8ec39c42398472))) (q (q (w 0x90612087388477 0x1ce210ac2150e71 0x8f439c421b8436 0x97e12f8738847b) (w 0x1ce212ec25d0e71 0x93c125426584ca 0x88e12782228497 0xf02039c24f00e5)) (q (w 0x9ec1d2424f8222 0x45c0e08bdb15aa 0x8642a342cb86e2 0x150c145822285a7) (w 0xdfc3fe428b8a8e 0x17b445f855e85ab 0x7542a7884885af 0xb6e121807e83ab)))) (q (q (q (w 0x37a0acc1590245 0x103c1c140df93ce 0x1fd45e588a713d6 0x17cc40087b90fe6) (w 0x5418542df90be 0x972170c0d302ba 0x972171c2a3117e 0x3a179c1ef042a)) (q (w 0x9e01383058d0a 0x2eea182c06d0609 0x6f401543298bde 0xae0e580cf06a6) (w 0x6f60f782c904e9 0x11fa164c35510dd 0xcd622d83bf01fa 0xcee2c283bd0a95))) (q (q (w 0xcf6130862b0b91 0x311c1ed804f0d01 0x161419e404f85ae 0x154c47a433d8882) (w 0xd062e7811f1512 0x2dea1c7c0e702dd 0x19740b9439380da 0x4cc1c743b9977a)) (q (w 0x1bfc02086f2871f 0x17b445f856c877f 0xf2e014800e8783 0x22141e043d98772) (w 0x1c8c2d8885f0eb6 0x6c10743df8d6a 0xbb45fd801b8612 0xf9632c8669069e))))))))) (q (q (q (q (q (q (q (q (w 0x98a1fdc21b04bd 0x53c19542638052 0x1bc0b94403847a 0x109638d8524881f) (w 0xc2e06282ef0615 0x2a02218c8bf0651 0x86c47f443594de 0xf0c491443b8a62)) (q (w 0x110e01487ec887b 0x6f2131c45b04c5 0xca6194826505f6 0xee2225c3c30179) (w 0x107c1ee43b9978a 0x3d410b88d887bb 0x107e22d843481eb 0x10e02180471501))) (q (q (w 0xc52023c8bf0609 0xbe62b082f90432 0x10d61338cdf0305 0xcac19885af04c9) (w 0x11f610c85f88657 0x123e22f8343017d 0x992248c06f02d5 0x744084493917e)) (q (w 0xd3c15c401d803e 0x126645f873a8573 0x1ff2195c32b0305 0x13f2252c3750b42) (w 0xcc411e88bf0a56 0x162c147881f080a 0x9841d68c4709b6 0x21aa147c1410bde)))) (q (q (q (w 0x844133440584c2 0x11611c804504ea 0x3c49883dd1731 0xa40368169060a) (w 0x1bac142828e82d3 0x17bc0a08405046e 0x178463d8c46850b 0xa141988bed04ba)) (q (w 0x29ac0a085ef02d2 0x10c12e428584c2 0x185c516823908e6 0x4042f082f7001e) (w 0xa0441788d90622 0x8ec662404384c2 0x41c154809a8203 0x127c5a88ab70cd6))) (q (q (w 0x26e28183d10856 0x41e00580230eb5 0x1db400580230eb9 0x8ee10c85508047) (w 0x88e59980330445 0x1462c180b700a1 0x14a212ec2190a95 0x8041d9428f87fa)) (q (w 0xc1611c80708553 0x2b92022c04504bd 0x137429343b38942 0x128410083b30e3a) (w 0x17044a683ea8767 0xf7624d81f107f2 0x8041c7839307b1 0x1704653438f8942))))) (q (q (q (q (w 0x253c07083ea87b3 0x29da070c201129a 0x1512215c2150b0e 0x3a239c58f042a) (w 0xbf4253c02900da 0x131610885d68967 0x1f0212bc63d04ad 0x95a0a7c23d029e)) (q (w 0x86444942579396 0x137e0fa887a89bb 0xfce1758b1b07e5 0x19b2217c42f0a2d) (w 0x4540878061056e 0xeec5c74061818e 0x11b423784c7003e 0xae45ff818a803f))) (q (q (w 0xed42f2852e818f 0x15d4087c54b0a8a 0xeee0fb891e856f 0x131e3d288e70e31) (w 0x13ae46f83b514bd 0x27a277c1170cf1 0x24a42ad855f07ae 0x504023832a813f)) (q (w 0x13f629882ad117e 0x129a00fcd05003d 0x10c2098c1750262 0x82413a417585ea) (w 0xc0c10c810111aa 0xbdc18842098a62 0x1940a580528863 0xe52289c3d70482)))) (q (q (q (w 0x8a412088f510f2 0x7ce0f98a408483 0x194a1cac2531021 0x1642290c34f0bee) (w 0x2ad209bc4c9026e 0x22ca291c00f0952 0x4ec0f3452785ee 0x10ce266843283cf)) (q (w 0x114626484510b21 0x181a294c2eb064d 0x19da141c60b0506 0x215c336452d869e) (w 0xaec1ac83a28a5f 0x52e0a58ac48577 0x19403583a90331 0xa8c05584f700fa))) (q (q (w 0x1ae24e82bc80cb 0x2ae3b082cb0e51 0x1f2a0ccc9bf11e9 0x1c4c4f742bd81fa) (w 0x31408a83ec86b3 0x4560e1816102be 0x116c24e8819155d 0x1e9456387108747)) (q (w 0x1ab21a9c35506a6 0x129a0a1c96f0286 0x22fc19483a98d0a 0xfb631384048653) (w 0x37a202c14102d5 0x3a206fc9f3036a 0x245a074c46301c6 0x3bc202454183d2)))))) (q (q (q (q (q (w 0xcbc17e84a7001e 0x18d2201c5ef0806 0x67c3268471003a 0x32c1758519025a) (w 0x4b610a82668197 0xe6e30e839b0c45 0xcac202823d10f1 0x118c0bf44058bde)) (q (w 0xe4401484a710f2 0x4ec3ad8403080a 0x71c1cc872303be 0xfb43c3417f8de2) (w 0xa402386f90f72 0x7d4201840506ce 0x1bc43ad81410ed6 0x7c185417f82fe))) (q (q (w 0x5c4e284530162 0x5840e38017806e 0x35c24181d902b6 0x984096401f82fe) (w 0x8dc25f86f90dd6 0x1543b5832b117e 0x35c0ad8161021a 0x4b645f8be28163)) (q (w 0x1c8a11bc6f90e46 0x1dac11b82610c66 0x17bc05881b70386 0x7e0bf801f0eb6) (w 0x13820bfcc1b0e15 0x2df211bc5830a62 0xc2e2f786f909fa 0x99a142c6270509)))) (q (q (q (w 0x1c8c10282e70966 0x1e1c4bb835f061a 0x1c2c26580db050a 0xa1618582610a22) (w 0xa1445f83a90925 0x1dac378830b04c2 0xa1600f817f0eb6 0x17bc05881cd0e15)) (q (w 0x7c0bf82850eb6 0x9cc2f583a6803f 0x2c631786f90f0e 0x1e1c2c18ca31579) (w 0xe6c1d0417f897e 0x153460489df0536 0x9fc1a380b102fe 0x69c25e886f040a))) (q (q (w 0x225c28c80cb033e 0x120c1b88801038e 0x2c61cc801f0a22 0x81402a8bf104cd) (w 0x35c0ec88e102c2 0x2c600f82eb0162 0x2ebc5eb419f8ed6 0x9ce4ec837f0b2e)) (q (w 0x23bc13a817b0091 0x2cdc1c38227043a 0x32a024c53108e6 0x1e1c31684c91302) (w 0x9cc391813b0092 0x2df40fa85eb0a62 0x144424186f10df2 0x1eec46e80ca8093))))) (q (q (q (q (w 0x7d41f687870992 0xeaa0bdc2610de2 0x5ec024428583ea 0x12600f8483033e) (w 0x172c4f580b306c5 0x74238846f0992 0xbac470827f01ae 0x14d41f4417b8f8a)) (q (w 0x67e37c8b7d0a9a 0x195c1f883d30531 0x238413f80d70ca2 0x67c2d887c505d6) (w 0x113455583ea85cf 0x11bc5ac8889021a 0x1c8c3c385eb0532 0x2d74228853d0ed6))) (q (q (w 0x12a40bd819f05ce 0x35c3e284ef11c2 0x634058804902aa 0x12600f82eb0a22) (w 0x2042058c9150e15 0x132c06d847111ae 0x1be45be870b0a62 0x1504265823e81b7)) (q (w 0x1bc43b5870b0f0e 0xeaa0bdc0b101b6 0x1c24402836704c2 0x29a43dd80cb0dce) (w 0x120c058817b00b2 0x7e00f804901b6 0x12400f88e70e15 0x130c410401f8ef6)))) (q (q (q (w 0x146451040499286 0x2c63318371051a 0x32e1938bf717fd 0x152a06dc5e10c31) (w 0x7bc2c382150fa6 0x67e64388ba82f7 0xfaa0f7c50b0a11 0x14140f2834b195a)) (q (w 0x25cc03941e58c4a 0x8fe0ff840e842b 0xa363b884c90ef1 0xe1c16742998eda) (w 0x1bca167c4db03c6 0x1f2c00742e79086 0x304c4f7430b8fae 0xc2a186c7d7001e))) (q (q (w 0x3aa193c531055a 0x10ec007434b83c6 0xdfe22d85eb1576 0x18ca1c8c1e30359) (w 0x17ac55d439b83c6 0x13fc281843e8753 0x53406a868087a7 0xfea1f4c39b0716)) (q (w 0x156c1e8800f160a 0x22fc16b82ad0d0a 0x218216bc5ef0a62 0x3821f6c16f00da) (w 0x67a070c49f0c56 0xe6c0a680d5043a 0xd2c007419f8bde 0xfac27283910697))))))) (q (q (q (q (q (q (w 0xbfe1a782fe8723 0xdc4545811b04ad 0xd3e1e8872a84af 0x181c2e888f10671) (w 0x228c06b846d08e2 0x18ac1b0433981ae 0xe6e282860286c3 0x61c073c0e7094d)) (q (w 0x10f20c3c13b071a 0x86c2a3438d81ee 0x2e6400785e315f6 0x17bc2818ab71556) (w 0x26a1f8c49f0282 0x38c253409b8b4a 0x137a071c17302de 0x38c09a8861094e))) (q (q (w 0x4940908636826b 0x49624f8ada8243 0x17ac1e885030849 0x78c06a8cf687f7) (w 0x13a41e94403913e 0x4fc55543d38a06 0xfe40c44405801e 0x6260f5866b1296)) (q (w 0x93612f824d04cd 0x13a04ec09d0685 0x23bc2ad826f0b56 0x13e29885ed117e) (w 0x312c3dc87f300fd 0x14c445f855a8687 0x8ce213823287f3 0x18220ebc1d718f9)))) (q (q (q (w 0x103e2f987e10a3e 0x12a212c8bf19d9 0x9d2025c50d0846 0x129c0b5442381aa) (w 0xf0c3de82be884f 0xa2c2448712857f 0x19ba15fc531057e 0x68421d802d167e)) (q (w 0xcc4259832a887b 0x94221fc5ed117e 0x243c213408b8116 0x109e079813903be) (w 0x13ea029c24900a5 0x9440b7424989f2 0x22c0b744438886 0x1284151806f165a))) (q (q (w 0x39c1dc408b83d6 0x113625081eb1972 0x1ff2099c133094d 0x10dc23d44518b2e) (w 0x35606a8592886f 0xee2229c2670a8a 0x38a037c1ff00de 0x14520ffc1df0262)) (q (w 0x6ac3bd405d80ba 0x14b2236c77d0773 0x101c44044898982 0xbac08f8bcb05c2) (w 0x23f458144a98602 0x74c35844b38ff2 0x1cc442f87688987 0x117622e87d089b7))))) (q (q (q (q (w 0x3ac1ac82470615 0x14c423984f9192e 0xec2123c5eb119a 0xe1c27b8085044e) (w 0x274040819b032e 0x116c2f582470c5a 0x662040c5310876 0x2d4a042c66d1812)) (q (w 0x1464604409d887a 0x225c40989df032f 0xfe20ccc1d906e2 0xb5c027419b8bda) (w 0xb5e4f5840a809f 0x95a03ac0750f59 0xdcc1f542578fd2 0x6fe29881bf050e))) (q (q (w 0x14c424c834f09c1 0x6ce0d9876e850f 0x2c654581110161 0x1c54383812d0e01) (w 0x4b615c852e8223 0xc3a011c0230f25 0x1e72185c7c317d2 0x87421141b38366)) (q (w 0xe2c19683ab05f6 0xd0c08e80a885f7 0x2a62f9891b080e 0x116c5ec89ad03f1) (w 0xea400741f98936 0xfd430a86b88687 0x2562135cc0504d6 0x7c3c4434f8c4e)))) (q (q (q (w 0x22240f243598f16 0xab42f2833e83cb 0x984153825f004e 0x20c64e4027917e) (w 0x5344448aa707d6 0x146414984488107 0xdc444b88131396 0xa4e545815705d6)) (q (w 0x1e9a19fc6251a19 0x1a421c5c69507c2 0x1ee4260840d053e 0x2b4425c88a70fea) (w 0x15fc439429f8be6 0x1afc2d1435d86ba 0x7bc1d4834a87f3 0x14c441882bd0516))) (q (q (w 0x1ee21a5c45b0176 0x102e12182b900fe 0x179a112c22505c5 0x23220fdc62b03f6) (w 0x1da2171c2eb06da 0x42c1f5436d80f2 0xc7427a84e30452 0xc76148837d102a)) (q (w 0x3f42ee82ad001d 0x20e4878083154e 0x40423284e31029 0x17ac05d85310b06) (w 0xe2a07ec6271a1a 0x19b434b85d3015e 0x119c2158275066e 0x9e456f40af8b62)))))) (q (q (q (q (q (w 0xa5418f427986a2 0xa56175837917f6 0xc7e2f984d50909 0x88a1bec0bb0959) (w 0x14742c18a7919b2 0x4ba111c6250176 0x540b0815d0372 0xc2410782ef0002)) (q (w 0xc22097c0cf061e 0xdaa0aec2ed069a 0x33c0e6815d0826 0x16d42db80a0841f) (w 0x6ce0d9879485db 0x65e1b88197112d 0x1dec3ad81f90efd 0x9c3ad41f98e16))) (q (q (w 0x5443bf40278ed6 0x162c04141518ed6 0x1c8c085814d084a 0x7c3ad88c10e16) (w 0x8bc3e440838f0e 0x57440887e9049e 0xbac06781cd041e 0xdfc1eb8ab88217)) (q (w 0x13e40f180eb061a 0x9cc391810b0e16 0x26ac02785310eb6 0x16c42f5876b003e) (w 0x212085c7870ad6 0x16c02b80cf02ba 0x1b1436c870b0392 0x2794391831d069e)))) (q (q (q (w 0x1e1c00f802705d6 0x1e0c08587850ed6 0x1d6c48783268217 0x6620aec2571356) (w 0x5743c2419993d6 0x1c2c391808309f2 0x20e0ec8787003e 0x35c3e3801702c1)) (q (w 0x664041401783b2 0x1e0c085802b038e 0x146424383a68107 0x42e1b888970526) (w 0x196c0078011171d 0x914336818105d2 0xa1c14884ff0bfa 0xab447780d7011a))) (q (q (w 0x42c3ad88c103f2 0x16c42b589ab0a62 0xac3858c550bd6 0x42e3bf81070ed6) (w 0x3740ad806102c1 0x1e040e080d7011a 0x1d345af87230ef6 0x1c2c085878503ca)) (q (w 0x41c3b5802b18aa 0x30f2030c7870efe 0x2361b888970452 0x1863c1808300c1) (w 0x1df2041c74d16f9 0x52403a406180c2 0x186030848301bb 0x42e408827f10dd))))) (q (q (q (q (w 0x78c0d082470139 0x1dac391847f059e 0x9e44f2845b09f2 0x35c067877b0e16) (w 0x2df204ec10b0182 0x1dac0138149809e 0xcd4007415d8eb6 0xfac17e801f09ea)) (q (w 0x22242858af50efe 0x180c0a68c870736 0x1c2c36c87230a26 0xd440158a4f15aa) (w 0x23043ad827702ba 0x1860308783013a 0x1a7204ec1110e11 0x1843c34111990e))) (q (q (w 0x954103406181ba 0x83c4f5836282bb 0x1e04102851d0f0a 0x1dfc57f88110612) (w 0xbac331876b0016 0xf1c0f783a88303 0x3ac0168401061a 0x78c27c81a113de)) (q (w 0x60406080cf0e16 0x1dac214872308b6 0x1dec0ae88d0805b 0xb60308783005a) (w 0x2c617588f10161 0x325a016c061005a 0xe1c4f781a1059a 0x1dac39184f903c6)))) (q (q (q (w 0x2c44f2877b0e16 0x42c06080d7019e 0xb6016806104ee 0xb43ad884d00c1) (w 0x3c1eb80528163 0x15448781e1035a 0x56c0b08723021a 0x1c2c27c81d9038e)) (q (w 0x119c0fc40538056 0x184402986d88217 0xb0401e825a80a7 0x24dc36c815f0da2) (w 0x30406282490246 0x5344d8826f00a6 0x42c0ec81c70e46 0xf6015870b0eb6))) (q (q (w 0x1dec35682371109 0x184058876b007a 0x3743c38783005a 0x23d41ca8b6c805b) (w 0xc040ac403d823e 0x106c00f405383b2 0x1862a6877d0ed6 0xb2058c5670059)) (q (w 0xb42b480f900c2 0xe7c1a382e280c3 0x1fa41b88a8b04f2 0x52c00740c583b2) (w 0x116c38987cb03de 0xbcc06d811081bb 0x160c15e800f047a 0x1c8c25f84f9121e)))))))) (q (q (q (q (q (q (q (w 0x1543ad87850e16 0x3744f740f982c2 0x222448780f90182 0x1c8c25f85ef09f2) (w 0xac0e3875b0e16 0x2c406281d90a9a 0x2c600f802d00c2 0x17200bc0170f11)) (q (w 0x5c0d58b0102a6 0x764472802b038e 0x2c40168061018a 0x5c2b4802c802f) (w 0x1dac083877e802f 0x5dc020802280bb 0x1e12011c0770366 0x1dfc385878116be))) (q (q (w 0x5c02e802b00c3 0x1e1c01685670aca 0x1f5c23a8194802f 0x26ac29880810a8e) (w 0xfa40f1845b0b62 0x2140028458805b 0x14ec10685d30ac6 0x1a7c01685730a6e)) (q (w 0x2cc10282ff04da 0x1d6c175881110de 0x1c2c391846707d2 0x1df43c1876b003e) (w 0xae42f986870a22 0xe447a40058486 0xae4042812d137e 0x1c3a016c86f05fe)))) (q (q (q (w 0x1400b4039813a 0x16c431683b0800b 0xe4203bc5110c0a 0x1dc3c280651412) (w 0x75c1b386d9044e 0x78c01a85190236 0x7c3858723010a 0x1a1c3be87830ed6)) (q (w 0x17cc05989eb096a 0x1406980c1002e 0x1c8c0cf875a800b 0xe401ac77d0ed6) (w 0x5c34380050073 0x10cc5438820800b 0x278c21781851236 0x17cc002829f0386))) (q (q (w 0xae416d4005802e 0x15dc5548bfa80cb 0x2a4240807f0d26 0x17cc453891b0b36) (w 0x1fcc3dc806501a6 0x308459d8b0080ef 0x1a44244838280ff 0x229c032807700fe)) (q (w 0x11743f987f50f72 0x5c2f980050026 0x56a002c01704fa 0x241203bc7e9137e) (w 0x159c3c2891104c2 0x1a1c3b5870b0e46 0x15c3f540818f76 0x4541f184390486))))) (q (q (q (q (w 0x2a1c26685990092 0x70c56884b913c6 0x204343870b006a 0x5c00285f317fa) (w 0x1f82024c01704fa 0x18dc1f182ff0982 0x12a403280d30fd6 0x4c18087b9114e)) (q (w 0xb445fe87f304fa 0x1f5417040138be6 0x14009804880af 0x2cc0164005802e) (w 0x12612185f3005b 0x1cf417780151389 0xde01b8163092e 0x90c2f987e90059))) (q (q (w 0x56c0b080370072 0x16cc3fa402d802e 0x225201bc35f10e6 0x12ac3fa808905da) (w 0x774445869507c2 0x195433282350ba6 0x5400c86990c8a 0x19c433680030002)) (q (w 0x2cc024820d0826 0x90c2f982eb1022 0x2e045d440018572 0x74000847108de) (w 0xe401b886f0092 0xb40028017006e 0x192c32f812e8003 0x762c086b70d76)))) (q (q (q (w 0x9e3be80270f05 0x28201bc78502c6 0xfcc5d4840d0fee 0x174c0ee82c50716) (w 0x1b0c34c86550cea 0x18ec00180150032 0x83420986710cda 0x21bc40880b30092)) (q (w 0xae412185f305d6 0x43c28027006e 0x60028017005a 0xe22d849b16a9) (w 0x1df43bd870b0efe 0x30406b80cf000a 0x159400e40018002 0x2b2c3f0887309ae))) (q (q (w 0x1c2a00ac24306be 0x1dfc3b5877b03f6 0x98431583b08033 0x6dc1b3877f0ed6) (w 0x12ec33680770f72 0x1e1415c824305d6 0xd4385401d8ace 0x562b38015003a)) (q (w 0x1dec391862b07b9 0x159c000401d8ed6 0x1e1400c877c805b 0x5406b80cf005a) (w 0x600280170002 0x1d6c0f885ed05f5 0x1e0c3b583df1182 0x1dac068875a802b)))))) (q (q (q (q (q (w 0x1f443f9840a8033 0x1dfc1348014805b 0x14000802d01a6 0xd843854015802e) (w 0x33c3bf876b0e46 0x643bf402d805a 0x540168784806b 0x560008005002e)) (q (w 0x12d41bc82e10465 0x2eb408f8341172e 0x159c01a85f305d6 0x1400b8001002a) (w 0x1d6c02789aa8003 0x27942d887830ed6 0x279401340158002 0x5600080150f0a))) (q (q (w 0x1dfc013c9e50031 0x400280150ace 0xf341ef85a2802b 0x19c461086c30c7a) (w 0x1f9c02b83e70826 0x174422b837b0702 0x68c2f98b870f72 0x5c00080150232)) (q (w 0x121408e83ce8003 0x561f08455080e 0x136406b88cf0615 0x15e434586a1002a) (w 0x21cc655891b0172 0x17cc0e987e10aee 0x29f2016c56706aa 0x89421287810436)))) (q (q (q (w 0x302c36c827706ba 0x1ee430a890f03aa 0x1e14385875b0ef6 0x249401687830e46) (w 0x1f8443983f515ce 0x136201bc17706aa 0x104c34686a9002a 0x5dc01b84870486)) (q (w 0x1f8443983f503a6 0x14000802b06aa 0x14e4605402b802e 0x185420387b902ae) (w 0xfd40ed80cf081e 0x5dc1aa87e110e6 0x90c2b28bfe806f 0x21cc1fa84a5090e))) (q (q (w 0xb401b83550fc2 0x5c00080050056 0x1c2c001877a8057 0x35c06780c10efa) (w 0xe002877f0056 0xc2a016c35515a9 0x26e4187853f03a6 0xd5446782430316)) (q (w 0x1d54437875a806f 0xb43be87230ef6 0xc015803706aa 0x143bf80170002) (w 0x1d5401687228003 0xe3be88010eb6 0x16233801d1109 0x1df40028571004d))))) (q (q (q (q (w 0xe00b80010006 0x74c1058571018d 0x12dc2688243061e 0xbfa002c35501ae) (w 0x94c103402789a6 0x15c401a402b825a 0x198c01588d0805b 0xb406b82431196)) (q (w 0x1444001877b000a 0x9a001c0170002 0x2042002c2d713d6 0x23c425a86630056) (w 0x17c08a402785d6 0x90c19c402b8872 0xaa016c0d70992 0x15c426684c1081a))) (q (q (w 0x25ba015cad10972 0x1e142b787810696 0x1df42b887230ed6 0x1dfc13e86870e16) (w 0x12d40028026806f 0x15c401640058cc6 0xac01b877b0ade 0x400b80030efe)) (q (w 0x9e1aa84c28007 0x9a016c243018d 0x103a013cc1d0486 0x55c2e884071846) (w 0x6201bc08f0196 0xda013c03d004e 0x74c13583f50c2a 0x17cc1aa87e114a2)))) (q (q (q (w 0xd843b54037819e 0x9c067870b006e 0xc0bb85110f0a 0x1c8c2b880170002) (w 0xf7c01a40278002 0x9c0d18b2910be 0x52013c0030a22 0x229c1fc86910d12)) (q (w 0x1fcc3fa801300fe 0x1ee403285710be6 0x1fcc02980050056 0x5c00180270efe) (w 0xefa000c6f10002 0xca43be40038356 0x1625f800116fa 0x108421f813d07b5))) (q (q (w 0x17b40cd849909fa 0xddc44840138002 0xcf43b586a30e5a 0x8fc3a286e107d6) (w 0x50424f83f10bde 0x4c3d087990f56 0x207200ac001000a 0x1eac1f8862519b2)) (q (w 0x4c03a87ad0f42 0x1600a8001000a 0x42f684fd0ef9 0x142d889ab0df2) (w 0x1bf4529847a800b 0x127c22d88fb04a2 0x563be80010027 0x38400bc8010ed5))))))) (q (q (q (q (q (w 0x2df400084b10e16 0x216c2df40278eb6 0x26c1f584410b12 0x18943b5861306e2) (w 0x1dec0138787005e 0x1d6c5be8001002a 0x12fc3bf877d000a 0x98431582a8802b)) (q (w 0x262015c001004f 0x23ec128800f0ea2 0x10ec215845b04ea 0x14c408080bb093e) (w 0x2fd439140378bd6 0xe600087b906ee 0xe401ec0270eb1 0x1eec39040398002))) (q (q (w 0x4013880117ea 0x13fc1e940398072 0x1c8a024c43b00d6 0x7dc5fa80e30212) (w 0x1243c889270e16 0x424f80390ece 0x2b2c5f987108073 0x10ec24e80af10c2)) (q (w 0xbac2f585310202 0x1af400088010ee2 0x14d42f980b307ca 0x3024445404f896a) (w 0x9d41b383370a32 0x249c62f817b0756 0x1dc4130804f06b2 0x12d408088010166)))) (q (q (q (w 0xe43d187610be6 0x17ac00a85310002 0x156a01cc0050efa 0xdc444b822910b6) (w 0x9c19f87790ed2 0x42f58531006e 0x156c2cb855c804f 0x225c28c8229074e)) (q (w 0xbc3bb837104f2 0x401387670f5e 0x1862013c5eb0a62 0x17fc44183530d82) (w 0x147413a8771040a 0x4042c180fd08e6 0x9c3d187610f4a 0x14c43be85eb0072))) (q (q (w 0x1e0c00a80050002 0xaac24680e2802b 0x6fc62a852507f6 0x1c2c0fb88010f0e) (w 0x1d6c2f58531122a 0x16c43bf80490ef6 0x4d438540278002 0x1dac3c382010962)) (q (w 0x1243bd802700ba 0x26ac3be875b0efe 0x400a87f1000a 0x1600a85b10df2) (w 0x38c433806d10f5 0x4d400040158002 0x4433843e804f 0xde4928722805f))))) (q (q (q (w 0x1e1c000875b089a 0xe6002877f0082 0xa8c03481c50741 0x1c9424983770566) (w 0x10fc433813900da 0x120c01c8791082a 0xe6002800102ee 0x43bf838f0ed5)) (q (w 0xf6000877f007a 0xf43b3838f0eed 0xa9a01ec0010efe 0x211445f843f0266) (w 0xe401e8791082a 0x1400081770906 0xf640087868073 0xeca024c0050082))) (q (q (w 0x804315867d07b2 0x13e250876b0e46 0xac3bc87bb0002 0x10401c877f0092) (w 0x5dc3bd8785000a 0x1f8c2214039800a 0xe64d580388093 0x10da017c43b005d)) (q (w 0xb420e83bd0182 0xfd40f587e314f2 0xddc528871f0aea 0x1ee425e836706ea) (w 0xdb42f983550fc2 0x425085350906 0x2d8b62 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,83571205922840),(2,459419944321720360),(3,2292152470969620939096982443573252),(5,139103321989175),(6,12953510000),(9,1040455223410860185),(10,7969817686545801846824),(11,12885925943),(12,123702574841910),(13,722987208302000453386596843557),(14,8892344071647299895326),(15,968390474627194920),(16,12953264180),(17,1139528361791193152),(18,100609676443681),(19,65289927228424370090582056),(20,84121834545192),(21,1085491218206859304),(22,328070587815391904860449271045533062316085),(23,8523427203478750404648),(24,990900230655549573),(26,61579094130742),(27,10604224577),(28,8523422638850389221416),(29,53332153114649),(30,16911966263),(31,4612145435073242087500),(32,16980287575),(33,5192923329040419722055532677595176),(34,6862981519123384008744),(35,69823399006939383589814312),(36,35893476435627179392152675356296675358),(37,67707742001203571661725846),(38,139104395993293),(39,8892344070552418779166),(40,626470506440724837014913581108),(44,954848891298914397),(46,16979329088),(48,1139472285087563804),(49,1753300),(51,1040432129505288244),(54,84121834528808),(55,68010047306130069816221736),(57,648593671881523241),(58,126458199507046),(60,139102583701558),(61,954849988931387457),(65,1139536065151557845),(67,596749970605233053198351302801),(69,596755108871935747256183037992),(70,1040440369936261173),(72,77380144799411771899371665),(75,8301967165713808564359),(79,74357461319993475168714895),(81,19647295278696244109811718),(82,309521885637853974523158036512),(85,8264961087021922131993),(86,25388807397082652425232390),(89,67073900716079),(90,69823915677937673894011027),(91,127008962437172),(93,1085494519158989007),(94,968391031027605556),(100,37782510923150869070675997),(104,123708011634800),(106,76171182140342293417566248),(108,7933059306387204677782),(109,139104060407987),(111,20771662165438844146949379631884861472),(112,8892344071654615523481),(113,7969714102104837242920),(114,1736791),(115,959350843269783592),(116,7932924197848627749011),(117,8117526747124434444435),(118,117107988783156),(120,86321931657268),(122,84121565429800),(125,86321663090740),(127,117108525670452),(128,9076883578784056729640),(129,184664628830322705),(130,123709353599129),(135,8707894617271704395828),(137,8892344059556766269576),(144,1787959290716413956),(146,1013428127551135879),(147,1031441424602669108),(148,125357211312192),(149,117110270566452),(152,65287897933450026016735272),(153,824242854582886440),(155,69219341839917901845012500),(161,1085487371259584553),(162,118208171532420),(164,1080990917115437096),(167,968374534258720808),(168,1139463486578286645),(178,116558702321757),(179,12215107709),(180,69521167552040125416415272),(186,8523364136589279526952),(187,712789),(190,1031444175261311109),(191,1085493968798777468),(193,91270472073256),(195,65289927318514504714887208),(196,77379554472072916931698841),(201,8302025743848468373649),(203,252559415198856353473469186088),(205,1071983720276615208),(206,53332153114656),(210,68725986992159),(211,212951378829076674853833261080),(212,72845898068465885511917716),(213,8322211925),(216,8892371081157080768665),(218,563003284970283025),(222,132503634845736),(227,6510092319),(231,61578758774869),(232,508960090381066257),(242,76473450434699700171169949),(243,65289927075298133866061957),(247,8449613206687674048671),(249,8117490716677745311889),(254,68725986533393),(255,7969709598505209856040),(260,74357830277400644479778856),(264,95118829191208),(265,6715317473098133413942),(266,74357461319954437875204137),(267,90718635196456),(268,125905154768936),(270,106114751782952),(271,125905692565556),(272,125905155432500),(273,626470506182461410584700559401),(277,2287643987311497232388),(278,68010158000121807321170079),(280,12953509989),(284,96218475716648),(285,9445872508951534665768),(286,100616522227752),(288,4685650138779482936293456611811368),(293,819750800901324841),(294,8486322025807276703784),(296,117108257235078),(300,132506252222623),(302,1062975419294580776),(303,96768164659240),(304,132504104607784),(305,65289927318514504312086568),(306,96768164429864),(307,96768030212136),(316,35737819324461),(320,117108995416116),(321,68727664771117),(322,869299193499590809),(324,117108995498036),(325,8449626707035758698537),(326,9298167925025503092800),(327,77379554490082916723892384),(330,309510399440520503753619734549),(331,401455),(332,9298167936027263213632),(334,9335133494965008302272),(336,309521885748606510306100420690),(338,609136020865042665324292497545),(342,1040455773166428295),(343,8523395679932774604932),(346,562985691240636457),(347,8449347436027421827124),(348,68723436593172),(349,562985690569449504),(351,21102983623774186697891835170830890093866752843817),(356,562985691240636436),(357,35737819144217),(361,1031448572635545640),(362,68726859161631),(364,7969961830870332522548),(366,132503634845841),(367,37783064393050166793789465),(370,986407079945412756),(371,9298113859840010592280),(376,2324564503104732889116),(378,12282388532),(379,12550823988),(380,7969952787936882098216),(385,1085494519158644788),(386,52896666505286962776145960),(392,11946721332),(393,11946590260),(394,97867541938228),(395,139104060399829),(396,125906362728488),(399,562997786875174957),(402,16980295764),(405,9076622334266440745000),(409,95118292983860),(413,1085493418573537444),(417,69823657405502941157277828),(418,125908376657972),(429,68725181521949),(434,37478951172067865758367772),(436,1751935993403244575),(438,117659959001142),(441,1108012517094465743),(446,76473450461726245939503317),(447,571997517344341384279232757800),(450,1013428127953821748),(451,106115691282591),(452,1139528367697559616),(454,8449581681490282094725),(455,8301994206005082398760),(457,8301994206003068969000),(459,105015575683230),(462,563017027993190445),(465,968391031631585332),(466,19647332212725034982252566),(475,819741999438700567),(476,14228095063),(477,8302007697010741805108),(480,127005874642984),(482,90170222338100),(485,689131016531509288),(490,1085494519158907076),(495,10604126295),(502,65289927079801733493366824),(507,47833118335001),(513,1153027618150522920),(514,609131789255712106652380577924),(520,9298113876332685008950),(523,8892362087703264919685),(524,12952928310),(525,139103657697473),(527,74357424381469331945603206),(531,7859137221553789542440),(532,3691241497),(533,1085494519158644776),(536,12550701108),(538,8486322019207656554536),(540,4132476041012858945552),(541,1040457422299242536),(543,1040432129505411112),(546,8449171789044414685237),(549,8449577176787116400692),(550,8301994200505913647144),(552,16040042558),(553,5111761500558419949465933735591976),(560,86871888371804),(562,8707894651365021622478),(564,66498188870676753547427984),(566,14363033724),(572,11946467380),(574,1031424929914322984),(581,9335137994715539447849),(583,623996137076625644147352699027),(584,5903647236803349585960),(585,1040432131048800296),(586,9076770979995400216723),(588,1040457421293019176),(595,84122438541352),(600,562996686356914205),(601,463918594066161686),(602,68723168157741),(607,1884388),(610,100616924201000),(611,9298167905236374167577),(621,1135007172259709015),(622,1031410636598706216),(627,9076870067985174937806),(629,8449347444823514849340),(647,56630687809575),(652,34088551882759),(653,562985691106394148),(654,1139543212379906212),(656,563003285439995957),(657,4990027426739226818096372852605060),(659,9076816018191838306356),(660,562980193548214313),(661,8486470664936548933766),(665,9224480048822248685746),(668,562985691106353184),(676,567041827846159105529970335794),(683,76170222797034074375888946),(714,77380550699847784177467564),(718,1013427027301343385),(736,77379554476576516424859807),(755,9445818456958974992544),(762,100615851122740),(765,1153060604707446836),(777,140754468741339),(797,213858904293420),(799,15235055668),(800,131955757457494),(803,126999432011831),(804,53332421115933),(807,8523368657784918950023),(809,563017030140862524),(813,3252517),(819,968361341596360756),(822,217707194990636),(825,990910129816936500),(834,118209782268051),(850,8892344074404938391697),(851,9445872508950864920789),(853,1134992872366907445),(854,1867817),(855,563017030140600349),(864,9335137995816192155860),(867,140754468700371),(873,8117535783463230349364),(874,9076784491345179041942),(881,7969714103204348854404),(882,3579060193705750372372),(892,1966310),(893,968380035038961716),(897,9445872497402301284404),(905,1031444175731146949),(922,117107988676660),(923,864791194617176128),(930,9076811514592278274198),(937,1013422626637553797),(939,8523368657785120546951),(975,1040379346839592985),(980,1040379347040919577),(984,292766964819157021),(985,8301994186211859808392),(988,1024062),(989,8389058591),(991,679998),(992,968374536339898420),(1004,34088551882774),(1005,81917106159640),(1007,84122639843380),(1008,8389361724),(1009,87421443301508),(1010,125358553489492),(1015,119307280056404),(1016,119307280056406),(1017,1024047),(1018,1024110),(1022,8389509182),(1023,4362526742),(1024,8389140535),(1026,869283249036443676),(1027,869295344537821337),(1029,139103522553943),(1033,35737819283488),(1036,117108257234996),(1038,1153060609002873052),(1039,140754468831411),(1042,10537295924),(1043,14295392308),(1048,121510330744989),(1049,9335183005420361007156),(1055,1139536064413335652),(1063,14295203927),(1065,8892393607401084764222),(1071,5838921759),(1073,689133764974657566),(1074,391851654649405462),(1075,100615582834820),(1078,139103656788055),(1082,35737819299878),(1084,86321931657350),(1087,53330676416543),(1090,1966121),(1092,1139531116677685405),(1094,1040457420286337199),(1096,4611978786491584471057),(1097,90170490822708),(1098,8389492828),(1099,35737819324454),(1100,562985691106377760),(1101,1112515016270315572),(1104,563003285104205849),(1107,68727664812109),(1108,126458200227942),(1109,1153027619224346784),(1112,10268860468),(1114,33854018585804027250196524),(1115,1085498366040080493),(1118,1085493419445690420),(1119,127005875298344),(1121,12282134580),(1123,86321663098932),(1129,135800693096500),(1132,11007066164),(1138,16980295893),(1139,53332018438169),(1140,68725986533401),(1141,126999431987255),(1142,8892371100950639321294),(1143,9076879075184429351078),(1145,74357239927539943622254739),(1147,972894631594459229),(1148,139103053717710),(1149,8523368657784918974599),(1152,563003285440184340),(1153,139104327958615),(1156,76170481055921719178928181),(1157,901258132033129809411611992108),(1160,1564797),(1164,53332488216605),(1166,90169886015539),(1168,1031440873907462196),(1170,8389140511),(1173,7822122132367738052740),(1179,79167588868105),(1207,1884201),(1209,1108012517093875847),(1211,68725986549789),(1225,435805372385088021483240956039),(1231,138548934615101),(1234,35737684926493),(1235,391848905400557599),(1237,1867889),(1239,562985691240456221),(1247,1787959290313760772),(1252,47832917008403),(1259,725166955476254736),(1263,3691388975),(1265,483359),(1269,483383),(1272,67076719501344),(1274,108312969494662),(1285,33853944789827131569438764),(1291,1139540462862188716),(1297,8412688192243149996164),(1299,1153060609002873019),(1303,68725986992160),(1308,9445687834968802443280),(1311,8523395679932774531204),(1312,8117490718327281189009),(1318,7674638256168252850309),(1321,123709890928846),(1322,53332018733085),(1329,1031448573777092741),(1332,68725986730013),(1336,1139548160047939757),(1339,129757876101284),(1340,129757876101316),(1341,127008961830981),(1357,436884901674262557),(1365,9076770979996205965462),(1374,1139543212245663908),(1379,1139528917520195737),(1380,869291496649785503),(1386,35738154688537),(1396,9076798003793396162695),(1405,972885831676248197),(1406,139105000063069),(1414,3320765255824324354092),(1430,72846082459332233862955144),(1441,53332488495129),(1462,391843405828882440),(1467,563017029335531597),(1470,1966308),(1481,68725986828317),(1497,117661570228361),(1499,1108016365720846471),(1511,391843405828792327),(1514,7969961814378463568008),(1515,4161200166),(1518,8302007711304795758728),(1523,436884902143983641),(1530,1040455223410417817),(1534,8188125263),(1535,33853944789819433645621292),(1549,436895897461628957),(1560,139104060407918),(1562,67077591801911),(1572,9076667379610442629270),(1580,1783461190794838047),(1593,2028401911310838193864330094723078),(1603,105015642783903),(1640,131953609588777),(1663,436871705521192977),(1667,140750441807935),(1670,9445872508951670333652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2680955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x24242ce80f308d1 0x14644e48c730d56 0x136c0f587e30116 0xb417583711002) (w 0x14d43bf842b005e 0x10ec00080050082 0x2234132402d8072 0x126447784211766)) (q (w 0x14c42f688bf0336 0xbc01e875a805f 0xe40208483005a 0xac3b5402d800a) (w 0x122015c02d0efe 0x1e141ef81a303d6 0xe421d802d0056 0x4002877f0942))) (q (q (w 0xb0c0e288988057 0x5bc0738172805b 0xac3bd402f8002 0x12fc015c00502ee) (w 0x173400d851a8073 0xda432d86b71216 0xb4448853918b2 0x1134370872d038a)) (q (w 0x1d41aa84a100de 0x120c45480390a6a 0x1401580010efe 0xf0c0f586e28037) (w 0xb242a4872d0182 0x6c3b282eb134e 0x128403a83550072 0x1dfc241802b1152)))) (q (q (q (w 0x1cb200dc001000a 0xbc3b287e30f76 0x1dd41008393071e 0x22a403a84a10036) (w 0x14241877f0056 0x4e421f401b8002 0x43af81c70e4e 0x50402381708057)) (q (w 0xe6128875b005b 0xac24e845b11f6 0x944016402b8002 0x6a016c49d0eae) (w 0x1d6a015c54d0056 0xae01580478782 0x55418380ad0611 0xa6c31140498002))) (q (q (w 0x14640248347032e 0x1f6454d827910ea 0xbac233854d0036 0x9a015c02b06e2) (w 0x9843164049893a 0x20141b383ab075e 0x217c28880c90f72 0x1dac3c380538002)) (q (w 0x1042a6801b0056 0x17e015876a80af 0x124a032c0570eb5 0x984032843f0266) (w 0xf7a032c05f0002 0x52438387670806 0x10428880650c5a 0x17c02b854d0036))))) (q (q (q (q (w 0x1e1c2a6801b14d2 0xdcc45b40578082 0x12f441888950b4a 0x2fc2ed85e501d6) (w 0x117c06c872702f2 0x15c03684a710c6 0x19600080f304c2 0x4032824104c9)) (q (w 0x61a032c05f04c2 0x1a63878701093a 0x15c3dd880500ca 0x9a032c00100be) (w 0x124393402783ea 0x201403480010806 0x1444032862d0f76 0x181402b854d0036))) (q (q (w 0x6c357800100be 0x1c8202fc5f30a9a 0x23e4555813b1232 0x23ec128847b097a) (w 0x127422d85eb0e12 0x43bc876f158e 0x15c015854d0036 0x15c3be405f80be)) (q (w 0x40fa804900cb 0x1182024c70b00be 0x61c128818d11ee 0x19424e845b04c6) (w 0x402f854d0036 0xb43ac40498092 0x98c01c402d8ede 0x1240168065093a)))) (q (q (q (w 0xae000802b00ae 0x7c015801708d9 0xb6015854d0036 0xe630280530035) (w 0x38c0ff80ef10c5 0x201401c85570e4e 0xbac3028a690f76 0x14442518001005a)) (q (w 0x11b4015854d0036 0x153400d801f0056 0x7c3be80470056 0x6e2a6801b0056) (w 0x20043ad402b8f06 0x1043c3876b005b 0x11e029875a8073 0xe4c01787e302cd))) (q (q (w 0x11c3bf82010942 0x1e1c00080390082 0x109c38540398082 0x1dac0e38b930e46) (w 0xdc3b540478002 0xe4023877f089a 0x124436c40478002 0x1c2c11e81fd04a2)) (q (w 0x4e4213880703d2 0x244414240498002 0x1c2c2b3878504c2 0xac024872312ee) (w 0x11c1c7877f0002 0x1043c380010072 0x2f5a015c0e50efa 0xac3be40398a1e)))))) (q (q (q (q (q (w 0x11e30981888057 0x7c3858ac70f0d 0x12654d802b0002 0x159c2b280610f0d) (w 0xac2418049000a 0x18940234053934a 0x1e1c37c877f0e46 0x402487f100a6)) (q (w 0x1d6c01584830036 0x1dac3ad88010ed6 0xac0138000808f 0x7c20d8786804f) (w 0x126023802b0036 0x12740c380270e01 0xac53487bb003e 0x12602380490002))) (q (q (w 0x14e1cc81510f0d 0x18ac25885e70ef5 0x1e143bf870b0402 0x143f880270ace) (w 0x14c000802b0906 0x163ad80470092 0x14ac0b4823d0655 0x6c00f849d005e)) (q (w 0x400281410bde 0xa94253401f8056 0x140a085ef0036 0x5200dc02b0002) (w 0x7c3f8877f03ee 0x1401584830002 0x7e00f877e802b 0x6c4d28bdd0e45)))) (q (q (q (w 0x1400f876b0e16 0x7a00ac0150002 0x540158001093e 0x80400d8bd4802b) (w 0x54002802b0002 0x4015801f093e 0x127c0b68073000b 0x23200ac0010282)) (q (w 0x144b7875b07ae 0x116c327896e8037 0x7e000813f000a 0x1dfc013c1c70e45) (w 0x88c15a87868057 0x22144b786ad0eb6 0x1c2a015c0050056 0x77c3bf875b1536))) (q (q (w 0xac09d816f03d6 0x21e4385402f8002 0x6c3bf875b1536 0x2fd44b7401b8002) (w 0x4017802b0036 0x95444b401b800a 0x1d6c3bd81c7034e 0x55400d849d0fe2)) (q (w 0x6e00284830002 0x13c443c8a410029 0x269438581f70ea6 0x71c3bf874507d6) (w 0x40a085ef0e46 0x14c415688850176 0x6c002896f0d5a 0x27d4074870a802b))))) (q (q (q (q (w 0x1e1c28e83d51836 0xab44428001088a 0x1dec4b786ad0a62 0x5f41ea402b800a) (w 0xac3bf8505147e 0x5436a83eb0286 0x22144b786ad0176 0x6c0a085ef000a)) (q (w 0x222438540158002 0xac3c383eb1836 0x71c05d8723088a 0x1dec442896f0d5a) (w 0x6c00a849d0fe2 0x1dac00284830002 0x12743538464802b 0x14c431385831a1a))) (q (q (w 0x2d4389401b8176 0x7c1c6800f0516 0x2ec2988001093a 0x144b788850d5a) (w 0x2cc4538bfe803f 0x132429084b5112a 0x12c438580e10efe 0x1e1c2f9856f0ae2)) (q (w 0x22144b786ad0036 0x7c3bd8001002a 0x6c4391402b800a 0xac3ad8035034a) (w 0x6c3c3801f0ef6 0x15c4442896f0d5a 0x1400080150732 0x55414a82b8802b)))) (q (q (q (w 0xb94389401b8002 0x119c00a8324803f 0xbe00a877c8057 0xf24204831f1169) (w 0x1d6c2f6855909ce 0x15c400a87bb13c6 0x1fcc4b785310ad2 0x1e1c01787f50b2e)) (q (w 0xafa017c0050056 0x22d444a8409097a 0x14a400d876b17fe 0x15c400a875b1002) (w 0x1fd44b784670ad2 0x3cc2f988a70fe6 0x29a4385802f0e46 0x142b7802b0f0e))) (q (q (w 0x12c2ac401b8002 0x77c00d85ed0272 0x1c2c1b3802f0e46 0x1fd453487b90b2e) (w 0xac3c38511002a 0x14000896f0a62 0x13a00dc0050d5a 0x1e1c44282b50f76)) (q (w 0x6c3bf80050056 0x24943b5402f8002 0x15c4017875b01a2 0x6c3bf802b0f0e) (w 0x64c10a4035800a 0x13b43d9801f0062 0x119c3f780f30b3a 0x4e44b785ed0a62))))))) (q (q (q (q (q (q (w 0x1c8c0f5802f0eb6 0x6c3bf8005006a 0xbf4247401f8002 0x5b44b98a63001e) (w 0x14c423387ef0056 0x1d6c09c896f0bda 0xd439181eb005e 0x400d877f000a)) (q (w 0x8b42dd85c08057 0xa2c04b8bb70e26 0x7c01580f704a2 0x17b401a872303d6) (w 0x1dfc442896f0a62 0x1d6c233801b0fde 0x1ab40028001005e 0x2ddc01f4001800a))) (q (q (w 0x1dec22781cf0be6 0x15a42b8846d0efa 0x600a8001000a 0x86417c88d30809) (w 0x112c22d849d1032 0x125400740058002 0x562f588fb07a2 0x23e400a896f0009)) (q (w 0x116c22587870ce6 0x1e1a00dc001093a 0x6e00d801f91ca 0x9d4015c0010a4d) (w 0x2ec08082d30e26 0x42f585310606 0x209c4b9800e805f 0x10ec16983ff08a6)))) (q (q (q (w 0x8642f5853114ee 0x6a41d840318002 0x189c021403589da 0x6e00d86f0807f) (w 0x40bf84770629 0xbc55e825d0bca 0x43c382190b06 0x7bc140837e8087)) (q (w 0x1be429880478a8e 0x410c84290e46 0x3a00dc01b0086 0x53c23e812701da) (w 0x6c3ad800105ea 0xdf200dc78711ca 0x10e4b78583062e 0x116c1e181ef0685))) (q (q (w 0x1e1c02188848093 0xfa00dc01f0036 0x199c024401f8002 0x10e0008318807f) (w 0xfac00784af15d1 0x19cc22588d3078a 0x86440c8005093a 0x1600083a30002)) (q (w 0x93413382030609 0x18ac2f3834504be 0x1410c802f04c2 0x18fc2a240058002) (w 0x8437840498aea 0x13e400801a8097 0x402540538ed6 0x18ac07f80348097))))) (q (q (q (q (w 0x140447640358002 0x12c02940578a0e 0x10b40f6808680a7 0x1c2c11c88a100e2) (w 0xd1412f824d04ce 0x55400d82610512 0x17e00082190676 0x2f9c0ec839d01bd)) (q (w 0x2ff402f876b06e2 0x17cc3dd87830e46 0xc6c3be877f005e 0x1c8a017c7850036) (w 0x1e0c2148531008e 0xbc10c85670efa 0xa22017c0530002 0x12cc16f40478002))) (q (q (w 0x6c3bf805f823e 0xc84060891c80c3 0x97c02a822916da 0x47c10c826104ce) (w 0x18402940658002 0x11c3854061805e 0x1a034c0010432 0x3340af80c3179e)) (q (w 0x408f81cd0dca 0x14c017846700d2 0xe7a003c77f00c2 0x1c2c017c99f0396) (w 0x18143be838506e2 0x1daa030c0010036 0x1e14030877d000a 0x1602980070636)))) (q (q (q (w 0x1e0a018c0310df1 0x1ea443283230aaa 0x47c2f98371186a 0x6c032876b00c3) (w 0x1602980050f0a 0x1c2c3028371005d 0xbc018876a805f 0x6c302877d070a)) (q (w 0x184017c0010b62 0x3541d540318036 0x1e7c16983ff06ce 0x159c3c1853114ee) (w 0x18143b5872303e2 0x217c01885b10432 0x14000802f0036 0x282a002c053000e))) (q (q (w 0x1b4a003c28307de 0x10a44188723007e 0xbe000877d0e16 0x228432480071129) (w 0x1e2f989f1099e 0x45c08186a50db1 0x1dfc00e849b14a6 0x25bc05d802f000e)) (q (w 0x1df43b584670a6a 0x1dfa003c01b0f0a 0xbc0e681b9003a 0x1df4003896f0176) (w 0x13c2b884670f0a 0x294a003c053000a 0x24dc08980910126 0x1f8200ec62b00aa)))))) (q (q (q (q (q (w 0x2db40af8191031e 0x15c01a870b003a 0xc0c3bf838703e2 0x1dac3c1872305be) (w 0x15a400d811f0f0a 0x142b8800110be 0x160298007009e 0x1e00080b712dd)) (q (w 0x10a002c0050eb5 0x400280b712de 0x6e000812a800b 0x760008afd021d) (w 0x410c863f1579 0x1dec4cf84ea805f 0x10c40de4031800a 0x410c802904ce))) (q (q (w 0x3c0368434806b 0xf1444d8209006a 0xd60008219000a 0xd417380491129) (w 0xbc3c38219000a 0x10c413a40358002 0x99c0c185fb0472 0x3a014c0010052)) (q (w 0x41e2802901ea 0x18bc014c2190f0e 0x42888399006a 0x224c02c8030806b) (w 0x400286050432 0x25ba018c6f1006a 0x285a01ac58314ee 0x25bc36080510b4e)))) (q (q (q (w 0xf42c18035043e 0x1d6c01ac001000a 0xc201fc77d0062 0x2252018c03f110a) (w 0x1db414c803f856e 0x10e0008511000a 0x12600080210ed5 0x437a80210edd)) (q (w 0x1bc40188048809f 0x1e1c40082128063 0x14e00084dd005e 0xdc42b488eb10d9) (w 0xa8202bc8010f0e 0x104422785f3039e 0x15c3ae836d00f2 0x16c424180050a6a))) (q (q (w 0xa2029c03100a6 0x240a014c02d0002 0x334440087870ae2 0x1444029862f0052) (w 0xa014c3990062 0xc401486ed1002 0xe2410c80428053 0x843b681ab0906)) (q (w 0x1dd2016c001000a 0x15a4235889514f6 0xa340d5844f005a 0x841c485110eda) (w 0x1bc400080050906 0x1dea014c0290062 0x177400e402d800a 0x410c8583157a))))) (q (q (q (q (w 0xfac2858522803b 0x1c0c2ea858d01f6 0x222430b829d0d8e 0xc600080050cce) (w 0x9ec26489eb06c9 0x239c4ef85150002 0x7641b88813073e 0xa43ad802d0087)) (q (w 0x18fc45e838680a7 0x1cc413081e30756 0x410c8779098e 0x1444264801d00af) (w 0x1860148053005a 0x15a01fc001007d 0x18401f801d0a22 0x10a4029802d0432))) (q (q (w 0x1e1a00ec0010052 0x264c0d7403f8992 0x18842cb83670562 0x1b5c4eb82dd1862) (w 0x3c50b8cff012a 0x199c10f80c1028a 0x1c24188831308f2 0x17fc313876f0e42)) (q (w 0x186406d881d0be2 0x12f4265803f0b06 0x14c016803b0852 0xee000801d0052) (w 0x194c14182f10c41 0xb447387870be6 0xee000803b0052 0xec24580530ed5)))) (q (q (q (w 0x4da00ec005003a 0x86446c863f0182 0x743ad403b8002 0x1c3402c81d0803b) (w 0x1e4c31684031472 0xfe39287910a22 0x15ec17885b30ff9 0x1ddc47387e1112a)) (q (w 0x4288828d0ef2 0x100c01d873080af 0x18401d84c680c3 0x15c288862d0852) (w 0xa4029801d005a 0xec00e88848077 0x1c8401887088077 0xc600283890c5e))) (q (q (w 0x15e00082190089 0x87402b88c702c9 0x178417b8a7104ea 0x132c01888d90622) (w 0x140aa8511097a 0xb4a018c0010432 0x18fc0608471076a 0x864214803111b2)) (q (w 0xb401d88850002 0x1d6c0148053003a 0x1449088d8803b 0x11b2014c0010432) (w 0x289c13a85a700a2 0xc0c00287870c4a 0x418840318002 0x14600083148077)))))))) (q (q (q (q (q (q (q (w 0x2362029c0010665 0x417a40578002 0x196000822080c3 0x17d2034c0011185) (w 0x405e406b8002 0x1be000866680db 0x11e2038c00106c9 0x433940738002)) (q (w 0x1e6000883280ef 0x209203fc0011125 0x41c240818002 0x21e00082f0810b) (w 0x1cd2044c0010fb5 0x43e0408b8002 0x23e00082d8811b 0x1f7a048c0010605))) (q (q (w 0x437d40938002 0x25e00080f0812b 0x8204cc0011031 0x445840218002) (w 0x19e00080668137 0x9204ec001042d 0x410840258002 0x2a600080f48143)) (q (w 0x1312056c0010775 0x402240af8002 0x2c6000823a808b 0x5d2059c001029d) (w 0x743bf40018002 0xbc018896e803b 0x23cc1f5402f8f0e 0x29344b9807d001e)))) (q (q (q (w 0x17ac24f8b2d014e 0xaba018c44703ee 0xc404f850503ce 0x127c15982c10db2) (w 0x7ca03ec0970bd6 0xac1f583d507fa 0x71436c803105ba 0x2ec298809f0e46)) (q (w 0x105a018c0970bd6 0x141436a82af00ca 0x17ac05d849f0276 0x1f4018881280cb) (w 0xc603280bb0a62 0xc44cf87b10e15 0x18144b780650e46 0x1dac00e802f0052))) (q (q (w 0xb40bb877d0042 0x2edc455824a805b 0xb4378402f8ab6 0xc6090822a805b) (w 0xb601688850051 0x743c386250161 0x18a01ac0351002 0xd601a8005800a)) (q (w 0xbe2f58531005d 0x16f41f5828f14f1 0x9d41d8802b0b72 0x7c41c3802f0b4e) (w 0x2ec2f587230a0a 0x18ac4b785310122 0xd400e84290ed6 0x1e14002802d0052))))) (q (q (q (q (w 0x1601485710eb6 0x2b200ec05d0f0d 0xe82015c1f707da 0x1c2016c36f0376) (w 0xa2017c9e314aa 0x142002c005000e 0xcc004841f0bb6 0x26422d8a2300da)) (q (w 0x4fc0474007800a 0x1ba2003c099000e 0x288a004c6ef038e 0x23ec04740298152) (w 0x116c04c849d000e 0x52003c77d0012 0x15a401887a10022 0x277c336802906e2))) (q (q (w 0x1ec401683570692 0x1e1c56388f90e22 0x26403b849d1002 0x1dc437b872908b6) (w 0x1400387610f2a 0x1db403d878a800f 0x10a43904007800e 0x10a439340098eb2)) (q (w 0x9c00440118ebe 0x2ac3b84009800e 0x288a003c0070012 0x1b424e813b15f6) (w 0x26002845b0132 0xf2c0b540158de2 0x1bc04b81df013a 0x1dea013c13b00fe)))) (q (q (q (w 0x1c200ac77d002a 0xe7c4ef827b13d6 0x6341b881d91026 0x16c0b040298c0a) (w 0x26fc33a80a3058e 0xe94336863b0236 0xe7c4ef827b0692 0x1c2c016c3711026)) (q (w 0x764356803d0052 0x1c00a875b000a 0x1a2003c77f0ed6 0x1ab400ac0b30116) (w 0x1df4003877b000a 0xa600289aa800f 0x143c04007800e 0x2954013870a8063))) (q (q (w 0x1bc400381c70e46 0x9e3bf80050d5a 0x9c3bf80430eb5 0x12fa013c76b000e) (w 0x600286f10002 0x4019c0050d59 0xa5c13d802e8003 0x28bc391887f15aa)) (q (w 0x2bc643402f804a 0x1ab4017814d065e 0x1c2f780610002 0x3a000c005004e) (w 0x1dfa003c08100d6 0x63be876b0002 0xeb2013c1e31591 0xe1a017c2610c4e)))))) (q (q (q (q (q (w 0x7e00f802f0142 0x1d6c01ac4290e45 0x984013403d802a 0x10e20180a10c5a) (w 0xf43c3801f16f9 0x7e00280010096 0x1cc62480071255 0x17bc0598069015e)) (q (w 0x1dea003c02100c2 0x10c023401f803e 0x181401e870b0087 0x8c43ae403d91d2) (w 0x11e002878d0852 0x2840298045001d 0x984037802704e2 0x15d45868852808b))) (q (q (w 0x27c4324842d07de 0x73445088950506 0x984022870d00b2 0x1c9404a875d007e) (w 0x18142f9803d008e 0x1dfc000804b003e 0x12c000401f8066 0xa0c04387b8807b)) (q (w 0xfe2f984c90ca6 0x3043df89010f0d 0xeac050836700ae 0x100c3168261004e) (w 0x239c01f402783c6 0x9e01a8027098e 0x2842c5881f0075 0xbe313802f070e)))) (q (q (q (w 0xf401a802716fa 0x9e0028001003e 0x9c23380070eb5 0xcc3bf8001003e) (w 0x170c5868450800f 0xa0c13085750afa 0x1924216879b0c0e 0x22842b584cf13e2)) (q (w 0x10c2f9870f039a 0xc6c00886ad0f3a 0x1c02787970f2a 0x7e00280010732) (w 0x1ab400f802f0c81 0x13c3cb831b0022 0x140008399000e 0x1e1c3138640803f))) (q (q (w 0x239c387803f0806 0xc6c008801f0f12 0x13c3ca86ad0f2e 0x140008399000e) (w 0x1d7c11887968023 0x1400380010022 0xe2003c0410003 0x4241838906e2)) (q (w 0x4a2008c787000e 0x460088801000a 0x120c1c486470f1d 0x1e1c00880070002) (w 0x4600b80010356 0x5e00285651015 0xcc4028809d10cd 0x19c45f85ed0126))))) (q (q (q (q (w 0xdb4030801700ea 0x43c384830006 0x159401840038022 0x6e00d875a802f) (w 0x26400d80690e0d 0x6743c7401b9726 0x6c3ad80250782 0xc3b580170de2)) (q (w 0x1f92001c0110002 0x5e00281ab109e 0xdb400b83c100e9 0x4600080110906) (w 0x145c0da84c10871 0x76445389f11686 0x44001876b0be6 0x1e00387868007))) (q (q (w 0x1c3c3856f107d 0x1400080030906 0x1fcc15d80a48023 0x1d6a00bc5f3114e) (w 0x5e4008017004a 0xc00b856f0ee5 0x12a001c0050022 0xc003800100be)) (q (w 0x1d6c0068002800f 0xee40004007800e 0x17c20c4007800e 0xc00080070096) (w 0xb2000c77f0052 0x4c40b740038396 0x14041877c800f 0x21408286f4801b)))) (q (q (q (w 0x1c54009870e8023 0x442b286f1135e 0x4c39640118002 0x1bc4000877d0012) (w 0x343c385650022 0x1df2004c0010062 0x242b7875b002a 0x49400740098062)) (q (w 0x134054809b07d6 0x145be86250c26 0x363c380010de2 0x32008c4f303c9) (w 0x363be80310ade 0xd6c044802b0e15 0x24000849f0ef6 0xc42b7877d001a))) (q (q (w 0xeb2004c0490de2 0x24378400d872e 0x2416587228013 0x1e1c008870a8027) (w 0x2400080030026 0xe40080310ade 0x1a1403c88bf0a65 0x1cc0078463028e)) (q (w 0x1842f780b3015e 0x15bc3c3875b000a 0x1c8a004c0030062 0x22fc0468925029a) (w 0x242b7875b097e 0xe00280310006 0x1c8a004c5110039 0x16542cb800905aa))))))) (q (q (q (w 0x2c12c8261001a 0xc6c000876b0c56 0xc018856f000a 0x1df400080030032) (w 0x15415984928007 0x434012815f0742 0x22fc19683670662 0x2df2004c0610bda)) (q (w 0xdb2001c0050006 0x2e241871f124a 0x7ac2508099000d 0x10401b8786800f) (w 0x1dea007c1770ef6 0x40bb800f000e 0xc37880210ed6 0xedc3ff800a800f))) (q (q (w 0x2e00187370006 0x3e3ad83f70005 0x140078009097d 0x144401187868013) (w 0x341c3fe400f8906 0x98400685950b2e 0x1814000800b0c56 0xf043ba400b800a)) (q (w 0x4005856501a2 0x2e00480310006 0x400582590ed5 0x4004800f0012) (w 0x1e1401980070006 0x51356 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h47 h52 h58 h59 h60 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2680955 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z822,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨Z291,(R u21 Z1083 21),(R Z2169 u122 122),Z3613⟩,⟨Z505,(R Z1282 u81 81),Z2412,Z3940⟩,⟨Z651,(R u63 Z1573 63),(R Z2776 u53 53),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R Z61 u130 130),Z929,(R u101 Z1996 101),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z376 u136 136),(R u85 Z1156 85),Z2262,Z3703⟩,⟨Z524,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2474,Z3966⟩,⟨(R Z723 u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u63 Z2824 63),Z4134⟩⟩,⟨⟨(R u1 Z104 1),Z972,Z2051,Z3328⟩,⟨Z459,Z1199,Z2332,Z3823⟩,⟨Z548,(R u85 Z1490 85),Z2586,Z4026⟩,⟨Z783,Z1757,(R Z2907 u116 116),Z783⟩⟩,⟨⟨(R Z164 u36 36),(R Z1038 u116 116),(R u121 Z2102 121),Z3498⟩,⟨Z484,Z1226,Z2359,Z3911⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1521,(R Z2645 u116 116),Z4056⟩,⟨Z805,(R u37 Z1879 37),(R u121 Z2941 121),Z805⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z897,Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z326 u5 5),(R u85 Z1108 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645⟩,⟨Z510,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2421,Z3946⟩,⟨(R Z669 u69 69),Z1584,Z2793,Z4114⟩⟩,⟨⟨(R u65 Z65 65),Z936,(R u101 Z2000 101),Z3306⟩,⟨Z404,(R u85 Z1167 85),(R (R Z2275 u100 100) u124 124),Z3749⟩,⟨Z532,Z1385,Z2485,Z3972⟩,⟨Z754,Z1642,Z2842,Z4144⟩⟩,⟨⟨(R u65 Z126 65),Z982,(R Z2059 u100 100),Z3417⟩,⟨Z465,Z1213,Z2341,Z3868⟩,⟨Z555,Z1503,(R Z2592 u122 122),Z4035⟩,⟨Z788,Z1765,(R Z2911 u116 116),Z788⟩⟩,⟨⟨Z178,(R u21 Z1044 21),Z2135,Z3517⟩,⟨Z491,Z1235,Z2366,Z3919⟩,⟨Z609,Z1556,(R u60 (R u52 Z2656 52) 60),Z4063⟩,⟨Z809,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z809⟩⟩⟩,⟨⟨⟨Z35,Z920,(R u37 Z1971 37),Z3192⟩,⟨Z334,Z1129,Z2218,Z3663⟩,⟨Z515,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2435,Z3952⟩,⟨Z684,Z1596,(R Z2802 u117 117),Z4120⟩⟩,⟨⟨(R u65 Z70 65),Z954,Z2020,Z3317⟩,⟨(R u1 Z420 1),Z1180,(R u101 Z2310 101),Z3774⟩,⟨Z539,(R Z1391 u92 92),(R u121 Z2516 121),Z3979⟩,⟨Z772,(R Z1656 u94 94),Z2859,Z772⟩⟩,⟨⟨(R u65 Z130 65),Z990,(R u57 Z2070 57),Z3430⟩,⟨Z472,Z1218,Z2346,Z3900⟩,⟨Z559,Z1511,(R u52 Z2604 52),Z4041⟩,⟨Z792,Z1808,(R u57 Z2928 57),Z792⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1062 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3524⟩,⟨Z497,(R u57 Z1248 57),Z2370,(R (R Z3928 u36 36) u100 100)⟩,⟨(R Z615 u92 92),(R u63 Z1560 63),(R u60 (R u52 Z2665 52) 60),Z4070⟩,⟨Z813,(R u37 Z1910 37),Z3105,Z813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z924,(R u101 Z1986 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z346,(R u21 Z1140 21),Z2222,Z3670⟩,⟨Z519,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3959⟩,⟨Z719,Z1606,(R u63 Z2811 63),Z4126⟩⟩,⟨⟨(R u1 Z91 1),Z968,(R Z2034 u36 36),Z3322⟩,⟨(R u65 Z443 65),Z1191,(R u101 Z2322 101),Z3816⟩,⟨Z544,(R u21 Z1449 21),(R u52 Z2553 52),(R (R Z4022 u36 36) u100 100)⟩,⟨Z778,Z1732,Z2889,Z778⟩⟩,⟨⟨Z149,(R u52 Z1008 52),(R Z2086 u33 33),Z3489⟩,⟨Z476,Z1222,Z2351,(R (R Z3906 u36 36) u100 100)⟩,⟨Z567,Z1515,(R Z2641 u116 116),Z4050⟩,⟨Z796,(R (R Z1812 u97 97) u100 100),(R u121 Z2937 121),Z796⟩⟩,⟨⟨Z284,(R u21 Z1077 21),(R Z2164 u122 122),Z3602⟩,⟨Z501,(R u121 Z1271 121),Z2374,Z3932⟩,⟨Z645,(R u63 Z1566 63),Z2767,Z4077⟩,⟨Z817,(R u101 Z1933 101),(R u63 (R u57 Z3117 57) 63),Z817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z823,(R u101 Z1939 101),(R (R Z3155 u117 117) u127 127)⟩,⟨Z293,(R u21 Z1085 21),Z2170,Z3632⟩,⟨Z506,Z1288,Z2413,Z3943⟩,⟨Z656,Z1574,Z2790,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R Z930 u81 81),(R u101 Z1997 101),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z400,(R u85 Z1157 85),(R (R Z2270 u100 100) u124 124),Z3742⟩,⟨Z528,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2482,(R (R Z3969 u36 36) u100 100)⟩,⟨Z724,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2829 u53 53),Z4137⟩⟩,⟨⟨(R u65 Z116 65),Z979,Z2052,Z3351⟩,⟨Z460,Z1202,Z2333,Z3825⟩,⟨Z550,(R u85 Z1493 85),(R (R Z2588 u116 116) u122 122),Z4027⟩,⟨Z784,Z1758,(R Z2908 u116 116),Z784⟩⟩,⟨⟨Z172,(R (R Z1039 u92 92) u116 116),(R u121 Z2106 121),Z3500⟩,⟨Z486,Z1227,Z2361,Z3914⟩,⟨Z592,Z1524,Z2646,Z4057⟩,⟨Z806,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),Z806⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z898,(R u37 Z1959 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z331,(R u85 Z1109 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3649⟩,⟨Z511,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2426,(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z670 u69 69),Z1585,Z2794,Z4115⟩⟩,⟨⟨(R u65 Z67 65),Z941,Z2009,Z3310⟩,⟨Z405,(R u85 Z1168 85),(R u37 Z2281 37),Z3756⟩,⟨Z533,(R Z1388 u92 92),Z2486,Z3973⟩,⟨Z761,(R (R Z1653 u92 92) u94 94),Z2851,Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R Z983 u81 81),(R Z2060 u100 100),Z3422⟩,⟨Z469,Z1215,Z2342,Z3895⟩,⟨Z556,Z1504,(R (R Z2593 u116 116) u122 122),(R (R Z4038 u36 36) u100 100)⟩,⟨Z789,Z1782,(R u57 Z2924 57),Z789⟩⟩,⟨⟨Z179,(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3519⟩,⟨Z492,(R u57 Z1239 57),Z2367,Z3922⟩,⟨(R Z612 u92 92),(R u63 Z1557 63),(R u60 (R u52 Z2658 52) 60),(R (R Z4067 u36 36) u100 100)⟩,⟨Z810,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3039 121),Z810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z921,(R u37 Z1974 37),(R Z3205 u122 122)⟩,⟨Z335,(R u21 Z1130 21),Z2219,Z3665⟩,⟨Z516,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3953⟩,⟨Z702,(R Z1601 u127 127),(R Z2803 u117 117),Z4122⟩⟩,⟨⟨(R u65 Z71 65),Z956,Z2025,Z3318⟩,⟨(R u65 Z434 65),Z1182,(R u101 Z2311 101),Z3795⟩,⟨Z541,(R Z1392 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4017⟩,⟨Z773,(R (R Z1658 u92 92) u94 94),(R u52 Z2860 52),Z773⟩⟩,⟨⟨Z139,Z992,(R u57 Z2074 57),Z3447⟩,⟨Z473,Z1219,Z2347,Z3901⟩,⟨Z564,Z1512,Z2610,Z4042⟩,⟨Z793,Z1809,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z793⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1066 85),Z2156,Z3525⟩,⟨Z498,(R u57 Z1251 57),Z2371,Z3929⟩,⟨(R Z616 u92 92),Z1561,(R u52 (R Z2670 u36 36) 52),Z4071⟩,⟨Z814,(R u37 Z1911 37),(R u63 (R u57 Z3106 57) 63),Z814⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z925,(R u101 Z1987 101),(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z347 u69 69),(R u21 Z1142 21),Z2250,Z3689⟩,⟨Z520,Z1341,Z2465,Z3963⟩,⟨(R Z720 u94 94),Z1609,(R u63 Z2814 63),Z4129⟩⟩,⟨⟨(R u1 Z92 1),Z969,Z2045,Z3323⟩,⟨(R u65 Z446 65),Z1193,Z2325,Z3817⟩,⟨Z545,(R u21 Z1452 21),(R u52 Z2554 52),Z4023⟩,⟨Z780,(R (R Z1735 u33 33) u36 36),Z2893,Z780⟩⟩,⟨⟨Z152,(R (R Z1010 u28 28) u148 148),(R u121 Z2093 121),Z3491⟩,⟨Z478,Z1223,Z2354,Z3907⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1516,(R Z2642 u116 116),(R (R Z4053 u36 36) u100 100)⟩,⟨Z797,(R (R Z1813 u97 97) u100 100),(R u121 Z2938 121),Z797⟩⟩,⟨⟨Z287,(R u21 Z1078 21),(R Z2166 u122 122),Z3608⟩,⟨Z502,(R u121 Z1274 121),Z2375,Z3933⟩,⟨Z647,(R u63 Z1569 63),Z2768,(R (R Z4103 u36 36) u100 100)⟩,⟨Z819,(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),Z819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z883,(R u101 Z1940 101),Z3158⟩,⟨(R Z296 u69 69),(R u85 Z1103 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3635⟩,⟨Z507,Z1305,Z2415,Z3944⟩,⟨(R Z666 u69 69),Z1580,Z2791,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z63 65),(R Z932 u81 81),(R u101 Z1998 101),Z3304⟩,⟨Z401,(R u85 Z1159 85),(R (R Z2273 u100 100) u124 124),Z3746⟩,⟨Z529,Z1379,Z2483,Z3970⟩,⟨Z727,Z1640,Z2838,Z4139⟩⟩,⟨⟨(R u65 Z117 65),Z980,Z2053,Z3388⟩,⟨Z462,Z1204,Z2335,Z3854⟩,⟨Z551,(R Z1496 u94 94),(R (R Z2589 u116 116) u122 122),Z4030⟩,⟨Z785,(R (R Z1760 u97 97) u100 100),Z2909,Z785⟩⟩,⟨⟨Z173,(R (R Z1040 u92 92) u116 116),(R u121 Z2109 121),Z3501⟩,⟨Z488,Z1228,Z2362,Z3916⟩,⟨Z596,Z1525,(R u60 (R u52 Z2649 52) 60),Z4058⟩,⟨Z807,(R u101 Z1889 101),(R u121 Z2943 121),Z807⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z903,(R u37 Z1961 37),(R (R Z3182 u64 64) u190 190)⟩,⟨Z332,(R u85 Z1112 85),Z2214,Z3651⟩,⟨Z512,(R (R Z1313 u58 58) u154 154),(R Z2429 u127 127),Z3950⟩,⟨Z671,Z1587,Z2796,Z4116⟩⟩,⟨⟨(R u65 Z68 65),Z944,Z2011,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u1 Z408 1),(R u85 Z1170 85),(R (R Z2299 u47 47) u173 173),Z3769⟩,⟨Z534,(R Z1389 u92 92),Z2487,Z3974⟩,⟨Z764,(R (R Z1654 u92 92) u94 94),(R (R Z2856 u117 117) u127 127),Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R Z988 u81 81),Z2064,Z3424⟩,⟨Z470,Z1216,Z2343,Z3896⟩,⟨Z557,Z1506,Z2594,Z4039⟩,⟨Z790,Z1785,(R u57 Z2925 57),Z790⟩⟩,⟨⟨Z181,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3521⟩,⟨Z495,(R u57 Z1242 57),Z2368,Z3924⟩,⟨Z613,Z1558,(R u52 Z2660 52),Z4068⟩,⟨Z811,(R u37 Z1907 37),(R u121 Z3040 121),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z922,(R (R Z1983 u47 47) u167 167),(R (R Z3206 u94 94) u122 122)⟩,⟨Z343,(R u21 Z1131 21),Z2220,Z3666⟩,⟨Z517,(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3954⟩,⟨Z706,(R Z1603 u127 127),(R Z2804 u117 117),Z4124⟩⟩,⟨⟨Z88,(R Z959 u17 17),Z2026,Z3319⟩,⟨(R u65 Z440 65),Z1187,(R u101 Z2316 101),Z3800⟩,⟨Z542,Z1393,Z2541,Z4018⟩,⟨Z775,Z1712,Z2862,Z775⟩⟩,⟨⟨Z141,(R u52 Z993 52),(R u57 Z2076 57),Z3473⟩,⟨Z474,Z1220,Z2348,Z3902⟩,⟨Z565,Z1513,Z2613,Z4043⟩,⟨Z794,Z1810,(R u121 Z2935 121),Z794⟩⟩,⟨⟨(R Z191 u100 100),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2158,Z3545⟩,⟨Z499,(R u121 Z1265 121),Z2372,Z3930⟩,⟨(R Z617 u92 92),(R u63 Z1562 63),Z2753,Z4072⟩,⟨Z815,(R u37 Z1913 37),(R u57 Z3111 57),Z815⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z926,(R u101 Z1988 101),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z349 u69 69),(R u21 Z1143 21),Z2253,Z3694⟩,⟨Z521,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2468,Z3964⟩,⟨(R Z721 u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 Z2815 63),Z4131⟩⟩,⟨⟨(R u1 Z102 1),Z970,Z2046,Z3325⟩,⟨(R u65 Z449 65),Z1196,Z2329,Z3820⟩,⟨Z546,(R u85 Z1487 85),(R u52 Z2557 52),Z4024⟩,⟨Z781,Z1755,Z2895,Z781⟩⟩,⟨⟨Z155,(R Z1036 u92 92),(R u121 Z2096 121),Z3495⟩,⟨Z479,Z1224,Z2356,Z3908⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1518,(R Z2643 u116 116),Z4054⟩,⟨Z801,(R (R Z1814 u97 97) u100 100),(R u121 Z2939 121),Z801⟩⟩,⟨⟨Z288,(R u21 Z1080 21),(R Z2167 u122 122),Z3611⟩,⟨Z503,(R u121 Z1277 121),Z2377,Z3936⟩,⟨Z648,(R u63 Z1571 63),Z2770,(R (R Z4104 u36 36) u100 100)⟩,⟨Z820,(R u101 Z1936 101),(R u121 Z3137 121),Z820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z894,(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),(R u85 Z1106 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3639⟩,⟨Z508,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2417,Z3945⟩,⟨(R Z668 u69 69),Z1582,Z2792,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R Z934 u81 81),(R u101 Z1999 101),Z3305⟩,⟨Z403,(R u85 Z1166 85),(R (R Z2274 u100 100) u124 124),Z3747⟩,⟨Z531,Z1384,Z2484,Z3971⟩,⟨Z753,Z1641,Z2839,Z4141⟩⟩,⟨⟨(R u65 Z118 65),Z981,Z2057,Z3412⟩,⟨Z463,Z1205,Z2340,Z3866⟩,⟨Z554,Z1501,(R (R Z2591 u116 116) u122 122),Z4034⟩,⟨Z787,(R (R Z1761 u97 97) u100 100),(R Z2910 u116 116),Z787⟩⟩,⟨⟨Z175,(R (R Z1041 u92 92) u116 116),Z2117,Z3505⟩,⟨Z489,Z1231,Z2365,Z3918⟩,⟨Z602,Z1553,(R u60 (R u52 Z2652 52) 60),Z4061⟩,⟨Z808,(R u101 Z1891 101),(R u121 Z2944 121),Z808⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z906 u17 17),(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z333,(R Z1128 u94 94),Z2217,Z3661⟩,⟨Z513,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2432 u127 127),Z3951⟩,⟨Z683,Z1591,Z2797,Z4117⟩⟩,⟨⟨(R u65 Z69 65),Z953,Z2019,(R (R Z3315 u124 124) u127 127)⟩,⟨(R u1 Z415 1),(R u85 Z1171 85),(R u101 Z2304 101),Z3773⟩,⟨Z538,(R Z1390 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3977⟩,⟨Z771,(R (R Z1655 u92 92) u94 94),(R (R Z2858 u117 117) u127 127),Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z989,(R u57 Z2067 57),Z3427⟩,⟨Z471,Z1217,Z2345,Z3897⟩,⟨Z558,Z1507,(R u52 Z2600 52),Z4040⟩,⟨Z791,(R (R Z1788 u33 33) u36 36),(R u57 Z2926 57),Z791⟩⟩,⟨⟨Z184,(R u85 Z1060 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3522⟩,⟨Z496,(R u57 Z1245 57),Z2369,Z3925⟩,⟨(R Z614 u92 92),Z1559,(R u60 (R u52 Z2662 52) 60),Z4069⟩,⟨Z812,(R u37 Z1908 37),(R u121 Z3041 121),Z812⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z923,(R u101 Z1985 101),(R (R Z3207 u94 94) u122 122)⟩,⟨Z344,(R u21 Z1133 21),Z2221,Z3668⟩,⟨Z518,(R (R Z1339 u94 94) u122 122),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3957⟩,⟨(R Z718 u94 94),(R Z1605 u127 127),Z2806,Z4125⟩⟩,⟨⟨(R u1 Z90 1),Z967,Z2031,Z3321⟩,⟨(R u65 Z441 65),Z1190,(R u101 Z2317 101),Z3810⟩,⟨Z543,Z1447,(R u52 Z2545 52),Z4019⟩,⟨Z777,Z1730,Z2863,Z777⟩⟩,⟨⟨Z146,Z1001,(R u57 Z2080 57),Z3488⟩,⟨Z475,Z1221,Z2349,Z3903⟩,⟨Z566,Z1514,Z2639,Z4046⟩,⟨Z795,Z1811,(R u121 Z2936 121),Z795⟩⟩,⟨⟨Z247,Z1076,Z2161,Z3598⟩,⟨Z500,(R u121 Z1268 121),Z2373,Z3931⟩,⟨(R Z639 u5 5),(R u63 Z1563 63),Z2764,Z4075⟩,⟨Z816,(R u101 Z1932 101),(R u57 Z3112 57),Z816⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z927,(R u101 Z1995 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z352 u69 69),(R u21 Z1144 21),Z2256,Z3701⟩,⟨Z522,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2471,Z3965⟩,⟨(R Z722 u94 94),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u63 Z2823 63),Z4133⟩⟩,⟨⟨(R u1 Z103 1),Z971,Z2047,Z3327⟩,⟨Z455,Z1197,Z2330,Z3821⟩,⟨Z547,(R u85 Z1488 85),Z2560,Z4025⟩,⟨Z782,Z1756,(R Z2906 u116 116),Z782⟩⟩,⟨⟨Z158,(R (R Z1037 u92 92) u116 116),(R u121 Z2100 121),Z3496⟩,⟨Z481,Z1225,Z2358,Z3909⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1519,(R Z2644 u116 116),Z4055⟩,⟨Z804,(R u37 Z1875 37),(R u121 Z2940 121),Z804⟩⟩,⟨⟨Z290,(R u21 Z1081 21),(R Z2168 u122 122),Z3612⟩,⟨Z504,(R u121 Z1280 121),Z2409,Z3938⟩,⟨Z650,(R u63 Z1572 63),Z2771,(R (R Z4105 u36 36) u100 100)⟩,⟨Z821,(R u101 Z1937 101),(R u121 Z3138 121),Z821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
