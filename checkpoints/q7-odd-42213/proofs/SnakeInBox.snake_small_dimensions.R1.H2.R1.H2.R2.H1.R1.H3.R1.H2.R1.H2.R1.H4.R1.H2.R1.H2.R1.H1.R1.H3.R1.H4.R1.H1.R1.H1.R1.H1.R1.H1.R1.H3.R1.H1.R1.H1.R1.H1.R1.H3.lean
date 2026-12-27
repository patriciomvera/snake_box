import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288703013) (lf 990910679573217476) (lf 3162411)) (node (lf 918828891648401540) (lf 1387137825643986964) (lf 6376054815) (lf 3318163)) (node (lf 5838921759) (lf 55531042054213) (lf 136904835915945) (lf 98966247473176)) (node (lf 1351717) (lf 7315529805) (lf 2056315) (lf 138551351017536))) (node (node (lf 11074117765) (lf 4228259887) (lf 119311441764505) (lf 3359031)) (node (lf 172051) (lf 135252682399910) (lf 15504023779) (lf 3359079)) (node (lf 972865490711117960) (lf 954875284611965060) (lf 16980484325) (lf 109961632350236)) (node (lf 810742502202318980) (lf 5436465223) (lf 3162371) (lf 136353804124246))) (node (node (lf 1122313) (lf 35737416622121) (lf 6376087635) (lf 3227973)) (node (lf 29139004465157) (lf 35738221977629) (lf 1062975421309026468) (lf 3482023)) (node (lf 121506840682637) (lf 118210990497927) (lf 130857454665904) (lf 98967321215016)) (node (lf 127005875314855) (lf 1712209) (lf 3211535) (lf 127005875314855))) (node (node (lf 110512261111943) (lf 12953460881) (lf 6241755165) (lf 3244369)) (node (lf 99516339626117) (lf 105015911309471) (lf 66527500755045) (lf 3416479)) (node (lf 18143888220177) (lf 119311039013061) (lf 1859763) (lf 138550545711156)) (node (lf 97318121824393) (lf 6107586579) (lf 3277083) (lf 97318121824393)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 990910679573102740) (lf 3326251)) (node (lf 96216999387271) (lf 12148162708) (lf 122609976598687) (lf 3440993)) (node (lf 1253401) (lf 55530505150469) (lf 136904835899593) (lf 116558433779736)) (node (lf 55528894308389) (lf 5167947789) (lf 1702428837122097210) (lf 125357748158536))) (node (node (lf 13221798021) (lf 3154436111) (lf 136903762026697) (lf 3359035)) (node (lf 12013707411) (lf 4228341787) (lf 55531981545509) (lf 3178861)) (node (lf 10404369013426501148690) (lf 47834058006599) (lf 15906480301) (lf 138548935098396)) (node (lf 1026919682631049348) (lf 6375989319) (lf 3252619) (lf 1867876))) (node (node (lf 22541666164741) (lf 11215908654132681342992) (lf 14967087323) (lf 3227975)) (node (lf 83418980840616371454885892) (lf 95509714816837451367415836) (lf 13208364209916567371846) (lf 3252619)) (node (lf 990879889489035404) (lf 1035945575865450695) (lf 811091) (lf 116559507521576)) (node (lf 1035923583082487942) (lf 5436448785) (lf 3522833) (lf 1035923583082487942))) (node (node (lf 110512261111941) (lf 3557187603) (lf 121510733455517) (lf 3473749)) (node (lf 6641530511650192507012) (lf 4362592317) (lf 66527500754985) (lf 86871082516496)) (node (lf 2214797329) (lf 8560262138234951729288) (lf 16712130775) (lf 116560447045686)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3178789) (lf 8560081976655523119240)))) (node (node (node (lf 4630585349) (lf 7315234829) (lf 9076798002144061571270) (lf 3260721)) (node (lf 1187857) (lf 1499191) (lf 778321) (lf 3162467)) (node (lf 88520954912905) (lf 117111747322053) (lf 16712016041) (lf 136349643374616)) (node (lf 10773348927599370608644) (lf 14832771277) (lf 139105000063196) (lf 1638472))) (node (node (lf 581639) (lf 11879702695) (lf 1117012018962530504) (lf 3309885)) (node (lf 46730922074131) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3309933)) (node (lf 981871590655615122) (lf 56630687948871) (lf 16040911055) (lf 105563719991326)) (node (lf 30239321546759) (lf 6375989263) (lf 3326211) (lf 2064508))) (node (node (lf 40133852274697) (lf 12953460911) (lf 1810525) (lf 3490121)) (node (lf 117108525670547) (lf 35738356211759) (lf 128108608413863) (lf 3449251)) (node (lf 855771900802187406) (lf 1646665) (lf 2056439) (lf 136350717116456)) (node (lf 26940786663433) (lf 14027448465) (lf 3277079) (lf 26940786663433))) (node (node (lf 7379454313395251101828) (lf 12550840499) (lf 139103053717661) (lf 3408215)) (node (lf 5838675987) (lf 106115624206496) (lf 57731139051561) (lf 116557896908816)) (node (lf 88521357631633) (lf 745549) (lf 16577650871) (lf 136351656640566)) (node (lf 385069) (lf 51132995510293) (lf 3227943) (lf 385069)))) (node (node (node (lf 4630683653) (lf 15906218149) (lf 1108007568621101254) (lf 3391797)) (node (lf 7674638247921714299016) (lf 104465887019174) (lf 1585318752055590944) (lf 3391845)) (node (lf 972865490711117960) (lf 125907571875973) (lf 1941613) (lf 92369446043676)) (node (lf 125906229469349) (lf 13758931085) (lf 16980476124) (lf 138552693194836))) (node (node (lf 11208351879) (lf 16040452263) (lf 1117012018828214424) (lf 3350935)) (node (lf 29139004497941) (lf 35738222026805) (lf 130307497435301) (lf 3244399)) (node (lf 51129237020685) (lf 118211393167559) (lf 15906709681) (lf 126454441230366)) (node (lf 100617059377319) (lf 14966972615) (lf 3383707) (lf 100617059377319))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 68725718605909) (lf 3244363)) (node (lf 117108525703317) (lf 106115691405471) (lf 9076843046387410583718) (lf 3187075)) (node (lf 18144022470673) (lf 12101532526851584983048) (lf 2056419) (lf 109963242962996)) (node (lf 10920940892388331929608) (lf 941365585509941392) (lf 3490073) (lf 10920940892388331929608))) (node (node (lf 9887797121271134789636) (lf 1482805) (lf 1826911) (lf 3162463)) (node (lf 3691192327) (lf 12953452704) (lf 128108608659657) (lf 1179664)) (node (lf 106113677893785) (lf 1794253) (lf 16712122600) (lf 116561118134336)) (node (lf 1433773) (lf 1531274456545656852) (lf 3424553) (lf 1433773))))) (node (node (node (node (lf 141838207991812) (lf 4094042157) (lf 990910679573217428) (lf 3244331)) (node (lf 918828892453707908) (lf 11363464594523139899412) (lf 6375989279) (lf 3342687)) (node (lf 5838921735) (lf 46734143692805) (lf 16712016101) (lf 100065759117336)) (node (lf 29140078370853) (lf 5436448781) (lf 8389615707) (lf 1572928))) (node (node (lf 13221601413) (lf 3288719375) (lf 136903762043081) (lf 3408183)) (node (lf 221203) (lf 1107989974220161190) (lf 15436906723) (lf 3408231)) (node (lf 50029859676187) (lf 1026932878649892996) (lf 15906676941) (lf 116558702215196)) (node (lf 1026919682631073957) (lf 6376005711) (lf 3187075) (lf 1753174))) (node (node (lf 22541129293831) (lf 26941189333009) (lf 6376087579) (lf 3293509)) (node (lf 46732801187861) (lf 33538661785629) (lf 1062977070777794724) (lf 3359091)) (node (lf 720662262378037388) (lf 127008023109831) (lf 129757943038128) (lf 100066832859176)) (node (lf 100617059360903) (lf 5436465225) (lf 3244303) (lf 100617059360903))) (node (node (lf 110510650499205) (lf 1466419) (lf 68725718556701) (lf 3342673)) (node (lf 117108525670533) (lf 105015642808479) (lf 57731273498697) (lf 3383707)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 1728691) (lf 1474612)) (node (lf 128104984289447) (lf 14430150867) (lf 3522845) (lf 128104984289447)))) (node (node (node (lf 9798992004) (lf 3020201997) (lf 1761367) (lf 3178801)) (node (lf 113809185431687) (lf 99517749035156) (lf 122610177917086) (lf 3473761)) (node (lf 2214797333) (lf 55531042021381) (lf 136904835899561) (lf 117657945423896)) (node (lf 55528088969221) (lf 7315628109) (lf 16980599003) (lf 126457259802696))) (node (node (lf 73735) (lf 7449468967) (lf 119311307448473) (lf 3440955)) (node (lf 14161191059) (lf 8254906427) (lf 59930162274341) (lf 3195245)) (node (lf 87421711769747) (lf 56630151028807) (lf 139104127590573) (lf 1277980)) (node (lf 1368103) (lf 7449731143) (lf 3260675) (lf 1884262))) (node (node (lf 40133852209157) (lf 106114751783081) (lf 16846151899) (lf 3342663)) (node (lf 99516071190675) (lf 95509714830349899516968988) (lf 13208364209916567371814) (lf 3375481)) (node (lf 1302559) (lf 963883583378350214) (lf 811059) (lf 117659019165736)) (node (lf 1384489) (lf 5436416017) (lf 3178773) (lf 1384489))) (node (node (lf 92919001391241) (lf 3959873587) (lf 139103053766813) (lf 3490133)) (node (lf 7822122132367603810436) (lf 4362592305) (lf 57731273269289) (lf 92368640737296)) (node (lf 4362346521) (lf 8560262142083443769480) (lf 16712130743) (lf 117659958689846)) (node (lf 1044928033423917192) (lf 14430134419) (lf 3309861) (lf 1044928033423917192)))) (node (node (node (lf 1409392645) (lf 11879686309) (lf 999917878962176198) (lf 3326257)) (node (lf 82208726765350394861289480) (lf 3691405351) (lf 778273) (lf 3309923)) (node (lf 119307817394325) (lf 125907840344261) (lf 15638012073) (lf 138548666662936)) (node (lf 99517413531813) (lf 15906513101) (lf 16980590828) (lf 117661971955796))) (node (node (lf 4765048839) (lf 12819243183) (lf 977398781112287384) (lf 3326269)) (node (lf 29139004465171) (lf 12819325083) (lf 13134568226422339960868) (lf 3342701)) (node (lf 981886983818403986) (lf 12027664488512367419398) (lf 16040911023) (lf 109961766567966)) (node (lf 56628540153895) (lf 14027448519) (lf 3350935) (lf 56628540153895))) (node (node (lf 40134926016521) (lf 106114751766697) (lf 6241869909) (lf 3539273)) (node (lf 117110136283283) (lf 11732417495893935570990) (lf 9076870068535266394310) (lf 3473785)) (node (lf 999887088878043278) (lf 44535120453701) (lf 2023651) (lf 138549740404776)) (node (lf 26940786647049) (lf 14027432137) (lf 3408153) (lf 26940786647049))) (node (node (lf 24740957921293) (lf 12148170899) (lf 139103053652125) (lf 3359067)) (node (lf 2080579591) (lf 12953567408) (lf 66527500509225) (lf 125353990062096)) (node (lf 106113677910173) (lf 745551) (lf 2039929) (lf 138550679928886)) (node (lf 483373) (lf 1531274456545771588) (lf 3326247) (lf 483373)))) (node (node (node (lf 4630814725) (lf 1062946280693858444) (lf 1108007568553951430) (lf 3473717)) (node (lf 7674638256168252850312) (lf 1107989974220161190) (lf 1859683) (lf 3457381)) (node (lf 118757994471572) (lf 125908377247941) (lf 68726792429645) (lf 98966515908636)) (node (lf 125905424130181) (lf 15906611405) (lf 1024121) (lf 1736788))) (node (node (lf 13355835527) (lf 12819226767) (lf 6376104027) (lf 3440961)) (node (lf 46731190542357) (lf 33539064504349) (lf 1062977070778040516) (lf 3285391)) (node (lf 85837127537679366701088780) (lf 127007486189767) (lf 130857723298000) (lf 136350046027806)) (node (lf 96218610196615) (lf 16040714439) (lf 3178761) (lf 96218610196615))) (node (node (lf 110510650499207) (lf 12953460909) (lf 6241820749) (lf 3293515)) (node (lf 99516071190661) (lf 106115691372719) (lf 9076870068535266164902) (lf 3219847)) (node (lf 2214846493) (lf 12101532530700077023240) (lf 2056403) (lf 125356405981236)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 3522841) (lf 10920940892388331913224))) (node (node (lf 86321394720901) (lf 29140480991253) (lf 6376087639) (lf 3211615)) (node (lf 5838675975) (lf 1613893) (lf 16712016103) (lf 85772107743256)) (node (lf 106113677893777) (lf 1794255) (lf 16712122584) (lf 117660629778496)) (node (lf 1532077) (lf 121510599237829) (lf 3457321) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 3288702989) (lf 972894631594852500) (lf 3260715)) (node (lf 9961593105864873598982) (lf 1387141674136010772) (lf 12913148743045081579550) (lf 3375457)) (node (lf 10256632915856673882118) (lf 55530236715013) (lf 15638241481) (lf 105563317338136)) (node (lf 55528357437477) (lf 6241755205) (lf 8389615675) (lf 116561655005256))) (node (node (lf 11074183301) (lf 7449485359) (lf 119311441666201) (lf 3473719)) (node (lf 417811) (lf 4228358203) (lf 1876069) (lf 3506535)) (node (lf 10404368998033204142098) (lf 1026937276964839556) (lf 16980484301) (lf 125354795368476)) (node (lf 1026915284316102788) (lf 7449747535) (lf 3195139) (lf 126459138850916))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 8255135771) (lf 3342661)) (node (lf 46732801122309) (lf 68723570810909) (lf 1892455) (lf 3391859)) (node (lf 990879889489084564) (lf 118211393151111) (lf 1007715) (lf 105564391079976)) (node (lf 127005875364007) (lf 5436465169) (lf 3260687) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 3691421747) (lf 105181121517887267174711324) (lf 3375445)) (node (lf 117110136348821) (lf 860289795624386718) (lf 57731273498665) (lf 83572547584016)) (node (lf 2214830105) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 105565330604086)) (node (lf 792726454291169416) (lf 14698586323) (lf 3522847) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 6376054855) (lf 3211569)) (node (lf 113810124955783) (lf 99517749035156) (lf 778333) (lf 3490145)) (node (lf 1677893641) (lf 11953868503918762827780) (lf 128108474212521) (lf 125354526933016)) (node (lf 55528894341157) (lf 7315496973) (lf 16980598971) (lf 136352864600136))) (node (node (lf 4764803079) (lf 7449600047) (lf 136903762026649) (lf 3244349)) (node (lf 945853788618653843) (lf 3959840795) (lf 13134568226422340206660) (lf 3244397)) (node (lf 102815008792731) (lf 56630687899719) (lf 1957999) (lf 92369580261406)) (node (lf 30239724216359) (lf 5302181903) (lf 3285391) (lf 138555109113976))) (node (node (lf 40134925950981) (lf 11879702697) (lf 16846119067) (lf 3408201)) (node (lf 117108257235091) (lf 1564735) (lf 13208337187768711561254) (lf 3408249)) (node (lf 6375596047) (lf 1035941177416278150) (lf 679987) (lf 125355600674856)) (node (lf 26940786663461) (lf 12396576851988690042896) (lf 3277077) (lf 26940786663461))) (node (node (lf 110511187435657) (lf 11289668611578937106450) (lf 139103053717709) (lf 3539285)) (node (lf 2080579603) (lf 11806208975238779502624) (lf 66527500738633) (lf 100065222246416)) (node (lf 87045020344130017658339344) (lf 8560262142083443753096) (lf 16577781975) (lf 125356540198966)) (node (lf 1044931881915957384) (lf 1744981) (lf 3162407) (lf 1044931881915957384)))) (node (node (node (lf 4630618117) (lf 15906250925) (lf 1108007568621101266) (lf 3309875)) (node (lf 82209907356971112272592904) (lf 4228309031) (lf 761937) (lf 3342691)) (node (lf 119307817394313) (lf 125908377215173) (lf 136904835670185) (lf 1245208)) (node (lf 95119098552453) (lf 14832738501) (lf 16980590812) (lf 126458065109076))) (node (node (lf 11208302727) (lf 12819226791) (lf 1117012018962530456) (lf 3244351)) (node (lf 46732801122323) (lf 16845856923) (lf 130307766132901) (lf 3162479)) (node (lf 981886983952621714) (lf 12027736546106405347334) (lf 16040714415) (lf 116558836432926)) (node (lf 56627600613383) (lf 14966989007) (lf 3416479) (lf 56627600613383))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 8389369947) (lf 3162443)) (node (lf 86321931657349) (lf 11732417495893935505438) (lf 9076870068535266394278) (lf 3506553)) (node (lf 999903581619609742) (lf 40136939708425) (lf 2023635) (lf 1376296)) (node (lf 10920940892388331929636) (lf 14027432081) (lf 3424537) (lf 10920940892388331929636))) (node (node (lf 42333143965709) (lf 12550856883) (lf 995415378645057692) (lf 3391835)) (node (lf 3691241497) (lf 12953567392) (lf 15638257893) (lf 136349106503696)) (node (lf 106113677910169) (lf 181425459019852) (lf 25233924200) (lf 1490998)) (node (lf 483375) (lf 1531274456545771540) (lf 3375401) (lf 483375)))) (node (node (node (lf 10000343173) (lf 1433647) (lf 119311441764553) (lf 3506485)) (node (lf 7674638256168252833928) (lf 135252682399922) (lf 6913040483) (lf 3506533)) (node (lf 118757524668552) (lf 125908377182341) (lf 68726792429613) (lf 100066027552796)) (node (lf 125906229502117) (lf 14832738445) (lf 1024065) (lf 125358687682646))) (node (node (lf 13356032135) (lf 16040583343) (lf 8255152219) (lf 3547567)) (node (lf 46730922074117) (lf 68723570860085) (lf 1062977070778040484) (lf 3309935)) (node (lf 85837127663781805736280076) (lf 113812943986823) (lf 130857723297968) (lf 138549069316126)) (node (lf 127005338443943) (lf 16040845519) (lf 3178765) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 8389369941) (lf 3342667)) (node (lf 117108257235077) (lf 106115691372703) (lf 9076870067985174806694) (lf 3309947)) (node (lf 2214846489) (lf 12101532530700077006856) (lf 2056371) (lf 126455917625396)) (node (lf 92919941079177) (lf 6107603027) (lf 3162395) (lf 92919941079177))) (node (node (lf 95118293082253) (lf 1387141674136125476) (lf 6376087583) (lf 3244383)) (node (lf 5838921753) (lf 46734412161093) (lf 15638257865) (lf 86871619387416)) (node (lf 106113677861009) (lf 14631420108) (lf 136905708339416) (lf 125357211287616)) (node (lf 12483674284) (lf 121510599237781) (lf 3506473) (lf 12483674284))))) (node (node (node (node (lf 1204357) (lf 7315267629) (lf 990909030104334484) (lf 3309867)) (node (lf 87420906365063) (lf 12148162724) (lf 122610245099679) (lf 3408225)) (node (lf 10256777044239291924486) (lf 55531042086981) (lf 15638241449) (lf 109961363914776)) (node (lf 29139809902597) (lf 7315497029) (lf 8255135803) (lf 117661166649416))) (node (node (lf 13221666949) (lf 4228243495) (lf 136903762043033) (lf 3522871)) (node (lf 679955) (lf 8254890043) (lf 59930162520133) (lf 3539303)) (node (lf 10404369013426366930962) (lf 1630279) (lf 16980484269) (lf 136349911810076)) (node (lf 1026919682362613892) (lf 5436465167) (lf 3227907) (lf 138553766936676))) (node (node (lf 40134925950983) (lf 26941055115281) (lf 104576584825608357357961242) (lf 3211591)) (node (lf 83417800140907063963435012) (lf 95509714830349899919622172) (lf 56631493189671) (lf 3539315)) (node (lf 990878240020267148) (lf 127008023044231) (lf 1007667) (lf 109962437656616)) (node (lf 819750800968704134) (lf 5436448841) (lf 3326223) (lf 819750800968704134))) (node (node (lf 110511187370117) (lf 3959857203) (lf 139103053766869) (lf 3391829)) (node (lf 117110136283269) (lf 1581121) (lf 66527500755017) (lf 85771570872336)) (node (lf 2214830097) (lf 8560226109437932765320) (lf 16712130791) (lf 109963377180726)) (node (lf 1044931881915957412) (lf 14295916691) (lf 3211553) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 1540282755446358086) (lf 3244337)) (node (lf 927837191354310790) (lf 12148048020) (lf 6376103969) (lf 3514795)) (node (lf 1261025489527668744) (lf 11953940561512800755716) (lf 16712016073) (lf 126454038577176)) (node (lf 55528894275589) (lf 14027432133) (lf 2072701) (lf 138551887888456))) (node (node (lf 319495) (lf 7449468943) (lf 136903761928345) (lf 3277117)) (node (lf 1220629) (lf 8254873627) (lf 13134568226422340206628) (lf 3260781)) (node (lf 120407194837147) (lf 47833655336967) (lf 201218077605934) (lf 100066161770526)) (node (lf 56628003282983) (lf 7449862223) (lf 3293443) (lf 2031736))) (node (node (lf 22541666230281) (lf 106114751783057) (lf 9224371956933029675162) (lf 3457353)) (node (lf 99516339626131) (lf 35738356244535) (lf 13208364209916567142438) (lf 3424633)) (node (lf 86441664369572614550798350) (lf 1035945575865442438) (lf 1666398938913718322) (lf 126455112319016)) (node (lf 22542605918217) (lf 14027448521) (lf 3211543) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 12282405043) (lf 121510330736797) (lf 3359063)) (node (lf 3691192339) (lf 106115691323553) (lf 66527500738601) (lf 109960827043856)) (node (lf 88521357631641) (lf 647245) (lf 16577781943) (lf 126456051843126)) (node (lf 1044931881915941000) (lf 46734814781461) (lf 3211559) (lf 1044931881915941000)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 1108004270019068102) (lf 3375413)) (node (lf 6493974569610265067656) (lf 1396149973036711974) (lf 761889) (lf 3375461)) (node (lf 87971199090824) (lf 117111478853765) (lf 9150634525732254580904) (lf 86871887822876)) (node (lf 99517145063557) (lf 15906480325) (lf 139105000063196) (lf 136353669906516))) (node (node (lf 13355786375) (lf 11745419407) (lf 1117012018962432152) (lf 3277119)) (node (lf 15944596496389) (lf 1126004372998078618) (lf 128108474179749) (lf 3211631)) (node (lf 1286173) (lf 12027736550504854511622) (lf 131407076245678) (lf 125354929586206)) (node (lf 10847144912193109417990) (lf 16040730831) (lf 3547567) (lf 10847144912193109417990))) (node (node (lf 79791760533807327459983364) (lf 11879686313) (lf 6241869853) (lf 3195211)) (node (lf 99516339658901) (lf 106115691405495) (lf 8781695141208057757862) (lf 3539321)) (node (lf 1318945) (lf 12101532530700077023300) (lf 2023603) (lf 100067638165556)) (node (lf 10920940888539839889416) (lf 14027399313) (lf 3473689) (lf 10920940888539839889416))) (node (node (lf 9887797121270329483268) (lf 12282388627) (lf 1135028616763637916) (lf 3277149)) (node (lf 5838725145) (lf 106115624206496) (lf 136904835916005) (lf 138548129792016)) (node (lf 106113677910161) (lf 1695949) (lf 136905708339416) (lf 109964048269376)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 3408169) (lf 163831125229612)))) (node (node (node (lf 11074084997) (lf 3288719399) (lf 136903762043093) (lf 3522869)) (node (lf 1204243) (lf 135252212596902) (lf 194620404039779) (lf 3539301)) (node (lf 118757994471560) (lf 1026937276964864197) (lf 1639378441399271468) (lf 105563585773596)) (node (lf 125906229436549) (lf 1695823) (lf 991297) (lf 126458199326806))) (node (node (lf 891803995215036551) (lf 1450033) (lf 6241869851) (lf 3178821)) (node (lf 46732801155093) (lf 35738221977645) (lf 1044961022799544484) (lf 3342703)) (node (lf 121506840682645) (lf 127008023060679) (lf 130857723101360) (lf 1294366)) (node (lf 100616656707719) (lf 14966972559) (lf 3244301) (lf 100616656707719))) (node (node (lf 110511187370119) (lf 12953460905) (lf 6241820701) (lf 3211601)) (node (lf 117110136316053) (lf 106115691307167) (lf 1908841) (lf 3342715)) (node (lf 2214846481) (lf 114912455614601) (lf 1859795) (lf 136351522422836)) (node (lf 128104447402149) (lf 5704933395) (lf 3244315) (lf 128104447402149))) (node (node (lf 918820095555379332) (lf 1387141674136125460) (lf 6376054863) (lf 3277151)) (node (lf 5838921747) (lf 55530505183301) (lf 15638257833) (lf 92369177608216)) (node (lf 725166411895472272) (lf 5436448837) (lf 16712007896) (lf 126456722931776)) (node (lf 1417261) (lf 121510330671253) (lf 3522857) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a3d9c32d081d 0xa823dac33108fe 0xa7214cc2990aae 0x65c14742a184de) (w 0x50a070c0e10f6f 0x1b8434c47b9842e 0x19be371866e8f77 0xbc23dec6e30c41)) (q (w 0x158426a41e183c2 0x22c04c47bf8aae 0xc8a041c37d0106 0x10042018521004e) (w 0x22e1f2858b0b22 0x10623e0c3db07e9 0x1012209c4130aaa 0x1d6a20cc0e7062e))) (q (q (w 0x16423b0c7610a42 0xb7c0fe47c38aa2 0x5d408f47c585b2 0x1f1e24e84c8823f) (w 0x15443e4c5930f61 0x143c3c847cb8af6 0x195a3e7c57f0f9b 0x1aec35747d18db6)) (q (w 0x1b0c2a746778cee 0xd0401f46af8b72 0xa5c3de86168d87 0x1f5628a857e8fa7) (w 0x199a3ebc5490961 0x1f6e34387d98dc2 0x1a323eec50d0975 0xabc094468d8d1e)))) (q (q (q (w 0xcfc20b4445888a 0xfe43ed84988fbf 0x1f8618884008fb7 0x4122d6c5ad0b89) (w 0x143c2bf41058b9e 0x173e2ab82888b8b 0x1d7a3f1c25303f9 0xbe23f2c759085e)) (q (w 0x188414b47e784be 0x1fa613282808c43 0x165e22885190b2d 0x1e5a3f5c5690f45) (w 0x16623cbc75f01be 0x15742c947ed8a42 0x1d8c06f879a8fdf 0x181c340865a8fe3))) (q (q (w 0x15ea3f9c1f706ea 0x1fd63c687870ad2 0x15ea3fbc1bf053d 0x9cc14447f98ad6) (w 0x97c17947fb81a6 0x1ffe1a0800a8ffb 0x1822400c193051d 0x1fa2304c1f70b66)) (q (w 0x1b8436647d38fa6 0x9943e948038c32 0x20162a584b08fa7 0x100a403c58d03f9) (w 0xe3c1b5480988e2 0x84c0fe436b86d2 0x203637086189017 0x11cc407c5250b31))))) (q (q (q (q (w 0x19ac347861c9023 0x204e1fb82810c3b 0x205634d86c10cd1 0x105a40bc4b107ee) (w 0xa6240cc5510682 0x1a3c335481b8372 0x207e12f81ee903b 0x1b3a410c5190b31)) (q (w 0x1f6436646cf8da2 0x209637186a09047 0x1652413c4cd0d2e 0x181c0fb482988a2) (w 0x20ae13782888c0f 0x20b6289825f03d9 0x482417c17905f1 0x1b4431d40d581aa))) (q (q (w 0xc5425f41218bf2 0x18ee214857c8bf3 0x180c418c6c90b4d 0x20c432c48338006) (w 0x75a418c3750006 0x99413e48358036 0x20e63648658906f 0x15e241dc26f0515)) (q (w 0x1346268883d8ace 0x20fe33386e10c99 0x113e097846b089d 0x12c2420c265052d) (w 0x16cc2d848438312 0x16ce2a484ac8b63 0x16d4333869907e6 0x752333c64d0b6b)))) (q (q (q (w 0x9d40fe46998312 0x117c06183f4908b 0x21261e08540908f 0x15da425c2d705e9) (w 0x1a3c328484d883e 0x1e0a2fec5fd0ca3 0x16dc2ed484f8b3a 0x21460b982f88bb7)) (q (w 0x1c6a429c30107e5 0x169c001471b8176 0x16e431045a78b52 0x8d411882f28b53) (w 0xa042a683f4846b 0x18861e0853a8b73 0x215602a84f106b1 0x215e3ac83010eb5))) (q (q (w 0x21660e288450539 0x17fa42dc26f050d 0x194c0ec85ff8b6e 0x189e2db862690bb) (w 0x7da2dbc5b70c3d 0x19341ab461f9066 0x180e30181f69067 0x12f232cc65906e9)) (q (w 0x1b842e9485f8a42 0x1eec2fb46198c32 0x218e05f828090c3 0x1c6a327c6c10c9d) (w 0x20fc1fb471b817e 0x2196131828c907f 0x174a433c52b0979 0x168400148698fb2)))))) (q (q (q (q (q (w 0x1b042fd45a18b46 0xbd22fdc5d70b47 0x16dc431486b85ba 0x21be0bb82f090db) (w 0xada2eac6d10ba9 0x3dc39746d184ea 0x43c30c828090e3 0x21d618e84be90e7)) (q (w 0x21de0c484f103ad 0x10222eec6d90bb9 0x9dc2b24879863a 0x1a74259487b87ce) (w 0x10bc2bf487d8d1e 0x220637185f490ff 0x1052097c12f0289 0x1f4433d488387c6))) (q (q (w 0xd623e8c48506ea 0x15418081d90bfa 0x22162ff81d48bfb 0x12ba443c3e30809) (w 0x222e14088898a96 0x22362a083930a79 0x10ca11bc237011d 0x15e2447c3430676)) (q (w 0x84c14348918a06 0x224e10a85930aba 0x15e2231c46307e9 0x105a44ac56709f6) (w 0x1bba44bc57107d6 0xbe244cc055009e 0x694143489b84b6 0xa7a44ec1fb04e2)))) (q (q (q (w 0x1524266489f807a 0x228e27d857e9143 0x96c128884b03f9 0x1a3c34e484b85f2) (w 0x229e40a84ac914b 0x1f12454c5190b25 0x22ae17a82f904b6 0x352350c8810d41)) (q (w 0x21f433540d580ce 0x21f60d5829e8cd7 0x15da34dc6c10d35 0x1f12360c56709ee) (w 0x220617a82f904b2 0x22b62ca855d0511 0xfcc1fb8451015e 0x157445484b2915f))) (q (q (w 0x22a614782890302 0xada458c2d703f9 0x13a43c548b3825a 0x14842c948b589e6) (w 0x216c40582f8916f 0x22ee057828e9173 0x1362405c2331015 0x9c440548bd806e)) (q (w 0x202e17c8289051e 0xa1a45fc0df0809 0xbec1ae48c18ac2 0x23161f188be9187) (w 0x14fa2d8c5b10005 0x15b426c48c7847a 0x232e029835c9193 0x132a466c0870135))))) (q (q (q (q (w 0x15bc15048cf893a 0x20fe41f835891a3 0xcb4469c49d0999 0x229645285d891ab) (w 0x235e01a8039012d 0xa62231c0c308c5 0x18f42f248d985ba 0x19ae33583f28bcb)) (q (w 0xc3c1ba88390c81 0x202e40582f49073 0x236e39c81010edd 0x23763c783010f4d) (w 0x8601082170349 0xa8201cc039046d 0x15a442642178ad6 0x21362b58578846f))) (q (q (w 0xa22462c4211189 0x138c46a48df81ae 0x21662b7885891ab 0x17f2440c1771101) (w 0x16bc00145fd89e2 0x16962d280028b5f 0x7da001c5ab0005 0x18140fb45ab8c02)) (q (w 0x9b630a826c83ef 0xac2300c6290561 0x19541ba42b18c56 0x185632b83748c0b) (w 0xdd2314c65b06e9 0x19cc22343758cba 0x111e33a84468c57 0x127a32ac695093d)))) (q (q (q (w 0x1a4424f46578d26 0x196e362854e893f 0x16222a7c6c70a9d 0x1b742c4465d8dbe) (w 0x180637186008b13 0x111a315c6e30c55 0x1b8432d44478dc2 0x176634785d88cb7)) (q (w 0x17222f1c63d0bc5 0x1b642f645c98c7a 0x18f636c86788bdb 0x16aa339c6d90d69) (w 0x1b6430245ab8db2 0x127e36c849e8c0b 0x169233ac6db0d55 0x1b6c30a45a58db6))) (q (q (w 0x17c636485f08c2b 0x1922320c6c90c81 0x1aec30846498d92 0xe35d80028c23) (w 0x190a0fbc6bb03ed 0x1a042d746438d02 0x18a634086288b5f 0x17ca2e3c6390b8d)) (q (w 0x18e431945f38c72 0x184e31c86128c67 0x22a31cc8590531 0x14041408b86f2) (w 0x19e60c4888a8107 0x9f2340c1890965 0x1e22347c189100a 0x187a348c4f309de))))))) (q (q (q (q (q (q (w 0x9fc0c3826904ce 0xc541b64693850a 0x1eec34746958a0a 0x15bc26c468f901a) (w 0x9fa35ac1c10d57 0xe1c3f946bb9006 0x1b1625784b1040e 0x1b1e3d483010f21)) (q (w 0x1b263c884ed0f51 0xbd412782591161 0xbec20346d985f2 0x1b7601282868db7) (w 0x7f436fc89d04e2 0xbe417a88930466 0x18fc18642339016 0xa3c01081488dc3))) (q (q (w 0xf7c1ee88308dc7 0x43c43483f89007 0x216622f80bb100b 0x152414781810961) (w 0x1eec1fc83f3015e 0x85440348698fb2 0x15ea403c5990b2a 0x187a445c569083e)) (q (w 0x6920dac1af036a 0xa1c14480250432 0x22762cc85950aba 0x1b7e13886df0511) (w 0x93e12c824f03f9 0x840ed80410139 0x169a12cc1cb0302 0x28c09248e181de)))) (q (q (q (w 0x238e2ad84168147 0x22ca472c1b3119d 0xbdc127858d04e2 0x239e14a81d89167) (w 0x187a474c0ef1061 0x75c14b818b04d6 0x121c1f4844e91d7 0xfac056444f8b16)) (q (w 0x2b6067812b04e6 0x1bb2476c45306e9 0x17fc473424f849e 0x41c00185d091cf) (w 0x1bb40bd871c820f 0x23be07c85b08ba3 0x23c608780bd0162 0x23c402480450b61))) (q (q (w 0xb7414e48f381de 0xfca47ac57104de 0x114441048f788a6 0x1dd416e873e91f3) (w 0x1cac0bd86f891f7 0x23fe0c0828c91fb 0x1732480c0870015 0x62c18649038006)) (q (w 0xc8a482c4ad095e 0x10741cb828d0052 0x166420184070aba 0xf8c23880e50b2a) (w 0x11c40728402920f 0x1f8623687e09213 0x242e02a830106b9 0x1ee03d80630139))))) (q (q (q (q (w 0x25e043807d012d 0x1052470c0f911c1 0x1e442b8890d883a 0x23ba487c3e30eea) (w 0x23be08780ef016e 0xa9416a81f70c6d 0x244624e81b683ef 0x101c1cc80230645)) (q (w 0x100a1ccc0e50292 0x1ddc489c0e5083a 0x235a38fc3e30e3e 0x16c04386c300fa) (w 0x1ec459800b0f8a 0x22ce05686f907ae 0x75a46bc0f31061 0x24562ff8045005e))) (q (q (w 0x92428f86750c19 0x147a48bc2070702 0x75a48cc6050d52 0xc3410f891b8092) (w 0x1ac430986430492 0x12ac1c3851f0d66 0x241c39a44ab840e 0x247e3e282f6923b)) (q (w 0x246248ec91d0a4e 0x6040eb4921840e 0x9242d5860a9247 0x249e00c84b2924b) (w 0x12cc2a581cd052d 0x1eec36b8627095a 0x81c28f49298d9a 0xc342d886449257)))) (q (q (q (w 0x2424395492d8032 0x1e6c47783e3083a 0x2432477c51f0d66 0x64087490987c6) (w 0x62c02484b3121b 0x24be07780f90b4a 0x24c62d0860b0491 0x196c499c18110c9)) (q (w 0x1f4249ac7bb095e 0x88414b48d791ae 0xf7442983cc926f 0x240e48180c89273) (w 0x1e443d5856d1211 0x75c48884b09277 0x24f647a873e9223 0x133249fc7750f06))) (q (q (w 0x87c46749418062 0x3e42d24225844a 0x22ca4a1c2490c1a 0x1e4437c872b02ee) (w 0x2f408748b38f62 0x248c14649458092 0x15341fa80af021a 0x88410f829704c6)) (q (w 0x1f6407789451286 0x1b3431385db0bfe 0x248e49f85750dae 0x12bc4a3c69b0da5) (w 0x1cfa4a4c49d0aea 0xfd405d894b9166 0x12bc18087830a92 0x1b343ec87bb0b6a)))))) (q (q (q (q (q (w 0x8fc10382010aea 0x200a491c923129b 0x253e1fa83f9060e 0xdd418388690d99) (w 0x25144a780b10b62 0x176c07986cd0fb2 0xa3a4a8c5750dae 0x7344a449538302)) (q (w 0x14bc1b888cf1256 0x1b2c4128225090a 0xebc26449558aea 0x19cc4aa83a912af) (w 0x183430586750c7a 0x1b2c41282250492 0x12c231ec49d0aea 0x1f442d3818b0612))) (q (q (w 0x24a2339c4850cfa 0x152c339467d9256 0x87c077829701f2 0x19fc30882490442) (w 0x1eec36b8627090a 0x24ac49746118d9a 0x176c124860d0cea 0xd6c482467386e2)) (q (w 0x192c35983371256 0x74c0c585b10c8a 0x75c02a84aa8fa3 0x1f44255c4af0962) (w 0x3bc14b80f90a96 0x17fc3138221043e 0x194436687bb0dae 0xdc433985750daa)))) (q (q (q (w 0x1eec36b863d0c22 0x24b2308c5750d9a 0x124259810f06b6 0x3e407785a50316) (w 0x92430686751256 0x1acc33e463d8bb6 0x43c1ad85b1125a 0x19442ed81d30316)) (q (w 0x12ac36b80ef0daa 0x87c14b80f90a96 0xdbc1d4863d0442 0x17fc3dd86510c22) (w 0x1b5c36686d50c4e 0xc32255c93f0aea 0x1914087861180aa 0x243231ec5b11206))) (q (q (w 0x4f431e46738092 0x19f633983710886 0x121409e836f0c79 0x1a0c2ef867d0252) (w 0x3bc33985b10b4e 0x178c48a87bb0966 0x15d436b86cd0bb6 0x8141008203127e)) (q (w 0x248c25581f3040e 0x2842d8420584f2 0x12ae0e9818b021e 0x12cc0eb86730c21) (w 0x184c124821f0956 0x246432c83750c82 0x74c45d810e8c23 0x20ac3ba46138302))))) (q (q (q (q (w 0x12418489108cfb 0x183430585a50bda 0x24ec3cd43098492 0x8940eb80550c17) (w 0x184c0768309043e 0x1eec41280f30c22 0x1b3436585db0bfe 0x692184c5750dae)) (q (w 0x9bc4158287004a 0x72c18481ff0eea 0x11f4241895101ea 0x11e42488493040a) (w 0x2502102c59f0b36 0x1e404a4309805e 0x121404283710c23 0xdbc1d886108c27))) (q (q (w 0x1a0c2df85c30c26 0x251405d88f30b4e 0x13c07780f9021e 0x4c04280948763) (w 0x19ec33f85a50b5a 0xcdc1ad860a8b5b 0x1ab435c864b12aa 0x194423c85a70b62)) (q (w 0x1b5c2e485ad0daa 0x1aca2e1c2430aea 0x25428f80850b8e 0x62c00c80130966) (w 0x16b424283710b86 0x1b5c2e48243048e 0x16b62ba86cd0f76 0xd6c2e1c8e50c15)))) (q (q (q (w 0xec42d683a9075e 0x194408780f901de 0x1b542ed85c9104a 0x24fc2ba86d70d96) (w 0x90c123804f08f2 0xec636685748753 0x172404a838d0b6a 0x1b5c2ba438d860e)) (q (w 0x53407688d7071a 0x15d21c6c04f128a 0xe342d6c5d90daa 0x240c03a88d6871b) (w 0x53407680950026 0x176c2e480f3021e 0x9e41c685750dae 0x1b5a009c3a9009e))) (q (q (w 0x120c00940758bb6 0x124410283a908fa 0x4e2cd859f0926 0x24c20a6c93d0ee9) (w 0x8164a680bd0162 0x1ec41c6c9070e55 0x9221d4c1650f36 0x12bc10081cd126e)) (q (w 0x169c30786ad1256 0x15342a4830b060e 0x3e407783f507f2 0x189c0b483a90216) (w 0xdfc49584ae8753 0xfd41fc81d30a92 0x24cc0eb447d821e 0x814110821f052e)))))))) (q (q (q (q (q (q (q (w 0x15d436b85ff0c4e 0x1acc23e810d015e 0x3e43ec85db11e6 0x15d436b86cd0f76) (w 0x124e1bf830c840b 0x12cc2e3c3811255 0x16c435686450926 0x1240e985d98b4e)) (q (w 0x1b343dd861180aa 0x166c3d846138aea 0x88443282968cff 0x62c2d3860f0492) (w 0x1a0e0c08201039a 0x1be439f8177123d 0x250c432c1ff0fa3 0x87c48b84b30ce6))) (q (q (w 0x8fc3c1868303ae 0x3bc07c85ff0c4e 0x167c2cd86cd0f76 0x1b5c2ed810f015e) (w 0x3e410286130aea 0x1eec3ec83a901de 0x166c2ba86d70d9a 0x161c49a42058b3e)) (q (w 0x184e25486590c06 0x1eac27e833f1191 0x126e24d86838f22 0x184c0eb84af0356) (w 0x16d447283ef0f76 0x1acc35f892b0a5e 0x3e44a288f30b4e 0xfbe08780af01de)))) (q (q (q (w 0x1e42309c49d0959 0xaa422348bb91de 0x15242d383750c06 0x12b40c584ab0a8a) (w 0x1ec445d84b31252 0x3e407783ef125a 0xf2c1e283c9021e 0x81402782470486)) (q (w 0x209434683a90932 0x176c2ff87d90f76 0x1b5c36686cb0daa 0x166c2cf893f0aea) (w 0x3b42d386ac840b 0xea64a280f308fa 0xe9c1698127029d 0x9241e681f306e6))) (q (q (w 0x245c2da837f0602 0xdcc1b8893885a7 0x884111814f024e 0x183c33082d303ea) (w 0x2ec2d386350bbe 0x3cc3dd83a90162 0x1842169c7d9128a 0xe9e079810f01da)) (q (w 0x17640db805503ad 0x17bc12482011292 0x245c2d385a50c1e 0xf160c589268753) (w 0xf1407980ed0751 0x246a1d4c917074e 0x1aa435985a10956 0x60441d87748793))))) (q (q (q (q (w 0xe9c057810d03ae 0x126416983a9043e 0x17fc2f287bb0d1a 0x1b5c36686d50bb6) (w 0xf32169c15d0aea 0xa7a1d3c37306e2 0x1b4c2ba43a984de 0x6ac0eb83ef8b46)) (q (w 0x15c442d81810752 0x3d4169804f0eea 0x167c2cd8013040a 0xe141c584b28027) (w 0xb4e03e81fc840b 0x2484259867311d1 0x111e2ed8915040a 0x1f1203cc13900f1))) (q (q (w 0x15742ca447d8a4e 0x208425644ab851a 0x24ac30486b28bb3 0x114c22b80c88c13) (w 0x2542df80788193 0x172407c89430b4e 0x1e62ed810f0142 0x4a2dfc3f11259)) (q (w 0x1c7c3bc4611892e 0x198642d87748c6b 0x240a339c38b0959 0x3241ba845b08c2) (w 0x3e42d880030b9a 0x1b5c2ed810f01de 0x12ac3d840c98aea 0x176c08780af0b9b)))) (q (q (q (w 0x6040e985750dae 0x2bc41541d388a2 0xa7238fc10f0da7 0x9bc2b8878311f6) (w 0x18d447e82f89077 0x114422984571177 0x116c23088ba9193 0x13c2d888c906ea)) (q (w 0x114438f80550092 0x1c7e41d80f301da 0x1e4437c83d70131 0x75c0208055009e) (w 0x1c7c1cf803907de 0x15c41d481ab047e 0x16b43ba883b0296 0x74c0e586610042))) (q (q (w 0xac431982ca8073 0x81c49586090d66 0xf1405b843f087a 0x81436780c9088e) (w 0xa5410f85db021e 0x1eec2ff81d70526 0x3262ba86d70d9a 0xeb404a886500f1)) (q (w 0x18f41e1835b0272 0x24ac25983f10b7e 0x8fc13c85a70d5a 0x3bc10289150b92) (w 0x87c2ed810f01ea 0x119203cc5ff03ae 0xf1405b892b0cee 0x3241b98079128a)))))) (q (q (q (q (q (w 0x19442ed8279021e 0x1eec3c182050daa 0x1e62ba86d70d9a 0x88416a81f31285) (w 0x24ac257854b052e 0x74400183c90c6e 0x3d403c8049009e 0x24543dd820501de)) (q (w 0x1b3431385db0bfe 0x74c01c85750dae 0xc22009c0130c22 0xf8c2034039893a) (w 0x2de49584b280f3 0x13f419f83d706cd 0x3263c887ab0df2 0xd6a009c59f0025))) (q (q (w 0xf8c489413980aa 0x74e050890283a3 0x1c5a158c0290015 0x746399873503a2) (w 0x4a16ac3cb06b9 0x149c0d240138b36 0x20ac01285990753 0x5c0eb43c990b6)) (q (w 0x2c405383f4887f 0x2c60148324814f 0x1e2009c0130f51 0x1240ed444785f6) (w 0xbc0e944658316 0x2a0e9c1d9021e 0x76a2dfc79901ce 0x6042fdc10f0bf6)))) (q (q (q (w 0x1846415885b015e 0x69410c85990f61 0x72c415885b004a 0x18de3ba859b08a2) (w 0x1074377817b0731 0x240231ec3e30806 0x39431e4661815a 0x98448e85988c7b)) (q (w 0x5cc31e86f10f32 0x2a33bc0f503a2 0x149c2c580d30106 0x165420c87e10806) (w 0xf5c13083e30b32 0x1b9c3918729083a 0x13c31a86770e42 0x9e40e9804100aa))) (q (q (w 0x121c39841d388ca 0xd041be80f50826 0x1f8420180d30016 0x19de1f1841d0832) (w 0x43c1ae80af088d 0x19dc3bb80550786 0x1de42d38659073e 0x1e42223c0f90f02)) (q (w 0x19de1f18403083a 0xf5c13081771199 0x16fe37b85bf0e7a 0x149c1eb82610105) (w 0x166437c800b0b16 0x100418885bf0b2a 0x34c1f18791083a 0x13c07a867701ce))))) (q (q (q (q (w 0x111c3cd804100aa 0x1b5436b85db0ca2 0xf0c19b43118aea 0x19dc17d835d06b2) (w 0x76405781b300f2 0x191c3cd8311021e 0x115c23080ef0b4a 0x11942cd81d3026e)) (q (w 0x176c2ff865101f2 0x18dc2ba86d70daa 0x4de2cf84510026 0x26c17b823b03f9) (w 0x9842c6852703a7 0x17442ca859907ae 0xc463b987670dda 0x27416d82d705a5))) (q (q (w 0x5ec1eb826105e2 0xf24394878f0dee 0x10402a804f0622 0xfbc0ed42d38396) (w 0x2bc14781810623 0x1144169810f0793 0x167c00987830b5a 0xfbe09b845f08ba)) (q (w 0x9cc0fe80890015 0x21c39e408984e2 0xa34067800b01ea 0x26c04e807d0112) (w 0xf5c130807b04b2 0x10439486f702f6 0x5cc09a407d809e 0x22612881fc810f)))) (q (q (q (w 0x1654293858d1296 0x1f402780f50b32 0x1b5c2ff80550f22 0x1804301409d8aea) (w 0xb2c28f84ad0a8a 0x6140d68293024a 0x76c0ec80f507e2 0x1ab404e88e7021e)) (q (w 0xc2d385e10c5e 0x3e44a280ef0f06 0x1b2c2ed85ff0f76 0xfbc2ba86d70d9a) (w 0x117422d845f08a6 0x4c13c859f026e 0x198404d409d88a2 0x1e141eb826100f6))) (q (q (w 0x240203dc63d0de2 0x1064201809b01a6 0x10741eb826107c6 0x1ec39086e70e46) (w 0x16c031800a80f7 0x18f405686f10f0a 0x100c069800a8137 0x1074031805b07c6)) (q (w 0x26c39086e70e46 0x272031c1d100f6 0x167c3c1407b892e 0x165440c800a8137) (w 0xf8c3c8841d0f62 0x166c33b80d301ce 0x6042e6409d8f36 0x2b608780af0622))))))) (q (q (q (q (q (q (w 0x27402a859b0b5a 0xe042da409d8026 0x9840e940cf86fe 0x1634293817b07ae) (w 0x16542cc872b0df2 0x104169879100fa 0x23940644125809e 0x120c1d78107026b)) (q (w 0xfe44a782fb014e 0x1f6441281250176 0x1b5c36686cb0bfe 0x13c0228041128a) (w 0x132406440a78aea 0x15241d283a105f6 0x2ec1fa894f07f2 0x209434681250932))) (q (q (w 0x1b2c36a85ff0fb2 0x1044a286d70d9a 0x29c2ba804f008a 0x4c2cd85ad015a) (w 0x29e04d809d00f6 0x15418083c91009 0x1ec009809d014e 0x18e0318634813b)) (q (w 0x1e6439483e30731 0x2b61c6879a814f 0x18c1a8859b014e 0x5740b5816502ae) (w 0x20c2031c09d02d2 0xf7c06783c30066 0xfcc485835907ba 0x17fc3ec865103b2)))) (q (q (q (w 0x15436b86cd0daa 0x5ac3c140a78602 0x33e13086f88193 0x5740b2859b1296) (w 0x15d2083c0c902d2 0x154188818b014e 0x4c04e8063020e 0x1f43c7406380f6)) (q (w 0x170a03ec14d015a 0x1b2c4128479075e 0x234c305409d8aea 0x83c108813c820f) (w 0x41c0e784b30a3e 0x12141b88443061a 0x18fc354809d0666 0x16942d086470cf6))) (q (q (w 0x1eec412807d01de 0x1b3436585ff0bc6 0x11e40a685750dae 0xbca04ec0450092) (w 0x23ec47a86e904c2 0xaa409441078eea 0x152c14b810d0276 0x1dc28f8905024b)) (q (w 0x13c02481d5030a 0x12c203bc37306de 0x1dc0d581cf0936 0x178c31383a511ca) (w 0x1b2c41286cd0f76 0x169c2ef86a90b7a 0x3bc2d0863f0926 0x15d436b85ff008a))))) (q (q (q (q (w 0x73c09240778092 0xe041c184b3095a 0x124c03b83cd074e 0x169c32f863f0bbe) (w 0x1f407785a50b42 0x178c3dd868d0932 0x1b3436a86270bfe 0x27408385750dae)) (q (w 0x1160248045009e 0x1cd4072817f1095 0x41c47a882b0122 0x158434140498eea) (w 0x6040d581b3051a 0x43c0ed81d9015e 0x1b5c2ed85ff00ef 0x26c02280490aea))) (q (q (w 0xdf2022c59b0212 0x119c487853f077a 0x1ec43cd83d708da 0x22e409f817f0f22) (w 0x6940fc82130432 0x216c41586df004a 0x52c04d80f50eea 0x166c0e58109008a)) (q (w 0x119c1a1837c808b 0x12620d879b0f56 0x112439f848906f9 0x158c2c9839b0092) (w 0x1ec414685570aba 0x76405781810366 0x176c2ff810f03b6 0x15449f85750dae)))) (q (q (q (w 0x1f607a87748093 0x11402a80490c22 0x1ec009859f0b36 0xddc047404580c6) (w 0xf5c23a80090132 0x1e4437c858b01d6 0x86445c8593027e 0x940d281f91126)) (q (w 0x216c41586df0042 0x10402a804f0f62 0x4243ba88f50c22 0xbec09a40218396) (w 0x2ec29f83f90a5a 0x1f444a583d70a4e 0x10402780cf0df2 0x176c03b87910f62))) (q (q (w 0x1b343ec86d70bfe 0x3d42ba86cb104a 0x1b5c2ed8945014e 0x26c2cd80210aea) (w 0x1ec009804507da 0x116064802180c6 0x1cfc06780a71165 0x17fc23287b1015a)) (q (w 0x4c2cd85750dae 0x5a40ae816500f6 0x4e3d480450042 0x8617b847d0a85) (w 0x4e00984ef0f51 0x11612082450c0d 0x12629981c509a9 0xbca031c2db05e5)))))) (q (q (q (q (q (w 0x4c3d1407785ba 0x106c2af84d28027 0x23e2b8841480f7 0x266239846b06f9) (w 0x75a009c0130f5d 0x12740d984b110c2 0x168c43e81d6813b 0x2bc0c0810f0bae)) (q (w 0x29e137882b10b6 0x21ba056c1b303ad 0x5dc01040eb84c2 0x1332010c26107ae) (w 0x127427288e50756 0x8e40fe41078366 0x15642c684d909a6 0x4962cc85950a4e))) (q (q (w 0x15b41f1841d082d 0xf4c1be4129867e 0x1543c84135879e 0x10141ca8322826f) (w 0x16342c9413b8806 0x12c4452810e829b 0x1e6a0e2c181015e 0x149c2c941d19116)) (q (w 0x13c405341d383fa 0x1052053c7a90ad2 0x8462b483e3083e 0x4dc3c880a70ee9) (w 0x11b440740a78026 0x4c108879a84b3 0x18a41ee88f68553 0x242c02283c3078e)))) (q (q (q (w 0x1f642d1864f03b2 0xc0427885d30bae 0xcdc1e1890a808b 0x17f4473809d0ca6) (w 0x192c30182eb030a 0x3e44a288f111c2 0xb3c18084f1008a 0x171c485404585a2)) (q (w 0x18943dd864f095a 0x180c13582970c46 0x2740c588e10d5a 0xb3e18084f1093a) (w 0x9ac168c5a90be9 0x614167860303b2 0x13c404e818b11c2 0x48417642cf8602))) (q (q (w 0x7d412082c903b2 0x614470862d059e 0xc04278809d0316 0x223c298807a8243) (w 0x13ec408857706fa 0x1cac39f87ab089e 0x4242ce81210f62 0x21641f6856904f2)) (q (w 0x1ee02280f50602 0xd0c0c2c58b06f9 0x49640881250b2a 0xdf4298834309b5) (w 0x13ec408812508d6 0x16743d8872b0f56 0x6ac0d988590ad2 0x1ea43c8830100f6))))) (q (q (q (q (w 0x4dc15487830026 0x107c201407b814e 0x744009412587c6 0x114c33388548553) (w 0x1acc1ba83371256 0xb2627883010c96 0x17fc0ec824511d5 0xf0c48586530c4e)) (q (w 0x1a2c24c424589e2 0x193c22d83c7059f 0xcdc2fe88550592 0x2172164c64b0602) (w 0xf0c122890b0482 0x3e407784f10592 0x62c2d181d6848b 0x91447885b10bae))) (q (q (w 0x11409080ef01f2 0xc0427888590b3a 0x2de0e680b6808b 0x2dc0ed81810955) (w 0x1eec345849908a2 0x194c326864f0bfe 0x16741b783c31216 0x126205bc4f10602)) (q (w 0x23da090c45b078e 0x1a2c09083751006 0x2154326864f0fb2 0x192c35980b7066e) (w 0x43c4a288f1015e 0x1140d881b30602 0x2f440140b784f2 0x12541e1880507e6)))) (q (q (q (w 0x193c344835d0242 0x174c2eb85d50fb2 0x13c402281b1016e 0x9e43c887b10602) (w 0x1e0c3d4859d08f2 0x4dc053807b0552 0x1ee0e4829e808b 0x127442d81c51055)) (q (w 0x1dd43d486c70f56 0x29e02a84df0f36 0x29a044c25b0111 0x15a42bc84fb1116) (w 0x2de0b9872a814f 0x2dc090c0f50e7d 0x1e6c42c808905f2 0xc040e586df1116))) (q (q (w 0x1ea444580550f36 0x4c0228791014e 0x29e13082f8808b 0x5740ab88ab0dd2) (w 0x11602280c902d2 0x2de1b5832506d1 0xa22064c0d30809 0x143c2bb41378dba)) (q (w 0x1140e2c4230ad2 0x18ea009c7a30026 0xffc14640458a1e 0xaa62878432848b) (w 0x164c09b83a9050d 0xb52164c5510aae 0xe5c19142d380a2 0xe941d084c885ab))))))))) (q (q (q (q (q (q (q (q (w 0xbb635b852e85d7 0x15ea188c4d109a9 0x171219bc569084e 0x6ac14c435d8852) (w 0xdc6290859086d7 0x150a01ac0351179 0x14e42c943818a46 0x149c2cc438385f2)) (q (w 0xe6602f800a871b 0x10541cdc3b90699 0x1d1c273874e874b 0x168431f830e874f) (w 0xebe45087b28753 0x134a1e4c3010cd5 0x128425e43118622 0x13dc25084ba87df))) (q (q (w 0x111e1f184168887 0xbca227c82511a9 0x83448c44578a72 0x3c407d85b0841b) (w 0x2242232c37508c3 0x1002239c5210f86 0x108c2be448387c6 0xc0440b44858a12)) (q (w 0x124e24e84e30913 0xfe224dc8a707ed 0x11041fa44ab8602 0x99413f443b8876) (w 0x100401384028883 0x1346219857a8967 0xa3c14482730561 0x135626f85788563)))) (q (q (q (w 0x15d226cc61d04fd 0xcec26944f78d96 0x16a60cc828e8afb 0x12c22d6c0c304fd) (w 0x4c22dac575128e 0x105a2dec17902ea 0x8640d045bf8ada 0x171e12f882e8b87)) (q (w 0x1f7a2e6c06f0239 0xc5420245d18ada 0x17d62db869e8bab 0x105a2fec5550809) (w 0x122a305c4150772 0x1054308c4170772 0x100c1ca84048c4b 0x18be216857a8c5b))) (q (q (w 0x18d6352865110a9 0x15da31bc3450825 0x1494191463b8ad2 0x1740f6463d8a42) (w 0xf8c20e87e08c7f 0x197e06c88088ca7 0xdb2330c3e30842 0x13cc2ba4667879e)) (q (w 0x15442ad84148cd7 0x19ee12f85428cef 0x1a0e06f83150811 0x100a344c4ef0ae9) (w 0x14840a6468b87ce 0x1a961f385d4829b 0x1642356c8230ae9 0xe3c1c984010ab6))))) (q (q (q (q (w 0x15b419f84da8d9f 0x1ba6288857e8dbb 0x15e2377c3eb0ba1 0x14442bc46f18a1e) (w 0x1c7e219857e8e2f 0x1c862a183b70a79 0xf3c282831506c5 0x10ac34143398672)) (q (w 0x120e18a84828d07 0x12ea391c55f0975 0x170e2af84bf0b86 0x2242352c0cd0d49) (w 0x15c415147318ad6 0x1cf6115852e8e6b 0x1f522cbc5970959 0x70414f4779885e))) (q (q (w 0x1e161bc848a8f03 0x18ba3e1c5711105 0x37c41547df8ad6 0x203e28185768fc3) (w 0x20660cc80cb0515 0x208e0cc8271050d 0x7b23f1c24b0fc5 0xa6a0dec1bd049a)) (q (w 0xffc192429b8ade 0x73c1ac4325804e 0x16c21ffc8d5065a 0x4ca41dc0b5018a) (w 0x10c2099c1530566 0x1b608b811b00da 0xcd20a9c5590b25 0x15ac38b42b38742)))) (q (q (q (w 0x216603a810e90ab 0xfd242ec42b0831 0x13c08746ad8d5a 0x13de3de84f6809f) (w 0xbd23dec551116d 0xe5c190486182ea 0x1f0622e87c090cb 0x43a437c175123d)) (q (w 0x10b42bf416182c2 0x45c03784309107 0xfec221488f8236 0x22862ad84068887) (w 0x16522fec5fd0c5d 0x18741fa48a588e2 0x150c1db85369167 0xa419048b98a7a))) (q (q (w 0x22f60bc82f69177 0x120a192c3950649 0x10ac3524483883a 0x1bbe21286ee8d4b) (w 0x233a464c4e111a5 0x138401c48cd89c2 0xc462b383108073 0x1fda367c3910d9d)) (q (w 0x13fc0de47f78ae2 0xce620e8338837b 0x2522045c4670115 0x139404e48d389c2) (w 0x135c2a984da813b 0x136e139881889af 0x216a40cc4e511c9 0x23b41f948d78326)))))) (q (q (q (q (q (w 0xf0c02388031076 0x3141ab8359078e 0x114c22d83748787 0x210e24e8842878f) (w 0x1a021d3c8b5074d 0x1f643dd885311f2 0x239627685750d9a 0x187a35dc6bb0ae9)) (q (w 0x88415280a10612 0x21040ea828104fa 0x99431385ff0b6e 0x80c13e42a58366) (w 0x17fc2db82a503aa 0x752152c1b304ca 0x1394112822d05a2 0x16ba168c8190366))) (q (q (w 0x12c400c83090142 0x17dc40687bb0502 0x13940c4849d04ca 0xa9400782808613) (w 0x153a152c2650b6e 0x16bc186858307be 0x441aa83871256 0x1a7c25884af0d8a)) (q (w 0x75c0ea802d054a 0x16ac32186a90612 0x139426681070c0e 0x994168849d0366) (w 0xf842a743df8312 0x200c2a743e18b0e 0x24643208585061a 0x1b82186c3870cb2)))) (q (q (q (w 0xf842a785a107ba 0x81c1ef830d0b0e 0x12c42578355070e 0x75408382a50d3e) (w 0x139426681d7005a 0x1c52016c49d0366 0x155c395876311be 0xf7e0c78280861b)) (q (w 0xf861bb837b08e9 0x193c34d83ff0961 0x214c3328669104a 0x16621ffc49d07b6) (w 0x173c2bd454f872e 0x1d922c1c42d01be 0xe5445d458581fa 0x11cc25d84bd0b57))) (q (q (w 0x17d425844738a42 0x12dc19145f58502 0xcb4264461f8052 0x1f9c11944c9893a) (w 0xf2c43488328c83 0xd0436487910d8e 0xcdc20987af064e 0x13bc3aa43418f52)) (q (w 0xe4446381fc8d8b 0xa1c23a82f3033a 0x5342ae858b0112 0x1b863f688b70a42) (w 0x11e424083410f45 0x1b1c32087db0226 0x37c3f8800b0dc2 0x9e405780cb01b6))))) (q (q (q (q (w 0x167c3c1859b0f62 0x146446987a88683 0x6042ae8593116e 0xd441a0828f0512) (w 0x1f21a0c59b0f62 0xd0438a817f1096 0x2440a5859f0f06 0x13fc37c87ab0796)) (q (w 0x55c31f817d02f2 0x1f407a871480fb 0xbcc17c87c50e7e 0x64c0fe81bb0fc6) (w 0x9cc0cb800b04e2 0x20c203ec26f0eea 0x24620780f10662 0x31e2d085cb018d))) (q (q (w 0x1eda100c2010321 0x11dc203434181be 0x1cfc24087a28b97 0xdec19185ca8c7f) (w 0x2c01f834906ee 0x1f603e87908693 0x1cec3b881010f41 0xd242ca845100fa)) (q (w 0x5e408a823b037a 0x21bc3f382f3046a 0x9c40c9825f03fa 0xa3c2ae856304e6) (w 0x37c2d482891056 0x10b4210842b0682 0x6f606f828e80fb 0x1f406f81dd0239)))) (q (q (q (w 0x17441641dd837a 0x18b4202800b0646 0x37c144856304e6 0x6f40cc807d0682) (w 0x40c063407d83ba 0x19e20dec0fd01fe 0x1b342db81dd8f76 0x2fc1a0c5750dae)) (q (w 0x172e01e84128693 0xcd2320c0370825 0x112424546e18c96 0x16ee2d085ba8f6f) (w 0x12223edc84d0ee9 0x159c3d54489893a 0x20b60bd82f69007 0x153a047c3eb011d))) (q (q (w 0x162c23a43eb872a 0xa022a7c5930b32 0x15742c848338312 0x172c32086c290df) (w 0xcbc41d86548b97 0x169408246c3865a 0x22ee05080c6820b 0x231e23f847b0cb1)) (q (w 0xa6414e81b91089 0xb042d648df8ad6 0x239e17e88308b5b 0x16e23c0c56f0f01) (w 0x1b5c36685b70fb2 0x13760e384dc8b73 0x12ea1a5c0370695 0x6240ed436186c2))))))) (q (q (q (q (q (q (w 0x1964324833491d3 0x1a2444286d6866b 0x22160d988408c93 0x762242c5690909) (w 0x16c437048eb8366 0x23b601383208dc3 0x472477c05311d1 0x83c25748f1819a)) (q (w 0xc0442142098412 0x23d60c381da91e7 0x15a1d7c32d075d 0x155c14340578b76) (w 0x23de01e84168b77 0xebe3378825075d 0xffa01ec03d0699 0x36408d434d89d6))) (q (q (w 0x23f60c4827c81b3 0x12c2480c30107ed 0x169a481c18b0616 0xec20d8c6030362) (w 0x38c43c4905901a 0x89c11684ca90f3 0x241e06e811c8997 0x9f642081cd04f9)) (q (w 0x75a2e6c4250b99 0xa960c4849d054a 0x1f5a06cc17901b1 0x158c20d47d78602) (w 0x243606285a69217 0xf6c20780311175 0x22ee2ba86cb0cde 0x62e007818b03b5)))) (q (q (q (w 0xfca156c2ad0c55 0x14ba315c3070ce6 0x73446788c90756 0x1acc35f892b11a6) (w 0xcc44ab41cd844a 0xf6c2d386590122 0xfca048c8250cde 0x114c1fa4225860e)) (q (w 0xf6c2ba86cd0fb2 0x151c156826c8757 0x151e057867c855b 0x240c31580910756) (w 0x1f6436583db093a 0x3c42ba86cd0f76 0x23443ba43ab81f6 0x167c3c188fb0f56))) (q (q (w 0x6da1d5c3ab01ee 0x19ce0eb81db043e 0xfd423f8461078d 0x15d436687d907b6) (w 0xeae07e83aa91a3 0x24422c85950ea5 0xfd41fb84510616 0x154407d80f107b6)) (q (w 0xa842b7874f093a 0x1d0c07b872d05ba 0x1d3c24e862b0da6 0x1cb416e82a10ade) (w 0x167c3a283db01ee 0x1b2c36687bb0fb2 0x3f41d587430aea 0x6440f9826c8123))))) (q (q (q (q (w 0x17ac21e86730d5e 0x15419484650bde 0xea42d285af0caa 0x3ec07880fd08c2) (w 0x9b61c2866f081e 0x6da1d5c37f0931 0x8040c881d903e2 0x8fc17c44598ce6)) (q (w 0x25140ed815708cb 0xea42b7c0110036 0x1b5c2ff85db065a 0x19bc20780fb01e2) (w 0xfd41fb83850d96 0x15d436687d907b6 0x18ac2b7826c8c57 0x1b5c2ff85db04f2))) (q (q (w 0xf6c1fa83f70d96 0x9b62ba86cd0fb2 0x1f14049824f05ed 0x7fc0f88271010a) (w 0x8040c8820b051a 0x1b5c2e482790302 0x216415872f02e6 0x5cc042846503b5)) (q (w 0x1704415872f0e3a 0x16bc2f584590662 0x1b5c2ff85a50bde 0x19bc1ed840f04f2) (w 0x42c08685750d96 0x9b405780bb017a 0x3c407d80f70136 0xdd2042c09101fa)))) (q (q (q (w 0x11841d481390746 0x2512049c40d01e2 0x3ec1c28093091e 0x1b5432883f70876) (w 0xfd436b85db0122 0x15d436687d907b6 0x3f42a34085810a 0x16243574085810a)) (q (w 0x17bc2f584588123 0x75a049c5a50b5e 0x17ac0d988eb0402 0x762086c5af0dc2) (w 0x1d5209cc1d70402 0xd541d44085810a 0x4408741f18022 0x1b5c2ed88d1091e))) (q (q (w 0x1f641ed83f707ea 0x147a100c5750d9a 0x83e142820b841e 0x99c104859f058d) (w 0x129c43182850c62 0xc2c1a481890b5e 0x3c43dd86d70b6e 0x11741fb884701f6)) (q (w 0x1f641ed80bf07ea 0x43a127c5750d9a 0x116c12781f1092e 0x1d8c05f83f507ee) (w 0xf6c20780f101f6 0x1b343ec86d70bb6 0x93e2ba86cb0cde 0x802136c0850ec5)))))) (q (q (q (q (q (w 0x214127826d017e 0x1b8a127c755010b 0x17c422c426d81ae 0xd2630286590bd2) (w 0x4e21d1c0d71055 0x116221dc6af0526 0x127c32a85e90be6 0x1abc21e834888b3)) (q (w 0x29604980a508b2 0x19542f5843d0875 0x6cc41a83a88693 0x20c221dc1f1065a) (w 0xd2222cc3030652 0xc0c22c85b10b5e 0x3fc21d81f107b6 0x1fca1a4c3850062))) (q (q (w 0x1dd20d7c331035e 0x1aba198c72b0746 0xd2405243a3854e 0x1ecc181832906aa) (w 0xc41c2866f07b6 0x1cac0bc826c814b 0x129438a876304db 0x26c22f8451049e)) (q (w 0x5e40be86e68693 0x8fc24b82f9012a 0x541d083ad03b6 0x7c41d483350036) (w 0x17fc19880ff0876 0xc41c286d70b92 0x15d4365866f081e 0x1d8c22f845307b6)))) (q (q (q (w 0x26c1a480a50e2a 0x103c36b85ff049e 0xf6c2ba86cb0cde 0x1b343ec83f507ee) (w 0x1c5200ac3db0aea 0xb6c0fe409584da 0x9b614e80a585ae 0x180a198c00f087d)) (q (w 0x80c14242438486 0xc0404942038306 0x83c33c40938032 0x212c3b6420f8312) (w 0xd2618088e4866b 0x180c0d785f10ce5 0x1ecc41c41af83ae 0x18a432b443b8f6a))) (q (q (w 0x24221fc329065a 0x246194843f0c52 0x16043d883710f51 0x82c34744658d5e) (w 0x90e12382428417 0x91e29085050985 0x24a247c0570ce5 0x53a049c32d06aa)) (q (w 0x53a113c2270452 0x89c0ea82230442 0x53a110c5e50bfe 0x15c116822f02b2) (w 0x1b840da81d9119e 0x169c30183730246 0xdd42f981b682b3 0xea20dac329065a))))) (q (q (q (q (w 0x88e1fa83f7070a 0x89e21e82a70cb9 0x8a606281870fd1 0x8be14b82ab0d5d) (w 0x6d413481f50121 0x6d617e83db08b2 0xc40da80ff08b1 0x22dc38641b585fa)) (q (w 0x160408d871306e7 0x9ec0ab843d8d5e 0xfd424c80af0d86 0x7640ed81b508a6) (w 0x1b5c2ff835506a6 0x1b343ec86d50d1a 0x15d4365866f081e 0x102c1a8843107b6))) (q (q (w 0xf1a0dac3ed0ae6 0x6d41f983f71076 0xca401886cd0fb2 0x15d4365866f081e) (w 0xe8c13f41b587b6 0x10fc22c82690122 0xf1c41d83f707b6 0xca41ed845308b6)) (q (w 0x19cc13d843c8123 0x2842d285ef015e 0x161c121432982ae 0x99408086af02da) (w 0x169c24c85e70652 0xd4c17e84590b4a 0x28406286c306aa 0x167c04883f507e6)))) (q (q (q (w 0x1b5c2db85ff036a 0x1f6442386d50d1a 0x1ecc20780310d9a 0xf6c2ba86cb0cde) (w 0x15cc20583510862 0x23d20b6c59b07da 0x195a0dac3a903e2 0xb1c15386af0876)) (q (w 0x191432181830c66 0x9a4187827f0502 0x6ba000c66f0002 0xa040eb8267043e) (w 0x6d40c382290406 0x167c00083a903e2 0x1b5c2db85ff07e2 0xc436687d9108e))) (q (q (w 0x15d4365866f081e 0x116c229816d07b6 0x75411081b68003 0x17fc133827b024e) (w 0xabc155814e824f 0x179409386af0cba 0x169c2ef8105092e 0x49e05085a50bde)) (q (w 0x195c093826508c9 0x16bc22887b5075a 0x19bc20780310142 0x9ec121848e824f) (w 0x16942f785a704ce 0x53c0af8248830f 0xabc15581f303ea 0x4140c386af0cba)))))))) (q (q (q (q (q (q (q (w 0x16bc32b85a70c1e 0xaac13e414f8142 0x994357865d044e 0xeb40938657029e) (w 0x16bc2cf83c70f6a 0xfdc05080c51076 0x17fc31384530002 0x211c36b85b70bca)) (q (w 0x103c01886cd0fb2 0xf6c2ba86cb0cde 0xcd43be400182da 0x1b437b4127916e) (w 0x49c20585730e26 0x131c13d86af0b02 0x57c02b81d903b6 0x17fc36583ed020a))) (q (q (w 0xc41ed85750dae 0x167c06280a1015e 0x91c3c8406d82ae 0x7540c087b10f52) (w 0x1b5c2ff806d0366 0x12641b786e105f6 0xc406283a906fe 0x5b4365866f081e)) (q (w 0x1f641f983f50142 0x1b5434683db0d9a 0x1b612780010aea 0x55c2cf82f90f05) (w 0xdfc24c806d047e 0xfcc05080c50752 0x1b54346800107ea 0x103c01886cd0fb2)))) (q (q (q (w 0xf6c2ba86cb0cde 0x62cd824f02da 0xbe445781790e51 0xf6c3b187830e2a) (w 0x76c11f86cd0fb2 0x15d436b85ff002e 0xfc412788bb001e 0x11742cf8001002a)) (q (w 0x56c1d5406d88be 0x28404981050752 0x1e0a049c0310032 0x2bc093c7631016) (w 0x167c1a9849902ae 0xfcc365866f081e 0x1a341ed86cd0fb2 0x5403685750daa))) (q (q (w 0x59c02b414f8002 0xdbc1bf810d0932 0x22ec049814f0752 0xfcc20780190062) (w 0x17fc3ec866f0d1a 0x1b3436586d50142 0x93c1ed85750dae 0x60368001002a)) (q (w 0x83a036c67d0ec5 0xc2c13485b10d66 0xa0422d845d0127 0x4360c483f507ee) (w 0x116c1f8820b0d01 0xc4086883b0d66 0x1f64365866f081e 0x1eec1ed86d70b6e))))) (q (q (q (q (w 0x212a0a7c5750d9a 0x57e395877502f2 0x61e3c1816d8e2a 0x20441be846b025d) (w 0x55c3d8872b0e7e 0x1b84159839f0932 0x61c1328101005a 0x211c36a868d104a)) (q (w 0x167c41d864b015e 0xc408680c5016a 0x16dc365866f081e 0x6243dd86d70bfe) (w 0x1f64127814f10a6 0x41ed85750d9a 0x167c165410d8b36 0x40414a80a30c02))) (q (q (w 0x17742f68633036e 0x24ac30486a90d66 0x1274103821f0062 0xf140eb854b0a8a) (w 0x3c00b818b1206 0x114c22d845f1176 0x43400a8001049e 0x1b343dd86d70bfe)) (q (w 0x15d4365866f081e 0x82409e400f87b6 0x1abc2c3815900e6 0x12740e682ad0246) (w 0xe841598375079a 0x2094082815b0932 0x16c4331864b0b5e 0x202c3b140178062)))) (q (q (q (w 0x12640ab812680e7 0x16c432580af0566 0xfcc185859f0062 0x103c00787d910a6) (w 0x1b3436a868d0cde 0x15d436580150142 0x28e1ed8001021a 0x604082c28f0ec5)) (q (w 0x28c0e681b30c92 0x17942ff80af002e 0x20943dd86d70bc6 0xc1c42986d50d1a) (w 0xfcc18585b11176 0x436687d9001e 0x1b2c337840f0062 0x28412783db0aea))) (q (q (w 0x62cd810d002a 0x1ec4007c7ed0f51 0x561ed83f508a2 0x5e17e832f08b1) (w 0xbe017802b03ad 0x54018c0c3030d 0x28e0a984c0802b 0xfdc14082050125)) (q (w 0xbc018818907ea 0x17fc2cf80150312 0x16dc36687d90f76 0xf6c12785750dae) (w 0x60c1618284802b 0x231c07f85a68063 0x1f641fa83f7070a 0x1b5c2db82290d9a)))))) (q (q (q (q (q (w 0x24e1ed85750206 0x2214267822d0a5d 0x22dc3d4410d8366 0x195435785810f62) (w 0x11fc206810d04ca 0x4049883b0d7e 0x1b2c36b88250c4e 0x541ed85750206)) (q (w 0x231c1e382248127 0x2d441d85a708fe 0x40c04981890fd2 0x41ed80150452) (w 0x1b343ec86d70b6e 0x6cc26740158aea 0x562cd80148127 0x1b343ec848d07e9))) (q (q (w 0x43600083db0aea 0x2182091c5590975 0x1c0c397876511f6 0x2bc3b1859f1056) (w 0x4127810d0902 0x13d425d410d802a 0x6c00881d6824f 0x1692008c0ff0b62)) (q (w 0x1284093412f8206 0xa4c47f81d4824f 0x9ac117414f84c6 0x90c0a786ae82b3) (w 0x4e402b81590cba 0x17a42d385b10b1e 0x9240ed41398b42 0x64409e816700ae)))) (q (q (q (w 0x197422281f3054e 0x4e40d682930d5e 0xc2f085b10b1e 0xbf41c485a10bd2) (w 0x31c2d8865506ea 0x11fc24085e30c4e 0xfc4057800108f6 0x1b2c00c812f0c1a)) (q (w 0x4342ba86d70bfe 0xf6c0e58085002a 0x3fc0e5810d0206 0x72c08680150ec6) (w 0x152c11682968007 0x6cc04984cd0a5e 0x1afc000847f081a 0x1b2c41281030022))) (q (q (w 0x1b5c2ff81b30c4e 0xc0e5810d0aea 0x3e228800e8007 0x1f641ed800307e6) (w 0xfd2001c5750d9a 0x1f641ed8003001e 0x19fc2cf85750d9a 0x1f6405083f48007)) (q (w 0x3e1ed85750d9a 0x169c3b18953005d 0xc2c183800f118e 0xc0e580150002) (w 0xfd405786d70bfe 0xf6c2ba86cd0fb2 0x15d436687d907e6 0x2543c1400187b6))))) (q (q (q (q (w 0x21400a845f0ec6 0x72c0008451094a 0x1bfa000c59f0006 0x1502001c001049e) (w 0x2fc356400f8a5a 0xbc200ac7630e2a 0x5cc00cc7c50fc6 0xa24395819304e2)) (q (w 0x80405780bb051e 0x1c5400a840b0c7e 0x1d52001c00307b6 0xbe0ba80010fce) (w 0x1e0c001840b0c7e 0x15e24e84ae8007 0x216046813302a9 0x2363ab80bf0e05))) (q (q (w 0x2563e3873d1191 0x12c2001c59f0005 0x30c38040a1893a 0xa063c71b0df6) (w 0x95c0fe4003891a 0xb840fe410d849a 0x89c357412f85c6 0x9fc1ef85b10952)) (q (w 0x88a099c3f70502 0xfd414081330036 0x9dc3c0401b87ee 0xbcc03188b08273) (w 0x53e46b825f027b 0x1d5407e81558eea 0x78c1b441598002 0x5cc3c882f103c2)))) (q (q (q (w 0x5c17d832711b2 0xfdc207873f11f6 0x1f6433780f701e2 0x15d439586cd0d96) (w 0x1d8c229845f017e 0xfb421a8159002a 0x1dd42b983db0816 0x1d54001871501fa)) (q (w 0x1d5200ac7830002 0x5e3b1800102aa 0x1cfa078c45f0e55 0x5400b8101005e) (w 0x149405840178f06 0x150c0f783670a42 0xf2c3c8806f0a26 0x126412f83270782))) (q (q (w 0x1f643378687081e 0x1be422f88470cca 0x55c0bc817d0e56 0x166c3d883db07da) (w 0xbe00087550f06 0x1e0c00180171096 0x4cc04840b1802a 0x19bc1fa801b081e)) (q (w 0x1b3436585b70fb2 0x15d408180ff0dae 0x2bc058877504ca 0xfb42cd802f111e) (w 0xc2b983db0816 0x5c0008755002a 0x158427f86b48003 0x167c00040038f02))))))) (q (q (q (q (q (w 0x5609c800a8003 0x51400bc12d0031 0xe7412e80808033 0x1f1400c814305e2) (w 0x1f8c0f74017802e 0x660cc88230a1a 0x218417c82530f89 0x6ec02e81e48037)) (q (w 0x20618188e6805f 0xdc428385210245 0x2c61e785368123 0x20f2091c34b03d9) (w 0x200400b412d8a02 0x1041ac401781c2 0x4ce02e800a81c3 0x12f202cc059012d))) (q (q (w 0x7f204bc5210a0e 0x8c441188c110ce 0x20209cc1eb03de 0x14443ed408181fe) (w 0xd5c23d80808287 0x40c19687b30f6a 0x2054457408187b6 0x66409c41459152)) (q (w 0xd5c29686208273 0x1ba20acc32d0992 0x9c43241838866 0x155c14584bf097a) (w 0x8740fe40278aa6 0x16612a80588317 0xfca0c8c8a707e5 0x193c1ad41af8b2e)))) (q (q (q (w 0x6640138578836b 0x43d740278a16 0x6420dbc1430333 0xc0424e81590a32) (w 0x19a43278665104a 0x4ca0c8c3db10a6 0x136c283813900ca 0x4e606b81448267)) (q (w 0x1ec20e6c44908e9 0x117c0c841db8b3a 0x200c18687910f52 0x9c08485110af2) (w 0x1c520c8c3ed0ef2 0x6dc0c881e181fa 0x150a0c8c7630332 0x14ac3e241e386c2))) (q (q (w 0x12c20f5c59305ea 0x1eec32d83f704f6 0x43409141f18fb2 0xc13a87bf0776) (w 0x237a091c1c10f02 0x154c25f41f3825e 0x80644f800a83eb 0x994423861d0b59)) (q (w 0x19bc32780808407 0xfda040c6650cd2 0xf4c2a142058952 0x5662888158840f) (w 0x15e2104c84f0f61 0x664105c5111006 0x1c543bc8790841f 0x88607e87da843f))))) (q (q (w 0x1ac0f742238a22 0xf2c14186f90302 0xb1433680810b6e 0x171c39580c3108e) (w 0xf6c3ed87ab04ca 0xd44219825f0322 0x14442bf83ed0816 0x4b410f81990412)) (w 0x818332 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,127006882062505),(7,127557308907631),(8,8296238419832071502744963671965702),(9,1026920226614485017),(10,1040432130579021956),(11,58337349278956849164689556),(12,8449514115399096279176),(13,869287647553773721),(16,9335097446924454977681),(19,9187509989583680348329),(22,59488956659663841706005026728650768388),(23,6494042136800291659911),(24,11363433064927097757716),(26,9076843046387410083975),(28,1612355193965158407),(30,1035941177416278183),(34,136905708183753),(36,9076843046387410460847),(39,10330361346455935025169),(43,13134568226422474448932),(44,52292277418492987725455495),(49,106115154444463),(54,9932554292),(57,106113610711092),(58,3088665),(59,106115154444447),(60,990910129817288852),(61,74357424232830200660164742),(62,959372835650085017),(64,76168562198225685700059160),(65,4422080338314117699579800034803847),(66,549711271537550549223010877575),(67,65893578449967793822720146),(68,12953534641),(69,1139531116745236680),(70,6715425574331791884309),(71,999917878961954963),(72,1139536614571671721),(73,108202919607636518030991401),(74,906280312082334367367880622150),(75,1139536614974103716),(76,139103053660317),(77,1572985),(78,31133566403654604560826376),(80,13134550211474074664996),(81,1139540463466348708),(82,106115691372716),(83,12953321617),(86,89464348038150891455676424),(88,1076486768806142126),(91,574473094970082794893887996036),(99,810733705034899477),(100,7969952822025031950483),(103,12953460752),(106,7969898751339095335045),(108,972894630453682329),(112,12101681162681919782980),(117,106115624067217),(120,10469744725),(130,11007066164),(131,13208332683068297371689),(134,12483698857),(143,972883633055670408),(144,10603651097),(145,8560329699376321978537),(146,1121517267924459668),(147,129757876101316),(148,127008023158985),(151,105015642783903),(153,1139536611954204825),(154,14631444681),(155,12148162693),(156,5131897811474077516908810577002564),(157,68916741670855888258367620),(158,106115154444460),(161,16711491638),(162,626452369232444656779428249668),(166,16980418747),(167,106115154485417),(169,16980476131),(170,106115020169270),(172,487338852829515411319103394396088543289412),(175,106113140178972),(176,10330307299411780313096),(182,106106496188440),(193,9187442435589269692568),(194,139105066926284),(195,35187996196888),(197,12483657775),(200,761165517469425716),(204,136346421878869),(215,59157542458167219491669574446014414916),(216,143617668984422448746939432964),(218,15680200880999730036744),(219,761165517469425718),(222,3209981195394148900868),(226,16711868617),(230,1004424227167240348),(232,16711868500),(233,139104999653550),(237,2064449),(238,1032535084037082625523725967380),(240,10201260087),(241,71335183677961896585666736),(245,9335178527110910443679),(248,8458066893528130193255825274339381),(249,1121496924073304223),(250,1112516666678870180),(251,2361467001749538963486),(256,9076694401208206639236),(257,3136315823437887479837),(258,102762421355449467036540948),(259,1062977069167222960),(261,16711491686),(262,4575283472122610548773),(263,761165518476075093),(264,136904097587413),(267,136901949841589),(272,136904767627289),(273,136900539768857),(281,9335079428127093751968),(282,12953444519),(283,136904768676053),(290,8154420255614295228580),(291,1139536613296603300),(300,16980287693),(310,1107991623487602860),(332,12752183462),(333,1040435979809603750),(336,135252682399925),(338,71951727107388618047669606339116867622),(340,9187528006731908677784),(344,108314043252870),(356,1139546510713069736),(359,1909577925226266656),(360,886396201694677381888801579044),(361,12101532526851450413073),(362,1067478469435760772),(373,13208337187768711651407),(374,215511728767022),(388,1002839641639843438053548269609),(392,1121527164670107874),(402,125359158239381),(408,10920940888539839766533),(411,16711868569),(412,1031442526463713481),(416,36573991008492343938850836),(420,626434233611070915574023757865),(422,255046176864326375480163336233),(430,16711852233),(437,12752183335),(440,139105000005852),(441,1139548154879574040),(442,224306412503116),(448,1044961021591658672),(449,1139548160316154016),(454,16980345005),(460,905307647540011140),(461,1035950523265114246),(466,609136020532996765652469997702),(467,1035937876733272169),(471,124825428261900238379884582),(472,27918278760),(481,56498842708726142884876686931779723285),(483,224306613887054),(484,267426484283608800526548410404),(495,11363649242107861958661),(496,121510263644316),(501,16980222149),(503,1062977070912282788),(511,2109625644956638050465994297081897),(521,122060287959238),(524,7969952822025367494789),(544,1387141674270367764),(545,75264340174670879870623957),(547,1108004270019092678),(551,15237474531176885067814),(555,130307765838014),(560,224855966556164),(561,12544348966810663952413),(569,76473745614135025456545992),(574,1139541010806202527),(577,1031445275377049801),(578,136904567349449),(580,257522661737839327822798422036),(585,31133566480230643780583444),(589,267426484283635822124312592404),(597,12544240884268099248148),(601,990910679573217413),(612,108202919607636520111628361),(613,13208337187768711503919),(616,9187586551877662736536),(618,16712122473),(619,1071984270166769830),(620,1535760461839351828),(622,4990062091780815668180820811907206),(635,20871848040),(679,1139540462325563548),(702,74357719601440902302261449),(705,136903493329049),(706,864791189852258329),(720,213856219611140),(721,3481897),(722,216055242866692),(723,218254266122244),(724,125906229469332),(725,995412079304810661),(727,222652312633348),(729,13134568226422340083780),(730,4464580495730872451108),(731,3547445),(732,13909259409475521249300),(733,16577372324),(734,8043649699386536173714),(735,1040450275608510662),(737,70126147096801536703266948),(738,16711876809),(741,8191327264457542975623),(742,968384432145899668),(743,16577372308),(744,1040450275608510665),(746,8449581680390569533588),(748,107603732989052392986918980),(749,3547417),(762,257522057164172478927826354196),(764,8560320698775009566884),(765,257506036793989633953746812936),(766,9187451443338011680916),(767,3547433),(769,217707194990636),(771,222105241501740),(773,1108004270019068111),(776,74357166136060049157144734),(777,13134568226422474448964),(778,216060075294796),(780,2531609),(783,1049450876786745509),(786,9076779987745552089246),(787,3547447),(790,972894631594926228),(791,136905708183705),(794,108504818881517118028062745),(795,999917878962151559),(796,127006345191596),(797,136904768684247),(798,1139541011276013700),(799,14362591327),(800,999917878961578119),(807,3481929),(808,3514697),(809,1139528917520589001),(812,217709342736460),(815,9335025395928627650713),(816,1139528917520195737),(819,8560262141533687939208),(821,206716306792489),(823,3383639),(826,3219821),(827,138003609223383),(828,881506399244266231986032812052),(829,1062977069368484009),(831,2064505),(832,107598382910851808959569961),(833,8449599694788474871961),(836,206716307021865),(837,990910679572709523),(838,3514721),(840,1026930674324283433),(841,762589200042650530363560067078),(842,8449581680390435315848),(844,89464348029142593159110694),(845,3481957),(848,2941225),(850,1031441426146336915),(853,8560329705973257527462),(861,4464580473187864035348),(864,136904701681880),(866,92367097765989),(867,125357748035653),(868,125357748330601),(871,1139529467276435661),(872,1126004372998119578),(876,106115154313361),(877,990909030103941189),(878,8781695141207319584934),(879,125356876406952),(884,16711876777),(887,1040449724912705683),(888,16712122569),(907,16712122537),(911,9187523501482879549592),(912,129757943029936),(913,1062977070777917636),(920,16711983287),(922,968378385771675814),(944,1067452076055625780),(956,136902687924377),(962,122609372602526),(971,9150274193224595308596),(985,12618036868861838114889),(986,1540287703248683087),(987,122610379243678),(988,6383316631413488566420),(989,3416421),(990,16980566245),(992,1531292598621872148),(993,999917878962200759),(994,106115691282591),(996,16779149436),(997,136905037119612),(998,16712015944),(999,16711876680),(1000,869291496648720400),(1001,2287643992259098345492),(1002,136903694819497),(1003,107598235323379625314820132),(1004,3416405),(1005,16712007734),(1006,8707894651363880632489),(1007,136903493345433),(1008,117110270763161),(1009,106115355779241),(1010,8006697660043565269044),(1012,1387138925356941332),(1013,16712130646),(1014,16980418780),(1015,16980476083),(1016,84122639433780),(1017,3320765255823988736044),(1018,972887478728573000),(1019,968374537145360519),(1020,16711876791),(1021,14295670931),(1022,12953567401),(1023,968384434159108228),(1025,16712130662),(1026,27808430103891370167140360),(1027,139102986313902),(1028,9335025395928627650708),(1029,106115020095636),(1030,3416373),(1031,136905708314840),(1032,16980222109),(1033,25692699239112873404039188),(1035,257522057164249056065618214932),(1036,13208364209366676987945),(1037,104465886994601),(1038,3514709),(1039,1044941227764777096),(1040,16980344941),(1042,3383655),(1043,13171443699621292458022),(1044,16980590685),(1045,12282405012),(1046,869299193499590801),(1047,106114684526745),(1049,11363649242107862130708),(1051,1387141674270367780),(1054,16712007911),(1055,257517220870620737397615394824),(1056,1396149973036736550),(1057,107598235332395619655786537),(1058,100617327853740),(1059,1531270608053510173),(1060,130857454403665),(1061,12953510048),(1062,16712007863),(1063,1572989),(1064,106114684543133),(1066,16711606441),(1067,8412616116498780954676),(1068,1697874653382606856),(1069,12282405028),(1070,7859258841835083341957),(1071,1139538264443338916),(1073,11363577184513824161817),(1076,126037194884609667079249988),(1077,106115154313375),(1078,15975263202941212065817),(1079,139104060407987),(1080,819741999438938137),(1081,16020111946448387969286152),(1082,8560320698775009263749),(1083,89464237222577360865640456),(1084,8449599696438547423365),(1085,9224480046622218576019),(1086,135252212596775),(1087,136904768561305),(1088,12953313425),(1089,136904768659609),(1090,11437445230550093045801),(1091,972895731307806868),(1092,13134568226422339821604),(1093,16711868629),(1094,130857454641328),(1096,16712122597),(1097,139100369068205),(1098,2040039),(1099,972895730301067411),(1100,900799093062967305),(1101,12953428128),(1102,1139536064815734952),(1104,1130524467044843668),(1105,16711999704),(1106,139104999874717),(1109,12953321631),(1110,139102986346644),(1111,12544925480339727073348),(1113,1391662868097286164),(1114,1035937873579024425),(1115,16980590821),(1116,1062977070844739758),(1118,869299193499590809),(1119,7969952822025031950489),(1121,12101951378660031799304),(1122,968391031027835033),(1124,13208413748962578186278),(1125,99135754491495030840434705),(1126,13208413752811003355174),(1127,13208364209916567396390),(1129,544994935452770340),(1130,13208332683068834390054),(1133,1035927980457377879),(1134,9298185943824139460677),(1136,218256749305860),(1137,1130538760897487046),(1140,89464348029142593159110664),(1142,954875284611965077),(1143,732891939054826197901231071249),(1144,972894627769245832),(1145,881444743842984925567394422825),(1147,9076770979996205637767),(1148,16979435613),(1149,106115690315806),(1150,11363649245956354228265),(1152,12544240880419607224340),(1154,20737630312),(1155,972894627769155717),(1156,1108007568553976009),(1157,1108007568553853107),(1158,14647097629632178044934),(1170,2361444477154332344336),(1173,1639378441399271473),(1179,11437229051170506792998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba421985150fb5 0x204084812d81fa 0x1ec40cc840b07da 0x82629381fc8103) (w 0x5d400d421f8b32 0x20bc12588068037 0x5340868720844b 0x1ff2086c5070a42)) (q (w 0x149c09e422785ba 0x3dc39d413d84be 0x1dc2113c2270453 0x89e113822f81fa) (w 0x90e3b387790e05 0x1eec0f88581035d 0x30c39541af8fb2 0x1934070811683e3))) (q (q (w 0xf6c24e8301035e 0x43404c40e1865a 0x38404cc7a906e2 0x80c395816f015e) (w 0x1c5c2a881010e7e 0x83c38a87790f22 0x6440408199036e 0x14640ac410d87b6)) (q (w 0x6bc24d864d0d46 0x2641ed849d0602 0x1e4438b8551021a 0x80c38a872b0ef2) (w 0x6440db80810332 0x6dc07e820f07b6 0x127418081ae8103 0x436080873e8133)))) (q (q (q (w 0x45e0a187830036 0x60a0acc01b11b5 0x102c1f68351022e 0x5be0808732822f) (w 0x60e3bc87770036 0x45e0a181170e2a 0x1dd20d7c7c505e5 0xfb409641b78ff2)) (q (w 0x45e08b81090816 0xb2096c42f0b89 0x1ef44484203904a 0x6241808812841f) (w 0x102c1f682a88493 0x1222126c5790af6 0xf2c465424f8312 0x1a5c2ff820284a7))) (q (q (w 0x12740c484af0d3e 0x10bc3c8420384ca 0x14e42bf42558af6 0x1cac217882f0f96) (w 0x1ea212bc58f0f22 0x1eac070825d9122 0x2bc395817909f6 0x3862bc80c304ae)) (q (w 0x85417a87c50219 0x1dd441781790b26 0x3842a8856b0e56 0x146410140e18186) (w 0x62440b85930616 0x15fc28487a9093a 0x1d543c88775085e 0x9542a8856b1006))))) (q (q (q (q (w 0x93c12e421587b6 0xf6c3aa84fb0f56 0x45c0708579042a 0x1cfc0ba81ea84ab) (w 0x1dd412787a90202 0x15442b588030eaa 0x1c54070821504aa 0x3863c1811707b6)) (q (w 0x20ac0ba816f0ecd 0x15ec21787e51016 0x1f942e2416f8ae6 0x1bc438341eb8eb2) (w 0x154445b82c8842b 0x8563808215049f 0x1f9408988910465 0x5be2b9857b02de))) (q (q (w 0x7ae2b982c903d5 0x95621785090afd 0x5bc2a888b703d5 0x5be0708117042a) (w 0x1cda0a2c3010289 0x12d43f741eb8202 0x5143d4828f0512 0x5162bc83db0ec6)) (q (w 0xd443ad885707fd 0x8542528760842b 0x16543a0875d08a2 0x15442c785cf0b26) (w 0x13420a2c1450ace 0x1c0412783510816 0x22441198762842b 0x1d72127c57b0226)))) (q (q (q (w 0x1d6c42b874107fe 0x114445b83510592 0x93c2b385510b2a 0xfb40b78145042a) (w 0x3863c180e1022e 0x932027c169009d 0x205a08bc0e10212 0xc0412481458a96)) (q (w 0x5dc36c416f8312 0x92607e8742842b 0x1dd2018c0310d25 0x93e2b5824d81fa) (w 0x1ee2070c0e1022e 0x208433c41178256 0x95e29884d68257 0x165212ec4d501c1))) (q (q (w 0x5643a742678b16 0x15fc217878b09e2 0x15ac2b384df0e1e 0x1bfc217874682b3) (w 0x9ae16682f284d3 0x9ee2c9847d05e5 0x60c12f81010dfa 0x15fc13482430aa2)) (q (w 0x56427184e509be 0x56612e856b01c2 0x1c3c3d2825508e5 0x159c2a984df07da) (w 0x90e2a883728307 0x90c21784730f11 0x137c2bf855309d6 0x1d3421784728487)))))) (q (q (q (q (q (w 0x78a134c4df0dfe 0x10cc386852104be 0x15fc2a9840b07da 0x10bc23987a883c7) (w 0x15fc121826903c6 0x38426f83ed0306 0x93c0ac825d0aa6 0x1de43a2415984ba)) (q (w 0x1c1427184e50eee 0x13ac12a87768307 0x1de426f847283c7 0x60c3be81e30e8a) (w 0x154c07083ed0e0a 0x9740ac85670efe 0x15ac0ac858481c3 0x1502070c0e104ba))) (q (q (w 0x22cc1ef41598a62 0xfac1904183818a 0x12ec25e802903c7 0x128429084f50487) (w 0x9760ba886a849f 0x60a0ccc0e10331 0x316062830b028a 0x12fa0c1c0e10f5d)) (q (w 0x12620cfc319033e 0xf3c2a142698796 0x224189827d86fa 0x1a4213fc4bb0b16) (w 0x48a141c747049e 0x48e0e081ed00de 0x7b2149c2750535 0x156413f42958fc6)))) (q (q (q (w 0x9fe29088b7029a 0x9fc14bc6c50f51 0xa0e26f82830537 0x1cfc153c1010ee9) (w 0x97c00d81230553 0xfb414184df0816 0x60c0cc87150f56 0x137c14d87908507)) (q (w 0xe9c127874c8537 0x66c0f184ba8557 0x25e25080970a42 0x66e26f83ed0f52) (w 0x25e26f80970d91 0x5f41c883b707b1 0x1fb417c85430a7a 0x1c3c3d2825f0a42))) (q (q (w 0x13b415584df0336 0x66e1f6835109e6 0xa0a0f1c0a50c71 0x6660c181990336) (w 0x66e383827f0e19 0xa0e3a3827f0e99 0x1fb42a783910a85 0x97c41787a90a42)) (q (w 0xa0c00084df07da 0x138400084df0336 0x6640c1800109d2 0x60c27380008337) (w 0x8a20ccc1990336 0x23e433c419b82e6 0x20343ec87bb07ea 0x19b42ed804e8507))))) (q (q (q (q (w 0x1cec0bb88470dea 0xf6c0cd872701ee 0xb74114419b817e 0x66c17a80fd0ee2) (w 0x66407082268337 0x1dc11442278ea2 0x8a642d81a51126 0x69a156c0fd0331)) (q (w 0x66c3af42af804a 0x9fa0cdc0e10332 0x72c114827f8a0a 0x9bc09b80e10332) (w 0x66c07082ad0ee2 0x3843c680e1044e 0x66e27087aa81c3 0x3f417980f711f5))) (q (q (w 0x9fc3c8422784be 0x89c14d42298f52 0x3860cc80e10002 0x5ba0ccc6190509) (w 0x534044416f89e2 0x139c04b87aa844f 0x427684f30556 0xfb407083510306)) (q (w 0x38619d8256812f 0x56204bc0970f05 0x14942a14159879e 0x95e41e87ae8307) (w 0x1634188853303f9 0xdf2155c5270ab2 0x12410f42ad8a62 0x1262ca85590b1a)))) (q (q (q (w 0x95c27d84fd0f19 0x95e298857c843f 0x1262159c2310a79 0xf1c1ba83cd08f6) (w 0x13c3da84610cc6 0x19c4343830b060e 0x127414188170ba6 0x2fc0b5818909ca)) (q (w 0xf6c38a87a90f56 0x3141014283812e 0x164c2ca851908a2 0x139421785770aa2) (w 0x1eac14187750312 0x21341ed87910f52 0x3163b1821f0f9a 0x15a10fc7cd1099))) (q (q (w 0x8e4159405789ca 0xa0e287884c8473 0x1ebc10780c50f5d 0x5bc3d440c58eaa) (w 0x20741e1416f87b6 0x264196869d0c9a 0x1ea43d586c711e6 0xf2204cc35107b6)) (q (w 0xaac41484f10312 0xab418842ab8a32 0x1cac2ac858b1022 0xf6c3d482ab0b26) (w 0x262155c16f0186 0x5bc15587a909e2 0x137c27d80988557 0x3143b1816f0556))))))) (q (q (q (q (q (q (w 0x3161d9853a8133 0x148445b85590485 0x83c04c416f8a06 0xfba04cc7af0eaa) (w 0x11c0ec424389ea 0xaae21087c283b3 0x210a070c4fd01c1 0x10942e542b389ca)) (q (w 0xb2e21088f0858f 0x23ca12bc4fd04ad 0x2404242e189e2 0x80e2728202810b) (w 0x1322016c1890059 0x5c402c42f189c6 0x5c6180834c80b3 0x5a042c37b0109))) (q (q (w 0x73c227401782e6 0x2404249883f0cca 0xd441ed87a90d8e 0x22440e7c4eb065a) (w 0x15ac3d58755043e 0x10bc3e7421f912a 0xbf63c880fd0e2a 0xbf41a8816f039d)) (q (w 0xfb43d587550eea 0x164a0e7c895043e 0x1634104421f8432 0x150217ec5950b32) (w 0x73a181c3cf0a6a 0x1c520a1c0fd0286 0x50e3c88143025a 0x25c10584e30101)))) (q (q (q (w 0x73e0e781430103 0xd441f6816f0f51 0x1ea20a1c1cf0286 0x168c01640818102) (w 0x50c3d7402d904a 0x15442ae82a28287 0x56411881c6839f 0x1dd20e3c4fd01c2)) (q (w 0x9e405d80bd037a 0x173c37840bd8e2a 0x26414180bc837b 0x1ef42bb420b8286) (w 0x10cc3fc80bc8463 0x82c04c840b07da 0x82e09680bd8286 0x13ac0b8813901e1))) (q (q (w 0x5bc3d586c70f52 0x1e441ed83ed112a 0x2f410580990eaa 0x3f404640998f5e) (w 0x1c540a1809910aa 0x202046c0990ef2 0x2643c883ed02de 0x2bc0de408d811a)) (q (w 0x2f63c8808d0286 0x2341f680270101 0x1ebc05e83510132 0x9c2cf8096804f) (w 0x1d5427487aa804f 0x162c12b837c8103 0x66c3d4408d8aa2 0x13b4270878a812f))))) (q (q (q (q (w 0x1e2427387a48133 0x62443940998132 0x1eec09540bd80aa 0x20340ee412b901a) (w 0x1fb422184328273 0x20220a1c8a30a42 0x16620b8c0d107ce 0x94204419b88e2)) (q (w 0xbda0dec31d10ea 0x17e20eec2fd04a2 0xdf2105c4a109f2 0x175a12bc46708da) (w 0x4f42a141b5836a 0xb0c30342a384be 0x34400543078576 0xc3e18d837c861b))) (q (q (w 0x772188c0fd10e1 0x1b6a0eec2fd05be 0x97c0914319815e 0x3042d7412389fe) (w 0x23f2183c3070166 0x149c052431b84ca 0xa6218ec2f30a86 0xadc2de80090392)) (q (w 0x224177858d04ea 0x15a0e4c84b04a2 0x692177c5190f76 0x158c0e9885d03f2) (w 0xa3c14486df0aba 0x1752190c07d04fe 0x148418a85050e46 0x30606083de8653)))) (q (q (q (w 0xcbe23383e50801 0x9440e48467100d 0x174c40680308393 0x59405c8055021e) (w 0x11c40b981dc8063 0xecc04284dc84a3 0x14fc2a88559076a 0x1f1416f85270b26)) (q (w 0x14c412e817505ee 0x13842738228866b 0xc7428987908677 0xc7612f83c10796) (w 0x1e4428983cf0545 0x1a1414f81ab075e 0x15741be831d0932 0x1144233846d0aa2))) (q (q (w 0x1dd409e85990b26 0xbe40be86f90202 0x18fc0ad80f70e2a 0xcec12f873f0816) (w 0x4f41888714863b 0x1cac2388599044a 0x21f44664225863a 0xf2c29f82290a5a)) (q (w 0x15442ae84990782 0x149c2cc859308a2 0x5f417986f9014a 0x3dc38a884b0392) (w 0x1cfc205863f02b6 0x3dc0c341c98f56 0x1a3408087750392 0x15d436586d5104a)))))) (q (q (q (q (q (w 0xb9c3d582250102 0xab442442258e7e 0x1144233846d0932 0x1c5409182a68697) (w 0xa6a091c40b01ee 0x1524207429b89e6 0x62434084af06a6 0x13d428c87910f52)) (q (w 0xab41a5853f09fa 0x12641e0846d08ce 0x6ac07042a788a2 0xf2c3d487910d32) (w 0xa9c11f80cf044e 0x119c236849906fa 0x2bc09540e188a2 0x1fb42ad87a90806))) (q (q (w 0x56c395412b8b2a 0x4ac153c47101c2 0x17fc3dd866f0d1a 0x1b5c36686cb0daa) (w 0x48c3aa829b0aea 0x102c31f873f044a 0x3f447d82f2844b 0x52c00d825f0e2a)) (q (w 0x23ec07586f88037 0x52c05c80fd009e 0xbdc11f86988697 0x22141d782cd0452) (w 0x5d412e87750366 0x8a41a587148453 0x1b2c31385db0bfe 0x1eac04085750dae)))) (q (q (q (w 0x33c19a42298eaa 0xdf40b281670e2a 0x1a34233846d01c2 0x17fc3dd812b0cde) (w 0x1b5c36686cb0daa 0x1d54114829b0aea 0x894128872b0036 0x232411387a881c3)) (q (w 0x2214166840d05ee 0x5d412e87750366 0x176c412834b0e2a 0x15d436b86cb0c4e) (w 0x59e3aa87ab0102 0x71c3d488ef0f21 0x21411f80cf044e 0xdf40ba825d066a))) (q (q (w 0xd2c233846d0e2a 0x1b342ed85ff0256 0x59c14d85750dae 0x94439580e108f2) (w 0x1ebc112801b0eaa 0x26e04d87ae810b 0x7240c34085810a 0x1dd441282e70212)) (q (w 0x1c52070c73f0202 0x1a34070812b81ee 0x2042ba86cb0daa 0xc7439540e18e7e) (w 0x61e12f882f02cf 0xbf42ca83030309 0x144c0b384711022 0x38412f8187086e))))) (q (q (q (q (w 0x1afa070c7ab0816 0x11fc1ab852f0022 0x40c1d7822d0922 0xcb40d98093110a) (w 0x10ac12e87910eea 0xd2c3954011904a 0x1944008871504a2 0x1b5431385db0bfe)) (q (w 0x2042ba86d70d96 0x1eac070801b0eaa 0x18fc1534011810a 0x2063aa873f0816) (w 0x156c09c83190d01 0x1fb42ca85190f52 0x19bc34680810b32 0x1b2c36a85ff0f76))) (q (q (w 0x13cc33586d70d9a 0x4ac3aa842b0f22 0x48c39f8011010a 0x1ea2040c0110e7e) (w 0x33c113805311d2 0x11b41be8335047e 0x17fc12881dd08ce 0x1e44279866b0dae)) (q (w 0x24e3aa81750856 0x1cac2ba80750695 0x24c38a82510536 0x44040801b0eaa) (w 0x4604d87af010a 0x4043ba87e10255 0x6e00887630e7e 0x1d63b187f10641)))) (q (q (q (w 0x209446a879103c2 0x1d540d986890d96 0xa1a040c0270ffa 0x1d43c840858326) (w 0x9c07e8715075e 0x232420681b30676 0x6cc34486cb104a 0x74c2ae80850eaa)) (q (w 0x2043e282d905be 0x91426040758ec6 0xbcc3e2819d0103 0x22dc11385590aba) (w 0x1d43d485210fda 0x157404240758ec6 0x97c3fe827b0f8a 0x7840ba8232810b))) (q (q (w 0x11b41564093894a 0x1fb4113853d08ce 0x24c3d4852109ea 0x1d8c04280750f56) (w 0x224c11381a480eb 0x216c03b80e70127 0x21403a877500da 0x26c00d80110ec6)) (q (w 0x7e40fd82e480eb 0x5d406f880a819f 0x1dc09b809281c3 0x8bc042885b04de) (w 0x6c04d80e10e22 0x4600880750ebe 0x100200dc00705a9 0x1d62c884b305aa)))))))) (q (q (q (q (q (q (q (w 0x1ce2049c1010e59 0x115c2c940e18202 0x188a091c5510207 0x22140c4859305de) (w 0x1544070809303d6 0x1a3413486ec8127 0x15c17c869d02fa 0x56c2c985190a72)) (q (w 0x1c743a187670312 0x24c397876d0ede 0x102c31f8123059a 0x197c2bf87f91146) (w 0x15442aa807508a2 0x1d6216835d0c5e 0x1ef403a81750705 0x10b4317857f0aa2))) (q (q (w 0x16dc198883280eb 0x80c02b869f0bfe 0x6cc13284e50312 0x24e07b873e80af) (w 0x48e03a80e18e2a 0xf2c19681b5021d 0x1d1c3a784df00a2 0x11444a85790dd6)) (q (w 0x2e40b2856b042a 0x4ae38c87430dfe 0x15e414e855d0205 0x1c0c2b5810385ba) (w 0x3ac02786ec82b7 0x149c09c87c50ba6 0x1c7405c85930a32 0x3ae27285510ad6)))) (q (q (q (w 0x4ac07581030ee9 0x13c19681b481d7 0x22643c484df0796 0x85402285790de6) (w 0x1c943b680b90ad6 0x784095815b01d6 0x40e44a87aa81d7 0x1d4091825101d6)) (q (w 0x1d60088763041e 0x16dc44282e911f9 0x1a62075c2650c4e 0x1af433a83091256) (w 0xb441c3852f0d6e 0x1a9c1598819020e 0x9943c180eb0d3e 0x15c27281890366))) (q (q (w 0x1fe43ba858f01d7 0x8c2083c011085a 0x1eac08387a90a06 0x1d54008842d1146) (w 0x83c3d4410780ea 0x163c44a87ab01d6 0x3ae03a87550022 0x2e401882410bf5)) (q (w 0x3ec27281890582 0x1652018c05502d6 0x1a8443b40fb839e 0xb8c07d412391aa) (w 0xc4395847105fa 0x1e4402a81230356 0x11407087830e2a 0x22da018c0110ad6))))) (q (q (q (q (w 0x15dc1fd84bb0ab2 0x1ea43f685210a06 0x1dd42b587550062 0x1d4083801101d6) (w 0x3ee0cc810e8063 0x122095c2c10172 0x154095872b08e2 0x1e0c38a879102d6)) (q (w 0x13ec0a187a90312 0x15ac02280310f56 0x102c08380eb0eea 0x1d8c03a87550022) (w 0x1260f087748063 0x1d6374842d10aa 0xc2075c42d0dd1 0xc3a018c01100ea))) (q (q (w 0x1d61b880910b16 0x4ba048c5830e29 0x20ac15083fd071a 0x15ac01887f901c2) (w 0x24400880fd0eea 0x4600880310b06 0x2102018c3bd0a7d 0x41e166809189ee)) (q (w 0x51a097c1b311a9 0x6240954087810e 0x14dc29f412b82c6 0x9c008879a8273) (w 0x17fc0d982a48023 0x3e00788ce8287 0x10020acc4fd02b1 0xbb20adc3150856)))) (q (q (q (w 0xbc446a86150456 0x1d8c072801682c7 0x5e39f87830e56 0x396286831506cd) (w 0x22c36783b706f9 0x148412f867b0a7a 0x1eac273879082cf 0xa5416b8292830b)) (q (w 0x66606e85c2830f 0x6d61b6803706c5 0x1d8a0e3c7f10e29 0xb5c368415582aa) (w 0x17d42a688168393 0x73e0c484f10602 0x2220eec8590ae9 0x6c20f5c2f3056e))) (q (q (w 0x66420041b1835a 0x136423141998812 0x443c941fb8186 0x83e18086128407) (w 0x16ca10ac3bb0a7d 0x1eec2cc83f70a32 0x154447142258fb2 0x1dac01387688453)) (q (w 0x8b6089882a8457 0x2402117c2750111 0x90a118c1cf0a92 0xe6c20b42338a42) (w 0x10841f185710556 0xbac1958356847f 0x2d605a890c8483 0x8c2121c4e90ae9)))))) (q (q (q (q (q (w 0x22241ef4231817e 0x9160c7880d0f76 0x99430b802d0c35 0x152422885d8805b) (w 0x9ee20f840484d3 0x1012149c0dd0809 0x7ea14ac62d0c3e 0x11743d841fb858a)) (q (w 0x1eec3eb83f28537 0x160c3cd42a18fb2 0x7843d142a58ec6 0x24a153c79b083e) (w 0x1c54153877503e6 0x7ce3cd841f0f46 0x5ac0ae8165002d 0x64c0f986e8802f))) (q (q (w 0x5ae3d782a50ec6 0x76a049c0930f45 0x7ce3c181938022 0x1dd410b809305ba) (w 0x1c5420f87a301fa 0x84c10c88b88127 0x140c11b421783f2 0xade3d18013054f)) (q (w 0x1c5415b80fd036d 0xa940b580930eaa 0x24e3cd87af0ec6 0x1120b5c0fd0fd5) (w 0x1fe43ba80fd0fd6 0x1fe43d741b78e2a 0xa5428182ae854b 0x7843d183e30aee)))) (q (q (q (w 0x6dc152877502d6 0x5ae3d7871504f2 0x1e8a0dbc503042d 0x14f20f0c41f03e6) (w 0x8641098217055a 0x1e8c42880e083e7 0x3ea070c213083e 0x1cac05c8165058a)) (q (w 0x440d187b101c2 0x107c3d182790302 0x1c54214879100aa 0x1dd2070c1e10eaa) (w 0x1e8c07080fd0e62 0x1ebc0b58715083e 0x1cfc0ba82f881c3 0x3740d081010426))) (q (q (w 0x15543f58775052a 0x18bc3ef888304aa 0x9e40d3842d04f2 0x37401485fc81f7) (w 0x6da07dc42d01f6 0x6840d3842d0d82 0x4d41b6410184f2 0x5ae0c987a2826b)) (q (w 0x374014840507c6 0x3ec3c1842d0202 0x1eba06ec7af01c2 0x1e8a070c0dd01d6) (w 0x3ae38a888b0446 0x16400580d1022d 0x3ee1f1827a80b3 0x38406e80eb0f5d))))) (q (q (q (q (w 0x9b2049c79b0126 0x77c14f40dd908a 0x11b4233855d03e6 0xb6c09e82fd0b26) (w 0xb1417987b1014a 0xce41be40e184be 0x166c3d8832f08da 0x24c2418315083a)) (q (w 0x1f1439f40eb8f36 0x1544305837c8203 0x1ec445b808b08da 0x45e1f183fd0b36) (w 0x4f62cd87ed0f61 0x3ac049879b022e 0x68e48287e8822f 0x59c3d841b78eea))) (q (q (w 0x11e416741678b36 0x13cc46586410c9e 0xf2c0b3875500e2 0x5f408e87910df2) (w 0xbec14a811b02ae 0x1014014840308a2 0x45c04d83e30842 0x24c2b9879b01d6)) (q (w 0xed41de853a8237 0x101425c80eb052a 0x59e3cd83e3022e 0x12e4049859b0f91) (w 0x1e6c08b83e3080a 0xf8c0b384110aa2 0x166c04941678f36 0x59c1dd80c483c3)))) (q (q (q (w 0x7843d88467061e 0x101420182950972 0x1e6c075811707c6 0x2b602a80ac818b) (w 0x31404983fb0279 0x148433f40c58f36 0x22dc3d8413d8126 0x12ec2ac80930b36)) (q (w 0x19fa062c0c5027a 0x59409ec72b08e2 0x1e4049811b0e2a 0x45c3cd80c5096e) (w 0x7ce283875482cf 0x137c36b85ff015a 0x137c2ba80928427 0x2e40ee4223818a))) (q (q (w 0x11c43aa872b00aa 0x166c3d8806d0a0e 0x604111821309be 0x46c38a80eb0f22) (w 0x31425b80790126 0x1eac0b381170f36 0x1c52036c0c509ea 0x31620588c50026)) (q (w 0x1eac04e80410239 0x4ec17d87750ba2 0x1c5421088c50fc2 0x69c13c8013038e) (w 0x1ea41f1840b0302 0x3ae3cd806d0eaa 0x9400f84210239 0x940148886822f))))))) (q (q (q (q (q (q (w 0x2e40b281dc8237 0x166c3d884710e56 0x10743c8805500f2 0x1d8c08b87150236) (w 0x3ac0148025018a 0x24c03682970eaa 0x1540ee40c58f36 0x25c24e85b481d7)) (q (w 0xd1c00a41178f56 0x45e08b87a8802b 0xc8c1c784ff0cf5 0x26c17d81170252) (w 0x60408b812905aa 0x31401482fb0ae6 0x46e3cd809300da 0x25a0b3c49d0be9))) (q (q (w 0x482094c6c90252 0x1d8c0e38155010a 0x1dd42b880e08243 0x60409082850fd2) (w 0x15d436b85b7015e 0x24c03680c50252 0x11c4395809b0f36 0x7843d884050802)) (q (w 0x24c08d83e30ae6 0x5400140e18f36 0x1e2001c1e3032a 0xa0405780b9027a) (w 0x16dc131826f0ec6 0x147a00ac5750dae 0x1ac423c849908aa 0x16bc2d3841b0cb2)))) (q (q (q (w 0x27c19383530656 0x6ac00581ff099a 0x5414f87f704da 0x1b2c41283e30072) (w 0x15c42ba86d50d1a 0xc1417f88d3093a 0x1cfc02c81a8802b 0x57439582790df2)) (q (w 0x55c0b2801702d2 0x4a43d48181002a 0x9d440d81fc802b 0x540ca826d014a) (w 0xc3d581170ae2 0x1e4421087150302 0x3842b9809b083a 0x24c03680c50236))) (q (q (w 0x2e43f440038f36 0x944042872b0ec6 0x26c3d880f50e7e 0x16dc00187750b36) (w 0x108438a85750dae 0x4a42b9818101c2 0x1e6c049806d018a 0x1e8c008867e8007)) (q (w 0xe0498003002b 0x22200bc3e70191 0x6240b340398dbe 0x1b618b829280b3) (w 0x127415981b3104d 0xc14016407989ca 0x1e613288fd00f2 0x11da049c529040d))))) (q (q (q (q (w 0x60a04fc37706f6 0x1407440c587aa 0x12cc16a819a8193 0x29e0bd80a681c3) (w 0x127427586350999 0x46e2b4880e822f 0x1f52090c22f05e5 0xbec07d41298846)) (q (w 0x5cc45540fb815e 0x5561e98380827b 0x2a420a844b0ac9 0x59e293854e8153) (w 0x1e12033c0670731 0x984416417386ee 0x6561a385be8307 0x7862b88277053d))) (q (q (w 0x396030833d01c9 0x169a064c0090191 0x1c2a076c0ed01e6 0x1d2a079c709004e) (w 0x3220f1c749004e 0xf94202840108d2 0x58605c816083ff 0x148409385ab0465)) (q (w 0x5562828154824f 0x2b2046c5590119 0xc0415040ad89d6 0x16627280588427) (w 0x7520a1c4e50285 0x36c14741d5926e 0x8be29080a28447 0x1d2068c0d10d15)))) (q (q (q (w 0x19ec29e83b704ae 0x97c04c84df0a42 0x152c4364075874e 0x62411881cf0cda) (w 0x5144094099817e 0xb6185802c828b 0x1fa20e7c0fd0ee5 0x802118c837060e)) (q (w 0x36e13780db0196 0x17e20c3c1c1030d 0x9562af85c3003e 0xe612f82270071) (w 0x752130c7ed1139 0x6b60d686270bfe 0x1e620eac8a11149 0x3aa136c0110b36))) (q (q (w 0x4b43c8427582ca 0x8b6116884a84ef 0x1c5c44880130e8d 0x1c1c219840b0ad2) (w 0xa0601c82f884f7 0xbd43e2810d0f45 0x171421187751136 0x162142c84b0f22)) (q (w 0xb61328833005a 0x1e7401688950f3d 0x2fc013822b03c6 0xb614181c507da) (w 0x714016835d0405 0xb43de86f0805b 0x78e124874a805b 0xc4402781770dd9)))))) (q (q (q (q (q (w 0x3f43e0866d0bb6 0x1e8c142879b017e 0x7143c8802d0f62 0x7140f1402d8f22) (w 0x143c4268791005a 0xb63c8835d0f22 0x2c62a180b10a79 0x4a428782210f45)) (q (w 0x9dc38a8791005a 0x143c4268048805b 0x9ea024c2770f22 0x15cc3c387f51116) (w 0x4a40e287a28253 0x9dc01687630092 0x12619e8362805b 0x62094c0cb0b99))) (q (q (w 0x48414e417780de 0x22429481388243 0xddc16b80a505b6 0x14fc29185168273) (w 0x53c13041e38a82 0x101c00d80868407 0x51c2ad844d056a 0x24c27e81388037)) (q (w 0x16c005408787a6 0x5fc10083d706ca 0x153c3f087fb07fa 0xb240d28527010e) (w 0xbcc03b813f064a 0xe4101813704fe 0x53c42d882b0502 0x1e443b1826f0cfe)))) (q (q (q (w 0x1de002807a80b7 0x24243d14093834e 0xf5c29f8537077a 0x24c10d807700fe) (w 0x29404382db09fa 0x15742a882d70112 0x1fe1e7837c80ef 0x21c13f807704f9)) (q (w 0x164c2c582d70112 0x149c2cc84710022 0x56403d4077814a 0x86c0d3800506fa) (w 0x1dc2a7884b0282 0x164c2a8855d0b16 0x22404382db04fe 0x294293859905ae))) (q (q (w 0x1ee00887a280ef 0x1e4402d827900ed 0xd7c0a986aa80b7 0xa8c05881870382) (w 0x224293805b0a26 0xb6c16b8791014a 0x16c2b8812080b7 0x1144112405b80f6)) (q (w 0x1de08788050ba6 0x1d8a043c4710249 0x26438a40138026 0xb442740898f22) (w 0x7ec395409386a2 0x9c3e087b0821f 0x4e61a8802c8243 0x34e13980d30519))))) (q (q (q (q (w 0x4fe1f1841f0801 0x50612982130c99 0x3ca0a3c2890ec5 0x20ca079c42f0846) (w 0x21dc2fb880d0216 0x1d8a085c05504ca 0x13f436e4137826e 0x15241028862829f)) (q (w 0x1f6436b85b70a96 0x6620a9c0bf0d9a 0x1d8a0bfc42b062a 0x9cc3b140d781ae) (w 0x6661438762830f 0x1d8a0d2c28b0ec5 0x9e407440df81be 0x32e065876281d3))) (q (q (w 0x1d8a073c0e70ec5 0x9bc3b14197832e 0x7ee1388762834f 0x6820cec19d0ec5) (w 0x9e40d441a184f2 0x80641587628353 0x1d8a101c85b0ec5 0x23143b14205917e)) (q (w 0x88645787628427 0x1d8a112c8690ec5 0x1a0c3b1422b8832 0x9be2d487628493) (w 0x170a138c2b10ec5 0x173c3b1427384f2 0x1f603e876284f7 0x1d8a13ec5bb0ec5)))) (q (q (q (w 0x9e406340198032 0xa0e4568762818f 0x1d8a099c1330ec5 0x67c3b142858dbe) (w 0x2160428762833f 0x1d8a040c0810ec5 0x9e40ff4017802e 0x32613c80c883ff)) (q (w 0x1d8a12ac27904a9 0x36c3b142238446 0xa06140876281b7 0x1d8a069c0d30ec5) (w 0x9843b140398072 0x4a6094876284c3 0x1d8a0bbc1770ec5 0x9e40bf422d845a))) (q (q (w 0x586028816082ff 0x7660d881d90b5d 0x9e6224839106f9 0xe542ae88ed0349) (w 0x1fb445b827f045e 0xa2601387b0850f 0xa220d2c5570349 0x141425d428b8b36)) (q (w 0x462146c3130a46 0x68202fc05f084a 0x12ec20280250432 0x15dc2a9855503ea) (w 0x4662828134804b 0x28209ac1a50af5 0x8b43fc41a58d36 0x19c215869483eb))))))))) (q (q (q (q (q (q (q (q (w 0x14140bf42198d4a 0x1fe1c8807e82ff 0x5fe0bf83e50432 0xda41c983b306f9) (w 0x10ac18a850d0fba 0x1a9403383e50abe 0x922033c17f0432 0xf9410c806700fe)) (q (w 0x1fe1cc836c80cf 0x19c10287790049 0x1ebc18a85050856 0xdf4233867e804b) (w 0x1fc1e7815b0722 0x94352806d0a0a 0x9618a842b00ce 0xfb4033c0030bf1))) (q (q (w 0x1143d7407f8a0a 0x119c03f85530cfe 0xd8c1c883cf06fa 0x82a022c505062a) (w 0x4404f834f0006 0x1fe02283ed0816 0xc54329832f06f9 0x1e8c2cd87b10672)) (q (w 0x9542ea407f80fe 0x7618a8069003a 0x1fc28282370f5d 0x1fe04f834e80d3) (w 0x1fa04fc3ed0005 0xc5404f820b048e 0x11da022c069008a 0x1754194855f051a)))) (q (q (q (w 0xc5402280c903fe 0x6f40744045804a 0x1004204855f07ce 0x14140128315008a) (w 0x184333837c808b 0xf94139800b051a 0x100443c80d10abe 0x1860228505062a)) (q (w 0x9cc00583cf01c9 0x141418a83e706fa 0xdf41e7804880d3 0x1a418685d48093) (w 0x18423784690092 0x1a618a8505008a 0x11a4034801d0231 0x141418a804500c2))) (q (q (w 0x7400b800a803b 0xf4c0da4017862a 0x157c11540458092 0x11400b4049833e) (w 0x141400e8049062a 0x7633f87ae802f 0x15dc00b8315065e 0xfb403385050aa6)) (q (w 0x107400a40178a0a 0x10a43d74015802e 0x1e8200ac017002a 0x1f140a840178022) (w 0x182c245803b02ea 0x28a01dc415082e 0x1263e2852b033a 0x181a030c187028d))))) (q (q (q (q (w 0x8f4172406783b2 0x894134822080d3 0x1fe3dd87d90602 0xc0427181a50cd1) (w 0xb8c39a409f8956 0x138c10740a38386 0x3bc07c85a081a3 0x1e6c01387a281cb)) (q (w 0xce0198358804f 0x3e606f82710425 0x47401b827b088d 0x3e607c842101be) (w 0x18208cc1ef0ea9 0x1fc1d840618196 0x5cc0e685948197 0x51a0a8c4130452))) (q (q (w 0x97c3aa415b8ac2 0x36c089815082ff 0x1b9a06dc5710402 0xc04112825308be) (w 0x1e4436a86510d9a 0x61e3aa85750f52 0x35e06b817900e5 0x1a40f14187830e)) (q (w 0x5d406d81270722 0x534130854f05e6 0x35c01c85210502 0x1ec42b987a3030e) (w 0xa02034c3ed0b36 0x166c3d8806902fa 0x1e8c07c879a80d3 0x1ea446987aa81af)))) (q (q (q (w 0x6042ae85930a32 0x53c0058223026e 0x8d411d823d058e 0xa141f082e50f6e) (w 0xe413f826105e6 0x3e40bc80db00c2 0x22d201cc28102ea 0xe40348691049e)) (q (w 0x1ec407c875501ae 0x2da01cc7a30b36 0x207c00c81970ffe 0x4a4212806f0a26) (w 0x51c13d890a8033 0x11e419381510226 0x1934343849906ae 0x1b1c37c807f0796))) (q (q (w 0x1ea43cd87910d92 0x21412f882f0032 0x5f40ab807d0266 0x189200cc7b10502) (w 0x44c2a8855b0b16 0x62030c2830b2a 0x214140806108a2 0xe43d1859b0f62)) (q (w 0xc040a040198f5e 0xcdc00c403989e2 0x92c01740198f46 0xc3648000805f) (w 0x1a6001810480c3 0x1a41f684310239 0x1ec203ec0190816 0xd41d340b78022)))))) (q (q (q (q (q (w 0x1c4034800109be 0x56c13d801904de 0x1f400f807302fa 0x41400c8061020a) (w 0x7d4154401f8f5e 0x640398175003e 0x7c096801c803f 0x7600c80b70b1e)) (q (w 0x7e1a882770f5d 0x6400f84e90001 0x9b43cb40358eaa 0x6413b803500c3) (w 0xd61a8801d01be 0x9dc06f80610031 0x642030c351003a 0x64030801f012e))) (q (q (w 0x7e01a8177098a 0x18fa01ac7f10039 0x18600c840b02ea 0x120403088ab0e7d) (w 0x484332866f0f66 0xd41ed801d015e 0x200ec2770032 0xd426287af030a)) (q (w 0x600e8019003e 0x1d5200cc28b0031 0x643d7401d80ba 0x60008103006a) (w 0x83a00cc5110ea9 0x1ea427181630a36 0x9dc3d9873108f6 0x1dd4334869b104a)))) (q (q (q (w 0x19bc44a87ab0f6a 0x40af88470cca 0x4f4087401f87b6 0x7c13283db021a) (w 0x62401c401f8002 0xe619b87a2806b 0x20940a1401f803e 0x7c144803880bb)) (q (w 0x1ec419b807a803f 0x7e00f879a80c3 0x17fc0d6892500cd 0x3fc0268053057a) (w 0x4bc09180790d4e 0x6cc2718265065a 0x1ea402b851d0312 0x220c3ba87550a06))) (q (q (w 0xb9c13b87f90dd2 0x22543d580610002 0x7e01c801f085a 0x166c052838d0f61) (w 0x23dc30582990f6e 0x1ebc3ba85710556 0xc940224039803e 0x11617e851308ce)) (q (w 0x40fc81a9005d 0xe4005402f808a 0x1eba01cc11f0596 0x18f42c84045803e) (w 0x100402286770cfe 0x4c42a8803a809b 0xc8c1c6808b06e2 0x47c16581730cfe))))) (q (q (q (q (w 0x134200804501b2 0x6ac08381ea8077 0x1d42a88557007e 0x11dc3058345077e) (w 0x40ca81730f6e 0x36408f84490262 0xe4022803b0596 0x13412b867e8077)) (q (w 0xee022803b0c6e 0xbe012802f0239 0xbc3aa81890345 0x401280af0f52) (w 0x9404b867f023a 0x7c0ca803b0f5e 0xb2c00580258072 0x96c10d402f884a))) (q (q (w 0xee23881d48073 0x21402480130ea9 0x100423880e8807f 0x144c3aa4045880a) (w 0x13638b87548093 0x9e2029c42901e5 0x10ac0364057876a 0x19e0bd86d880c3)) (q (w 0x252034c0ab0151 0x6c0a4406d89c2 0x1c627f87548037 0x1d52035c06b0ea9) (w 0x1943aa406f80de 0x1ce0dc875480cb 0x1d5203ac1bb0ea9 0x77c3aa40798382)))) (q (q (q (w 0x2160df875480fb 0x1d5204ac1e70ea9 0x7b43aa40a983ca 0x2de0f487548157) (w 0x46206bc1cb0341 0xccc03640d98222 0x37e43e811681b7 0x2a079c5690099)) (q (w 0x1dda07cc06503c2 0x3fe016877b038a 0x2254387801f0efd 0x436173809a820f) (w 0x17dc023803303ad 0x7401240338c9a 0x11e0378118804b 0x111a087c065120d))) (q (q (w 0xf8c0124111874a 0xee401e4025800a 0xbf443780a2807b 0xc8c1ca83970916) (w 0x1410880450c16 0x140c1f185690012 0x2a002c08b0c76 0x26043817101c6)) (q (w 0x111a022c3e30221 0x1e407c4037806e 0x1e403880aa810f 0x38e1d982148147) (w 0x85a018c0310835 0x8fc2a7407d80fa 0xe7414f808500f2 0xe3429380390fde))))))) (q (q (q (q (q (q (w 0x15c40bf82f3014a 0x1e60bf882e8073 0x1a640eb80431249 0xaec11880b30362) (w 0x62441981ad0586 0x16dc06085ff0636 0x16e42ba404384ca 0x62427780c308be)) (q (w 0x2ce2db831a810b 0x34405082410419 0x17436540a1893a 0x2ec13a405d8dae) (w 0x5d406740bb89e6 0x11a060c2f905e6 0x2443e986c90302 0x25403281a8808f))) (q (q (w 0x11e02381ab0156 0x2563f6827f024d 0x7c404a826b008d 0x1dd4038807907da) (w 0x11e0bf80c10002 0x19417c80d90275 0x4641f1842100de 0x5fc001879b0466)) (q (w 0x7404340c180e2 0x5fc06080470146 0x225c01e808e808f 0x19408a80f90016) (w 0x1f401c401d803a 0x15c403c807301ba 0x157410f80a48073 0xe414f82990152)))) (q (q (q (w 0x212c2b88351003a 0x8ba00ec17f00b6 0x12ac1fc87a905f6 0x15d40c086cd0fb2) (w 0xe60c287910346 0x25c29082390161 0x2ac08c81810346 0x117c01c804900de)) (q (w 0x1cac0bf800103e2 0x184017403d80f2 0x2a017c3e300de 0x18621082cb021e) (w 0x3341e588c3110d 0x194035800b0df2 0x1b5432880610082 0xbc0c287910aea))) (q (q (w 0xf43cd8421004a 0x76023801d0eea 0x13bc34480430dad 0x6cc1358090804b) (w 0x8cc00a87ab030a 0x1cac01287a9044e 0x1dd4001879b0cc2 0x7c2017c7830002)) (q (w 0x221401c82cd117a 0x9fc3f687ab08a2 0x189c1f68227012a 0x1f5c1a4403d8002) (w 0x35400540438312 0x1e4421286ef00be 0x1eac05781790086 0x21402e88330e56))))) (q (q (q (q (w 0x16dc3dd803d0f52 0x9942ba86d70d9a 0x7401780010eea 0x167c33f878300f6) (w 0x1eac04a87a8807b 0xfb401e84e909de 0x19fc03d801d005e 0x8ba017c59f0f06)) (q (w 0x16e40c0854f07d6 0x148404a87ab0486 0x21422f80c30f52 0x22c308403d87da) (w 0x1e6c1f184210556 0x5b41a88179007a 0x16c12e85711096 0x400e802f0522))) (q (q (w 0x167c3c1807b0212 0x13cc075401d8cfe 0xb54011801a805f 0x66c238803b0a42) (w 0x2bc05c872b114a 0x1cac128873e8037 0x6a011c16502ba 0x234c1a087ab011a)) (q (w 0x14843d484ef0312 0x2294408819b0a32 0x1c5433f859f0f06 0x943d4403b803a) (w 0x1e4402d80150eea 0xec39580b9005e 0x7438a879b0046 0x562cf87830cfe)))) (q (q (q (w 0x1fb42ac855d0101 0x5400988b70a42 0x7438a867f0022 0x2a200ac79b0006) (w 0x74c03a83fd006e 0x15740fd800b0b2a 0x9f4082819901ce 0x182a012c17f01a6)) (q (w 0x7240c5402f87c6 0x3b409887750c06 0xb0c3e8814b01ea 0x77435d80510576) (w 0xbc20e87910d92 0x2e40bf8007001a 0x21ec00540078e56 0xf4407a80830eea))) (q (q (w 0x10402886f90fa2 0x10743c886c903ba 0xdf439580b902fe 0x98c2b080070c16) (w 0xdf438a83e30aae 0x1b240ac8096800f 0x58432380da8017 0x23843e885a50d72)) (q (w 0x1eac3ba80f501de 0x106a006c56d0ae2 0xab41a18541076a 0x342b284a300e2) (w 0x1b2c2ed8245104a 0x15d401586d70d9a 0xe7c003800b03ba 0x149c292846706fa)))))) (q (q (q (q (q (w 0x164c2ca87a90a32 0x8c1f18011116e 0x229439580b902fe 0x54012801d0e2a) (w 0x19fc03d80030f36 0x232003c59f0f06 0x217c36480970ca6 0x134a005c55909be)) (q (w 0x361be82ad0686 0x11b4446853305f9 0x58437c400d801a 0x204406287910e56) (w 0xf44007402b8ca6 0x14405b86f90356 0x1e4400d81dd0082 0x15d4365882502fe))) (q (q (w 0xc0c1048542801f 0xac1be800f079e 0x1eac2ba86d70bb6 0x8c42f87a9001a) (w 0x1c5400a802502fe 0x162c2ac8551003a 0x1e6c003800b0b1a 0x167c3c1807b0006)) (q (w 0x38c018400d8cfe 0x3b435c806c801f 0x149c30987d106aa 0xe7c1e8800f0a32) (w 0x14437c804b0aa2 0x3c12c837c801f 0x1b3436587bb104a 0x1e4400d857503ba)))) (q (q (q (w 0x1c402487a90f56 0x162c005800d03e6 0x540bf8025000e 0xc3cd83e30046) (w 0x19fc2cf878300f6 0x122a003c01d0e2a 0x15cc21c8415035e 0x5fc1bc837707da)) (q (w 0x81a005c5510ab6 0x14940bf800b0092 0x149400e807b0b26 0x167c3c1867f000e) (w 0x14fc03885368017 0x7e41c683910a86 0x167c3c1817f0016 0x2e33f852506ee))) (q (q (w 0x89c0aa80bb0f21 0x1cac005803d0026 0x442cf87831022 0x1c00e87150cfe) (w 0x2b403187748017 0x1e440c0819d03fa 0x4c13f8287029a 0x90c36b85ff07da)) (q (w 0xe447d400d8f56 0x1cac24b815d0306 0x1e0c3c880bb01d6 0x13c37c84e90b3e) (w 0x90c36b85db017e 0x220439f400f8f56 0xd4402d877501ea 0x2fc02786f9001e))))) (q (q (q (q (w 0x90c36b85db001a 0x442cf87830f56 0x16c0db400d8e2a 0x13bc04c8189017e) (w 0x167c3c187a90026 0x7438a867f0022 0x254006400f800e 0x167c3c1800f044e)) (q (w 0x1c1f6801d0cfe 0xdf42c58592801b 0x7cc29e8543076e 0x7da007c17f0a42) (w 0x2dc0d580910996 0x1be40b481dd0082 0x1e0c0bf873f0042 0x110402486cb104a))) (q (q (w 0x6042ba86d70b6e 0x68c0c680f50346 0x1e0c3c8805b0eea 0x28200ac0bf093a) (w 0x12ac06883dd0716 0x194400a89010602 0x1b543ec87bb104a 0x2fc2ba86cd0d96)) (q (w 0x4f40b387c4802b 0x16c3ba80f50e7e 0x25c00a82f30196 0x166c3d5800f0f52) (w 0xfb400e87150cfe 0x340bf800b000e 0x402007c59f0f06 0x1dd42c9852701ea)))) (q (q (q (w 0x1c543c8805b011a 0x149c0528774802b 0x1be4053854f01ea 0xfc326873f05a6) (w 0xc04276831f00fe 0x1c54179801506a2 0x561f6809502fe 0x212c020815700ed)) (q (w 0x147a00dc17f0146 0x12ac25686a90716 0x63c3ec87bb01ca 0x68c3668153031a) (w 0x13b400d87750aea 0x6e05f87830602 0x3d439f84870835 0xcfc3ba837d07d2))) (q (q (w 0x6c3c8805b02b2 0x15b404a87a9002a 0x2c006817f001e 0x7438a800707da) (w 0x1e0c33f807b0022 0x35a003c59b0b3e 0xe7c1be400b8052 0x3e078879a801b)) (q (w 0x1e443d582e10f51 0x1b9404c86f28023 0x204400687f2802b 0x87415c8267057e) (w 0x3cc04d400d85fa 0x128c034401b85ce 0x182c329848306fa 0xf8c06480e9008a)))))))) (q (q (q (q (q (q (w 0x861958658803b 0x12ea011c1030219 0xdc42ac885f0016 0x1600280088017) (w 0x12004c1d10219 0x72002c1c5083e 0xf8c20f81250966 0x2a00ec569112a)) (q (w 0x1ea4005c5030a42 0x1ec422882fd03f2 0xa60e28088804b 0x62402c854d0289) (w 0xa4012402b89ca 0x34059869e804b 0x140c3d480110eea 0x11440e2863b0ff2))) (q (q (w 0x109c22d8453112a 0x109c08d400d804a 0x2d40104011804a 0x1944019849506ae) (w 0xacc015869d0f76 0x13940c488dd0f1e 0x4b4229845b0f4e 0x3c012800d0022)) (q (w 0x434011800907da 0x382004c01b0b3a 0x7141f1813f083e 0x7417e81f90016) (w 0x2c3d480990f36 0x114420580ff071a 0x2638a80f30012 0x24445829b0f35)))) (q (q (q (w 0xcdc3d740098f5e 0x3cc3d740098012 0x27407d80bc8017 0x6cc13280550216) (w 0x1ea438a800d8312 0x1ebc281802d0206 0x2643ca400f8016 0x4644a81070f4a)) (q (w 0x1c5400dc0990f35 0x2c007801d8f52 0x3e3d78503005a 0x1ea2010c88b0f5d) (w 0x8e016801b8036 0x27c00a8067018d 0x8c3848703006a 0x8400887a90312))) (q (q (w 0x2c0048503001e 0x2242004c7af005a 0x8dc016801d0ad2 0x1e0c3d7800b0012) (w 0x76c153816e8013 0x1cac00281da8017 0x154006812b0eea 0x22543d587910f52)) (q (w 0x243d780f30016 0x1400d8790800b 0x1ebc00480f30016 0xcdc3d781c50e2a) (w 0x7c38a40058f5e 0x143d140098f06 0x2134006c24d0017 0x1e0a007c7af0032))))) (q (q (q (q (w 0x40c3d74011805a 0x1ea41b58122802b 0xa443c1873111f6 0x5407b8055001a) (w 0x443d7800b001e 0x2e00581930f5e 0x64c00580090f5d 0x22002c0050f46)) (q (w 0x1c002400b8b3a 0x419b809a800b 0x1ec3d8400d800a 0xa9c3d6400d801a) (w 0xa9c04d400f800e 0x14fc02b841a8023 0x2040ce81fd0a6a 0x95c2a8855901c6))) (q (q (w 0x1fb40a685930fde 0x141f18521044e 0x5c007c011001e 0x73a008c0070f5a) (w 0x443d18503109a 0x360068713001e 0x36006800f00f5 0xa9c007c0070f5d)) (q (w 0x167400640118f46 0x4407e800f0012 0x1cc400740098eea 0x21fc38440098012) (w 0xa2431d87a2801b 0x242848053001a 0x240b7400d8f62 0x3c00680118f62)))) (q (q (q (w 0x9a005c00f0016 0x360048799090a 0x3414484850f45 0x360078011001e) (w 0x360068093001d 0x462bc85690e3d 0x2c0848503001a 0x1e8a004c009001e)) (q (w 0x140d3400b8512 0x560028202801b 0x9f2009c0050025 0x140e34017800a) (w 0x7600281348037 0x132000c0050001 0x16001800f002e 0x3c00280f30015))) (q (q (w 0x3a005c7830b3a 0x4200bc00b0272 0x2c000800f0032 0x1600283ed002e) (w 0x1c3d7842d0039 0x1e00187150036 0x1400381930025 0x3f400940078012)) (q (w 0x1c3c180010e2a 0x5400280090eea 0x1e0a001c79b0006 0x1c52003c7150002) (w 0x142058013066e 0x5ac005c00f0012 0x1e8a009c7830023 0xcb406f400b8016)))))) (q (q (w 0x1e44363800d0ad6 0x2400180050eea 0x400940038e2a 0x1600880068003) (w 0x1600280fd0015 0x1eaa003c895001d 0x400587a90006 0x24003800f000a)) (w 0x9800f0272 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h44 h58 h59 h63 h64 h81 h92 h94 h112 h120 h122 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u48 := (R (R (R Z4140 u63 63) u112 112) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1077 21),(R Z2164 u122 122),Z3517⟩,⟨(R Z296 u69 69),(R (R Z1312 u28 28) u58 58),(R u48 Z2389 48),Z3756⟩,⟨(R u11 Z531 11),Z1726,Z2682,Z3923⟩,⟨Z883,(R u37 Z1908 37),Z3105,Z4077⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),Z2253,Z3572⟩,⟨(R u11 (R u1 Z408 1) 11),(R (R Z1392 u75 75) u92 92),(R u121 Z2516 121),Z3784⟩,⟨(R Z617 u92 92),(R Z1760 u97 97),(R u120 Z2790 120),Z3949⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3317,Z4130⟩⟩,⟨⟨Z141,Z1187,(R u37 Z2287 37),Z3635⟩,⟨Z476,Z1512,(R Z2592 u122 122),Z3830⟩,⟨Z712,Z1800,(R (R u120 Z2910 120) u128 128),Z4017⟩,⟨Z971,Z2011,Z3384,Z971⟩⟩,⟨⟨Z177,(R u120 Z1228 120),(R u48 Z2344 48),Z3691⟩,⟨Z502,Z1591,Z2649,Z3875⟩,⟨Z788,Z1855,(R u121 Z2943 121),Z4048⟩,⟨Z1021,(R u57 Z2083 57),Z3446,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R Z2169 u122 122),Z3525⟩,⟨Z332,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2426,Z3760⟩,⟨Z565,Z1731,Z2687,Z3929⟩,⟨Z898,(R u37 Z1912 37),(R (R Z3129 u53 53) u63 63),Z4106⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1141 21),Z2263,Z3589⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),Z2551,Z3810⟩,⟨(R Z644 u5 5),Z1770,(R u120 Z2795 120),Z3959⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),Z3322,(R (R Z4147 u63 63) u127 127)⟩⟩,⟨⟨Z155,(R Z1206 u56 56),(R u101 Z2304 101),Z3645⟩,⟨Z484,Z1525,(R Z2615 u59 59),Z3854⟩,⟨(R Z723 u94 94),(R Z1812 u97 97),(R u57 Z2926 57),Z4023⟩,⟨(R Z985 u81 81),(R u48 Z2026 48),Z3399,(R Z985 u81 81)⟩⟩,⟨⟨Z183,(R u57 Z1245 57),Z2362,Z3712⟩,⟨Z506,(R u64 Z1610 64),Z2656,Z3897⟩,⟨(R u48 Z795 48),Z1868,(R u121 Z3028 121),Z4054⟩,⟨Z1038,(R u121 Z2102 121),Z3488,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1086 21),Z2217,Z3548⟩,⟨Z353,Z1341,(R u64 (R u48 Z2443 48) 64),Z3765⟩,⟨Z602,Z1749,(R u120 Z2691 120),Z3937⟩,⟨(R Z908 u17 17),(R u101 Z1933 101),(R (R Z3205 u122 122) u128 128),(R (R Z4113 u63 63) u127 127)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u85 Z1156 85),(R Z2270 u112 112),Z3603⟩,⟨Z463,Z1470,(R Z2565 u58 58),Z3816⟩,⟨(R Z666 u69 69),Z1782,(R u120 Z2838 120),Z3966⟩,⟨Z944,(R u37 Z1973 37),Z3327,(R (R Z4167 u63 63) u127 127)⟩⟩,⟨⟨Z159,(R u120 Z1217 120),Z2329,Z3658⟩,⟨Z492,Z1558,Z2630,Z3861⟩,⟨(R Z771 u75 75),Z1818,(R u121 Z2935 121),Z4031⟩,⟨Z995,(R u120 Z2047 120),Z3427,Z995⟩⟩,⟨⟨Z190,(R u121 Z1268 121),Z2374,Z3718⟩,⟨(R u11 Z516 11),(R (R Z1653 u92 92) u94 94),Z2663,Z3907⟩,⟨Z805,(R u37 Z1875 37),(R u121 Z3041 121),Z4062⟩,⟨(R u21 Z1044 21),Z2135,Z3501,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1109 85),(R Z2221 u75 75),Z3564⟩,⟨Z402,(R (R Z1388 u75 75) u92 92),(R u48 (R Z2457 u44 44) 48),Z3776⟩,⟨(R Z613 u75 75),Z1754,Z2753,Z3943⟩,⟨Z924,(R u101 Z1938 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),(R Z2275 u112 112),Z3613⟩,⟨Z471,Z1501,Z2586,Z3821⟩,⟨Z689,Z1796,(R u120 Z2898 120),Z3974⟩,⟨Z967,(R u101 Z1995 101),Z3341,Z967⟩⟩,⟨⟨Z173,Z1222,Z2335,Z3665⟩,⟨Z498,Z1582,Z2644,Z3866⟩,⟨Z779,(R Z1842 u44 44),(R u121 Z2939 121),Z4038⟩,⟨(R Z1014 u28 28),(R Z2059 u112 112),Z3437,(R Z1014 u28 28)⟩⟩,⟨⟨(R Z272 u5 5),Z1288,Z2382,Z3750⟩,⟨(R u11 Z520 11),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2676,(R (R Z3917 u63 63) u127 127)⟩,⟨Z815,(R u101 Z1891 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4068⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),Z3510,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1078 21),(R Z2166 u122 122),Z3521⟩,⟨(R Z298 u69 69),(R Z1313 u58 58),(R u48 Z2391 48),Z3757⟩,⟨(R u11 Z532 11),Z1727,(R u120 Z2684 120),Z3924⟩,⟨Z894,(R u37 Z1909 37),(R u57 Z3111 57),(R (R Z4078 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1132 21),Z2257,Z3574⟩,⟨(R u11 (R u1 Z417 1) 11),(R Z1393 u75 75),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3786⟩,⟨Z622,(R Z1761 u97 97),(R u120 Z2791 120),Z3950⟩,⟨(R Z931 u81 81),(R u37 Z1960 37),Z3318,(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨Z147,Z1188,(R u37 Z2291 37),Z3639⟩,⟨Z478,Z1517,(R Z2593 u122 122),Z3833⟩,⟨(R Z718 u94 94),Z1808,(R (R u120 Z2911 120) u128 128),Z4018⟩,⟨Z979,(R u48 Z2016 48),Z3385,Z979⟩⟩,⟨⟨Z180,Z1235,Z2348,Z3696⟩,⟨Z503,Z1596,Z2650,Z3881⟩,⟨Z789,Z1865,(R u121 Z2944 121),(R (R Z4049 u63 63) u127 127)⟩,⟨Z1022,(R u121 Z2093 121),Z3458,Z1022⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1082 21),Z2170,Z3545⟩,⟨Z333,(R (R Z1338 u92 92) u122 122),(R (R Z2432 u112 112) u127 127),Z3761⟩,⟨(R u11 Z566 11),Z1732,Z2688,Z3930⟩,⟨Z899,(R u37 Z1913 37),(R u121 Z3137 121),Z4107⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u21 Z1142 21),Z2264,Z3593⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),Z2560,Z3811⟩,⟨Z645,Z1771,Z2797,(R (R Z3960 u63 63) u127 127)⟩,⟨Z936,(R u37 Z1970 37),Z3323,(R (R Z4153 u63 63) u127 127)⟩⟩,⟨⟨Z156,Z1213,(R u101 Z2316 101),Z3651⟩,⟨Z488,Z1526,(R Z2616 u59 59),Z3858⟩,⟨Z724,(R Z1813 u97 97),(R u57 Z2927 57),Z4024⟩,⟨Z989,(R u48 Z2029 48),Z3412,Z989⟩⟩,⟨⟨Z184,(R u57 Z1248 57),Z2365,Z3713⟩,⟨Z507,(R u64 Z1615 64),Z2657,Z3900⟩,⟨(R u48 Z796 48),Z1869,(R u121 Z3029 121),Z4055⟩,⟨(R Z1039 u92 92),(R u121 Z2106 121),Z3495,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1103 85),(R Z2218 u75 75),Z3551⟩,⟨Z374,(R u11 Z1355 11),(R u64 (R u48 Z2445 48) 64),Z3773⟩,⟨Z604,Z1750,(R u120 Z2692 120),Z3938⟩,⟨Z920,(R u101 Z1934 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4114⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),(R Z2271 u112 112),Z3604⟩,⟨Z465,(R u85 Z1487 85),(R Z2567 u58 58),Z3817⟩,⟨(R Z669 u69 69),(R Z1787 u33 33),(R u120 Z2839 120),Z3969⟩,⟨Z945,(R u101 Z1985 101),Z3328,Z945⟩⟩,⟨⟨Z160,Z1219,(R u48 Z2330 48),Z3660⟩,⟨Z495,(R Z1575 u63 63),Z2641,Z3862⟩,⟨(R Z772 u75 75),Z1819,(R u121 Z2936 121),Z4032⟩,⟨Z1001,(R u120 Z2049 120),Z3433,Z1001⟩⟩,⟨⟨Z261,(R u121 Z1271 121),Z2375,Z3733⟩,⟨(R u11 Z517 11),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2667,Z3910⟩,⟨Z806,(R u37 Z1879 37),Z3052,Z4063⟩,⟨(R u21 Z1046 21),(R (R Z2138 u44 44) u58 58),Z3506,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1128 u94 94),(R Z2222 u75 75),Z3568⟩,⟨Z404,(R Z1389 u92 92),Z2488,Z3780⟩,⟨(R (R Z614 u75 75) u92 92),Z1755,Z2770,Z3944⟩,⟨Z925,(R u101 Z1939 101),(R u64 (R u48 Z3276 48) 64),(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1169 85),(R u37 Z2278 37),Z3616⟩,⟨Z472,Z1506,(R Z2588 u122 122),Z3823⟩,⟨Z693,Z1797,(R (R u120 Z2906 120) u128 128),Z3978⟩,⟨Z968,(R u101 Z1996 101),Z3351,Z968⟩⟩,⟨⟨Z174,(R u120 Z1223 120),(R u48 Z2340 48),Z3668⟩,⟨Z499,Z1584,Z2645,Z3868⟩,⟨(R u48 Z781 48),(R Z1843 u44 44),(R u121 Z2940 121),Z4042⟩,⟨(R Z1015 u28 28),(R u57 Z2067 57),Z3439,(R Z1015 u28 28)⟩⟩,⟨⟨Z284,Z1296,(R u48 Z2383 48),Z3752⟩,⟨(R u11 Z521 11),Z1712,(R u120 Z2678 120),Z3918⟩,⟨Z817,(R u101 Z1895 101),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4069⟩,⟨(R u85 Z1062 85),Z2154,Z3512,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1079 21),(R Z2167 u122 122),Z3522⟩,⟨(R Z326 u5 5),(R (R Z1314 u28 28) u58 58),(R Z2408 u63 63),Z3758⟩,⟨(R u11 Z533 11),Z1728,(R u120 Z2685 120),Z3925⟩,⟨Z896,(R u37 Z1910 37),(R u57 Z3112 57),Z4103⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),Z2258,Z3577⟩,⟨(R u11 (R u1 Z420 1) 11),(R u21 Z1449 21),Z2541,Z3791⟩,⟨(R Z640 u5 5),(R Z1763 u97 97),(R u120 Z2793 120),Z3953⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),Z3319,Z4141⟩⟩,⟨⟨Z149,Z1193,(R u37 Z2296 37),Z3641⟩,⟨Z479,Z1519,Z2594,Z3835⟩,⟨(R Z720 u94 94),Z1809,(R u57 Z2923 57),Z4019⟩,⟨Z980,(R u48 Z2020 48),Z3386,Z980⟩⟩,⟨⟨Z181,(R u57 Z1239 57),Z2354,Z3707⟩,⟨Z504,(R Z1605 u127 127),Z2651,Z3895⟩,⟨(R u48 Z790 48),Z1866,(R (R u121 Z2945 121) u122 122),Z4050⟩,⟨(R Z1036 u92 92),(R u121 Z2096 121),Z3467,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u11 Z2188 11),Z3546⟩,⟨Z344,(R (R Z1339 u94 94) u122 122),(R u64 (R u48 Z2438 48) 64),Z3762⟩,⟨(R u11 Z567 11),(R Z1734 u33 33),Z2689,Z3932⟩,⟨Z901,(R u37 Z1915 37),(R u121 Z3138 121),Z4111⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2265,Z3601⟩,⟨(R Z455 u75 75),(R u21 Z1464 21),(R Z2562 u58 58),Z3813⟩,⟨Z647,Z1773,Z2806,Z3963⟩,⟨Z941,(R u37 Z1971 37),Z3324,Z4165⟩⟩,⟨⟨Z157,(R u120 Z1215 120),(R u101 Z2322 101),Z3653⟩,⟨Z489,Z1553,(R Z2618 u59 59),Z3859⟩,⟨(R u11 Z742 11),(R Z1814 u97 97),(R u57 Z2928 57),Z4026⟩,⟨Z990,(R Z2034 u56 56),Z3417,Z990⟩⟩,⟨⟨Z185,(R Z1256 u17 17),Z2372,Z3715⟩,⟨(R u11 Z513 11),(R Z1627 u28 28),Z2661,Z3902⟩,⟨Z798,Z1870,(R u121 Z3039 121),Z4057⟩,⟨(R Z1040 u92 92),Z2117,Z3498,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1106 85),(R Z2219 u75 75),Z3560⟩,⟨Z375,(R u11 Z1358 11),(R u64 (R u48 Z2449 48) 64),Z3774⟩,⟨Z609,Z1752,Z2693,(R (R Z3939 u63 63) u127 127)⟩,⟨Z921,(R u101 Z1936 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4117⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),(R Z2272 u112 112),Z3609⟩,⟨Z469,(R u85 Z1493 85),Z2580,Z3818⟩,⟨(R Z670 u69 69),(R Z1788 u33 33),(R u120 Z2842 120),Z3970⟩,⟨Z946,(R u101 Z1986 101),Z3331,Z946⟩⟩,⟨⟨Z161,Z1220,(R u48 Z2332 48),Z3661⟩,⟨Z496,(R Z1577 u63 63),Z2642,Z3863⟩,⟨(R Z775 u75 75),Z1822,(R u121 Z2937 121),(R (R Z4033 u63 63) u127 127)⟩,⟨(R Z1011 u28 28),(R u120 Z2053 120),Z3434,(R Z1011 u28 28)⟩⟩,⟨⟨Z262,(R u121 Z1274 121),(R Z2377 u112 112),Z3735⟩,⟨(R u11 Z518 11),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u120 Z2674 120),Z3915⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4064 u63 63) u127 127)⟩,⟨(R u21 Z1050 21),(R (R Z2140 u44 44) u58 58),Z3508,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1129,Z2251,Z3569⟩,⟨Z405,(R (R Z1390 u75 75) u92 92),(R u57 Z2490 57),Z3782⟩,⟨(R (R Z615 u75 75) u92 92),Z1758,Z2771,Z3945⟩,⟨Z927,(R u101 Z1940 101),(R u64 (R u48 Z3280 48) 64),Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R u37 Z2284 37),Z3620⟩,⟨Z474,Z1507,(R Z2589 u122 122),Z3824⟩,⟨Z695,Z1798,(R (R u120 Z2907 120) u128 128),Z3979⟩,⟨Z969,(R u101 Z1998 101),Z3372,Z969⟩⟩,⟨⟨Z175,Z1225,(R u48 Z2341 48),Z3670⟩,⟨Z500,Z1585,Z2646,Z3871⟩,⟨(R u48 Z784 48),(R Z1844 u44 44),(R u121 Z2941 121),Z4043⟩,⟨Z1018,(R u57 Z2070 57),Z3441,Z1018⟩⟩,⟨⟨Z287,(R (R Z1310 u28 28) u58 58),(R u48 Z2386 48),Z3753⟩,⟨(R u11 Z522 11),Z1723,(R u120 Z2679 120),Z3919⟩,⟨Z820,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3102 u92 92) u122 122),Z4071⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2156,Z3514,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1080 21),(R Z2168 u122 122),Z3524⟩,⟨Z331,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2421,Z3759⟩,⟨(R u11 Z538 11),Z1729,(R u120 Z2686 120),Z3928⟩,⟨Z897,(R u37 Z1911 37),(R u57 Z3124 57),Z4104⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1140 21),Z2259,Z3579⟩,⟨(R u11 (R u1 Z421 1) 11),(R u21 Z1456 21),Z2547,Z3792⟩,⟨(R Z643 u5 5),Z1765,(R u120 Z2794 120),Z3958⟩,⟨(R Z933 u81 81),(R u37 Z1962 37),Z3321,Z4146⟩⟩,⟨⟨Z151,Z1194,Z2299,Z3644⟩,⟨Z480,Z1524,Z2610,Z3841⟩,⟨(R Z722 u94 94),Z1811,(R u57 Z2925 57),Z4022⟩,⟨(R Z983 u81 81),(R u48 Z2022 48),Z3390,(R Z983 u81 81)⟩⟩,⟨⟨Z182,(R u57 Z1242 57),Z2361,Z3708⟩,⟨Z505,Z1606,Z2655,Z3896⟩,⟨(R u48 Z792 48),Z1867,(R u121 Z3027 121),Z4053⟩,⟨(R Z1037 u92 92),(R u121 Z2100 121),Z3470,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3547⟩,⟨(R Z352 u69 69),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u48 Z2439 48),Z3763⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1735 u33 33),(R u120 Z2690 120),Z3933⟩,⟨Z903,(R u101 Z1932 101),Z3158,Z4112⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u21 Z1145 21),Z2269,Z3602⟩,⟨Z459,(R u21 Z1467 21),(R Z2563 u58 58),Z3814⟩,⟨Z648,Z1774,(R (R (R Z2830 u53 53) u56 56) u63 63),Z3965⟩,⟨Z943,(R u37 Z1972 37),Z3325,(R (R Z4166 u63 63) u127 127)⟩⟩,⟨⟨Z158,Z1216,Z2325,Z3656⟩,⟨Z491,Z1554,(R Z2619 u59 59),Z3860⟩,⟨Z748,(R Z1817 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4027⟩,⟨Z992,(R u120 Z2043 120),Z3424,Z992⟩⟩,⟨⟨Z187,(R u121 Z1265 121),Z2373,Z3716⟩,⟨(R u11 Z515 11),Z1640,Z2662,Z3906⟩,⟨Z804,(R u37 Z1873 37),(R u121 Z3040 121),Z4058⟩,⟨(R Z1041 u92 92),Z2126,Z3500,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R Z2220 u75 75),Z3563⟩,⟨Z400,(R (R Z1363 u28 28) u59 59),(R u64 (R u48 Z2451 48) 64),Z3775⟩,⟨(R (R Z612 u75 75) u92 92),Z1753,Z2697,Z3940⟩,⟨Z923,(R u101 Z1937 101),(R (R Z3209 u94 94) u122 122),Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),(R Z2274 u112 112),Z3610⟩,⟨Z470,(R Z1496 u94 94),Z2583,Z3820⟩,⟨Z671,(R Z1791 u33 33),(R (R Z2858 u117 117) u127 127),Z3973⟩,⟨(R Z962 u17 17),(R u101 Z1987 101),Z3339,(R Z962 u17 17)⟩⟩,⟨⟨Z163,(R u120 Z1221 120),(R u48 Z2333 48),Z3663⟩,⟨Z497,Z1580,Z2643,Z3864⟩,⟨Z777,(R Z1839 u44 44),(R u121 Z2938 121),Z4034⟩,⟨(R Z1013 u28 28),(R u120 Z2056 120),Z3436,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1277 121),(R Z2379 u112 112),Z3746⟩,⟨(R u11 Z519 11),(R (R Z1656 u94 94) u128 128),Z2675,Z3916⟩,⟨Z811,(R u101 Z1889 101),(R (R Z3099 u122 122) u128 128),Z4067⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),Z3509,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1130 21),Z2252,Z3570⟩,⟨Z406,(R (R Z1391 u75 75) u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3783⟩,⟨(R (R Z616 u75 75) u92 92),(R Z1759 u97 97),(R (R Z2777 u53 53) u56 56),Z3946⟩,⟨Z929,Z1958,(R u64 (R u48 Z3283 48) 64),Z4126⟩⟩,⟨⟨(R Z139 u75 75),Z1182,(R u37 Z2285 37),Z3632⟩,⟨Z475,Z1511,(R Z2591 u122 122),Z3825⟩,⟨Z710,Z1799,(R (R u120 Z2909 120) u128 128),(R (R Z3980 u63 63) u127 127)⟩,⟨Z970,(R u101 Z1999 101),Z3375,Z970⟩⟩,⟨⟨Z176,(R u120 Z1226 120),(R u48 Z2342 48),Z3690⟩,⟨Z501,Z1587,Z2647,Z3872⟩,⟨(R u48 Z786 48),Z1851,(R u121 Z2942 121),Z4047⟩,⟨Z1019,(R u57 Z2074 57),Z3445,Z1019⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1311 u28 28) u58 58),(R u48 Z2387 48),Z3754⟩,⟨(R u11 Z528 11),Z1724,(R u120 Z2680 120),Z3922⟩,⟨(R Z825 u112 112),(R u37 Z1906 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4072⟩,⟨Z1076,Z2161,Z3515,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
