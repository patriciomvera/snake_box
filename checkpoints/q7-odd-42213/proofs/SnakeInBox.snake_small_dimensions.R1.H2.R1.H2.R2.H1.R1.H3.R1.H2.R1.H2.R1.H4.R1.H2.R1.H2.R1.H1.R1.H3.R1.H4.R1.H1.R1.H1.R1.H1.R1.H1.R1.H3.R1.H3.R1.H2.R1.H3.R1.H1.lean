import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2755148 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 745551) (lf 139104127590573)) (node (node (lf 9961593105864873598982) (lf 15435874339) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12953460881) (lf 114912724066449) (lf 139105067180221)) (node (node (lf 2214780937) (lf 1597524) (lf 2214780937) (lf 2214780937)) (lf 33538661785629) (lf 68725987057749) (lf 3457321)) (node (node (lf 123705863954577) (lf 1925246) (lf 123705863954577) (lf 123705863954577)) (lf 55531042054213) (lf 1062975421309026468) (lf 3260753))) (node (node (node (lf 13221601413) (lf 9664364560) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 5436448837) (lf 15906513073)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058213) (lf 14430134419) (lf 8523817025)) (node (node (lf 981871590655615122) (lf 13422461000) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 69825498701855) (lf 3309875)) (node (lf 55528894341157) (lf 1630279) (lf 1908841) (lf 3211615))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 6375989319) (lf 2023603)) (node (node (lf 434205) (lf 15772057652) (lf 434205) (lf 434205)) (lf 16711606453) (lf 122609976631495) (lf 3482023)) (node (node (lf 52231030448159) (lf 16912449620) (lf 52231030448159) (lf 52231030448159)) (lf 96114251527134608856825886) (lf 1843297) (lf 3326269)) (node (lf 56628540153895) (lf 127008023109831) (lf 15638257865) (lf 3539301))) (node (node (node (lf 110512261111943) (lf 10603888670) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 53331750412361) (lf 16712016089)) (node (node (lf 5838659591) (lf 12214845494) (lf 5838659591) (lf 5838659591)) (lf 4228341811) (lf 1794139) (lf 3522841)) (node (node (lf 1318945) (lf 15033417824) (lf 1318945) (lf 1318945)) (lf 12953575601) (lf 123709555343520) (lf 3293511)) (node (lf 26940786647049) (lf 128106595147973) (lf 909419) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 1032227) (lf 113810124972175) (lf 113810124972175)) (lf 3557187603) (lf 15101206729) (lf 139105000063164)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 95509714830349899516968988) (lf 68725718556701) (lf 3195179)) (node (lf 123708011454621) (lf 55530505150469) (lf 13208364209916567371846) (lf 3473749))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 7315497029) (lf 130857723101360)) (node (node (lf 7674638256168252833928) (lf 11275321384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 6241820741) (lf 8389402689)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 52232641437727) (lf 3522869)) (node (lf 125905692598437) (lf 47833655336967) (lf 66527500755017) (lf 3342687))) (node (node (node (lf 7305658333200028598407) (lf 10469859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 6375989263) (lf 1859795)) (node (node (lf 696373) (lf 105565330604086) (lf 696373) (lf 696373)) (lf 12953493673) (lf 9076798002144061571222) (lf 3178765)) (node (node (lf 88521357615255) (lf 126458199326806) (lf 88521357615255) (lf 88521357615255)) (lf 106115691372719) (lf 6510321745) (lf 3277119)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 15638241481) (lf 3506535))) (node (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 44535388905489) (lf 8389615707)) (node (node (lf 47832446984199) (lf 12885590080) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 8255168603) (lf 3359007)) (node (node (lf 6509830175) (lf 136354743648356) (lf 6509830175) (lf 6509830175)) (lf 1597507) (lf 15504023779) (lf 3424585)) (node (lf 10920940892388331929608) (lf 114912455598217) (lf 1958123) (lf 3391859)))) (node (node (node (node (lf 73733) (lf 85771570872336) (lf 73733) (lf 73733)) (lf 1532079) (lf 1925325) (lf 16040911055)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 12282405043) (lf 1728595) (lf 8523604031)) (node (node (lf 102815008792731) (lf 876611) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 53332690034775) (lf 3178801)) (node (lf 319523) (lf 125907840344261) (lf 127008828350631) (lf 3473751))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 15906513101) (lf 1007667)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 1396149973036613654) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 103914654638221) (lf 13422805064) (lf 103914654638221) (lf 103914654638221)) (lf 35738356211759) (lf 123710025195735) (lf 3506487)) (node (lf 125906229502117) (lf 98530627489893313900199942) (lf 66527500738601) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 10603487262) (lf 40134925950983) (lf 40134925950983)) (lf 16040452263) (lf 14027448463) (lf 16712130775)) (node (node (lf 1237015) (lf 12214501430) (lf 1237015) (lf 1237015)) (lf 105565331554472) (lf 123709622509769) (lf 3293455)) (node (node (lf 88521357582479) (lf 138552827412566) (lf 88521357582479) (lf 88521357582479)) (lf 105015642808479) (lf 123710025179345) (lf 3522881)) (node (lf 127005875364007) (lf 44535120453701) (lf 128108474212521) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 12396644407632502292496) (lf 114248139091603012690067514)) (node (node (lf 100615985488007) (lf 126456722931776) (lf 100615985488007) (lf 100615985488007)) (lf 12550824091) (lf 14967070875) (lf 3260709)) (node (node (lf 4362346513) (lf 136354877866086) (lf 4362346513) (lf 4362346513)) (lf 811075) (lf 59930162274341) (lf 3162443)) (node (lf 11879653541) (lf 8560262138234951729288) (lf 68726792429645) (lf 3375481)))) (node (node (node (node (lf 565253) (lf 100065222246416) (lf 565253) (lf 565253)) (lf 3288703013) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 82208726765350394861289480) (lf 117659019165736) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 837769598330101906) (lf 6107619411) (lf 8523849849)) (node (node (lf 102815008776339) (lf 16912449603) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138589) (lf 69825498701911) (lf 3309873)) (node (lf 29140078370853) (lf 1026932878649893058) (lf 8781695141208057757862) (lf 3178845))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 1062963875027648652) (lf 1666398938913718322)) (node (node (lf 434195) (lf 123157382692916) (lf 434195) (lf 434195)) (lf 12282290327) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 846764701413228684) (lf 15435874388) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823216705591) (lf 123710025097375) (lf 3440955)) (node (lf 1368103) (lf 127007486189767) (lf 136904835916005) (lf 3375461))) (node (node (node (lf 4899086345) (lf 105563719991326) (lf 4899086345) (lf 4899086345)) (lf 8781505959783715618958) (lf 16040845519) (lf 16577650871)) (node (node (lf 2080563207) (lf 12214689846) (lf 2080563207) (lf 2080563207)) (lf 1531963) (lf 123159866687688) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 15033262176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356162593) (lf 1013431976446263456) (lf 3227973)) (node (lf 1384489) (lf 12101532526851584983048) (lf 136904835670185) (lf 3162479))) (node (node (node (lf 112711552966797) (lf 688163) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 123709085573265) (lf 1135045110511911098)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738222026781) (lf 53332555817045) (lf 3309863)) (node (node (lf 88521357631633) (lf 16644923512) (lf 88521357631633) (lf 88521357631633)) (lf 1859779) (lf 13134568226422339960868) (lf 3293515)) (node (lf 8560081976655523119240) (lf 630851) (lf 15906676909) (lf 3473785))))) (node (node (node (node (node (lf 1106053) (lf 3244411) (lf 1106053) (lf 1106053)) (lf 483375) (lf 876623) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 1925155) (lf 87420906365063) (lf 87420906365063)) (lf 7084346957107568115856) (lf 15101206733) (lf 16980590828)) (node (node (lf 270345) (lf 14362001475) (lf 270345) (lf 270345)) (lf 68723570810925) (lf 53332555767837) (lf 3506473)) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 1062977070777794724) (lf 3342673))) (node (node (node (lf 13221798021) (lf 117657408552976) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 6241787981) (lf 130857723298000)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 14698569875) (lf 8523620417)) (node (node (lf 981886983952629915) (lf 117661166649416) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996946589) (lf 69825364451415) (lf 3375413)) (node (lf 55528894275589) (lf 47834058006599) (lf 66527500755045) (lf 3244383))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 7449731143) (lf 2056419)) (node (node (lf 696349) (lf 136351522422836) (lf 696349) (lf 696349)) (lf 12953510057) (lf 122609976533143) (lf 3514795)) (node (node (lf 52228882882575) (lf 1032276) (lf 52228882882575) (lf 52228882882575)) (lf 96114251522628260181950494) (lf 6510338129) (lf 3162431)) (node (lf 56627600613383) (lf 118211393151111) (lf 15638257833) (lf 3359079))) (node (node (node (lf 110510650499205) (lf 117658348077086) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 44535523123217) (lf 136905708339416)) (node (node (lf 5838921751) (lf 12885450816) (lf 5838921751) (lf 5838921751)) (lf 8254906427) (lf 6376104027) (lf 3244315)) (node (node (lf 2214846493) (lf 126459138850916) (lf 2214846493) (lf 2214846493)) (lf 12953559217) (lf 1859683) (lf 3342663)) (node (lf 10920940892388331929636) (lf 119311039013063) (lf 876643) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1695949) (lf 69826438291503)) (node (node (lf 113811198713999) (lf 98967321215016) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 123709085524113) (lf 16980476092)) (node (node (lf 10404368998033204142098) (lf 15301640259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 123708011454609) (lf 55531042021381) (lf 13208364209916567371814) (lf 3539285))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 7315628109) (lf 130857454665904)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 1396149973036711974) (lf 1531274456545771588) (lf 8120967233)) (node (node (lf 6241361933) (lf 15772221512) (lf 6241361933) (lf 6241361933)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3359031)) (node (lf 99517145063557) (lf 56629748359175) (lf 66527500754985) (lf 3375457))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14027448519) (lf 1859763)) (node (node (lf 3557007365) (lf 12214362166) (lf 3557007365) (lf 3557007365)) (lf 16711688373) (lf 9076770979996205891734) (lf 3244301)) (node (node (lf 88521357615247) (lf 14362173526) (lf 88521357615247) (lf 88521357615247)) (lf 106115691372703) (lf 53332555735073) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 15638241449) (lf 3539303))) (node (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 11879702697) (lf 53331750395921) (lf 8389615675)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 16845873339) (lf 6376087579) (lf 3522847)) (node (node (lf 2214830097) (lf 138553766936676) (lf 2214830097) (lf 2214830097)) (lf 565315) (lf 1053968771944571074) (lf 3457353)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 1925347) (lf 3506547)))) (node (node (node (node (lf 4630585349) (lf 86871082516496) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 1695939) (lf 16040911023)) (node (node (lf 927828394321764486) (lf 13087604776) (lf 927828394321764486) (lf 927828394321764486)) (lf 12550840499) (lf 5839167571) (lf 69827243532351)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 69825498701915) (lf 3211569)) (node (lf 417827) (lf 112713432342661) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 15906480325) (lf 811091)) (node (node (lf 14161240211) (lf 109963242962996) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 1540282755446358038) (lf 3227907)) (node (node (lf 846764701413228684) (lf 14362001492) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356211743) (lf 123710025195679) (lf 3522871)) (node (lf 125906229436549) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3514795))) (node (node (node (lf 22541129293829) (lf 92369580261406) (lf 22541129293829) (lf 22541129293829)) (lf 12819226767) (lf 14966972615) (lf 16712130743)) (node (node (lf 2080563219) (lf 117659958689846) (lf 2080563219) (lf 2080563219)) (lf 136351657132200) (lf 136904298930391) (lf 3522833)) (node (node (lf 122606352326807) (lf 14362329174) (lf 122606352326807) (lf 122606352326807)) (lf 864796144299327662) (lf 123710025179297) (lf 3547567)) (node (lf 127005338427527) (lf 40136939708425) (lf 16712016073) (lf 3260781))) (node (node (node (lf 112711552868493) (lf 12214255651) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766697) (lf 123709085573321) (lf 16980599003)) (node (node (lf 118208171532423) (lf 12885778496) (lf 118208171532423) (lf 118208171532423)) (lf 16845856923) (lf 14698569883) (lf 3309861)) (node (node (lf 6509830161) (lf 138553901154406) (lf 6509830161) (lf 6509830161)) (lf 1614019) (lf 13134568226422340206660) (lf 3195211)) (node (lf 11342749833) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 3408249)))) (node (node (node (node (lf 11074084997) (lf 105562780467216) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 1925339) (lf 16040960209)) (node (node (lf 82209907356971112272592904) (lf 123156577386536) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1482805) (lf 5839151123) (lf 8523849825)) (node (node (lf 120409073901723) (lf 16913031292) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 53332690001951) (lf 3326257)) (node (lf 55528357437477) (lf 918844288368394372) (lf 9076843046387410583718) (lf 3277149))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 1695823) (lf 2056439)) (node (node (lf 696339) (lf 125356405981236) (lf 696339) (lf 696339)) (lf 9076653868811560468630) (lf 122610110882003) (lf 3326211)) (node (node (lf 103364630364300) (lf 876628) (lf 103364630364300) (lf 103364630364300)) (lf 34638307647519) (lf 122610245099679) (lf 3178813)) (node (lf 30239724216359) (lf 127008023060679) (lf 128108608659657) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 10603749406) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 16040714383) (lf 2039929)) (node (node (lf 3691241495) (lf 15772074038) (lf 3691241495) (lf 3691241495)) (lf 4228358203) (lf 136354476007638) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 15772418144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592305) (lf 123709958062240) (lf 3293509)) (node (lf 26940786663461) (lf 12101532530700077023240) (lf 9150634525732254580904) (lf 3211631))) (node (node (node (lf 918828891648401540) (lf 14362001443) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 14027448465) (lf 2072701)) (node (node (lf 963870385950048390) (lf 12885934144) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064504349) (lf 53332555816989) (lf 3375401)) (node (node (lf 106113677910173) (lf 16912449643) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 1062977070778040516) (lf 3342667)) (node (lf 385069) (lf 745549) (lf 16980484301) (lf 3506553))))) (node (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 876591) (lf 745539) (lf 9298226494919463764140)) (node (node (lf 96216999387271) (lf 16643981347) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 123709085556881) (lf 139105000063164)) (node (node (lf 153933775552520) (lf 14362894422) (lf 153933775552520) (lf 153933775552520)) (lf 95507501207548606221221916) (lf 53332555702301) (lf 3522857)) (node (node (lf 106113677893777) (lf 16644030584) (lf 106113677893777) (lf 106113677893777)) (lf 55530236715013) (lf 1892455) (lf 3375445))) (node (node (node (lf 882795696314450053) (lf 123154966773776) (lf 882795696314450053) (lf 882795696314450053)) (lf 7315234853) (lf 7315529805) (lf 130857723297968)) (node (node (lf 7674638256168252850316) (lf 136350717116456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 981902380672499858) (lf 8389599329)) (node (node (lf 981886983818403986) (lf 123158724870216) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 52232909938719) (lf 3391797)) (node (lf 88255274414894044026257412) (lf 56630151028807) (lf 57731273498697) (lf 3277151))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 5302181903) (lf 2056403)) (node (node (lf 434181) (lf 138550545711156) (lf 434181) (lf 434181)) (lf 16711688375) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405495) (lf 53332689952801) (lf 3211583)) (node (lf 56628540203047) (lf 127007486173319) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 110512261111941) (lf 123155906297886) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 53331750412305) (lf 2056315)) (node (node (lf 47832446984211) (lf 13087801408) (lf 47832446984211) (lf 47832446984211)) (lf 3959840795) (lf 8255152219) (lf 3277083)) (node (node (lf 2214846481) (lf 15301697636) (lf 2214846481) (lf 2214846481)) (lf 12953559201) (lf 6913040483) (lf 3375433)) (node (lf 89464347790445215167578120) (lf 128107132035271) (lf 1007723) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 1679555) (lf 13503516619794991923246)) (node (node (lf 96217938911367) (lf 100066832859176) (lf 96217938911367) (lf 96217938911367)) (lf 3691405331) (lf 14027399313) (lf 8523735135)) (node (node (lf 10404369013426501148690) (lf 15435874371) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 864779649745649808) (lf 97926090784102505085681668) (lf 13208337187768711561254) (lf 3359063))) (node (node (node (lf 2617368583) (lf 9664708624) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 7315496973) (lf 129757943038128)) (node (node (lf 188435) (lf 105565196386356) (lf 188435) (lf 188435)) (lf 1396149973036711958) (lf 1761367) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 136352864600136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1564735) (lf 105785658228184424664121374) (lf 3408183)) (node (lf 125906229469349) (lf 56630687948871) (lf 57731273269289) (lf 3440993))) (node (node (node (lf 2751537159) (lf 138548935098396) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 14966989007) (lf 1126035161941164210)) (node (node (lf 5704687645) (lf 13087719478) (lf 5704687645) (lf 5704687645)) (lf 16711590057) (lf 9076798002144061472918) (lf 3211535)) (node (node (lf 105014166282395) (lf 15772336214) (lf 105014166282395) (lf 105014166282395)) (lf 106115691307167) (lf 6510321697) (lf 3375425)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 136904835899593) (lf 3178861))) (node (node (node (lf 112709673787525) (lf 10604232734) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783057) (lf 53331750363153) (lf 8523833403)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 12819325083) (lf 104576584825608357357961242) (lf 3211553)) (node (node (lf 4362346525) (lf 15301853284) (lf 4362346525) (lf 4362346525)) (lf 581699) (lf 1876069) (lf 3490121)) (node (lf 11342766245) (lf 7969930299079227113608) (lf 2056427) (lf 3539315)))) (node (node (node (node (lf 106501) (lf 9663963152) (lf 106501) (lf 106501)) (lf 128655344124076) (lf 1794255) (lf 16040714415)) (node (node (lf 927837190414786694) (lf 109962437656616) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 6107603027) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 16643981379) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 53332690034719) (lf 3244337)) (node (lf 811043) (lf 125907571875973) (lf 9076870068535266394310) (lf 3539287))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 13758931085) (lf 811059)) (node (node (lf 945853788618670227) (lf 12080283700) (lf 945853788618670227) (lf 945853788618670227)) (lf 12282388647) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 87971467575436) (lf 15033172052) (lf 87971467575436) (lf 87971467575436)) (lf 69823350956087) (lf 123710025162959) (lf 3359035)) (node (lf 810742502202318980) (lf 98531217821735768159698950) (lf 66527500509225) (lf 3539297))) (node (node (node (lf 2751537157) (lf 98966650126366) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 16040714439) (lf 16577781975)) (node (node (lf 3691175955) (lf 123157516910646) (lf 3691175955) (lf 3691175955)) (lf 136352328237224) (lf 136903762043081) (lf 3277077)) (node (node (lf 122606218076311) (lf 125359358771296) (lf 122606218076311) (lf 122606218076311)) (lf 860289795624386718) (lf 123709622460577) (lf 3178821)) (node (lf 127005875298439) (lf 12101532530700077023300) (lf 16712016041) (lf 3309933))) (node (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (lf 11879686313) (lf 14027448521) (lf 16980598971)) (node (node (lf 118209782210711) (lf 15772155968) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 16846119067) (lf 3326245)) (node (node (lf 6510092321) (lf 15436071014) (lf 6510092321) (lf 6510092321)) (lf 1630403) (lf 13134568226422340206628) (lf 3244363)) (node (lf 15637749925) (lf 8560262142083443753096) (lf 16980484325) (lf 3424633)))) (node (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 1053962173398220994) (lf 16040960177)) (node (node (lf 82209907429028706310520840) (lf 125355600674856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1387141674136125476) (lf 6107586579) (lf 8523849793)) (node (node (lf 120409073868947) (lf 1032259) (lf 120409073868947) (lf 120409073868947)) (lf 106115557073053) (lf 69825498701903) (lf 3162419)) (node (lf 55528894308389) (lf 1026930679425286276) (lf 9076870068535266164902) (lf 3342685))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 5436465223) (lf 2023651)) (node (node (lf 3557007379) (lf 126455917625396) (lf 3557007379) (lf 3557007379)) (lf 12953510069) (lf 119311441748167) (lf 3350935)) (node (node (lf 103364831715468) (lf 1925204) (lf 103364831715468) (lf 103364831715468)) (lf 69823216672815) (lf 122609976598687) (lf 3244349)) (node (lf 56628003282983) (lf 118210990497927) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 4899282953) (lf 13087522846) (lf 4899282953) (lf 4899282953)) (lf 35737416622121) (lf 8781650092566125265038) (lf 25233924200)) (node (node (lf 5838725143) (lf 136351656640566) (lf 5838725143) (lf 5838725143)) (lf 4094124083) (lf 136354006221000) (lf 3473689)) (node (node (lf 8191210140627843104910) (lf 136354475212896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362477601) (lf 123709957996704) (lf 3342661)) (node (lf 22542605918217) (lf 12101532530700077006856) (lf 1925227) (lf 3244399))) (node (node (node (lf 918828892453732493) (lf 15033172003) (lf 918828892453732493) (lf 918828892453732493)) (lf 12953460905) (lf 123709085556937) (lf 8389501021)) (node (node (lf 270359) (lf 13422362691) (lf 270359) (lf 270359)) (lf 68723570860085) (lf 68725718605909) (lf 3408169)) (node (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 1062977070778040484) (lf 3178833)) (node (lf 483373) (lf 876621) (lf 16980484269) (lf 3539321))))) (node (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 876603) (lf 876635) (lf 1957999)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 14027432081) (lf 16980590780)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 68725718556749) (lf 3162411)) (node (node (lf 123705863938193) (lf 16912466044) (lf 123705863938193) (lf 123705863938193)) (lf 55531042086981) (lf 56631493189671) (lf 3391829))) (node (node (node (lf 1105927) (lf 15771762704) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 5704933445) (lf 8389599297)) (node (node (lf 981886983952621714) (lf 125357748158536) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 69825364418639) (lf 3473717)) (node (lf 99517413531813) (lf 56630687899719) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 7449862223) (lf 2056371)) (node (node (lf 696325) (lf 12080627764) (lf 696325) (lf 696325)) (lf 16711606441) (lf 8191327264458147414166) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 125358687682646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691405471) (lf 6510338081) (lf 3244351)) (node (lf 56628540137479) (lf 127008023044231) (lf 16712016101) (lf 3457383))) (node (node (node (lf 42333143965709) (lf 125354929586206) (lf 42333143965709) (lf 42333143965709)) (lf 11215908654132681342992) (lf 53331750395977) (lf 8523849851)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665754) (lf 6241869851) (lf 3522845)) (node (node (lf 4362346527) (lf 15772450916) (lf 4362346527) (lf 4362346527)) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 10920940888539839889416) (lf 119311039013061) (lf 1941739) (lf 3359091)))) (node (node (node (node (lf 106662426886276) (lf 3539327) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 1794253) (lf 13503584176538449985582)) (node (node (lf 113810124955783) (lf 105564391079976) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 15101206673) (lf 8523735103)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 1826911) (lf 3326251)) (node (lf 303139) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3408215))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (lf 12684992677) (lf 14027432133) (lf 1007715)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 52232641372183) (lf 3187075)) (node (node (lf 103914654638235) (lf 138551887888456) (lf 103914654638235) (lf 103914654638235)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 125905424130181) (lf 56630687883271) (lf 66527500738633) (lf 3473761))) (node (node (node (lf 4899020807) (lf 10470015004) (lf 4899020807) (lf 4899020807)) (lf 11745419407) (lf 16040730831) (lf 16712130791)) (node (node (lf 10182981059645553131524) (lf 109963377180726) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16711688361) (lf 9076798001593970114710) (lf 3244303)) (node (node (lf 122606352326811) (lf 136353804124246) (lf 122606352326811) (lf 122606352326811)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3440961)) (node (lf 127004935774343) (lf 1646665) (lf 136904835899561) (lf 3195245))) (node (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 12396576851988690042896) (lf 8255135803)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 14967070931) (lf 3227941)) (node (node (lf 6509830173) (lf 15772467302) (lf 6509830173) (lf 6509830173)) (lf 680003) (lf 55531981545509) (lf 3539273)) (node (lf 11879653543) (lf 8560226109437932765320) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 98965710602256) (lf 303109) (lf 303109)) (lf 1417261) (lf 1925327) (lf 131407143362735)) (node (node (lf 44533509529617) (lf 11274977320) (lf 44533509529617) (lf 44533509529617)) (lf 12550856883) (lf 5704933395) (lf 14093884496544365527102)) (node (node (lf 120409073885339) (lf 16644595832) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138605) (lf 53332690001999) (lf 3260721)) (node (lf 1351717) (lf 125907840311429) (lf 9076870068535266394278) (lf 3359067))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 15906480269) (lf 679987)) (node (node (lf 237587) (lf 117659824472116) (lf 237587) (lf 237587)) (lf 12819292327) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 103364831715482) (lf 15301640276) (lf 103364831715482) (lf 103364831715482)) (lf 69823350956063) (lf 123710025162911) (lf 3391803)) (node (lf 1026915284316102788) (lf 118211393167559) (lf 15638257893) (lf 3342691))) (node (node (node (lf 2751602697) (lf 100066161770526) (lf 2751602697) (lf 2751602697)) (lf 16040452239) (lf 13893165199) (lf 16577781943)) (node (node (lf 5838659603) (lf 125356540198966) (lf 5838659603) (lf 5838659603)) (lf 136352328220840) (lf 136904298930377) (lf 3375385)) (node (node (lf 122606218076303) (lf 126458870415456) (lf 122606218076303) (lf 122606218076303)) (lf 1581121) (lf 123709958062288) (lf 3195205)) (node (lf 819750800968704134) (lf 12101424440460528091144) (lf 15638012073) (lf 3342701))) (node (node (node (lf 112710479093893) (lf 13422362659) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766673) (lf 15101206735) (lf 16846119099)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 1126021967331868826) (lf 3211559)) (node (node (lf 87046201075363972919820304) (lf 16643981419) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1728707) (lf 13134550210374361710628) (lf 3260747)) (node (lf 11879653513) (lf 647245) (lf 15906676941) (lf 3449251)))) (node (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1679437) (lf 15906709713)) (node (node (lf 82209907429036952849055752) (lf 126455112319016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685058227) (lf 14698602707) (lf 8523817057)) (node (node (lf 837756402579759250) (lf 1597566) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 53332689936415) (lf 3277107)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 9076870067985174806694) (lf 3162463))) (node (node (node (lf 11208351879) (lf 10469670940) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 6376005711) (lf 2023635)) (node (node (lf 237573) (lf 12080472116) (lf 237573) (lf 237573)) (lf 12282405033) (lf 122610110881991) (lf 3416479)) (node (node (lf 1302559) (lf 16643981396) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 1004422578034032798) (lf 3277117)) (node (lf 30239321546759) (lf 127007083520135) (lf 16712016103) (lf 3506533))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 1712209) (lf 16712130777)) (node (node (lf 3691175943) (lf 138550679928886) (lf 3691175943) (lf 3691175943)) (lf 8254890043) (lf 136354476007624) (lf 3490073)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11806208975238779502624) (lf 1013431976446263456) (lf 3211591)) (node (lf 26940786663433) (lf 114912455614661) (lf 893035) (lf 3285391))) (node (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879653521) (lf 14027432137) (lf 14020088513050138345532)) (node (node (lf 188425) (lf 688195) (lf 188425) (lf 188425)) (lf 35738221912093) (lf 53332555767885) (lf 3424553)) (node (node (lf 106113677910161) (lf 1032299) (lf 106113677910161) (lf 106113677910161)) (lf 55530505183301) (lf 1044961022799544484) (lf 3211601)) (node (lf 876589) (lf 647235) (lf 15906480301) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c2338c5e50ce1 0x124c2594989874e 0x263640387ba9317 0x1b5c363878d096d) (w 0x202c3c6498f820a 0xaba4c9c7651323 0x1f1c398858d0c6a 0x1e443c986c10d86)) (q (w 0xe9c2d681c1096e 0x2656405872a8d83 0x201c40249978dae 0x266621a813a900b) (w 0x165a12bc2570129 0x1b5a4cdc6410c96 0x414259899d9322 0x14cc20e499f80b2))) (q (q (w 0x18dc25949a18a72 0x269614382ac9347 0x202c40449a781ce 0x26a60f982a29013) (w 0x13324d5c10f0265 0xedc263c4c70c7e 0x17d445d44cd8a6a 0x17d449b49ad918a)) (q (w 0x18ec34149af9282 0x23e40c1886a9363 0xd3410a49b392be 0x15942c449b5868e) (w 0x1e344058784936f 0x21a40c188f69373 0x20043b949bb92ba 0x1e6c3ef87d2937b)))) (q (q (q (w 0x26fe24485568fa7 0x1f9e36387e70c71 0x270632785c50cc5 0x1e42024c3bd0091) (w 0x27163e389c38fca 0x15ea4e3c8070f0d 0x1ecc3d849c98bea 0x272e1dd84ca8f63)) (q (w 0x8524e6c5a312a9 0x1cac15549cf84e6 0x274e244856093a3 0x1a2a4eac65112a5) (w 0x191c34249d78bea 0x1c343d3877893b3 0x3a4edc2090812 0xc6c34349dd877a))) (q (q (w 0x82435e870e93bf 0x278631a85768e1f 0xfca4f1c3270d0d 0x1c924f2c3f1085e) (w 0x245c00749e7900e 0x27a62fd868a922f 0x27ae3de87e50f11 0x1a2a4eec37513b9)) (q (w 0x1fdc3fa49ed8bde 0x27be40587c28feb 0x8224f8c67309ed 0x115430c470d8e1a) (w 0x27d6219862293e7 0x456251811509ed 0x18b24fbc27d0c55 0x1cb24fcc5fd04ea))))) (q (q (q (q (w 0xa1c39282ad0d7e 0x217642e800e93f7 0x1bf24fec3350555 0x1d3a392c725100e) (w 0x1e5237fc6ff0fee 0x27fe39984b90d8a 0x198a500c6770c99 0x1fdc3b44a038c9e)) (q (w 0x28163f786b28ed3 0x852503c0010e16 0x1dd2504c313064a 0x28162048001140a) (w 0x1dd2505c2870539 0x201c3b34a0d8fde 0x44c27b4a0f8f0e 0x284e14382aa9423))) (q (q (w 0x285618a83290429 0xd4a50bc19d0aed 0xd4e0af815905da 0x2d235dc6bd0d75) (w 0x18cc2b946bd852a 0x1afc3c387bb0956 0x193250dc7671433 0x1ecc3c94a1d852e)) (q (w 0x1932510c731143f 0x180c10a4a238ce6 0x1a1c3398675083a 0x1892301ca150d16) (w 0xe044734a258bde 0x17fc20e4a2791de 0xdd431586250896 0x18ac11686229453)))) (q (q (q (w 0x28b651084b69457 0x28be3118a2b0c09 0x28c612481ef03ad 0x12dc519ca21055d) (w 0x28d628c80e3050e 0x28de1e4844b0c55 0x1c0c51cc7b30ed9 0x23ea51ec3db1477)) (q (w 0x290634d8a3f8d52 0x250a370c6c50dc1 0x3440824a438d36 0x16cc51e81e6948b) (w 0x291e1c084aa947b 0x2524c0c31069 0x2742359c6b50d66 0x32452146b58d8e))) (q (q (w 0x934124836693a3 0x290e50783d8849b 0x189431584310c09 0x29362d983d89497) (w 0x18cc12d8a250ae5 0x1eec38184ab03d2 0x1db435f86c30f0e 0xb2c51f47bb8ece)) (q (w 0x56a512c69b118e 0x27445124a3f8222 0x293e02b8104944b 0x2946011842f0735) (w 0x2932500c49f1401 0xe0445d4a4d80ba 0xe044674a539166 0x1b143824a5591ae)))))) (q (q (q (q (q (w 0x295e3b781e90e0b 0x852399c6c50e65 0x1b143944a59839a 0x1ca650382088d8b) (w 0xaaa385c70b0411 0x1dd42044a078c6a 0xc2e18582148eeb 0xc8e19183110429)) (q (w 0x287252dc8f51072 0x7bc10a81d70cea 0x7be3158a2b0492 0x28ae4f186470545) (w 0x65c4638a5d864e 0x1b0c38181e70192 0x1742d983d90eda 0xe0430181cd1152))) (q (q (w 0x261c4c0896d109e 0x140c0dc83a106ea 0x297e1e083bb1262 0xaac165835b11f5) (w 0x7a40648637118e 0x1cac3c387030956 0x1db436386bf0d86 0x16cc1ec87650ece)) (q (w 0x74445488e100ba 0x1afe1c081b9039a 0x180c381c0c3109d 0xdd44c0896d0d7e) (w 0x297c4c383c10742 0x15f235fc3bb1262 0x29442bd472b8bea 0x260439581ef0bea)))) (q (q (q (w 0x1afc4c38663097a 0x163c023864f06ea 0x1afe1dd85910b26 0x20f23b6c98d0ecd) (w 0x263437e4a518186 0x298635188ac94bf 0xb3451286bf0192 0x1f943b54a63859e)) (q (w 0x2922533c6dd14cb 0x2c414c4a698192 0x29ae035813c8533 0x15f2536c2850545) (w 0x36c1584a6f8c02 0x28a4115868a94e3 0x19d420e82150bf6 0xad432685ed0ce6))) (q (q (w 0x164c2c7864f06ea 0xad60e883c10b22 0xad4514c4bd0cc5 0x13da15ac58f0c9e) (w 0x75c10882cb0532 0x223a539c673008e 0x5bc41c4a758d46 0xa7c3434a7782ea)) (q (w 0x19cc3268a7305a2 0x12fc31285fb083a 0xf042c9864f06ea 0x11c0eb82490426) (w 0x163c2c88a63056a 0xad64cb8104853f 0x163c327829f0cc5 0xa7e2c7864f1452))))) (q (q (q (q (w 0x225fc9c70db1 0x1afa356c6af0d5a 0x32446246af8d46 0x1abc47c82cb0d7f) (w 0x28a619f8a708d5f 0xa7e512829f0d5d 0x29a357c2cb11f1 0x30c4268179091a)) (q (w 0x924435892f1056 0xccc02e8057049e 0xb3447c88a703ae 0x1b0c39882b10596) (w 0x237c07184b50f26 0x124c02381b90742 0x5d435741798096 0x1e3436386d7020a))) (q (q (w 0x237c0bc80e3096a 0x254424983a10582 0x1f943804179853e 0x12d2363c6dd0d87) (w 0x5e435f4701933a 0x1e3651984b482f3 0x23e24cec0e3050e 0x37c0824a638d46)) (q (w 0x5e6512817894e7 0xac236dc7f70db5 0x28c431547f78666 0x180c066884e94f3) (w 0x7441608981118e 0x11c1ba86a314f2 0x13641dc83e30b26 0x163c32781790cc6)))) (q (q (q (w 0x29e253dc541053e 0xb2c47d4a79854a 0x22b4066883894fb 0x23240e882c10c06) (w 0x324455460391ea 0x180c16582c514ff 0xee453d8a7906ea 0x5e433184d907c6)) (q (w 0x11c2a0864f053e 0x250a0bcc5930b1e 0x23a40bc829f8d46 0xeec49943e382f2) (w 0x29e614f88e88c07 0x117c4d7819d1479 0x12f402e81ef0c4a 0x28d430189331242))) (q (q (w 0x225c46888b51286 0xb1451881d70426 0x198c1f182cf0596 0x11c0dc864f0742) (w 0x5e42c885930b1e 0x18dc15743e38cf6 0x28944a044bd896a 0x6742d981e68b23)) (q (w 0xf8c0bc85908c07 0xf8e087813682f3 0x22a22c8ca670209 0x2132512c8990a32) (w 0x202c3b24a358182 0x299e40586fa947b 0x29ee17982f10c99 0x14bc20489bd0f41))))))) (q (q (q (q (q (q (w 0x2561278094937b 0xacc540ca210969 0xc2e18b830a8567 0x24d218bc4931339) (w 0x135c3314a838192 0x250a543c64f150b 0xc5c4a14a898192 0xe8450184d312a6)) (q (w 0x9242698a36862f 0x231c16681d70cc6 0x23845438375062e 0x5e40dc804712c2) (w 0xc5e327858f0b26 0xc5c1608a89118d 0x7a451d83d8862f 0x15d22c7c05d0702))) (q (q (w 0xad453845938c6a 0x28ee19a8a3781b6 0x2a1e1e083b909b1 0x6da545c05d03d1) (w 0x18cc2c44a8d8452 0x30c41b4a8f896a 0x16e42b4859a9523 0x283c1ee4a938c9e)) (q (w 0x79638281e4941f 0x2a5624f85310989 0x132a54bc0ef122d 0xc2a2a9c4cf0aa6) (w 0x22d254cc31b12fa 0xc7410a4a9b94d2 0x20043ab4a9d861a 0x1dac4e184b48eaf)))) (q (q (q (w 0x270e40387c48ed7 0xf6254fc76d07b1 0x264c1ec476b8ed6 0x124c513876a9327) (w 0x15a42cb476b879e 0x1ecc3e4858c9543 0x12d415987930c6a 0x1e4e23e85608567)) (q (w 0x1efa551c5d31255 0x27ac2b94aa58f66 0x2a9e2f7868493d7 0x22c446089a110a9) (w 0x1f1e3f287c69343 0x157a3c3c9c30f0d 0x14d42af49c38a6e 0x120c2b04aa988ee))) (q (q (w 0x2ab6298855a9557 0x2482533ca670f85 0x18c434b4aaf8ba6 0x1ef63f287bc9563) (w 0x24a23f2c11105e9 0x1a12559c5b50b56 0x1a644a04ab58bea 0x2ae6046815e956f)) (q (w 0x2aee2e484890c55 0x166a35dc6bb0001 0x15a42db8abd8caa 0x2b0602d83dc957f) (w 0xaca561c69911c1 0x20c0534ac5874e 0x2b262b2858a958f 0x1d42565c2eb0c99))))) (q (q (q (q (w 0x7c09e47518ea6 0x2b3e2b2858c959b 0x8cc3454ad1874e 0x2a9655286de95a7) (w 0x28601c803f0141 0x1f0e3e18a3d07b1 0x28f62fb83910af5 0x2b5618f830f0429)) (q (w 0x1baa56bc5690b29 0x28343ac46eb8ea6 0x1602506c38f0812 0xe044b54ad98c86) (w 0x8c40db4adb925e 0x116c12b4add803e 0x25601f809484af 0x186222dc5ed0cf1))) (q (q (w 0xdd41e646198bd2 0xf2e1ba83ca879b 0xf222b5c3790ad5 0xdcc1cc43c986ea) (w 0x12961bb84a48733 0xe6a1cfc373073d 0xdcc1ce439b86e6 0x133626884cc873b)) (q (w 0x27ca302c5e70c09 0xbc414c46798bd2 0x17ce2ef85f28533 0x7220e5c1910395) (w 0x64c14741c98322 0xe3e1b5838e851f 0xed21d8c36d0761 0xdb41d943b586da)))) (q (q (q (w 0x183e2f0860e8767 0x18321c6c36b0719 0x178c2b3460d8bc2 0x6960c781a48acf) (w 0x1fda4f9c5a515a1 0x59c51d4ad181ce 0x163e2d9858e9477 0x235cc6b90001)) (q (w 0x1adc00046b18d62 0x1ade38382088003 0xa3a104c7090411 0x1c8414747078e3e) (w 0xa3e38e828e8e13 0xb9a38ec73505cd 0x1ce4173471f8e6e 0x1c863b8840885cf))) (q (q (w 0x102239ac7730811 0x1de420447378eee 0x10263bd84088e73 0x159a276c79709d9) (w 0x1fa431c45678f6e 0x1dce3f686388ee3 0x19c231cc7eb0c71 0x202c37446719006)) (q (w 0x1c76405871c8dd3 0x1c7a276c80b09d9 0x201c3b8471f900e 0x1b7e3d986de8ee3) (w 0x1b4a373c7530dcd 0x1ffc3a146d38ea6 0x1d4e3ff879e8e87 0x1ada3bbc7ff0fb1)))))) (q (q (q (q (q (w 0x1ffc14746b78ffe 0x1c863ff8720851f 0x1ac23bcc8010f9d 0x200410446b19002) (w 0x1cd640087348413 0x1d62377c7ef0ddd 0x1f7c37847598fde 0x1c5e3ef87168de3)) (q (w 0x23bdc7df0f01 0x1f7c39b40018fbe 0x1b463d386d08e6f 0x1d823adc7a70eb5) (w 0x1e9c35c47618f4e 0x1ce63d387388d73 0x1d0237ac74b0de9 0x1d2c38d47418e96))) (q (q (w 0x104e209800e8e37 0x3a1bbc377001d 0xda4007437386e6 0xdd61ba800e86d3) (w 0x3a1bcc379001d 0x1064007440d881a 0x1d2e449800e8833 0x3a3c0c901001d)) (q (w 0x246c007479791ca 0x1e9e48f800e8f3f 0x3a3d9c905001d 0x243c00747b7919a) (w 0x1f66484800e8f9f 0x3a3efc8b1001d 0x3420e400f903e 0x1e003841c801b)))) (q (q (q (w 0x159a005c00b0839 0x278414e441d832a 0x16c44934567833a 0x26342b347e98b6a) (w 0x3448b456793ce 0x1fae4bc80070016 0x1fb619980e70559 0xab23f7c6570b35)) (q (w 0xcfc4d347ff8e66 0x12242eb83f29003 0x87c21489da9007 0x201e2ba85770bbe) (w 0x202e45983a71179 0x207e4b683811261 0x224e49885af12d9 0x22c649b85af1241))) (q (q (w 0x233635386a1130d 0x22ea472c4770aad 0x15d2480c8b30b5e 0xe32482c7270f7a) (w 0x2b7409e49098eaa 0x125c24a8a04921f 0x164e2c982ac9237 0x1ca248fc69b1309)) (q (w 0x8520dec1bd0386 0x2a2136c27704da 0x65c56e81eb0096 0x354359427783b2) (w 0x18d4145880693c3 0x2b8632284ca95bf 0x1f92571c1c11591 0xd9c13686750526))))) (q (q (q (q (w 0x41415481e895cb 0x2ba606a8a0495cf 0xaac0cf828b0e51 0x63c0f14aeb83ce) (w 0x127c5084aed8322 0x2d2577c6730a76 0x43c14a84a101da 0x206446d826c95e3)) (q (w 0x1c143708ae695e7 0x2bd606f86ba95cf 0x2bde08280c70176 0x2be602a804d0d75) (w 0xab257dc0bb15ee 0x1c3c35d828b01aa 0x67c0cd81bf0376 0xab257ec1eb03d2))) (q (q (w 0x2c0606a8aff851a 0x2be65808af915f9 0x12aa57ec2bd11b9 0xd2c4364b0389f2) (w 0x18dc1564b0591c2 0x2c2633a8686960f 0x412585c0010da9 0x67c1c64b0d81b6)) (q (w 0x1632587c5730aea 0x2c4e2b28b118382 0x2c5629e853b0fd5 0x1e5a58bc0b70d71) (w 0x2c66003800b001a 0x79a56fc1db15bd 0x64c0c782af0202 0x40638287330322)))) (q (q (q (w 0x2c6e02e838107b9 0x1e9a58ec1bf055d 0x2c7e4c080070016 0x2c8603580630151) (w 0x20da563c05f158d 0x3640824b23857a 0x15d443f4b25809a 0x2782593c18f032a)) (q (w 0x36c15649e181be 0x41405f8af49653 0x1bac0a24af5816e 0xc1639d8304828b) (w 0x1bae06380bb0d65 0x1bca39dc32d06cd 0x245a595c1a50d72 0x245a563cb21158e))) (q (q (w 0x2a5a596c0ed01e6 0xdac25540f781ee 0x1bc0504a9786de 0x17c04180f30092) (w 0x2c8457287a7136a 0xc9c4c0882d091a 0x814133404995e2 0x364502405f83fe)) (q (w 0xa8c14882d48143 0x41401881e6965f 0x2cc638286e1009a 0x99c2f987790e25) (w 0x17ca599c21f084a 0x109459ac7210f9a 0x79a59bc5df043e 0xe3411e8b3980aa)))))))) (q (q (q (q (q (q (q (w 0x1f5438d875b04ce 0x15c421485f30fae 0x177c59a47d5843e 0x2cee4da8366966b) (w 0xf0c0054b3d8bfa 0x2d0610f8b34967f 0x1c425a1c19703cd 0x15e25a2c2670d6e)) (q (w 0x1c843be4b478032 0xdc4587472188de 0x11bc3bf87570e6a 0x18d40ed82aa8efb) (w 0x1ff439985730af2 0x13125a4c7f3131a 0x17ca5a5c6550776 0x1aec3ae4b4d843e))) (q (q (w 0x2d3e1b58019071a 0x2d343be85e3161d 0x11bc3bf87570ef2 0x4140ef82ae8efb) (w 0x2d1a5a8c6e10e66 0x37c3588b47833e 0x18d45a88b5381aa 0x1de45a68b27161e)) (q (w 0x1df43bf84050eae 0x1fcc4c687fd08de 0xdb41b58a4c8eaf 0x1e9438b805e8efb) (w 0x29b202fc52f137a 0x15d43b88b55832e 0x8ec1334b57931a 0x2d6e2f1857496b3)))) (q (q (q (w 0x2d762f482511411 0x26f25afc6350b19 0xaf447040a18142 0x8fc11e82b0937b) (w 0x6440c781e696c3 0x17c41c38a1896c7 0x2c2e58580ce8be3 0x2d9647082bd11f5)) (q (w 0x2b225b3c0330b19 0x2d425b4c241047a 0x1c4c14586b101be 0x1225b5c267168a) (w 0x24c4416884f02fe 0xc6c1514049930e 0x2d0c5b6c04910d6 0xac414280c301fe))) (q (q (w 0x2dac11f823d0556 0x2a5c58d88fb018e 0x1c144e38a390176 0x1ff43f987fb0e66) (w 0x2d0e12d8b650cba 0x15d45b7c7bd0ff1 0x21b25b8c5650cba 0x23ec06180498092)) (q (w 0x19743f98a190702 0x17a5b9c25b043e 0x100c1fe84071222 0xff65b988891686) (w 0x99c38980bb0d61 0x2d0e15e88d89223 0x2ec5024b7591e6 0x2c9454b84ab070e))))) (q (q (q (q (w 0x1fcc37089c7018e 0xaf44714b778ffa 0x2ddc102880696f3 0x18dc1458a9703c2) (w 0x271c4c681050c6a 0x1ff43f986e116a2 0x8165b280db0cba 0x2b245a681db16e1)) (q (w 0x2da4297860f07f6 0x2dde32e87f113de 0x11045bdc4470b11 0x1de43a9877716ee) (w 0x2da413387130e22 0x159432e87f113de 0x67c1c485768ea7 0x14bc3d1805f0d66))) (q (q (w 0xe265a68b4880bf 0x18d402f836b07f2 0x2c0415882ab01be 0x1c5c133823f047a) (w 0x14bc3d087a50ef2 0x1fcc4c687fd0e66 0x2d445a68b5280bf 0x2d14389828b0ef2)) (q (w 0x1c5e1fd840504ce 0xed45a683db161d 0x1aec3ae87630fae 0x1f523bbc1e1033e) (w 0x15d42bb81e700ba 0x37c31a87770f47 0x8f458082b10556 0x1ff43828733047e)))) (q (q (q (w 0x1fec51c87f3131a 0x101c38b47778cba 0x17c20283fb0eee 0x1fcc4c687fd0ea6) (w 0xf6c5a7405f8cba 0x1ac40cf80550af2 0x2d445a680df01aa 0x2d14389828b0ef2)) (q (w 0x1f5c1c4471784ce 0x67c1ed86bb169e 0x2c043fd8a3903c2 0x18d43d187fd0e66) (w 0x8f415882ab01be 0x100c2208717047e 0x28e402f83f707fe 0x1fec3998705131a))) (q (q (w 0x2d9432e87fd0fe6 0x4b4585405f9112 0xe2600c84eb025b 0x1b8c1c4810d0259) (w 0x2d4406a80190d66 0x15d42bc863506e2 0x1fcc3738b31131a 0x86c5b2865d0ffa)) (q (w 0x7f410f821d0432 0x222414d83fd00be 0x41405686ba80bf 0x2132086c1e1033e) (w 0x232a096c31b0632 0x1f542ba421d857a 0x18d402e81e10aee 0x1c145a8898d020a)))))) (q (q (q (q (q (w 0x19743fe87f30dc2 0x147c1028b6501b6 0x150c2a3805f0a2a 0x1aac352869f1112) (w 0xc60188b6680bf 0xfec102c0690135 0x8121c4c52f0102 0x1b3c1c483f70892)) (q (w 0x2bec35987a90d96 0x37c0638a970186 0x250c02b810501aa 0x1fcc37086d3138e) (w 0x22245b2865d0ffa 0x1972102c25f04c6 0x26c2168a190fe6 0x19721c4c3870da6))) (q (q (w 0x34c05083890ffa 0x15c08280c70286 0x1b7c3fd865c8713 0x238a1c4c38907fb) (w 0x19c050421d843a 0x34c04d80151616 0x1b4c59281050286 0xe2432e87fd0dc2)) (q (w 0x222414d8b75043a 0x1ff200ac20500ae 0x19e32e81050dc2 0x145428f801501b6) (w 0x150c02f8057040a 0x5634f86ab0a8e 0x17e5b980c71221 0x87c10c83410b25)))) (q (q (q (w 0x1d1c38a826703fa 0x1d0c38840a196c2 0x86414582670682 0x6fc15881e7055e) (w 0x2d8405086eb0206 0x4044a180fd152e 0x286382873302e6 0x78431a8b330ae9)) (q (w 0x1ccc0828b5116c2 0xe045b640d38dc2 0xa1431b81970956 0x8fc11e82ab03ce) (w 0x1ccc12d88fb00be 0x271c54b87fd0e0a 0x3fc061865d0fe6 0x1fcc4c680d301be))) (q (q (w 0xe3202fc65d0ffa 0x10945a641018842 0x1d7408085790287 0x40635986bb0fa2) (w 0x4041ff83f90ead 0x263402e805503c2 0x261a080c65d0fe6 0xaaa102c69f0d4a)) (q (w 0x1c54133823f14da 0x8640ed819f0d66 0x5fc59d421d832e 0xe264c0882d10da) (w 0x642f18b6b042e 0x8f459985790aea 0x261c18d821d03ce 0x1ccc34f825b11f6))))) (q (q (q (q (w 0x34c06a80df0e0a 0x1aac35287f3131a 0x1d5a216c65d0ffa 0x10b41ff83f90efa) (w 0x1fec51c805f0202 0x28406980d501be 0x1fcc4c6869f138e 0x1aac352865d0ffa)) (q (w 0x8045998b2680bf 0x263435286ab00be 0x2d5a02fc65d0fe6 0x25fc3ba870b0cde) (w 0x2af2080c12d0ade 0x24c44ba85c10776 0x79c2ba81b90ac6 0x2d8c4c688fb0202))) (q (q (w 0x183c50c8ae3094e 0x1acc3eb87e3169a 0x31c54b8afb0186 0x35406f8b63138e) (w 0x15942b94101820a 0x10b634f89428403 0x11b4232846b0202 0x17c02b826304be)) (q (w 0x27bc3d880a10a9e 0x1b8438289c7131a 0x1ff43f987f10ff6 0x1a943558b650cba) (w 0x1740f3405f8d3e 0x1ab40868b388143 0x11ba080c7cd0fae 0x1972086c40107f6)))) (q (q (q (w 0x34a232c6c30ff2 0x1ec4082854f00ae 0x1fcc3fd86e1131a 0x2d9406d865d0ffa) (w 0x1a7c00a805f02d2 0x15e200ac6ab0d4a 0x143202fc4270856 0x1acc3cd80bb016e)) (q (w 0x1ac2069c7750e6e 0x2d42235c0df01aa 0x18d42f1801915d2 0x2d0459385750af2) (w 0x1a2237cb3100be 0xed41ed44a78256 0x17f44da44eb871a 0x147e59e868a8a2b))) (q (q (w 0x14be15186470d0d 0xc6c4f645938636 0x1c3c3eb46cf8ae6 0x33a371c5df169a) (w 0x129a067c4f909f6 0x2dac359809b0d96 0x41405686d301be 0x12a45a744a78dc2)) (q (w 0x1c4c23582ae8dcf 0x11ae5a282670516 0x1d743b184f909d5 0x13ae35986bb0eea) (w 0x15ca375c54d0029 0x141458547118856 0x1b54067840909fe 0x35406f86bb0002))))))) (q (q (q (q (q (q (w 0x19743fe86e1020a 0x23ec2c98986819f 0x1b9c2bb46d5832e 0x41431a828d00ba) (w 0x17c59886e116a2 0xb9c3a083088e27 0x87c5a686e30fae 0x2d1c05f84e709ca)) (q (w 0x17c3fa80cf08de 0x79c15382a9047a 0x1fcc4c687130e0a 0xe22067c65d0ffa) (w 0x129c10b89870636 0xf6c09584450136 0x12a43738b0b08c2 0x1acc3e88b4d0af2))) (q (q (w 0x1b4c4bf825b0536 0x36c06a805f1662 0x1c140f3823d0e26 0x2d343e9850c8257) (w 0x4ac0638b47017e 0x25fc14d80cf0802 0x23ec02f87fb1472 0x19743fe87f3131a)) (q (w 0xd040fe8b6a819f 0x15d431a82ab047e 0x40808749169a 0x33c02a805703be) (w 0x17c38980d501b6 0x1b843828b31131a 0x19743fe87f30e66 0x25fc37586d516ca)))) (q (q (q (w 0x222448e80150d3e 0x2d342bc40158d3e 0x33e2f7868280bf 0xf6a00ac6ab0029) (w 0x177c5ad410180ba 0x77e01183728257 0xaea00ac6a50029 0x1a7c4b642e783a2)) (q (w 0x11160268a728713 0xe2200bc01703cd 0x1a7c47d4015802a 0x129e36181e888df) (w 0x2382273c2bd08dd 0x28e43fd450d8d3e 0x1aac273850c8dab 0x143634f893089cf))) (q (q (w 0xdac1b886cf1231 0x1b8e23083b48d9f 0x29c1b382530429 0xaf429788de84a7) (w 0x11940f546eb825a 0x854042879e88cb 0xa8c4be8293052a 0x9dc05380a900de)) (q (w 0x61424682811642 0x12c096884d1056 0x5ec093427780ae 0x6dc09d813d000a) (w 0x17f433a867315ba 0x1c4e34589e30b26 0x1c4a38bc26f0429 0x174286827703b2))))) (q (q (q (q (w 0x4b432e87fd0e0a 0x1c4c34f884e8e27 0x178c38e870a8e27 0xc242f985730c5e) (w 0x66c0dd82a70216 0x7ac0f480db0952 0x1f443898ae7020a 0x435986e50e7e)) (q (w 0x2ec576846f0d9e 0x1c144c68445018e 0x1ff43f987f10dc2 0x140c27c84e70cba) (w 0x1aac216850109fe 0x2cba085c0150536 0x29dc47c8327121e 0x42a153c17502c2))) (q (q (w 0x23d458c410b8a9a 0x11be355846e8613 0x261a273c1970af1 0x153623281970a5e) (w 0x15362a6831b130d 0x108621084251431 0x109635586a511f1 0x614246828104a5)) (q (w 0x20b44c086750bfa 0x9dc343868b109e 0x15c025812d1262 0x19743fe87050186) (w 0x54352869f0a9a 0x1b8a129c46f085a 0x2c6c1ec87630382 0x28e42228afb03d2)))) (q (q (q (w 0x1ff43fd86e10e0a 0x164c37589190cba 0x11940cb818f0d4a 0x94c02e83810186) (w 0x94e00a842d08de 0x9de0ec86a5054d 0x108423080351409 0x2c6c1ec8495092e)) (q (w 0x271c51c81e90956 0x1ff43f987fb0e0a 0x20b2153c38100ba 0x1a7c024854d8502) (w 0x5cc0b4816f0d4a 0x177c153404984ee 0x1fcc4e38a19152e 0x63c0cf865d0702))) (q (q (w 0x10b4024805d08ca 0x56085801504a6 0x1262ef85e30ae5 0x1172085c0db055d) (w 0x22423d86110782 0x341ba42538a7a 0x1bc2fe823884ef 0x5600a838880df)) (q (w 0xa9e1b385150c59 0x5600a85b10711 0x119612e82610e19 0x145630981d10b2d) (w 0x34003800b0f65 0x1a7c4a9462f929a 0x165200ac0150d9f 0x12aa371c4cf0c92)))))) (q (q (q (q (q (w 0x131c24883a11486 0x24fc26f83810992 0x12542554491925a 0x1bae35189848dcb) (w 0x1c7600a871391ee 0xf7239fca6703d1 0x26123a0c6dd14ca 0x140449f4743802a)) (q (w 0xe841c283d88e8f 0x35406f84cf0d66 0x297c0f3474981a2 0x1d4e2b281c10aee) (w 0x276a3abc69b0e85 0x1d2413182af0516 0x26543618a6503d2 0x102457a86d70dba))) (q (q (w 0x212c41485050eea 0x9640bd817f0372 0x9bc048861506ce 0x26d410a87eb0476) (w 0x18ec32286750ce6 0x1a2c34385fb0bfa 0x24544bc8977110a 0x1a1a11dc05d0b66)) (q (w 0x16cc24845058ce6 0x1d26496805d12d2 0x7045718a6703cd 0x19541518971032e) (w 0x25a42d987490c82 0x1d26068892d00ba 0xac41568b6115bd 0x1b6436b898d132a)))) (q (q (q (w 0x1a443468749020a 0x16cc48a88850a82 0x21a457e823b00ba 0x1d0c28e85130a42) (w 0x1d5c4c1831b0a1e 0x25a44a7871d125a 0x17f43454777802a 0x147e0bf851e8ef3)) (q (w 0x2be41ee837f0811 0x1b744ca86c314ca 0x1a343a481050dae 0x25dc44285410d22) (w 0x1744b485b3122a 0x144c28e850f125a 0x2bf411d87770a86 0x1474289852110d2))) (q (q (w 0x25a4496894f0a1e 0x1d5c4c1831b0e86 0x13aa289c0150e3a 0xbc0e08427070a) (w 0x28a458083dd07b6 0x1ba44ca8a65028e 0x36c08286d70dba 0xbe02e85b3067e)) (q (w 0xd9c27d817b1095 0x10ec58a89b50476 0x9bc33985fb0fd6 0x19d434585fd042a) (w 0xba11dc9790d0e 0x10ec11d88690a92 0x1a1c2fd86730fd6 0x24544bb88850d16))))) (q (q (q (q (w 0x7040f3402f929e 0x1da458d893e8477 0x109e2d9854f0f5a 0x1a5c36887e10c19) (w 0x7040dd863100fe 0x51c51482ad005a 0x1b5c37489951012 0xb619f80db020a)) (q (w 0xa04016851f10d1 0x109c23684611052 0x144c15e88dd005e 0x1d0c3ab89830636) (w 0x25a44bc892d00ba 0xac2016c71d002a 0x19cc3f5402f856a 0x26d42fe80730d0a))) (q (q (w 0xa044bc898306ce 0xce4386407382fe 0xedc23a845c80ff 0x8543f586150122) (w 0x17ec2fe86750ce6 0x51e4bc868b0d0e 0x265415acb070955 0x41436c86d7138e)) (q (w 0x21a418d8146884f 0xd9a275c50f0a42 0x260a27dc28102fe 0x26144a7869b09d6) (w 0x12340bf82a689d7 0x5427542a78502 0x1632275c02d0e3a 0x15942d38ae30886)))) (q (q (q (w 0xcec39445138382 0x42c158828b051a 0x87c2ba451d81b6 0x263428e819b03c6) (w 0x1f2c3e287330e0a 0xa4c01182a28a3b 0x17f42fd8215073e 0x18ac31683ef0c26)) (q (w 0x29a28fc5c10776 0x61410a87eb0116 0x17f42fd86750ce6 0x140c34586871096) (w 0xec2281c28112f2 0x2bec289858d0ec6 0x1ed43d586e113de 0x1632290c1c10aca))) (q (q (w 0x1c841d884210f8a 0x1e0c08687630aca 0x5fc03980a8821b 0x10ec289851d10d2) (w 0xa0448a8977110a 0x7042b289830636 0x43405d86ba80e7 0x140c290854f00e6)) (q (w 0xc6c28f89710382 0x221449f869b1306 0x25a448a897912ee 0x253c2758afd079e) (w 0x13402a804b0e86 0x20a4246871d0502 0x156016801500ae 0x3e405481510145))))))))) (q (q (q (q (q (q (q (q (w 0x140018021099e 0x10cc3f5839f093e 0xfbc315862d0c22 0x169c4b886550776) (w 0xa0424680550b42 0x25a402580571052 0x1c740168afd054a 0x131a039c015129e)) (q (w 0x265c51440a38742 0x94410a410d820a 0x190c33a859b0b2a 0x5fe34586870bfa) (w 0x25e432a85c10776 0x36c08643b18636 0x4340a38868821b 0xc6c1d889710382))) (q (q (w 0x51e4a7869b1306 0x1a6c4c1831b02fd 0x1cc0a343b18776 0xb438e801515fa) (w 0xc6c28f40738e86 0x169c4b8869b1306 0x20a4140848d00aa 0x25a44bc804b00ae)) (q (w 0x253c38e802d0e86 0x11fc3f54055802a 0x17041d8414788ea 0x260a1d8c9790caa) (w 0xc6c4f444eb8d36 0x21a458a869b1306 0xec44b881c1021a 0xb40398afd00aa)))) (q (q (q (w 0x1d0c00a894f0e3a 0x2bac35c807e805b 0x7a40f3825f033e 0x2cb202ac7330e0a) (w 0x15043a3849114d6 0x1faa039c31912d2 0x260c577807f93d2 0xc6432a825300e6)) (q (w 0x1cc32082a284bf 0x1bc4da40738632 0x65c039898306ce 0x25e412f89710ea6) (w 0xe042d982810632 0x1be4b4892d127e 0x121c05281570265 0x1740378b1500e2))) (q (q (w 0x1be1408319125a 0xa04037848d158d 0x21a457e882915e2 0x5a40b9884b11ee) (w 0xb40b0816f02ea 0x24c200ac015129e 0x19d4342402d8d46 0x1ce4cb8b0080df)) (q (w 0x174473805d0059 0x97e309859c82af 0x23821d8c6a312d9 0x12fc25544878d46) (w 0x140e34d88fa8923 0x23220efc00b03bd 0x54160851d890e 0x148639987ca8a3f))))) (q (q (q (q (w 0x278435980730209 0x1b844f0810480e7 0x67c0cd87cb0e16 0x1b4624a8b028a87) (w 0x119423084670e72 0x1b0c53281e91636 0x16cc36c86dd138e 0x118458d46e98702)) (q (w 0x2b9c3a9876f076a 0x1c2c1ad819b0b1e 0x31c57b89e10ec6 0x1ba63748105088a) (w 0xcc419783810b66 0x1f041ad8ae68e3b 0x247438e435b8092 0x16cc19a835b1112))) (q (q (w 0x50c58d435b8702 0x1cbc4c68a650ae6 0x1c2c14582ab0e5a 0x1d4c0cf80730fa2) (w 0x37c1c085b30aca 0x1ad437d4143805e 0x1c2c0f4828b0d6b 0x67c039819b0286)) (q (w 0x37c1c085b30ea6 0x1bfc1af4143805e 0x97418381e90dff 0x1cc39e81430406) (w 0x16cc3a9819f0336 0x1ce01780df0702 0x2c7c54386110dc5 0x2bc42df89e90cc6)))) (q (q (q (w 0x21b44ba8aef064e 0x1aa40398987109e 0x30c328829b0a82 0x1a8c01780db01a2) (w 0x297448c471d86b6 0x79c54b81970a02 0x1dbc3b38705138e 0x30c2d9877d1076)) (q (w 0x1d8c56483b48e43 0x27bc51c8af707b2 0x1f043dc87bf0dc2 0x1c7420185e10092) (w 0xbc06f83810b66 0x15da1adc72106b6 0x63c0ca8b6314be 0x11940cd81ea8807))) (q (q (w 0xed43af87610412 0x299458d83d908c2 0xaa408286dd0d86 0x16cc1c08403065e) (w 0x1c760df81bb0382 0x19cc390c00d163d 0x26040bf89e30782 0x1c8239cc32713d2)) (q (w 0x16fc39c47219302 0x1a8c4c3884f12ea 0x70406186510d52 0x16cc1c0840306b6) (w 0xf04371402d805a 0xb41d8435b8c22 0xf040bf402d802a 0xec647a86510b7e)))))) (q (q (q (q (q (w 0x23c43a9854315c5 0xce419e868f0762 0x16cc47988e310ea 0x23e457789e90612) (w 0xec606188390d36 0xd6e32885bf06b5 0x1c1402a821d03d1 0x182c57187cb0e66)) (q (w 0x23c43a981430336 0x34406a80df06b6 0x27a418483b1005e 0x216447c832715de) (w 0x21d447d810d0d36 0x23bc2d988f311c6 0x15da02ac0c31072 0x1d7c2b182090336))) (q (q (w 0x11841d083b50b36 0x26345328b1b07b2 0xaa408286d90dba 0x7040dc85b30672) (w 0xc220a1c1bf0376 0x27a40bf86730782 0x140447c832713c6 0x8762df88f50ca2)) (q (w 0xd6c42c8aef0611 0x27a421380d101b6 0x87434d88f9064e 0x23c42df88fb0286) (w 0x30c41c80550382 0x21d447988e7144e 0x194453c802d11de 0xb628f8157002a)))) (q (q (q (w 0x2d3427c8a1b1499 0x1d8c3eb8409076a 0x28da02ac5b30702 0xcc437441438666) (w 0xe042d98403065e 0x7a41308aea8553 0x2c6c3b787330e0a 0xe042d9840308c2)) (q (w 0x119c3d7854e86b7 0x293402a8a6509fe 0x1d8c1c083b50b1e 0x2c6c12e8a5680ab) (w 0x16cc02a846106b6 0x15601780df01aa 0x1b740cf86c303cd 0x37c02a8af70d76))) (q (q (w 0xaa4039802f01aa 0x16cc20180c30d52 0x76c02f40558702 0x65c17b852e80bf) (w 0x263402f81eb06be 0x1dbc3b387510e0a 0x1aa41fb84611636 0x153a02fc5b30702)) (q (w 0x2c0a039c4ff08ce 0x1ebc03984091236 0x29343b38a65138e 0x1d8c3eb805f076a) (w 0x16cc20180c715ee 0x1c740df81c10702 0x246a02fc29b00aa 0x152423084ab018e))))) (q (q (q (q (w 0x29943d683dd00e6 0x1b6436e86db138e 0x100c02a81bf00be 0x24744c383810b66) (w 0x143c14d893112fe 0x156351896d0d52 0xc2202fc32713d1 0xad2039c53b0a7a)) (q (w 0x23c44e38995043a 0x4140e086d90dae 0x216406d810d067e 0x1a6c47c805f00e6) (w 0x289c061883911f6 0x147c0168a7900aa 0x1632016c157002a 0x169c2b281c10e7e))) (q (q (w 0x55e363810480ab 0x9e438b421d83d2 0xad634d89408553 0xb600a82cb0059) (w 0x7a4571824108d5 0x1d94399870513de 0x5d447d435b8ede 0x100e4c685728763)) (q (w 0x13fc58d8b350ece 0xe042d9854b09f2 0xd6e0e0835a884f 0x181c255878715c5) (w 0xe841d5845d1236 0xd6c58d8a4d08ce 0x1d4c0cf819b084e 0x11ec12988f10aca)))) (q (q (q (w 0x1cc184843b0112 0x1a6c47c8aef00be 0x23cc471887514ee 0x5d440d816910b2) (w 0x1741c085b302e6 0x23a416088c90762 0xb2c0ba88ef11ce 0x9da016c015005a)) (q (w 0x75a039c3b7077a 0x9462cd859504a2 0x15aa13bc48d07e5 0x741f5435b8bd6) (w 0xe7c1f5401d87e6 0x109e06882b08763 0x18c1c9848107d9 0xe4e4f1883680c7))) (q (q (w 0x198a233c2f7154d 0x1354328846b8ba6 0xb600a802d08f7 0x29613880870149) (w 0x23ac240c6a312a5 0x30c420451f805a 0x54165851e8a87 0x152606d87f6802b)) (q (w 0x157a18bc3170b2d 0x153e29c854b88e6 0x1a0a2b5c4530799 0x187c341458f8bea) (w 0x1b8e1c083d88d8f 0x17dc31646e9874e 0x2c003874a8e2f 0x39c4c5471d801a))))))) (q (q (q (q (q (q (w 0x22542d4889e8e73 0x1ab43aa838e8e7f 0x17e40d8857c8e87 0x16540bc85968e8f) (w 0x1d262b4857c82f3 0x193c2dc856902f1 0x12dc4e285888eab 0x1d864e2858c8eaf)) (q (w 0x1da64c889ef151d 0x4d23bbc4890c59 0x155a09ac15302aa 0x157a0a9c53508e6) (w 0x1df626881558912 0x20723c3c0e30969 0x123c1eb87a380b2 0x1eae1b5836d08be))) (q (q (w 0x61c3d1c7a30209 0x26543f847ad82c2 0x1ec6060883a8f5f 0x23fa3dac0c911fd) (w 0x1f4641d87bf8186 0x45627884f5022a 0x20ea3e9c5cd0cc5 0x44c3e847d58186)) (q (w 0x13c427984c901f2 0x2a5a08ac1150ca2 0x36c2808105097e 0x44c4f1885b1232) (w 0x1740ba80c31076 0x134c47e890711fe 0x238c448811509aa 0x1ed445782cb059a)))) (q (q (q (w 0x247208ac4f51196 0x1a6c48344bf8d3a 0x1f8635188e28fa3 0x22ba3fac501152d) (w 0x1fe616587f78192 0x216a488c2cd1121 0x1fb44a6c83b0226 0x22ba3f6c2870182)) (q (w 0x17444887ed059a 0x1ccc0718175020a 0x23f43c387950dc2 0x22ba3f6c36d06de) (w 0x1a1c18d83210f62 0x1fb627a87ed11c6 0xa1c3b886671239 0xdbc3c3878f06e2))) (q (q (w 0x5bc4a6499786da 0x174448416982d2 0x1b840b7c2cd020a 0xdb41b787870f2a) (w 0x22bc0b480e311fa 0x240c3f68919132e 0x157422f83d682d3 0x5bc448816100ba)) (q (w 0x1fb61b5836d059a 0x1fb24a6c45f0ab9 0x1e5437080e309e2 0xdbc3c3879114ca) (w 0x22ba3f6c90706da 0x5a43f689978f6a 0x26fa0b4c90311fa 0x1fda3f6c4f109ae))))) (q (q (q (q (w 0x30c48c883b13c6 0x1e3c4e388ff0fea 0x5a43f689070f0e 0x240c27a836f06da) (w 0x2434588889082d3 0xdb42d085bf0baa 0x1fd23f6c7c706e2 0x1fb63f688ff0f12)) (q (w 0x456465811502d1 0x5a61b7836d0f0d 0x2a5a50cc2cb115d 0x1a7c48e45098a12) (w 0x28de34c891c9437 0x20ec4f18a439232 0x295e47f84f50186 0x297e4c887f10cb9))) (q (q (w 0x28de08a8a371229 0x29ae24484d10aad 0x1ec2536c7871205 0x28dc48c86870642) (w 0x245452b88af09ea 0x36c42d4a37822a 0x29ce50d890694af 0x157253bc6a11239)) (q (w 0x122447e4a8f891e 0x2a9e53b8914952f 0x45651b88e3022a 0x57a51bc3b90b29) (w 0x5143ca4abd8122 0x5161b7836d0972 0x2b1e006800706d1 0x11440af4adf88ee)))) (q (q (q (w 0x2dbc2bb44518abe 0x2b9e44885b10cba 0x6d236ac6d50cb9 0x143c2ae4ae98466) (w 0xc843454aeb8962 0x272e32a89ca95eb 0x2bde1b8836d1621 0x2b7a57cc3210d0d)) (q (w 0x297c3c34adf8906 0xa544f1812495f7 0x45415186470526 0xb2457342958636) (w 0x65c1b8836b1216 0x2af629c8abc95cf 0xc6c14a89d715cd 0x741d842959486))) (q (q (w 0x122426885fb0763 0xa544cb4ae78eee 0x2c0e19682ac852b 0x238a3d5c7ab152d) (w 0x1ffc3ca4a9794ee 0xa5614a8a968fff 0x241c585c6a31239 0x2c2e58588e2961f)) (q (w 0x2c461b8836b142d 0x158429c8431000d 0x2c6619387f6962b 0x156a58fc2e9024a) (w 0x2b341514b15962a 0x1ccc1568287115e 0x240c07181690f2a 0x49c0be8b1509a6)))))) (q (q (q (q (q (w 0x1a1c48e8675066a 0x2c5658f89130d16 0x2c5409282f30d0d 0x23fc5858907163e) (w 0xa5448a81151196 0x278a179c8e306d2 0xa6417881250c8e 0x265a178c11505e6)) (q (w 0x245417882f38596 0x30445742f1852a 0x2c2e41d82cb06d3 0x39c29581670289) (w 0x1efc41d810f10b6 0x323dfc335020e 0x134c264853513d2 0x2cc48987bf1206))) (q (q (w 0x1a8c48347bf815e 0x238a3dfc91d0f7e 0x2c2e31d87bf1616 0x1cb258ac2871651) (w 0xdc41b78b150ee2 0x43c42d833f050e 0x238c16588af1616 0x18ec332891d0f7e)) (q (w 0x2c643ea47bf8d0e 0x232c17887bf11fe 0xbc614a8915022a 0x2bda3dfc25b03f1) (w 0xa1c4574b0b8b5a 0x1fe44714b198ee2 0x1fda58fc6a90ff3 0x241a590c891059a)))) (q (q (q (w 0x245447f8919163e 0x2b7a58fc2f1052a 0x1a744714adf9226 0x1f2451c8a4c964b) (w 0x238c1658b18964f 0xdc41b787c50d3a 0x12fc4714b198cce 0x2c6457b8891059e)) (q (w 0x22bc081816e897f 0x1dc4532828707b2 0x1e543c787910dc2 0x240c47e84b101c6) (w 0xdbc1b684d309ae 0x198c333837106d6 0x12fc486864f0b7e 0x16fc33144bf8a1e))) (q (q (w 0x2c92598c64f1633 0x2cce4578b258596 0x12e2501c5b91405 0x134c5364b3981c6) (w 0x2ce2536c36f06da 0x2c5259cc36f06da 0x14dc42d8b15867e 0x287c3998b391206)) (q (w 0xdbc14386390ee6 0x2cee287866706e2 0x6242ae4b3d9666 0xdbc14386389683) (w 0x287c599866706e2 0x2cf456f85568c73 0xbc448c863914da 0x24544658b1f022a))))) (q (q (q (q (w 0x171c3314115852a 0x45608a891c852b 0x1322178c5bf1219 0x2a31cc4c5008a) (w 0x244c2ab848308ee 0x134c3288639093e 0x247448c85a1097e 0xbc225fc8cb022a)) (q (w 0x241a178c9ef15ee 0x246446584bf0fda 0x134c0168906897f 0x1a12016c7f7095a) (w 0xc9c34447ed85d2 0x191424f87ed024a 0x15cc31c88af0bde 0xdac485802d1622))) (q (q (w 0x1684328800906e2 0x216a3f6c5c71122 0x70429b891d1452 0x1fe635187f88fef) (w 0x1fb43fb8907123a 0x1f2c3e28733131a 0x17542d0889115ee 0x12fc47f85bf121a)) (q (w 0x241a25fc1151196 0x198c26982cf0fc2 0x1f0c58547ed8ca2 0x1fde32886628f87) (w 0x198a536c5ad1221 0x29b447e8af789aa 0x1743e14a6d8ca2 0xb3426a889111fa)))) (q (q (q (w 0xdb44cb8a6d0cc6 0x12fc32888cb06d6 0x265e4f4839a8f87 0x20ec0e9857b142a) (w 0x30c55f85690bea 0x1fb444885b31216 0xf1c0018913123a 0x198c26a88fd11fe)) (q (w 0x127c00547ed8ca2 0x279426584c7089a 0x10c32884d507e6 0x1f4448e49e58072) (w 0x2464328866309a6 0x134c33147d18fda 0xb459047ed8ca2 0x29b62b487f711fe))) (q (q (w 0x1fd40cb872b1231 0x1d9c38289c703ce 0xb402e83d90ede 0xdac1b687f711fe) (w 0x241c328859b0372 0x279444888fd0fda 0x1f44536859b039e 0x12fc3e1890d078e)) (q (w 0xb632881151226 0x238a0e7c17d0ab5 0x5840c481450666 0x1ed4599414581ce) (w 0x1f0e2a084d8897f 0x40c0b8847107ad 0x1dec165816f11c6 0x12ac061850b0f36)))))))) (q (q (q (q (q (q (q (w 0xffc1b687b5115e 0x10141fc836b06de 0x271c3ca86e101c6 0x5a43c88a650f1e) (w 0x23fc25f87c30207 0x241a1fcc8fd1206 0xfe426b88ff0ff2 0x232c0168b31123a)) (q (w 0x1f1c585891087f3 0x5a406488af0f22 0x241c26b88fd11fe 0x1016150857c87ff) (w 0x278c3ea44bf8d0a 0x2a3bdc6630c76 0x1584278844d0906 0x16408247b58ab6))) (q (q (w 0x5840c087a28f87 0x1e1c3ca86e10f6a 0xdbc489836d01c6 0x13c40a281208f47) (w 0x41e42d81070a1e 0x299408387ab0aad 0x1e8c3da87870f22 0x241b7891306da)) (q (w 0x240c48683ff120e 0x1ed408389be828b 0xffc48380091226 0x240c0a288fd121a) (w 0x122459d855e820f 0x1a7447181831432 0x174c3bd88fe8f47 0x1cc450f81688ef7)))) (q (q (q (w 0x22bc14380e3055a 0x24643bd83351196 0x51447e81070f46 0xfe4486890707fe) (w 0x232c08a802d1206 0x2c278855a8ef7 0x1e8e0c1854f0f26 0x244c3d1877b11c5)) (q (w 0xffc0a288fd020e 0x240c1fc890d120e 0x24744658115005a 0x22440e0899c820f) (w 0xdb416582cf115e 0x240c48e87e106de 0xfe448688cb005a 0x2ae410a402d820e))) (q (q (w 0x133a083c913136a 0x13d409241458786 0x7d415143c38cea 0xb450d891483eb) (w 0xffe0168aa687f3 0xffc47189df06d1 0x45400483c31076 0x11644fb889086d3)) (q (w 0x15cc00585a10b62 0x27a42ae890b09e2 0xdac48987ab13ae 0x1a2c2f7818906e2) (w 0x299453b88e30642 0x1e1c3c78791131a 0x4541b7836d06d2 0x241c465802d122a))))) (q (q (q (q (w 0x10c459f436987f2 0x14dc079855d099e 0x191433a84f5024e 0x1a2c34380090c76) (w 0xffe48981890642 0x13d627885370241 0x1574345862106cd 0x4940c182e905da)) (q (w 0xc7c34341218242 0x3cc0c1811b020e 0x47c1748686820f 0xf0c09081070ef7) (w 0x2a5c1ff800909ea 0xb448a83691206 0x290c1fc8907022a 0x4da016c02d122a))) (q (q (w 0x2a5c083c1890632 0x30c41d80c9115e 0x1eb208ac02d11fe 0x2b7a090c17d14ae) (w 0x16c432e43698016 0xfe60058ac68787 0xda2037c5f500dd 0xfe21b4c4771226)) (q (w 0x1ccc51443f99226 0x13d629889f087ff 0x1e8e298853507f1 0x1eae07389ff1001) (w 0x1eb632a83bb0b39 0x19443dac5d50cc5 0x2ce407187fe8fa3 0x1f4416847d5850e)))) (q (q (q (w 0x247419a87d51206 0x45448a829b06ae 0x1ec23eac50f1196 0x15843ea88e30312) (w 0x15c44847b18aae 0x20ec0c3881d059a 0x38c1b680c3131e 0x5bc47e47d582c2)) (q (w 0x15843ea88fe82df 0xbc62d082f08fab 0xbc436b85d302dd 0xb3406d81671122) (w 0x194429b866310b6 0xb2c47187d51206 0x2c2c486416f8a1e 0xbc62e985bf11fa))) (q (q (w 0x1ec4457816f0aad 0x5be08a89151196 0x216a3d8c3350559 0xdb4299891d0f56) (w 0x156a3d5c50f06de 0x232c284883b0242 0x1d9c4e3876f0dc2 0xdac0b7845f07ae)) (q (w 0x23f447f805d06da 0x1b1a090c16f0912 0x5bc33183690ce6 0x45448a81211232) (w 0xb427b83688243 0x48431d863f005b 0xbc4331412182de 0xac40e0890d0c9e)))))) (q (q (q (q (q (w 0x1e543c887330f8e 0x216c073833f0972 0x240c1fc8533123a 0x48428787a3089a) (w 0x2454465836f06da 0x22ba090c16f022a 0x2452178c2cd0f56 0x48444881150f6a)) (q (w 0x18ec016816e86d3 0xfe2016c3690c7e 0x240c016844d05e2 0x48444883690ca2) (w 0x5bc08a89151196 0x2472016c16f0906 0x3244578919164a 0x48608a891511fe))) (q (q (w 0x23f4090867b0205 0x134c26b890311fe 0x150408a8915005a 0x40e587802d9196) (w 0x40e08182f311c5 0x29ca08ac32713ad 0xb60818915005a 0x176a081c6150c49)) (q (w 0x168c2b9412183b2 0x13220b7c37106d6 0x297c25a42f1893e 0x2532179c36f06da) (w 0x196415d43698a1e 0x33e067857286df 0xb21ebc2310369 0x10cc1cf43f9857a)))) (q (q (q (w 0xaba25cc3eb003a 0x343c044c99346 0x13de49e800b000e 0x1892134c269139d) (w 0x1a2c50a861304d6 0x115401d83cc8a13 0xf6231fc3eb07ea 0x7764f983a703ba)) (q (w 0x10ae21584e30811 0x6d2363c6571439 0x15ec11781b58046 0x1a0c32187a38afa) (w 0x20e23d5c5f513ae 0x127c27a47b5864e 0x11cc23e800a89eb 0x1f564d182ac88e7))) (q (q (w 0x1f864c8899501c6 0x264415780350969 0x3a43fe87f10e66 0xe8413b88148feb) (w 0x79c2c682650096 0x1cbc36187c715da 0x222444089fd0b4e 0x6442e986630c9e)) (q (w 0x21d40ca818f0326 0x21bc16088730596 0x14644444277859a 0x1cc450f87f99316) (w 0x21e443d80e3055e 0x9dc26b84d510fa 0x64c0c882c110e6 0x1cc450f898a84ef))))) (q (q (q (q (w 0x2056354887c9003 0x28240ec5d310ed 0x15da050c18f0322 0x1a7c444485b8702) (w 0x23f634c88889197 0x2222485c1d11541 0xaf443a890d8d42 0x1d22488c2c1110a)) (q (w 0x22040d689138bea 0x16842d785a910fe 0x268e4fe8888933b 0x64432e87af055d) (w 0x30c41847af8326 0x16d443749cf93c6 0x1634440499d933a 0x14dc26383a10776))) (q (q (w 0x27bc43d885109a2 0x1fc406880e301b6 0x6540c8865d0f5e 0x21ba3d7c91110e6) (w 0x1c1405089e58592 0x1ebc43b865d0ffa 0x2792050c90d10ea 0x9bc3bb47af8b62)) (q (w 0x19d42be81b1042a 0x220c2fa86850c86 0x168448688750636 0x2676050899d10ee) (w 0x2844ce87af10fd 0x2212050c90d10ea 0x21fa3d7c0a10596 0x21bc43b85b313ae)))) (q (q (q (w 0x24360508885059a 0x21fc4cec63b1569 0x243426b82770cc6 0x243605088850b42) (w 0x198c43f863d0e55 0x243415084d704ee 0x9de05088850b42 0x16cc440891310fd)) (q (w 0xa8413b88770b5a 0x1684166886f121a 0x268a13bc0a1110a 0x79c37d887f932a) (w 0x63c0c98191121b 0x21d4166886f04ee 0x221448888730f5e 0x18ec4e747af8142))) (q (q (w 0x21dc26b866310f2 0xb3443787af00ba 0x22123d7c0a1110a 0x1ebe3d780a10ba6) (w 0x1bec4ca81931345 0x1ebc43b805d03ce 0x21cc0c7819104ee 0xb2c43a42779222)) (q (w 0x9de050888504ee 0x221413b82cd10dd 0x28cc25940a18142 0x2843fc887c84ef) (w 0x21e4488887301c6 0x38c1578731143e 0x244443981930322 0x21ec3288af68f5f))))))) (q (q (q (q (q (w 0x17448647af8f5e 0x22043d788770b5a 0x21d40c781930322 0x21cc166886f0596) (w 0x1c1cd47af9222 0x17c3088aef0af6 0x220c06188310bea 0x28443e87550ad2)) (q (w 0x6c4537475590f2 0x50c3aa88509063 0x5426a887700ba 0x21d40ba819110f6) (w 0x21f4166886f0596 0x198c48888730142 0x21e23aac7af0c9e 0xabc3988a1f0ff2))) (q (q (w 0x64c0c8875501c6 0x28443e891110e6 0x79c02e881c8eab 0xabc39786c30f5f) (w 0x63c0c9819101c6 0x1d542d082cd10de 0x147a3fcc91110e6 0x1d543fc82cb0b8e)) (q (w 0x28443e82cd10de 0x284465887c8a3f 0x1fb2050c51f110a 0x64443f451f8b7e) (w 0x1bec3d747558326 0x134c33185a10eaa 0x2444439818f0322 0x21d4166886f0ca2)))) (q (q (q (w 0xb2c43a88150596 0x1dc20c7c0a1110e 0x21e40ca81930926 0x1cb405088870cce) (w 0x63c43d80e3055e 0x64c0c8891110e6 0x73412f418f9112 0x64e06884ce8323)) (q (w 0x221405088fd110d 0x11541e440a1831e 0x6560c48560831f 0x28443880c910f1) (w 0x97e22685608143 0x216042835102bd 0x1862226c6571215 0x113e312862d089e))) (q (q (w 0xe6a3aac48f1385 0x120c31647af8046 0x28c2c647f98bf6 0x205619089e88147) (w 0xa64089845b0c99 0xdc420e429994f6 0x116e2d18ace883b 0x5e240ec5a31591)) (q (w 0x177c21541798c9e 0x6462e181908857 0x54a428c5a316e1 0x16cc58d486f89a2) (w 0x1d4e2d3875290e3 0x2b92284c5c30a11 0x18f42ce487382f6 0x169c57145998b32))))) (q (q (q (q (w 0x17c628385f08b3b 0x1eaa210c4230841 0xc8443947ab8b8e 0x16ac2d8896290e7) (w 0x21de21a813890eb 0x21e627c84ff0811 0x2c5a43dc565142d 0x77a05fc0a1017e)) (q (w 0x2acc39f41df801a 0x2b401887288e7f 0x78c14e823f05b6 0x1c143628a13055e) (w 0x2840e082870e66 0x78c10d829c8e53 0xa1c38286c50e52 0x1ad40f1421b8382))) (q (q (w 0x7042d38b69048e 0x2b435c46b58b3a 0x15dc15780190062 0x1bf437d898d132a) (w 0x1594152802d050e 0x2840e085a7033a 0xb4008821a8063 0x125c3b940ad854a)) (q (w 0x2d3435c838d0cd2 0x201c00983d30852 0x2b43e085770aea 0xc40f381e30056) (w 0x1c3435b875b0f9a 0x163428982a5005a 0x1ad42b281c10b4e 0x16742f0819d050e)))) (w 0x138142 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,657604719426961424),(9,886396201694690895436865437737),(10,1026920227353051177),(11,10920940888539839660037),(14,8560262142083443769477),(22,1491011),(23,2287643984012358369288),(24,1002839641639843438053548269609),(36,1603340298196131908),(42,31133566412661804285370376),(47,139101979713693),(49,7969916788280344584325),(51,544992731664138248),(55,139103590383803),(57,70730204196258027646017668),(63,9335169513865214394488),(66,549700692256037300499918233735),(74,113260906021007),(80,35),(81,7261652348774667755353967336112166),(82,7674633752569565028492),(86,589428544610069734352581354115625377890313),(95,222655534047238),(103,107603733124160381808033860),(105,20605184100368234123130393487185330180),(123,9150553435095270719608),(128,12101532530700077023273),(129,1062977069301235887),(131,1013416031178432666),(133,1396146124410372127),(134,4685720713594600153096),(138,139103590326429),(144,9150634525732254580777),(149,1603340298196131876),(150,869298644079050780),(154,1004390138615357580),(161,2398324448454615752712),(162,74357129229057803783684231),(163,1117012568382709880),(169,1013428677844263113),(170,1013431976446206112),(171,163279624388616),(180,188022327369783),(183,13134626775416653520963),(188,9187550532977523703905),(191,76473634942679432056848572),(199,1076477972109123718),(200,1108012515215138985),(201,9076798001593970114583),(202,1013428677374386333),(210,10773348927599370608644),(218,887308094182588581),(222,17614360195764927671581866039235985412),(228,10847144907794660253702),(229,10847144912193109417990),(231,1013431976445862045),(238,59489605699247644798192750719882567717),(239,8634058124478226407589),(242,130870057112246264401264648),(247,42041825428790652212102835143584309382),(250,1049442079418499241),(256,13134568226422474448964),(258,16912425057),(260,14499618255385133416482),(270,31433842382079912250097672),(285,89464348038150891455676424),(294,869298093920936096),(296,609136625549358428175966994566),(297,1040449725315408017),(299,131401304367238),(303,1013432526202069152),(308,1053948428160475305),(310,1053948428160475281),(315,28412966863738020437475350),(327,14351828127814722674706),(330,136905708314840),(332,5111776354931606614421562975297691),(335,6510248001),(339,626468390599044454747500437649),(340,128655813984433),(345,2109625640725028670359478737354774),(346,138546988720212),(371,74357461157846294518423702),(376,9076798003793396162710),(377,544992735355494422),(386,117268165960611931365933084),(388,981897982156210240),(389,1053948428361834670),(395,616568497283720817802066059390),(401,1053946228801650845),(425,549703412597448901392638066830),(429,15436906723),(436,123705796321361),(439,7932955736241568268438),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(452,125352446558305),(454,11953868503918762827780),(455,11953940561512800755716),(457,9335178501271581016092),(460,125358017413317),(461,112163609419908),(462,125357748953220),(463,125358017388676),(472,70126110225837986101665990),(473,12027736546106405347334),(474,12027736550504854511622),(481,206716307021865),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(491,810740302977540228),(497,846764701547470995),(508,12953493571),(510,18858582120),(511,1950128461331087391),(513,15385071003414905503812),(514,8707908163813707849909),(516,15053020595190753755202),(518,112709740839044),(521,113809252466820),(524,120406322233476),(526,224307217989731),(528,15385052987366054699085),(530,138551350992993),(531,1396198901773951014),(533,15053034108739421585474),(534,8120967252),(546,1261038134985228295),(550,8781695141208258961583),(551,1062977070844739758),(552,557140121031335525053537443990),(557,13208413748962578186278),(562,122105418783587037975224354),(563,139104999022653),(565,136905708208329),(567,12885893217),(569,8634089656273023344775),(573,16711868617),(576,117654254436417),(579,100062068219958),(584,1265562078530912324),(594,119861130453138),(595,15680200863405396246536),(604,71637415128356456089854150),(606,103374594950228148538884118),(607,76473782525639220854014133),(611,999917878962077846),(612,103374594981762691779313686),(614,1013428127551529110),(627,13134824933800324931652),(629,1135043454063018081),(630,124826092304153396034289690),(634,1139534415481462938),(635,119860593524820),(637,869299194304913553),(641,105561505669184),(642,16980336828),(644,9335115479467456536733),(646,109959283744840),(649,13208332683068297371689),(650,9076843046387410460847),(654,105565330874422),(655,136904701649111),(656,2941239),(663,139100838863012),(673,117658213859413),(676,1396151622304055327),(677,8302034751047723458720),(678,106114751381520),(679,8302007724501753921695),(681,74357239909522245437104278),(691,126034354072493372836585513),(693,1035950524204638342),(711,16980590821),(712,180871810433032),(713,139101174407332),(716,1071984270166769830),(718,13208364209366676987945),(760,15385147564608570695757),(761,1639378441399271468),(769,89464237222577360865640456),(770,1135037413527748780),(774,1648378493358686254),(775,1648386740299874350),(780,131407076245678),(791,981902380337037398),(796,9076798002144061571207),(799,591805464962424588981524570308),(824,14610388828108989612090),(828,131407076188334),(854,14351864145614343290884),(855,1135044007442743360),(856,14499438098204019703812),(857,14647012050793696116740),(858,886396201694677381888801579044),(860,14942159955973048942596),(861,15089733908562725355524),(862,945855437886111891),(863,138550545711189),(864,31133308234815862091358230),(865,3481897),(866,3547445),(867,9224412492627606724791),(871,117655865139286),(872,1531277205727518788),(873,3547409),(874,22079807592),(877,3449113),(879,3514649),(880,3547417),(881,99135754586077220420763656),(882,1531274456948449348),(883,28110329535436440767447046),(884,812120101643003631273360564232),(885,136347495702593),(887,3252517),(888,3285285),(890,3350821),(895,10957658747848140128288),(896,1265559329550417942),(897,10470015061),(898,3547433),(899,14757656497436332810258),(900,14905230450026009223186),(901,14610298719827390726178),(902,14905446625006743552034),(903,15089914065743839068194),(904,107598235323386772811522116),(905,136352327729249),(907,1044961021591658672),(909,3350833),(910,8634058124478226169896),(911,126035017979635242799349786),(912,119860593524862),(914,2531625),(917,1139538264443338916),(921,3547447),(922,14499618272979467206722),(923,14794766178158820032578),(924,12617996332616766644255),(925,869298093987987519),(927,1035937876733272169),(928,10367538587771379154952),(929,2028429149014349121198275170451460),(931,1044961022799421613),(932,1062977070912282788),(933,756685010740740136),(936,3547457),(937,31133566403654604560826376),(938,8302007728897048961169),(939,272378244514564324466885181462),(940,3252549),(944,12654934865557425012774),(948,124825649627337670324174870),(949,37886892360031828942690908244428374024),(950,2924873),(952,1878068121400131634),(953,1945622115810689074),(954,14610298737421724516418),(955,1062977070509400240),(956,16980082861),(957,9335178488075764588690),(958,1013431976379097248),(960,80273342496852),(963,1540278906820018231),(966,26297162157928486757777430),(969,1013428677173125280),(971,864771401797632064),(975,1134987379439861884),(977,71335183677961894706446504),(979,80273342496894),(981,1139547610291798184),(982,8781695141207319584934),(983,112163609419941),(984,11437553318590417354774),(985,963850593599782998),(986,9334917296341484306460),(987,819735405523927094),(989,447851144106606169269150298115495315161096),(990,3481957),(991,8560050449808729636913),(993,1261048029985816593),(995,3481959),(999,1035908187637710950),(1000,136903694934185),(1001,1121531562515169481),(1002,103374594981762692249214998),(1004,1008886589873487968),(1007,810728206269186100),(1008,1860038328989499447),(1010,75564874335441879278280861),(1011,1860053722890649650),(1012,1026930674324283433),(1013,1117012568181407864),(1014,136904768757975),(1015,8560329705973257527462),(1018,13909236889828251287559),(1019,136904768684247),(1020,1139538264174731440),(1023,1544768760739938326),(1024,1400671166997897238),(1025,8302007721203017785480),(1026,3416445),(1028,3383679),(1029,8486403092793753395252),(1034,139101979811997),(1038,13208413752811003355174),(1039,1026930674659663941),(1048,9335097462319832539309),(1064,544994935452770340),(1069,107598235323386772274618404),(1070,711649014467035166),(1079,123709488226505),(1080,12101519022650443767849),(1081,626468389160148870803238396049),(1082,1035953266741813289),(1083,7564052382712339865754),(1084,123314344747336099095494722),(1085,107598235332395619655786537),(1097,1026930674659958889),(1112,1026930674324283476),(1126,16912425025),(1138,123709958062287),(1152,8412616116501197168692),(1154,11400574283493642354724),(1156,14315051745353585434628),(1159,8412562066711552196765),(1163,1116972980930379896),(1165,2150145892881844370974053398265860),(1167,136347831435361),(1190,123709957603409),(1220,12618036868861838114889),(1221,1540282755446382614),(1222,3416421),(1223,3468379737510031573000),(1224,3383639),(1225,12654934849062871531528),(1226,3383607),(1227,1139520670109499524),(1228,923346238124040346),(1229,1071984270166614182),(1230,139104798679228),(1231,28412966863747914834034705),(1232,8302039248048467902494),(1234,1396149973036736534),(1235,11437373172956055117855),(1236,846776247694729353),(1237,6936696435076882391180),(1238,1067452076055625780),(1239,130300450209876),(1240,16980566252),(1241,9297884160865784561694),(1242,1053948428495978655),(1243,13208364209916567396422),(1244,2810197),(1245,9150310206077084893214),(1246,106115019817014),(1247,123709958062281),(1248,136904701575369),(1249,8302007728900270194847),(1250,2941271),(1251,3416405),(1252,1139538264443338948),(1253,8523368657784919367830),(1254,8412724170455587283040),(1256,8389402677),(1257,123709555286176),(1258,136905774579798),(1259,16980418748),(1260,139104060145843),(1261,2150158270771006118241827568320546),(1262,968384434159108228),(1263,139104999710901),(1264,14647012062339642089476),(1265,139104999612573),(1267,3416373),(1268,16980222140),(1269,12581165904211053658180),(1270,16980082797),(1271,3383655),(1273,13208332683068834390054),(1274,1071984268623323333),(1276,1139538263033618601),(1277,1391646373409366038),(1280,9076816018191838306482),(1281,136904701681880),(1282,2150158270771006118228631549427716),(1283,1396170314471628838),(1284,1139539361270243502),(1285,1387141674270367780),(1286,2150183033198643116711202311913476),(1287,12581147876616525348872),(1288,9224371956382669463709),(1289,1396149973036736550),(1290,1139539361270186141),(1295,3514711),(1296,2810167),(1297,9335160511064878760114),(1298,963862685744357416),(1299,8412616123095850721344),(1300,1396185707164516383),(1301,1139514071965794461),(1302,1400671166997774358),(1303,76171108339870595209101516),(1304,100067437764742),(1306,138548935098421),(1307,74357719601440902302261449),(1308,3514697),(1309,4685765758937125347336),(1310,1044961022799618249),(1311,67102393593621030745907350),(1312,12885925985),(1314,153941761589256),(1315,12544240884268099321929),(1316,98966516178996),(1317,76171108339870595208839340),(1318,12101519016052702871593),(1319,1261030437799772177),(1320,109961632456776),(1321,8412616116498780954676),(1322,8412616117598292582454),(1324,8634116660276118233255),(1325,7084401004151520624668),(1326,139100368961693),(1327,23019331688),(1328,864790093025255476),(1329,1135012667737473121),(1330,3481929),(1331,2941225),(1332,12080873557),(1333,123709958054089),(1335,9335097462319832473764),(1336,1396149973036613663),(1338,864783495955488808),(1340,12885696596),(1341,1108009767241474203),(1342,136901345394752),(1343,100067638419510),(1344,1400667318371532822),(1345,15033172021),(1346,1121531562716569801),(1347,1040454673789214919),(1348,1032245),(1349,10920940906132697063462),(1350,1026918033095172228),(1351,123709957603473),(1352,100066027806774),(1353,1121523316177813670),(1354,9076811514592278274246),(1355,12885893187),(1356,869298644079460476),(1357,12080873524),(1358,1053948428361777309),(1359,13171443683126738976776),(1361,136904970149960),(1362,2924825),(1364,1013428677844263072),(1365,123709555318944),(1366,1013430327178879136),(1367,136904834711624),(1368,14093884489946221756467),(1370,139105000005820),(1371,138546988916820),(1373,1071982620496699568),(1374,68009715161149554038136982),(1376,99135754491495030840434705),(1377,100063947726902),(1378,2109625640725028683870277619466262),(1380,13208364209916567396390),(1381,9076816013242291151026),(1382,846767450393649285),(1384,11437373174605322436639),(1385,139100838797477),(1386,1139539361538744494),(1387,9076870068535266418886),(1388,1130533264211607716),(1389,9298185943824139460677),(1390,125355601207437),(1392,9261373529272213880982),(1395,626467785988668793329794203824),(1396,1067452079008948356),(1397,103371459548720652998033478),(1399,1139531116677685405),(1400,968373436358566035),(1401,7121280982050014674960),(1402,139104060186781),(1404,139104999710877),(1405,4464580488033217331255),(1406,1116998822607650870),(1407,1396149973036482579),(1408,170428463505427),(1409,1396220891536703510),(1410,869299739899117598),(1411,1396161518378606614),(1412,16980082875),(1414,1261038134381240328),(1417,108202698242202934377373737),(1418,1396185707164639263),(1420,136905708331224),(1422,11437229051169969717255),(1425,869294244354244636),(1427,13245217148622695071785),(1428,1396149973036711967),(1429,2028404384168011847711556643110916),(1430,9150553421901131186296),(1431,9150449855054633828516),(1432,16711999704),(1434,37480722203628425615786028),(1435,37480722203630075017445425),(1440,1013431975909269661),(1441,106115019661366),(1442,262462633281657466569179283472),(1443,13134568226422339739653),(1445,8523395679932775022793),(1446,1639378441399271473),(1447,25390246441303525124358150),(1450,103366240133157),(1452,11216408561937858002960),(1454,1139542110049312935),(1455,13208337187766832357414),(1456,1396146124343336982),(1458,99514258554934),(1460,13208337187768912715823),(1463,3088741),(1468,100617461194816),(1469,108202698242201286787850310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755148,get4 s2755148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86e337849d0ee5 0x19ac1c6891b0ee5 0x10a43ba8b350eb2 0x1254484438d8142) (w 0x19bc10d87730d5a 0x10a410f8013071a 0x1f042bb857507a6 0x144c152802d015a)) (q (w 0xac0f1859d0bc2 0x7042d3858d03ce 0x183a009c0a10aca 0x283c25540ad8fba) (w 0x79a10dc4930702 0x1d0a1c6c1c3009a 0x146447d43d38142 0x140be8126892b))) (q (q (w 0x2b740db813b027a 0x127633989e2892f 0x7043ca805703c9 0x262c40d81970b4e) (w 0x96c138852f11e2 0x18ac0bc849501c6 0x135423a88ed11d6 0x18544eb88ef09ae)) (q (w 0xb0446482cd111e 0x1d4c0cb852e83cb 0x239c02e88ef144e 0x112c1e281ee892b) (w 0x1254478817f0b2e 0x275c47a866303ca 0x2324166888f0c2a 0x125447841e58582)))) (q (q (q (w 0x23240f285bf0ba6 0x275c16682c1111e 0x19d42fe821511d2 0x1a2c31d86430c8a) (w 0xc2419388f513c6 0x15da0f2c05f093a 0x27bc53287bd03ba 0x124c52387850f12)) (q (w 0x30c47441dd8aca 0xf16219868a83df 0x12564ca89910991 0x7960f281ef1071) (w 0x156c2ae848909b9 0xb6c16e82aa83df 0x1326503858a85b7 0x1622335c241047e))) (q (q (w 0x1ade2b28589874e 0x1a2a1c4c38912a9 0x22a2192c5fd064a 0xeb450247298b62) (w 0x2844c584b101ae 0x1cd43d0852c8e87 0x1d661d384b48e6b 0x1d6e072828d055d)) (q (w 0x2caa3b9c2190349 0x86406380c90176 0x28402e81e903ce 0xf0c24a87f08f7b) (w 0x297c4c547cd81c6 0x201e48f89828fbb 0x3a43ec69912c1 0x209c0058007001a))))) (q (q (q (q (w 0x97e12f855a801f 0x131a413c4830ab9 0xac243fc0370076 0x12ca440c33f01ce) (w 0xeca441c0dd0a4a 0x31c35d88858ec6 0x2ec082802b110f 0xd444348898142)) (q (w 0x22240a082b11602 0x1ccc37089910f0e 0x19743ee87fd0fe2 0x221e05080dd0926) (w 0x284291852713b5 0x3740b381049113 0x6f605081bc9197 0x2356c0a10d59))) (q (q (w 0x28435840018142 0x1aee05086ba8d63 0x1ae2359c0a10d65 0x28438646b98142) (w 0x1c3e050870e8e1b 0x822385c0a10e15 0x28423242098142 0x23f60508b4488cb)) (q (w 0x34a373c0a10dcd 0x2845a740d38142 0x28605089e09213 0x242e35c86f90391) (w 0x1400f81270275 0x24363278974824f 0x34003800b0fb1 0x1aec204491192b6)))) (q (q (q (w 0x246e0c283669227 0x18b248fc6350b15 0x53c09e495b8bea 0x191c341413b8276) (w 0x268e060883e829f 0x8d409e49cf8192 0x2a7c2b949db846e 0x8d4116836693c3)) (q (w 0x82c108832a845b 0x145c288877493cb 0x906120860c8a2f 0x183614380e30559) (w 0x27c629580dd0965 0x25f24fbc27d1145 0x122431149fd8d32 0x15f24ffc5e70bd2))) (q (q (w 0x1044502c57b0f5e 0x25f2503c5eb0bce 0x6740f54a0f8d4a 0x165c0238594942f) (w 0x286e2f585e91433 0x28762f385ed0d09 0x27da519c1c11425 0x70453849f78b56)) (q (w 0x15f416581b49487 0x179c10785c70af6 0x1a0c507420f8bd6 0x105c48885e70bda) (w 0x412507c41b0822 0x27fc5074a5782ca 0x32446049ff940e 0x7a40e088db057a)))))) (q (q (q (q (q (w 0x16c32e87fd0e0a 0x228c4ff85c91256 0x104420d8417001e 0x27dc140825b127a) (w 0x3e4b3820f12f2 0x1f32107c6350b11 0x7040f444118382 0x260450e89fc882f)) (q (w 0x1a3c2ce441b86c6 0x1bec4ca89ef1466 0x7040ce81e30b13 0x89c17e870c8f9b) (w 0xa742ba80310d6a 0x1bec4f3898d13de 0x25f40ce81e30dfa 0x287446081c1050e))) (q (q (w 0xb141b182cb11b6 0x169c2b285dd04b6 0x106c4bc88a3001e 0x25f454c8a1c801f) (w 0x9f400740318426 0x84e1628a30801f 0xa1c0f587250539 0x16fc4b745dd833a)) (q (w 0x286c10946b5801e 0x17ac2f486b50b2e 0x3e007896f0c9e 0x2212109c3a10b31) (w 0x106c4bc45eb8d76 0x17b4341400f801e 0x6d42bd441b8bce 0x1041a946b58afa)))) (q (q (q (w 0x2c1c3c34725808a 0x1ff439980e3110b 0xac2495c7f11322 0x15d24fbc45b095e) (w 0x25f2113c221044e 0x23d420dc69d0836 0x1f32007c981001e 0x2d7c15547cd8b4e)) (q (w 0x1ff43f8873313de 0x10424fec1c10cba 0x1ff439981c113ee 0x263a208c7f113de) (w 0x7aa4fbc16701ba 0x1c3c3f149ff80ba 0x11c1e5470f8c1e 0x179c2f48624940f))) (q (q (w 0x1db41ea400f801e 0x67414e45e98ae6 0x7042c486028edb 0xb2c16288c111b6) (w 0x283e02083ca91b7 0x228c55188db1301 0x259c2df896f0baa 0x25f246dc00f0b8e)) (q (w 0x23d44c0869d0d06 0x179c2f6805d11b6 0x3c2ea88a31546 0x179e36a83da801f) (w 0x25e44c086990061 0x32449e400f801e 0x3e47a800f1182 0xc61c084fd0dc9))))) (q (q (q (q (w 0x9860cd826103d5 0xe2e0cf838b0aed 0x70e0e183af08b5 0x3e007841b1301) (w 0x1aca20dc05d07b9 0x1aea2f6c70b037e 0x12f236ac0d701c2 0xa6071802b0052)) (q (w 0x7a225ec48f0c51 0xecc015c02b006a 0x1aec25a87631147 0x1ac2460c04d01fe) (w 0x23043af81e9037e 0x2ec4c584411146 0x124c0718787018e 0xebc25a475f82d2))) (q (q (w 0x1b92460c6d50d76 0x1d74204838f09c6 0xb9617284ec8dcb 0x19bc2b987e70dce) (w 0x1f5c2b287430be6 0x264405d80c71182 0x1c4425544ed8926 0x13b40de4387870e)) (q (w 0x262c07f826103d2 0x6f605d80c71322 0xb741af81610ab9 0xb863a8870905c2) (w 0xeb422380fd0ed1 0xb8c16f877506be 0xb8216fc4e90ce2 0xb7c3f389610912)))) (q (q (q (w 0x1d441e781bd0a1e 0xe1c14d87fd0e0a 0x1fcc4e3898d0aca 0x31c35986b90926) (w 0x19743f889ef0386 0x2ec35386a112ea 0x81c38387e685bf 0x416f82078bca)) (q (w 0x2ec063829b0926 0x1fc44f781c30aca 0xb7e35089750cba 0x2b2422d84430c1d) (w 0x1f8c5a6885103b6 0x1a2a0edcb690fae 0x20ec48c85ef064e 0x1a840ed416f82de))) (q (q (w 0x27bc4c8816f1182 0x2ec06380c30fe2 0x271c4c68565070e 0x76e249865d0fe6) (w 0xb8631a860f0b15 0xb8e3a183ad16f5 0x1c72221c6a112e9 0x12740f789e90a72)) (q (w 0x111e007817d064e 0x1dd222dc6a11151 0x4359820705c6 0xb8e4f789910926) (w 0x13b639b879b0a15 0xfc41f7848909b5 0x21b40c0882c8c1f 0x19be32d86a103de))))))) (q (q (q (q (q (q (w 0xb7c4278a5d15b5 0x1a8435380c30ada 0x19c652e88cc85bf 0x17cc428819705bd) (w 0x12ac3f3870903fa 0x1c140de84e309d2 0x1f5c35c85850ffa 0x5bc17184071182)) (q (w 0x70c05d80c30d4e 0x26341c380c713de 0xa6c2b287f3138e 0x124c32e87f11322) (w 0x6f602e86e882df 0x6f40b786a703b5 0x5be32e87fb1472 0x1b5435d802b0969))) (q (q (w 0x90c183835e8057 0x9840f481cb0406 0xeca0dec0fd01fe 0x262c0edc4b50882) (w 0x1ac439e86f7037a 0xac3b180c30d66 0x80e24980c70176 0x262c25a84411145)) (q (w 0x1a9c10142438926 0xac3b1824301c2 0x1ff438287510926 0x31c32e87f11322) (w 0x65c33842038176 0xdac1b8883b0aee 0x30c32e87f3131a 0x138c0de898a8487)))) (q (q (q (w 0x102439e86f709fa 0xea41d186b30d62 0x291c2108049149a 0xac10188710702) (w 0x1d4414d84930486 0x26344e387fd0e0a 0x28e43f889910fe6 0x31c061865d0ff6)) (q (w 0x297442741bd8176 0x65c3508203930e 0x1c143ee80ff03ce 0x90e061865d0ffa) (w 0x80a103c5e3040d 0x76c07f81e7032e 0x1bdc0e582430d42 0x124c35d86b10ec6))) (q (q (w 0x1fc44c887fd0e0a 0x2ec06380c30cba 0xd7408241db84ba 0x1b840ed80e1009a) (w 0x1a9c0de865d0ffa 0x1aec3c1847083b7 0x108452683a90746 0x1fcc0ed88710702)) (q (w 0x31c32e87fb1472 0x76e0de82650176 0x12c406e850f0cdd 0x76c1b682f3120e) (w 0x124c25681bd04ca 0x6f632e87f11322 0x108402484e301a5 0x21c41c08a470752))))) (q (q (q (q (w 0x1fcc4c689c70926 0x110406387fb1472 0x1aac0b781bc83b7 0x102401883b282df) (w 0x116a0dec6bb0ec6 0xcd4056416f82de 0x10442ce86b30662 0x2b63f889ef0386)) (q (w 0x76c21080490379 0x271c2f588710702 0x1fec51c87f3131a 0x6f605d80c70882) (w 0x134158835903d1 0x2b40de8445037e 0x1b8439980c70176 0x11040b487fd0e0a))) (q (q (w 0x38c4c584930f0e 0x116c32e87f11322 0xaf447c40ad82de 0xaf441c416991be) (w 0xc6c3da416f906e 0x15dc5aa87e683b7 0x26343f884a909ca 0xb9438442038fe6)) (q (w 0x278c0b742438c62 0x80c12187e70cca 0x1fc4249829b03b6 0x90c3f342038cba) (w 0x80c0b484fd0cd2 0xe1c35c82e30186 0xa6c24985650716 0x26344e387f1015a)))) (q (q (q (w 0x38406b865d0fe6 0x8f40e542038fba 0xe4a11ec1e703d6 0xa8c59782bd0c8e) (w 0x30c056865b03b6 0x1ac437b823d032e 0x80c07f80d7018e 0x1ff438287dd01c2)) (q (w 0x1a645b242038cba 0x80e056820302d2 0x2354121c48b0ab9 0xb7e15e88cf1032) (w 0x2ec171852316c9 0x15940e1838b070e 0x271c056829b0926 0x1fc44f787f3131a))) (q (q (w 0x79a171c2030cba 0x38402684b5006a 0x1bdc07f823c85cb 0xb940de86b1096a) (w 0x26443fe87050926 0xc1e05d80c70fe2 0xc121acc1db165d 0x19fc3f382dd051e)) (q (w 0x13a425585710ade 0x20144e387f109c6 0x2a3c40d428f8fe6 0x143c34c852d02ca) (w 0x784082816111da 0x1e9432e87fd0dc2 0x102439b86d50056 0x1fc44c887fd0e0a)))))) (q (q (q (q (q (w 0x1fcc2f888f3018e 0x2ec183819b051e 0x124c14d865d0186 0xb7429388fa85bb) (w 0x196c1ac88f9084a 0x2b418381970186 0xb7632e820305c6 0xaf40ed8a2b106d)) (q (w 0xd7634c850a860b 0xb7a1b8c2bd11bd 0xea4082816502c2 0x1e9425a81e10a5a) (w 0x1cdc36a802b0d76 0x2bca0f0c50f0812 0x1a408883670136 0xc64364818902b6))) (q (q (w 0x5bc35688d510ae 0x38407e80ff057a 0x14a425a8b0501a2 0x784220843f0892) (w 0x1c1437086991686 0x1fc44c887fd0da6 0x1fcc2f880c70a1e 0x65c1828371051e)) (q (w 0x30c05d83070336 0x1a94249829b0cba 0x65c16e830506e2 0x80c17180c3060e) (w 0xb204dc65d015a 0x220c1a0416f96f2 0x1a54204828b0e8a 0xe1c15786b1048e)))) (q (q (q (w 0x70c208859d1182 0x1ff439985650382 0x27bc3f9898d138e 0x262c24987870882) (w 0x19743f8899101c6 0xd020e1c0bb018e 0xe1c10488890e8a 0x7a40cd8887047e)) (q (w 0xea415886350516 0x6fc3fa804d05ca 0x1c1439981c3037a 0x1fcc4c689c70ffa) (w 0x262c24987870882 0x19743f8899101c6 0x58439d82b08387 0x1d7c22281bf04b6))) (q (q (w 0x16741c08319037a 0x178402488f31092 0x1e1c4c580c30386 0x27bc0b7809b01c6) (w 0x1b84382898d1322 0x1ff43f987f10e66 0x12605684930cba 0x223c04dc2bd1119)) (q (w 0x22a20b7c049015a 0x6240f741bd8a46 0x70c512889a8387 0x22a20f0c50f095a) (w 0x82645382038d32 0x262c06181e11065 0x19743f8899101c6 0x124447816f0cb6))))) (q (q (q (q (w 0x17244ad4049815a 0x5be34c88f8815b 0x213c0f0c11512d9 0x23bc0ed89d6847f) (w 0xb7634c88fa851f 0x6940f481fb0395 0x23e216fc23d0ee6 0xd7a147c28f05ba)) (q (w 0x7f40fd82210686 0x261a0fdc773034a 0x1a840fec23f0d4e 0x88602480c3051e) (w 0x2bd415e85f511ad 0x26f211fc2bd106e 0x30c11f81690d32 0x1f74071822106ae))) (q (q (w 0x10fc204423f8092 0x41e982070202 0x35c071836b0daa 0x17241f740d7895e) (w 0x1a9c47d428f8916 0x1b94285852705bb 0x30c3f989c70a2e 0x1ab43cc86b30d76)) (q (w 0x124c3f88001040e 0x38c07080c70176 0x12a41ec84e30536 0x3fc32e87fb1472) (w 0x21403d42e3895e 0x43c0888797042a 0xd6409b801f0462 0x23e40be8327027a)))) (q (q (q (w 0x232442c88ed1072 0xc1e3508085801e 0x107c28384ff0a5a 0x196c27182e307ee) (w 0x344061823f0a1e 0x2ec35887a101ba 0x12407180e1018e 0x7ac132847085c7)) (q (w 0x148c08088fb03f6 0x35c28b83d30802 0x1d1435984af01ba 0x1bcc00082070efe) (w 0x38c07086b10d72 0x1a6418341018536 0x344287865b0a5a 0x38435887a101ba))) (q (q (w 0x1aac47d41fb81c6 0xfec20f81fb0a32 0xb8c255810107ee 0x1d443f880490926) (w 0x1fcc4e387fd0e0a 0x8fc32e87fb1472 0x3f405d80c70186 0x624432410181fe)) (q (w 0x149c4de41fb82f6 0x26f2171c4e30812 0xb8c25580d70a46 0x384071829b0926) (w 0x26d412d836681af 0x65c0d8817b03d6 0xc1446b8857106e 0xd5c0968169057a)))))))) (q (q (q (q (q (q (q (w 0x1c142968699001e 0xfec1fb865d0ffa 0x5a428c89bc82d3 0x1e84103810101ae) (w 0x124c35880010d76 0x271c3f880490536 0x19743fd8a390fe6 0x2ec06380c3047e)) (q (w 0x3fc06e80e101c6 0x35c1fc8a9681af 0x1aec3b982e481af 0x1e5a015c6f50056) (w 0x3ac07883590366 0x141c042c08511f2 0x232442c8409083e 0xb9207fc8ef11e6))) (q (q (w 0x81c3788001034a 0x3fa000c99103fe 0x143c32d852d0d42 0xbcc01587a90186) (w 0x1ff438280c70176 0x12d4220829b0092 0x124c3f8899101ae 0x21e432e823f09c6)) (q (w 0x8fc25a84410002 0x2ec06b82f30056 0x1c143f88991018e 0xa6c024865d0ffa) (w 0xa9416a40ff8926 0x3fe32d80ff0203 0x5a64eb8327109d 0x257c415818703dd)))) (q (q (q (w 0x196c4b68169109a 0x141c47d88cb00ae 0x1b8425680010812 0x2ec179802b0186) (w 0x1c143f88991018e 0x124c14d865d0ffa 0x17452185ea82d3 0x59c4658333088a)) (q (w 0x146c295816911f6 0x1b8439984e301fe 0x8fc25a84410a1e 0x31c05d80d705e6) (w 0x19743fe87f11322 0x21207fc4930092 0x148c204841f0d32 0x2164479850f0cb6))) (q (q (w 0x1bcc16f40859192 0xea435886b90dee 0xfec372805d074e 0x30c04281698a5a) (w 0x1ea411f84b50882 0x2ec06b82f30056 0x1c143f88991018e 0x1fcc4e3829b0ffa)) (q (w 0x12447784930cba 0x21632d810111e6 0x271c00086a102d1 0x1ea425a84410fe6) (w 0x31c05d82f30056 0x1ff438287f11322 0x21408084930cba 0x12406b823f0cb6))))) (q (q (q (q (w 0x151c08240858536 0x12c2e483f08203 0x10241be88e70202 0xe8437088ef11e6) (w 0xbcc01584b50882 0x264406380bb01ae 0x1243fe87050fe2 0x3fc255837b0536)) (q (w 0x124c32e87f3138e 0x150426d823f0a22 0x1aac32d84ad010a 0x90c40d4085810a) (w 0x1b84082816102ca 0x12ac1be88e70ffa 0x124c32e87f3138e 0x15c147881a8203))) (q (q (w 0xdf447381010096 0x23bc47988ed0812 0xbcc01584b50742 0xdec14d87fd0e0a) (w 0x220c3f989c70956 0x124c32e87f11322 0x40406181fc8203 0x3fc042851b0a56)) (q (w 0x2ec063850f0092 0x264406b84b50882 0x8fc249865d0fe2 0x21140e18954810b) (w 0x157423987b681ff 0x5ec0078137021e 0x237c182849d0366 0x215c41b88d5119e)))) (q (q (q (w 0x4b407f82bd0203 0x12b400084090a0e 0xa6c4c8802b0a1e 0x627183570926) (w 0xb920b4c79d06b9 0x1ff438287f516aa 0x247a0d2c7f11322 0x70415882af0d2a)) (q (w 0x4b40fec1a50bd6 0x196c00081690a0e 0x138c29689ef0e66 0xac3d484b50882) (w 0x1c143f8899105e6 0x124c14d865d0ffa 0x106c21181688003 0x12a4271852d0002))) (q (q (w 0x110406187fb1472 0xbcc01587a9096a 0x1fc44c880c70176 0xa6c32e87fd0e0a) (w 0x143c08040018926 0x7f409682bd06ae 0x14b434c812d01fe 0x12b432d838f07f6)) (q (w 0x110428789ef0e66 0xac3d4875d096a 0x1c143f8899105e6 0x271c255829b0ffa) (w 0x3fe249865d0fe6 0x212434c811512f5 0x406291840912ca 0x98c0f582230139)))))) (q (q (q (q (q (w 0x13a43f3828b0e1a 0x204080852d080e 0x1bcc0bb82df0376 0x1ef436686ed0dee) (w 0x41420e86b10d72 0xe9c1be83d10752 0x425580ff00ba 0x1fcc4e386d30dc2)) (q (w 0x1ea425a84410186 0x31c05d82f30056 0x1ff438287f11322 0xd5c249829b0cba) (w 0xabc19d82e08003 0x20644381c11486 0x27bc39982bd11c2 0x1c14179802b0fc6))) (q (q (w 0x1fc44c8829b0ffa 0x256204ec4930cba 0x108c0b087750ab2 0x137408286b308be) (w 0xf3c02e83a90836 0x12b432d84a9013a 0x1fec51c87fd0dc2 0x12d417980bb018e)) (q (w 0x19743f889911106 0x70c46a409d8926 0x12b432d8b23057a 0x1f8c4f787330102) (w 0x1fc44c882f30056 0x197414d87fd0e0a 0x156c4ac40818926 0x1374082840902c2)))) (q (q (q (w 0x2041e7805d06fa 0x14ac441809d0956 0x1b84256865b0002 0x30c28787f3138e) (w 0xbcc01584b50882 0x1fc44c880c70176 0xa6c32e87fd0e0a 0x25fc43c40018926)) (q (w 0x162c12383408103 0xac415786350516 0x1ac42f587450382 0x1ccc09689bd034a) (w 0x264425a89ef0ffa 0xbcc35283570fe2 0xdf44bf8408813b 0x146c04084ab013a))) (q (q (w 0x21400085190a22 0xbcc25a84410056 0x30c06380bb01ae 0x1c144e38991047e) (w 0x19743fe87f30fe2 0x6024829b0926 0x229a015c0e30135 0x21634c8081888e)) (q (w 0x1a6444d80811065 0x214c45484ad0cb6 0x374015888f0d56 0x2832015c0010186) (w 0x11044508891037a 0x1aec08088a88103 0x31c44880810752 0x124c25a84410176))))) (q (q (q (q (w 0x1fc44c8802b1316 0x406180490cba 0x43c0d9874a8103 0x221c14288530546) (w 0x230401383a90fea 0x138c08384090d76 0x228444880810956 0x2ec06387f3138e)) (q (w 0x262c24984b50882 0x19743f889910056 0x20cc18c82bd111a 0x884024889d0186) (w 0x14b2040c0011136 0x196c35887a1010a 0x214c44d84411122 0x18ec4f18208810b))) (q (q (w 0x227c2b485bb04a2 0x26e1d08027075e 0x26c042852b1151 0x31c256837d112a) (w 0x262c24984b50176 0x19743f889910056 0x884024889d057a 0xfec00080c31066)) (q (w 0x122c03d40858102 0x156c2ae81b309ba 0x229c57a859313b6 0x2142558507027a) (w 0x226c0c48081083e 0x227424984ad0cb6 0x143c3f989c70092 0x1fc44c8802b1316)))) (q (q (q (w 0x20cc11083190cba 0x262c51280010186 0x19743f889910056 0xb5c000c4ad0002) (w 0x1a64463402b8cb6 0x4dc08882a88093 0x7ec462832106ce 0x3c42a88ab0696)) (q (w 0x38c0648a690092 0x401587dd01ba 0x20635088c68057 0x70c45640858192) (w 0x143c256865b010a 0x26e06488b914d2 0x231204eca8f102d 0x26c01540498092))) (q (q (w 0xc841b3402b8002 0x35e34f88c68137 0x601580010192 0x222a015c5f515e9) (w 0x1a8445640ff8192 0x5a624483ea8203 0x6961c183a31225 0x139a0dec1d50b35)) (q (w 0x7f6345852f0bde 0x7f200bc011002d 0x78642781e1064e 0x5ba0ffc6f70479) (w 0x1a64462416f8d42 0x141c27e8774840f 0x8864de88c68413 0x6961be83a90349))))))) (q (q (q (q (q (q (w 0xf5a111c6ab12c1 0x1441ec423d803e 0x16dc2bd40518752 0x3960728afe847f) (w 0x26b411fc569047d 0x852121c8bb117a 0x3c4da4215801e 0xa3e0078a4a848f)) (q (w 0xc8a16fc00f1429 0x3c18542e1801e 0xb960078a9c85c7 0x2b52179c00f145d) (w 0x3c5044305801e 0x1e0078006860f 0x9b2185c00f10e5 0x3c005426d801e))) (q (q (w 0x36007800c8017 0x5fa153c00f054d 0x3c154417f801e 0x1ce00780728553) (w 0x1422134c00f04d1 0x3c2394323801e 0x77e00781de8677 0x1f7a007c00f14b1)) (q (w 0x153c1844341800e 0x1c00687b68687 0xd760c08a8e86b3 0x1f3a1b5c00d0f3d) (w 0xdc6003800d0016 0x23221bec1d90001 0xb2447d4383857e 0x181c315438b8002)))) (q (q (q (w 0xe4e24485d7071f 0xe0e1c182c90001 0x231a1d9c0c91159 0xe2e1c583d18192) (w 0x20ba1e9c9b90eb1 0x7ee0fd88430306 0xd06006800b0681 0xf5e28784ad03dd)) (q (w 0xfc645c81c314d1 0x1d2a1fbc2c907a1 0x15d21fcc007001a 0x32442a43fb8aca) (w 0x101e15f80008803 0xdae003800b06d5 0x722208c8cd0715 0x32445c441d8b0e))) (q (q (w 0xfbc32389a88843 0x122419389e30742 0x24c442787870bae 0xdec35588e112c2) (w 0x26442558a470186 0x19743f987f1138e 0x4208838b0926 0x172c2fa8582884b)) (q (w 0x7243ac8930887f 0x1ae419885d10df2 0x1fd415682af0afe 0xc9c15182850c96) (w 0x25b442780e3035a 0x1ff4399802d11c2 0x2ec1bd87f11322 0x271c25580190186))))) (q (q (q (q (w 0x124c212865d0fe6 0x4208838b06fa 0xea425a4019880e 0xcc606488ba8393) (w 0xf420e4c0e90391 0x124c57d40198032 0x31c01486ba8717 0xa607381050176)) (q (w 0xd4208c0c70d65 0xa40a080e50562 0x1fc439986e11322 0x39c1c5865d0ffa) (w 0x141c10484090e6a 0x110400c84e30a02 0xa6c21040298716 0x9ac13a821481cb))) (q (q (w 0x7e62eb81f90283 0x10960be818910b1 0x85220ec41d0fcd 0x23821a7c351069e) (w 0xb741be88a90586 0x23ea014c91d0052 0x78446342dd8586 0x263425480c30192)) (q (w 0x261c00c865d0fe6 0xb0c45640198052 0x4014c3831156 0xd4607187dc83c3) (w 0x175c31541e183c2 0x82425543838912 0xfe600583f88883 0x8521acc00b06b1)))) (q (q (q (w 0x101c4634345868a 0x32400c835111c2 0x621a8c69f0033 0x11e405344078d32) (w 0x69e0d381f100f6 0xabc349833d0839 0x26a40d3441d855a 0x23c20e82850546)) (q (w 0x102437b841f0016 0x1e5c01386bb0d62 0x9e16482a5005a 0x244156832d02bd) (w 0xa8c0038215050a 0x6ac03b807501f6 0x44c08780270006 0x109409e81370222))) (q (q (w 0x2ec063883903b6 0x23b447c88590186 0x12b416480e30716 0x14ac287837d0926) (w 0x1fc400c85270a46 0x19743fe8733054a 0x9c1f888ac804f 0x12b428784070052)) (q (w 0x7841a880010cb6 0x9e1a483448003 0x22e2014c69f11d9 0x172c31240778d3e) (w 0x1aea07dc8bb135a 0xe1a0d3c0bb018e 0x6ae4c689c70aca 0x32400c86a10001)))))) (q (q (q (q (q (w 0x6623b855c8003 0x12c20f0c6b30411 0xd9a1a2c3a71326 0x4ac4b243518552) (w 0x2122095c197035a 0x25ec06182a3064e 0x1dc4142812b0d4e 0x197447987f3131a)) (q (w 0x178c2f284930592 0x445f837d1142 0x27144f940018192 0x30c425412b8eb2) (w 0x26dc4e2875886fb 0xe1e1e788bd1016 0x20ba1c5c0c31085 0x6a453743f18186))) (q (q (w 0x101e30985968353 0x1fa20ec7610f0d 0x1faa03fc6730a72 0x1fc0f744458a72) (w 0x5f44c1832713c6 0x111e29c801880ff 0x18a2224c4310ab9 0xf4c523445b8c2a)) (q (w 0x172c2be43d38926 0x180410a44738bea 0x264407187588917 0x124c1d383d50eca) (w 0xebc0e3876087ab 0x124c43c80d31182 0x13e427f80c70176 0x202c4c9875881a7)))) (q (q (q (w 0x12aa0e3c8b3117a 0xc8445644a993d6 0x18541c144af906a 0x17ec0a082150fd6) (w 0x1a1c34586750ce6 0x12c62eb848913f2 0x267a26dc59912e1 0xe8c0f044e582e2)) (q (w 0x7241d4899283c3 0x139e4c987868393 0x2760b081710139 0x2a3a274c7410209) (w 0x6bc1cd44fd830e 0x15ec2be842f0a03 0x14262e786830c86 0x2372285c69d11ed))) (q (q (w 0x14461668001057e 0x12c2201c67d0805 0x160a258c983064e 0x261228bc5f70722) (w 0x416488f70d3a 0x14ac4cf88288a37 0x97c4348161030e 0x12744f487eb00fe)) (q (w 0x13744968983064e 0x2574249837d095a 0xdf203fc98501c6 0x1fe03f895d0962) (w 0x12c600085110a36 0x12c2288c2c911ed 0x428880010dd6 0x144633e85728963))))) (q (q (q (q (w 0x12c2201c4030f1d 0xb3c45644b1859a 0x4461869d0a37 0xf4c20187588a53) (w 0x231a1e9c4930aca 0x100e25888c50a52 0x117c315827f102d 0x71c1ea860700b2)) (q (w 0x175424988bd070e 0x22cc07180011186 0x117c2b185e8870f 0x64431584070742) (w 0xb7c0a0800f0c26 0xf5632785d5062a 0x3e10a800f080d 0x1a1c294c6430cea))) (q (q (w 0xc8c2f785fd07aa 0x30c41a83870c9e 0x22ac2ea88bb14a6 0x22cc00088c3058e) (w 0x9fc27288168647 0x3ee303868d01f6 0x1ccc3e3820f0559 0x83e3ac87950f22)) (q (w 0x7c40d787f90735 0x22f4121856908e6 0xc8c2b680fb041e 0x175433d84931166) (w 0xb1c455833501c6 0x1d5a07dc0011186 0x143c0a083a10726 0x1a0c2ab83150972)))) (q (q (q (w 0x198c31d84890d0e 0x159453485d509ae 0x193c45e80e31176 0x175407d84d70cc6) (w 0x230c20182c71156 0x1dda107c4b10002 0x83c2fa847303e2 0x3ec26b86630c7a)) (q (w 0x100c00088c30baa 0x3ee25888c70962 0x22e4107c6a3118d 0x230c28d84b101f6) (w 0x1faa07dc0010962 0x1a744b0424388fa 0xe1e34e89828647 0x1faa1c9c4830735))) (q (q (w 0x156c12f85330906 0x32407d43d58ac2 0x12c634e88e68807 0xcfc4d3852b1001) (w 0x135c0aa44e581c6 0x151e351895e82ab 0x15661d783ad1225 0x1ec22b7c7ff1315)) (q (w 0x17f410a4571850e 0x11ca2c3c68b0b07 0x8522ddc58f0c86 0x192c14b85cf880e) (w 0x178632b834f0576 0x7dc23987f9073d 0x200c00e83eb03e6 0x2634067401d8912))))))))) (q (q (q (q (q (q (q (q (w 0x7ce4f78012819f 0x15722f1c4d91631 0x4ca2f2c4530896 0x11b4560401f803e) (w 0x1ee438281f28267 0x15940ce85750f82 0x294c0ee41f3850e 0x26b20eec3cf1176)) (q (w 0x794456446d8ada 0x63e0c782508bd7 0x2ca20b9c173149d 0xd9c42a832d1562) (w 0x181c3098305054e 0x205c140848d0c56 0x1ccc370880d02e6 0x38c4c58795143e))) (q (q (w 0x18062e285191156 0xf9c0da82790c59 0x17d42b4857b0afa 0x32430046658b8a) (w 0xb2c162840301fe 0x1b840b988168cd3 0x262c41a8795030a 0x19be45580e30186)) (q (w 0xb1407f86690192 0x178c28c84030596 0xe3a2f1c541095a 0x205c2c58281091a) (w 0x18d445981730ba6 0x125413b86c10dae 0x1f1c44580e30382 0x22ac071898b0f22)))) (q (q (q (w 0x146424982cb117a 0x100c2f180c9058a 0x162e2e28a84871f 0x22e22f1c4d708d5) (w 0x3242f186698596 0x19c612684068bc7 0x190c33a89db042a 0xc84343818915ea)) (q (w 0x2c64165866114d2 0x704071812a8cfb 0xb2c45e88ab1166 0x26b457a467f8926) (w 0x19fc165867b14d2 0x3242f186690cfa 0x178c165888a8bc7 0x100c1c782c50192))) (q (q (w 0x15f418f81b4871f 0x29a2201cab50af6 0x18ec16586870642 0x14ac19f856e8bc7) (w 0xe3e2f1838e8cd3 0xe3c06482cb118d 0xc8418d8a68871f 0xb2c16288aa8bc7)) (q (w 0x1a4e06188328cff 0x17aa34ac5cd1509 0xe3e1c786a58192 0xfba356c6110b31) (w 0x1aee0018039073e 0x19bc2d386011179 0x199426c46018a32 0xb3c2a084ad0cc6))))) (q (q (q (q (w 0xa9c20046658596 0x199445e81c11452 0x205c3998a690642 0x262c3ca86e102e6) (w 0x22ec33f80e30a32 0x1364167888b0c02 0xb142a084ad0cc6 0xe3c06485a10596)) (q (w 0xa9e35282cb07a2 0x233a200c2cd0765 0x22f2300c8d509ae 0xb2c06488b90cfa) (w 0x135c4594665854e 0x3fc2d680c91172 0xb3c16586630cca 0x19961c785a1054e))) (q (q (w 0x16cc200c401111d 0x7943d5466f91ce 0x19bc477840103b2 0x168433188ed09ae) (w 0xa9e332838f054e 0xb2c332c0c91179 0x3fa337c2a70c9e 0x19bc2d382cb059e)) (q (w 0x26b4201466f871e 0x168433d80c91176 0xb3c165863d0c76 0xe3e153838f0cde) (w 0x10040ec81e505a1 0xa9e1538653071e 0xaa41c7c6110c55 0x19cc33a87eb028e)))) (q (q (q (w 0x2360468214828f 0x17d42db88151409 0x39c33444018ad2 0xe6c18f83c48807) (w 0x15ec2be8023036a 0x6d62b485f50b6e 0x15fa334c2490b31 0x166a1cac3950366)) (q (w 0x6cc4cb40438086 0x17d42be857b0cdf 0x16842d989690ad2 0xc141b3467d879e) (w 0x77c23a862c8d4b 0x15ec33982a90722 0x6d43f441df8afa 0x16c44aa46c9912a))) (q (q (w 0x189424485f51136 0xc12366c5a10c56 0x190c0ef46d58c26 0x77e2fa8ab500de) (w 0xaa43bb869f12ad 0x21d42fa81df061e 0x25b2372c5a1113e 0x1ba60ef86e78e52)) (q (w 0x25b2378c5a10d92 0x184c2d886250bea 0x168415483051152 0x222a378c6f1061e) (w 0x24c2379c8bb0b62 0x19ba374c5a10dd2 0x6d42be857b0636 0x1cfc44e85690bea)))))) (q (q (q (q (q (w 0x265c2bd466f8b42 0x15a423985f5035e 0x169c0ef8968835f 0x51c4f144738b42) (w 0xa9c1be85c1102a 0x3244618971125a 0x3244614147854e 0x78a37bc2a70deb)) (q (w 0x65c386882904c6 0xdf415186b90616 0xcf448a8977018e 0xac41d78869065a) (w 0x1ccc3e3858d1102 0xa1431a828b051a 0x9dc3ca87910df6 0xa9c249898b092a))) (q (q (w 0x25720f1c1c101c6 0x77a131c51907ae 0x26ec13141df8b92 0x11cc0f185190a56) (w 0xa9c57e86f7054e 0x78e15389850dee 0x229406482c91185 0xa9c49682a703c6)) (q (w 0x12240564147828e 0x51e2f18146815b 0x24940f1c1df12a9 0x764364892884c7) (w 0x77c37942778b56 0x243a185c1d91166 0x21141ebc5930312 0x98c4eb85b103b2)))) (q (q (q (w 0x1ba400085b10d3e 0x32418581d90186 0x91c1a842638002 0xaa430986cc8617) (w 0x1a7c13b81d90dca 0x25d213bc0010b56 0xc6c18282770de2 0x7642d58263061e)) (q (w 0xbb409b42638002 0x854534818906ce 0x27e42d188bd0c26 0x77c24483831176) (w 0x222c45988b904fa 0x42d0869f0192 0xf5c419427784c6 0x22540ef889b0186))) (q (q (w 0xb2413182770d3e 0x168c4ba426384ee 0x41fb86e884ef 0x51e2f1814704c6) (w 0x1892131c53908a1 0x26b413e81af0daa 0x168433d8901117a 0x16bc2d4866f0192)) (q (w 0xf3c37b80010b6a 0x26340fe41af828e 0x157c4ae41fd8702 0x58422f85450a1e) (w 0x1e3c08288711316 0x13740fe86d90ece 0x38c02e84ad079e 0xdf4200897087af))))) (q (q (q (q (w 0x100607183cf0d82 0x14644ae89bb0ab5 0x25a4200850f0a56 0x12b41e784dd07ae) (w 0x51c15381af0636 0x16b433e897087af 0x114603782a88803 0x51c20083d715f9)) (q (w 0xf5e15381af0636 0x2294200c2c9035d 0x19ba1ebc2a707ae 0x16bc2da83cf0592) (w 0x51c0d783d70002 0x6bc1538984835f 0x16bc200866e835f 0xf3c0d780010b6a))) (q (q (w 0xee43564147828e 0xece0a383b2835f 0x18b21c7c475071d 0xe3c184847f0bf6) (w 0x1a1c33986750282 0x16c444785a311e2 0x42d788e70b42 0xf5e0a382a711ee)) (q (w 0x184c13583830051 0x223c1d983d7060e 0x23c42d788e70b62 0xa9c47b80010b46) (w 0xa60a388fb028e 0xc2430984750c45 0x2ad40378673042a 0xf7c33443d78bea)))) (q (q (q (w 0xc1c30986230c4a 0x20c42bd839107ae 0x16ac47388f10ad2 0xf5e2fa85a10b6a) (w 0x18b45ae83e903f1 0x16a413588e70c4a 0x2ad447883070626 0x10fc2be86430ad2)) (q (w 0x17d41eb888f035a 0x42d0802911de 0xecc153814711ee 0x5e430982148053) (w 0x51e2fe86430cea 0x161a0fcc6110e41 0x1a1c32186750a2a 0x16fc2e0892c854f))) (q (q (w 0xece33986828627 0x16642f080f10791 0xb7c0be81d1088e 0x44c03c87ea87af) (w 0x28da03cc137027a 0x92431243e98c22 0x1c82200c613080e 0x1a8c45c443f8bf6)) (q (w 0xa4329866309ae 0x32445982d10ba6 0x11ce014835707a2 0xb5a1fdc5a707f5) (w 0x11ce239802906ae 0x18ec31e87a31569 0x15f228cc5c70bea 0x1a22114c6b50452))))))) (q (q (q (q (q (q (w 0x83c01445458ce6 0x17bc1d085e88abf 0x3242af458788be 0x178628a82148abf) (w 0xf5a2f1c6430cea 0xca616f83290c26 0xf5e32985bf054d 0x202c2b289ed13c1)) (q (w 0xf3c52983d7117a 0xf5e02e88bb0b66 0x3740b383a1131d 0x184c42a85990a56) (w 0x29a416f832903a2 0xf3c01484ad0b7e 0x149c0d3842a8cd3 0x15941a289e101c2))) (q (q (w 0x22f440581c703ba 0x17446383d70cd2 0xf3c52988af0926 0xb4445d85b31172) (w 0xa41ab855f0192 0xf143d741c788e6 0x2ad4321857b0afa 0x71a0eec5c70bea)) (q (w 0x275a07fc0ff0f56 0x15a435a857d045e 0x1bd20e3c5f50b6e 0x16dc3a440ff81fe) (w 0x17bc482829c845f 0x193c2c5434585ee 0x10ae33a848a87af 0x412239ca210965)))) (q (q (q (w 0x10ac345404d809a 0x33a215c2df0d0e 0x262c2b7878f0c6a 0x66414e40cf8702) (w 0x2cc27984a48333 0xa5c36382f50167 0xbd62e48516852f 0x21ea0d7c5c1035d)) (q (w 0x195c28a448b8b4e 0xfa62e083e889e7 0x51a20bc5ab082d 0xdb40d241478b7e) (w 0x14561b68558834b 0x19aa28bc0ad15cd 0x169c0f94559838a 0x4e0ce801283e7))) (q (q (w 0x722b7c5a50d6d 0xb0407f401d8bae 0x19a635d8a308b17 0x18f425fc5f5097d) (w 0x19ae2e686950c76 0xee40d78669071d 0x127402f891108ea 0x13b22e2c3d70b8a)) (q (w 0x92c10a44e389c6 0x11d4418862d0c46 0xa8411744ed8c86 0x160a334c5f503ba) (w 0x160e343868b0cea 0x9ac31642df85be 0x194c23545098a12 0x27bc361801288d7))))) (q (q (q (q (w 0x18ec32382ba8cdf 0x111629984448cfb 0x1a2601486eb12b9 0x20c2356c5c91391) (w 0x1bc55a82150c86 0x1ade311824b060e 0xf143118613060d 0x15ec0d9839b0906)) (q (w 0x17d42db8569045e 0x1486290858c8d77 0x6bc1c7824903ad 0x1adc05646c18b82) (w 0xc36080068d6f 0x1b2635187208d8f 0x6bc360803907dd 0x11d4363839f150e))) (q (q (w 0xa407184868073 0x121e24380288d83 0x12a415185ef13b1 0x12a61bd839f0046) (w 0xcbc36e8465094d 0xfbc025802f020a 0xe841d786b90952 0x169c2b280d3083a)) (q (w 0x25fc4ba896d0382 0x1b0424386a31152 0x1b2421d84750072 0x19ec193805f093a) (w 0x31c2e9802d0926 0x34e05d802902ea 0x5d606186a3109d 0x188c41886150429)))) (q (q (q (w 0x1bc276432f8c86 0x34c3648ab50bea 0x5d4193805f093a 0x12ca069c5d30052) (w 0x6ac50f85150a46 0xacc158872d0e62 0x255c0d5c1c10b4e 0x256424989550b8a)) (q (w 0xcba159c029066a 0xacc2fa8ab500de 0x17c24e891108ea 0x31c05d80e3064e) (w 0x18041c5889b12c2 0x1be2e983cf01a6 0x38c20e86350f19 0x3fc2c5806e81a7))) (q (q (w 0x6c01183f480df 0x1a1415185fd036e 0x18ec3208475156a 0x17c24e86630d92) (w 0xa40ba83270ba6 0xacc4ce86628037 0x38c19388d50ba6 0x258446a80c70176)) (q (w 0x162c00d838b1136 0x4aa00dc06f01fe 0x25b44ba806f8382 0x121c35188a91262) (w 0x124c0ee8b310d82 0xb040148175064e 0x255a095c4ad09b2 0x774598895500de)))))) (q (q (q (q (q (w 0xc9c07189250926 0x4ac1c5889b11aa 0x6c07f84d90582 0x167200dc689095a) (w 0x8cc24b406f8c0e 0x1274345852f0cea 0x2a42095c9e3064e 0x6c07f812b0b16)) (q (w 0x18ac138881082eb 0x2042159c45f08d2 0x13a40b08171151e 0x1a1c18386130566) (w 0x143c29385230eea 0xcd4152802d019e 0x212407185bf0052 0xa2c38540cf8702))) (q (q (w 0xac415682610376 0x1002159c72d0dfa 0xacc0fe83070d02 0x72435980cf0c86) (w 0x212442285b30702 0x30c05d80e300ba 0xa940168493018e 0x16fc3278029066a)) (q (w 0x4ac34983d714a2 0x21140d58846819f 0x30c05d80e31092 0x22020d5c493018e) (w 0x72629580e708e6 0xcd434980cf0355 0x6c09581750e06 0x2a42067c0ff0052)))) (q (q (q (w 0x15720bac1150582 0x16b456241ab82fa 0x1aec42341fd8382 0x38c3358a5103fa) (w 0xa419a84930186 0x5d408a87030d26 0x33e06780ff0036 0xdf407f812b0035)) (q (w 0x11142ae401b819e 0x230a0bac17d01ff 0x4561be80c9022a 0x108200dc01b019e) (w 0x2cc445e40cf8abe 0x7f600d80fb0b4a 0xf3431f8003073d 0x5042ab84530706))) (q (q (w 0x1684244801d0bf6 0x1a1c341831508da 0x135c331863b0c7a 0x29a433d84ad07ae) (w 0x6c06480fb0b42 0x1b843e142b3819e 0x123c3ca809d102e 0xe8431587870aa2)) (q (w 0x9ac32f81910c26 0x7f42d288bd05be 0xa453484930662 0x16841638a7f01c6) (w 0x22cc067801b01f6 0x142204ec0c90566 0x10ac2b6867b135a 0x1684159809d14d2))))) (q (q (q (q (w 0xb3400d80c901f6 0x33e37a809d8036 0x237207dc09d0d11 0x6c33d82bf00fe) (w 0x33c07d8541013a 0x6c11180288037 0x22742d1889e80ff 0x1a8403f409d90ea)) (q (w 0x1b9a03fc01b0052 0x6c00080290d42 0x20c42f184be819f 0x25d207dc6570ad2) (w 0x1ada0c8c8a90b56 0x17d407d873f0912 0xb5c00085a1019e 0x196c014835705aa))) (q (q (w 0x1c8203fc07f0036 0x33e31d867307d2 0x3ee1ef842f0735 0x255a0fec27712d9) (w 0x2140144223939a 0x2c2410a40858036 0x27a40674277860e 0x1c0c4f183270c86)) (q (w 0x21400086a11126 0x7f2067c01b0052 0xa400080cf0d42 0x6b42dd40298036) (w 0xa603f80850052 0x22ea042c6430d0d 0xa9a067c88b0b66 0x24d4430883f0652)))) (q (q (q (w 0x59c0b682a78cae 0x24fc1eb89348567 0xc56042867085af 0x18aa194c2c511a1) (w 0x9bc1b3432f8c26 0x57a198c32105be 0x1a1a1efc5390112 0x19cc27b4147828e)) (q (w 0x5f44f48687088e 0x14cc0f743ef907e 0x9fc247832e83df 0xbfc386432f85be) (w 0xc0438642f985f2 0x126c48542fb85f6 0x1f8424a84b3067a 0x38c152802d1322))) (q (q (w 0xc0618782a885ff 0x18aa01ac035096d 0x109441c44018502 0x53c30f899a883b) (w 0x10960e882de8843 0x13720ffc6b103fd 0x10dc27b825f07d2 0x21409b813d09e2)) (q (w 0xc840c48af50386 0x38402641c3907e 0x125401a82fe809b 0x84a01ac99101c6) (w 0x374295898f0c26 0xa9c02e82df084a 0x12b416b82b31242 0x2bd2070c029107e)))))))) (q (q (q (q (q (q (w 0x1f0a0a3c321028e 0x208436f821382e2 0xb442b8832f0e62 0xc5212fc2a511d2) (w 0xb7c12f83210312 0x20fc49a82d71242 0xb7c1a6833084bf 0xcf40dd8a12854f)) (q (w 0x3a60748b1c8567 0x1a2c33a85fd0615 0x32c35c42ff8d0e 0x44c27b40bd817a) (w 0x2f605e82fa8617 0x111c40a830b026d 0xbdc49d80bd107e 0xbee143876c817b))) (q (q (w 0x1b0c3e380cb0025 0x20da065c2870e5e 0x674428430b8182 0xb4e14d82d2862b) (w 0x1c4a197c0c1109d 0x28b44d3433188de 0x1f5219ec33f01ce 0x1ff43f887331322)) (q (w 0x8ac31444258cba 0x304419422b8bfa 0x1f0438280168857 0x169c0ce81f307f6) (w 0x14c35940178382 0x87c19c870b11fa 0x79c3ad80e90566 0x169c06580171426)))) (q (q (q (w 0xa1c0e085890f9a 0x14e0ce82a5005a 0x22a2065c17b054d 0x119c3b6417b94ea) (w 0x1a1a0f9c287002e 0x19f4142814f068a 0x299c30142a78576 0x16441ed434593e6)) (q (w 0xabc319852087b7 0x34e06986370f1a 0x210a18ac31512ad 0xaa422d443b8182) (w 0x27ca22dc30f060a 0xcfc21244678382 0x2582212c52b01ce 0x11be476846d8d42))) (q (q (w 0x15da239c18305fd 0xe162d9819f070a 0x852243c3050b05 0x19d40d481410206) (w 0x40e2e585f50c86 0xcf224ac16b0f85 0x120c2ab433d8a56 0x262434689b6892f)) (q (w 0x34a24dc5a5074e 0x129e0e080d381c6 0x34e0e083a701a5 0x12a63f086d71195) (w 0xe9c2b7868d096d 0x1cc450f872f0f8e 0x1eac32184048967 0x171c2fa858f13ae))))) (q (q (q (q (w 0x12de014842c880b 0x119c3e586c503e5 0xb2c4688939116a 0x24dc31d86530c9e) (w 0x7ce0148897127e 0x225c2d980d31271 0x2cc2276c029126e 0x13b4194450989b2)) (q (w 0x12dc49f84ad0a12 0x13b60148921126a 0x24dc44b85b3094d 0x29e2253c3a70052) (w 0xb3c014893509da 0xa449a84b7127e 0x13b6014893514f2 0x21441bf82271669))) (q (q (w 0x16bc0ce848b0eda 0xaf445a42278aca 0x18dc24c822706ff 0x15bc24d88d10c12) (w 0x225c47f867b08ce 0x1fcc4c687fd0d8a 0x19743f889ef1322 0x89e01489370b5e)) (q (w 0xa1c14e80e90179 0xa447f819d0566 0xc6c17f40bd8306 0x21840c180bd116a) (w 0x1b143998897084a 0x16bc276865d0ffa 0x248449b893f1286 0x3040e140e98052)))) (q (q (q (w 0x70e32b8029095a 0x24e407488d106fe 0x24fc2768943044e 0x2182074c0291242) (w 0xa444b8425017a 0x19743fe86c50e66 0x89e3508942817b 0x24fc07482ff91d2)) (q (w 0x17f431440e98052 0x24ac347876888cf 0x122e3f880e3074e 0x183434880c50069) (w 0x1ff43f8848b0e66 0x23a416488b50cba 0x16bc01489430d42 0xb2445a403583b2))) (q (q (w 0x1a8416188e88917 0xa401a88d11286 0x24dc490893f01d2 0x30412f40358052) (w 0x16fc16588b501d3 0x34c49c80e30cb6 0x24dc0f980290b66 0xa444b865b0a82)) (q (w 0x97e14d82d083e7 0x14ac2544499854a 0xe84442449b866a 0x1b5c2cc89951322) (w 0x38c01781050372 0x20fc19383ee8a13 0x1456192827687df 0xfbc43045218c26)))))) (q (q (q (q (q (w 0x1484284849b02da 0x129c49c85bf00ba 0x23a419a8499116a 0xd4490894303e6) (w 0x7ce2768029112e 0xfbe01480350652 0xf6a24cc52b13ed 0x4d21b4c98f06d2)) (q (w 0x5c441084fd00d6 0x3ac078878106d2 0xd3c0be82a701a2 0xd140dc849910c2) (w 0x194c2d983a70aca 0xb7c1058943033a 0x225c02e80c1107e 0x7cc46883ef11d2))) (q (q (w 0xa449b892109da 0x16fc070406b806a 0x15044a1806b1272 0x23a444b80c10cb6) (w 0x13b40f988d107de 0x22d2035c029006a 0x7cc468806b0582 0x15c2035c0350052)) (q (w 0x24dc16788e90966 0x38601482c711a2 0x38449c864f01d1 0xb1c46880e31286) (w 0xa6c32d85410baa 0xb3445a40e18052 0xd4035802901c2 0xd6014892109da)))) (q (q (q (w 0xd2035c5ad01a5 0x12dc49f80e1880a 0x24fa074c029126a 0xa449a842d059e) (w 0x24d453c80e901d7 0x16d406940e98052 0x34e01488971242 0xdfa078c6bb0369)) (q (w 0x24e406988d10182 0x17d457a883f01e2 0xa449f80e9006a 0x384014893f05fe) (w 0x11dc1d984f681a7 0x172c13e87f90c5a 0xd401480e18bea 0xa417f80d301d2))) (q (q (w 0xa740cb85ba81d3 0x4d60f68a9281e3 0x7744f382f701e1 0x23a44a185710e5a) (w 0x234414380e3059e 0x24fc16682c7116a 0xa401a80d301d2 0x34e2168934806b)) (q (w 0x11d427b40e98052 0x18b419088150a8a 0x14c12d85ef107e 0xd449d87cd002e) (w 0x14e0148357112e 0x2054282803909ed 0x2cc4060883f0642 0xb1446880531272))))) (w 0x250c55782cb116a 0xf3c49b80e9127e 0x1cc029006a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,74357498236005666696560809),(9,7261835529744121302002566739337220),(10,1026920227353051177),(11,3984960646211910934569),(12,123709957988512),(13,139096274690133),(14,76472897032375288922161321),(15,6936718953624775114885),(19,106115691372716),(20,16979255381),(21,139103590424733),(22,1491011),(23,2287643984012358369288),(24,12544348975607361216585),(26,16980181079),(28,9335079445170329288791),(33,74357498236005667501695111),(36,138550545686580),(38,1261055727171272711),(40,99135754523020228232028167),(41,42041541363621646402638775595085258805),(42,31133566412661804285370376),(47,139101979713693),(49,7969916788280344584325),(51,544992731664138248),(53,463918595274367017),(55,13208945173718607781929),(57,8043748802220925706372),(59,1008905281101307956),(60,614080526102013752174391304312),(63,139099495915605),(64,98964167204916),(66,16980402364),(70,837764099362381959),(74,113260906021007),(77,9334921800490532733085),(78,1035953269896061033),(80,1787965339640979460),(81,7261652348774667755353967336112166),(82,7674633752569565028492),(86,1139536614907257008),(89,14363025563),(94,344403143776292215529692155148911849693237),(95,222655534047238),(101,139101174227101),(103,8412526037910505988148),(105,15033376852),(107,98964167467060),(112,9335083949319712481364),(114,123151745458229),(117,1139533863980441687),(123,9150553435095270719608),(125,114912321380484),(127,74961702787801061547827320),(128,864790093025452084),(129,1139548709803647145),(131,1013416031178432666),(133,1396146124410372127),(134,4685720713594600153096),(138,1139547060535492693),(144,9150634525732254580777),(147,65893393982529255817584773),(149,9335079445719279796381),(150,869298644079050780),(153,99135754568056224505733137),(154,9187519006128649609381),(157,1004406081668227212),(160,12483698857),(161,2398324448454615752712),(162,74357129229057803783684231),(163,9335174024610794676321),(167,16980476083),(169,1013428677844263113),(170,1121520017173192864),(171,163279624388616),(180,8560302678878136615108),(183,138551351042169),(185,1261061224729329681),(186,74961702787801061480702072),(188,9187550532977523703905),(189,105564391350312),(191,9335160514364218851516),(199,40878608940755437874414784485063458950),(200,1035920281728655465),(201,9076798001593970114583),(202,1013428677374386333),(204,11363464594523139973161),(210,262470492369558262365773406226),(211,224855832674310),(212,9335097462319832473769),(213,1013431975908991133),(215,127007486189734),(222,74357498236005667501957255),(225,626472621802627704192913563701),(227,1139537714687148200),(228,4685864852973475381279),(229,10847144912193109417990),(231,1013431976445862045),(237,1139514621720789020),(238,1139547610291962044),(239,1139536613296578748),(240,170158797617892902265811495991849829580804),(241,76472823137299957770125408),(242,1139547607808778304),(247,9150598490886981812383),(250,1049442079418499241),(252,1076487319165960318),(253,869283245211238428),(254,1035953267077488745),(255,402911604467305548626650698080924291088388),(256,13134568226422474448964),(257,92367366332456),(258,16912425057),(259,1135006070667681844),(260,119688268305299409180672066),(263,98962556592180),(265,1261048032200409105),(266,12483674284),(269,257522056942897136030431387656),(270,31433842382079912250097672),(272,106111328239668),(273,8486529217774857560160),(275,8120860737),(276,71335183677961894102442152),(277,1139541561568633005),(278,1067459227310989472),(279,129757876101284),(285,89464348038150891455676424),(286,98967322140813),(287,129757876101316),(288,1648378493358686257),(289,74961702832839809687953528),(291,106115691282591),(294,869298093920936096),(296,609136625549358428175966994566),(297,1040449725315408017),(299,131401304367238),(303,105565331456053),(304,89464348029149190027550728),(305,68010047279112320812572822),(308,106115355779241),(310,106115355779217),(315,139100369043628),(327,9298230997419579277484),(330,136905708314840),(331,619039843447665078387598647479),(332,5111776354931606614421562975297691),(335,6510248001),(340,12953534641),(345,11437553313092724973609),(346,138546988720212),(361,136351657033781),(363,1040442022895026260),(365,1396149423549374502),(366,100616656371776),(367,16979968157),(368,103915996954781),(369,106115557138606),(370,106115557081245),(371,74357461157846294518423702),(376,9076798003793396162710),(377,9298230997419579539660),(378,125907840344228),(380,14905446628856040898589),(381,11363649245956488470569),(383,12885893204),(384,139101174472881),(386,139101174472878),(387,139100905971886),(388,981897982156210240),(389,100066027552821),(393,128108607766600),(394,569520122381771855816628281385),(395,616568497283720817802066059390),(401,123153691705409),(402,16980025517),(404,136902150357046),(407,10470015029),(408,16644571233),(413,1013429776953188487),(414,4685864846376405737503),(416,981897982156111924),(417,4564081967968275707289125445165120),(424,869299194305134752),(425,549703412597448901392638066830),(428,981897982156128310),(429,15436906723),(430,123709957595281),(437,1135026966690889852),(439,7932955736241568268438),(440,1035947774888738918),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(446,136349911810133),(447,106115153690676),(449,1071980419862626473),(450,13134536697924534214661),(451,1135043454063018049),(452,125359358943332),(453,123155772080213),(454,10920940922624901677063),(455,1044962121036144816),(457,1013424828546850948),(458,8560320698774204096645),(460,125358017413317),(461,112163609419908),(462,125357748953220),(463,125358017388676),(472,70126110225837986101665990),(474,12027736550504854511622),(481,206716307021865),(482,139101979844796),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(488,12080627797),(489,2535558723118196651330077731618838),(490,9150598489234090483832),(491,136904701649097),(493,31435023117833409923301384),(495,68009715161141307633746065),(497,846764701547470995),(500,1108012517094449353),(504,86871888273438),(507,106114214510677),(508,981897982156013608),(509,13134568225872583925796),(510,18858582120),(511,1950128461331087391),(512,1071984268623224977),(513,4685864854622742921247),(514,139104932896936),(515,9076843046387410395302),(516,15053020595190753755202),(518,112709740839044),(520,1787975785739599878),(521,113809252466820),(523,89464975227449398050234376),(524,120406322233476),(525,12101532530700077006889),(526,8301899612812734611484),(528,9335124485015967522982),(530,4686017987457581506591),(531,1396198901773951014),(533,92369446150184),(541,123155772080181),(543,1139541012484046974),(544,8032676040055618502021884586524738),(545,126451958202433),(546,9150598493085333971064),(547,123708950970527),(548,1067476821644779680),(550,8781695141208258961583),(551,1062977070844739758),(552,1139536612759666865),(557,9335115465172194959549),(562,14905446628855839596585),(563,1139541561568526509),(565,136903694819511),(566,123153423269953),(567,123158188204128),(569,1139534413736411295),(573,16711868617),(576,117654254436417),(579,16980123822),(581,106114214166580),(584,1265562078530912324),(586,1261048029784490001),(587,123709958062285),(589,4685864843627626487816),(590,139102919237789),(594,119861130453138),(596,28412966787180675398361096),(599,9334903780586948034588),(600,900825487114215496),(604,71637415128356456089854150),(606,1071986468787191953),(607,9335178528762594345141),(611,999917878962077846),(612,886458763938104537795170590758),(614,1013428127551529110),(621,74962182511230070920511590),(625,2515281263158860604190494181310492),(626,4685864854622742945823),(627,257517825333530544712203034632),(628,31435023117832310411673608),(629,1135043454063018081),(633,1044962122311065775),(634,1139534415481462938),(635,119860593524820),(637,869299194304913553),(638,123709957578897),(640,8449527630047342829733),(641,105561505669184),(645,1116998269227999352),(646,109959283744840),(648,107599010100150317097918532),(649,13208332683068297371689),(650,16980025518),(651,76473118393303623680966832),(652,9335174033409303806120),(653,1121495274603675700),(654,105565330874422),(655,136904701649111),(656,139104261824693),(660,76473819464163364680597673),(673,117658213859413),(674,139104060399804),(675,1135030259923517505),(676,1396151622304055327),(677,8302034751047723458720),(678,106114751381520),(679,8302007724501753921695),(681,74357239909522245437104278),(684,108210298305266000844955695),(691,126034354072493372836585513),(693,1035950524204638342),(696,11437553318590417379350),(707,586846752337617685906125824068),(708,89767428043307229095829545),(711,16980590821),(713,139101174407332),(716,1071984270166769830),(718,13208364209366676987945),(743,74357498236005666696560806),(750,257522055762161382530610438152),(752,74357498236005666696650924),(753,76473819464163364680687788),(754,123708951290016),(755,4464580484184322654216),(756,267426484283635819374929559620),(757,1139547607807819828),(758,17613609726801645310645872814238875652),(760,15385147564608570695757),(761,1639378441399271468),(769,89464237222577360865640456),(770,1135037413527748780),(774,1396163717401862197),(775,74961961069238044528771208),(780,131407076245678),(791,981902380337037398),(796,9076798002144061571207),(818,126455917625429),(820,9335174024613210947765),(823,8621046651157975999391358970568708),(828,131407076188334),(831,136902150111284),(841,92369446412328),(842,1121531562515243209),(850,9334921800490532847776),(854,1139536614974365892),(855,1135044007442743360),(856,1769950938648330244),(857,1787965337157812228),(858,71335183677961894102401192),(860,1823994134176776196),(862,945855437886111891),(863,138550545711189),(865,3481897),(866,3547445),(871,117655865139286),(872,1531277205727518788),(873,3547409),(877,3449113),(879,3514649),(880,3547417),(881,99135754586077220420763656),(883,1026913082473914473),(887,3252517),(895,10957658747848140128288),(896,1265559329550417942),(897,10470015061),(898,3547433),(901,1783483730447679532),(902,1819512527466643500),(903,38085258972469627871150124),(907,1044961021591658672),(909,3350833),(911,126035017979635242799349786),(912,119860593524862),(914,549705528586604144961552375943),(917,1139538264443338916),(921,3547447),(924,12617996332616766644255),(931,1044961022799421613),(937,31133566403654604560826376),(938,8302007728897048961169),(949,37886892360031828942690908244428374024),(950,11363649245956354228265),(953,10773348927599706152964),(954,14610298737421724516418),(955,1062977070509400240),(956,16980082861),(957,9335178488075764588690),(958,1013431976379097248),(960,80273342496852),(963,1540278906820018231),(969,1013428677173125280),(971,864771401797632064),(975,1134987379439861884),(979,80273342496894),(982,8781695141207319584934),(985,963850593599782998),(987,819735405523927094),(989,447851144106606169269150298115495315161096),(991,8560050449808729636913),(995,3481959),(998,38387195256937462955900969),(999,1035908187637710950),(1000,136903694934185),(1001,1121531562515169481),(1004,1008886589873487968),(1007,810728206269186100),(1008,1860038328989499447),(1010,75564874335441879278280861),(1013,1117012568181407864),(1014,136904768757975),(1015,8560329705973257527462),(1019,136904768684247),(1020,1139538264174731440),(1027,138555109081185),(1028,3383679),(1034,139101979811997),(1038,13208413752811003355174),(1039,1026930674659663941),(1043,123709957972128),(1048,9335097462319832539309),(1064,544994935452770340),(1069,107598235323386772274618404),(1070,711649014467035166),(1079,123709488226505),(1080,12101519022650443767849),(1083,7564052382712339865754),(1086,123153691910240),(1087,999917878961578119),(1097,1026930674659958889),(1112,1026930674324283476),(1125,1261055728781877256),(1126,16912425025),(1138,123709958062287),(1150,32038895664264827462058000),(1152,8412616116501197168692),(1156,3099395317541934088198),(1158,136905774579814),(1160,1008926177124515936),(1163,1116972980930379896),(1165,7121298999746992775313),(1190,123709957603409),(1221,1540282755446382614),(1222,3416421),(1224,3383639),(1226,3383607),(1228,923346238124040346),(1231,28412966863747914834034705),(1232,8302039248048467902494),(1233,10469670965),(1234,1396149973036736534),(1237,6936696435076882391180),(1239,130300450209876),(1240,16980566252),(1241,9297884160865784561694),(1243,13208364209916567396422),(1245,9150310206077084893214),(1247,123709958062281),(1248,136904701575369),(1249,8302007728900270194847),(1251,3416405),(1253,8523368657784919367830),(1255,1278005),(1256,8389402677),(1257,123709555286176),(1258,136905774579798),(1259,16980418748),(1262,968384434159108228),(1263,139104999710901),(1265,139104999612573),(1266,864795044384989340),(1267,3416373),(1268,16980222140),(1271,3383655),(1272,1540300897388216351),(1274,1071984268623323333),(1277,1391646373409366038),(1278,36573843430019112808931369),(1279,10920940906132697063460),(1280,9076816018191838306482),(1281,136904701681880),(1283,1035941177416278183),(1285,1387141674270367780),(1287,1035941177416278159),(1288,9224371956382669463709),(1291,89464348029142593159110664),(1292,9076870068535266394247),(1295,3514711),(1297,9335160511064878760114),(1299,8412616123095850721344),(1300,1396185707164516383),(1304,100067437764742),(1305,11437445230550093045801),(1306,138548935098421),(1308,3514697),(1309,4685765758937125347336),(1310,1044961022799618249),(1311,67102393593621030745907350),(1312,12885925985),(1313,11437445230550092947487),(1314,153941761589256),(1315,12544240884268099321929),(1316,98966516178996),(1318,12101519016052702871593),(1321,8412616116498780954676),(1322,8412616117598292582454),(1323,1261024939570503688),(1325,7084401004151520624668),(1326,139100368961693),(1328,864790093025255476),(1329,1135012667737473121),(1330,3481929),(1332,12080873557),(1333,123709958054089),(1340,12885696596),(1341,1108009767241474203),(1342,136901345394752),(1343,100067638419510),(1344,1400667318371532822),(1345,15033172021),(1347,1040454673789214919),(1348,1032245),(1349,10920940906132697063462),(1350,1026918033095172228),(1352,100066027806774),(1353,1121523316177813670),(1354,9076811514592278274246),(1357,12080873524),(1362,2924825),(1364,1013428677844263072),(1365,123709555318944),(1366,1013430327178879136),(1367,136904834711624),(1371,138546988916820),(1373,1071982620496699568),(1374,68009715161149554038136982),(1377,100063947726902),(1381,9076816013242291151026),(1382,846767450393649285),(1384,11437373174605322436639),(1385,139100838797477),(1387,9076870068535266418886),(1388,1130533264211607716),(1389,9298185943824139460677),(1392,9261373529272213880982),(1396,1067452079008948356),(1397,103371459548720652998033478),(1399,1139531116677685405),(1400,968373436358566035),(1402,139104060186781),(1404,139104999710877),(1409,1396220891536703510),(1414,1261038134381240328),(1417,108202698242202934377373737),(1418,1396185707164639263),(1427,13245217148622695071785),(1428,1396149973036711967),(1430,9150553421901131186296),(1431,9150449855054633828516),(1432,16711999704),(1434,37480722203628425615786028),(1435,37480722203630075017445425),(1440,1013431975909269661),(1443,13134568226422339739653),(1445,8523395679932775022793),(1452,11216408561937858002960),(1456,1396146124343336982),(1460,13208337187768912715823),(1463,3088741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc074c0c11169 0xa40ef83210636 0x24d453c8039006a 0x24d453c80eb0052) (w 0x250c05e80398052 0xa444b89370b62 0x10942398860817b 0x16c405e88b50636)) (q (w 0x250c49b8039112e 0x14c45a40bd8052 0xb5c2e982cb1272 0x150401a80bd127e) (w 0xa44a189370072 0x17bc57a89a280a7 0x674162893f10a2 0x24e205ec029112e))) (q (q (w 0x234416280bd0386 0xa449b803900a6 0xa402988d106fe 0x77c18080ac80a7) (w 0x14e01c803500a6 0x188a05ec02905fe 0x163430383a10972 0xac439787c70b3a)) (q (w 0xcd4557848901c6 0x169c2b281c11286 0x24fc16b84d71272 0x150401a83cf017a) (w 0x14c4748039112e 0x11aa075c029126e 0x234405e893f09ae 0xa401c803501d6)))) (q (q (q (w 0x18f425f8518817b 0x24fc2e686950c76 0x14c47480bd044e 0x14e01c80350052) (w 0x71435c83390e19 0x1e0446880ab0c1a 0x183c03080650586 0x26dc1bd83a1075e)) (q (w 0x26344f78573103a 0x1fc40d081a30e66 0x197442887fd0fe6 0x196c49d88ff095a) (w 0x168c2b285ef0bae 0x175c3bb848b126e 0x23a413e83830c0e 0xe402989430d42))) (q (q (w 0x121a032c029006a 0xe0c03289390c26 0x250c35088e904fa 0x14c01c80350052) (w 0x18402387be80cb 0xa741e6835f032e 0x158417b845302c2 0x279c3a686870aae)) (q (w 0x122400e872d132a 0x23a414383350c1a 0x250c31d88d1116a 0x198c16382cd059e) (w 0xb5c2ec84d706b6 0xa42568065127e 0x14c01c8541006a 0x19e431e801c80c3))))) (q (q (q (q (w 0x24fc16b869509ae 0x23a4311826b044e 0x122407085f5015a 0x14c03085d10a82) (w 0x7601480350072 0x1ad201ac5c1071d 0x275c321831f0636 0x85201cc5f50b1e)) (q (w 0x76c257405384e2 0x19616488c680c3 0x2ae218842f0af5 0x2b64ba85a91261) (w 0x2f645e85a91165 0xbe2070c0e30ae1 0xec1f540bf817e 0x2b4c13b403b87ea))) (q (q (w 0x84428a40eb860e 0x686064893a81e3 0x2b5a0d1c3650d15 0x6ec2f641b58c22) (w 0x70c05082ae8387 0x71614380b9018a 0x165c2ca804703ad 0x7b6295873883b7)) (q (w 0xe0452385b30a21 0xba4097811e83e7 0x17a213bc149015e 0xe042d285650bde) (w 0xe844b4868312e2 0xbc4263858f0caa 0x13d44df8149125a 0x19cc49f8029129e)))) (q (q (q (w 0xa762ad855708be 0x1a0c30f87f70a85 0x1fdc49942a78ce6 0x19cc34182a70c3e) (w 0xf6c07188d0854f 0x198c2d283a70ca6 0x208402c89af1272 0x19ec4908b310c3e)) (q (w 0xa9c00d848908be 0x584339829d0d06 0x156c0c0817d0aae 0x131c1d085e68037) (w 0x16445884f50292 0x24842c788211266 0x6c00e845f0ce6 0x12242ab855b0302))) (q (q (w 0x96410a401b8aae 0xbc42638655140e 0x188430d8543082a 0x5240a6814b137e) (w 0x6c0be801d0236 0x1a1c11a85570ab6 0x150a0a4c6730d06 0x5f400e814909ea)) (q (w 0xf2a00dc55b0036 0x9dc08f84c70012 0x254a08fc68705d2 0x32445b41498d42) (w 0x13d409786868297 0x52a097c6730ab6 0x6344f1812f0052 0x123c339801b0ab6)))))) (q (q (q (q (q (w 0xae42cb414b8aae 0x214345861f0c36 0x18e4057827701f2 0x13d408f865505e2) (w 0x47e3398415093e 0x52c4ef818914d1 0x156a0a5c55b0ce6 0x4bc00d8557023e)) (q (w 0x47e00e89328037 0x155c244801b0296 0x1a1c19082fe8037 0x30445b412f8ce6) (w 0x23a44ef80e88297 0x19cc097883f044e 0x5c40b3881281d3 0x21640b2881a825f))) (q (q (w 0x19cc3bd414d825e 0x9c1738214844f 0xa7618f877884ef 0x2c426783cb04ee) (w 0x89c00480af023a 0x10540c18189015f 0x134424f865909ea 0x2ba058c5310036)) (q (w 0x13d424f8659082a 0x2be298801b09a2 0x21e043826d0d49 0x25412b842106dd) (w 0x133c02083cb010e 0x46c1a580f502be 0x10624f8659082a 0xaa42fe802706cd)))) (q (q (q (w 0x2bc1908af5022e 0x6c26884f50082 0x10605885310aba 0x21e45a8029116d) (w 0x25641080591241 0x10433989df0295 0x10600e80411082 0x106020867315f1)) (q (w 0x13dc057c5350031 0x2bd40c4813d086e 0x22d4060883f0642 0x10400e82bd1266) (w 0x46e0c489a28163 0x18a208ec3810401 0xaf445b414b88aa 0x1ad2100c0290192))) (q (q (w 0x2c2113c57d0462 0x14dc2ae42018402 0xaf453480b08463 0x2bc064834084af) (w 0x2bd40c4813d086e 0x10415e82570642 0x152a020c2010162 0x295a057c4d10a6a)) (q (w 0x16c44a340b180ae 0x13da100c899129e 0xf2a12bc62f0052 0xd02136c44b0016) (w 0x121427b42778906 0x6e298801a854f 0x14dc16bc1830ef9 0x1043db8b1510ba))))) (q (q (q (q (w 0xba629b80f885cf 0x134432a89cb098a 0x290c16483f885f3 0x6c29b885d067e) (w 0x3e217fc0410f6e 0x1f7c17f84c705ae 0xbe43e784d105ce 0x16840b442d78082)) (q (w 0xb5c4ca87f10cba 0xba4265416989a2 0x1fac32884c505af 0xdcc3d3841302d2) (w 0x134400d80730082 0xfcc2e4839e82d3 0x2a173c87f07da 0x134400d816902a6))) (q (q (w 0x2c29a82e682d3 0x1cc0b483770676 0xf120b4c4d10036 0x11f401b83ed06ca) (w 0xde1de84d10f26 0x1a0c173c63b15c1 0xdc17cc5fb05d3 0x5a420684d1077a)) (q (w 0x13aa01bc00d000e 0x16e42ca4169803a 0x66217fc64f0ad2 0x170c29441998606) (w 0xc7e35087a68603 0xcee469802911a1 0x15fa1a2c6a311d1 0x1bfc0f5434b8b72)))) (q (q (q (w 0x250202dc26500b6 0xb1447441eb8d3a 0x23a400e81ea869f 0x106a0f5c943058a) (w 0x294c459888b019e 0x43442a40cf916a 0x15fc574857a86cb 0x5840aa43698b8e)) (q (w 0xdfe2fa822e86df 0x1c9a1c7c69f122d 0xe9e14387230cde 0x28a1d9c1831385) (w 0x28e06886350a6e 0x13121dec5e50791 0x1ae21e2c65109a6 0x18e21edc0bb018e))) (q (q (w 0x744c143ed8a62 0xfd605c86b087df 0x261a210c5bf0c55 0x10b600e84258d52) (w 0x24c20dac3c10369 0x1aa44b0443180d6 0x11ae22c84c488a7 0x94211dc05d0475)) (q (w 0x55c30140438086 0x233447d415780ba 0xbf617e81c288e7 0x8fa23ec5b513fd) (w 0xbc21bfc37f0a02 0x15a41a542f18a62 0x122e0ef81dc8697 0x15a4486831705fd))))))) (q (q (q (q (q (q (w 0x17dc2e5862c862f 0x1cc1db80068933 0x158424189a080e7 0x1a7446343b78ab6) (w 0x12be34e88ac894f 0x109a259c01d1189 0xe8437d84c7132a 0x12de25988b6884f)) (q (w 0x146a25fc8b308f6 0x184c16f44cb841e 0x13ac042817889d7 0x2a6c09480610b7e) (w 0x122a0bcc8c5041e 0x29844628a9b0642 0x100440b448b918e 0x222c067813308be))) (q (q (w 0x13ae1e788b514a6 0x13e427f8b350239 0x13ac3b387bb131a 0x22bc2ce85130c0e) (w 0x1d4c0cd81c10b5a 0x22d41e78a5300ba 0x2cda275c8bb1116 0x1b4408e80cf08c2)) (q (w 0x271c4c68a3903d2 0x1f2c3e287c90e0a 0x19fc33081c109d6 0x5e445e85ad115e) (w 0x22ec45a83cf14a6 0x222c25f805d0916 0x231c35188ad0996 0x14f417c834088c3)))) (q (q (q (w 0x163217ccaef098e 0x13ae2b285ad164e 0x1c64068817304cd 0x21545b483db05f2) (w 0x1c144f78a2903d2 0x1dbc3b287330dc2 0x1d4c0cd85ad115e 0x13ac1d583a100ba)) (q (w 0xffc42a41738382 0x17f42b982470f82 0x11ac1a042f98bde 0x1a142a286290c8a) (w 0x614140836705f2 0x33c099845f102e 0x294c27583a102e6 0x205433f88b50382))) (q (q (w 0x118410788ad00c2 0x16b424588bb0aca 0x2a6c0948179117a 0x22dc32884cb1116) (w 0xf3c46388c50966 0x2aac1a04133897e 0xd920b9c01b1552 0x58415282d10306)) (q (w 0x61623b827682f3 0x1b0c40b826503d1 0x41441a86dd030e 0x17ec17480d10186) (w 0x58400d805d0682 0x83e462808702e6 0x61410785350aad 0x5e433f88ad0036))))) (q (q (q (q (w 0x12fc02e84d302e6 0x231404388c703b2 0x13ac1d081331172 0x12fc1e78a530b4a) (w 0x14dc2ab41798ada 0xcac30c822a841f 0x2914173427793ca 0xc3a783cb0db6)) (q (w 0x10e4132839d06be 0x9dc0c38131102e 0x1a0c345867505ee 0x155c29a83410bf6) (w 0x22b41078855066e 0x6140bc81c10cfe 0x134c00d817302c2 0x23141e788c7010e))) (q (q (w 0x12fc02e856d0b0a 0x4c645a81331172 0x4cc45c84d30fa1 0x231404381311116) (w 0x194426982948263 0x4c445d84b702e7 0x22da098c1331172 0x4c445e801d0a3e)) (q (w 0x4c646281331172 0x156c2b085310309 0x4c425388ac8267 0x21540b18b0c82f3) (w 0x194417881850766 0x21543aa8816841f 0x4140b0816302d6 0x4ca107c20f01a2)))) (q (q (q (w 0xcfc46342778312 0x215459888bd1486 0x1b5c4ca81330306 0x17413b8835041e) (w 0x5e433f82cf1116 0x194433185d31166 0x60c1db413389a6 0x19fc0e081c910aa)) (q (w 0x222c45a849309ae 0x22cc035867e841f 0xb3c45b888b041e 0x81a099c8bd0266) (w 0x2cc53d420f810e 0xa5614581c284ef 0x19fa173c2cf1115 0x1a6c09842f981c6))) (q (q (w 0xa3a195c8c71186 0xa3e172831d0c26 0xbfc2cb80470779 0x193c34a85b90ad2) (w 0x165c0238a30863b 0x2c0c1b340478b2a 0x15b40f9828f0c6a 0x85c14a435f8cf6)) (q (w 0xcb412382ad0562 0xb94309831c842f 0xd7c45d821706ce 0x19fc44580bb018e) (w 0x22cc0618835059e 0x271c4c683b709ae 0x262c3ca878f0e66 0x124c25688bf115e)))))) (q (q (q (q (q (w 0x4cc09885bf116a 0xcac45c88c3118e 0xbe646182f9027e 0x33a1afc67f1185) (w 0x117c2448569059e 0x6e430384210b2e 0xd7c19f8a290d2e 0x287c3998a65101a)) (q (w 0x3744c587950f22 0x22d433382f910aa 0x4cc32781310b7e 0xcac45c88c3118e) (w 0x4441728136819f 0x1b84058885514d2 0x22d4071898b0f2a 0xa0440b82a904de))) (q (q (w 0x19fc067827d1116 0x62452440cf9186 0xcac45c88b5019e 0x22e428f8132819f) (w 0xbe646188c70656 0x86a059c0b30531 0x22ec2d9850f129a 0xea40d3429980ba)) (q (w 0x141c204835f09ce 0x22bc2d9805d0532 0x149c2918131117e 0x294c45d84931166) (w 0x14ac42a818302aa 0xbe445b80cf0a1e 0x22e446188c7116a 0x55646182e70656)))) (q (q (q (w 0x186c17282270271 0x2cc18e855d0c26 0x15a416782c514d2 0x60c2df88b502aa) (w 0x33c287852b10aa 0x4cc32782f9116e 0x19ec463832b1172 0x1c5a059c8c30262)) (q (w 0xc1422840cf88fe 0x19540da413384de 0x6d62fb823e82ab 0x4c4113c0b3095d) (w 0x54c3c983408533 0x21c268801b0312 0x230c45c81011536 0x21e463867b0262))) (q (q (w 0x230a080c2811235 0x21c33d813101ae 0x54e2db8154810f 0x89a0aac2810979) (w 0x89e04388c50d32 0xa62043c087040d 0x1dc46142998cb6 0x14d41a040778532)) (q (w 0x16f40d442998a62 0x10d41cd41a98ad2 0x3141fa40218042 0xb9e24a881685cb) (w 0xbe632b83bf0379 0xaea195c2b90d79 0x195c0e8844d04aa 0x3451e83c884ab))))) (q (q (q (q (w 0x15a43f784550683 0xd7e25184a10012 0x10cc1cd83e90019 0xa5c150857f0afa) (w 0x191400285690cae 0x165a14bc4a30942 0x195c14b82b706be 0x3bc1a042978ad2)) (q (w 0x1fbc2cb82bb08aa 0x193417786770012 0x195c2b48291052e 0x195c14b8a7b0656) (w 0x1d1c10a40098ad2 0x3be004856903a2 0x6c42be82350545 0x2407785cf0363))) (q (q (w 0x2614885690cae 0x3be4c1816f130d 0xa8c10a84a51595 0x15f41e485f9082a) (w 0x8d600181b3072a 0x95418385e30d0d 0x195c0ea87ef008a 0xa5e2b488310522)) (q (w 0xa5c3c0807f0f65 0x250a03fc2bf0012 0x1a643d342978d32 0x1a7434d88ec856f) (w 0xd0633d816e8657 0xaf41a0869b12b9 0xbe41ca87a68683 0x261400085b51262)))) (q (q (q (w 0xd044a988a91286 0xd060048569057e 0x113430b83c90fdd 0xe54151830703a2) (w 0x15a403f80030366 0xd04077807f8522 0x8d41ba40ef857a 0x165c2ca844d03aa)) (q (w 0x2414885690cae 0xa442b481b0846b 0x15ec30d85568363 0x1294277840f0736) (w 0x137407782ef0c9a 0x1fbc02282c10576 0x15a432b82f903aa 0x75611a80090522))) (q (q (w 0x1e7c1608699122d 0x240ea87a705df 0x1fe0d8821500fe 0x193400384ef0aad) (w 0x137417586110c36 0xb041cb82a301de 0x6cc1ca857f0afa 0x15a432b821500fe)) (q (w 0x1fe0d882350522 0x1141ba83950791 0x74430b82550fde 0x24148856900fe) (w 0xf1c0de4045846a 0x1844003407f8cae 0xbba077c373072e 0x6cc20681f90bea)))))))) (q (q (q (q (q (q (q (w 0x2804077857f0af6 0x16540e881b1042a 0x2414886570b36 0x3be2b4804500fe) (w 0xe5c0038a010bc1 0x6c41ba81b30afe 0x1fc00482910cae 0x11407783c10ad2)) (q (w 0x11624f8a228013 0x20ba004c5b70011 0xa44a7407f82ce 0x8f421c40ef927e) (w 0x6f62dc83168363 0x10420eac1a70ec5 0xac211ac2090176 0x8f624980e31502))) (q (q (w 0x195c01f824f03ad 0xfe2ca859908ba 0x6f212ac11102b9 0x1a8c21641bd8b0a) (w 0xbbe0c083de85d7 0x33a17cc49f07d9 0x16bc37140cf8b92 0xa9e23c82a6860f)) (q (w 0x4a180c63b0601 0x17d41bf4013850e 0x8ee2d6823a862f 0xd0649785a912e5) (w 0xd7e4b985a312d5 0xb241b2c16f08e5 0xa4103437f8052 0xe7634c88de872f)))) (q (q (q (w 0xf441cbc0c9072d 0xdfc1e843b386fe 0xe76014839c86ff 0x6c62fb81b105e9) (w 0x21aa17ac009072d 0x7be2a089b303de 0xa0630382811575 0x203405886971056)) (q (w 0x18c43f08a1f0dae 0x100c19f88f91316 0x38c01486a10a56 0x14e41dc803e872f) (w 0x6d21dbc4890c22 0x23340f743bd8722 0xdac0f7c65b095a 0xe5c43583b7077a))) (q (q (w 0x237c00085a10ad2 0xa41d988a705ea 0x2c42a642f58d32 0x1b8456888fb1576) (w 0x1ce407387950e66 0x23840dc850f10da 0x6bc01f83b71152 0x16840fc87210772)) (q (w 0xecc2b484890002 0x9240ed403f85ea 0xfa073c6270b2e 0xe440d8403f877a) (w 0x2432b83e90e42 0xecc2b48489007e 0xbd4381403f85ea 0x6ae29981aa8363))))) (q (q (q (q (w 0x13c4466810711f5 0x2d0423941db8052 0xfc0d883d103b6 0xfe244802905ea) (w 0x6420d8c3f711f5 0xe740edc00106fe 0xb244534249807e 0x13941cb88c502de)) (q (w 0x7bc17ac0290d32 0x76c12486990052 0x1acc22041db807e 0x233416e41ef86f6) (w 0xa400086990322 0x23e2124c1db007e 0x229c46680290586 0x92416ec9730b56))) (q (q (w 0x76c01f80010052 0x401f82dc83b7 0x26cc2ae42498052 0xe0c17a836b08b2) (w 0x5bc350827d019e 0x229c0ed84890a82 0x401f89730b56 0x261c014824911be)) (q (w 0x1a9c0d840cf8052 0x143c5a041b1819e 0x40d8819083b7 0xfe0678699007e) (w 0xa41af869903f9 0x229a067c001007e 0xbca0c8c96b0b62 0xd5411641b193ea)))) (q (q (q (w 0x8340d581890586 0x196066806483fb 0x7e430281fd109e 0x836309827d0c5a) (w 0xa3c09c82ed06cd 0x854032884f0312 0x184c10685ff086e 0xa413e862d0706)) (q (w 0xfc24480010b42 0xa43738473019e 0x14fa032c03f0002 0xa3c5a08367048e) (w 0x18b42ff840f0312 0x836061884c8273 0x12242d084ad0272 0x33c0b7827d006a))) (q (q (w 0x1a64000803f0322 0x83209cc02900ca 0x4e41b5860503fa 0x18b41c180350c26) (w 0x1a640b7819104fa 0x42d0802900ca 0xfe067803f0912 0x229a032c47708b9)) (q (w 0x22a2067c92f0b6a 0x23ec49885b507ee 0x401488cd0d32 0xb2435f4139807e) (w 0x4e44c380cf02de 0x601f80010052 0xfe05686990681 0x2b608280df034d)))))) (q (q (q (q (q (w 0x13e056804f034d 0x23dc474800111d5 0x79c00883a6815b 0x6740e085891416) (w 0x6b407d80e68023 0x15a432a85950366 0x33e2db823f045e 0x61c2b08aad054d)) (q (w 0x39e00e894881bf 0x21bc2ab826d0789 0x199207dc3710a6a 0x239209cc939064e) (w 0x134c07d416f8a6a 0x1a1c34586450bf6 0x39c269801b0272 0xc8435088f081f7))) (q (q (w 0xdc209cc97513d2 0x19920c8c4830032 0x24e42ae8191093a 0x3ec22189708323) (w 0xdc20fec18911e2 0x64429a85310272 0x39c07d897103fa 0x254429b886a81cf)) (q (w 0x250207dc0e1162a 0x287c28780e31316 0x3ee46280fb0e62 0x1fb209cc0c91281) (w 0x1afc4a041918ba6 0x8b645382cd03fb 0x8be199805d0951 0xb8211fc5b3142d)))) (q (q (q (w 0x1214038813b014a 0x5b41b5882b109a 0x14cc29c816102e2 0x8bc36b886b020a) (w 0x3ec071805d0fc2 0x8b42878987066a 0x291c06184e281f7 0x124c48c897b12d6)) (q (w 0x20c0e983528277 0x20ac12880431526 0x1e1c0b081710742 0xa9436f8a1f020a) (w 0x15a432780e306ae 0x58439240438b72 0x1e543708105080e 0xe8422a87870792))) (q (q (w 0xac40dc8a930b2e 0x15a42dc80430e62 0xcd41ab82a5095a 0x126c435864f01c6) (w 0x1bf44c6885a8087 0xa2c0e182610336 0x16cc15682b10c6a 0x262c211813a83a7)) (q (w 0x299450f8a4710e2 0x1cb43978731138e 0x31c05d83a303a6 0x25ac56d85b309ce) (w 0x17424989730086 0xcd44a080e300d6 0x7642a0891912f6 0x261c07d83cf045a))))) (q (q (q (q (w 0x15c0b8821c8087 0x143c1b7810481f7 0x287c1f9898b0096 0x8f439883a10dbe) (w 0xcd40e080e30562 0x12244c3897312a2 0x135c59885d30322 0xba09dc941045a)) (q (w 0x14dc0b084c701a2 0x117c1d0886b1386 0x70420d84eb1476 0x25cc2d0896b15b6) (w 0x17459887ed02e6 0x261c19a84d3045a 0x4ec497804312a2 0x7541da41d39282))) (q (q (w 0x74e51c81d283ab 0x24bc021851f12a1 0x28c435421d8276 0x16b452182b10556) (w 0x1f2410e89730382 0x261c19a81d30e62 0x24bc021895109a6 0x4a021c22d0276)) (q (w 0x1cbc3e386c3018a 0x7f2051c2af0027 0x10e02188f90596 0x10c46f82c10261) (w 0x260a021c9410192 0x260a098c0430002 0x261c098895f0d3e 0x1abc09885468277)))) (q (q (q (w 0x4c64c3813b0d7e 0x8645b0809704cd 0x13c0df81e903ce 0x102435980a10e36) (w 0x21c4526843d0eea 0x271c2f88a390062 0x1fec39986e10e0a 0x234c1e187fd0fe6)) (q (w 0x2544165894f057a 0x240c00a89450256 0x16cc2b681d91296 0x2ec063805d0702) (w 0x30c42080c9116e 0x1a744a9403191d6 0x30c0958840812f 0x25140ec809712a2))) (q (q (w 0x15b406488b7002a 0x10dc30240318062 0x9ec0294097846e 0x37438088ca80a7) (w 0x196c05981788143 0x3761ed870c8167 0x4ee05980811185 0x2cc46180410091)) (q (w 0x22e2024c13b115a 0x2cc461804901ae 0x1de03b88c68093 0x2cc46180811159) (w 0x2045a08a688103 0xb9c41a40d780ee 0x17ec40a860702aa 0x1a6431888c50d2e))))))) (q (q (q (q (q (q (w 0x215419f80db1652 0x35c28785370532 0x1fc439986e11012 0x1dc45a865d0ffa) (w 0x231c02488ab0102 0x231c10780b31186 0x294a024c0b31186 0x230c07486730b1e)) (q (w 0x28e41ee82070166 0x205c02c865d0ff6 0x12422f848f030a 0x2cc46180771166) (w 0x2cc4618087118e 0x89c4634049918e 0x35e2418498810f 0x9f406b8317040d))) (q (q (w 0x2f448085b51116 0x230c03b80811166 0x21c02488c70166 0x1640b280668093) (w 0x20622b8a0e80ef 0x1a12043c5a31291 0x32402440b388b6 0x35e5218948817b)) (q (w 0x24ca09dc2e30091 0x35c43141558192 0x9341a68257035e 0x1a2c28a86730bf6) (w 0xc6c02088d313be 0xd9c19682c91132 0x24cc01889230636 0xaa206bc2c91132)))) (q (q (q (w 0x1ff439980d701e2 0xb2444c89470786 0x554024831b13ae 0x1a64475894512a2) (w 0x35e4a986a10d3e 0x251c100800f010d 0x21419280f10c76 0x196c18d89df13ae)) (q (w 0x304024400f8b42 0x35c0c48841001e 0x15c1c18898801f 0x185403b80671246) (w 0x1a2c33985fb0c5e 0x304024831b13be 0x208c0c4884102c2 0x60c43180db0316))) (q (q (w 0x9bc02088d301ae 0x2512007c00f090e 0x122007c00f0d9e 0x1a644a940878592) (w 0x47206bc00f12a2 0x23aa0bcc65d16de 0x1220a4c0d70292 0xc449941858636)) (q (w 0x15a42db87468063 0xa2c19c871e835f 0x1a7447741d38cda 0x806146829483fb) (w 0x81e4a881311281 0x23f2107c2cb0091 0x704051405780ae 0x1a6c00e82068147))))) (q (q (q (q (w 0x87606489431266 0xb6c02b4227841e 0x79c2ef821f0566 0x1f342c480130022) (w 0x7040ce85a7002e 0x5e06488d08023 0x28ca02bc0c909ed 0x32449b40138026)) (q (w 0x87e064893883cf 0x89a116c0c9112d 0x324490422788f6 0xd342fc844e845f) (w 0xa3a11bc361048e 0x1874114424986c6 0x89c117820e84a3 0x198c3288948844f))) (q (q (w 0x274c54142679382 0x9b426b8a8284db 0x89e1078227045e 0x11ec136c0c9023d) (w 0x1a544e88a8284f7 0x174c33184d5040e 0x32408d8934851b 0x194410389d10237)) (q (w 0x87408d428d851a 0x9ec146411b844e 0xc2a10ec227045e 0x274446a428d8312) (w 0x2a22146c8df051a 0x99c0f383570022 0xa3426a85d3095a 0x89c117827b0236)))) (q (q (q (w 0xb3c162822d043a 0xa1c051411b841e 0x8762998a108147 0xcba113c2bd0091) (w 0x6540248a350d32 0xaf4020848909a2 0x12453489a2832b 0x5240008296845b)) (q (w 0x6540208267840e 0x2104000883e832b 0x24bc34c893084f7 0x6560ca8041051b) (w 0x16dc2fa81330c59 0x6542868924851f 0x3e00e800e852b 0xd241828779004d))) (q (q (w 0xa5e00e8944804f 0x24a14cc69f1151 0xaec0a8803d091a 0xd432582590c56) (w 0x195c279861303a2 0x67414c40358b82 0x226a049c21f10a2 0x17bc1c48093062a)) (q (w 0x9bc1a880350d16 0xb0c0ef84870422 0x9c1138295032a 0x10a41c68908804f) (w 0x3240608575108e 0x1db42b386350512 0x1ff43628705033a 0x197421587f3131a)))))) (q (q (q (q (q (w 0xc8417b809d0712 0x16641dd800e806b 0xd42e0861303a2 0x744a34035860a) (w 0xa540ca80348127 0xe2013c227004e 0xb0c14a80270b92 0xb3c16581c6804f)) (q (w 0x6a4180858e806b 0xd6334803505a2 0x280c01a84d50675 0xe6023862a806b) (w 0x2384023c69d1191 0x54601a88df013b 0xc3408b8189026d 0x33410a8359106e))) (q (q (w 0xe4a066c5f90bee 0x15ec2be862d0046 0x18443098251019a 0x15a4165867f09ae) (w 0x3362dc8a0311a2 0xe618e85550071 0x15a43278151019a 0x280c46a84d30b72)) (q (w 0x334167809c819b 0x238204ec03511be 0x10bc31640cd8d36 0x15ec11480230736) (w 0xd406688de8047 0x101447c4035813a 0xd416282c70a06 0x261c1638404813b)))) (q (q (q (w 0xd404e86a90d46 0x33634d88f8813b 0x257a08bc4d30035 0x1a7454441518086) (w 0x32447441958092 0x2402481950353 0x6562028151058a 0xd20e3c69d1285)) (q (w 0xd4163809d032a 0x2762428560806b 0x1220cac537039d 0x1a740a841cf802a) (w 0x846160804883a3 0x24ca114c8d51506 0x1a740d441eb83d6 0x7ae06481ea84a3))) (q (q (w 0x2f212cc17d1521 0x3243c042898596 0xa9e16080bc852b 0x1fb416081eb0091) (w 0x8a20f5c5bf0452 0x29fc46842b387ae 0xb8409e42bb83d6 0x14e41ac8071014a)) (q (w 0x206424781ab0aba 0x123c57540a582e2 0x994231809e857b 0x98403482bd1032) (w 0x1d9438286d31322 0x8241d18a4d0ede 0x16cc46c802d0a0e 0x96402e80c30926))))) (q (q (q (q (w 0x91404c409f8d96 0x11a454580690396 0x7e2034c05d04ca 0x11c420f82f30d3a) (w 0x98452683a300d2 0x1c143698a650356 0x86c3c5878908be 0x1e0c365809f148e)) (q (w 0xf6c0d386b30df2 0x215c12c80a5009a 0x124c2d985851196 0x2ec02e80c3106e) (w 0x13601688d7018e 0x291c526805103c1 0x1b6436e89c714ca 0x10c05d80c7009a))) (q (q (w 0x234c19d85b30926 0xb343f688c9111a 0x233c52a82bb0596 0x235c46c802d0566) (w 0x16fc0f588d1006a 0xa2428e40358452 0xa9c026c03511a2 0xb140d48035053e)) (q (w 0xd602682c10092 0x13630883c10b31 0x2f2028c2cd0091 0x7e40de4069859a) (w 0x2661bd881f036a 0xb840da82771331 0x1d1c30981f9042a 0x29344b6831d0ad2)))) (q (q (q (w 0x58424781ab0132 0x284082882d10da 0x24c426c805d0426 0x1e4453285bf0c9e) (w 0x12d43ca86e10e06 0x22a44a980e30926 0x27e598803500d2 0x27c050c4d708a5)) (q (w 0x254c59880290262 0xa40508130813f 0x26425540a192a6 0x19204cc9530926) (w 0x1c840fc882d0112 0x5f437088270426 0x149404c886d0f16 0x13641d080e309c2))) (q (q (w 0x28449887030a1e 0x254c01a8b31013e 0x69424888ca80cb 0x69c3d480650a5a) (w 0x25fc152802d0176 0x22a402e80350926 0x24c41d483a300d2 0x28426c854112a6)) (q (w 0xb411a8b31013e 0xa4098897f054a 0x24c41d483a3006a 0x2cc404f80a112a6) (w 0x26427081a480cb 0x2ec35982090956 0x262c3c789c7018e 0x24c41d183a900ca))))))))) (q (q (q (q (q (q (q (q (w 0xb4071809f0142 0x4c4249897f054a 0xd459889530052 0xda2032c0bd14fa) (w 0x192044c0030736 0x77421240998a3e 0x540de861305c2 0x3240248065095a)) (q (w 0x12453e809912c2 0x1a445440158192 0x270200ac703002a 0x250c032801509aa) (w 0x1961758960802b 0x1a6c00a406992a6 0xab410082b08133 0x23b204fc2a5005a))) (q (q (w 0x1a7400a40a18d3a 0xb418182fc814b 0x24c4b541a5854a 0x239c4cf881a8127) (w 0x6f60b0841d0a56 0x272018c031128d 0x193c01c409d830e 0x16e42b48035054a)) (q (w 0x19240c9802e8073 0xbe2cc85950372 0xe8c2498235148d 0xcd400a41938752) (w 0x2940a841cb806a 0x24d42698933003a 0x10220f0cb3111d2 0x7b4291817708d2)))) (q (q (q (w 0x264410d81051316 0x1e1437682090dc2 0x1ac40d386b30f16 0x2ec1d183a90326) (w 0x16cc3b580c3018e 0x38c152802d11de 0x6f20bbc05d11e6 0x20e452d8137030e)) (q (w 0x184c10a82770186 0x5dc2b481af0072 0x223c26b88e7002a 0x38c24980a511da) (w 0xb345988035095a 0xe60f080490c9e 0x4de47684d311d5 0x4da0bbc0311245))) (q (q (w 0xe65988039014a 0x226426b840502ed 0x5c401740a5928a 0x2194129853d104a) (w 0x184402681b91476 0x17c24e8911150e 0x249402e80c31086 0x29426984d51136)) (q (w 0x740f281cb002a 0x16fc166803902a2 0x2cc402480350c9e 0xbe02482cb03c2) (w 0xbc02481e50199 0x54351820f002a 0x1354497402f805e 0x9b40174039840e))))) (q (q (q (q (w 0x134c1a28934809b 0x51c11640a5809a 0xbc14d8935014a 0xbc064804d09a6) (w 0x296064802e809b 0xaba026c04d0029 0x180c37d899501fa 0x2cc2066c05d050e)) (q (w 0x264541404d809a 0x1344e0803909ae 0x239a01cc02f079e 0x2944a040fd8236) (w 0x26604c8137809a 0x15f20a3c2cf112d 0xe4017829b0046 0x24d2011c5b90ad2))) (q (q (w 0x26428f80a5814a 0x63c2fb80888133 0xba011c31d0046 0x1c2a044c09902aa) (w 0x6ec152802d038a 0xa1c0718995055e 0x55e06681568133 0xba0b8c69b026d)) (q (w 0x4d41a541778342 0x8404b80830792 0x18b405480a70c22 0x25413f848f0c56) (w 0x12b401c804d112e 0x32402e804b0112 0xbc14d822d02fa 0x265410b83668097)))) (q (q (q (w 0xbec2ee872304b6 0xb449b82490b66 0x15a40114083854a 0xbc14d8035054a) (w 0x193c04484ad0072 0x20c0d280cc8047 0xb3c44b8023126e 0x12c082869d11d2)) (q (w 0x2e4062822d02fa 0x134017829b0192 0x540bb803501c6 0x262011c089026e) (w 0x23a2025c2870332 0x12c026c0c9028e 0x265430680e10672 0x8c36c86d713ce))) (q (q (w 0x540bb8035005e 0x5c40528089026e 0x12c2011c5bf002a 0xe4011804b8236) (w 0x2482011c015026e 0x225a041c85f0806 0x24dc0dc82cf02ae 0x1a5c303831d0b32)) (q (w 0x62439983a1101e 0x2c5419f852b067a 0x38c2568861139e 0xe4041866704a2) (w 0x4dc00a8023050e 0x32401a802f0112 0x8fc4aa4083805e 0x181c3ed82ff0482)))))) (q (q (q (q (q (w 0x203c02e869705ca 0xea41d1889b0d86 0xb3c39787330742 0x2c5419f852b067a) (w 0x161434d88650656 0x22401782a5005a 0x4dc00a8667006a 0xe402580830046)) (q (w 0x562df8015026e 0x92c10586050eed 0x12241d882f30cf2 0xbe3288a948047) (w 0x225a01ac3190091 0x134c2ad40398512 0xa4c1a387e48107 0x36c03b40898632))) (q (q (w 0x256268856080ef 0x22a204bc5c10f59 0xe444780998d3a 0x1a4c02f80bc814b) (w 0x29c0b783f8814f 0x29e44b811709a6 0x29605380a5114d 0x226400e8099114d)) (q (w 0x2660528039111e 0x1a4a052c8150d25 0x29e29a84771682 0xfe433989df0179) (w 0x1a8444780a5014e 0x22a404c88a5112e 0x80c453801d1132 0x226a04cc099114a)))) (q (q (q (w 0x5ea052c0990532 0x229404c889b0072 0xa8c0244039814a 0x29615f80488133) (w 0x122053c2910091 0xc4402440a98526 0x3160d68048817b 0x122066c1b30091)) (q (w 0xc9c02440e18542 0x4de4f18048826b 0x1220a3caf10091 0x17c0244157965e) (w 0x4b6096804880bf 0x1220b8c5930091 0x277c0244107820e 0x5ee24e804882ef))) (q (q (w 0x1220c3c29b13c9 0x4ac024418f94ba 0x64e1ca80488257 0x1220ccc1f50091) (w 0x3c402440eb81d6 0x68628a804881e3 0x122004c0090091 0x6bc02440cf819e)) (q (w 0x69e14d8a7e834b 0x1220d6c5210091 0x5244a740498112 0x24fc00a89388113) (w 0x6ce0aa820e835f 0x6ee0d780291291 0x2f605480bd0131 0x134455682430ac1))))) (q (q (q (q (w 0x2b0c46f40af815e 0x7160be8826837b 0x257a0e5c18513ad 0x786476892503c6) (w 0x7fa098c0290261 0x30c03040d981b2 0x7962fd868b03c7 0xc240d4869911f2)) (q (w 0x23a447d85350a62 0x212a0f5c01511ee 0x17242bd41ed84f6 0x23aa0fac3910bee) (w 0x6cc4a741f98366 0x80647581ff8292 0x80e102887d12bd 0x136a102c01d0291))) (q (q (w 0x33a104c1b90382 0xbe41e540098012 0xbe32884d3005e 0x33e1f2843900e5) (w 0xbe00a8415005d 0x82e1ee843d060d 0x35a10bc1350d15 0x6c01b40d78052)) (q (w 0x17ec437803789a2 0xdc0d187928437 0xde268821b10de 0xdc0ffc01d03fd) (w 0x3bc00e81b2806f 0x17d408180b28367 0xa940b982d308ee 0x492059c1e70366)))) (q (q (q (w 0x24455e815d01da 0xd9c04d830f060a 0x9f404dc535082a 0x40e064893e81db) (w 0x6bc05182cf0071 0x36c08180b30192 0x3441968262824b 0x47c051801309a6)) (q (w 0x21840c182cf0072 0x40c0648125035e 0x943c040a38166 0x23c088811900fa) (w 0x9cc0f8826903ee 0x26c0af815b05de 0x9629c81830816 0x344012834d090d))) (q (q (w 0xdc205856d0732 0x269419680ec804b 0x19743fe8733004a 0x3c0c180a30b5e) (w 0xa9416988610146 0x250a007c0a30cb6 0x1ff4399800f162a 0x3e05185af0cba)) (q (w 0x4cc31685cb05a5 0x24dc33d89af08ee 0x28c32d82a5001e 0x3e01b822f0192) (w 0x963f5801506e1 0x1faa03ec0c9035d 0x120c02b408f8a62 0x15e00780568137))))))) (q (q (q (q (q (q (w 0x15c2fd81a30ac1 0x40c26981170136 0x273a02bc00f03fe 0x3a427b409b902a) (w 0x15c007809b0192 0x15e224868a801f 0x16d404dc0870071 0x17d409540a39242)) (q (w 0x21840b1883f0d16 0xe402e8105030a 0x111c27b40b39242 0x14dc074818500ae) (w 0x17408281610166 0x83c49f89210072 0x24fc05183fd010e 0xdc007811f041e))) (q (q (w 0x3b6051865c8167 0xd9c0d68467048d 0x27fc11d825b1272 0x1c1404380390146) (w 0xdc49080ed0ffa 0x14dc02b84f708ee 0x218407481850306 0x83c49f80b301b6)) (q (w 0x176a08cc00f023e 0x17f43168629035a 0x496043824706c2 0x96c16c81c303d1) (w 0x66c092836706a2 0x72c49b8119033e 0x24ec152802d08ee 0x3a427b80d50146)))) (q (q (q (w 0x1c14043803900ba 0x14dc02b80ed0ffa 0x36c4308183030a 0x83c49f89210166) (w 0x15e01b800f023e 0x5c2043c00f010d 0xa742fd8007036e 0x1a2c0bb867313ae)) (q (w 0x28e043800f030a 0x3e42ed83c10aa5 0x1400181830c56 0x6423b82a90c2a) (w 0x17d41198535036e 0xdc152817101d6 0x18ec0c2868b041e 0x3c0bb86750c8a))) (q (q (w 0x3ba002c0a3010e 0x15c00280d7041e 0x740444005801e 0x6ea007c26d00a2) (w 0x3bc018801500d6 0x814018c00f0072 0x15e0528038806f 0x254a043c5a50239)) (q (w 0x234a044c9430052 0x28e46a88d10002 0x15ac001839f0075 0x1a0c2ab85fb0972) (w 0x198c31d8489002a 0xc449185d309ae 0xe0ec865b080a 0xe001800f0071))))) (q (q (q (q (w 0xc46981550421 0xc24089448007 0x3e07081dc8007 0x7e2018c0510071) (w 0x16a44fe40038006 0x35613e80388167 0xe2062c0c50071 0x19d415440d78baa)) (q (w 0x10ea070c62d0d0a 0x3ae0c280e98642 0x3b629e853b1221 0x1fa07cc2790471) (w 0x17f410b407f82da 0x47604280448233 0xf0426782b90b3d 0x47e32c85350c22))) (q (q (w 0x18ac0ab81271519 0x47c2ed86150e06 0x21453581a10c8a 0x1a2c2fa868701e2) (w 0x250c39084770a6a 0x47432d83570d42 0x4fc05282050cb2 0x18aa052c9e9014e)) (q (w 0x29416a81410332 0x68434386150c8e 0xd5c32d847701e2 0x47618f8796814b) (w 0xe208fc69d0f4d 0xb5c1e241258bae 0x8440e787d909a6 0xdd432880510072)))) (q (q (q (w 0x1e7c20c825706ee 0x1e040988413081a 0x740014051852a 0x4ce34f81688257) (w 0x752076c53701d9 0xf84067414186da 0x5562d7820a819f 0xe0409885a507a5)) (q (w 0x57613a803882af 0xe20b4c5cb0071 0xb0c01c416d8b86 0x68e13580388333) (w 0x75a01cc1cd0071 0x7640db41ad83b2 0x6de0ec82828367 0x97a0ddc1d905a9))) (q (q (w 0x1441c741c383b2 0x1408e41cd8f4e 0x245c3cf81cd0fb2 0xc7c48b41cd80a2) (w 0x89c3cb405180a2 0xa540e687b700a2 0xa540e5879e80a3 0x15ec2e38917023a)) (q (w 0x1e7c1bc83730bea 0x47615b805180a2 0x23f20e6c1970131 0x1dc2a4810b0516) (w 0x42e32e87fd0e66 0x75632884d50fa5 0x1420abc0e302ad 0x245c1078797023e)))))) (q (q (q (q (q (w 0x47608e8051852a 0x28e4438845f1681 0x125208fc65d0ff6 0x4c455b41d787fa) (w 0x25440a8898303b3 0x7660ec895083e3 0x5760ae81a30429 0x5ba047c535011d)) (q (w 0x93c2cf41f789a6 0x21ac4d9823083ff 0xbec01c42058a82 0x1654042848705ee) (w 0x17041dd8655012e 0x186c182868a812f 0x1a8447680970c26 0x4419a8012812f))) (q (q (w 0x4e23a89108023 0x18b4314806f0249 0x444046805080df 0x1460ad815f021e) (w 0x26a046c32b12bd 0x26a072c93501ca 0xa3c101410f8192 0x16ac2d8895712aa)) (q (w 0x23b4072846d11da 0x3ac0ef40e588da 0x15a435640eb8446 0x184c182868482b7) (w 0xe4243415f8c36 0xeec339815f0b32 0x1684101829701d6 0x11fc488846d11da)))) (q (q (q (w 0x80a075c0e508ea 0x16c44ab895502b6 0x25a075c0eb0b56 0x5dc19f895513f6) (w 0x34407688650b1e 0x19cc4b089cb1696 0x11fc4888297093e 0x80c01388d508ea)) (q (w 0x163c1114097879e 0x24441018673012e 0x3ac1f3847508fe 0x25e23688ed01ca) (w 0x1894488867302bd 0xa3c2fa81530156 0x25542b48203052e 0x16a42d780d512ae))) (q (q (w 0x168404b89250b6a 0x26a04bc46d11da 0x19743fe87331486 0x3560e6885a8157) (w 0x24941dd85c102fd 0x72c4aa893501aa 0x195415682850c6a 0x1fcc4ab8733131a)) (q (w 0x36c32e80ab0ffa 0x2ae0c28297067e 0x1704154806f12ad 0x78434280e10cea) (w 0x61433d8357079e 0x158c32a83e880df 0x17bc428857512ae 0x65c488847500de))))) (q (q (q (q (w 0xe2c04c89e902f6 0xd5c1e781e1052e 0x1fcc4c681850cf6 0x35632e87f113de) (w 0x1bc339847f0025 0x7ea009c1850d0a 0x35405483510186 0x27bc00985fd048e)) (q (w 0x2ac432865d0fe2 0x52a009c935030a 0x6144f4406f8896 0x2444154806e81ab) (w 0x19143398675098a 0x5c2037c6850c76 0x25541c08579032e 0x3b403785ef0bea))) (q (q (w 0x19743f9898d01aa 0x4c492893509be 0x196c0c280ab10ca 0x32c21d4013852e) (w 0x1ccc58a886500df 0x2584009865d0ffa 0xfec06c4013812e 0x6740588b470172)) (q (w 0x4040cc882500ba 0x17bc2fa834912aa 0x3044218af505be 0x1fcc3708705131a) (w 0x3a4483865d0ffa 0x9c46a806f10ca 0x89c009809711aa 0x11bc101801311aa)))) (q (q (q (w 0x6144eb81ce8027 0x5b401c8406804f 0x23ec064802680df 0x4c34f801d0d56) (w 0x34a013c0d30406 0x1aac47d8027021e 0x1322009c0130d3e 0x27bc3fe87330382)) (q (w 0x32410b40278fe2 0x17d435080978e06 0x85a055c6a11286 0x30c043884f0bde) (w 0x19743f9898d0192 0x224c4b686a112ea 0x18aa05cc6a11262 0x16642b186250b0e))) (q (q (w 0xe4309806f0346 0x5ec21f403982da 0x1a840648703042e 0x63409a80a48183) (w 0x684048808b10da 0xf0400c845d0192 0x30429a84770c22 0xd5c00e81490026)) (q (w 0x18a2045c0b90d42 0x24630c822b036e 0x21bc39085fb012d 0x250c04584d10036) (w 0x2ac009801d0292 0x104468408b8d42 0x275a04bc8e9000a 0x22c009809703c6)))))))) (q (q (q (q (q (q (w 0x107c0228308814b 0x8942f989b1029e 0x21c42d87d70bde 0x1fcc370898d009e) (w 0x19ec464865d0ffa 0x13e2b285a911c6 0x29c02281e50611 0x740a4804f0cb2)) (q (w 0x116009808b012e 0xc240b1806113d1 0x157429b853110b2 0x524009804502c2) (w 0x21a022c08b003a 0xf742f78767131a 0x206c33980590d06 0x117c241848f0612))) (q (q (w 0x4c0458097008a 0x4840ae40458b52 0x5e2027c6230c52 0x11dc30a804f0bde) (w 0xd6c4778a27008a 0x3240d080f1014a 0x196c47388f10b52 0x116009808b012e)) (q (w 0x14d423b8b411521 0x61433989e906b2 0x1402081a702ee 0x25c00e8149008a) (w 0x25a022c0130116 0x13e04580130192 0x502004c5f50011 0x15740b080670066)))) (q (q (q (w 0x106c0aa830708be 0x17432e87fb1472 0x23bc51385af0072 0x13c0d086130012) (w 0x22c04b88e703d6 0x11432a85850026 0x1172004c01d0292 0x14d423b83c103fe)) (q (w 0x19cc30989e906b2 0x5dc0d081850c86 0x240028041034e 0x1954009808b012e) (w 0x2600e8149008a 0xc244f4804f03c5 0x21bc00d808b012e 0x2400e814909a2))) (q (q (w 0x62454840398026 0x158401c80050082 0x524268808b012e 0x4c0048489003a) (w 0x4e201cc3650013 0x62441340458012 0x16604d8038809f 0x472030ca9111a1)) (q (w 0x1e006800b000e 0x17fc314400b88ee 0x2401f400d8906 0x11434c8a88807f) (w 0x241338012808b 0x2455b894280cf 0x296004828c8117 0x1c0a055c0090379))))) (q (q (q (q (w 0x30c09640b98d32 0x28a412d89b306ce 0x261c4b981c1082e 0x22c1ab80130a82) (w 0x19743fe87050e66 0x2ac02c805d0012 0xe402280a5007e 0xd9c01a87028183)) (q (w 0x864085886d0306 0x8ec20b825b0ab2 0x1a644bf89750382 0x4c02c805d0182) (w 0x1ff438287330116 0x29432e87f113de 0x2ac01c8045007e 0xe4022809a80b3))) (q (q (w 0x86414580dc8183 0xaac15880330c16 0x8ec0598027082e 0x261c4bd89730382) (w 0x19743fe87330e0a 0xa2c387403380ba 0xaac1d285590432 0x8ec0598027082e)) (q (w 0x1a644bf89750382 0xcb4060805d0066 0x1ccc045802d00b2 0x1fc44f787fd0e0a) (w 0xfc05280090cba 0x36c0eb40278156 0xfe02282268067 0x27a013c039004e)))) (q (q (q (w 0x22c42d83850336 0x36c19f8b290c6a 0x25ac11380ab12f6 0x1fcc4c687fd0e66) (w 0x16d400489870cba 0x29401c80450182 0x21c422f820480b3 0x28e44b583570116)) (q (w 0x3042da865d0ff6 0xe400480a50026 0x244c3854103e2 0x7644c3409f8026) (w 0x16404f40b38012 0xd54176810680b3 0x28a40dc809f880e 0x4b41b3824710d6))) (q (q (w 0x19541138987109a 0x30c0d285690b6e 0x1ccc045802700b2 0x2ac059865d0ffa) (w 0x3042da8009044e 0x29401c80450026 0x30c05e884c80b3 0x96c154847d032e)) (q (w 0x19743fe870500b2 0x29406085b50116 0x1660048039008a 0x2aa01fc03f0071) (w 0x2134415803f0066 0x1640c4818b1366 0xe41ab80090a82 0x29406085b50026)))))) (q (q (q (q (w 0x16dc2b4809e8067 0x18dc0dc81f312da 0x36c59482b10c6a 0xfe32a832d027e) (w 0x91c0d2811f12d9 0x22c01f886d0a6e 0x1ff439980ab004e 0x19743f9898d138e)) (q (w 0x16d40198699044e 0xe402280130182 0x44a14027814a 0xd41b380270292) (w 0x4c0198699109e 0xca000c039008a 0x44a181290172 0x732000c0330d32))) (q (q (w 0xaa423e813b0152 0x1c14000825b04de 0x3042da865d0ffa 0x601c8045014a) (w 0x21b441680770441 0x1a6400081830316 0x11406085b50066 0x601c8013014a)) (q (w 0x624004820d0115 0x22c05c80390026 0x25401c80130312 0x400980670912) (w 0x2626180628003 0x2802009cacd0131 0x3cc0a240278152 0xe61ab83308067)))) (q (q (q (w 0x255a01fc0d70fed 0x14c006404581ce 0x24433a82150c32 0x120c4f48683030e) (w 0x540fb80070bf6 0x64003400d822e 0x6629b817d038a 0x125c00d816f000d)) (q (w 0x1402088dc80a7 0x56404084ce8083 0x127c10e81130c76 0x1334178800680b3) (w 0x624057406389a2 0x1fe4039851680cf 0x40a039c4d10036 0x5410f404d809a))) (q (q (w 0x324008894280ef 0xca2008c07703ce 0xc840ee40778192 0x3244e78943056a) (w 0x40c02680770022 0x4600880768103 0x20400881731505 0x460d4804d0206)) (q (w 0x2a0c03bc0c9053d 0x134c541408182e6 0x4201fc077007e 0x16a03bca890d46) (w 0x1c19b89e905ee 0x5bc4108861025e 0x16e41f80df032a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,139104932773974),(2,139103321989175),(3,14631420108),(4,552186547448562092710214901893),(5,123709689569484),(6,626472923812676642417850884137),(7,9335174023511752876084),(8,968383879101022261),(9,6936777500419930759220),(10,2040039),(11,12214255669),(12,1013429777355497629),(13,1139534415481471191),(14,2072663),(15,6936718953624775114885),(16,13423386765),(17,623991905983898525372281094345),(18,981897982155620454),(19,9076816018191838306356),(20,16979255381),(21,139103590424733),(22,1491011),(23,1121520016971981000),(24,16710533160),(25,74357129229057803783757959),(26,106115556941876),(27,1139536064412196919),(28,16643792961),(29,8560262142083443753095),(31,1121514509077749800),(32,1139547060267655288),(33,138555177050236),(34,1139537160098857056),(35,864791192537112630),(36,9224241334397867106356),(37,1121506266901880904),(38,65974993068072),(39,1013431975707943069),(40,4503165401215313196312055503683704),(41,1139534415682797783),(42,31133566412661804285370376),(43,12281348136),(44,38219868970688727036163343709308690582),(45,23112503770891854561176255044521278181843134611484),(47,139101979516980),(48,12215091254),(49,9076811512392449597590),(50,123153758740545),(51,74961702819324611886555256),(52,123159664640065),(53,463918595274367017),(55,1108012517094187048),(57,9335097460120071250096),(59,968383879101292597),(60,614080526102013752174391304312),(62,8053899317),(63,86871888109601),(64,1121522215725572149),(65,1121520017173307552),(66,16980402364),(67,13134568225872584286281),(68,16980295806),(70,1135030264285618272),(71,9150598493086072537208),(73,125358687879268),(75,139103321096256),(76,103366039732276),(77,12952436776),(78,1013428677172764817),(80,1008911878171107424),(81,963870383936372790),(83,12282388532),(84,12550823988),(86,1117016417008877632),(88,1261030437732663313),(94,102815344336948),(95,32038969482772916761501702),(98,125905154768936),(102,125905155432500),(103,71335220521904399715983500),(119,139104865665144),(120,16980074548),(123,9150553435095270719608),(124,8707732500884695056524),(125,31434469602905265436540945),(126,136902620020800),(127,74961702787801061547827320),(128,869299194304897169),(129,16643981365),(131,1013416029567795252),(134,4685720713594600153096),(138,1139547060535492693),(140,139099832033332),(141,16711688264),(142,9798992004),(146,15638011944),(147,65893393982529255817584773),(149,16980582614),(152,8322211925),(153,136347965464663),(154,139100905775156),(155,139104999415860),(160,3763523147339181645830),(161,2398324448454615752712),(163,968361341596360756),(166,105563720646689),(168,138555176222816),(169,127008962699471),(171,3800484190580992712759),(174,12483698728),(180,15638241320),(185,136904567431383),(186,74961702787801061480702072),(189,139102919041076),(199,139099228053556),(200,136904298913993),(201,8560320698774203703348),(208,16979968052),(210,127008962355252),(213,1013430326641549469),(214,819750800901324841),(215,8053899348),(216,9298230997419579539653),(217,1026915284114505769),(218,127008962617540),(221,136352328237097),(225,105565330513961),(226,1013431975707664541),(227,8389296193),(228,4685864852973475381279),(231,1026874047126208553),(232,1135044003818635329),(233,15385156547615750807578),(234,136904567349449),(237,1013424278320947295),(243,15301640245),(246,1117016417008582684),(247,462816753787436183301046310123763551748100),(249,7221379655909367276171702131302441),(250,125909249663177),(251,136904298913999),(252,136903559659584),(254,1026926276680589412),(256,14362001472),(259,16913186940),(260,614090199131996715687700930599),(263,16711688244),(264,16711606324),(265,1261048032200409105),(266,12483674284),(267,139104059891764),(270,9224385467181551575197),(275,12953509940),(279,13422362677),(283,8560325204022562119839),(285,10920936402533539455012),(286,3210116313280856645670),(291,106115691282591),(294,869298093920936096),(298,67102393593621030745907342),(320,8449622206189004791919),(331,139103255052384),(340,12953534641),(367,16979968157),(372,9335115469570778382486),(393,128108607766600),(401,123153691705409),(405,123158188253309),(408,16644571233),(413,139102583701558),(417,4564081967968275707289125445165120),(423,136901479268416),(430,123709957595281),(446,136349911810133),(451,1135043454063018049),(453,123155772080213),(478,127008962617545),(486,1035945575865442438),(490,9150598489234090483832),(497,846764701547470995),(503,136347764326487),(504,86871888273438),(512,1071984268623224977),(513,4685864854622742921247),(526,8301899612812734611484),(531,735403486688466248008510922790),(536,7379265139667557081129),(546,9150598493085333971064),(562,14905446628855839596585),(573,16711868617),(587,123709958062285),(628,31435023117832310411673608),(637,869299194304913553),(638,123709957578897),(645,1116998269227999352),(679,8302007724501753921695),(711,16980590821),(757,1139547607807819828),(780,131407076245678),(842,1121531562515243209),(860,1823994134176776196),(865,3481897),(887,3252517),(912,119860593524862),(917,1139538264443338916),(921,3547447),(937,31133566403654604560826376),(953,10773348927599706152964),(955,1062977070509400240),(995,3481959),(1008,1860038328989499447),(1013,1117012568181407864),(1014,136904768757975),(1027,138555109081185),(1083,7564052382712339865754),(1158,136905774579814),(1190,123709957603409),(1221,1540282755446382614),(1226,3383607),(1237,6936696435076882391180),(1245,9150310206077084893214),(1251,3416405),(1258,136905774579798),(1262,968384434159108228),(1268,16980222140),(1272,1540300897388216351),(1292,9076870068535266394247),(1295,3514711),(1300,1396185707164516383),(1309,4685765758937125347336),(1311,67102393593621030745907350),(1312,12885925985),(1313,11437445230550092947487),(1329,1135012667737473121),(1330,3481929),(1333,123709958054089),(1341,1108009767241474203),(1345,15033172021),(1348,1032245),(1349,10920940906132697063462),(1362,2924825),(1364,1013428677844263072),(1388,1130533264211607716),(1399,1139531116677685405),(1417,108202698242202934377373737),(1430,9150553421901131186296),(1440,1013431975909269661),(1452,11216408561937858002960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x32402d81290019 0x1fb42d081e7033a 0xd5c54184d3005e 0x744117803f0102) (w 0x4408180771512 0x5d2006c10308f6 0x142008c40b08ee 0xd8451f403f848e)) (q (w 0x1a741f740518552 0xc4a8405b91ee 0x206218897480ef 0x22e4a389d50d29) (w 0x7e2048c69d00ed 0x40c0488103001a 0x2460068953001a 0x256081800d0255))) (q (q (w 0x27e02686a31269 0x2962c786430e55 0x27c02680650121 0x27e095804280cb) (w 0x360328103001a 0x3600681c70099 0x32026c09503a1 0x1ac00b400d8192)) (q (w 0x5e03e8091001a 0x40c00b811b0385 0x134081400d801a 0x25c14b40178d46) (w 0x3241a740298052 0x3600b800d0206 0x250a00bc1631071 0xf32006c0c9001a)))) (q (q (q (w 0x3201dc3eb0076 0x2bbc00c400d8002 0x2e241800a8033 0x211a00ec01d12bd) (w 0x2482022c973008a 0x18a026c9230262 0x1862032c0f50cb2 0x34013407d8496)) (q (w 0x246006809a804f 0x292018c00d0061 0x25600680c502d2 0x89a04bc09111ed) (w 0x83c476409b801a 0x3410840ab801a 0x23dc0158806815f 0x24fc1be80010072))) (q (q (w 0x1a8c044402b8002 0x46c474894103aa 0x75403b4039879e 0xe601580390262) (w 0x171c4c3800f0149 0x23e2044c6a3001a 0x3410780890bd6 0x83a01cc02b0072)) (q (w 0x290401c4089801a 0x1da015c02b0112 0x3404c40398262 0x26600680a680ef) (w 0x332053c00d0151 0x3409a40a9801a 0x2e600681468167 0x73a02fc00d00bd))))) (q (q (q (q (w 0x3408340c1801a 0x326006817a818b 0x17aa065c00d0ee5 0x3409b40cd801a) (w 0x356006818e81a7 0x3c206bc00d0325 0x340d040d9801a 0x37e00681a481bb)) (q (w 0xd2024c00d0091 0x3405e4035801a 0x3e006800e817b 0x462070c00d042d) (w 0x3402b40e5801a 0x36006801280af 0x2612009c00112b9 0x9340d640e78002))) (q (q (w 0x292074c5971432 0x2342e3847b001e 0xac000895d0112 0xc8a007c02b12c2) (w 0x3c01c80ab0056 0xac49a800112ba 0x2540008982801f 0x39c34e800f02e6)) (q (w 0x5cc0dd800f02e6 0x3ba046c357001e 0x1a7404ac2070256 0x2612052c08d0002) (w 0x2ec0f740ab8062 0x1cb41f589c7018e 0xac41d083ad075e 0x2ee24980e3047a)))) (q (q (q (w 0x5f40d5854f0e41 0x213c05d833310da 0x25fc0fa81c10186 0x22c4a1863d121a) (w 0x12244c284d70d2a 0x2ac04a856d0b92 0x5404089528117 0x294055808b130a)) (q (w 0x3c016808d0002 0x20400080968103 0xdf2045c00f02e6 0x5cc49f808d80ce) (w 0xd5438a8b58812b 0x86408080bd0dde 0x31c01a81970196 0x212c414823b03d2))) (q (q (w 0x1cbc0b181650d86 0x15b409f8a29021a 0x16b40e0805d127e 0x20447b8095125a) (w 0x22c00781730002 0x16400887ea812f 0x7140b982b101a2 0xcc3f540598a6e)) (q (w 0x47431e8649043a 0x8403a858115b2 0xd9c12385f901f2 0x8ec0f4819704b6) (w 0x24b42d681c100ba 0x71405c803502e6 0x2a403b40218a6e 0xaa402880a7165a)))))) (q (q (q (q (q (w 0x265402c832d06ce 0x25401a80210df6 0x14dc0e0858502e6 0x25c43489bb06fa) (w 0x22c04088f70056 0x3c0b98001127e 0x21dc25d8a7a8043 0x120c0da804f0ac2)) (q (w 0x184c10a8027004a 0x15a401a818901d2 0x19540a985b701be 0x841be817312e2) (w 0x24fc04088f70116 0x261400781730002 0x8600781730002 0x20e420e81ab0685))) (q (q (w 0x18f40fa80c310b2 0x3f424484d70d2a 0xc40e0806b0392 0x23a405688eb0926) (w 0x95401e811c804b 0x1ec22289ab007e 0x12432180d703ea 0xd9c27d82a904f2)) (q (w 0x8dc1be85c9006a 0x124c0e488691376 0x172408d894f127e 0x24b2013c001079e) (w 0x9c044894f00d6 0x161401280910382 0x20401080010056 0x540564025801e)))) (q (q (q (w 0xa04414402791e2 0x1b5c40680b10d2e 0x14ac4f887e1143e 0x3fa019c0e3067e) (w 0x24401988691376 0x253c4b88493077a 0x199c1e784890236 0x6bc0138005040e)) (q (w 0x123c20040338002 0x2c434b88290c0e 0x1f8450f86d7101a 0x38c19f852b13e2) (w 0xf41ea8868807b 0x30c2db81ed0312 0x253c26e89710926 0x6bc00282070cce))) (q (q (w 0x9c01980910112 0x84000802b004a 0x2612012c00f0102 0x23ec048806b0236) (w 0x20401282010002 0x2244c240338042 0x40128033004e 0x3e00780810042)) (q (w 0x23540b9800111b9 0x2322010c02b001e 0x237434e80258112 0x8419d80a311be) (w 0x3c470802b001e 0x860a88982801f 0x24fa013c10903a5 0x472015c8e90112))))) (q (q (q (q (w 0x2bc49f403387c6 0x260a01fc00f0002 0x1a7401f8001022a 0x3a01fc001130a) (w 0x23da01fc03f015e 0xfc00780010136 0x4a007c00f015e 0x257406080910662)) (q (w 0xc401fc00f0002 0x12400780c08093 0x35202cc0a1009f 0x1741c08753032e) (w 0x1644af847b124a 0x544ab80af11aa 0x13c4aa8935007e 0x24d202cc00f0092))) (q (q (w 0x13e02780590716 0x13a02cc1c10219 0x12201fc03f0112 0x3c01f89450182) (w 0x4aa024c133007f 0x124531803f095a 0x224024404f8d36 0x3c0494049809e)) (q (w 0x7e00f81b2809f 0xcac024801d007d 0x2240248012803b 0x644224013803a) (w 0x3640ae401d801e 0x30c00e403f80e6 0x17449b8a3b10ce 0xc40c881c1124e)))) (q (q (q (w 0x23bc4a3800112d2 0x760078013000a 0x258c00a800112d1 0x6ca00ec00f003a) (w 0x25a2024c0d5024e 0x7446b8001015e 0x13a00ec00f12d6 0x7f200ec01d095a)) (q (w 0x7400089690112 0x7dc003401d801e 0x13e0c8802f00be 0x19202ac42700a9) (w 0x49401f405f892e 0x21c5528212807f 0x1bc27e89711052 0x21431d85ef011e))) (q (q (w 0x34c07089e905be 0xc401f892d0166 0x24fc1be85410042 0x24fa032c03101b6) (w 0x64037c84b0186 0xc4032c06510d2 0x29aa03ac5410042 0x1ee05989e9011e)) (q (w 0x1415281910375 0x4c040c5410042 0xa9402781ba810b 0x9c232404f800a) (w 0xeac05b86b9017e 0x2a2c589819f04ba 0x1cbc36187c70476 0x20fc52181c10e5a))))))) (q (q (q (q (q (q (w 0xb40d7893b1242 0x112013c335054a 0x20f400a805d00b2 0x30c00985411096) (w 0x13c0b38085004e 0x4c2a0802100ea 0xb61f88860804f 0x208413280551515)) (q (w 0x20c0e0805d0302 0x24fc0d7892109a6 0x134c02940458a6e 0x14dc022837d00a7) (w 0x13c0138081005a 0x8400e833500ea 0x9e00985410002 0x1401380cd11ed))) (q (q (w 0x4c2a080010042 0xc402b88dc800b 0x33c03689dc804f 0x48c2608073016a) (w 0x37406c82e904e2 0x6c03184970bf6 0x6e32c809909a2 0x3dc5358009011d)) (q (w 0x158403d818d0036 0x840c884d10912 0x14dc02f40098a82 0x64426888dd0012) (w 0x32406c80488013 0x6e00780b301ca 0x6c03780af00c1 0x4c01385410042)))) (q (q (q (w 0x64029806e8037 0x1504010801b0a6e 0x10400440198026 0x262a080210322) (w 0x1600080050031 0xfa001c003129d 0x662a080210102 0x6449685b300c9)) (q (w 0x1504010804111ee 0x6600985a10fda 0x237449685b300ad 0x16843f680190012) (w 0x15040108003000a 0xe000801d0026 0x24fc34e808d11ed 0x1a7400140058026))) (q (q (w 0xf6421e81408013 0x13a40df86dd14ca 0x174086810500b2 0x23a00cc38101b6) (w 0x123c5a0813d00e2 0xdf400980350312 0x24fc00c81651052 0x2447b809110d2)) (q (w 0x740018005125a 0x4403c401b8002 0x3440288367048e 0x13a2010c0350306) (w 0x841c0805d129a 0x861be892d0306 0x4400381130189 0x20a2008c537038a))))) (q (q (q (q (w 0x44425816b06ba 0x6c29b893f0042 0x1400488f70122 0xc000801d0026) (w 0x4634e802a800b 0x4400c869d10b1 0x224000801d0096 0x2aa404e80068023)) (q (w 0xc0088161029a 0xbc26980310112 0x1e00980050322 0x64401880110005) (w 0x2162008c0050026 0x1c008807f002e 0xaa003c0050112 0x20c34e841d0186))) (q (q (w 0x224003813f0a6e 0xc0008013000a 0xc04d850a800b 0x1e000800511ba) (w 0x1c04480af008d 0x24b2002c0050006 0x142c04880670b66 0x1400e80030026)) (q (w 0x1fb4000806f0002 0xe00980050b42 0x44a7800903f1 0x3bc1c340038006) (w 0xc256809111ee 0xd5c0dd40058002 0x7cc1894007800a 0x18d43c287b912e2)))) (q (q (q (w 0x72420187e10382 0xcfc49f8493007a 0xc00e88690a56 0x260c33388dd000a) (w 0x4c00388f70082 0xefc01940098002 0x25c42e08209001a 0x1a5c14281c10c0e)) (q (w 0x1ccc40682ad0562 0x38c4c58795143e 0x60c02089830cce 0xc0ed80350026) (w 0x1c47b88dd000a 0x1224000893f0012 0x7c03b400d8026 0x9e40538111001e))) (q (q (w 0xd40c183670552 0x3426e83d48023 0x142568011065a 0x1c47b80090306) (w 0xdf400180010026 0x16a002c001127e 0xc00080050136 0xcea002c0310003)) (q (w 0x27a003c00f006e 0x40098003095a 0x6c403e87768013 0x8c205803b0866) (w 0x174c004867b001b 0xc25684d70912 0x3c0098001002a 0x10c003804c8013)))))) (q (q (q (q (w 0x12b400980090d3a 0x23c2003c0010006 0x2600a806b0112 0x135c24485d30019) (w 0x360078013002a 0x3407e80090009 0x12b400985410052 0x940018001000e)) (q (w 0x40578001000e 0xc4001c0e70003 0x1413280fa800b 0x260008942800f) (w 0x50a006c4ad0181 0x2bc470401182ce 0x3c00680048027 0x2c2698556801b))) (q (q (w 0x21b2005c191005e 0x70400585370022 0x24c4057805d11c2 0x25d400689610322) (w 0x23ec0028001002a 0x1a4005c0010006 0x3600088fb0002 0x46000800b12a5)) (q (w 0x5e000800f12d9 0x1c427809d1059 0x174c01180e30186 0xe433d801509ae) (w 0x169c0e080110016 0x40068003002e 0x16002800f0012 0x24c2003c1570011)))) (q (w 0x4400b8007000a 0xc00a89750002 0x4c00140058002 0x447d80050002) (w 0x30112 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h106 h110 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2755148 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u37 Z1879 37),Z2797⟩,⟨⟨(R Z326 u5 5),Z4003,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1228 120),Z2050,Z3193⟩,⟨⟨(R u12 Z570 12),(R Z4082 u106 106),(R u12 Z570 12),(R u12 Z570 12)⟩,Z1517,Z2341,Z3512⟩,⟨⟨Z812,(R Z4161 u127 127),Z812,Z812⟩,Z1726,(R Z2592 u122 122),Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3907 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u120 Z2901 120)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u92 Z1325 92),(R u121 Z2106 121),(R u64 Z3271 64)⟩,⟨⟨(R Z666 u69 69),(R Z4103 u106 106),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1542,Z2392,Z3560⟩,⟨Z901,Z1765,Z2647,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4045,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u92 Z1424 92),Z2207,Z3335⟩,⟨⟨Z734,(R Z4122 u106 106),Z734,Z734⟩,Z1577,Z2435,Z3604⟩,⟨Z945,Z1808,(R u120 Z2679 120),Z3783⟩⟩,⟨⟨⟨Z177,(R Z3970 u106 106),Z177,Z177⟩,Z1193,Z2016,(R u92 Z3098 92)⟩,⟨⟨(R u12 Z521 12),(R Z4064 u127 127),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1458 21),Z2276,Z3439⟩,⟨⟨Z777,(R Z4140 u127 127),Z777,Z777⟩,(R u92 Z1637 92),(R (R Z2487 u110 110) u128 128),Z3649⟩,⟨Z1001,Z1847,(R u37 (R u21 Z2716 21) 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z335,(R Z4015 u127 127),Z335,Z335⟩,(R u57 Z1245 57),(R u120 Z2054 120),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,Z1526,Z2348,Z3519⟩,⟨Z819,Z1731,(R Z2615 u59 59),Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z405,(R Z4033 u127 127),Z405,Z405⟩,Z1358,(R u10 Z2135 10),(R u64 Z3280 64)⟩,⟨⟨Z671,Z4107,Z671,Z671⟩,Z1546,Z2400,Z3570⟩,⟨Z922,Z1774,Z2655,Z3757⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,(R u85 Z1156 85),(R u37 Z1973 37),(R u121 Z2942 121)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4050,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1431 92),Z2219,Z3372⟩,⟨⟨Z751,Z4126,Z751,Z751⟩,Z1584,(R u64 Z2449 64),Z3610⟩,⟨Z959,Z1813,(R u120 Z2685 120),Z3791⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3978,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,Z2024,(R u57 Z3111 57)⟩,⟨⟨Z532,(R Z4068 u106 106),Z532,Z532⟩,(R u85 Z1481 85),(R u37 Z2290 37),Z3460⟩,⟨⟨(R u12 Z784 12),Z4145,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1659,(R u121 Z2516 121),Z3654⟩,⟨(R Z1014 u28 28),Z1857,(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3896,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2838 120)⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,(R u121 Z1265 121),Z2064,(R u64 Z3221 64)⟩,⟨⟨Z647,Z4091,Z647,Z647⟩,Z1532,Z2383,Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,Z2636,Z3721⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),Z4037,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨Z711,(R Z4113 u127 127),Z711,Z711⟩,Z1558,Z2409,Z3578⟩,⟨Z927,Z1787,Z2662,Z3762⟩⟩,⟨⟨⟨Z151,Z3961,Z151,Z151⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R u121 Z3028 121)⟩,⟨⟨Z512,(R Z4054 u106 106),Z512,Z512⟩,(R u92 (R Z1441 u76 76) 92),Z2254,Z3388⟩,⟨⟨Z755,Z4131,Z755,Z755⟩,Z1596,Z2466,Z3619⟩,⟨Z980,Z1819,Z2689,Z3813⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,(R u120 Z1218 120),(R Z2035 u56 56),Z3129⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3493⟩,⟨⟨(R u12 Z794 12),Z4151,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3661⟩,⟨(R u92 Z1026 92),Z1868,Z2770,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3902,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R Z2858 u127 127)⟩,⟨⟨Z374,Z4024,Z374,Z374⟩,(R Z1282 u81 81),(R u57 Z2076 57),(R u64 Z3265 64)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,Z1538,Z2388,Z3550⟩,⟨Z894,(R Z1759 u106 106),Z2643,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R Z1957 u110 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4041,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u92 Z1375 92),(R Z2196 u59 59),Z3325⟩,⟨⟨(R Z721 u110 110),(R Z4117 u106 106),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1566,Z2417,Z3593⟩,⟨Z936,Z1797,Z2675,Z3775⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3966,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1180,(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨(R u12 Z517 12),Z4059,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1447,(R (R Z2271 u76 76) u106 106),Z3433⟩,⟨⟨Z772,Z4135,Z772,Z772⟩,Z1614,(R Z2483 u110 110),Z3635⟩,⟨Z989,(R Z1842 u44 44),Z2693,Z3818⟩⟩,⟨⟨⟨Z293,(R Z3995 u106 106),Z293,Z293⟩,(R u120 Z1223 120),Z2046,(R Z3155 u127 127)⟩,⟨⟨(R Z559 u76 76),Z4077,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1503,Z2330,Z3505⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58),Z3668⟩,⟨Z1038,(R u37 Z1874 37),(R u120 Z2792 120),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3869,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u37 Z1880 37),Z2799⟩,⟨⟨Z331,Z4006,Z331,Z331⟩,Z1229,(R u120 Z2051 120),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z4083,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,Z1518,Z2342,Z3514⟩,⟨⟨Z813,Z4165,Z813,Z813⟩,Z1727,(R Z2593 u122 122),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),(R u37 Z1907 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,(R (R Z1339 u74 74) u122 122),(R u121 Z2109 121),(R u64 Z3274 64)⟩,⟨⟨(R Z668 u69 69),Z4104,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1543,Z2394,Z3563⟩,⟨Z903,Z1770,Z2649,Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4047,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1425 92),Z2214,Z3337⟩,⟨⟨Z742,(R (R Z4123 u106 106) u127 127),Z742,Z742⟩,Z1579,(R u64 Z2443 64),Z3606⟩,⟨Z946,Z1809,(R u120 Z2680 120),Z3784⟩⟩,⟨⟨⟨Z180,Z3971,Z180,Z180⟩,Z1194,Z2018,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4065,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3445⟩,⟨⟨(R u12 Z778 12),Z4141,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u92 Z1643 92),Z2488,Z3651⟩,⟨(R Z1011 u28 28),Z1849,(R u37 (R u21 Z2719 21) 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2824⟩,⟨⟨Z336,Z4017,Z336,Z336⟩,(R u57 Z1248 57),Z2055,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4087,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1527,Z2353,Z3521⟩,⟨Z823,Z1732,(R Z2616 u59 59),Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R u64 Z3283 64)⟩,⟨⟨(R u10 Z689 10),Z4109,(R u10 Z689 10),(R u10 Z689 10)⟩,Z1547,Z2401,Z3572⟩,⟨Z923,Z1775,Z2656,Z3758⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R u10 Z476 10),Z4051,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1433 92),Z2220,Z3375⟩,⟨⟨Z752,Z4127,Z752,Z752⟩,Z1585,Z2450,Z3613⟩,⟨Z962,Z1814,(R u120 Z2686 120),Z3792⟩⟩,⟨⟨⟨Z284,Z3979,Z284,Z284⟩,(R u120 Z1215 120),Z2026,(R u57 Z3112 57)⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,(R u85 Z1482 85),(R u37 Z2291 37),Z3467⟩,⟨⟨(R u12 Z788 12),Z4146,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2537 u81 81),Z3656⟩,⟨(R Z1015 u28 28),Z1865,(R u101 (R u85 Z2745 85) 101),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3897,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u120 Z2839 120)⟩,⟨⟨(R Z348 u69 69),Z4021,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 Z1268 121),(R u57 Z2067 57),Z3227⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,Z1533,Z2385,Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),Z1751,Z2639,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4038,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨⟨(R Z718 u74 74),(R Z4114 u106 106),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1559,Z2412,Z3579⟩,⟨Z929,Z1788,Z2663,Z3763⟩⟩,⟨⟨⟨Z153,Z3963,Z153,Z153⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z513 12),Z4055,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 (R Z1444 u76 76) 92),Z2255,Z3399⟩,⟨⟨Z757,(R Z4132 u127 127),Z757,Z757⟩,(R Z1601 u127 127),Z2468,Z3620⟩,⟨Z981,Z1822,(R u120 Z2690 120),Z3814⟩⟩,⟨⟨⟨Z289,Z3985,Z289,Z289⟩,Z1219,Z2042,(R u121 Z3137 121)⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,(R u85 Z1493 85),(R u101 Z2320 101),Z3495⟩,⟨⟨(R u12 Z795 12),Z4152,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2562 u58 58),Z3663⟩,⟨(R u92 Z1029 92),Z1869,(R Z2777 u56 56),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨Z375,Z4025,Z375,Z375⟩,Z1288,(R u57 Z2080 57),(R u64 Z3267 64)⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,Z1539,Z2389,Z3551⟩,⟨Z896,(R Z1760 u106 106),Z2644,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4042,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1393,Z2197,Z3327⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4118 u106 106),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1570,Z2421,Z3598⟩,⟨Z941,Z1799,Z2676,Z3776⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,Z1182,(R u101 Z2000 101),Z3052⟩,⟨⟨(R u12 Z518 12),Z4060,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1449 21),(R (R Z2272 u76 76) u106 106),Z3434⟩,⟨⟨Z773,Z4136,Z773,Z773⟩,(R u64 Z1615 64),(R (R Z2484 u110 110) u128 128),Z3639⟩,⟨Z990,(R Z1843 u44 44),Z2697,Z3820⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),(R u120 Z2047 120),Z3158⟩,⟨⟨(R Z562 u76 76),(R Z4078 u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1506,Z2333,Z3508⟩,⟨⟨Z806,Z4158,Z806,Z806⟩,Z1712,(R Z2588 u122 122),Z3670⟩,⟨(R u21 Z1044 21),(R u37 Z1875 37),(R u120 Z2793 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u37 Z1882 37),Z2804⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,Z1235,Z2052,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4084,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1521,Z2344,Z3515⟩,⟨⟨Z817,(R Z4166 u127 127),Z817,Z817⟩,Z1728,Z2594,Z3707⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3909,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z403,Z4031,Z403,Z403⟩,Z1341,(R Z2112 u106 106),(R u64 Z3276 64)⟩,⟨⟨(R Z669 u69 69),Z4105,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,Z2395,Z3564⟩,⟨Z908,Z1771,Z2650,Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4048,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1427 92),Z2217,Z3339⟩,⟨⟨Z747,Z4124,Z747,Z747⟩,Z1580,Z2444,Z3608⟩,⟨Z954,Z1810,Z2681,Z3786⟩⟩,⟨⟨⟨Z183,Z3972,Z183,Z183⟩,Z1199,Z2020,Z3105⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,(R u21 Z1464 21),(R u37 Z2284 37),Z3446⟩,⟨⟨(R u12 Z782 12),Z4142,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u92 Z1644 92),(R u57 Z2490 57),Z3652⟩,⟨Z1012,Z1850,(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,(R u57 Z1251 57),(R u120 Z2056 120),(R u64 Z3219 64)⟩,⟨⟨(R Z644 u5 5),Z4089,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1529,Z2354,Z3524⟩,⟨(R Z824 u76 76),Z1734,(R Z2618 u59 59),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3917 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4035,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R Z1364 u28 28) u59 59),Z2170,Z3317⟩,⟨⟨Z695,Z4111,Z695,Z695⟩,Z1553,Z2406,Z3574⟩,⟨Z924,Z1782,Z2657,Z3760⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3959,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u10 Z478 10),Z4052,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 Z1435 92),Z2221,Z3384⟩,⟨⟨Z753,Z4128,Z753,Z753⟩,Z1587,(R u64 Z2451 64),Z3614⟩,⟨Z969,Z1817,Z2687,Z3810⟩⟩,⟨⟨⟨Z286,(R Z3980 u127 127),Z286,Z286⟩,Z1216,Z2029,(R u57 Z3118 57)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R u85 Z1487 85),Z2299,Z3470⟩,⟨⟨(R u12 Z789 12),(R Z4147 u127 127),(R u12 Z789 12),(R u12 Z789 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3658⟩,⟨(R u92 Z1017 92),Z1866,(R u101 (R u85 Z2746 85) 101),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3898,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),(R u120 Z2842 120)⟩,⟨⟨(R Z349 u69 69),Z4022,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R u57 Z2070 57),Z3231⟩,⟨⟨Z651,Z4097,Z651,Z651⟩,Z1536,Z2386,Z3547⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,Z2641,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨(R Z455 u74 74),(R Z4039 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u92 Z1369 92),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4115 u106 106),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1560,Z2413,Z3589⟩,⟨(R Z930 u81 81),Z1791,Z2667,Z3764⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3964,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z515 12),Z4056,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 (R Z1445 u76 76) 92),Z2257,Z3417⟩,⟨⟨Z763,Z4133,Z763,Z763⟩,(R Z1605 u127 127),Z2479,Z3632⟩,⟨Z982,(R Z1839 u44 44),(R u120 Z2691 120),Z3816⟩⟩,⟨⟨⟨Z290,Z3987,Z290,Z290⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R u121 Z3138 121)⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,Z1496,(R u101 Z2322 101),Z3496⟩,⟨⟨(R u12 Z796 12),(R Z4153 u127 127),(R u12 Z796 12),(R u12 Z796 12)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2563 u58 58),Z3665⟩,⟨(R u92 Z1030 92),Z1870,(R u120 Z2790 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120)⟩,⟨⟨Z376,Z4026,Z376,Z376⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2083 57),(R u64 Z3268 64)⟩,⟨⟨Z663,(R Z4101 u127 127),Z663,Z663⟩,Z1540,Z2390,Z3553⟩,⟨Z898,(R Z1762 u106 106),Z2645,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R u10 Z465 10),Z4043,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u92 Z1421 92),Z2198,Z3328⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4119 u106 106),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1571,Z2426,Z3601⟩,⟨Z943,Z1800,Z2677,Z3780⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3968,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1187,Z2009,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u12 Z519 12),Z4062,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1452 21),(R (R Z2273 u76 76) u106 106),Z3436⟩,⟨⟨Z774,Z4138,Z774,Z774⟩,(R u64 Z1626 64),(R (R Z2485 u110 110) u128 128),Z3641⟩,⟨Z992,(R Z1844 u44 44),Z2700,Z3821⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3999,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1226 120),Z2048,(R u64 Z3172 64)⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z4079,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,Z1507,Z2335,Z3509⟩,⟨⟨Z807,Z4159,Z807,Z807⟩,Z1723,(R Z2589 u122 122),Z3689⟩,⟨(R u21 Z1046 21),(R u37 Z1876 37),(R u120 Z2794 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u37 Z1885 37),Z2806⟩,⟨⟨Z334,Z4013,Z334,Z334⟩,(R u57 Z1239 57),(R u120 Z2053 120),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1525,Z2346,Z3517⟩,⟨⟨Z818,(R Z4167 u127 127),Z818,Z818⟩,Z1729,Z2610,Z3708⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,Z1355,(R u10 Z2126 10),(R u64 Z3277 64)⟩,⟨⟨(R Z670 u69 69),Z4106,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1545,Z2399,Z3568⟩,⟨Z920,Z1773,Z2651,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),(R Z4049 u127 127),(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u92 Z1429 92),Z2218,Z3341⟩,⟨⟨Z749,Z4125,Z749,Z749⟩,Z1582,(R u64 Z2445 64),Z3609⟩,⟨Z956,Z1811,(R u120 Z2684 120),Z3789⟩⟩,⟨⟨⟨Z262,Z3973,Z262,Z262⟩,(R Z1206 u56 56),Z2022,(R u57 Z3106 57)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,Z1470,(R u37 Z2285 37),Z3458⟩,⟨⟨(R u12 Z783 12),Z4143,(R u12 Z783 12),(R u12 Z783 12)⟩,(R Z1656 u128 128),Z2511,Z3653⟩,⟨(R Z1013 u28 28),Z1855,(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3886,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R Z2830 u56 56)⟩,⟨⟨Z344,Z4019,Z344,Z344⟩,Z1256,(R u120 Z2057 120),(R u64 Z3220 64)⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,Z1530,Z2382,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1735,Z2630,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3940,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1365 u28 28) u59 59),Z2188,Z3318⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,Z1554,Z2408,Z3577⟩,⟨Z925,Z1785,Z2661,Z3761⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3960 u127 127),(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨⟨(R u10 Z484 10),Z4053,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 Z1438 92),Z2222,Z3385⟩,⟨⟨Z754,Z4130,Z754,Z754⟩,Z1591,(R Z2457 u44 44),Z3616⟩,⟨Z972,Z1818,Z2688,Z3811⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R u120 Z1217 120),(R Z2034 u56 56),(R u57 Z3124 57)⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,(R u85 Z1488 85),(R u101 Z2313 101),Z3491⟩,⟨⟨(R u12 Z790 12),Z4149,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3660⟩,⟨(R u92 Z1020 92),Z1867,Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3901,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1076,(R u101 Z1896 101),Z2851⟩,⟨⟨Z373,(R Z4023 u106 106),Z373,Z373⟩,(R u121 Z1274 121),(R u57 Z2074 57),(R Z3237 u59 59)⟩,⟨⟨Z654,Z4098,Z654,Z654⟩,Z1537,Z2387,Z3548⟩,⟨Z883,Z1757,Z2642,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4040,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u92 Z1372 92),(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4116 u106 106),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1563,Z2415,Z3591⟩,⟨(R Z932 u81 81),Z1796,(R u120 Z2674 120),Z3774⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3965,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z516 12),Z4057,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 (R Z1446 u76 76) 92),Z2266,Z3432⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,Z1606,(R (R Z2482 u110 110) u128 128),Z3633⟩,⟨(R Z983 u81 81),(R Z1840 u44 44),(R u120 Z2692 120),Z3817⟩⟩,⟨⟨⟨Z291,Z3993,Z291,Z291⟩,Z1222,(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,Z1500,(R Z2325 u110 110),Z3500⟩,⟨⟨Z801,Z4156,Z801,Z801⟩,(R u101 (R u65 Z1703 65) 101),(R Z2565 u58 58),Z3666⟩,⟨(R u92 Z1032 92),(R u37 Z1873 37),(R u120 Z2791 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),Z1905,(R u120 Z2897 120)⟩,⟨⟨Z379,Z4027,Z379,Z379⟩,(R u92 Z1315 92),(R u121 Z2102 121),(R u64 Z3270 64)⟩,⟨⟨(R Z665 u69 69),(R Z4102 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1541,Z2391,Z3559⟩,⟨Z899,(R Z1763 u106 106),Z2646,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3950 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4044,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u92 Z1422 92),Z2201,Z3331⟩,⟨⟨Z724,(R Z4121 u106 106),Z724,Z724⟩,Z1572,(R Z2434 u127 127),Z3602⟩,⟨Z944,Z1801,(R u120 Z2678 120),Z3782⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,Z1188,Z2011,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z520 12),Z4063,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1456 21),(R (R Z2275 u76 76) u106 106),Z3437⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,(R Z1627 u28 28),(R Z2486 u128 128),Z3644⟩,⟨Z995,Z1845,(R u37 (R u21 Z2710 21) 37),Z3823⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1227 120),(R u120 Z2049 120),(R Z3183 u58 58)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),(R Z4081 u106 106),(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1514,Z2340,Z3510⟩,⟨⟨Z811,(R Z4160 u127 127),Z811,Z811⟩,Z1724,(R Z2591 u122 122),Z3690⟩,⟨(R u21 Z1048 21),(R u37 Z1878 37),(R u120 Z2795 120),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
