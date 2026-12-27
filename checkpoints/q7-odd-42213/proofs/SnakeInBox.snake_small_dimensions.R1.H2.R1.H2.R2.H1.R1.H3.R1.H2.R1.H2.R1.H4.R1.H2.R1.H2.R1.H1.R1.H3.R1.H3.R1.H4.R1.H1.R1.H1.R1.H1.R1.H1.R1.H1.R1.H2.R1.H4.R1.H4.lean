import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2741022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255651) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 1908873) (lf 62129789829168)) (node (node (lf 9887797121270329483268) (lf 15301640259) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189333009) (lf 1728595) (lf 1153060609606779068)) (node (lf 47832446984199) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 1351717) (lf 17114325179) (lf 909419) (lf 3342701))) (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 876603) (lf 1794243) (lf 1007699)) (node (node (lf 2951695233922430500872) (lf 15435874390) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686289) (lf 47834259308566) (lf 9445881518900173848766)) (node (lf 10404369013426501148690) (lf 8254906427) (lf 15504023779) (lf 3309885)) (node (lf 99517413499013) (lf 17248526513) (lf 110016382146554406048989228) (lf 100065222246416))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 15906480269) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 53332555816989) (lf 3178761)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 1062977070777794724) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 1728707) (lf 62129856897103) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 139650057355316) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 14966972559) (lf 16846119099)) (node (node (lf 10537312389) (lf 139654889193596) (lf 10537312389) (lf 10537312389)) (lf 828761849185206420) (lf 53332690034775) (lf 3244315)) (node (lf 2214830097) (lf 139100905971885) (lf 9076843046387410583718) (lf 3277139)) (node (lf 8486322021408760414342) (lf 12027736546106338197510) (lf 140203907735727) (lf 12214255646)))) (node (node (node (node (lf 286727) (lf 1335363) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 876621) (lf 132507192107217)) (node (node (lf 112710479126669) (lf 876611) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 1794259) (lf 69827243663423)) (node (lf 1543675913) (lf 9076653869361651826838) (lf 53332690051153) (lf 3260715)) (node (lf 55528894308389) (lf 140200551866551) (lf 1958123) (lf 3285391))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 5436448837) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 16912449622) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686377) (lf 6241869907) (lf 17249067249)) (node (lf 18143888236565) (lf 16845873339) (lf 59380406698052) (lf 3244351)) (node (lf 6641602578041397330052) (lf 1153025970829459632) (lf 132507057823949) (lf 9664462864))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 6376005711) (lf 2056315)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 68725987057693) (lf 3326217)) (node (lf 52231030431767) (lf 12685107357) (lf 61029808136231) (lf 3195211)) (node (lf 100617059377319) (lf 1679557) (lf 62129856700463) (lf 10469769244))) (node (node (node (lf 1140924423) (lf 12214599734) (lf 1140924423) (lf 1140924423)) (lf 4228243471) (lf 62128917192781) (lf 68727731888189)) (node (lf 1237015) (lf 34638307680295) (lf 69825498701911) (lf 3178785)) (node (lf 10625756950164884652048) (lf 1564735) (lf 15638257893) (lf 3277149)) (node (lf 22542605918217) (lf 127007486173319) (lf 131407143362735) (lf 786462)))) (node (node (node (node (lf 1204357) (lf 786467) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 141303419314353)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914795126824) (lf 14161584277) (lf 69827176546366)) (node (lf 2147663892) (lf 12416639145) (lf 53332622934096) (lf 3211569)) (node (lf 88253503491431971867082756) (lf 12819341473) (lf 68727060930661) (lf 3187075))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 7315497029) (lf 2023635)) (node (node (lf 1543675923) (lf 876640) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 6376087579) (lf 3187075)) (node (lf 51131384602653) (lf 9224227824150620029082) (lf 128108474425509) (lf 3350935)) (node (lf 30239724216359) (lf 1153024871049330848) (lf 132507057627309) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 12080300084) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 5302181903) (lf 8523833435)) (node (node (lf 1946329093) (lf 16107044971) (lf 1946329093) (lf 1946329093)) (lf 32988906012692) (lf 16980353243) (lf 3162383)) (node (lf 3468267126628559306766) (lf 139100906021021) (lf 56631426072614) (lf 3342667)) (node (lf 127005875314855) (lf 15369543813) (lf 69826438094895) (lf 15771861020))) (node (node (node (lf 2751602697) (lf 15772074038) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 12396644407632502292496) (lf 68727664771132)) (node (lf 2080563207) (lf 30239925518358) (lf 69825498701855) (lf 3227941)) (node (lf 303139) (lf 34638307647519) (lf 15638257833) (lf 3318163)) (node (lf 22542538801160) (lf 1712327) (lf 9372026984762365821102) (lf 1925150)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 385059) (lf 1925325) (lf 9445818464107209818288)) (node (node (lf 113261375774854) (lf 17046683715) (lf 113261375774854) (lf 113261375774854)) (lf 11879702673) (lf 47834326425623) (lf 9445881521099734106334)) (node (lf 10404224882845128286226) (lf 4228358203) (lf 53332488618016) (lf 3326257)) (node (lf 125905692598437) (lf 17248542881) (lf 68727060930605) (lf 9663963152))) (node (node (node (lf 11074117765) (lf 11274993704) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 15906513101) (lf 2056371)) (node (node (lf 3025491222364862709779) (lf 17046683744) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3691405331) (lf 14832853147) (lf 3260675)) (node (lf 3394471143134332141580) (lf 68723570860061) (lf 1062977070778040516) (lf 3293509)) (node (lf 56627600613383) (lf 680003) (lf 9298240007368015970476) (lf 10469228572))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 16040730831) (lf 16980599003)) (node (node (lf 10182836931262867980292) (lf 17046683755) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973625493) (lf 16980353181) (lf 3162391)) (node (lf 53328528793629) (lf 12684992669) (lf 131407143297191) (lf 3293521)) (node (lf 127005338427527) (lf 56630687948871) (lf 140203907735783) (lf 286750))) (node (node (node (lf 11342520455) (lf 704579) (lf 11342520455) (lf 11342520455)) (lf 12819226767) (lf 132505178595473) (lf 141304224653501)) (node (lf 5838659591) (lf 100617327796375) (lf 69825364418639) (lf 3211559)) (node (lf 1351843) (lf 11732412989545260630046) (lf 16175145129) (lf 3178861)) (node (lf 101716168335525) (lf 1908933) (lf 62129856946225) (lf 11274616867))))) (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (lf 128104984289445) (lf 1044949476048404616) (lf 508967238280806448)) (node (node (lf 9887797121271134789636) (lf 15302418532) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62125695688745) (lf 6107619411) (lf 1139548160517701820)) (node (lf 84023517546408279781031942) (lf 9076653869361651925158) (lf 105785658228184424664121374) (lf 3162411)) (node (lf 29140078370853) (lf 12819292335) (lf 876643) (lf 3162479))) (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 1925339) (lf 1007667)) (node (node (lf 2951695242168969052168) (lf 876630) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16174686381) (lf 51682885550102) (lf 9408965512754617893054)) (node (lf 119857237680274) (lf 4501284810151336230938) (lf 1876069) (lf 3326269)) (node (lf 125906229502117) (lf 17248493745) (lf 110016824881924623630434348) (lf 9664225296))) (node (node (node (lf 1006706695) (lf 15771959336) (lf 1006706695) (lf 1006706695)) (lf 7315234853) (lf 8707854109071898083468) (lf 17114783975)) (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 68725718605853) (lf 3211529)) (node (lf 8117414157133615890572) (lf 11658617006051033448476) (lf 1892455) (lf 3293511)) (node (lf 88859811120685952419553314) (lf 1859779) (lf 62129856897071) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 1712209) (lf 9372081034554964132026)) (node (lf 12147990677) (lf 846776247694688404) (lf 69825498701915) (lf 3277083)) (node (lf 6509830173) (lf 139100905971869) (lf 9076870068535266164902) (lf 3293523)) (node (lf 8486322024707295297670) (lf 15503843527) (lf 132507191861423) (lf 548894)))) (node (node (node (node (lf 548871) (lf 1597603) (lf 548871) (lf 548871)) (lf 8560118009301034123428) (lf 745551) (lf 132507192107185)) (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672337) (lf 1728659) (lf 69827243532351)) (node (lf 2214780937) (lf 9076653868811560468630) (lf 53332690051105) (lf 3309867)) (node (lf 55528088969221) (lf 140200551833775) (lf 1925347) (lf 3309935))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 6241787981) (lf 67076786634802)) (node (node (lf 7674638256168252850312) (lf 17046683734) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 8255152219) (lf 17249050865)) (node (lf 51129237069845) (lf 16845889723) (lf 59380406698020) (lf 3277119)) (node (lf 8412490009117514285188) (lf 1153025970829459616) (lf 132507057823917) (lf 125353990062096))) (node (node (node (lf 1543626759) (lf 100067638165556) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 7449747535) (lf 8523849851)) (node (node (lf 1946329107) (lf 131956831289446) (lf 1946329107) (lf 1946329107)) (lf 29140480991253) (lf 68725718491165) (lf 3178765)) (node (lf 2287540397372235497486) (lf 16980091067) (lf 60480052543558) (lf 3244363)) (node (lf 96218610196615) (lf 15369609413) (lf 69826438291535) (lf 125354795368476))) (node (node (node (lf 2751537159) (lf 125356540198966) (lf 2751537159) (lf 2751537159)) (lf 7449600047) (lf 53331750395921) (lf 68726792364093)) (node (lf 2080563219) (lf 34638307581975) (lf 53332690001951) (lf 3244321)) (node (lf 10805813393) (lf 34638576148511) (lf 128108608659625) (lf 3293533)) (node (lf 26940786663433) (lf 1035941177349128326) (lf 140203773255855) (lf 15301640222)))) (node (node (node (node (lf 1335429) (lf 1335392) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 1695949) (lf 9445818464107210014928)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 11216124826914795126800) (lf 1810581) (lf 69827176415294)) (node (lf 1476558856) (lf 12416622761) (lf 436900847076114464) (lf 3244337)) (node (lf 88255274378863047984037892) (lf 12819308721) (lf 62129722662989) (lf 3219847))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 7315628109) (lf 2023603)) (node (node (lf 5570207763) (lf 1925216) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 4501428942933745877018) (lf 3195139)) (node (lf 51129237020685) (lf 1548349) (lf 130307497681061) (lf 3178821)) (node (lf 56628003282983) (lf 1597507) (lf 139104127590605) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 12080382004) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 7449862223) (lf 8523833403)) (node (node (lf 3557007381) (lf 16108052592) (lf 3557007381) (lf 3557007381)) (lf 29140413874196) (lf 14832853149) (lf 3211535)) (node (lf 3468267126628559273998) (lf 12685058221) (lf 60480052314150) (lf 3178833)) (node (lf 127004935774343) (lf 15369609413) (lf 110620845065368920025317422) (lf 131951865233436))) (node (node (node (lf 9740061023700435124228) (lf 131953610063926) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040468655) (lf 12396716465226540220432) (lf 68726725247036)) (node (lf 3691241495) (lf 34088551759894) (lf 69825364451415) (lf 3309861)) (node (lf 319523) (lf 69823216672815) (lf 16175145189) (lf 3162467)) (node (lf 26391030841352) (lf 1908935) (lf 9372022478413690945710) (lf 16107044894)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 483375) (lf 1695939) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 52232641372183) (lf 9445881521099734106302)) (node (lf 10404368998033204142098) (lf 4094124083) (lf 1859683) (lf 3178813)) (node (lf 99517145063557) (lf 12685090993) (lf 68726792429645) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 11275075624) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 14027432077) (lf 1859795)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 14967070875) (lf 3293443)) (node (lf 88521223348365) (lf 33538661785629) (lf 1062977070778040484) (lf 3342661)) (node (lf 30239724199943) (lf 811075) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14966972615) (lf 16980598971)) (node (node (lf 10537312403) (lf 17047576702) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 139103053652125) (lf 3277079)) (node (lf 2214846481) (lf 16980091053) (lf 9076870068535266394310) (lf 3342673)) (node (lf 127005875298439) (lf 56630687883271) (lf 132507192058063) (lf 1335326))) (node (node (node (lf 11342520453) (lf 1597526) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 16174948557) (lf 139104127525053)) (node (lf 5838921751) (lf 105015642742935) (lf 52232641437727) (lf 3227943)) (node (lf 1368227) (lf 11732696719070832541742) (lf 1080992019110461608) (lf 3195245)) (node (lf 128104447402149) (lf 1613961) (lf 62129856716849) (lf 11275624488))))) (node (node (node (node (node (lf 286725) (lf 548899) (lf 286725) (lf 286725)) (lf 101716168319113) (lf 647245) (lf 62129789599792)) (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688721) (lf 5839151123) (lf 1153060608667254972)) (node (lf 10134634630) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 55528357437477) (lf 17114325175) (lf 1007723) (lf 3211631))) (node (node (node (lf 1409359877) (lf 16107044899) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 1053962173398220994) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 1925206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1794139) (lf 141304359002353)) (node (lf 119859250946194) (lf 12819341499) (lf 59930162520101) (lf 3162431)) (node (lf 125905692565637) (lf 17248493729) (lf 110016824868412175078228012) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 131952670539816) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 1695823) (lf 17114783927)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 68725987057741) (lf 3227913)) (node (lf 52229017165851) (lf 11658900734477227884572) (lf 61029808365639) (lf 3342663)) (node (lf 88859811084653856798556166) (lf 1613893) (lf 69826572574799) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 62128917192783) (lf 2072701)) (node (lf 12147925125) (lf 846777897163456660) (lf 53332690034719) (lf 3293467)) (node (lf 53328528777233) (lf 139100905906333) (lf 9076870067985174806694) (lf 3342675)) (node (lf 1384489) (lf 13893165191) (lf 140203773452495) (lf 1597470)))) (node (node (node (node (lf 9518817198302440767492) (lf 704547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 876623) (lf 141303419347153)) (node (node (lf 9961593105863934074886) (lf 1597547) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695639569) (lf 1810643) (lf 69826438225983)) (node (lf 2214764553) (lf 12416639157) (lf 53332689952801) (lf 3326251)) (node (lf 55528894341157) (lf 1144019321196298414) (lf 2056427) (lf 3342703))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 7315529805) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 15301640288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686353) (lf 6241869851) (lf 141304291885296)) (node (lf 33537319477269) (lf 12550824091) (lf 55531914428452) (lf 3309887)) (node (lf 8412526040113556504708) (lf 1153025970829394080) (lf 139104396091597) (lf 126453501706256))) (node (node (node (lf 4764852231) (lf 12080144436) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 6375989319) (lf 8389615707)) (node (node (lf 3556941843) (lf 138553901154406) (lf 3556941843) (lf 3556941843)) (lf 33538661720085) (lf 12839366271999406604316) (lf 3195149)) (node (lf 3468132018089646800910) (lf 103916399665309) (lf 60480052543526) (lf 3260747)) (node (lf 127005338443943) (lf 1876165) (lf 69826438291503) (lf 126454307012636))) (node (node (node (lf 1140924421) (lf 126456051843126) (lf 1140924421) (lf 1140924421)) (lf 4058562945784431820814) (lf 62127843418129) (lf 68727664902236)) (node (lf 3691175955) (lf 34088551858214) (lf 69825498701903) (lf 3178789)) (node (lf 10805805200) (lf 69823216705591) (lf 16175145191) (lf 3342685)) (node (lf 26940786647049) (lf 1630405) (lf 9372026984762366017710) (lf 15435874334)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 385069) (lf 1679555) (lf 9445818464107210014896)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 11879702697) (lf 120960373522580) (lf 69826371108926)) (node (lf 2147663880) (lf 101717040857256) (lf 53332622934048) (lf 3260721)) (node (lf 99517413531813) (lf 12819243169) (lf 62129722662957) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 6241755149) (lf 2056419)) (node (node (lf 1812127763) (lf 16107044960) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14967087323) (lf 3227907)) (node (lf 51131384569877) (lf 33539064504349) (lf 128108474179749) (lf 3195205)) (node (lf 30239321546759) (lf 565315) (lf 139104127590573) (lf 138548129792016))) (node (node (node (lf 2582715319200744800263) (lf 125356405981236) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15906349229) (lf 14027448519) (lf 8255135803)) (node (node (lf 3556941829) (lf 16912449643) (lf 3556941829) (lf 3556941829)) (lf 32988905898004) (lf 16980353229) (lf 3178773)) (node (lf 1318945) (lf 12685058205) (lf 131407277777063) (lf 3211601)) (node (lf 100617059360903) (lf 15369543813) (lf 110621361578709332567638062) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 138550679928886) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 16174948559) (lf 141304224768237)) (node (lf 5838725143) (lf 101717107957927) (lf 52232909938719) (lf 3326245)) (node (lf 417827) (lf 69823216672799) (lf 132506789388457) (lf 3195235)) (node (lf 26391030824968) (lf 15637995657) (lf 1974385) (lf 16912449566)))) (node (node (node (node (lf 1335443) (lf 876579) (lf 1335443) (lf 1335443)) (lf 876591) (lf 1794255) (lf 9445818463007429755056)) (node (node (lf 44531361898505) (lf 786518) (lf 44531361898505) (lf 44531361898505)) (lf 11879686313) (lf 51682885648454) (lf 9445881521099733975230)) (node (lf 10404369013426501156891) (lf 8254890043) (lf 6913040483) (lf 3195197)) (node (lf 125906229469349) (lf 17248526521) (lf 68726792429613) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 15906480325) (lf 1859763)) (node (node (lf 12013707411) (lf 15301697636) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 1810525) (lf 3326211)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 1044961022799544484) (lf 3162439)) (node (lf 56628540203047) (lf 1614019) (lf 1957999) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 131953475846196) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 16040714439) (lf 17114816731)) (node (node (lf 12147925139) (lf 138554572243056) (lf 12147925139) (lf 12147925139)) (lf 846777897163571364) (lf 1135028616763637916) (lf 3326231)) (node (lf 6509830175) (lf 16980091037) (lf 9076870068535266394278) (lf 3162451)) (node (lf 6715398561535624495238) (lf 12027736550504854511682) (lf 132507192058031) (lf 11274616862))) (node (node (node (lf 11342585993) (lf 786499) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 16174948497) (lf 1153060609606910172)) (node (lf 47832446984211) (lf 135802505322647) (lf 69825364418591) (lf 3260711)) (node (lf 1466531) (lf 11732696719070832476190) (lf 1925227) (lf 3260781)) (node (lf 128104984289447) (lf 1908945) (lf 62129722499121) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 128105521160357) (lf 745549) (lf 62129655382064)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 12470404365078690807826) (lf 2089087)) (node (lf 2214780949) (lf 9076626847213796245654) (lf 14967062734) (lf 3244331)) (node (lf 29139809902597) (lf 17114325167) (lf 1941739) (lf 3244399))) (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 1679437) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 16107044950) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 6376104027) (lf 17249067261)) (node (lf 1286173) (lf 12685107355) (lf 55531981545509) (lf 3211583)) (node (lf 125906229436549) (lf 855787295642878112) (lf 139104396091621) (lf 9664380944))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 3984766962290204639244) (lf 5436465223) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 15435915366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 53332555702301) (lf 3293449)) (node (lf 52231030448159) (lf 12685107381) (lf 56631493189671) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 1459208065340948484) (lf 69826572574767) (lf 10469687324))) (node (node (node (lf 1122313) (lf 12214517814) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 53331750412305) (lf 68727732019261)) (node (lf 810733704834072708) (lf 1499191) (lf 53332690001999) (lf 3326235)) (node (lf 6509830161) (lf 9298010295745849426076) (lf 132506789404901) (lf 3178845)) (node (lf 26940786663461) (lf 15503777927) (lf 140203773452463) (lf 704542)))) (node (node (node (node (lf 1106053) (lf 1335382) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 876635) (lf 132507057660081)) (node (node (lf 9961593105864873607183) (lf 1925315) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 11215841098488869093392) (lf 1728661) (lf 69827176546398)) (node (lf 17593662603272) (lf 101717107974313) (lf 53332555735073) (lf 3178801)) (node (lf 55528894275589) (lf 12819341489) (lf 1941613) (lf 3252619))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 6241755205) (lf 2023651)) (node (node (lf 1204243) (lf 15435874400) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6376087635) (lf 3162371)) (node (lf 51129505521685) (lf 16845856923) (lf 59380406452260) (lf 3326271)) (node (lf 1368103) (lf 1153025970560958624) (lf 139104396091565) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 7449731143) (lf 8389615675)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 32988906012708) (lf 12839492372788972978204) (lf 3244301)) (node (lf 3468267126628559306774) (lf 139100906021045) (lf 495452590436827174) (lf 3293515)) (node (lf 100616656707719) (lf 1613957) (lf 61029808201775) (lf 10469859356))) (node (node (node (lf 2751537157) (lf 12214689846) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 62128917192721) (lf 68727664902204)) (node (lf 5838659603) (lf 34088551858198) (lf 53332689936415) (lf 3195173)) (node (lf 1335331) (lf 69823216705567) (lf 132506789404841) (lf 3211615)) (node (lf 26391030841380) (lf 13356277897) (lf 8855513644349823500462) (lf 876574)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 368675) (lf 1794253) (lf 8892402629997261095088)) (node (node (lf 113259362508934) (lf 16913031292) (lf 113259362508934) (lf 113259362508934)) (lf 132503030849705) (lf 52232641470535) (lf 140204578824383)) (node (lf 2147647496) (lf 1531963) (lf 53332622835744) (lf 3309873)) (node (lf 95119098552453) (lf 17248542897) (lf 68727060930637) (lf 9663922192))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 3984911095072614285324) (lf 2056403)) (node (node (lf 5570224147) (lf 16912449632) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 16846135515) (lf 3252619)) (node (lf 3394345040695296950284) (lf 68723570860085) (lf 130307497435301) (lf 3227973)) (node (lf 56628540153895) (lf 581699) (lf 8855504637150434525356) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 14966989007) (lf 17114833147)) (node (node (lf 29139004465157) (lf 16913358972) (lf 29139004465157) (lf 29139004465157)) (lf 99517816152213) (lf 14832738461) (lf 3277077)) (node (lf 2214846493) (lf 16980091061) (lf 128108608413863) (lf 3244369)) (node (lf 127005875364007) (lf 1630279) (lf 110621361574202983892762670) (lf 139648446742556))) (node (node (node (lf 9731907719) (lf 139650191573046) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 14027448465) (lf 141304224653533)) (node (lf 3691175943) (lf 101717107859607) (lf 69825364451359) (lf 3162407)) (node (lf 811043) (lf 69823216607263) (lf 15638241449) (lf 3342691)) (node (lf 97318121824421) (lf 1712325) (lf 62129856946257) (lf 17046683678)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 483363) (lf 1925327) (lf 1007715)) (node (node (lf 2951623176328392572936) (lf 15301640278) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132503030833321) (lf 51682885648406) (lf 9445881521099197104318)) (node (lf 10404369013426366930962) (lf 4228341787) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 125905424130181) (lf 12685025441) (lf 68726792233005) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 15906611405) (lf 1728691)) (node (node (lf 14161191059) (lf 15772450916) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 68725987057755) (lf 3350935)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 1062975421309026468) (lf 3211591)) (node (lf 56628540137479) (lf 1630403) (lf 69826572574823) (lf 92369446043676))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 3288719375) (lf 16040845519) (lf 17114816699)) (node (node (lf 99516339626117) (lf 139654083887216) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571348) (lf 1826911) (lf 3195163)) (node (lf 53328528793617) (lf 103915996946589) (lf 8781695141208057757862) (lf 3227987)) (node (lf 8486285992611741450374) (lf 12027664488512300269574) (lf 140203907735759) (lf 12080021534))) (node (node (node (lf 9887652997286160605188) (lf 1597536) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1450033) (lf 1080978823360118928) (lf 1153060609606910140)) (node (lf 47832447049751) (lf 135801968320663) (lf 69825364353055) (lf 3309863)) (node (lf 1859747) (lf 12819325111) (lf 893035) (lf 3309933)) (node (lf 101716168335497) (lf 1712265) (lf 62129789829200) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x238e1ec84e70939 0xc0618086330611 0x1a4a184c2bd0609 0x239e1ba88e58c96) (w 0x23a612782510279 0xe061c08387046d 0x100a475c6210d25 0x13ac25148ed8ae2)) (q (w 0x154431382f091df 0x239e27888e691e3 0x88c1b981b105d9 0x1adc37687070326) (w 0x3435786b50d62 0x18cc31e855c91e7 0x23de2df869091eb 0x10940458093014d))) (q (q (w 0x50c19381248127 0x188c177413f827e 0x127a47cc693064f 0xac417748fb8c52) (w 0x19f247fc0ff11fb 0x192c33849018cae 0x23be07a88ee9207 0x215237ec7890df9)) (q (w 0x241642e885f0b4e 0x1a02483c51d0a95 0x1d22484c6570d4e 0x1e243be490b8f26) (w 0x24361ab89088efb 0x195c1c285d90d35 0x1fd43fb87f30c8e 0x1a3a487c7e10fda)))) (q (q (q (w 0x195c33f49118c42 0x67445f82369227 0x1b7a48ac179032a 0x18cc16f46df8f26) (w 0x246614e8236922f 0x996134826505d9 0xb4a48dc2a90761 0x169c342491d8562)) (q (w 0x1c2c3b8874e923f 0x8da490c2230822 0xb0416f49238bc2 0x374010492581ba) (w 0x24a615483a8924f 0x1c32495c3570d01 0xc12386c2230d7e 0xe041d4492d8c8a))) (q (q (w 0x14b2497c357032a 0xd8c34049318c4e 0x24d632d82369267 0x8da36ec6bf0db9) (w 0x16b434249378492 0xd8c16f44db89b6 0x724180493981c6 0xe261c482369277)) (q (w 0xf34171863f0929 0x5ec107493d833a 0x163c342493f82f2 0xaa435583b09283) (w 0x251632886929287 0x88a4a3c645060d 0x16fc34a470b8e16 0x15c40e982109293))))) (q (q (q (q (w 0x253622e85f29297 0x18724a7c2a9075d 0x127a4a8c5af053e 0x1f94010495391d6) (w 0xaa410847e58fb6 0xac416849558af2 0x249e072892692af 0x19c24acc4bd0ce1)) (q (w 0x624167495b8c92 0x257e1e6853c92bb 0x19c24b0c0c905a9 0x13a424e49638c46) (w 0x1044485878492cb 0xac417649678ba6 0x25ae32b869892d3 0x1c1c4b6c78f0d69))) (q (q (w 0x94c2dc496f801a 0x8da4b8c5390a7a 0x6240f7497386c2 0x25de25e849492eb) (w 0x1d2a1a7c34f12e5 0x25b6208800d12da 0xb824b9c58f0cdd 0x164430349798342)) (q (w 0x25f615882ce92f7 0x14aa4bfc78f0e95 0xaf417049818c3e 0x26162d985389307) (w 0xd461a88365046d 0x145a1b2c1890a59 0x1afc35e498789e2 0x31e16080c68d7b)))) (q (q (q (w 0x1a3a35fc2c30c81 0x192434949898bee 0xb0c11b498b86d2 0x11542d88424931b) (w 0x11561df861b0c2a 0x128a4c7c65f046d 0xac4178499181f6 0x264627489909327)) (q (w 0x145a4cac5990cdd 0x118c28c499788de 0x1adc35a800c9333 0x9d413783a88d6b) (w 0x9d413783ac8d6f 0x186c21c85ba9337 0x1c408a499d8c2a 0x26860748110933f))) (q (q (w 0xc124d1c4310cd9 0x26960bd81d7131a 0x19024d3c2bd05b9 0x8dc4d282c30656) (w 0x8da195c1d702f6 0xa9c1d349a5839a 0x25be4b782229353 0xbb2383c7070445)) (q (w 0xda435149ab8c4e 0x26be30f8528935b 0x8da3a5c74b0821 0xd3411b49b1868e) (w 0x18e4171434d86be 0x26ce033811686bf 0xb8a4dac24f05bd 0x3cc17949b7855e)))))) (q (q (q (q (q (w 0x26ee31186929373 0x1abe35886af0019 0x1452358c3751371 0x3ec25049bd82c6) (w 0x27061c2869a937f 0x263a4e1c0e90945 0x137c28a498f8b1a 0x271e03887a6938b)) (q (w 0x452473c8e70fcd 0x32408849c981ee 0x273632b869a9397 0x45a4e7c0f50fc1) (w 0x13c43f349d181aa 0x13c427487e693a7 0x128431482f093ab 0x14f24ecc0fb13af))) (q (q (w 0x6240f849db87aa 0x277e27587e093bb 0xb424f0c96305a1 0x13ac3fa49e3855e) (w 0x34c19f82d093cb 0x27a6274851093cf 0x12524f5c62912c9 0x27be16889ed8192)) (q (w 0x27c641c84e91091 0x27ce24582c50c81 0x1f7a4fac8ef0fbd 0x13ac3ef49f782ba) (w 0x27ee0aa851693f3 0x19b24fec1590a29 0xcb432049ff8b22 0xcf4337432d865e)))) (q (q (q (w 0x242c3b7432f8b32 0x1416282890b8822 0x26c2500c0ff0945 0x281616f8a0386a6) (w 0x171c3474a0783ae 0x14f421e853a9413 0x283607a87e89417 0xb4c507c6270a55)) (q (w 0x186c21c86149423 0xb7c4bc89b09427 0x7400c810492f3 0x2856312854a9363) (w 0xa841c04a178942 0x1a3a50cc3ab0762 0x3c0824a1b8b7e 0x179c11b4a1d8022))) (q (q (w 0xd5c46b8a02943f 0xd241ac82369443 0x289628e854c9447 0x1d5439ac7930e69) (w 0xafc0d582dc944f 0x1941834a298452 0x6041724a2b80c6 0x28be22e85f0945b)) (q (w 0x28c62e585cd1241 0x249a519c6250aa1 0x14842ae4927877e 0x28de0db8552946b) (w 0x153251cc5bf1449 0xa6c1d74a3b8b7e 0xec41c18a22947b 0x192c3474a3f875e))))) (q (q (q (q (w 0x290e2c8866e9483 0x16f4522c3d70ac9 0x238427e87f4948f 0xc1a525c8a91493) (w 0x18e416f4a4d81d2 0xe0c1518236949f 0x29461d583b106fe 0x294e0d783d70ac1)) (q (w 0x128252ac1d70605 0xdfc11b4a339466 0x19141c2830294af 0x296e05d82de94b3) (w 0x19fa52ec3c50a59 0x13f44724a5f8b4e 0x24de138893694c3 0x290202dc05b0ac1))) (q (q (w 0x18f416e4a638b7e 0x299e31e82e094cb 0x157235ec6bd0019 0x192c3364a698c86) (w 0x237c14687b694d7 0xe261c5838894db 0xc0a537c1a705c1 0xe2c34d8a7184ee)) (q (w 0xc1a539c6450cae 0x29d615e830904ea 0x29de316865b046e 0xb8252ac64714a9) (w 0xda418049b5936a 0x16fc3004a79835e 0x28b61998a2c94f7 0x50a53ec3890611)))) (q (q (q (w 0x14742a84a7f8072 0x2a0e32486829503 0x191453e4a858b1e 0xe14322830894fb) (w 0x2a264c7869a950f 0x14e2545c0610605 0x8da546c5a90796 0x1f7a547c35b0696)) (q (w 0x8bc1b34a9189fa 0x18e434d4367844a 0x2a5632586909527 0x1a8434e85e1131d) (w 0x10444bf8736952f 0xd4c15183b092ff 0x1a7c31686a09533 0xe412881aa8d3f))) (q (q (w 0x5ec0f046a182f2 0x198e2c6866283c3 0xfaa2f9c5890be5 0x16242f743eb877e) (w 0x17b62c485ec8bdf 0x78a0eec17b03b9 0x5ec0ef41e382f6 0x17c62c485f083bf)) (q (w 0x16e22dbc5870b6d 0x161c2dd45b98b0e 0x6ae0bc81aa8b77 0x6b20d4c1790351) (w 0x16244a641ad82f2 0x2a1e1868a86929b 0x28ba49bc179126d 0x15fc2d24a2f8b12))))))) (q (q (q (q (q (q (w 0x168e2bf85a28b4b 0x7022d0c57f0b41 0x5cc0e341c182e6 0x70e0b981c2838f) (w 0x121a0e2c1730389 0xedc1ef44878772 0xf761db83dc87bf 0x6421f0c3b707c1)) (q (w 0x16042ea419182e2 0xf1e1da83c68bab 0x174a2ebc5810bad 0x160c28f45d38b02) (w 0x64e0b881928a3f 0x11524a5c0791295 0x8cc51444558456 0x28a626489fc8467))) (q (q (w 0x28c24bcc01312f1 0x5e44974a318b02 0xcae323832a925f 0x23ca049c01b0125) (w 0x1aec00648f382e2 0x1ace359800c8d77 0x88a006c6b90019 0x1c1411146b98e06)) (q (w 0x88e38482228e07 0x1042382c7470821 0x1d3420847098e92 0x1d263a784108e8f) (w 0x121a208c7510821 0x1d7c243474d8ec6 0x1d463b084868e9f 0x121a3afc765090d)))) (q (q (q (w 0x1ddc28f44878eba 0x1d863ba851e8ebb 0x1c9228fc7730a3d 0x1e4436847258f22) (w 0x1b663c886d88da3 0x1cf237bc7910ded 0x1e443c1473d8f22 0x1ae63c886b88ec7)) (q (w 0x121a382c7910e09 0x1e4428f44878f22 0x1b363c986cc8a3f 0x1c72377c7930ddd) (w 0x1e4c3bd471d8f26 0x1ace3c986b28ecb 0x1c22381c7930e05 0x1e4c3b047098f26))) (q (q (w 0x1b163c786c48ec3 0x1bea378c78f0de1 0x1e3c39b46fb8f1e 0x1d063c787408e6f) (w 0x1c523a7c78f0e9d 0x1e2400647158f12 0x88e3c48222801b 0x1b1a3a3c7890e8d)) (q (w 0x1dc437246c78ee2 0x1ce63b887388dcb 0x1d623a1c7710e85 0x1dc43b547598ee2) (w 0x1aee3b886ba8ed7 0x1d323a4c7710e91 0x1cc4397474d8ee2 0x1bd639886f48e5f))))) (q (q (q (q (w 0x1c02373c7310dcd 0x1cc436447018e62 0x1c8e39887228d93 0x8238cc7310e31) (w 0x106c0104731911e 0xf061e080208837 0x821dec3bd0041 0x22340104771900e)) (q (w 0xece1d980208ee7 0x821dfc3bf0041 0x105401043c38786 0x10862108020882b) (w 0x823bac8370041 0x225c01047779106 0x1e0e44d80208ef7 0x823c4c8930041))) (q (q (w 0x2194010478f90f6 0x1e4e44380208f23 0x82403c87f0041 0x1e940104837909e) (w 0x863e280208f4b 0x109200fc01f0849 0x5421247c59016 0x6e00d8424802b)) (q (w 0x1cc2212c8230f89 0x5bc3b847319046 0x1dce41087728ee3 0xf0a1d9c8090765) (w 0x5dc3ae43c382fe 0x147e0bb851e8ebb 0x1dd23b0c1770ec1 0x205c3bb47758ff6)))) (q (q (q (w 0x1dee415877a8eef 0x1e223c1c82f0f05 0x203c3c74789904e 0x1e4640187908f1f) (w 0x201a3c9c81b0f25 0x1ffc41b47c59026 0x1e6e3cd87a4900f 0x24ba010c7bd0041)) (q (w 0x3c04947a58626 0x202e31382d28127 0x14ba41bc1891421 0x24c4167484f8312) (w 0xacc4b748658312 0xb440c3887b856a 0x283c167487f85aa 0x221e32385609107))) (q (q (w 0x954340488d83a2 0x9240d6488f8b6e 0x74c2b8894b041e 0x225e1ba88fe9127) (w 0x215a44dc3891259 0xb82496c85d0b7e 0x223c33e492f8336 0x24c60e8855c911f)) (q (w 0x252e146807103e9 0xeac14c82a114ad 0xe0c1d74a118762 0x2a761e284949537) (w 0x2a7e521862312b9 0x2a8613882790149 0xafc551c03b05b9 0x1ccc1e342338466)))))) (q (q (q (q (q (w 0x14ac29487050316 0x14ac30f866c954b 0x2aa62348518954f 0x2aae21f82530b6d) (w 0x18cc33f868105ba 0x93449a4aad8c5a 0x25ba49ac6850d02 0x1a72557c1b30372)) (q (w 0x94c0d54ab18cae 0x18e416e82df0076 0xb7a559c6850d02 0x8da119c2bf0466) (w 0x1ad255ac2a10532 0xda41d34ab781da 0x7bc0c2870a9573 0x2aee1b982eb06da))) (q (q (w 0x10424a2c4e31289 0x104255ec46508d2 0x145c30384ed0b26 0x1aec55d8945157a) (w 0x1bc03580ed0d7a 0x1a3a55dc1170222 0x2b0655e8abf8ca2 0xb8c2db86390d05)) (q (w 0x50c35080870112 0x2b162c985fe9587 0x2af455fc4e3157d 0x194c3864ac78bf6) (w 0x25142fd8abd0d22 0x2b2e06881169593 0x1452566c1b71449 0x2b462608acf89ca)))) (q (q (q (w 0x2b4e08a82eb03e5 0x145a56ac2b712dd 0x180256bc6050d1a 0x7ba56cc57f0b02) (w 0x2ad256dc17302e2 0x2b763d088711006 0x2b7e081800d0db5 0x2b863a4877f0b49)) (q (w 0x1af2571c0f70d79 0xbba572c06f00d6 0x1c3435e82b701da 0x62c0c281b50362) (w 0xbba573c1f503e6 0x2bae0768ae98572 0x2b965758ae515cd 0x1042573c1b10e0d))) (q (q (w 0x138c28a4aed88a6 0x181c25e894095df 0x163c4894af18a32 0xeec44088990a52) (w 0xe143fb4af3876a 0xc344d34af58fc2 0x19fc21f85b695ef 0x2bee31482ee95f3)) (q (w 0x2bf6064818105c5 0x2b0a57fc65b0d01 0x1e5c580c4d901c6 0x2c043e34b038f72) (w 0x5745814b018f4e 0x5540b181671607 0x1b5a582c1e50bea 0x13045774b07801a))))) (q (q (q (q (w 0x32c35e8abd15df 0x2aee035806f1576 0x1452584c3750fd6 0x13c4088814f0256) (w 0x2af457287eb01e6 0xf1c297412b928a 0x1c2c3998595030a 0x44406586bb0d5e)) (q (w 0x1fdc079836b06e2 0x1bc0358b09118a 0x1fda0a7c46915a6 0x23145728abd15a2) (w 0xf1a095c14f0256 0x53e294852b0316 0x44209bc0cb026d 0x1542568c0ed0196))) (q (q (w 0x2b4c5724b09836e 0x2c045778abb0822 0x794237846508d2 0x21e456c8adb0bea) (w 0x2b942084abb913e 0x2b5c2198453094e 0x146428b86070c0a 0x1f1a569cad915b6)) (q (w 0x2aec3d3816b0256 0x2c144558ad308de 0x227c43c8ad915b6 0x1f9c2728abc8257) (w 0x137c34f836915ca 0x12f430085150b7a 0x244c57886810b1e 0x2c1409586a70cae)))) (q (q (q (w 0x227c43c8ad915b6 0x18b424986828257 0x4440d780e9060e 0x6ac06481ef04a6) (w 0x269c16f81810076 0x219c15e8b0503ca 0x4ac433830d0256 0x2aee06586ba8257)) (q (w 0x2b4e28e85bf0a95 0x1a3a095c3570255 0xbb2542c5ff150a 0x6d41784ad78c46) (w 0x5400d878295e3 0x1a9c5584b0191b6 0x2c2e0b187b8960b 0x2c36397865306f1))) (q (q (w 0x1a4a587c4770159 0x16042ff4b1186de 0x14ac40a4b138afe 0x2ada58ac17102ee) (w 0x58c5814ab781ee 0xa342fa81e502aa 0x6044d34b038256 0x2204431852d061a)) (q (w 0x1c3258bc3b50776 0x2b1c564868f0642 0x25da563c5170bf6 0x5ac3cb49778192) (w 0x2b1e2788ac69593 0x219c58cc0f305dd 0x190c5588369070a 0x53c313851d1142)))))))) (q (q (q (q (q (q (q (w 0x137c272874b0e6e 0x146428a846508d2 0x242448984bd0b1e 0x1f9c56388ab0d4e) (w 0x203443c88a3113e 0x4ac14482831606 0x344571412b86ae 0x2b1e08b8ad1022a)) (q (w 0x2254571c5910a51 0x2c0e1da83bb1102 0x235258dc15d0f71 0x2c762bf85850cde) (w 0xd0a58fc64b1485 0xc7435c8b218e36 0xc743868abc9647 0x19cc33685190c9a))) (q (q (w 0xe9c1c286ac964b 0x88c3954b278762 0x145a594c31906fa 0x2af4208860508a6) (w 0x19345524b2b95b2 0x5743fa4aa58c3e 0x19b42c28b22965b 0xda41d64b238ce6)) (q (w 0x2cc62c2866c965f 0x19342824b25964a 0x1a42599c9030ce2 0x1d24282870b0632) (w 0x2cde0ae87ea966b 0x2c9659285fd0a31 0x7d4297806f078d 0x1c3418c88e49673)))) (q (q (q (w 0x86c1a14b3b8bae 0x147459c81851676 0x1c8c3998785029e 0x142459587050e12) (w 0x19b425f84c90a1e 0x11942348aa51486 0x2b6c2c886070c02 0xadc3154aa595b2)) (q (w 0x2ce632786709657 0x58c5914b3b8672 0x2440554b25964a 0x8dc3c783f707f6) (w 0x18fc15f82c1092a 0x1a84042808705c6 0x38c1aa816b0286 0x2c9425e84c90f8e))) (q (q (w 0xa3414182890f4e 0x22940f282c704fe 0x227c2c8880d101e 0x2c0c44f88a9154a) (w 0x1532048c12b058e 0x1a42095c5c30366 0x244a552c25d04c2 0x16f430c4b258d4e)) (q (w 0x25b6078896c967b 0x7c259fc0c9022d 0x2d060358115009e 0xa4c2d187650e21) (w 0x7c25a1c23f085a 0x2b5c5524b4580de 0x1c3a56bc25d04b6 0x14ba5a3c2930d72))))) (q (q (q (q (w 0x1c143a94b49805a 0x22445a6c4731697 0xeec0a74b4f91a2 0x11cc3aa87350e12) (w 0x2d4611f85a2829f 0xb41e386bd0e75 0xc3416f4b53876a 0x7ac1784b55857a)) (q (w 0x6044db4b57822a 0x14aa5acc62b136f 0xd4c54b4b5b8b06 0x1aa418683850752) (w 0x45407987f496bb 0x14164b6850496bf 0x166c14987190821 0x19b4552823d0afe))) (q (q (w 0x192c48184e309da 0x97412d82f292db 0x2d1c18d862a96c3 0xee440288890776) (w 0x240c4b68aa5047a 0x15fc598496d8c96 0x248419c80d89663 0x1b6c08180090002)) (q (w 0x2c438287470daa 0x1c408b8115162e 0x112459882c712da 0x2a9427184f10a32) (w 0x166c481823d0666 0x18aa36ac64b0cda 0x2cd415b85d30a3a 0x1b6e3a4878b1242)))) (q (q (q (w 0x2c5e0b9817103e1 0x1b6e3a387510db5 0xee41dd8b590a59 0x3dc58b8b530db6) (w 0x45c08a80c90162 0x166c36a896d00e2 0x19b45528333047a 0x192c48184f109c6)) (q (w 0x14642248b310122 0x167411e86728dab 0x20409b83428db7 0x1d54366871d0d66) (w 0x4de037806b08e6 0x22142c785d90c31 0x22642a785290d52 0xedc1da83bb1122))) (q (q (w 0x10a44d7866c8a9f 0x289c239471d8b36 0x289e292862a92db 0x1542583cb0701b1) (w 0x14742954b1780a2 0x1134229854a966b 0xd5c1aa87d496b3 0x2d961ab8b5496c7)) (q (w 0x14aa58bc04f162d 0x2d840f686271686 0xf1a5b3c11516ae 0x10b45a84b698852) (w 0x2db62ec861a96d7 0x2d225b7c51d0a51 0xd5c4894b498316 0xc341ab89a696e3)))))) (q (q (q (q (q (w 0xa4e388829296e7 0x2dd6205840708e5 0x2d9a5bbc3850751 0x1aac4394b6780e2) (w 0x10cc2974b7990ea 0x32c2674b7b885e 0x1d2c3a386b50ed2 0x2dfe043823696fb)) (q (w 0xc0a5c0c30d0611 0x1cd45b44b83861a 0xb8c31c8680970b 0x1e025c4c357170f) (w 0x2d462bf8b510e1a 0x2e2e2c285810d1d 0x1a4a06cc4c101b1 0x243446c4b8d8ca6))) (q (q (w 0x1aac46f4b8f91aa 0x1aa44704b918d4e 0x2c1a5c8cb9111ba 0x1b5c06c8411098e) (w 0x3b407b86bd001a 0x14b206cc115022e 0x44431382b916a6 0x1b5e5bd8b4116ae)) (q (w 0x2c5a5abc47d0c2d 0x112c3474b938a3a 0x2d6a5cac4ed0a2e 0x8f43374b5b8afe) (w 0x26bc3374b978b3a 0x2e6e0588b069733 0x52a5cec03d0779 0x2e5a0a5c25d04be)))) (q (q (q (w 0xc2a5cbc59d1302 0x2bf408b4b9f83ae 0x272257ec06b1682 0xac0f849c980d6) (w 0x7c00d87769683 0x1bc0fa4ba1802a 0x7a41784ba38316 0x45c0278b9a974b)) (q (w 0x2e6e56d81f3022a 0x28825d3c0e50ef5 0xeb2510c3571056 0xdfc5bf4ba98d52) (w 0x2b61d380ad0706 0x2e725bfc3690d25 0x6042974b9d82f2 0x7cc1a08ae69757))) (q (q (w 0x11cc27280711666 0x2b4435a87570e96 0x146428a84491392 0x21c1c04ae79676) (w 0xab446f4b33875a 0x10a44b64bad8f6e 0x2cf42a7496d96d2 0x14b415686a903d2)) (q (w 0x1c241dd87a31132 0x53c5a787550b1e 0x118c038896d08e6 0x15fc2c18528829f) (w 0x1e8e32986908a9f 0x4e24b6c0f305e1 0x13643dc41218242 0x7bc4db896c8273))))) (q (q (q (q (w 0xd842d78912936f 0x2ebe3c685d2967b 0x2ec62ee81d70ab9 0x219c5d9cacd1141) (w 0x25ac1c485bd0bb2 0x1a9440788a51562 0x4540f686d6976b 0x1b5e40687e701e6)) (q (w 0xab40b58b330285 0x2e8c5cd80710f4e 0x38c5aa88670dae 0x22a426487c706aa) (w 0x229416384bd121a 0x1b5e3548879101e 0x3cc08a806f029d 0x2d543f3886709ca))) (q (q (w 0x1a1c451835501c6 0x146438e85150892 0x19c2272c8a70dae 0x53c32684b1026e) (w 0x1c74224806f00e2 0x1c1c1408b74829f 0x272456386b50eb6 0x344543850510ce)) (q (w 0x45408b80e90162 0x13943e38b3b029e 0x228c43c880d058e 0x1c7428a84490d0e) (w 0x229c36b86db0a32 0x13943e3414f913e 0x2d741518a968963 0x13963548645070a)))) (q (q (q (w 0x21e44068ae70961 0x2e8c28c871d1146 0x145426f84e510ce 0x53c453880f0dae) (w 0x16f45d9414f913e 0x12c65da869f0c86 0x7c00a801b0f1d 0x2d9c08a4505914a)) (q (w 0x137c28987e701e6 0xea418688670962 0x2cf41c086d704fe 0x229440788a70d52) (w 0x219a36bc8a906ae 0x2cf41c084e50962 0x12c6452880f0d52 0x3cc08880c9136d))) (q (q (w 0x19144508867036e 0x177c3f3869b0c86 0x1b5c25884b50a0a 0x2cf45928381087e) (w 0x22a41ab890d0cae 0x229445386a9029e 0x219a0a7c89f101e 0xd540718b5511ce)) (q (w 0x53c45584c90f8e 0x1c459d81368963 0x45c08887c7016a 0x2bf406480e30d6a) (w 0x203416382bd16aa 0xd0a05ac33310f2 0x2b9435a836d15a2 0x219a09bcba31392))))))) (q (q (q (q (q (q (w 0x2e8c3908137016a 0x16743a587490822 0x19b427186d50e3a 0x12c428a85191206) (w 0x2034163864b172a 0x53c45588a310f2 0xea205ac89f0122 0x36209bc30d0706)) (q (w 0x2e2206cc1171692 0x5ac350808b006e 0x11d404a80ab014e 0x36403380710f4e) (w 0x2e5414d813710ce 0x196c32c8505046e 0x163c2d685af0c92 0xb1c25e86850d02))) (q (q (w 0x203440788a503ca 0xd5c44f88a310f2 0x274c28a40378d56 0x22ac05a88a9006e) (w 0xde04888a7029e 0xdc048c15d0fcd 0x2d62cd866c806f 0x1a0a06cc6350d45)) (q (w 0x3cc088414f8cb6 0x1aa41c08a968687 0xa6c1c08a888963 0x14b236ac6a90546) (w 0x38c5aa46d78a3a 0x1a3456646db86aa 0x16f434748e785e6 0x274e32d867e936f)))) (q (q (q (w 0x2d32544c1b705e5 0x1452563c4c1098e 0x12f428a4ad189e2 0x2b9e00d8b9c95cb) (w 0x156a57ec4c90a29 0x138c3a44b338c6a 0x138c3a54b5d89da 0x7c5804b6789da)) (q (w 0x175c3004b0191b6 0x2e6e235851896eb 0x2ece151829b046d 0x2ed60be817905b9) (w 0x1ef259ecb3d0701 0x2d9c3474bb786aa 0x38c07280209773 0x7c00d87889777))) (q (q (w 0x19343364bbd91a6 0x2eee06e8bba977f 0x15842ad827703b9 0x2f0e23786069783) (w 0x7ba551caa305bd 0x12dc3314bc5836e 0x28940f386008cc7 0x178434d4bc78a56)) (q (w 0x16b426a89009793 0x38c1a682de9797 0x1a8431f82e2869b 0xd4c4e284b0979b) (w 0x3cc3f34bcf8752 0x14742df8bc697a3 0x5cc0ba82f0978f 0x2d665ac851697a7))))) (q (q (q (q (w 0x8325eac05307bd 0x6fc1784bd780ce 0x1c1c35d8ab717b3 0x111c2a54bdb8e16) (w 0x2d665ac8bdd8896 0xc0a277c4ef0a2d 0x16f42a64bdf8392 0x19c4324861f0d46)) (q (w 0x2f8e310867097c3 0x1f725f2c4eb0a29 0xf340d54be789d6 0x2fae0b18afc97d3) (w 0x22a5f6c5370929 0xc605480ab0062 0x2a60d780e90601 0xfaa5f7c05d0131))) (q (q (w 0x16443004bf188b6 0x2fd632289cc97e7 0x19f25fbc4df0939 0x2ecc54d4bf98b4e) (w 0x2946528834b151e 0x2e625fdc4bd1205 0x176436a4bfd8b22 0x163c2a04bff8c86)) (q (w 0x16e02c805a9803 0x2c92601c5a90c39 0x178454783a90c16 0x13c4514460b939a) (w 0x9dc2ac81de9453 0x1a9c4e6455980ca 0x29463558a50980b 0xeaa603c46f0a31)))) (q (q (q (w 0x6aa604ca990702 0x2fa229ac03d0a6a 0x299c29e4be9879e 0x303623184029817) (w 0x303e17089b50355 0x29aa608c4890929 0x148429d4c138b22 0x29c613d8a70982b)) (q (w 0x29cc2aa845f0bdd 0xe14602860b1562 0x29622aaca590c8a 0x182e0eb85e71526) (w 0x242260bc06103bd 0x127a60cc35d09b2 0x17143474c1b81f6 0x307e12683a8983b))) (q (q (w 0x412610c51d15c5 0xdfc49b4c2380ba 0x309613781de926f 0x145249bc937134d) (w 0x2b52613c4bf09c2 0xbcc1778aeb037a 0xee41db89be95ab 0xea409b8a569853)) (q (w 0x246e189891a94af 0x1462615c5210c81 0xb045ce4c2d82c6 0x4425cec2e505be) (w 0x30c60b18c2f81a6 0x18aa5cecb9d0929 0x30ce1dd83b90562 0x27f261ac5e10d3d)))))) (q (q (q (q (q (w 0xf8c2ad49fd89d6 0x30e632185e5186f 0x30ee32185d90d31 0x30f61dc83b712c9) (w 0x128261fc31d1655 0x1b5a620c3b9076e 0xed41b24c438312 0x94c0d443658776)) (q (w 0x311e1ae8684988b 0x82a624c35d0d01 0x312e15483130af2 0x1452626c4d90d05) (w 0xd6c33f4c4f82ba 0x64a628c5b50cae 0x14844af4c538de2 0x315e1e6854098ab))) (q (q (w 0x45262cc2b11631 0xdd462c4c5b813a 0x317e25d812498bb 0x1272333c6670a51) (w 0x14e2630c3b9076e 0xaac30d4c63879a 0x319e0b3899698cb 0x274a634c2a90c39)) (q (w 0x95c2dc49d38b4e 0x31b6290853c98d7 0x115e22b84590d3d 0x16fc1dd83b70a95) (w 0x31c661e887c98df 0x31ce63084eb0fc5 0x186a63ac4bd0a31 0x116430a4c7788ea)))) (q (q (q (w 0x218c614887898f3 0x31ee22b861890c7 0x18ec29e8c450a71 0x31f60e8820e988b) (w 0x195c2d386a50cf9 0x32060e8830698ff 0xee41db84eb0939 0x307e60f89129907)) (q (w 0x6a2642c6fb038d 0x6744c14c8784a2 0x23bc3f14983861e 0x32261db887910fa) (w 0x322e2b8807b041d 0x17c2646c8fb05e1 0xafc16e4c8f84e6 0x2462649c19d1923))) (q (q (w 0xa5c1084919852a 0x191c1814c95839a 0x3266321855a992f 0x326e21984a70821) (w 0x158a35fc6470d7d 0x248264ec5d90c86 0x6a264fc36d06e6 0x14e41278ca1807a)) (q (w 0x154413381c09947 0x14844464ca58a96 0xd743558684994f 0x8dc1a8814e9953) (w 0x2fd61c48bf4829f 0x3ec655c8fb05dd 0x234c00a8bbc995b 0x32be0ab8c2e977b))))) (q (q (q (q (w 0x19c243dc87b05a1 0x15ac6534cb1867a 0xb3c1218672994f 0x14c2504cb3867a) (w 0xf8265ac10105e2 0x16442954cb7888e 0x32ee07d82f09973 0xc3415e8a070605)) (q (w 0x281e323881f02de 0x1dc265ec0dd0ee1 0xe0c5ef4cbf81ca 0x2ac09d80a69983) (w 0x20542c88b14814f 0x209451d88188277 0x5dc0b985730ad2 0x2fee5fd84949987))) (q (q (w 0x172c382848307bd 0x1cf440c854d0aa2 0xf1c41287330ada 0x2c54296859b0b22) (w 0x5cc661862b102a 0x5c4004800502ea 0x192c40e880502ee 0x24be072892e8013)) (q (w 0x26d40fd83890605 0xaf440f816f05c2 0x2962662c30f0c8a 0x331406e8771039e) (w 0x2441682bd061e 0x29640308a86998f 0x1902665c2bd1993 0x125429884bd12b6)))) (q (q (q (w 0x26d419985350356 0x37424582df05c2 0x191415e8ccb0ee2 0xc346638009105a) (w 0x14d6354869a8a63 0x58c4adc6a9179d 0x1eec137857b0992 0x204436d8979140e)) (q (w 0x26d453783890606 0xaf440f816f061a 0x14c40728cc50c8a 0x2da2298c009105a) (w 0x164c232857b92fe 0x2c542968aef0a2e 0x1eec0b187d909e2 0x5dc0b880051272))) (q (q (w 0x67440a881d100a 0x2dcc0fd8a59105a 0xaf418785311052 0x20943558a5683f7) (w 0x2dcc0ca820303f6 0x20a440f816f06ae 0x15520fdc30f0a62 0xaf440f816f0d4e)) (q (w 0x155618685311052 0x17d45288b4313f5 0x20a410c881f02de 0x1a3c25e8a829273) (w 0x20942fe85f90a22 0x163c18683571272 0x7c429584e900e2 0x330c40a803715b6))))))))) (q (q (q (q (q (q (q (q (w 0x7ec3fc8555105a 0x20a40bb817102e6 0x1dc20fdc8110a62 0x73c06e8531925e) (w 0x155618782bd060e 0x24e60cd8033041d 0x83c10882db126d 0xbec49c877100ae)) (q (w 0x2ec18781fb103e 0xc0c030853085b7 0xaf42aa80bb05b6 0x28ec41242db861e) (w 0x1dc402b82110552 0x5cc05d82ff1272 0x20b418781fb02ee 0xb6c32388190c8a))) (q (q (w 0x14c60b3851685f7 0x11f43cc881109d2 0x2094154861708c6 0x15342c785bd0b7e) (w 0x15560bb8173162a 0x191441681fb033a 0xb6c3238819101a 0x280c1c1893a85b7)) (q (w 0x207c0b782db05ba 0xb6e17d830f057a 0x41217dca5d0929 0xc0c19881cf0182) (w 0xc3c15e892e8ee3 0x207c0b78a04925f 0x24de16d830f057a 0x203440c85551059)))) (q (q (q (w 0xe0c0e48c9714b2 0xc3c16d8983126e 0x125216dc1fb057a 0x20a448184bd17d2) (w 0x155619982db16ca 0xb8416f8631044a 0x24de322882d057a 0xe2c41684fd12a5)) (q (w 0x137c24f493986d2 0x75c51a49798d46 0x256c2fc882493f7 0x204426481630ce6) (w 0x256e13f881f02de 0x192c2aa84810c55 0x20a43dd895b105a 0xb841998b6506aa))) (q (q (w 0xaf4112817505be 0x1fe40bb854d15b6 0x9d40b9893705b6 0xc0c49c87d88aab) (w 0x75c2aa88189273 0x29d407482bd1272 0xc0a2aac80d126e 0xaf432381d70706)) (q (w 0xc0c0ea8cbe926f 0x29d405d82bd0706 0x308c13e49398aaa 0x2b6c2a6827f0b7a) (w 0x5dc0b982fd0176 0x1fe449b88190aaa 0xc0249bc93905b6 0x32f249bc9370706))))) (q (q (q (q (w 0x155449b81d501ca 0x24de2c7852a8aab 0x2d5a2aac30d0aa9 0x5dc0b9854d0b7a) (w 0xd340ab87ba9273 0x2d5406487d90222 0x280c18680e9057a 0xd360b78555103e)) (q (w 0x2b1a488c911093d 0x145c28a87bb1436 0x5540b5881916b2 0xda418483a70c8e) (w 0x207440281770d26 0x1c43cc8adb04fe 0x1fe40b8817303e2 0x207c501830d05b6))) (q (q (w 0x2a1c416816f0aaa 0x42c57286828613 0x1884325849f1052 0x204427483090c92) (w 0xd345018a87105a 0x7c42aa881f02de 0xb6c3fc817102e6 0x14dc606851692b7)) (q (w 0x127c57b83d70216 0xc243108b1512ca 0x2a1c416881109d2 0x207c0b78a03069a) (w 0x7c4033855503f6 0xb6c3fc817102e6 0x7ee406895b0b1e 0x1f6216dc071022d)))) (q (q (q (w 0x7ec4008bd301e6 0x5d40b98cba83f7 0x176432189cc8613 0x15563a38750869b) (w 0x1a7a4adc1950415 0x1a3a502c5bd09be 0x2002503c64b09d2 0xd1c64948018612)) (q (w 0x58408b4a358626 0x280c1c08a3c9477 0xf1a51ecc091532 0x14296852b0b36) (w 0x253a002c17702e2 0x17e4336494f870a 0x206425e8adb0a9a 0x15dc2b484950ff2))) (q (q (w 0x12040b9813b079a 0xb4c06481770c56 0x5c40fd87fd02ea 0xea413f8ada94af) (w 0x20942bc86a90ff2 0x24416838514ae 0x7ec3fe82cf0666 0x2b252ec17502e2)) (q (w 0x1c43cc816b08fa 0x2b6c0f8827f00ce 0x5c440f816f02e6 0x206424b8550815b) (w 0x14e421685210a22 0x2044336858f0b42 0x20541e68495097a 0x5cc39a8765000a)))))) (q (q (q (q (q (w 0x5dc3158481042e 0x5c40ba82d30192 0x14520b7c1fb0ffa 0x125c3cc873582ce) (w 0x148440c85511272 0x2044336858f0a72 0x5cc1e68495097a 0x128a40fc48102ee)) (q (w 0x14542238939820e 0x1c1440884e70a22 0x166c002866b0e66 0xaa440f8815162a) (w 0x207440280ad0ff2 0x3240bb862b0906 0x34c3dd82cf0666 0x1ff40b8817505a6))) (q (q (w 0x1442002ca5d03f6 0x15342a885f7092e 0xf3429c85211032 0x20442c78591102a) (w 0x5dc0b984bd0cda 0x20161e68494815b 0x1441280ad0276 0x5dc315848114ba)) (q (w 0x5c40ba82d30192 0x2092002c1fb0ffa 0x1204402881f015a 0x4ec0b78292815b) (w 0x9fc10c8217015a 0x3240f8807115b6 0x7ec3fe862b05a6 0x5c40b9817502ee)))) (q (q (q (w 0x2b600283110ff2 0x20b441283851751 0x5ac056800914ae 0x7c413f80710f32) (w 0x34c19987bb15b6 0xc4416982cf0ff2 0x1ff40b88173000a 0x16400817503f6)) (q (w 0x31da004c15d17c9 0xf9c2b040ad8bbe 0x13ac3ec413b83a6 0x1f620b7c49f1022) (w 0x14310816f01ea 0x5be21c8538800b 0xc0a0b9c0fb1919 0xccc4a042938586))) (q (q (w 0x110412b85b68f33 0x5c40ba82d28fb3 0xea23fcc1fb0ffa 0xccc4b048018666) (w 0x20662f08a8e902b 0x18aa40ec4e90a29 0x5dc0ba84830ca2 0x207e21584ce82ef)) (q (w 0x127c392837911d5 0xd140ae81070e36 0x34c18482cf0a2a 0x5d440884e90ff2) (w 0x87c10c821702e2 0x20960fd87fd000a 0x574083837912a5 0x1c943b5881f0a2e))))) (q (q (q (q (w 0x85c1a2871b0e42 0x13a4002821f0432 0x85e0fd87fd01a6 0x2e54223862112c9) (w 0xc2410b82ce8433 0x5c40ba87f902ee 0x5de41281fb0ffa 0x204210bc64713f5)) (q (w 0x30643dd417782ee 0x5dc41682d301a6 0x14414817102ea 0x3012002c1fb0ffa) (w 0x24420b8c645070a 0x3a431e84a3148e 0x13a432383010606 0x5de12685b682eb))) (q (q (w 0x20320fdc3330761 0xeec3ae4005800a 0xc261dd851e843f 0x31aa1ddc3bb0ec1) (w 0x17f45b544418882 0x1c963538c508a3f 0x32521a6c6a50699 0x15fc64d475d8ade)) (q (w 0x1e9635387a48ec3 0x2b823ddc00f1125 0x10ac05a47f98afe 0x1ff63548a3c816b) (w 0x182a406c6a91679 0x8ec5cb460b8c8e 0x157c31785629023 0x158e03c87ba8abf)))) (q (q (q (w 0x1c721c5c38b0c15 0x62448e460b8856 0x1eee0ca8b728e3b 0x209600280d11575) (w 0x1a145c3863717d9 0x38c1b184d90d02 0x20b600f8ae69053 0x8041fb861b0bc6)) (q (w 0x10f40d585b7040e 0x125416f8237007a 0x196c32c817904a6 0x1a142c686370c72) (w 0x38c1b18933170e 0x1f640a1403d89b2 0x2c458b896e8403 0xb4c167825d0632))) (q (q (w 0xac44b482f103de 0xb3a103c005036e 0xac410381ef047a 0x941694207836e) (w 0xb9c43182b1040e 0x62428e81b703e2 0x1f665668581040f 0x1d2c449c737078d)) (q (w 0x25060c782d29267 0x25be0dc806b03e1 0xa962d782a50c39 0x32324fdc7590efd) (w 0x3bc2504a3d836e 0xc6c1764a47890a 0x26ac2a64a578632 0x44a4d5c26104ba))))))) (q (q (q (q (q (q (w 0x22fc5d04a5d81f6 0x2a6632286409507 0x2aee2d783610d09 0x45c08a80b116a5) (w 0x3bc24f4ac7800a 0x1abc2708483159b 0x141e387330e0a 0x1c243b7850295b7)) (q (w 0x249c1f684948a07 0x3f415c82f08edf 0x13c427588aa95c3 0x1f9c27487f695cf) (w 0x13243394ae795ce 0x2cf6312849e962b 0x1ed25a1c5911669 0x1fc25abc7950992))) (q (q (w 0x2b9c28a4b6b89d6 0x13f41ba8952972f 0x290a5d0c0ff12a7 0x14ba4c0c5911302) (w 0x2bf44544ba98b22 0x5943dc4afd8f8e 0x57c3ca4bcf8f2e 0x287a0afcbcf02b2)) (q (w 0x287e32185650b12 0x6c00a801f0f35 0x12bc2884bcf8f62 0x99c3024bd38952) (w 0x188460e4be584b6 0x10c42ca892097db 0x3026002852d0a56 0x303632884f30d1d)))) (q (q (q (w 0x307607a84fd1221 0x13d607a84f5093d 0xf82611c3270d21 0x13e44904c518e8a) (w 0x1252635c00509e6 0x10ac28a4c778c76 0x145184c938a2e 0x21fe002887e9463)) (q (w 0x1aba557c005155d 0x1400646af800a 0x1ace00286b2801b 0x1ad235ec0050d79) (w 0x1435d46b5800a 0x1c2e002870a8d77 0x1c1a386c0050e19 0x1435c4707800a))) (q (q (w 0x1c0e00287028d73 0x2c8a111c0050445 0x1456f4b23800a 0x2486002892095bf) (w 0x2d4a5a3c005168d 0x145be4b53800a 0x2c1e0028b0696fb 0x2ca25a8c00516a1)) (q (w 0x1455b4b29800a 0x2f6e0028bda956f 0x327a56ac00515a9 0x1443d4c95800a) (w 0x21ee25a8506800b 0x326e2e285cb1195 0x71264fc18d1461 0x1da265dc6bb0dfe))))) (q (q (q (q (w 0x32f640f87698e8e 0x315644f8c551141 0x1e1a65fc6bb0e15 0x62441c4cc38d6a) (w 0x92430b4cc5913e 0x1abc3604cc784a6 0x1aec37946c180e6 0x1bec0e04ccb8326)) (q (w 0x13a434a4ccd8e0e 0x5400d87c4999f 0x1042668c8b3003e 0x5ac1d64cd38d7a) (w 0x335e313854c99ab 0xdcc4b44cd985e2 0x6241694cdb837a 0x206640c8c0499bb))) (q (q (w 0x337e10880350415 0x13324d2c17b1349 0x332a670c7050ece 0x332e16782d10056) (w 0x338e12a824d0759 0x17fa672c1a50a81 0x339e2e2868f0892 0x1d2a674c30f134d)) (q (w 0x2632675c4e709c2 0x2636180889b0392 0x3202676c3890d45 0x39424a4c818c8e) (w 0x23de32588f699df 0xac4678c0fb05dd 0x13f407a849e99e7 0x161c2c6867e99eb)))) (q (q (q (w 0x33e60d7856499ef 0x162c2c3856918c5 0x33f657388e499f7 0x33fe1b4838511b6) (w 0x33fc43888ff0fe1 0xab44694cff86d2 0x1ae43994d018f62 0x18040148b6904ce)) (q (w 0x25d40fa852f0c0e 0x164454f833d066e 0x33fc4594d038312 0xe3c4528cf711ae) (w 0x191c4984cff872e 0xe3c1cb8cf69263 0x341e2b3855c9a0b 0x6bc16e856d11e9))) (q (q (w 0x16240fa81f30302 0xabc67888709a13 0x3422678c2dd134e 0xaa45e7884300e2) (w 0x107c20c827f055a 0x33fc42d83930846 0x123c3204d09871e 0x163415e8b550c8e)) (q (w 0x189c65c4d0b8b16 0x33ec17781811506 0x108c45280fb19e2 0xda41c98419083e) (w 0x33fc42d8d0b10e2 0x33dc46b8d0911a6 0x156a65cc397071e 0x162c2c4855d00ca)))))) (q (q (q (q (q (w 0x1d2c3a083e099e3 0x342e3198aa29a13 0x343615881b705d9 0x1412687ccf711ad) (w 0x108c1b48d1194c2 0x26e2689c419083e 0xe1443889b9836e 0x23241b48d1311b6)) (q (w 0x1c46804d139972 0x210c68987f09a2b 0xe5c1c78cf711ae 0x21c40ad83429a27) (w 0x23dc46d83850fe2 0x2f3c46982e50192 0x344c15382a90406 0x33fc42d8cf711ae))) (q (q (w 0xe3c1cb839306d2 0x232420c841f0846 0x13c43f842039972 0x24542cc852a871f) (w 0x1b41078ad50302 0x234c0ad811500ce 0x6fc15382a9179e 0x216c3138843035e)) (q (w 0x316458c89b905e6 0xe143f8887101e6 0x222c2be82350462 0x107c211839306d2) (w 0x80c65c88c90832 0x1fc2101cd0511ae 0xda410188db1a22 0x235c20c841f0846)))) (q (q (q (w 0x161c63142039a0a 0x6dc0f943938b16 0x2b560ad8114922b 0x161c631c5730a71) (w 0x14fa65cc3cd0b16 0x7bc0c08cff879a 0x3416421858b0b0e 0x34462df8c1d0fe1)) (q (w 0xaf452c88db114a 0x6dc438822b0352 0x11c2689c1af1086 0x28741804b4b9696) (w 0x210c0db88711a26 0x161c1e6853f035e 0x2902689c8d30b16 0x341268bc5bf071e))) (q (q (w 0x32e4101827f1a26 0x33fa682c3a3117e 0x21c2689c58b0b0e 0x1a6c3228bc5978a) (w 0x2ee268cc5890b1a 0x33c31184690d6a 0xb5416786050372 0x6a40118cd103de)) (q (w 0xd5c19987d110b6 0x10641158cf706ba 0x222c2be8423083e 0x2ee62df81811086) (w 0x2ee446b8d1719a1 0x344c0c08d1911b6 0x108c20f841904fe 0x22fc65c88d30406))))) (q (q (q (q (w 0x24825dccd051086 0x6dc4c94cb98b32 0x5ca689c0fb1a0b 0x22944388d17836e) (w 0x1a6c34f864509be 0x16342c482031086 0x62416e885a9a33 0x21c40db81ef0302)) (q (w 0x1a8a68dc6330c8a 0x107c68d8d1d8a0e 0x210c1d0827f0846 0x2ee42c685890406) (w 0x2d4a68ccd190746 0x108c2824d1b819a 0xc1268fc419083e 0x7ca690c303182e))) (q (q (w 0x34960db8d2380e2 0x2cd40fa85911a29 0x34564218bb904fe 0x240c3e884c91165) (w 0x60416e833306aa 0x2e0460b83029a4f 0x2dcc46b4c17857a 0x349e15e81811a4e)) (q (w 0x2dcc685cd0b0355 0x349c68a88d71442 0x80c118822b182e 0x346446d85230a86) (w 0x1a341794d279772 0x345c07d88e69a53 0x210c6938871036e 0x2ee468f8d1911b6)))) (q (q (q (w 0xb4c2428b5291cf 0x1fc427e88fb093e 0x6bc0dc830101d2 0x310c59a843103de) (w 0x346446d820304fe 0x210c5dc81891a3e 0x6245e288e710b6 0x2ee413f88e710b6)) (q (w 0x345468748e79086 0xe6c1d188430312 0x34025e2cbb911ce 0x21c469281b71472) (w 0x239c5e2885b061a 0x210c5dc8d1911b6 0xdac67948e784fe 0x2ee623788b29473))) (q (q (w 0x1f425e2c5910c0e 0xac4680c2d101a6 0x19fc438833306ba 0x235c3538c050c8a) (w 0x16342c48587178a 0x107c1538bcf04fe 0xaa446984190846 0x33425e2c20311ce)) (q (w 0xa9c5e7827f1786 0x164420c8423083e 0x343e47382a911a6 0x235c51086a719ed) (w 0x2f1442d8d0f0462 0xe4e2bb8392978b 0xcdc4ab4cf7917e 0x21c43228d1c9a1f)))))))) (q (q (q (q (q (q (q (w 0x2f1467b88e69a2b 0x9fc5dc8604978b 0x108c20f82a7179e 0xaa446985bf0832) (w 0x239e5e288db11ce 0x290a5dccba10fe1 0x4525e2c64b0666 0x190c34d4bcf82aa)) (q (w 0x216c4ba8a8299ef 0x128c0748b8119f6 0x6bc0e883d71086 0x9fc323855d0ab6) (w 0x13a4211841f0832 0x16341018cf711b6 0x23242c4858b114a 0xf5c2af4d1991ce))) (q (q (w 0x21c435887f09a3f 0x157c2ad81af0c8e 0x128c27488b28d63 0x34644594d2581f6) (w 0xf5c4528d2510e2 0x16241018cf711b6 0x1ac447388c90b1a 0x232467b88db0b16)) (q (w 0x16342c4820311ce 0x346601b885a8d63 0x2292628c6bd18a1 0x232467b88db1772) (w 0x16342c4820311ce 0x2f1446b4d2790e2 0x216c5b9830d134e 0x2f160f789750302)))) (q (q (q (w 0x19fc42d8d0311ad 0x6bc0ba839b061a 0x161c2be827f178a 0x239c4648cf711b6) (w 0x5d62c685890406 0x80e18583d71385 0x2a0a4e1c6470aca 0x15a442188d302ea)) (q (w 0x107c20c85710ada 0x5d647388c90846 0x14125e2c97510b5 0x108c20f841902ea) (w 0x5d669386b11166 0x16241f9c3f30ac9 0x239c46486470b16 0x349e4d3885a8d63))) (q (q (w 0x6042b48a8312ea 0x6bc0fe884303de 0xe8c1d0827f0d62 0x108c0ba88e71192) (w 0x1fc20fec419083e 0xf9c2b281af12da 0xabc05e80e50e62 0x216c17282dd0c66)) (q (w 0x162c2c481810312 0x107c20c84231506 0xb7431985648d63 0x39439881ab07ce) (w 0x162c2c4822b01ba 0xb7c31983f28e63 0x15a42c585890e62 0x235c62687d087e7))))) (q (q (q (q (w 0x216c38e8d0301a6 0x15f42c6827f07e6 0x15a454188430b0e 0x6bc20f84190846) (w 0x9fc2b486b103de 0x232446983a30742 0x210c0fe887111ce 0x23242b881750c22)) (q (w 0x349446d41fd91ce 0x191c32183d710e2 0x7f4452855d0abe 0x239c46485890b16) (w 0x6ac16e8bc487e7 0x108c115827f1506 0xe8c1d08419083e 0x3c31981af02ea))) (q (q (w 0x239c464864703ba 0x33ec42183f30462 0x349a308c8e71192 0x2a0c0f781810312) (w 0x184467881dd19f6 0x9fc42183f3035e 0x5d41d183a10462 0x108c47388c903fa)) (q (w 0x21c20bac419083e 0x6bc0e883d713b2 0x162c452855d0ab6 0x2ee446d43a18b12) (w 0xe8432388710c86 0x23240fe88a502ea 0x33ec45f417591ce 0xe86242862a83fb)))) (q (q (q (w 0x127a1f9c68b0c55 0x190c602441981fa 0x162c2c489308c23 0x3ec57d89be8d63) (w 0x1fc615e83028e63 0x239e12082450a55 0x24c615982b5155d 0x28ca57dc5cd0e0d)) (q (w 0x1c1a519c3db0202 0x2e143aa4bb98de2 0x18cc16e4b8588e2 0x33c6386878c978b) (w 0x170c4904cfb8baa 0x34960c48b349a07 0x2482693c64b0cdd 0xbc56d4d2b84c6))) (q (q (w 0x34b635d86fe95b7 0x28c2697cabd0c0d 0x13243e84d31897e 0x34d61c785169a67) (w 0x34de2ca85931241 0x1624354856d0c29 0x340269cc1750b0e 0x2702680c33306ba)) (q (w 0x27062c4858d0c8a 0x161c2c485790c29 0x346269dc6a902ea 0x7c408a818901f6) (w 0x22fc3d8807102ce 0x185430c857308fa 0x6dc2c3858902ea 0x27044388d3b1086)))))) (q (q (q (q (q (w 0x22cc69c88c90d52 0x3540668bda9a33 0x18641fe86149a73 0x234c0ba85870b12) (w 0x34f60c0853e9a77 0x6a269fcab70e0d 0x12fc2884d418076 0x222c2be8b670e96)) (q (w 0x1ec40b38d349a87 0x5d430b846308fa 0x305a69ac5870b12 0x34d446d4d45861a) (w 0x34d646988b31a32 0x240a3afc6bd0ebd 0x34ce19983551a66 0xb3a6a3c0cd19a5))) (q (q (w 0x172c3474d498566 0x3541e345cb89da 0x2a945a34d4b85a6 0x1bc4e88ba302ce) (w 0x352c15982b50d6a 0x236c445857d0e6e 0x2d1e0c488d31a32 0x1d2c23984bf0e69)) (q (w 0x2d1c3ab8d4316ce 0x2cd44b7859b0b3a 0x222c2be81891886 0x346446d864b0b96) (w 0x342c5e2473591a6 0x21c41b4830d182e 0xdc2748d1711ca 0x232439a885b1a66)))) (q (q (q (w 0x15e42b688bf1086 0x22cc46b8d350ae6 0x346446d8d3b0d56 0x1cd646982310456) (w 0x234e0dc83db1501 0x2d1e51281e71669 0x232439a859103f9 0x2e8e13181f283fb)) (q (w 0x2f1638381b50d69 0x58c3e8835d1899 0x1c32685c5870b1a 0x2af416a8a090306) (w 0x2bbc06986230566 0xd7442d87d11a02 0x12f434183331442 0x8c42c685150a2e))) (q (q (w 0x1cd444585870afa 0x22cc1c788d71a16 0x286c0fe42319086 0x7f61c7864b0e6a) (w 0x252c1d6816b0f61 0xda418c89210482 0x222c2be88e51412 0x1a1c33286ad02ea)) (q (w 0x131425f8ce70bea 0x13243e8866f0666 0x192c39a81fd0cda 0x210c4598231071e) (w 0x1934253866c83fb 0x145c25f8abc8463 0x287c464438f8a2a 0x32341eb81af036e))))) (q (q (q (q (w 0x208c11580fb0946 0x163468a858b046a 0x236c211841f0b12 0x22941b4884303fa) (w 0x3bc07c86bc8b0f 0x19141c28d1c8f63 0x16242c68cad10e2 0x7f446d8423083e)) (q (w 0x22920fec8a50b0e 0x7f645981fd16d6 0x161e32783370cdd 0x157a358c5710d61) (w 0x162450d88c90ae2 0x18840d781fd0e6a 0x1ac635881fc9087 0x1cd43588d111191))) (q (q (w 0x14c56d4d01914a 0x147451285290a96 0x2b6e445857d166a 0x340446d86451809) (w 0x344646b83690b12 0x120c232802516f9 0x145c6498111022a 0x128c24f80530a2a)) (q (w 0x222c2be8c8d1a16 0x3ec46b88b30e6a 0x344443888a51a17 0x236c35389c09a23) (w 0x21c435888c91292 0x344446b88a51a16 0x107c28348d78e6a 0x19141b486a30846)))) (q (q (q (w 0x34042c4858d11b6 0xb440838978883f 0x19bc42d86230c42 0x2c9c3e883330db6) (w 0x16242c6815502c6 0x22cc39a85f502ea 0xc4432288d70cca 0x15ea0bac38503fa)) (q (w 0x145c6498b59097e 0x2b8c01781750a2a 0x22fc2c8851d166a 0x229435888c90726) (w 0x236c0fe888b0afa 0x1cd4459841f11ca 0x131456d417591ae 0xf6445f85910cda))) (q (q (w 0x287c46483930a92 0xf5c310884311b6 0x3234251849f035e 0x8d4411822b01f6) (w 0x22cc46b81fd0b16 0x22940ba88710e6a 0x10ac21985fe82eb 0x12402389d683fb)) (q (w 0x5d211ac0fb0457 0x1c0c37c417596d6 0x19b421585fe8727 0xe4c0e2441f8b2e) (w 0x2af42cb85fe8727 0x22940ba88b28847 0xfd41f7854082eb 0xfd60d782f287df))))))) (q (q (q (q (q (q (w 0x286c2bdc61f0a99 0x13145cd457d8b7e 0x162e27084108b13 0x15322c6c1bf1465) (w 0x181a358c26304d6 0x6b41064735848a 0x1ac07c81128fa3 0x210e02981f29047)) (q (w 0x181242dc3e10092 0x442438c4530892 0x904385488b81ea 0x1af41ed84a0914b) (w 0x165c30348b38f62 0x2326255862a917f 0x127446bc44f1481 0x32dc24e48db89f2))) (q (q (w 0x287e3238b809383 0x7c40fa825b038d 0x2b6e02981f09467 0x1a3a5b5c72706f9) (w 0x19ba5cdc6830c92 0x88c38f4d018c9e 0x9ac1bc4d0b868a 0x321664287069a23)) (q (w 0x29e62be8a791291 0x34564708a8710e9 0x158253bc17514ed 0x262c1d54d1983b6) (w 0x5ec11b4d1d8d02 0xc14183837f0706 0x163c5d54d3382ea 0x2d025c3c685170e)))) (q (q (q (w 0xac0fa4b41804a 0x160c3154bab804a 0x15b464e4d358b0a 0x153e2a788bc9a77) (w 0x350e223844f0bfd 0x2c42140c2810e0d 0x19442084b118ca6 0x35362ee85649a97)) (q (w 0x624158818311e5 0x194c18c869291e7 0x354622385169a9f 0xa0c0f982670c05) (w 0x17642908c988c07 0x19141854c998ace 0x35561ae87c29aa7 0x355e32283851399))) (q (q (w 0x356614482830e0d 0x354a6adc4330b49 0xa1c1404d53870a 0x169c2b985408503) (w 0x352619b8d48850f 0x14fa6aec35d0fad 0x243445b4d5f8cf6 0x21626b0c8b910a6)) (q (w 0x188c3364b8f971e 0x25ac19289229ac7 0x5e4127862f152e 0x169c2b982870a72) (w 0x248e0ba865714be 0x7c256dc04915b5 0x2b6c250804f008a 0x321e01c8c8695b7))))) (q (q (q (q (w 0x359632283851609 0x359e0be817b0605 0xb526b4c6a71171 0x154a6b5c1830676) (w 0x17646834d6d8366 0x1a72683c6430a42 0x214a34ec645070a 0x35be45b886916e6)) (q (w 0x218442586570d39 0x35ce31a85389ae3 0x35c26bac62f0a71 0x14e26b8c8610d4e) (w 0x3f45744d778ace 0x2ba62da81a881fb 0x34f26bcc1b707c1 0x14846bb4d3d8b1e))) (q (q (w 0xe060ba83809aef 0x24a11bc175046d 0x5d43d2409382ea 0xcae0ba832a8f4b) (w 0xd424cec1751339 0x5d44b8435182ea 0x280e0ba8a0292e3 0x28fa511c1751445)) (q (w 0x5d41c44a3f82ea 0x2a3e0ba8a8e8713 0x29f21a7c175069d 0x5d444d4a7d82ea) (w 0x560ba80149137 0x2862508c1751421 0x5d449a4a1982ea 0x2ad60ba8ab4926b)))) (q (q (q (w 0x7a00dc1750035 0x5d436a401f82ea 0x12c60ba84b08dab 0x1ff25d9c1751765) (w 0x5d440647fd82ea 0x2ffe0ba8bfe901b 0x2fd2528c17514a1 0x5d448c4bf582ea)) (q (w 0x53e0ba814e9233 0x33b2416c1751059 0x5d44d24ced82ea 0x20660ba8818934b) (w 0x18aa0bac1751319 0x2cc446a42e985d2 0x175c1418606931b 0x193c5954d7b8bfe))) (q (q (w 0x1f241aa8b549657 0x9fc1d34d7d90d2 0x360600a88069aff 0x28b65538a2d0ce5) (w 0x360e13382631529 0x1e42590c6b91641 0x1dea6c2c015003e 0x6c3c94d87803e)) (q (w 0x22d26c4c015003e 0x16445164d8b8d52 0xec41a98380945b 0xe041d54d8d875e) (w 0x363414a829d1406 0x6742ba8c0a9b1b 0x363e3278b209817 0x36026c8c1c91405)))))) (q (q (q (q (q (w 0x14ea6c0c01f0036 0x364e2ba81990b56 0x15d40cc85ab0a81 0x19141c28a969b2b) (w 0x1e9415f8918952f 0xd5c5da82e505be 0x365e40689288f4b 0x366600a801f0ee9)) (q (w 0xd5c5da86a71b2d 0x4c00c87e49b2f 0xdfc48c4d9b803a 0x2a6a6cec3b10756) (w 0x36741a58a8f1232 0x8dc16187709537 0x32920bac64502ea 0x188c1674771962e))) (q (q (w 0x31b62b58c6c9b3f 0x361e00a801b1b0d 0x248a6d0cd9f0ce1 0x2242db49238d4a) (w 0x2260a18683010e 0x18026d1c5bd0d3d 0x15e41084da58cd6 0x67463642ab8556)) (q (w 0x2f7e1c48bde9b4f 0x36a60bd89b1060d 0x32ba6d5c0690229 0x55c0884dad81ea) (w 0x20ca6d8c0f51b5f 0x33a26d9c8471aca 0xa740ba4db5833a 0x5d61c283a9052a)))) (q (q (q (w 0xfac22d845d0d31 0x273422f85068d33 0x178430c4db79562 0x7c00d80209b73) (w 0x260c4564dbb802a 0x3a4543498390a6 0x5ec4a388029b7b 0x3d43dc494782fa)) (q (w 0x370621c84029b7f 0x36626e1ca8f0751 0x6c6c24d998036 0x37161bf82369b0b) (w 0x7126e3c5c30c09 0x74464b4dc984c6 0x21a45b288b69b97 0x5e45b9882a9b9b))) (q (q (w 0xd5c527892a9b9f 0x15dc48c8212949f 0x37126e8c19d146a 0x171c3484dc58706) (w 0x260e4c188689ba7 0x18026eac243059d 0x169c6b94dd78b8e 0x2c326b9cbf90aea)) (q (w 0x6b41054b0d84c6 0x11d42f94cdf99be 0x35fe1b48d7e9bb3 0x231a6edcbb30759) (w 0x16040d781d10a9a 0xa545114ddd8b06 0x34d26cecd9d147e 0x28bc2ae4ddf8562))))) (q (q (q (q (w 0x378e57388b89bc3 0x37962a08441007d 0x34ca568c15915a1 0x2c826f3c2bd136a) (w 0x280a590c26b048a 0x6541c44de99982 0xc0c1b48a609bd7 0x37be6e2893a9bdb)) (q (w 0xaaa6f4c2bd1bd1 0x17742ae42ab80fa 0xa5c0e582109be3 0x37d607d81109be7) (w 0xe9a6fbc5e30c31 0x26bc4ff4df982d6 0x37ee35a8cea935f 0x18026fecaa51bad))) (q (q (w 0x65411b4dff8476 0x380616f82e5057e 0x1532701c3d90945 0x32e2702c5c3037a) (w 0xd743e04cb98b2e 0x382613386909c0f 0x382e303844b0c01 0x16da706c0471975)) (q (w 0x3d43f94e0f882a 0x16a41e585409c23 0xd642f0899c9c27 0xb2c29643599446) (w 0x26761eb849c8597 0x380a70ac5bd0abd 0x1ec42084e0389f2 0x3866317853c9c2f)))) (q (q (q (w 0x78a70dc0470aa1 0x15ac63e4e1d84de 0x2ae61998ab898fb 0xbc470fc2631651) (w 0x301a711ccf31c43 0xe5c1494c0782ce 0x5743fb43979232 0x27064e085109c4b)) (q (w 0x100a713c47b0c39 0x82a714c06707ae 0x2ca2715c17902f6 0xf646694e2d8482) (w 0x6fc65f4e2f87b6 0x38561eb8e149c63 0x1ec25dccbb90325 0x9046854e3380da))) (q (q (w 0xea271bc3191c6b 0xaa42d78e399b8a 0x195c0ba4e3b8622 0xf6c50b41758622) (w 0x61c4794e3d81f2 0x38fe138893491e7 0x3906342858f109d 0x390e24f80e914f1)) (q (w 0x1a6a722c7250701 0x1ef454783810bce 0x195c1ad835d0f9a 0x1a6c22f8ab09c8f) (w 0x1ad46ac4e498cae 0x39360b3899e9c97 0xa8432d8af91269 0xa861d68ab50532)))))))))) (q (q (q (q (q (w 0x356257cc16705b5 0x393e51981f50df6 0x20da728cd6b10fd 0x100a3ccc2d50f32) (w 0x11945be447788ee 0x39562ed855e9ca7 0x186a72bc5af0701 0x2ba429e4e598bb6)) (q (w 0x395c30a4ae98a72 0x395e5ff85d9069a 0x396e1e881a70a79 0xf2c41684750c39) (w 0x14ec29c86591766 0x24fc48c82109cbb 0x274c31a8e5c927f 0x184272ec5a714be))) (q (q (w 0x12d46db46118bce 0x190c72289091562 0x397e2f3855c9563 0x31b2730c0c916c9) (w 0x17ba636c3d1033e 0x37842b0427384e6 0x395e2b68e569bc3 0x7443dd8dc5192d)) (q (w 0x1842731c313057a 0x1846547835b0702 0x305a72ec5731cb9 0xaf4322838514e6) (w 0x1eec6e24c17861a 0x22d472e88ac9ccb 0x39a607d89ce9ccf 0x337a597c155165d)))) (q (q (q (w 0x2eca66fc3110392 0xf8c72a4e6b93a6 0x8dc4d28e5e9cab 0xf2c4c249a58c86) (w 0x396623a8e58930b 0x397e2ec85db1601 0x1a14736c5af046d 0x1a0431a865b1762)) (q (w 0x176e2ed8c369cdf 0x30de13b826f0c29 0x8da70ac1af1c29 0x39c631a865b1762) (w 0x273260ac5671829 0x11943fc4e738bde 0x39de47982ce9ceb 0x71a73cc06b0229))) (q (q (w 0x39247394d2d9a5a 0x39ee2f382169ce7 0xb3a681c5c11a05 0x15cc7094e7d8306) (w 0x39562b68e549c27 0x1e9273fc42f16a5 0xc4c6cb47a58626 0x2ec63238bb09b2f)) (q (w 0x2d422edc56d0bb5 0x120c27a4b51847e 0x33b63228cec89eb 0x36a2628c3b718a1) (w 0xc4c6f44da982fa 0x37461898dd09bd3 0x253a6c6c3131b19 0xc446ce494f8d52))))) (q (q (q (q (w 0x2a6e1888a9a9b3b 0x3802723c6a71c8d 0xedc6844e01976a 0xe5e1d183969a13) (w 0x34da65cc57f1971 0xedc7174d378afe 0x38ee3558e3a9c5f 0x26aa681c5811a05)) (q (w 0x1a9c0ba49ab837a 0xd66354835882eb 0x16da604cb5b1811 0x10f41fd83f91be6) (w 0x6ac5da82bf046e 0x14dc5ce800f04a6 0x18e4341863f092a 0x38c17284d905be))) (q (q (w 0x20a401e453786c6 0x20a6188894e807b 0x39b21acc35d06b1 0x253e34086850cb6) (w 0x178c30d435186a2 0x19646c24b9d88ea 0x100a26dc68109b6 0xda46864df387ca)) (q (w 0x19fc0bb83b09cdb 0x18b431c830a82ef 0x17142df8c509d03 0x3a1612286009d07) (w 0x2292743c1b51a11 0x6544d348a58d76 0x33c42eb4e89869e 0x3a2e0c382d299e3)))) (q (q (q (w 0x2b0a746c0590805 0x19c201436386c6 0x33ac28a4ac3822a 0x26742b04e8f8d6a) (w 0x18bc31e8304933b 0x14846518c149d23 0xc2c1b48694982b 0x15842af863d0b7a)) (q (w 0x259424f83d701d2 0x8da651c4e90c8e 0x29a257fc34f15fe 0x5ec0bf882f0bb2) (w 0x7c00a83c294d3 0x18d43404e938036 0x18f416189a49d2b 0x3a5e0e88389192e))) (w 0x342274cccb70a2d 0x111c5a64e9b889e 0x3a76649851715de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,53332488675359),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,515044718053547161499015979150),(27,1026920227353051177),(30,140754468380829),(45,9076843046387410083975),(68,42041906563379013144303608042341171345),(72,6510264353),(73,4422080338314117699579800034803847),(83,62870636581021727692275848),(84,855785096551391255),(86,9445881516150992003248),(90,563017030409265229),(99,7748447747163028619411),(108,9408947493957323702462),(126,47832917008403),(144,46857153055949163572167315174467977228),(149,508963389318750249),(155,9445579743086698168495),(156,139103052218396),(157,9076843046387410346119),(159,66498963579883003948712076),(165,1807992606000289103894),(167,76473265944715673285705885),(175,85771571437601),(183,8560320698774741164228),(184,140204713033911),(185,51682885427238),(186,9408978991663971377314),(187,5192923331761425220952177134469280),(200,10773132750418941878276),(201,10773348923201055662084),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(224,10846928735012546469894),(225,10847144912193109426215),(226,10847144907794660253702),(227,10847144912193109417990),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(253,1153022671489073213),(254,62129789706317),(256,594282856124500891624589729940),(257,609126650398519927660924878935),(259,3911173669917072728105),(267,8781695141208258961583),(268,4685909891720273322016),(271,224307217989731),(273,1806001728584532012),(277,391843405627465735),(280,68726725271643),(281,8412562077158187901096),(282,47832446869511),(283,102266259734690),(306,30239925592079),(313,1080995317645164721),(320,14610298719827592028177),(323,1139543212245418148),(329,9076653871010986516646),(336,5192923328738667778912251490336913),(338,77380587593332631719485585),(341,1085468676608802961),(357,3726683693039764267029),(365,22542136016913),(372,4501446951832817950759),(381,8117513229724589768740),(384,855785096552431766),(388,213861857525859),(403,67624126308374),(405,571996610207115187458072174742),(406,1108009767241474203),(407,563017031214342189),(417,30238717501460),(422,1148557009375518910),(423,1139514621721690274),(424,77380587593326032367927453),(428,631422266376491896438263136413),(431,1130506872711053460),(433,42041703709569996394174902972007481489),(434,55529833930793),(435,1135011022027219100),(448,140200551743650),(452,1148522920622260386),(453,9445881510650212442287),(455,1010196855158174857030877593632),(457,262474118076930293647676858374),(459,77682560532580239504883874),(464,549493036447842323),(473,80273342496835),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,178125984538628),(494,1468229559387799623),(495,1468220762757849094),(496,1468229558850871302),(501,126457663250566),(503,1062975419496824969),(505,4685914399718014181426),(506,91813382119446),(520,15053020595190753755202),(522,923326993851793540),(524,423386199232012307),(525,932334193106534532),(527,563017031214809165),(528,986377388634980484),(529,8275532637455916043283586448203842),(530,119860593524899),(544,138554573168781),(554,633898146676441616215547707565),(555,1153061706366836926),(571,8560221604188903317640),(579,1751949738842415122),(600,9408947495606255190178),(621,5192923329040604157968324811268150),(626,9408924967160140701858),(631,436893149621911583),(634,6107619359),(641,2555846082366163931527589801771038),(642,119860593524822),(655,1639378441399312433),(664,53332622835729),(666,9408965512754819350718),(667,139100570427549),(679,15301697604),(682,262470492332655769768214151186),(684,131404995559591),(687,1071984270166769830),(689,8523422683936004055175),(701,67627347927078),(702,572019281996005414),(707,68726724976693),(708,563003284902903825),(709,1010191112170186332089059213378),(710,56630687752199),(720,13429734148748914294828),(721,13429788193594314162220),(722,13429788191944442740780),(731,1080994217999302828),(732,1135039063399170220),(733,1135037413527748780),(741,572024229798355023),(745,13503521126143398363182),(746,13503584177088541343790),(747,13503584176538181550126),(749,1108018014988288207),(758,1144046262788341934),(759,1080995317645164718),(760,1144046262788145326),(761,1144045712428351662),(769,4169450593401734242312),(773,68726255394893),(776,1148557008704086178),(817,1144052860663341242),(819,4612240016713468903485),(844,77380661420849021262028934),(846,1153061709118423223),(847,1153061708313116862),(848,125355601207437),(855,1751936540138848260),(856,56631426015279),(857,1769950938648330244),(858,1787965337157812228),(859,1153024871049322663),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,9224412492627606724791),(864,19948751844240868136501252),(866,3252489),(867,3318025),(868,3350793),(870,3219725),(872,3186959),(874,9408947495607328972962),(875,56631627382820),(876,3186967),(877,12282405021),(878,3350807),(879,3219739),(882,3318043),(883,3350811),(887,3219749),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(894,3285287),(896,3350823),(897,1769972931565568044),(898,14352044320389790793794),(899,1783483730447679532),(900,14499618272979467206722),(901,1819512527466643500),(902,1842030525603495980),(906,3285297),(908,3350833),(910,454893802491289620),(913,3350845),(914,140204712960173),(919,3350847),(920,47833453936695),(922,508950742452011053),(923,3252549),(924,3318085),(926,3187015),(928,3252551),(929,3318087),(931,14794766178158820032578),(932,14942340130748496445506),(933,14610298737421724516418),(934,1824007332880343058),(935,1787978535861379090),(936,1801489334743490578),(940,3318097),(942,8892371076208741654664),(943,27204004155144888637243396),(944,15053034108739421585474),(945,3187055),(946,3219821),(948,12876304794493026664514),(949,3318109),(951,8117513257767505510534),(952,88859848212345678522023959),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(957,1134987379439861884),(958,3285357),(961,1143994578694602878),(964,1080944183911415920),(967,80273342496854),(968,819735405523927094),(969,1035908187637710950),(972,633901772789227611178028793876),(973,657604719426961424),(977,69826370846779),(978,1148557005348479124),(984,1842020080779714564),(989,1139511323186798761),(994,80273342496864),(1000,4706083583113257583045430704406660),(1004,463926290647785513),(1010,80273342496798),(1016,9076653869361651949734),(1020,307042076661112988414421516332),(1022,9408924946269285400736),(1024,1153025970560958525),(1026,125908847050900),(1027,810728206269186100),(1029,54429382639636),(1030,9408979020801566482594),(1032,68726255132717),(1034,103913848479780),(1036,77078356160951919157158050),(1038,572010485164728352),(1039,12839492372788973019164),(1041,47831507435527),(1042,1823994134915096582),(1044,1148550408412930208),(1046,981897982156251301),(1051,486444288650321940),(1057,319781964573900807),(1063,486444289657053225),(1069,12027736546106338050089),(1073,1491011),(1074,454900949786730537),(1080,62128782958640),(1085,14967087310),(1087,2150098844208105591415721020260358),(1089,486444289120182308),(1091,8560329705973257527462),(1093,47830903545876),(1094,8560329705973257527465),(1095,77380587633869427754893516),(1097,218258158952452),(1099,572004985123282975),(1101,77075810226508334890238102),(1106,2150098844510521513756265575137284),(1113,123616465476733269268643844),(1119,563012081197621296),(1124,441403896880578610),(1129,463926292795170823),(1131,572025878461669447),(1133,572025877991931983),(1137,463924093772251215),(1138,69827377741886),(1139,55531914371117),(1140,6383316631413488566420),(1141,69825297276990),(1142,8523332619641111781512),(1143,53332152991775),(1144,463909248217432086),(1145,21103644531929143198848045331077283846),(1146,1071984270166614182),(1147,572025879736934462),(1148,572008833883758614),(1149,51682885394454),(1150,34088551882774),(1151,391847256133115935),(1152,1153061709319864540),(1153,69827377725500),(1154,8744567407048492089396),(1155,60480052568134),(1156,140204712886460),(1157,12950091770787864870978),(1158,140204712886453),(1159,77375901593350775278845982),(1160,572017632124526614),(1161,1153061709319864508),(1162,463901001410486280),(1163,1112492474403037332),(1164,102266461036706),(1165,9445818436615727816864),(1166,30240126828564),(1167,9445872508951536042172),(1168,262470492037476332793191841836),(1169,9408979020804116955332),(1170,103366442524819),(1171,896315842521899142),(1172,9445818437715709329577),(1173,1153060609606779061),(1174,8855473082259450224692),(1175,100617462030469),(1176,2150190453584401461496005454520324),(1177,32039854985043497856811012),(1178,77380587498732848208527522),(1179,130298906689572),(1180,423386198426525717),(1181,7010591510958125162646),(1182,8449599681043237249172),(1183,8560127020898335375496),(1184,454892702778163205),(1185,9335137972173671833760),(1186,69825498669118),(1187,1148519070989205558),(1188,572019281996005438),(1189,62125158727697),(1190,1144045712428294318),(1191,77380587593326033307549858),(1192,77380587593332631719485609),(1193,572004985123102742),(1194,1085468676608802952),(1195,32989040254996),(1196,121504424476732),(1197,70124486754715918436475046),(1198,454896551270432809),(1199,127558718603428),(1200,81917643235364),(1201,68725651243059),(1202,572010484829143110),(1203,2271904730338006202848682145497134),(1204,34088551882790),(1205,9445881522749001547998),(1206,30239925518367),(1207,56627600588807),(1208,76171182117838041390874820),(1209,130300517498940),(1210,454892702644117542),(1211,115461875015701),(1212,631424986976139899957829845014),(1213,563012082606932016),(1214,32989040255012),(1215,11990861078954968186946),(1216,563012082606768164),(1217,6235666084640703561780),(1218,1139538264443338957),(1219,572010484358971423),(1220,4686022496006487916625),(1221,138001528119390),(1222,16912310364),(1223,1148555905367113890),(1224,572010484829044791),(1225,30240126844950),(1226,563017031214399533),(1227,508960090515308561),(1228,114905475416096),(1229,1153024870445277344),(1230,609136625549358410577874706514),(1231,22542136033297),(1232,10133700628),(1233,563017029805252677),(1234,631419546256495266526410383522),(1235,846777897297813668),(1236,7010609525905987731601),(1237,56628540219439),(1238,9408965512754617892927),(1239,4612194984565687418948),(1240,1335447),(1241,9194176532),(1242,828761849185280148),(1243,131400163344478),(1244,463904850170945567),(1245,69825297104947),(1246,53332622934045),(1247,47834259308599),(1248,807167736801559851526183862278),(1249,4827785482278566801817606686490711),(1250,122602056810528),(1251,79170608898057),(1252,30239321489415),(1253,9999482902),(1254,9445881522749001547966),(1255,100061397041175),(1256,29139205685253),(1257,9445872508951535780027),(1258,8523620447),(1259,391851654179504150),(1260,47833453879334),(1261,1044961022799282309),(1262,454892702174330888),(1263,819708464871432246),(1264,563000534983155732),(1265,98410317651988),(1266,1134975282328625239),(1267,68723033915421),(1268,572010485164728400),(1269,572010484829044787),(1270,120960373522453),(1271,8117513256110117003314),(1272,1144006670839177256),(1273,1126035161940942995),(1274,810701265079681076),(1275,98962556485665),(1276,810701265616691252),(1277,2990417),(1278,436899747228540957),(1279,563017031214735452),(1280,423386198426705951),(1281,103915996954786),(1282,1153061705090981983),(1283,572025879535558743),(1284,572024230469419055),(1285,1044961022799618212),(1286,6443163671),(1287,59380406312996),(1288,77378189259870929595662481),(1289,9445818464106941358256),(1290,60480052420678),(1291,495452589698629654),(1292,77380661141591754940874897),(1293,572024230469492830),(1294,1237125),(1295,1040435979809628310),(1296,103915996954748),(1297,103915527094429),(1298,60480052568102),(1299,4501496501875354517541),(1300,572025878662602781),(1301,9076694401758298259591),(1302,55617266090229096805867612),(1303,1144046262788087982),(1304,314470321470415540720478142508),(1305,88859811120683203371794438),(1306,125906632220841),(1307,495452588557656105),(1308,391845606865674271),(1309,15944260919304),(1310,3800452665381587591190),(1311,77378041681410892001181853),(1312,69827377872990),(1313,563017031214735420),(1314,9076870067985174544455),(1315,5839044627),(1316,1144052852139483223),(1317,139654889177183),(1318,9076626847213796245527),(1319,9445872497403643732116),(1320,9335137969974581412000),(1321,9076843046387409543207),(1322,8523251547150365376687),(1323,33539064520742),(1324,1148519072331612326),(1325,6936804533563976507539),(1326,47832446959624),(1327,9445872513900143747260),(1328,572025877991768095),(1329,572025879736934494),(1330,1022420481855627428),(1331,1022418282630906004),(1332,1085495069048594558),(1333,69827377856604),(1334,9372026932528314458153),(1335,8449437547608159715461),(1336,9076874545743393079471),(1337,77380661434325732129390767),(1338,9076626847213997645974),(1339,626473526762809314453939830934),(1340,55617339886213690410459230),(1341,572019282331623472),(1342,77075810226509984157679766),(1343,66497856797758229383905413),(1344,56631627399206),(1345,1026940575633997924),(1346,626464157735029014700822872144),(1347,140200014946454),(1348,463904850170945558),(1349,74355948497810652570771591),(1350,1085495068914893005),(1351,139100905914530),(1352,810717758291107892),(1353,9445881518900173586611),(1354,69827377872958),(1355,77380661380303427321823394),(1356,9408965501757622247602),(1357,9445872477061671829664),(1358,120960373129285),(1359,4612194980714644938793),(1360,7047444454062500708488),(1361,846777897163571333),(1362,69827176046639),(1363,563009333827960868),(1364,508960090381459488),(1365,1080994217999442085),(1366,633901773785977887723682726069),(1367,2150190453584585897409895756611588),(1368,77380661434351573739733154),(1369,633901773084911518939671339176),(1370,102266460979345),(1371,1787965339640979460),(1372,828759099197349949),(1373,9445872508950931742893),(1374,123314603042287727034376258),(1375,69826371133531),(1376,8275537589216073184804686313168962),(1377,8560226107788529762326),(1378,508967237811044429),(1379,342311506978865158),(1380,88521222373392),(1381,17594132267013),(1382,51682885648403),(1383,436899747496984607),(1384,572010485164269597),(1385,572019281996062790),(1386,17043906764808),(1387,69822679752751),(1388,7584178224),(1389,391858250309730311),(1390,837769598127751184),(1391,212945636025492529259076435972),(1392,47832447107091),(1393,563012082607079492),(1394,121502545199136),(1395,17046446175),(1396,626467786025566774630070681732),(1397,4161200147),(1398,123314529255310332684501058),(1399,572010485097168925),(1400,247725470047715335),(1401,9445872501801958228035),(1402,105011816611870),(1403,103366375415972),(1404,53329065574417),(1405,119688342114800850189107244),(1406,9297861628024106696736),(1407,77380587498728999716487330),(1408,1144034165945630846),(1409,138553766846531),(1410,1148557009710989502),(1411,19949194611137382822494212),(1412,463924642386993193),(1413,85768416796702),(1414,123617351082567947746861086),(1415,7637744768020833730696),(1416,69825297080351),(1417,7584178256),(1418,563009333559263261),(1419,56631425687559),(1420,34088551858207),(1421,85768416796700),(1422,16912310332),(1423,572025879736918076),(1424,274855635860932423614562992156),(1425,37782916774036839080493084),(1426,140204713017532),(1427,76171181919654915889037472),(1428,38085074311364760144543774),(1429,563003834994483255),(1430,138546787393569),(1431,1153024870511534113),(1432,8389484636),(1433,9261373541367982907590),(1434,59380540940324),(1435,125351037247521),(1436,68725651243067),(1437,68725651234845),(1438,54432134520854),(1439,9999482888),(1440,22542538678277),(1441,563012082741321764),(1442,22542538801157),(1443,4058770141607484596265),(1444,486444287844851717),(1445,262472305868950137102397882384),(1446,277330608654923736974124138512),(1447,72539681652918763341316112),(1448,37480832969660160073408558),(1449,342311506240749574),(1450,103366375415956),(1451,9297861653862831333392),(1452,463924644199129120),(1453,7181475876),(1454,122408425186410819356295234),(1455,1134975279509536776),(1456,30239858483222),(1457,103915996545052),(1458,139100503318676),(1459,119688342092277903713206338),(1460,178126320082948),(1461,14462814841979846115358),(1462,77380661380308928101482672),(1463,59380540940356),(1464,1153061709319864501),(1465,139100503318692),(1466,906210194089666827543604756526),(1467,9445881487010712445104),(1468,1157525168114761782),(1469,55531578957860),(1470,20605184100368234123130393486312914948),(1471,105011884277854),(1472,1107989974220185750),(1473,9076653868811761893542),(1474,29017208394613598147706884),(1475,633901772789619494721535385668),(1476,9445872497403442266260),(1477,8523702366),(1478,69825297104955),(1479,990861195576434740),(1480,141295700902000),(1481,56631627014151),(1482,572024229395554336),(1483,139644487041056),(1484,563009333827764284),(1485,76473265944723366846775390),(1486,9445818460806728515759),(1487,74357461157846294518423702),(1488,69824827285535),(1489,283753167957860360),(1490,2029367050631890780169),(1491,9297974246605583335548),(1492,563012082606833700),(1493,26391030702085),(1494,1144011620587798544),(1495,15053047628335000698926),(1496,8892375605650314944687),(1497,132503634845858),(1498,103366442524835),(1499,103915996864540),(1500,262473513614020486333089488900),(1501,99515802632220),(1502,1080983771162443888),(1503,68726725247067),(1504,609136625549358428175966994566),(1505,508966138030718993),(1506,17613609726801645310645872814238875652),(1507,4685981960860659916841),(1508,77380661420849022000152751),(1509,1153061709319905485),(1510,68916557090809215412502669),(1511,10804707336),(1512,5771812887),(1513,53332421533776),(1514,1468220762757849127),(1515,8560081976655523119113),(1516,463901001544548359),(1517,17614360195764928077450771906454241284),(1518,56631426162767),(1519,5172623571047844377542671662915746),(1520,5172623582532897679568312717508646),(1521,68725651431484),(1522,62127776063527),(1523,756658070088245288),(1524,108313439436965),(1525,68725987065885),(1526,572019281391935567),(1527,113261375840399),(1528,126458804101254),(1529,563012083211083824),(1530,77380661434355418943291554),(1531,122601385640006),(1532,9445872513900143747292),(1533,7748515297857360601148),(1534,563012082606833724),(1535,1148550411634221218),(1536,1044961020786016365),(1537,77380144830940816776732848),(1538,1148557009711120574),(1539,62128917282833),(1540,2292162378722577750530310229311524),(1541,72846230123373860933148820),(1542,69826371084375),(1543,68915560935102388437680260),(1544,120960977502356),(1545,572025879736918108),(1546,596758434119240263244606505128),(1547,77380661434351020896854184),(1548,17114833053),(1549,51682885648439),(1550,69826371051551),(1551,77380661434329030999867565),(1552,563012082741321796),(1553,572017629976780822),(1554,1035925232349929606),(1555,563003285842878496),(1556,5839020087),(1557,9224480049372071608498),(1558,53332488618013),(1559,29139205857302),(1560,53329870954518),(1561,67074706038837),(1562,9445881516150320775343),(1563,9445818463007429484711),(1564,1148545463832297679),(1565,9445881521099398504670),(1566,69825498636355),(1567,441397847553171511),(1568,5839020054),(1569,463926291520200745),(1570,70126147096801536703266948),(1571,1153060608667254941),(1572,1153060609606779037),(1573,1085467027341361316),(1574,1139548160517439645),(1575,53332622934047),(1576,3763487110841554223108),(1577,14647165178680061501444),(1578,1044925280349356118),(1579,129757943210148),(1580,34088551882783),(1581,364809163479588879),(1582,69822679785503),(1583,122608030015634),(1584,6308945987),(1585,1085497267938148548),(1586,77380144857964063808102545),(1587,62128917299217),(1588,9445818463007429755049),(1589,2576128491667288936085707345477676),(1590,127008962322565),(1591,69826572509251),(1592,8523538499),(1593,6510272579),(1594,121502545084448),(1595,124809335308436),(1596,77380144848956864620781744),(1597,633902378027517763353822347440),(1598,69823915520293541906776200),(1599,1148557009375502556),(1600,8523224525002509721750),(1601,53332152967199),(1602,262474118076966323544475885574),(1603,98967322140813),(1604,67),(1605,8523224517305122979973),(1606,423386197419933718),(1607,1144046262788145329),(1608,846779546632364196),(1609,53332622811168),(1610,2576128490155799620174094440783916),(1611,8523251547150365376678),(1612,1148550411634647238),(1613,1080990362929848399),(1614,9408924972660920205478),(1615,21103746035597721608254844369900052517),(1616,887308094182588581),(1617,574474000446755190729370951762),(1618,88859848212345678522023942),(1619,1040457421293019305),(1620,1139543212715376797),(1621,423386197889835030),(1622,51682885484599),(1623,29139138748438),(1624,563017029805056045),(1625,563000534513369133),(1626,391858251249369095),(1627,1468229559052197894),(1628,309519165997544756919495245870),(1629,252559716987521837668862312452),(1630,2515281262251981717995589676318748),(1631,262463237744553761983627837444),(1632,9076626847213796319401),(1633,1652857348336697348),(1634,1026913079789002789),(1635,8892402627796626940069),(1636,9408668240540769599623),(1637,2028404386586195586886435954900998),(1638,262460819745340580137078677510),(1639,572017632325853246),(1640,119860593524832),(1641,262470492037476332790507159556),(1642,9445588753034396278929),(1643,60480052158502),(1644,495452587550883862),(1645,572013781216305199),(1646,454892702778335252),(1647,574473093752453557095543177385),(1648,262472305979671133941301526556),(1649,1153051809486839968),(1650,8707908163811694452869),(1651,572024230469533775),(1652,846777347407683748),(1653,119687567288493311217205314),(1654,77078245444448234050519202),(1655,990907379897245829),(1656,311994441502579288907440308268),(1657,47832917008437),(1658,69824827506719),(1659,9445881521099197178046),(1660,9076870067985174806567),(1661,311994743918519647700338982956),(1662,1143984132729872446),(1663,129757741858980),(1664,68726724984891),(1665,279808000370424893023302664236),(1666,463901001746030614),(1667,1148550411634647206),(1668,32040297760945562395926534),(1669,37480611392548597035008028),(1670,463904850171043881),(1671,562982392705753108),(1672,11732629165076421984286),(1673,463918594066391081),(1674,9297974247153996890166),(1675,463922444504588329),(1676,74357498236005667501957255),(1677,342311508388257798),(1678,633901772789619496371608346718),(1679,1071984270166507591),(1680,609136019573626447386241253544),(1681,26391030841361),(1682,486445391383273513),(1683,69827377856572),(1684,4685972946511357853718),(1685,2150158270771006118244577152696359),(1686,252559717282696764445979361284),(1687,1010193228196248572405989523504),(1688,21104030009139818081447655068085469228),(1689,9076626847213796294806),(1690,7181320242),(1691,279807395833728110513388732462),(1692,17614360195764928077464284904494039061),(1693,1148550411634393254),(1694,1031448572636012581),(1695,262463237744594295481530769412),(1696,810742502202318997),(1697,62129655373895),(1698,74357424264358147300638888),(1699,2150158270771006118239077111218180),(1700,68723436593188),(1701,123315119627687931564097602),(1702,74357830277398994273820838),(1703,69825297096763),(1704,436900846203625504),(1705,1148518522240155798),(1706,1139514621787815964),(1707,1153061709319880887),(1708,14610330271413866733609),(1709,13429788191944442880044),(1710,1144053406257627164),(1711,76473007717346079250292900),(1712,990861195576344628),(1713,68726725247027),(1714,140204712902839),(1715,1107989974287311011),(1716,141304223744096),(1717,238715522013962260),(1718,495452588557590569),(1719,738658515052576820),(1720,9335052399378812026932),(1721,77380587593330983257538729),(1722,1112518865903722692),(1723,1085497268072390852),(1724,98530332310453589293457414),(1725,906210194089666827543739220009),(1726,815232902857408540),(1727,846777895753343025),(1728,981897982156111924),(1729,69827377356839),(1730,981897982156128310),(1731,1135026966690889852),(1732,1035947774888738918),(1733,141304357847136),(1734,9445881483161414942880),(1735,309522188201282710365987504156),(1736,6973693518111164391586),(1737,1085493419445690537),(1738,1085493417432424617),(1739,1148557009375109289),(1740,981897982156013608),(1741,1335326),(1742,9445557217390704722077),(1743,67623992074276),(1744,563000534983155748),(1745,1153061707239112815),(1746,4612194985664661921840),(1747,1040457421158785193),(1748,135252279746723),(1749,17593662578695),(1750,47832312832029),(1751,17044376567828),(1752,47830836420628),(1753,9408839369076446249000),(1754,1031427681043259561),(1755,9445881522749001384126),(1756,77380661380311125580972207),(1757,981897982155915292),(1758,140200014946327),(1759,85767745667095),(1760,8744801638765108428936),(1761,77380587363622660297048226),(1762,105015642783906),(1763,508963388110798895),(1764,10847144917140509089798),(1765,8523251547150365376681),(1766,815232904736800822),(1767,100617461981308),(1768,1031423831812882568),(1769,572024230469156911),(1770,490925348289396781),(1771,572019282331172911),(1772,9372031488361724780718),(1773,77380144641767090962055328),(1774,100616656707691),(1775,58829375463477),(1776,628947897750361596845895303334),(1777,17046683743),(1778,5111761501465224958596606862622853),(1779,9076626847213997441172),(1780,9076649365212134449314),(1781,77076068480927015890100386),(1782,4989928379747691980159077558444063),(1783,55617339998828423864926358),(1784,74357830281905344559308966),(1785,8560226112736332939399),(1786,47832447057940),(1787,77380144848943670346776751),(1788,7010609525906457469073),(1789,2150175607069896720337864199553028),(1790,572024230469533743),(1791,508967238280519717),(1792,6936804533563708219540),(1793,572013783364001814),(1794,508963389318815791),(1795,1139514621653581852),(1796,572024227046481959),(1797,62129655373872),(1798,252559716987521837668862337028),(1799,594282856124284704547885072516),(1800,131948912238615),(1801,132506520756388),(1802,1044962114592628775),(1803,262470492369526738817313333252),(1804,1112516666678870180),(1805,463924642386616327),(1806,1035927981732978822),(1807,38085074311364760010285086),(1808,2555846072391271383468504592400406),(1809,20937491084450417059085756914458673174),(1810,139646433239073),(1811,9445818463007429730480),(1812,1044949475913162761),(1813,1044936280432255139),(1814,38085074311364760144486430),(1815,262474421489161483201370275844),(1816,17614360195764928077432756408097587204),(1817,15089828501747421814793),(1818,37480611392548597034950684),(1819,37480611401557445557133340),(1820,77378189259870930535284898),(1821,76473450488725301366169762),(1822,60480052453383),(1823,77380587498734498214191266),(1824,633901772789619450735701172265),(1825,455617247499249268558897274962),(1826,1148557008569884834),(1827,9408979023550210687004),(1828,9445881522749001294014),(1829,2292174748450383325177172637827076),(1830,53329065590801),(1831,2292174759330715724226834555011078),(1832,2150098844208105591414070947512326),(1833,1382800027552985467126440632970234090280239108),(1834,132506654990502),(1835,9445881522748665946274),(1836,9445818460808339382448),(1837,1044961022799421573),(1838,9445872508951535780002),(1839,8892407130847169839230),(1840,139100503318549),(1841,9335092933428417732770),(1842,9334912789443322912930),(1843,77380587354603362118828128),(1844,12214525975),(1845,77380587593330981109899426),(1846,860244157368016937),(1847,42540427923886377474907663915743109282),(1848,5132071149981424160061995609325730),(1849,633902378470275652120437309614),(1850,20605326116852563957543899932555493420),(1851,172881056005568493751888534610895322628102),(1852,22542136033287),(1853,9408884439714383716527),(1854,270245118056177705),(1855,418872699906048006),(1856,1130507972356915350),(1857,38387564236863727164506116),(1858,508967235126427693),(1859,2150187984958800258231751212867623),(1860,626453277218428270220366127266),(1861,238718270792957957),(1862,8560226107788530868359),(1863,17614238565688953697295509570730377220),(1864,1022421581367271574),(1865,124809201172684),(1866,1153060608063275196),(1867,631419546256306113692793381026),(1868,98531217871284160153518086),(1869,33551602663466231138934790),(1870,21103766325433756717369369927165911056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741022,get4 s2741022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e625a8c2b316a1 0xad416947998312 0x3a8607781109d3f 0x2482751c0f90221) (w 0x12a424e4ea5981a 0x3a9e3a18749196e 0x20da754c0f9093d 0x12147414eab8b1e)) (q (w 0x3abe02381c69d5b 0x3ac626884d51b31 0x3922759c15d0fe5 0x55c3f44eb5870a) (w 0x137c6b289f09d6f 0x3aee0ae87dc9d73 0x28fa623c4d9188d 0x18444844ebd82d6))) (q (q (w 0x2a3c2ee861a9d7f 0x2ba401d8a7e9d83 0x13642b483cd12be 0xa6449a4ae98a42) (w 0x16b42124935875a 0x191c2b68e6f0bb6 0x1a0432c86851d2a 0x3b1644587de9d87)) (q (w 0x199428a84e9121d 0x3a3a763c0090a86 0x11a46b288d91132 0x1bc07784df09d2) (w 0x45c08885150a32 0x243a763cec71046 0x39ba487c5430cca 0x1e5c2b682ad1d82)))) (q (q (q (w 0x118c32387db0fe6 0x2be448784e90a2e 0x7b456c8abc921f 0xee424182d30d7a) (w 0x1194628849d0c52 0x1af455e4e6f8a2e 0x31444b283b90906 0x13a45c5851708ca)) (q (w 0x1f6c75f87f69d83 0x1bc0778ec11d93 0x243c41181170222 0x222c76384bd0a86) (w 0x3b1e2418964921f 0x1f84445890f0fb9 0xd7449a490f9116 0x1a02765c7b30fa6))) (q (q (w 0x13a41ae89351316 0x1f6c76487970f72 0x59c0ae81550272 0x2302487c90f02c6) (w 0x3a3a4c5c85d106e 0x236444c8b9108d2 0x3a3e28a851909d2 0x23124c5cae91315)) (q (w 0x3b045748861106e 0x39ba4c5c5431316 0x218444c86b519d6 0x86428b4e6f9d82) (w 0x1af427484111d9b 0x23445c884c1098e 0x39ba767c7d31122 0x3b0446c87d7098e))))) (q (q (q (q (w 0x10cc7374ecf9d9e 0x2b244c587ef0fe6 0x3bc7478ecf06ba 0x208c08b811100de) (w 0x222c2a1866515f2 0x1a3a219c6a70d56 0x353c31189bb1a22 0x9c39682d505a6)) (q (w 0x1142328ec11d4e 0x44428a8c930a2e 0x21144248ea1022e 0x20d442088311d72) (w 0x150c35586a70866 0x222c3f0888b121e 0xb546a78e4e8867 0x27042418abc9317))) (q (q (w 0x353c43f49c18a22 0x356c30386031ab2 0x1cfc3bc89c10a1e 0x1acc35786bd0d6a) (w 0xc2a301c4e91716 0x113c6284d11855e 0x128c74189109ab7 0x6243014e4f89d2)) (q (w 0x42c4c58183030e 0x180e274866501de 0x128c488806f1d59 0x2b9c3018113093e) (w 0x1f7c3f787f30fee 0x1aac35388230fc6 0x10cc0ae890f0a86 0xc6401388a48c07)))) (q (q (q (w 0x10cc3018eba914b 0x37140eb8d108867 0xccc1ad8a8f05a2 0x75c11b46038c8e) (w 0x163c2fb8b9a921f 0x344613586b89317 0xd144dd8b9b0e36 0xb4c2c785951a9e)) (q (w 0x19940c4883705aa 0x28ce0c38a329737 0x21604280e10285 0x23ec250844d18a1) (w 0x257a737c629056a 0x2832756c5210ad2 0x3ab44564a0d8866 0x39bc16981810312))) (q (q (w 0x208c2a1811300de 0x10cc41d8853141a 0x283607a87de8867 0x39be121823b0c0d) (w 0x3d43ee80710f2d 0xec275cc1170222 0x44271fc3ab1c7e 0x323c1064ecf9cd2)) (q (w 0x9c61388236991f 0x371433f82530415 0x32041808639072a 0xe5654d81d10622) (w 0x32061548e3b0c39 0x3b4626884d51b75 0x80a769c4e915c9 0xda42de855f11ea)))))) (q (q (q (q (q (w 0x328c31088eb0d1e 0x323a101c64709d2 0xb4c446818108ba 0x744157863d11ea) (w 0x14ac2188c6a91eb 0xb244dd8dd30a5a 0xefa4ddc6230c4e 0x23d4446805b00f6)) (q (w 0x191c0be863d058a 0xb4c15989ba911b 0xcec38548f585aa 0x63400249bb866a) (w 0x180c1ca4c8f85aa 0x2a6c0aa811101d2 0x22345268112872b 0x1a9c1cb821100ce))) (q (q (w 0x74432383950d56 0x18440ba43958622 0xe5e32383111b52 0xe54429820310c1) (w 0x36a42b8839703a2 0xe5621986470622 0x14b21cbcc190f85 0x9ac45244338052)) (q (w 0x23ac02482d105a6 0x128c47d8911090a 0x306443b84e9093e 0x44408981630f86) (w 0x21a44e7886f10c6 0x4721cac3951096 0xacc16846038dbe 0x159431e8c96911b)))) (q (q (q (w 0x23ac1eb85bd06d2 0x191c24f84a31222 0x12724e7c4fd114b 0x1a5447585bd148a) (w 0x16f468f8730948b 0x3ec1fa80fb1846 0x29362428cba87eb 0x1c0a54dcba10fbd)) (q (w 0x32ec37c84851a6a 0x8d41208319038a 0x29744ab8263004e 0xac448e8cf305e2) (w 0x328e07d82e710c6 0x323468fce151221 0x328c54d4da99322 0x38562a1839503ca))) (q (q (w 0x1f0442981631d89 0x328c70a88611832 0x38561ca854303ca 0xac448e8ba51945) (w 0x297454d8ba581f6 0x184450c4ec58a86 0x1e7c76288610d4e 0x2e9441887ff00e2)) (q (w 0xc5452e811102aa 0x3ec17385431c2a 0xdcc5264395872a 0x218c6568c8d093e) (w 0x36a250cc0fb05ce 0x128a526c4e901f6 0x4041788ba580a6 0x19244db89c29b53))))) (q (q (q (q (w 0x19245bf86350c72 0x1254240849e936f 0x15c4240899c9387 0x223c21e849518ee) (w 0x220a21ec4d90cfa 0x7c1de48838312 0xf541e984250036 0xd460eb835087a7)) (q (w 0x26dc101856b0879 0xf56274864703a2 0xd4221ec1d10405 0x15bc21e435182f6) (w 0x26760248c50887b 0x4242518911089e 0x2dfe27480cd01aa 0x1db465b8ec7103d))) (q (q (w 0x3d44e7481f8e8a 0x273e0e883110fd2 0x213c4564e1590d2 0x18dc24a8805078a) (w 0x136462386810b1e 0x38543e4883b06ba 0x38561ca80d30192 0xf546dfcdbf1149)) (q (w 0xf5627481d10622 0x15c41f6c3ed0ab5 0x192424a868f0b7a 0x3a54340862d0c6e) (w 0x3b163e18d5509b2 0x13a4762843d07a9 0x7c40c487ca87ab 0x393c2408053100a)))) (q (q (q (w 0x3b16274849f0946 0x35407c81071d81 0x57409c4ec7819a 0x2dfc76381151d8a) (w 0x3242a187bf0fa6 0x4e606680d501a6 0x1a3c2de83f907d9 0x1a0431b8649092a)) (q (w 0x4e41ae84d91d2a 0x4e627480c90c8e 0x38fc5bf8ec7179d 0x21cc6aa831509b2) (w 0x150c09c88030f86 0x3240698e1507aa 0x75c5474139872a 0x1ef42b68ec30406))) (q (q (w 0x12f400487b887ab 0xf563e183d5179f 0x1a3c2de856d07d9 0x18b431b8649092a) (w 0xd7426c8e950d02 0x3854274813907aa 0x4e61ca80d30192 0x1ac02989dd1159)) (q (w 0x120424a8e83079a 0x13f460e849f0946 0x273c41d87e901ea 0x21a43e488b509b2) (w 0x33406a80d30192 0xf5609c86ab072a 0x13a40e883111b7d 0x7cc2fd851087db))))))) (q (q (q (q (q (q (w 0x24447628053097a 0x3b1c5bf8e4f0946 0x1f0c3e983ed0f7e 0x35406980c90a86) (w 0x1a0a1f6c4e9019a 0x201410083f91666 0xf5c2de8155092a 0x128c48881150902)) (q (w 0x150c7638b7f093e 0x273e26c84e90192 0x145a4eeceb30229 0x41c3d88e8f103e) (w 0x22445bf89dd01f2 0x150c3328647139e 0x33406a80d30d0e 0x207e1ae84e90d56))) (q (q (w 0x2dfc08a815d0fc1 0xfb440f88731d8e 0xe541ea86ab0a86 0x3d445241398272) (w 0x24440358d5a87ab 0x39e21f6c1150946 0x120c5a6481f81f2 0x393424f8911089e)) (q (w 0x1f7a4e7c4e90946 0x2a4418881d107aa 0xfb407c8ec087ab 0x20c442989f902c6) (w 0x150c06580d107aa 0x4e442e884b072a 0x2a464fb885293bb 0x2240a781d7136d)))) (q (q (q (w 0x50c57480870402 0x2a444cb879f02d6 0x13641ea885313f2 0x21744ee87c106ba) (w 0x212c3ff83950192 0x10f442940898272 0x58c50683ec829f 0x53c41880cb01a2)) (q (w 0x26da0a7c54313f2 0xd7426c868106a2 0x214c4fc814f0f82 0x4e442580890d56) (w 0x6d45834089872a 0x24446d48d5a8273 0x225c3f484e91322 0x33406a82b101f6))) (q (q (w 0x53e1ca80890a86 0x3ec6468ba51431 0x2240a78a9a86a3 0x53e5d087e88113) (w 0x23fa1eac3751959 0x306445c43ed86d2 0xe5406980890f92 0x1242328d08887b)) (q (w 0x23bc28b8c93022a 0x3b2457380f509ea 0x237c46c85431c4a 0x34c04487d709b2) (w 0x3afa4dbc43d072a 0x34c5e780d30f7a 0x1284273899c93bb 0x30644ee499d893e))))) (q (q (q (q (w 0x26de4db8395087a 0x145c64980491ca5 0x23bc27a8009022a 0x277607a815d09d6) (w 0x124506c44716f9 0x2408a85171926 0x3d40ae88ef09ea 0x236444c8ae70fee)) (q (w 0x2a4625e80089433 0x199450c83850699 0x10f41ca80d50112 0x33cc1cb4a9b936e) (w 0x2a6c50c834d06d2 0x35406980890cca 0xd364db843d072a 0xe5e20984170a0d))) (q (q (w 0x22443087ff1d7d 0x1f7c4298a91069a 0x120c24f443d869a 0x106250cc4f3136f) (w 0x4b44ae4419890a 0xdcc0d889689537 0x2cce47f887695d3 0x2192080c10115e1)) (q (w 0x163c4414af18666 0x2dfe5fc867d115a 0x21945d2c0c91539 0x1c345d74bcf8f32) (w 0x33c06b86ba975f 0xac44ae49bb9376 0x38563228eb49b7f 0x250271fc1ab05c5)))) (q (q (q (w 0x13444474e4f81ae 0x35941c283971b6e 0x2d4a447c6570c8a 0x2ca2729c2d5056a) (w 0x34c6fa4e8f8676 0x1f4c6d687f29d6b 0x39a46184ec19832 0xb340884ec385ce)) (q (w 0x2c943e5858f166a 0x3b1632b833314be 0x15d476885df0c29 0x2f6a764cc7f0b4e) (w 0xb3c358836b031a 0x3b243e5851d195a 0x3b1408880d5019a 0x1f3c3dc84eb02ba))) (q (q (w 0x306443182b11d86 0x3b1615482e71cd2 0x3b263f68dad0f99 0x3b247618ec50f7d) (w 0x25b43dc4ec59832 0x3b241588ec3036e 0x2422762cc191d8a 0x34c3e14ec989a2)) (q (w 0xccc40c82d10c8a 0x3b5e6d687c29dab 0x5ec40189b11aa5 0x39a447d49b182fa) (w 0xe042f08ed517ea 0x3b5a5fac35b151e 0x16bc1c08db70c8a 0x2fd44848b2509a2)))))) (q (q (q (q (q (w 0x2fd64d884eb1832 0x19146db88191d91 0x26c45fa8af50fc2 0x31ec28349b18d0e) (w 0x2fd634f84d10cf6 0x29a263dcec51361 0x3b163438e570ada 0x159c60a4ec998f6)) (q (w 0x18fc1814c158b4e 0x3fc51e4ed58c62 0x3b66312849c9daf 0x39424d0c9a11275) (w 0x34c08880d301f2 0x5b403e82109db7 0x58c6fa4edd8392 0x3b0476189b09dbf))) (q (q (w 0x26c463d87d29363 0x58c76d49b19832 0xd7454787d704b2 0x226446c882f0666) (w 0x2e965d2884e9d87 0xbee240862505f5 0x15e424a83f70c35 0x44441880c907ef)) (q (w 0x2fd442580ff1a2e 0x20642f086310c8a 0x2ecc11b84eb02b2 0x1f7c3e088570702) (w 0xd5c1ad834b0ffe 0x7825facec51832 0x15e4200827d0126 0x141c23e8b9d08c2)))) (q (q (q (w 0x17841d6869f02da 0x15e45eb41e18536 0xb8c41881150552 0x2f5e68b8b350302) (w 0x2c942d78d971c7d 0x24140ae8bd69c7f 0x5c0f18e3f0fbe 0x8dc19881230022)) (q (w 0x36dc3198e6903c2 0x297c76286650702 0x2c942d7858f0cae 0x38fc3ff490585ce) (w 0xcc25ebc17d0026 0x78400882370246 0x3b1448288571c7e 0xe046db86450c66))) (q (q (w 0x16bc32b8a5f17ae 0x60459a4011964a 0x212c436886b05c6 0x5471f41238c66) (w 0x13ac34f87df0bbe 0x1914091801109be 0x2f5c1c08db70c66 0x1344249858f0b5e)) (q (w 0x2fd44848b2514be 0x3b145e58c190cae 0xaa418983a88023 0x2bfc3168d4c8247) (w 0xd5c4958abb1d2a 0x48c1b48cac83c3 0x24161ab8ed71092 0x134426a8e551601))))) (q (q (q (q (w 0x128c0d783d703c2 0x233c430882f191a 0x78643080ff120a 0xb72482c0fb1c99) (w 0x24a5ebc313032a 0x8a41c6407580ea 0xe0440c4093844a 0x11bc3d5438d86b6)) (q (w 0x20666178d548f57 0x2fd63ee8dad0f7d 0xf4a624c4d91891 0x35365fc8d730cb2) (w 0x20ec4568d25115d 0x35ce4118e509a4b 0x2dfa71fc25901a6 0x213a5bfcbcf0c6e))) (q (q (w 0x18dc2c78495078a 0x2dfc19986810d0a 0x26ea5bfc7990192 0xac4574891d0202) (w 0x2a3c71f87ca9cab 0x205c45e833306ba 0x36b43f44e3f9102 0x311c771c7c91dc3)) (q (w 0x1252772c8530b4e 0x37da773c53f1a82 0x37de1a58a8f1766 0x177c34f84df1a2d) (w 0x305c4578cd110d2 0x24344068ec509a2 0x20365e5883b1026 0x2dcc1868aa30355)))) (q (q (q (w 0x222a60bc357057a 0x3adc3f48ec58192 0x399a775cb651dd3 0x148c40985f506ae) (w 0x3ec4a987dc9ccf 0x272e0aa89ca92a7 0x18dc1ab8a9d170d 0x3d43fb4a9d9256)) (q (w 0x2e762bc8b9c970f 0x1f424a7ca8f129d 0xfec1fc8277079e 0xfde112849507ee) (w 0xfe616882b110d1 0xfdc31b8c491dc5 0x214c409894f0552 0xccc6ab83f887ef))) (q (q (w 0x204c4a789090bc2 0x3ec75b811087f3 0x371475b89a08fa3 0x8943e888690622) (w 0x21a23e8c813129e 0x38ec4d0c7e91742 0x1f443e4835d1952 0xfdc06483f91172)) (q (w 0x1f121fbc81310a6 0x394668847900ea 0x19640b685ad01ba 0x24ac48d8685149e) (w 0xfdc01e83570626 0xaa4409894f044a 0x33cc597811080eb 0x135466843f781f6)))))))) (q (q (q (q (q (q (q (w 0x11e66a683f989a2 0x136e3e18d5509b5 0xaa418885791c55 0x147465d82f08b5b) (w 0x12541e285290c4e 0x32406880cb046a 0x1f4607d8111022a 0x3582495c6fb0f0d)) (q (w 0xadc65f4a4f9dc2 0xbc4570858d1c0a 0x6dc28e8b350316 0x32a626f8caa965f) (w 0x21f440280c91ae5 0xccc60c87c91162 0x204c4848a8f04b2 0x24042d98cd10912))) (q (q (w 0x22e433283f91ac2 0x3b5c3f44d619076 0x33642de869f09be 0x190c45781b701f6) (w 0x3854434883b1c92 0x22e44098e451ac2 0x19941fc8a4e9ac3 0x293e45c8c190f92)) (q (w 0x2d4a597c0fb165d 0x3ec0db811115c2 0x6dc4ec4d7391a6 0x7641f4856493b3) (w 0x33c5a943e98bd2 0x147429489570b1a 0x285c1b48da28bd3 0xf026d1c0fb0e62)))) (q (q (q (w 0xc445bb4e3b884a 0x1914154838d16ef 0x368c26f84a2871b 0x394c4ae4da381f6) (w 0x163c5928eed8666 0x234c621852b0862 0x214a777c51d0312 0xda4502480d901a)) (q (w 0x163c7768912940b 0x234c6218b350862 0x13643eb4eed8312 0xdc424f89bb05f6) (w 0x30a45d088ff01fe 0x22ba47fc0c916b6 0x10f441f49bb887a 0x3bce21e88ba9de3))) (q (q (w 0x78657381e10fed 0x305c55d8a910fed 0x3bd643081e110ee 0x1f7277bc1630f99) (w 0x20cc60b8abb1522 0x131c28c4a919062 0x3bee6498d089df3 0x1fa277ec0d10f61)) (q (w 0x31ec0084eff89fa 0x17d44248f019cae 0x1b435e4f038ff6 0x3a8c782c411169a) (w 0x2bbc06981171d42 0x3a8e27485171926 0x1a3c58884f5193d 0x163c32487dd166a))))) (q (q (q (q (w 0x3a8c3df8c471892 0x10f441f851d16b2 0x210441a85f51926 0x3aec781883109d2) (w 0xb1c4a98a90988f 0x39024a9cf03188e 0x324c28a8b53097a 0x3b2447f87f69523)) (q (w 0x1fb247fc71d0312 0x13ac57386571876 0x257408088ff09be 0x6245ad82b1040e) (w 0x2a445a98af091ff 0xbec24f8adb0162 0x145425e87990192 0xeb2548c1891926))) (q (q (w 0x3b0c0b38af5175a 0x3b24548815502ba 0x35944364af18bea 0x2b9c32b8eed1876) (w 0x23fe47f8af109be 0x17d447f80111de9 0x17d400848ff92a6 0x2bc6083849e8023)) (q (w 0x6243cc80c905f6 0x2eb60048b0a85f7 0xbec623c4bd09b2 0x2c2a17dc4e91522) (w 0x1ef2548c7df007a 0x3d44e74c4982c6 0x327e2748b8b0fbe 0x2a7460b80c91d9d)))) (q (q (q (w 0x30f42fa8c9f1576 0x145425e85171926 0x3bf457c4abb89d2 0x2aec0ae8a90982f) (w 0xbee47f895305f6 0x205c2fa8f011189 0x273c07a87ea91ff 0x22f42fa8c930a2e)) (q (w 0x20f459b84e91102 0x3a744c848ff91fe 0x254e07d84e91c9a 0x22ba17dc2fb11fd) (w 0x204c72b880d1dde 0x3b8a406c8ad1076 0x22b441d8b7f09b2 0x3bac4d048ff85f6))) (q (q (w 0x214c01e87c91523 0xbec40688b911fe 0x203628e8b5885f7 0x396247fc3cf19dd) (w 0xf347734abb8ada 0x18d431b835b06ae 0x2cde2d38bf9123e 0x14545bfc1590fb9)) (q (w 0x195c61d8c7a97f3 0x13ac3ef8ae709be 0x327e59b84bd0a2a 0x169c4898c1518f5) (w 0x1f5c0ac87f6982b 0x2cdc26c8c151c83 0x444304c15993e 0xb1c0084c15982a)))))) (q (q (q (q (q (w 0x4dc0d182368023 0x21dc4e98e6b16e6 0x4441781e106ae 0x39da008cc15058e) (w 0xac4080841906da 0x4045c688f2826f 0xac420c8137059e 0x58c76841379716)) (q (w 0x136462484d91bee 0x1ef40b2879a83c3 0x39ac00e80130032 0x1a3c2de8619055a) (w 0x169c0f08a5f0c92 0x144423184d909d2 0x13a459b84bd0a2a 0x3b92008c2fb0022))) (q (q (w 0x4600882fb1cce 0x145c5b484c112fd 0x63c6d984df0a2a 0x2cd42f48b590a52) (w 0x3afc3df883f0a3a 0x2104424883106ba 0x199441a883d0ff6 0x16dc213858f0666)) (q (w 0x220c71f41e184aa 0x17a62c782fb8666 0x215c6ab8d731095 0x23ce43087ff1d7e) (w 0x23cc2de8b470c01 0x3afc42b851d0a52 0x217442a87ff10c2 0x109c2c781e10bd2)))) (q (q (q (w 0x1efa0f0c2550b6e 0x25fe1ae88f396fe 0xd743e081590fbd 0x7844bf85e913a7) (w 0x20c41ae8bf483c3 0x7d475781ee8bd3 0x1c340c28289166a 0x1f7c5c583d51622)) (q (w 0x2bbc3a484110dfe 0xd7454787c104b2 0xbec42e88550ffe 0x163c28b82190bd2) (w 0x30f412a85b7084e 0x7860f084e91716 0xd743e581590fd5 0x25fc4e983331106))) (q (q (w 0x21820f0c58f03c2 0xbee4628849179e 0x2cde4228a1b1de1 0x38fa5acc43d1259) (w 0x2cdc5ac8333179e 0x192417d84e90d1e 0x784480867d0c6e 0x3445be41e18666)) (q (w 0xbee07d89c90222 0x786008835703c1 0x17ac34f84df17f1 0x254018467d870e) (w 0x118c3ce8095956a 0x1454288815502ca 0xd6c547867d13e2 0x1fec75887bf0696))))) (q (q (q (q (w 0x19f626a84d9097a 0x2c0477786111b11 0x109654184251b02 0x2a3c1c085eb0d3d) (w 0x36fc401479d86b6 0x38543ce88170ffe 0x9646044b018666 0x257454786270566)) (q (w 0x226443088df0312 0x109458088c5105e 0x13a427384e10666 0x36fc3ff4b3789be) (w 0x26c55a8add102e 0x2c04230815f0062 0xd2c0aa83331c2a 0x3b0c430403186b6))) (q (q (w 0xc6212803108c3 0x257444186231311 0x10965418bbd1b02 0x257416a810711f5) (w 0x25454749898312 0x1ffc04ac35b0696 0x118c42e846f0f3e 0x230404a87aa8697)) (q (w 0x10941a58989102e 0x14440aa84630062 0xd5c1998b370a2a 0x136426884d50cfa) (w 0xc600881e1097a 0x12f45bf8be70a29 0x78660c89090f7e 0xc340b187d11065)))) (q (q (q (w 0x10f401e8ab30f7e 0x1a3c50d826b107e 0x163c31b86490d26 0x20f441a86850d02) (w 0x7844f88849108a 0x136447985148697 0x7844f8834b097a 0x10965d287988697)) (q (w 0x3241868edf10ed 0xf454e8ab30fae 0x163c31b842510c2 0x24243428681118a) (w 0x338c1c283148f33 0x195c48981770b6e 0x5de28a8e4102aa 0x10a4675873716d1))) (q (q (w 0x20dc4278b5b1692 0x13ac3f587df0312 0x2bcc57389130b1e 0x1c7409688828f3f) (w 0x2bd43f587df0f72 0x244c2c785b719c6 0x2a6c38e412d82aa 0x1edc1508af50562)) (q (w 0x20bc3eb886102ca 0x14640aa812d118a 0x12f40bb84eb0f3e 0xd2c3cc84d509b2) (w 0x12f45d68514825b 0x3444ce417789b2 0x3b7c5978497022a 0x1fcc3dc87ef1cd2))))))) (q (q (q (q (q (q (w 0xda457a80fd0e62 0xb8a150c86309d6 0x94c58286330926 0x18ce26a89130b6e) (w 0x136431982a10fd5 0x163c26f8d6509d6 0x135448985b70472 0x5dc27584d91616)) (q (w 0x2b9c1a58799025a 0x4b61a5879902ee 0x13a44608a1b1de5 0x2d62150c6810c92) (w 0x1a142c782a1084a 0x1924274868f0c6e 0x3b7c3f042a18d02 0x18ce186888b0f72))) (q (q (w 0x2e2424a825317d1 0x312449a815e8e3b 0x1c74064863302aa 0xf4559869306d2) (w 0x1a0431b86490542 0x4b4274834b0d0a 0x1f4a150c0110062 0x10f477b85bf02c6)) (q (w 0x13a40bb82a08697 0xc60088031025a 0x14ac294818b16d1 0x1d0442d89650c4a) (w 0x2bbc2fd874b0e6e 0x2f1c27485171926 0x18c44f68956825b 0x5de6ab89cd1066)))) (q (q (q (w 0x122411d89610929 0x17ac3008d99051e 0xf3438c81770b7a 0x145c260846f157a) (w 0x391442088350a2a 0x16cc2c782590ff6 0x37fc66541779202 0x16342de82cf019e)) (q (w 0x36cc34f82b112ae 0x24042c7817709be 0x1efc418883f0cfa 0xd741ab8e450c22) (w 0x1fec4228849151e 0xccc2918665106a 0xd5c760885c82ef 0x1af2150c01111be))) (q (q (w 0xac44ab810101ae 0x96476d467d8832 0x2af433e8803151e 0x2b642de8d5710c6) (w 0x163c28b83330c02 0x1c6628a84c11202 0x2af46ef84811009 0x30a44ab867d0192)) (q (w 0x3b6c6d687ee8cfb 0x318438c82830666 0x355c17d884a8e33 0x1f7a3ccc665171e) (w 0x360424488051d8a 0x1ffc54787990bd6 0x324c28a84c10e32 0x16cc630851708ca))))) (q (q (q (q (w 0x306c6aa47199202 0x16f465e8d570906 0x3184332860115b2 0xb3c0f381728f33) (w 0xd743e7479f8562 0x1f4660c8dba8f57 0x381c199879f0f31 0x12943e88e151aaa)) (q (w 0x199438c87ab197a 0x145c2328c930a2a 0x24042d9858f18c2 0xd5c230471986ae) (w 0x1f6c72244618e32 0x1c662ff85bd0d3e 0x2af404082210241 0x3435e86cb0dc6))) (q (q (w 0x35c06781830d5e 0xac44ab82cf0202 0x1f84040c46f08d2 0x138419987190a12) (w 0x195c34e886309d6 0x126c66c40d789be 0x6dc34f85bd146e 0xd5c06b89f88243)) (q (w 0x35e57389010b1e 0xd7472386430f99 0x1c661ab8e068d97 0x1a743658d131aa9) (w 0x35c6ae87190cae 0x5dc150846109be 0x1b2a06bc0110062 0x30a404084619a26)))) (q (q (q (w 0x13ac27085190666 0x1e746c240818a2a 0x3602365cd651006 0x2041ab87ff0f3a) (w 0x2b9c28a84df0d96 0x12f426884d50a2a 0x440bb82a101ae 0x35e4bf80818062)) (q (w 0x195468686b10e15 0x120c25989c10c3e 0x4bc288867d081e 0x1aec0c189570252) (w 0x1064359873f0d7a 0x40416781871852 0x39b434f41298562 0x181c2de82610bae))) (q (q (w 0x139c286878b0bfe 0x33c09486bb09be 0x61c08089571852 0xccc23082b1059e) (w 0x2eb2067c9010b1e 0x355c2de85ff0a1e 0x24042c781631aaa 0x1f7a067c0cf06ba)) (q (w 0x4a638c815906ae 0xd7472040cf819e 0x2543cb40cf819e 0x357a04ac87b0fb6) (w 0x541e9801f0786 0x4be26a84d10036 0x2543ce817f19fd 0x19ec26a84d908c6)))))) (q (q (q (q (q (w 0x1f6c3ce4177825e 0x4bc0bb851109be 0xb3c0b281590302 0x55419982b108c2) (w 0x118c04a412f897a 0x56436584df0a22 0x136425e815502ca 0x355204ac4d509a2)) (q (w 0x4bc04a8ed11c2a 0x390409484d90062 0x20401880cf09b2 0x2122040c0d70542) (w 0x12f45d6409583c2 0x195c6238680819f 0x391409087ec81af 0x137c3f087db1562))) (q (q (w 0x145426f84eb0d3a 0x25432b8681097a 0x35a090c0310102 0x125206bc1210102) (w 0xf3434086371d8a 0x4862758515097a 0x237c5368bc30f6d 0x48609087f68253)) (q (w 0x24d41b48dc51665 0x163c2da87f70252 0x3902097c82f0d0a 0x4be0aa812f09b2) (w 0x566430803d1c81 0x25406b8121025e 0x20601880110102 0x32f204ac3570bd1)))) (q (q (q (w 0x199406bcdad09ea 0x324c28a8b8b187a 0x48627485170432 0x252450d832106f1) (w 0x30f45c58eda825f 0xd743dc825909d2 0x2c3450d41658666 0x5de20889490afa)) (q (w 0x1ef47568aef1036 0x1fcc0b28a8f02f2 0x145c64982190242 0x13a461e8b8b026e) (w 0x3072090c35d0666 0x4843ef843d125a 0xb4204ac357012a 0x1a3c4888623020e))) (q (q (w 0xd7419984e90696 0x2541ab89d306ae 0x25600880310102 0x48650d86211c85) (w 0x4de44580d113b9 0x286c0648395107d 0x1a0431b8649100a 0x13a41638515097a)) (q (w 0x222c730883282cb 0x7863ee84e907aa 0x59642281651062 0x3d457c8ac91d95) (w 0x3a8c4e780c90fa6 0x16d431b8dc5100a 0x12f410c86850d02 0x145428b8c9310e6))))) (q (q (q (q (w 0xb1c1a688cb1a26 0x209c468889109d2 0x2d3c0648af88543 0x324c5778b650432) (w 0x13a44a988730a2e 0xf43e988d11122 0x2540b282a110ba 0x59600880310102)) (q (w 0x2014064888b0fd9 0x5b2150c6810c6e 0x34741d48bb5156a 0xf438e80c90c66) (w 0x1a4c1b482a1087a 0x18dc324865b1436 0x145425e86850d02 0x204274803102ca))) (q (q (w 0x76c64b4165812a 0x59c49a87ac8543 0x286c349881b06d2 0xe560aa86810c92) (w 0xf5655e872f025d 0x25246068263036e 0x2477b834b0afa 0xe5425e84d90a22)) (q (w 0x13a45c58c3d087a 0xefc1f4801a88c3 0x37407285bd0aca 0x2bfc38e868f1336) (w 0x18b431b86490cb2 0x3a541ca85b50b66 0x55427486850d02 0x3aec230803d1892)))) (q (q (q (w 0x20404a80111d66 0x15f2018c1650062 0x33c0184395836e 0x3acc75d8461007a) (w 0x59404a80810022 0x2060db8cd88063 0x4dc3ee40958b7a 0x596111872a819f)) (q (w 0x214a1f4c6470ab5 0xd743e483571dc2 0xfb472444618062 0x385432188690fd2) (w 0x22b40c48b35115e 0x244c41d8d610b1e 0x22e432b868107f2 0x32a21f6c03108c2))) (q (q (w 0x179467b896b06d2 0x3ec59788af0c86 0x22c443e86651ade 0x16dc11c82530cae) (w 0x4445a883b115a 0xfe4489843f0b1e 0xc423086570d02 0xc445c83ed1ac2)) (q (w 0x214c7748a9c87db 0x1a042c78637084a 0x22b4230883b0d0a 0x2abc4dd44258062) (w 0x165415982b5005a 0x220c4ae886505aa 0x25d416388b110fa 0x303460445b38312))))))))) (q (q (q (q (q (q (q (q (w 0x26ec2df851d0366 0x21f44ba85b3066a 0x16ce0c482c7088a 0x164c2fc82b31d49) (w 0xa24141888312ba 0x34c1bc88f48b6b 0xcd438187271b5a 0xa0c14485b51caa)) (q (w 0x22c443e81890b66 0x2a4442945b3888a 0x22b421283f90b66 0xfb400888b51076) (w 0x3bfc50d44258062 0x1a04324843d115e 0x11840088031116a 0xc4770401187da))) (q (q (w 0x16d62df80808b67 0x6bc1eb85690abd 0x16de07d8c8d0946 0x16dc346856907e9) (w 0x22bc2c786010b7a 0x4422dac0fb0b6a 0x3adc0f78dc50152 0xc340c081a30192)) (q (w 0x53c4348d6f1b9a 0x2a642988130cca 0x35bc18681a31c71 0x2a413f814f10d2) (w 0x199421285b310a6 0xfb4230883b1026 0xf400840a98062 0xc405487c909b2)))) (q (q (q (w 0x390c24c89108023 0x2502018c5bf15a6 0x286c02386c10c46 0x45c75085bf144a) (w 0x58c069883f132e 0xb1c41888350112 0x1a9c4f88849107a 0x22600886ab108a)) (q (w 0x224418816303c1 0x22600886a71092 0x4bc0e086fd0e55 0x24441ed826301f6) (w 0x2b4c5128949183a 0xd7c62640a98b7e 0xe940a182010d42 0x10f40e0c53701c6))) (q (q (w 0x13641ae80a9107e 0x27c442280890f7e 0x4435386ab1092 0x11a477c4089907a) (w 0x8065e6814283c3 0x2dec1afc769099d 0x273c60b8b4c87db 0x324c28b82190822)) (q (w 0x1096274816315de 0x2192230c6ab0021 0x12660c4895d1ca6 0x2e422d9c6a715cd) (w 0x1ec455e4425884a 0x44408b80290982 0x34c62185150a2e 0x2d6c63088cf02c6))))) (q (q (q (q (w 0x1bc3d845b78312 0x44408b8abd0bcb 0x58c069851715de 0x10f45ad84250b6e) (w 0x318433282c70312 0x109646884248b6f 0x23640b181370fed 0x24822f4cc610cca)) (q (w 0x180432982830512 0x8644c5812d0d1e 0x145428b8aef097a 0x4b65c58c611926) (w 0x131e23484c70a21 0x10f4425803110ad 0x8641ce835705f6 0x145428b8aef025a))) (q (q (w 0x16dc2f48b8b02c6 0x318421284c70d4e 0x1ac5be40318cca 0x4b63d88111022a) (w 0x4b410cc06f1595 0xbee03789d0825b 0x22f40b181370fd5 0x199463084250062)) (q (w 0x32c03586bc8063 0x8643d88111022a 0x23640b181e10822 0x19945c886a71132) (w 0x13a427384e1026f 0x1fda018c031073b 0xf6448344c78012 0xd8a2f4c5c10b6f)))) (q (q (q (w 0x233c21e836381c6 0x5540b387b70bd2 0x18ce26c84650a2e 0x4a40aa836310c1) (w 0xfb42c98c930312 0x136446c866506be 0x2d1435741298fae 0xd14740871b035e)) (q (w 0x163c2ca82b3189a 0x147459a862b0932 0x10f443088cf0312 0x3bc43b8af50db6) (w 0x127c02880e901f6 0x120c25584f5093a 0x131c3198129080e 0x19945c887d706ba))) (q (q (w 0x118463080890062 0x2d32094c0110d4e 0xd7c28a851102ce 0x13641b144ab98c2) (w 0x232c64d85b686c7 0x59c3d98363087a 0x2cd22cacecd02aa 0x232c0c48c430862)) (q (w 0x1ecc1b1843d10ba 0x1f4c649815502ce 0x118400880890062 0x18ac5a8897486c7) (w 0x62428e8b350a92 0x1b6c21e885d1196 0x127c13580fb10e6 0x19444a28c0d12ca)))))) (q (q (q (q (q (w 0x16541b184ab0906 0x22401886650fa6 0x11840948b8b0022 0xd7426c81c086c7) (w 0x1474358812e8383 0xd2c3e686950fb2 0x3545b4434b8f82 0x2f1c42b8b9b109e)) (q (w 0xd2c26c835d1316 0x2eb21a5cb8b087a 0x1ccc395834b0382 0x1d1c00485150a22) (w 0x3184332835f0e0a 0xc409483631716 0xd2e008808908c2 0xa2432986b90ecd))) (q (q (w 0x181434784cf0506 0xd2c23285c50a22 0x4404480310cca 0xd8c23081291716) (w 0xd747638b9a8697 0x10f449687cd09b2 0x120c24f8c0d1716 0x1f0a255c6511436)) (q (w 0x12ac0e087cd143e 0x286c1b480e901f6 0x120c3288945093e 0x1184018812906c6) (w 0x3a0a255c0110112 0x259424f805101de 0x10bc0c585290c4a 0x164c28885ff07da)))) (q (q (q (w 0x12ac1a5840508d2 0x19940948b8b06c6 0x318400880890062 0x6cc1ea412988c2) (w 0x15f460e8c0d150a 0x215445d85bf1a26 0xd740e088c5087a 0x23043e586a709b2)) (q (w 0xc46308129117a 0x16cc008808908c2 0x2e2c46c40318022 0x1af424284a08113) (w 0x13a476641298f62 0x2524131812e8697 0x1994067412f8afa 0x1aac4228841106a))) (q (q (w 0x1b6c21e40cf8022 0x286c07d883f1066 0x32f42418651093e 0x199476685150a2e) (w 0x27c44248841106a 0x4435588450d4e 0x27c464980cf0f7e 0x174a067c0110d4e)) (q (w 0x23ac1b1c68f04d6 0x1a9c46c43d58c42 0x1454260813687db 0x2e2c0968410826f) (w 0x10942608465026e 0x199463085150a2e 0x1ac4598c50825b 0x128408881150196))))) (q (q (q (q (w 0x4b209bc2190f62 0x1a9c5c3412d873a 0x119465e8483093e 0x31843328b9107da) (w 0x71c03781f2873b 0x1bfc3a280fb0f62 0x286c2fd8ea707c2 0x127c13580511c22)) (q (w 0x19444a28c0d093a 0x2e2c7668cbd0906 0x318428a8517073a 0x33c230812d0cca) (w 0x14600885b30022 0x4402885b31925 0x238c606817680a3 0x286c31085bf072a))) (q (q (w 0x11a454240cf89d2 0x4b627485bf019e 0x5de00886ab1d65 0x71e00886a71c49) (w 0x127a1cac43d0fd9 0x1b6c24a84811cd2 0xd74096839501c6 0x31841e68ebb1636)) (q (w 0x5dc0e3815d0112 0x44353803102c6 0x15a429c412d80a2 0x11a40678ef70a42) (w 0x136433b85110f7e 0x71c0ae812d097a 0xf343538c610112 0x144008816302ee)))) (q (q (q (w 0x443538ae70062 0xf5c24d8ac28063 0x190416b880480a3 0x14842b483e8819f) (w 0x2a2c53b412d87ae 0x31ea0bbc2bd0c5a 0x130455e41c78d56 0x1a5216bc5170a2a)) (q (w 0x1aac634439586ee 0x35321f4c5a7073b 0x1854231845918ea 0x15d435582a9073a) (w 0x35943f043ed8b4e 0x1ee222ccae7084b 0x15f675a84ab9832 0x15f2255c1630955))) (q (q (w 0x30643e745959b5a 0x111c241835e8b67 0x145c28a8c93093e 0x218c27580ff1402) (w 0x16542d9857d05ce 0x33435e457d8cca 0x574255459581aa 0x21622bec57d0b67)) (q (w 0x13045be45b78f4a 0x145464984a3088e 0x11ac77c45d38a2e 0x1b0c03985d319d6) (w 0x9406586b50d66 0x1e9460c87c08ba7 0x32411a85b70ba6 0x7943328111022a))))))) (q (q (q (q (q (q (w 0x16cc07d82e710c6 0x28322bec0310afa 0x145c28a8c930906 0x2b9c04484a3093e) (w 0x44408a8235004a 0xb9c431866501f6 0x35465145b78afa 0x14c227854918a2)) (q (w 0x17ec48887f68bf7 0x128c20c803103ca 0x2e440ac45fb81f6 0x24ac0e241598cca) (w 0x2444227854907aa 0xc40f285fb02b2 0x128c029849f02ba 0x1d0c37f415981f6))) (q (q (w 0x286c0e283e107ab 0x18840ac87f717da 0x128c24f826300a6 0xc40f28cad191a) (w 0x16dc0ae80fb0afa 0x20120acc57d15ce 0x254466f457d81ce 0x1aac1548579129e)) (q (w 0xf3420143ed87da 0x2f7c1a745b78aee 0x191415e830f06c2 0x189424b854a869f) (w 0x18ce18785368bf7 0x195621e86a71361 0x19f64848e691031 0x45424280d50d81)))) (q (q (q (w 0x1a06630849f0222 0xc44353893b1ce5 0x1a1c07480f515ea 0xf6c34046a18c8a) (w 0x11bc33e86a10946 0x145425e86550bea 0x56401881e50a2e 0xb142be4655887a)) (q (w 0x24ec5388489143a 0x39cc6db887b111e 0xe1470a838d180a 0x191418886a71832) (w 0x19544258d710ffe 0x10f40ac80310d0e 0xaa45ce84da871b 0x2de47668ea3129e))) (q (q (w 0x1994401887710e6 0x145425e808918c2 0x15f63ed83ec89b7 0x13d447783d91979) (w 0x118c2be46559b5a 0x14546498655097a 0x199463080890a2e 0xc40ac838d09b6)) (q (w 0x145464986550fe6 0x31841c680890a2e 0x303438444db8cca 0x1fdc09785bf0e4e) (w 0x324c32a84db08ca 0x318404485170a2a 0x136e1c681590cca 0x145423184bd07d9))))) (q (q (q (q (w 0x56442580310a2e 0x48442e43ed8ffe 0x212c430831107da 0x564018838d09b6) (w 0x1fb43508cae871b 0xc460c81c70f9a 0x1fb20e3c15910da 0x71c4678ecd01ae)) (q (w 0x221428b85151926 0x19941c688c710ae 0x121458340d7887a 0x128c01280490ba6) (w 0x318408a8111093e 0x27440c78432838f 0x137c0ac8424871b 0x35e06b8ae709d6))) (q (q (w 0xb1c1f6ce69038d 0x199401881e501ae 0x251c7448a7c884b 0x1094322830f14ea) (w 0x79433281c701d2 0xc40ac80d7058e 0xc0c6f589a6838f 0xd3c322830f057a)) (q (w 0x71c410886f1bba 0x71e06b81590062 0x200c4a786b70555 0x5b457283570626) (w 0x2de41ab891b007a 0x564018866510e6 0x1aac091403d81ae 0x373c155c3571cca)))) (q (q (q (w 0xc406b84258cca 0x5dc49b868289b7 0x60446087890a3a 0x39945b98db501ba) (w 0x136c1ab8b650f76 0x24bc1878515097a 0x199401e8dcf0062 0x3074097403d81ae)) (q (w 0x1f0c2df82d70e5e 0xc443b83130a6e 0x71c01e80d702b2 0x12421986c0825f) (w 0x48408784a3118a 0x11bc24f8625090a 0x1a0c0e78e0e821f 0x43c0748a770602))) (q (q (w 0x36d406480dd0302 0x2d943dd8e6516e6 0x17d40e381e506ae 0xc406b892f061e) (w 0xf428a84bd0a2e 0x35c332812f1b9e 0x116201ec1c70112 0x15dc4af410f89be)) (q (w 0x43e275810e825f 0xf66398159007a 0x5de01380290a5d 0x794163886f07d9) (w 0x56401880d70cca 0x5d20e3c15913be 0x5d63328dcf069e 0x3d425184f51df5)))))) (q (q (q (q (q (w 0x1e4c02087ed1d9a 0x231c4678b6501ba 0x35c01e8175125e 0x19946e78e630062) (w 0x43c0e380d70062 0x5643f0403d82b2 0xf206bc03d02ba 0x29443e9410f8b66)) (q (w 0x1fca0bac1551892 0xc440ba835d1286 0x5740b1803102aa 0x1f5a0bac0d7007a) (w 0x26a20e3c35d0242 0x4841a7c7b715ea 0x43c0ba8311038e 0x58c0aa81590062))) (q (q (w 0x35c01e816702ba 0xd74188834e821f 0x55427484ab0fae 0x5d408787ec82eb) (w 0x58c0ac8031087a 0x35c01e816702ba 0x43c31987b8821f 0xf40b1815d01ae)) (q (w 0x30dc4aa40318062 0x3a440fc830a807b 0x1a0a06bc63d0c5e 0x43e31a8c77102a) (w 0x566756819d0879 0x16fc0bacc1d0fd1 0xc41a7cd69038f 0x118401888b50022)))) (q (q (q (w 0x10ce6d887f687db 0xfb601883ed115d 0x98c666818d1811 0x30344a48b1107b6) (w 0x13f444b8ad3144a 0x11662f4851d0b7e 0x21a43f48ba11171 0xaae40982ab1b2e)) (q (w 0x19ec1fb8c8110d1 0x34c2bc84750c3a 0xfe43e482ab10a6 0x204c154807509b2) (w 0x1d601886ab07da 0x16fc05485fb07e5 0x36b474789568557 0x1a1c60c87c901a6))) (q (q (w 0xfde67980311162 0x33cc1fb82ab1171 0x147470280310562 0x1e944e58d8c8557) (w 0x125c34582e888c3 0x2a45698c23144a 0x214c23088b90b7e 0x204c0f280fb0556)) (q (w 0x1fa2054c51d0062 0x2ab418142ab88b2 0x214c1ab82bd1cca 0x16fc51281af0556) (w 0x21a4188888f1172 0x21f41f681e50152 0x22b445a88131162 0x22d41a780750062))))) (q (q (q (q (w 0x29ea03ac0750062 0x11ec00a40a98476 0xf6c25142ab88ea 0x121456642e981f2) (w 0x11666378890869f 0xbae50b82eb0aa5 0xaa41ce8c7908f1 0x11e62ba85a70d56)) (q (w 0x24442a3849707e5 0xfdc45c85bf05d6 0x33cc15882f1037a 0x293a175c03101f6) (w 0xc445c8d691c2a 0x22d41758869038e 0x4ba175c03108f2 0x6741ab831314ca))) (q (q (w 0x1d401882eb10a6 0x1d601888af07da 0x3732175c1570229 0x1fa45d08db10192) (w 0x35a421e81c10f92 0x1d433280110d56 0x35a423041c18062 0x3ec0a788131172)) (q (w 0x70421e8e6310d2 0x706018881300ea 0x4ea1f6c43d00e9 0x4ee31d86310ae2) (w 0x74418786470fe1 0x33441f3847687e7 0x122c24483c100b6 0x35fc1fa405b8c62)))) (q (q (q (w 0x169c45a8d690b6a 0x21a46fa81550cf2 0x33c06482d90c8e 0x252c3d4805b100a) (w 0x20ec45a86770cea 0x6040bc80310022 0x14e42d3898502b2 0x69c2908569079a)) (q (w 0x70403a8ead07da 0xc635c870e8023 0x16e329836d0d25 0x2ec42ad8455046d) (w 0x33dc31a865d0cbe 0xe1435485d917fe 0x22f40c48b5a80eb 0xfb60ae811082b3))) (q (q (w 0x15321fbc0e514dd 0x44222ac5830b02 0x2f120a4c1470292 0x112476c44618362) (w 0x2adc178447797ba 0xac406680d508c2 0x156c03281dc88f3 0x3c435e41dd8aba)) (q (w 0x2744255c41101d6 0x14de188893a89b7 0x8da2a9c0650615 0x203a2becdc5173e) (w 0x2abc0f945b38022 0x15940bd890e8b6b 0xddc6e945d38a42 0x18ce0388ad48bf7)))))))) (q (q (q (q (q (q (w 0x1a5232ac3411651 0x44233ac4ed0b8a 0x1042012c115004a 0x19468346778b12) (w 0xcf473e46799932 0x19f612081ee8cf7 0x1542340c4bf0821 0x2e4c08a80470092)) (q (w 0x32476f8bba8d07 0x12f428489c28d43 0xc9c69582f08d6f 0x358c120864f0c9a) (w 0x1adc3398aa70cda 0x19b2193c60b08ca 0x125235bc6731b1e 0x5ac35b84bd0402))) (q (q (w 0x181c130828906aa 0xecc3b983270bfe 0x7043bd82c703ca 0x8601080370eee) (w 0x70638687810b49 0x32e2100c4691589 0x17fa35bc64f0c9a 0x2ec08246cb9a06)) (q (w 0xc4c5018e008dfb 0x1c7601b88388e33 0x44428476990a2 0x1e761548e2a8f33) (w 0x61459a823f03dd 0x1e96262866c8f3f 0x19ca280c90b0a01 0x1a9452f47ab897a)))) (q (q (q (w 0x113449047b38cae 0x1c8e39183448f77 0x5fc0bc857312bd 0x1ffc5dd82e28f83) (w 0x5fc0bc8a0a8fa3 0x145a3ecc53b0b72 0x89c3ec47f182ba 0xa3a3ecc17f02f2)) (q (w 0x205613080318062 0x164419b86070bfe 0x24842c387d09033 0x19b419984c9098a) (w 0x5e400c817d0cde 0x1e8a3e8c8211012 0x443c7483386da 0x15345ea854a908b))) (q (q (w 0x13245db82e2909f 0x21b60bc817d0ce6 0x16cc41585910192 0x220c19982e29107) (w 0x3240bc817d0ffe 0x2216675849e9107 0x1cec39b880f0f62 0x14ac2628625078e)) (q (w 0x20844048aa70a5e 0x1cdc07c8884911f 0x131473f83c7101e 0x2e6452186730c42) (w 0x354066888f059a 0x208440485911106 0x2efa441c5b31056 0x22cc2088885897e))))) (q (q (q (q (w 0x10fc402848111c6 0x14fc2c785b9084e 0x3ab41e6880f0f26 0x7411380d5019a) (w 0x5fc0bc80190026 0x32441588211012 0x19cc2648bb6911f 0x5fc1e6853f0b1e)) (q (w 0x5f417183331056 0x223c3ff889782f2 0x17d40648883102e 0x4dc40748838b66) (w 0x18843268465157a 0x13240b1866d0a32 0x225c29f8bbb0b1e 0x1f642bb8775079a))) (q (q (w 0x20240bf81790bea 0x4c2d9882b1042 0x25e209bc019003a 0x2bd46a9864501d2) (w 0x2441786490c42 0x5ec0be8a6b0cda 0x7400c80130f22 0x188c33482d08fb3)) (q (w 0x119414187d08cd3 0xcbc68185ff0c02 0x344c3ec84bf0cd2 0x109c2f78587101e) (w 0x14fc2c785b90826 0x4bc1e687930eea 0x5e411385f51d5a 0x20ac404822d02fe)))) (q (q (q (w 0x4dc40388830b66 0x205c00c801d0026 0xb8c199886c826f 0x20ba113c17902fa) (w 0x1e44535830d14b2 0x89c5dd86a10992 0x4c01b817b02fa 0x20dc3ff8019003a)) (q (w 0x4dc2c885230eea 0x4c2d9882b1106 0x1c2a0bec019003a 0x14740c683371c0a) (w 0x1e443c9891d12ae 0xc4c1888571100e 0xa9c3638209041a 0x5ec0bc879b00e6))) (q (q (w 0x220c2d9882b1042 0x6400e8013026e 0x89e033817d03ca 0x442116c0eb1b35) (w 0x8b4003822702ce 0x220c11681131106 0x2a042b8881a845b 0xa9c0238049041a)) (q (w 0x59c033879b0d82 0x4c00e81110226 0x20240bd81790032 0x12fc57645ef83ca) (w 0x162460385170bfe 0x42c35e822708de 0x17bc4108809008a 0x20ac2c8817d045a)))))) (w 0x5f644181370b66 0x89e08b815d1b35 0xbec88302fa 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,53332488675359),(6,1805979735667294212),(8,2072663),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,1397782614416887795791987850654474511790673387407060205590),(18,2147663877),(24,32038674262801896899411984),(27,1026920227353051177),(30,633898146602654621227401158792),(40,70125372265940914912419872),(45,69825297080375),(58,77078097884011944035672226),(64,495452587550908438),(66,8117414157133615865989),(68,17046528094),(72,6510264353),(73,139650796011693),(74,1076416939481702422),(83,62870636581021727692275848),(84,4685981960860659458085),(86,9445881516150992003248),(90,563017030409265229),(99,7748447747163028619411),(103,619044377030223157378940313765),(107,8375677594009993519254),(108,9408947493957323702462),(126,47832917008403),(128,391843407506776071),(135,76473265976266161054457892),(144,55617339782623201728381015),(145,9445818437715709305001),(148,15089828503949330661380),(149,508963389318750249),(150,1071983720276615239),(151,125909249368228),(155,89617781784673),(156,1338775222962880103470760982626308),(157,127007754363015),(159,66498963579883003948712076),(164,52231030431764),(165,1807992606000289103894),(167,69825431527479),(172,125351506649129),(175,85771571437601),(178,1436706559140151340),(183,8560320698774741164228),(184,140204713033911),(185,51682885427238),(186,69826371125335),(187,59380405968901),(190,89617781760004),(200,10773132750418941878276),(201,10773348923201055662084),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(224,307042076882518952194490089516),(225,10847144912193109426215),(226,10847144907794660253702),(227,572019281996021847),(238,609138438975003871658447847592),(239,1035923583082487942),(240,508960089374457885),(241,1035927981531652230),(253,1153022671489073213),(254,62129789706317),(256,508967237811183693),(257,70126220757660545743331415),(259,3911173669917072728105),(267,8781695141208258961583),(268,22542136090629),(271,224307217989731),(273,1806001728584532012),(275,89616707387400),(277,391843405627465735),(280,68726725271643),(281,8412562077158187901096),(282,47832446869511),(283,102266259734690),(306,30239925592079),(312,860289795288826018),(313,1080995317645164721),(320,14610298719827592028177),(323,1139543212245418148),(329,9076653871010986516646),(336,8523251547150365376647),(338,77380587593332631719485585),(341,132505782591621),(357,3726683693039764267029),(363,1010193228122421062063626649629),(365,22542136016913),(372,56631157776391),(373,17044376567816),(381,29139809861637),(384,855785096552431766),(388,213861857525859),(403,17905045482608213010780017523983624842117481160726),(405,571996610207115187458072174742),(406,1108009767241474203),(407,563017031214342189),(417,30238717501460),(421,572010484829118496),(422,1139537711398051893),(423,6308945939),(424,38387158331941710465400836),(428,631422266376491896438263136413),(431,307041169708493860410606764060),(433,906210496653181138927253831743),(434,55529833930793),(435,1135011022027219100),(448,140200551743650),(452,1148522920622260386),(453,9445881510650212442287),(454,454917441991213061),(455,1010196855158174857030877593632),(457,262474118076930293647676858374),(458,572017632124198943),(459,1827021),(462,9335137998565172445353),(464,549493036447842323),(473,80273342496835),(477,216060880781411),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,178125984538628),(489,125908712800453),(490,2679079),(494,1468229559387799623),(495,1468220762757849094),(496,1468229558850871302),(500,9335137996365947863209),(501,126457663250566),(502,53328394502164),(503,1062975419496824969),(505,1040435979809628329),(506,8560329651539981877303),(507,1031425481885761669),(508,139103053660256),(520,15053020595190753755202),(522,923326993851793540),(524,51682885427219),(525,932334193106534532),(527,563017031214809165),(528,986377388634980484),(529,8275532637455916043283586448203842),(530,1139543209158287529),(537,1143983580423364628),(542,139103724535895),(544,138554573168781),(554,7181492262),(555,1153061706366836926),(556,131949919002691),(560,2150098843603716459575852614696964),(571,463918595811434566),(572,8052379075887457752606388582162453),(579,1751949738842415122),(588,3726584609449915523078),(597,262470492037476332791379714052),(600,9408947495606255190178),(611,1143983581094969431),(621,17614096554156082120614525744091160584),(626,9408924967160140701858),(631,436893149621911583),(634,6107619359),(640,2150173131189928875084353894891550),(641,2555846082366163931527589801771038),(642,119860593524822),(655,1639378441399312433),(664,53332622835729),(666,9408965512754819350718),(667,855784546259771542),(679,15301697604),(681,74356280566225577106915463),(682,262470492332655769768214151186),(684,131404995559591),(687,1071984270166769830),(689,8523422683936004055175),(701,67627347927078),(702,609136321657502892105049325718),(707,68726724976693),(708,563003284902903825),(709,1010191112170186332089059213378),(710,56630687752199),(714,1842008535035191302),(720,13429734148748914294828),(721,13429788193594314162220),(722,13429788191944442740780),(726,132503433453731),(729,2072739),(730,17614360195764927819169330526232313860),(731,1031438677166071944),(732,1135039063399170220),(733,1135037413527748780),(741,572024229798355023),(745,609138438938101360918879723692),(746,13503584177088541343790),(747,13503584176538181550126),(749,1108018014988288207),(754,15089828501748629823497),(756,508963389520404559),(758,1144046262788341934),(760,1144046262788145326),(761,1144045712428351662),(765,572024230469034015),(769,14499546197790021615643),(773,68726255394893),(776,1148557008704086178),(793,22542068924433),(810,311998672742772290377430056989),(817,1144052860663341242),(819,4612240016713468903485),(820,563017579627978772),(826,572019281593229374),(827,8275532635339816171544027934752785),(828,1148550411634647175),(829,562979093835259945),(830,274745968568901670),(832,1010196854899879905402200621122),(833,463926293533294599),(844,77380661420849021262028934),(846,1153061709118423223),(847,1153061708313116862),(848,6678392464701125222455),(855,1751936540138848260),(856,56631426015279),(857,1769950938648330244),(858,1787965337157812228),(859,37783470270965980770877486),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,9224412492627606724791),(864,19948751844240868136501252),(866,3252489),(867,3318025),(868,3350793),(869,2292179711394285029385142635282476),(870,3219725),(872,3186959),(874,9408947495607328972962),(875,56631627382820),(876,3186967),(877,12282405021),(878,3350807),(879,3219739),(882,3318043),(883,3350811),(887,3219749),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(894,10134659206),(896,3350823),(897,1769972931565568044),(898,14352044320389790793794),(899,1783483730447679532),(900,14499618272979467206722),(901,1819512527466643500),(902,1842030525603495980),(906,3285297),(908,815247201408401556),(910,1026920232117870678),(913,15089995132187204485148),(914,140204712960173),(919,3350847),(920,47833453936695),(922,508950742452011053),(923,3252549),(924,3318085),(926,3187015),(928,3252551),(929,3318087),(931,14794766178158820032578),(932,14942340130748496445506),(933,14610298737421724516418),(934,1824007332880343058),(935,1787978535861379090),(936,1801489334743490578),(940,3318097),(942,8892371076208741654664),(943,27204004155144888637243396),(944,15053034108739421585474),(945,3187055),(946,3219821),(948,1026913080527470644),(949,3318109),(951,8117513257767505510534),(952,88859848212345678522023959),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(957,1134987379439861884),(958,3285357),(961,1143994578694602878),(964,1080944183911415920),(967,80273342496854),(968,819735405523927094),(969,1035908187637710950),(972,16980017204),(973,657604719426961424),(974,1085495065894527139),(975,463926289976598566),(977,69826370846779),(978,563017030879158349),(981,121504424362044),(984,1842020080779714564),(985,1148557009375502524),(989,2150170653798176453410861072367660),(992,16175112355),(994,80273342496864),(1010,80273342496798),(1016,53332622835743),(1020,307042076661112988414421516332),(1022,9408924946269285400736),(1024,1153025970560958525),(1026,125908847050900),(1027,810728206269186100),(1029,54429382639636),(1030,463926293466570784),(1032,68726255132717),(1034,33551602465285305398525968),(1036,20771479608898339810079579532360482832),(1038,572010485164728352),(1039,47831507533831),(1041,47831507435527),(1042,1823994134915096582),(1044,1148550408412930208),(1046,981897982156251301),(1049,69826370822199),(1051,486444288650321940),(1057,319781964573900807),(1058,139098019905668),(1063,12027772588649064611918),(1069,12027736546106338050089),(1073,1491011),(1074,454900949786730537),(1080,62128782958640),(1085,14967087310),(1087,2150098844208105591415721020260358),(1089,89617781760021),(1090,68726725288027),(1091,8560329705973257527462),(1093,47830903545876),(1094,32989308690452),(1097,218258158952452),(1101,77075810226508334890238102),(1106,571983915489803958286568579094),(1113,123616465476733269268643844),(1119,563012081197621296),(1124,441403896880578610),(1129,463926292795170823),(1131,572025878461669447),(1133,572025877991931983),(1137,463924093772251215),(1138,69827377741886),(1139,55531914371117),(1140,6383316631413488566420),(1141,69825297276990),(1142,8523332619641111781512),(1143,53332152991775),(1144,463909248217432086),(1147,572025879736934462),(1148,572008833883758614),(1149,51682885394454),(1150,34088551882774),(1151,120960373399685),(1153,69827377725500),(1154,436896996302069777),(1155,60480052568134),(1156,140204712886460),(1158,140204712886453),(1160,572017632124526614),(1162,463901001410486280),(1163,1112492474403037332),(1164,102266461036706),(1166,30240126828564),(1167,9445872508951536042172),(1168,262470492037476332793191841836),(1169,9408979020804116955332),(1170,103366442524819),(1171,896315842521899142),(1172,9445818437715709329577),(1176,2150190453584401461496005454520324),(1177,32039854985043497856811012),(1180,423386198426525717),(1181,7010591510958125162646),(1182,8449599681043237249172),(1183,8560127020898335375496),(1184,454892702778163205),(1186,69825498669118),(1187,1148519070989205558),(1189,62125158727697),(1190,1144045712428294318),(1191,9445872508950931685538),(1194,1085468676608802952),(1195,32989040254996),(1196,121504424476732),(1197,70124486754715918436475046),(1198,454896551270432809),(1199,127558718603428),(1201,68725651243059),(1202,572010484829143110),(1203,2271904730338006202848682145497134),(1204,34088551882790),(1206,30239925518367),(1207,56627600588807),(1208,76171182117838041390874820),(1209,130300517498940),(1210,454892702644117542),(1211,115461875015701),(1213,563012082606932016),(1214,32989040255012),(1216,563012082606768164),(1217,6235666084640703561780),(1218,1139538264443338957),(1219,572010484358971423),(1222,16912310364),(1223,1148555905367113890),(1224,572010484829044791),(1225,30240126844950),(1226,563017031214399533),(1227,508960090515308561),(1228,114905475416096),(1230,252569087675446006927650267140),(1231,22542136033297),(1232,100064081739863),(1233,563017029805252677),(1234,631419546256495266526410383522),(1235,846777897297813668),(1236,7010609525905987731601),(1237,56628540219439),(1238,9408965512754617892927),(1239,4612194984565687418948),(1241,9194176532),(1242,828761849185280148),(1243,51683154124822),(1244,463904850170945567),(1246,53332622934045),(1247,47834259308599),(1250,122602056810528),(1251,79170608898057),(1252,30239321489415),(1253,10805747734),(1256,29139205685253),(1258,8523620447),(1259,391851654179504150),(1260,463918595073040425),(1261,1044961022799282309),(1264,563000534983155732),(1265,98410317651988),(1266,1134975282328625239),(1267,68723033915421),(1268,572010485164728400),(1269,572010484829044787),(1271,8117513256110117003314),(1272,1144006670839177256),(1273,1126035161940942995),(1274,810701265079681076),(1275,98962556485665),(1277,2990417),(1278,436899747228540957),(1279,563017031214735452),(1281,103915996954786),(1282,1153061699789250623),(1283,572025879535558743),(1284,572024230469419055),(1287,59380406312996),(1288,77378189259870929595662481),(1289,9445818464106941358256),(1290,60480052420678),(1291,495452589698629654),(1292,69825095983126),(1293,572024230469492830),(1294,1237125),(1296,103915996954748),(1297,103915527094429),(1298,60480052568102),(1299,4501496501875354517541),(1300,572025878662602781),(1301,9076694401758298259591),(1302,55617266090229096805867612),(1303,1144046262788087982),(1304,314470321470415540720478142508),(1305,727939572700690847966047551493),(1306,125906632220841),(1307,495452588557656105),(1308,391845606865674271),(1309,15944260919304),(1310,3800452665381587591190),(1311,77378041681410892001181853),(1312,69827377872990),(1313,563017031214735420),(1314,609136323133165828765366542398),(1315,5839044627),(1316,1144052852139483223),(1317,139654889177183),(1318,8560329651540653170743),(1321,9076843046387409543207),(1322,8523251547150365376687),(1323,33539064520742),(1324,1148519072331612326),(1325,6936804533563976507539),(1326,47832446959624),(1328,572025877991768095),(1329,572025879736934494),(1330,1022420481855627428),(1331,1022418282630906004),(1332,1085495069048594558),(1333,69827377856604),(1335,8449437547608159715461),(1336,9076874545743393079471),(1337,77380661434325732129390767),(1340,55617339886213690410459230),(1341,572019282331623472),(1343,66497856797758229383905413),(1344,56631627399206),(1345,1026940575633997924),(1347,140200014946454),(1348,463904850170945558),(1350,1085495068914893005),(1351,139100905914530),(1353,9445881518900173586611),(1354,69827377872958),(1355,77380661380303427321823394),(1356,9408965501757622247602),(1359,4612194980714644938793),(1360,7047444454062500708488),(1361,846777897163571333),(1362,69827176046639),(1363,563009333827960868),(1364,508960090381459488),(1365,1080994217999442085),(1367,2150190453584585897409895756611588),(1369,633901773084911518939671339176),(1370,102266460979345),(1371,1787965339640979460),(1372,828759099197349949),(1373,1153054011261837488),(1374,123314603042287727034376258),(1375,69826371133531),(1376,8275537589216073184804686313168962),(1379,342311506978865158),(1380,88521222373392),(1383,436899747496984607),(1384,572010485164269597),(1387,69822679752751),(1389,391858250309730311),(1391,212945636025492529259076435972),(1392,47832447107091),(1393,563012082607079492),(1394,121502545199136),(1395,17046446175),(1396,571987392802971689),(1397,4161200147),(1399,572010485097168925),(1400,423386199231832085),(1402,105011816611870),(1403,103366375415972),(1404,53329065574417),(1405,119688342114800850189107244),(1406,9297861628024106696736),(1407,77380587498728999716487330),(1409,138553766846531),(1411,19949194611137382822494212),(1412,463924642386993193),(1415,7637744768020833730696),(1416,69825297080351),(1417,7584178256),(1418,563009333559263261),(1419,56631425687559),(1420,34088551858207),(1422,16912310332),(1423,572025879736918076),(1424,274855635860932423614562992156),(1425,37782916774036839080493084),(1426,140204713017532),(1427,76171181919654915889037472),(1428,38085074311364760144543774),(1429,563003834994483255),(1430,138546787393569),(1432,8389484636),(1434,59380540940324),(1436,68725651243067),(1437,68725651234845),(1438,54432134520854),(1439,9999482888),(1440,22542538678277),(1441,563012082741321764),(1443,4058770141607484596265),(1444,486444287844851717),(1445,262472305868950137102397882384),(1446,277330608654923736974124138512),(1449,342311506240749574),(1450,103366375415956),(1451,9297861653862831333392),(1454,122408425186410819356295234),(1455,1134975279509536776),(1456,30239858483222),(1457,103915996545052),(1458,139100503318676),(1459,119688342092277903713206338),(1461,14462814841979846115358),(1462,77380661380308928101482672),(1463,59380540940356),(1464,1153061709319864501),(1465,139100503318692),(1466,906210194089666827543604756526),(1467,9445881487010645278889),(1469,55531578957860),(1472,1107989974220185750),(1473,9076653868811761893542),(1474,29017208394613598147706884),(1477,8523702366),(1480,141295700902000),(1482,572024229395554336),(1483,139644487041056),(1484,563009333827764284),(1488,69824827285535),(1489,283753167957860360),(1491,9297974246605583335548),(1492,563012082606833700),(1493,26391030702085),(1495,277332120402588641210264829996),(1496,8892375605650314944687),(1497,132503634845858),(1500,262473513614020486333089488900),(1501,99515802632220),(1502,1080983771162443888),(1504,609136625549358428175966994566),(1508,77380661420849022000152751),(1509,1153061709319905485),(1512,5771812887),(1513,53332421533776),(1515,846776247694762153),(1516,463901001544548359),(1517,17614360195764928077450771906454241284),(1518,56631426162767),(1520,5172623582532897679568312717508646),(1521,68725651431484),(1522,62127776063527),(1523,756658070088245288),(1524,108313439436965),(1525,68725987065885),(1527,113261375840399),(1528,126458804101254),(1529,563012083211083824),(1531,122601385640006),(1533,7748515297857360601148),(1534,563012082606833724),(1535,1148550411634221218),(1536,1044961020786016365),(1537,77380144830940816776732848),(1538,1148557009711120574),(1539,62128917282833),(1541,72846230123373860933148820),(1542,69826371084375),(1543,68915560935102388437680260),(1544,120960977502356),(1545,572025879736918108),(1548,17114833053),(1550,69826371051551),(1551,77380661434329030999867565),(1552,563012082741321796),(1554,1035925232349929606),(1555,563003285842878496),(1556,5839020087),(1557,9224480049372071608498),(1558,53332488618013),(1559,29139205857302),(1560,53329870954518),(1561,67074706038837),(1562,9445881516150320775343),(1564,1148545463832297679),(1565,9445881521099398504670),(1566,69825498636355),(1567,441397847553171511),(1568,5839020054),(1569,463926291520200745),(1570,70126147096801536703266948),(1573,1085467027341361316),(1575,53332622934047),(1576,3763487110841554223108),(1577,14647165178680061501444),(1578,1044925280349356118),(1579,129757943210148),(1580,34088551882783),(1581,364809163479588879),(1582,69822679785503),(1583,122608030015634),(1585,1085497267938148548),(1586,77380144857964063808102545),(1587,62128917299217),(1589,2576128491667288936085707345477676),(1590,127008962322565),(1592,8523538499),(1595,124809335308436),(1598,69823915520293541906776200),(1599,1148557009375502556),(1601,53332152967199),(1602,262474118076966323544475885574),(1603,98967322140813),(1604,67),(1605,8523224517305122979973),(1606,423386197419933718),(1607,2150185501824502583400235148558340),(1608,846779546632364196),(1609,53332622811168),(1610,2576128490155799620174094440783916),(1611,8523251547150365376678),(1612,1148550411634647238),(1614,9408924972660920205478),(1616,887308094182588581),(1617,3763527634444456624148),(1618,88859848212345678522023942),(1619,1040457421293019305),(1621,423386197889835030),(1624,563017029805056045),(1625,563000534513369133),(1626,391858251249369095),(1627,1468229559052197894),(1628,309519165997544756919495245870),(1629,252559716987521837668862312452),(1630,2515281262251981717995589676318748),(1631,262463237744553761983627837444),(1632,9076626847213796319401),(1633,1652857348336697348),(1634,1026913079789002789),(1635,8892402627796626940069),(1636,9408668240540769599623),(1637,2028404386586195586886435954900998),(1638,262460819745340580137078677510),(1639,572017632325853246),(1640,119860593524832),(1641,262470492037476332790507159556),(1642,9445588753034396278929),(1643,60480052158502),(1644,495452587550883862),(1645,572013781216305199),(1646,454892702778335252),(1647,574473093752453557095543177385),(1648,262472305979671133941301526556),(1650,8707908163811694452869),(1651,572024230469533775),(1652,846777347407683748),(1653,119687567288493311217205314),(1654,77078245444448234050519202),(1655,990907379897245829),(1656,311994441502579288907440308268),(1657,47832917008437),(1658,69824827506719),(1660,9076870067985174806567),(1661,311994743918519647700338982956),(1662,1143984132729872446),(1664,68726724984891),(1666,463901001746030614),(1667,1148550411634647206),(1668,32040297760945562395926534),(1669,37480611392548597035008028),(1671,562982392705753108),(1672,14352066847183013888044),(1673,463918594066391081),(1674,9297974247153996890166),(1675,463922444504588329),(1676,74357498236005667501957255),(1677,342311508388257798),(1679,574473998380395573308752715798),(1680,609136019573626447386241253544),(1681,26391030841361),(1682,8486529186987659493429),(1683,69827377856572),(1684,4685972946511357853718),(1686,252559717282696764445979361284),(1687,1010193228196248572405989523504),(1688,21104030009139818081447655068085469228),(1689,9076626847213796294806),(1690,7181320242),(1691,279807395833728110513388732462),(1692,17614360195764928077464284904494039061),(1693,1148550411634393254),(1694,1031448572636012581),(1695,262463237744594295481530769412),(1696,810742502202318997),(1697,62129655373895),(1698,74357424264358147300638888),(1699,2150158270771006118239077111218180),(1700,68723436593188),(1701,123315119627687931564097602),(1703,69825297096763),(1704,436900846203625504),(1707,1153061709319880887),(1708,14610330271413866733609),(1709,4095636590559383044100),(1713,68726725247027),(1715,1107989974287311011),(1717,238715522013962260),(1718,495452588557590569),(1722,1112518865903722692),(1723,1085497268072390852),(1724,98530332310453589293457414),(1725,906210194089666827543739220009),(1726,815232902857408540),(1729,69827377356839),(1731,1135026966690889852),(1733,141304357847136),(1734,9445881483161414942880),(1736,6973693518111164391586),(1737,1085493419445690537),(1738,1085493417432424617),(1739,1148557009375109289),(1742,9445557217390704722077),(1743,67623992074276),(1744,563000534983155748),(1745,9445881440274957778999),(1746,4612194985664661921840),(1747,1040457421158785193),(1748,423386197420032007),(1749,17593662578695),(1750,47832312832029),(1751,17044376567828),(1752,47830836420628),(1754,1031427681043259561),(1756,77380661380311125580972207),(1758,140200014946327),(1759,454896551404675113),(1760,8744801638765108428936),(1761,77380587363622660297048226),(1762,105015642783906),(1763,508963388110798895),(1764,10847144917140509089798),(1765,8523251547150365376681),(1768,1031423831812882568),(1769,572024230469156911),(1770,490925348289396781),(1771,572019282331172911),(1772,9372031488361724780718),(1773,77380144641767090962055328),(1776,628947897750361596845895303334),(1777,17046683743),(1778,5111761501465224958596606862622853),(1779,9076626847213997441172),(1780,9076649365212134449314),(1782,4989928379747691980159077558444063),(1783,55617339998828423864926358),(1784,74357830281905344559308966),(1785,8560226112736332939399),(1786,47832447057940),(1788,7010609525906457469073),(1789,2150175607069896720337864199553028),(1790,572024230469533743),(1792,6936804533563708219540),(1793,572013783364001814),(1794,508963389318815791),(1796,572024227046481959),(1797,62129655373872),(1798,252559716987521837668862337028),(1801,132506520756388),(1802,1153061709319626935),(1803,262470492369526738817313333252),(1804,1112516666678870180),(1805,463924642386616327),(1806,1035927981732978822),(1807,38085074311364760010285086),(1808,2555846072391271383468504592400406),(1809,20937491084450417059085756914458673174),(1810,139646433239073),(1811,9445818463007429730480),(1812,1044949475913162761),(1814,38085074311364760144486430),(1815,262474421489161483201370275844),(1816,17614360195764928077432756408097587204),(1817,15089828501747421814793),(1818,37480611392548597034950684),(1819,37480611401557445557133340),(1821,65894242622850078675615876),(1822,60480052453383),(1826,1148557008569884834),(1828,9445881522749001294014),(1829,2292174748450383325177172637827076),(1830,53329065590801),(1831,454892702778236933),(1832,2150098844208105591414070947512326),(1837,1044961022799421573),(1838,9445872508951535780002),(1839,8892407130847169839230),(1845,77380587593330981109899426),(1847,62127776047141),(1848,5132071149981424160061995609325730),(1849,633902378470275652120437309614),(1850,20605326116852563957543899932555493420),(1852,22542136033287),(1853,9408884439714383716527),(1855,418872699906048006),(1858,508967235126427693),(1859,2150187984958800258231751212867623),(1861,238718270792957957),(1862,8560226107788530868359),(1864,1022421581367271574),(1865,124809201172684),(1867,631419546256306113692793381026),(1868,98531217871284160153518086),(1869,33551602663466231138934790),(1871,29139474219027),(1872,47830903455763),(1876,51682885648391),(1877,1067408640581115924),(1878,15504023716),(1882,391843407708028957),(1883,6442721309),(1884,756683908074176532),(1886,77378041681410892001157265),(1897,995365343147515936),(1898,950363987329343654),(1899,3800452665381587591199),(1902,574459795568419781225953370268),(1903,436896996301971476),(1907,4787215711312213245700121644335272),(1919,69825431593047),(1922,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16440be8177044d 0x16cc4158883026e 0x63c5078940826f 0x120c2798ea882ef) (w 0x34c06684cd0d76 0x204a0bec76b01aa 0x165c3364137826e 0x8b60ae87e4844f)) (q (w 0x20da2f7c741109d 0x243f2476b8b22 0x4ac3c947d1897a 0x25c435a85690e0e) (w 0x2a0c06a80cd15b6 0x32cc169861f0c42 0x12f46b1866d154e 0xecc3b983c30bea))) (q (q (w 0x443bd8587077a 0x108420a841b0a0a 0x2b6c5a947d9826e 0x14ac21780cd0c4a) (w 0x1ddc5d4876b154e 0x1dec1e087d9100a 0x106c21085050022 0x20123ecc137082a)) (q (w 0x6243e8ca830fa2 0x106c2828cd10782 0x202609b8421082a 0x20243ec85910fa1) (w 0x443bd8cd10782 0x105420d84210a0a 0x26405347d1826e 0x14fc11282490133)))) (q (q (q (w 0x89404c40a79dce 0x100405385b9049a 0x1e6c541897107fa 0x124c0738af90ed6) (w 0x443bd87d10192 0xf0c2fa81e519a2 0x108428283c1077a 0xb1c09b84150836)) (q (w 0x59c4d984028133 0x2052053c79b08fe 0x118c2ff86071022 0x29c04d807d0806) (w 0xefc1de87730bea 0x16442c38cd10eea 0x106c28280110ef6 0x29e09b8421082a))) (q (q (w 0x44434180ef0d81 0x8b4073c51d022e 0x5dc66883b30136 0x1dd405385710f26) (w 0x443bd85910132 0x108420a841b0a0a 0x139c490409b826e 0x12fc142828b014f)) (q (w 0x301c2c486070a2e 0x29a0bbc16708de 0x145c13084c5097e 0x29e2ff86070a32) (w 0x2b1c36080cd01cd 0x14745b78683071a 0x118c23488ed0f26 0x1e6c03e83bf077a))))) (q (q (q (q (w 0x1dec2c8858702ee 0x1dcc1d985050022 0x4dc20a841b0842 0x29a073c0990eea) (w 0x1dcc07386071022 0x1dec2c885870766 0x105420d85050022 0x367a053c1370842)) (q (w 0x39e197833d031a 0x143c3138819059d 0x39c2c88aa70a56 0x19a42858af0845b) (w 0x164452186730c42 0xa2c166809a8517 0x5dc3cd80a7045a 0x443bd85910b0e))) (q (q (w 0x14141d9877319a2 0x4dc20a841b0842 0x15dc4b8409b8132 0x17d404d8a830022) (w 0x108428283bd0786 0x1dd409b84150836 0x2eec24a40998132 0x1bb204dc4bd0992)) (q (w 0x64417785ff1a22 0x100c01780fb08c6 0x187c6748ae30f22 0x604199831d0482) (w 0x2a9c33989ff1ac6 0x17d44b887770b22 0x1e6c03e81e5077e 0x33441e0809b180e)))) (q (q (q (w 0xef404c88070ee6 0x1414008877b0786 0x4dc20a841b0842 0x1bb470286b8814f) (w 0xccc67481910f22 0x604327802f11ce 0x27fc5b7851d0ce6 0x1ddc3c98591154e)) (q (w 0x26c05385770ae2 0x1dec0f283c119a2 0x106c28283bd0022 0x1dcc09b8421082a) (w 0x1372053c099100e 0x4dc20a84210db6 0x1e443328099100e 0x11942708e1682ef))) (q (q (w 0x146428a81e10222 0x3245dd81630432 0x1dcc0bb880519a2 0x26440383c10766) (w 0x108428280a70eea 0x5de09b84150836 0xadc6b185c31971 0xf641788cd909c2)) (q (w 0x33444ec80fb02e6 0x15a43c98177036e 0xecc1e185f512e2 0x141405387750cca) (w 0x10841de841b082a 0x30b40104177826e 0x1dcc35080fb064e 0x5dc3bb85910766)))))) (q (q (q (q (q (w 0x1dd46688c070f36 0x141404c8807014e 0x10841de841b082a 0xaf454c4021826e) (w 0x29c0108790814f 0x27fc53586490f06 0xf0c0bb87770b22 0x26440381370782)) (q (w 0x8404d8cd08043 0x106c21083c1077a 0x2644038137082a 0x84008877a8043) (w 0x105420d84210a0a 0x37f44904021826e 0x132c26183390682 0x120c118849c8133))) (q (q (w 0x5de31084a0814f 0x8b615e830d14dd 0x100a0b7c16f12e1 0x94c21c81a9006a) (w 0x19ba145c9710a72 0xc763868cb90682 0xc9e15e830d1991 0x29ac67380991485)) (q (w 0x1aca04cc5910c96 0x33cc58343b3819a 0x3f6173886301fa 0xff65de80150041) (w 0x22aa200c96312b9 0x131428c4415898e 0x397c23a8cc68843 0x1324004447f905a)))) (q (q (q (w 0x1a865a188e08cd3 0x1dd6069833f05a9 0x288a3bbc16b161d 0x60448e42998532) (w 0x1e4e0668cba8f23 0x238446f89811189 0x1f6671288b88fa3 0x202626b84d30029)) (q (w 0x204646286d7119d 0x33ea350c6a111bd 0x14742a8890704ce 0x24940e78782902b) (w 0x20bc6f48303102f 0x19c4aa4819857a 0xbfc0ab86a1022a 0xfcc40c87f7119e))) (q (q (w 0x6540cd88c51b8a 0x440c0882f033a 0x1b6c3eb830d01d2 0x36c40648c0e9033) (w 0xc3415e87f7143a 0x22ac40c86db0fae 0x12f45cb88b89033 0x20b62458821900a)) (q (w 0x18418186311041 0x36c4064882d0f06 0x69c6e287f702ae 0xaf441788190346) (w 0x22ac36d87d7061a 0x12f400488b89033 0x20b624588051043 0x1e0a436c521110d))))) (q (q (q (q (w 0x37140318dcb0186 0x20bc0cc8311194e 0x2ec060813c8187 0x15c02e80a48183) (w 0x1edc0b580c10f06 0x6a4319824904a2 0x36b43eb80c31092 0x4f643080e90fee)) (q (w 0x944052877717dd 0x26a2052c2250492 0x2946e281a90622 0x28743fb815b0f6e) (w 0x444089815500ce 0x1dd43eb80e9105e 0x22ac00888e110c2 0xaa435640a58302))) (q (q (w 0xc446e28d9d074e 0x162471788ee8eef 0x5540b588b90f6e 0x6a409e88cf0eee) (w 0x1f5c46c882f035a 0x60400888e10eea 0x4f643087f709ea 0x1ad428b84470e95)) (q (w 0x1a4573858911de 0x5ac08a88b90f6e 0x13d444c88d902aa 0x4923bbc8ab0fee) (w 0x23a406081430972 0x4f411482510eee 0x23843ba87d701d2 0x3240c088ab0022)))) (q (q (q (w 0x218405280d5019a 0xf6c73f40a5943a 0x372c46788111b42 0xabc16a819f0622) (w 0x4960c082cf056a 0x4f66d087610cdd 0x4944248adb0d7a 0xad447d84a1089a)) (q (w 0x226416786230c52 0x22ac00888e10302 0x3714199886101d2 0x20bc40c80a5049e) (w 0x113409e41258046 0x23ec06a84a11166 0xb543118629056a 0x30c467813d859e))) (q (q (w 0x93c09281ad0352 0x206443080a50666 0x23840c0889901d2 0x54a052c8ab0022) (w 0x1edc07a851718b6 0x5543fb8ae706d2 0x22ac6ce83a91d7a 0xc4441788b90552)) (q (w 0x9471788ce8187 0x23bc1a78c9303a2 0x2b9c18080f509ea 0x23640aa83990fee) (w 0x2d32092c3111156 0x324c0a98447013a 0x57447781150a2e 0x2bd407a84f509d6))))))) (q (q (q (q (q (q (w 0x30c09283a706d2 0x23642fa82a91172 0xc4417388ab1132 0x2b9c4cb87b68187) (w 0x1ab46ce815502d6 0x30c45c88df105e 0x238443087750fae 0x30e0c088ab0022)) (q (w 0x30c1278def1445 0x1dd43eb882f0622 0x22ac00888e110c2 0x42409e40c38302) (w 0x15f40d788cf03e2 0x32424a86310616 0x371465084bd055e 0xd246d082cf05aa))) (q (q (w 0x22644178333049e 0x238443087750fae 0x49642481810022 0x1fdc3db80f50c65) (w 0x131c45c434982d6 0x12e60a18399897a 0x12e2263c58b0a29 0x23843ba87d70692)) (q (w 0x23ea1a4c1810022 0xb4c3fb80f51bc6 0x321c09283490192 0x60443080c31092) (w 0x208424a40c39156 0x379c4da863117d2 0x3d40ab81110192 0x1b6c3eb830d057a)))) (q (q (q (w 0x49606188ab0fee 0x24ec1808a03102d 0x4940ca819b1b8a 0x20bc05280c3061a) (w 0xe9c4e58e00814b 0x30e18981f70396 0xe9c07182951c01 0x44421981550fae)) (q (w 0x378c1a741258626 0x7de4558899160e 0x32c65d89550d41 0x454012806703ee) (w 0xa5417883a702aa 0xb7c70082af04b2 0x226406181250192 0x22ac07d80110302))) (q (q (w 0xb1c0f280a510ee 0x1e0c020819d118a 0x30e0cd8313124a 0x3240718db10fad) (w 0x3ec17782af05be 0x22ac06183690fee 0x30e18980a510ee 0x2cd4092c43116a5)) (q (w 0x8d43ae88cf1022 0x44408a80cb00ce 0x22ac46280fb0302 0xccc18987d10fb2) (w 0x20bc50183550fae 0x29443b819d0186 0x30e0c088ab0022 0x14c08a81470945))))) (q (q (q (q (w 0x2f6c65d81f7846a 0x35419e83371652 0x24744be8263019a 0x21841588cf305e2) (w 0x226446c81e50186 0x3ec00888e10302 0x30e05288771156 0x33406a833708c1)) (q (w 0xbc448e897d0cf6 0x236443083498562 0x4447081811132 0x100a219c84901f6) (w 0x1fda25cc3e700ee 0x15f645580dd105a 0x2d840378cc30ba9 0x2b840f781f119b2))) (q (q (w 0x3ec4ec81b707b2 0x1a8623e84b88b17 0x1edc3aece4d1171 0x162c46786a18d42) (w 0xf342be87830082 0x60444c81a70ae6 0x15f62fa88ab01f6 0x3422350c56d0d41)) (q (w 0x127c2508777889a 0x18942cd84a50fa3 0xf24296852f08fe 0x1040d586a1078a) (w 0x21240c088d9001e 0x1a862b68543118a 0x166c25281010fa1 0x14bc23f86270c4a)))) (q (q (q (w 0xf145f483c90a5a 0xf262b685430302 0x122c06e83990929 0x128a0d0c1a10f06) (w 0x11f420183d71bc6 0xd43ae88ab0f6e 0x1a841e481a10356 0x4447088d90ada)) (q (w 0x10cc2be88c501f6 0x162a0d0c8491156 0x23140d088cf11a6 0x21240c088990afa) (w 0x6862fa88ab0866 0xe6607d87d90229 0x7ac6ac8ae10d69 0xd042cc86728793))) (q (q (w 0x1c9c1be8aea88ff 0x6c423f870308c2 0x1ac59d83c903de 0x33ac23843c980de) (w 0x175c30086050b2e 0x1d0c3a0878b0eae 0x6dc0f5844d10b6 0x121457082630942)) (q (w 0x3ec58380fd069e 0xf22252c06f00d6 0x129445c84c90012 0x252c1cc87d90222) (w 0x10cc16381a111be 0x21dc07d80c31092 0x60444c88d9014a 0x296455801111c2)))))) (q (q (q (q (q (w 0x30e40283330f55 0x1ccc35c82bb0d5d 0x388417741a1878e 0xc4c154820a8577) (w 0xf2630f86668733 0x8ee11e823b05a9 0x2f601d80bd077d 0x1372219c5b11c4d)) (q (w 0x128a20ec413083a 0x129607d817314a6 0x15f642980090fbd 0x29022c5c6511435) (w 0x9cc1d445b18b7a 0xadc23042738d36 0x1a861468d228ccf 0x28423a1c4e911c9))) (q (q (w 0x300a14cca3f0532 0x2a3c735475788f6 0x16a46bb475d8536 0x1f460b381168f57) (w 0x3cc1ba84f111f1 0x4be0cf812e86eb 0x30ea3ecc6450961 0x16ac6bb48118d52)) (q (w 0x206658b8bd8902f 0x1fc23aec6ab0eb9 0x15e463247f189e2 0xab466a482188fa) (w 0xd8e1b18692905b 0x2902417c6a51795 0x240c18c866d1642 0x155242dc64b11ca)))) (q (q (q (w 0x17ca257c4af0166 0x155630b861d0d52 0x16da441c6ab129d 0x1252447c07907ca) (w 0x225e1e6848b01b6 0x216a45dc2410a5d 0x13c462748e982c6 0x23a6474851491db)) (q (w 0x29041358d4f06f1 0x1d24396864b0d26 0x23d626488e891e7 0x1ab247cc79910bd) (w 0x9ec2f846ad86ba 0xece06a83b28be3 0x9c223bc44708ed 0x2472125c3250496))) (q (q (w 0x9c64e880d5004e 0x2144192c0d30f8d 0x242e01483c69203 0x128c24e86250ee1) (w 0x3ac07886b48ee3 0x243e008889481d7 0x244e32383e71a31 0x16e425b85db1b0d)) (q (w 0x14e40d18495087e 0x3ab424580dd13e6 0x396c3bd8647079a 0x246e2b485211226) (w 0xaf416f82f7018d 0x85c13d830a818f 0x7a10bc64703ae 0x157422e8a2f151a))))) (q (q (q (q (w 0x19044c78661110e 0x191c29082bd0916 0x8a6114822f003a 0xca411480dd018d) (w 0x191c2458641065a 0xb8a063c2bd0a42 0x14ec12a822981ba 0x14840eb82370346)) (q (w 0xbde063801d057a 0x1a5c29d85ab0be1 0xc1c320823705b2 0x2ec05f82170616) (w 0x1174063801d057a 0x148417b855d110e 0x95417140bf8c8e 0x7a12ac1a30a76))) (q (q (w 0x1dba194c9850cb2 0x31432083290cc6 0x95411b8e7b042e 0x221c2ae845d017e) (w 0x5c00e80c705ee 0x5e15e85210c8e 0x2fe09b87c1104d 0x31e29e89db0779)) (q (w 0x156c0ed83bf034e 0x2fc00b85210aba 0x843c442f78c8e 0x31e06381a70653) (w 0x68c12a84910a79 0x28bc34b83890c82 0x221c03182170616 0xaf429080c703b6)))) (q (q (q (w 0xbdc32380bf002e 0x246c50387c4842f 0x2943c785390b4e 0x244c72d83cd1d5a) (w 0xbdc2de82170bb2 0x209a00bc0170a42 0x4141834217826e 0xaf4323830d1456)) (q (w 0x325c1c18a0284ab 0xaf41868255124a 0x5c2b382170aae 0x280c53885d284ab) (w 0xc345aa89b5068e 0x159c10b82bd0c8e 0xbde06e8255002e 0x371450181a315ed))) (q (q (w 0x159c10b827b065b 0x148432381db0aca 0xaf45c1801704aa 0x8b20edc64703b6) (w 0x159c0ed832901ca 0x14e200bc2f7002e 0x321c22141db87a6 0x9561e68816845b)) (q (w 0x9ee1f083d51b91 0x215442e8ae310bd 0xef60698a3a85ef 0xf4e10c881f0d69) (w 0xf5631a865f1349 0x69c16f82c10041 0x312c3fd402185ca 0x5e447e89b90ffe)))))))) (q (q (q (q (q (q (q (w 0x3cc09b882702f6 0x15941eb87308887 0x110c40d86430bb2 0x4dc413817f02f6) (w 0x200c3ed8369101e 0x330209bc3850702 0x9ac520417f8622 0x29a410b438191ca)) (q (w 0x12463538e148887 0x2f229dc79d042d 0xe0c29b40bd82f2 0x14de1a98bd682f3) (w 0xcb22abc5730ead 0x1aac72e432d8706 0x1d632280748acb 0x9ea0e0c57f0381))) (q (q (w 0x16045d7427b80a6 0x17c63168e708ba7 0x3a7a316c22519bd 0x10ac65e4663819a) (w 0x6861da81a08857 0x256a34bcb8b11e5 0xfcc1bf8dc51232 0x372a1bfc53b03a2)) (q (w 0x384a1f9cdc50622 0x1eaa116c5a9045a 0xe24149453b8796 0x104427983628527) (w 0x25f23abcd4b0f1a 0x1e2619e8d270486 0x32e418e84cd14d5 0x1c143b384110c96)))) (q (q (q (w 0xc346e28302863b 0xc6c18c82ee899b 0x26fc3bb849e8637 0x139c13d476781f6) (w 0x1dde07d89bf093e 0x29023cec44d11ad 0x8da225c44b0892 0xb0c748893b1b26)) (q (w 0x10645834305860a 0x8ac01281110f57 0x1324275815d022a 0xbcc31a8cf88457) (w 0x1f6e0db88f08f83 0x67451a89190415 0x59c3da47fb8626 0x19c03e81151007))) (q (q (w 0x206e2a48910902f 0x12f45bd88051185 0x1b04717846b0a26 0x44408a80250192) (w 0x1fd4240848302ba 0x279420c849f0946 0x163407d889511aa 0x144e07d82f288d7)) (q (w 0x452413c81712a9 0x209c45b4887965a 0x209e188830101d2 0x28f246bc19f0425) (w 0x77a478c0fb09d2 0x1af22acc5591d1a 0x2e843fa48f3830e 0x24ae3548b6c9237))))) (q (q (q (q (w 0x30ac321899111c1 0x21d43bd84b70582 0x5c72d89271822 0xf5c1e685211056) (w 0x122461549278912 0x8dc6c382c30cc2 0x20ac3238bb10bb6 0x24b629d82550a42)) (q (w 0x21d44548a4d116d 0x24be64c88e1125a 0x1f5449ac4d31009 0x217c0d48c310076) (w 0x3ec24488b7124e 0x24b429d88751b0e 0xf9c4548ead04aa 0x3502493c92f07c6))) (q (q (w 0x37ea3b7c8050ede 0x128424e8adb01de 0x122c3bd8023116e 0x10fc213876f0902) (w 0x14e44b8818104a6 0xf9c4548ead079a 0x20ac44a88d507ae 0xf9e4938521108e)) (q (w 0x148475683cd0515 0x1dbe1f389270517 0x24b61e58dc10a71 0x1dc47086431781) (w 0x22a44a587b5149a 0x6044b8892d116e 0x5c43a8ead079a 0x249c46e83e70ede)))) (q (q (q (w 0xb5a03bc8470a42 0x2c1c35a86bd19d6 0xd6e1ad8c1e87cf 0x179608885e5022d) (w 0x1044210cabd0841 0xe3e1c784e709c2 0x1dbe2ce88e71a4d 0x2fca493c4e90701)) (q (w 0x1cdc35c8d590b92 0x193c1e483c70e66 0x27fc33981850316 0xf262028591154e) (w 0x127456381ed10e1 0x187c31082f70a56 0x101433285f50a46 0x23e440f85911a86))) (q (q (w 0x45c09a8b0685ef 0x242a2e4c18b03da 0x2d4c56385e50e76 0x21c424e464f903e) (w 0x14a45d486250b92 0x291c17b8a430c9e 0x350c1e48851103e 0x16444268859080a)) (q (w 0x172458f42f791f2 0x182c3038d7b14d6 0x29c35e878d0822 0x16444268859148e) (w 0x29e47c881f0316 0x7b4384860b0c0d 0x3bc1a781150462 0x29c1f08c510e7e)))))) (q (q (q (q (q (w 0x16444268859103e 0x29e0c582f711f2 0x291c1a782311a11 0x2a9c5d48b7b0c9e) (w 0x216417b881f014e 0x214447c8591109a 0x2ea2053c85313ee 0x2d1c5f942f7878a)) (q (w 0x58c59143c58b22 0xf2621484c50a32 0xf242c888851265 0x214c2c8884d10b2) (w 0xf140c2818b0b82 0x16445b78b350256 0x29e47c80a70a3a 0x18ec622803512bd))) (q (q (w 0xf163138b088317 0x349a1e4c1971915 0x281c34b83630bee 0x131425f84e90c96) (w 0x145c5ca87490f16 0x150c173884d10b2 0x131425f84e90c96 0x32da214c43d10be)) (q (w 0x1d0408f814d009a 0x1fc4208874b0dce 0x13a41a788ef172a 0x150c214836f01ea) (w 0x12fc42c884d0c96 0x10f442f84c9098a 0x10f442f84e911ca 0x21844fb84e90a2a)))) (q (q (q (w 0x3d427e8b3c809b 0x214402688528853 0x31f412683ee809b 0x15ac74b81990416) (w 0x2962126c1d1194e 0x3a5c1e48807058a 0x1ffc12685710ac6 0x93618881d1009a)) (q (w 0x18dc2408bf70d45 0xfbe2b680748793 0x1343ff80a710ba 0x1d2053c24d1062) (w 0x27d442945638ace 0x21443cc828b07ae 0x21543ff804d0ac6 0x30b2026c24d014e))) (q (q (w 0x15a4026424d8992 0x1afa026c0a710aa 0x38ba053c237131e 0x10b4336428b804a) (w 0x222a2b1c4c50a22 0xd3c14545c982ba 0x13ac0ae88ef01ea 0x2426284bf0517)) (q (w 0x217c026885710b2 0x122c402404d8f32 0x11f403e85b68d7f 0x13602688508b6f) (w 0x1f7a39bc6ab1bb5 0x1ec46b404d809a 0x1ffe07a84a28f17 0x197c33889191001))))) (q (q (q (q (w 0x197e1c2869d0c92 0x7d2026c04d10a5 0x144234ec029005e 0x8ac3ef480189ce) (w 0x212c42680fb0afa 0x214c3cc885f009a 0x1640f1404d90a2 0x15d40cc820b0426)) (q (w 0x8fc01841e3853e 0x5ca018c5ff0c0a 0x22a11fc0fb1a52 0x9e455080ab0876) (w 0x22e50183530496 0xd5c3ae82331765 0x247c55942338552 0xda458c87e684f3))) (q (q (w 0x14842b381dc8877 0x24520eec6430bb2 0x15d613f82ad138e 0x22822beca030099) (w 0x219c41c81dd1372 0x1f7e51a804c8f33 0x268a403c3570099 0x24044ab4831885e)) (q (w 0x203c5018a23009a 0x24945d3484b8666 0xc4c4158a030e32 0x4540b087b4909b) (w 0x15c449f806700fa 0x24645018c9090a3 0x205c0c08209052a 0x79407d88b708d6)))) (q (q (q (w 0x11ae18980111056 0xaf429b8dc5104d 0x48446e48179056 0x29644708a4b102e) (w 0xc4c2358875057a 0x22da090c011119a 0x44524446b93ca 0x74c0e6884c902f)) (q (w 0x74e6d887f4839b 0x38c3ea88278192 0x1c66008882b0e32 0xfce15e853707e5) (w 0x2d8a29bc1d30fa9 0x940aa83a710a2 0x10641b480531976 0x225465584a302e6))) (q (q (w 0x3ec2a1831303ca 0x1a8c2b883d490a3 0x205c32183870bce 0x96414a885109be) (w 0x21d438c8225045e 0x4441581cd07e6 0x6bc2358172839b 0xf560e681210022)) (q (w 0x21d40e481cf1099 0x440e6812107aa 0x73636d85368243 0x20ac501882716a9) (w 0xf5643a86db0faa 0x1b5a0e6c1cd10e9 0x230c59a896f024a 0x201425e88ec824b))))))) (q (q (q (q (q (q (w 0x60409287f5116e 0x73406480cb05c2 0x296426688e10c62 0x1f5415e830d1056) (w 0x22da0e6c8750db6 0x122c40284bd0012 0x1fd450e8105181e 0x23340e681d51a2a)) (q (w 0xf54112838314aa 0x21d418682bd0192 0x3b4c45b43f3908e 0xfdc3bd848b092a) (w 0x4345f483f3024a 0x32c170818103e2 0x6bc36d87d50192 0x295446681cd03aa))) (q (q (w 0x21d41c1830d057a 0x4961ea8847044a 0x74a0e6c0dd174d 0x21d436d87d5024a) (w 0x3cc6d741259152 0x32407187d50fea 0x2a8401c808a83a7 0x18cc08a87b500ce)) (q (w 0xe4451083551056 0x1fd45b1815701e6 0x49442382df05c2 0x1fd201cc12503a6) (w 0xe415783691632 0x243fa4039824a 0x22a445b84bd0117 0x74c1e7849483a7)))) (q (q (q (w 0x73431f82c10ef6 0x14ac218864e83a7 0x14744ce43918a5a 0x32c08a83910c4a) (w 0x22dc07d8edf02c6 0x8c1fb88c31152 0x60416f8b63112a 0xf560e681d305c2)) (q (w 0x144c1be82b705e1 0x267427484eb036e 0xfce03780fb093e 0xfca03bc56900ed) (w 0x20940b9872d092e 0x276408a811107e7 0x1dc46681b70b1a 0x22dc454816301f6))) (q (q (w 0x303c0578847112a 0x9645b183d50ef6 0x4940e982df1442 0xfca0e6c1cd108e) (w 0x454088826b0196 0x6dc4ec851319b2 0x22dc0b180fb112a 0xbc40f4839083a7)) (q (w 0x303c4ce82af0c4a 0x44403780c90196 0x233403b88c3022a 0x225445b816303a6) (w 0x10445480fb108e 0x10609281cd001e 0x2ad446e894b0f69 0x73641583a71766))))) (q (q (q (q (w 0x5540b5899f0f69 0xb9415f8181039a 0x2d8c3ea80e305be 0xe445480fb0082) (w 0x2c1a01cc125108e 0x23346fa81b715c2 0x2d7c03780771152 0x10642388951392)) (q (w 0x1020e6cb41160d 0x49445b82c7165a 0xb601689328083 0x211c01b80fb110d) (w 0x10141e34391916e 0x1af4628852d0e76 0x106425181e90c4a 0x3ec0b98d17093e))) (q (q (w 0x27941d3c06f00d6 0x10446180370722 0x211c09288b7112a 0x23342b3855e8083) (w 0xf5c0d781b70b7a 0x3ec4c881731222 0x1dc1d388c28723 0x211c44a84eb022a)) (q (w 0x16340e9407781e6 0x1dc45b41d39152 0x55c45481d3119a 0x10409288470fea) (w 0x1de1b88e0c8083 0xec2092c2b90ccd 0x26420e9c3570466 0x31743f942338a92)))) (q (q (q (w 0x18746ec8614874f 0xf541ff803c87ab 0x237a01ec2a90c3a 0x26ac13643a7874e) (w 0xdcc13285cd037a 0xfce1388ab687ab 0x229a235cad704d9 0x343c1be45138022)) (q (w 0x38bc145872d01aa 0x120c1ec85630e92 0x127c1a784a30c42 0x3ec17881bd19e6) (w 0xcdc59c45378562 0x1d2c1be84c50acf 0x3541d986b50e4e 0x38b44ab464f819a))) (q (q (w 0x1384273864f123a 0x6f40df853709d6 0x3ec45a8cf305e2 0x1a1c28988dd114e) (w 0x224446888cb074e 0x32cc594464f8562 0x13ac08a850b0ce2 0x188465d8da9046a)) (q (w 0x328c3bb80cd01aa 0xac407d82f104c6 0x3ab4460466799e6 0x199c1a481810312) (w 0x150c44888d101f6 0x6241a4466791ba 0x1a1c33388a68693 0x1c6607983ec8ccf)))))) (q (q (q (q (q (w 0xb1c333834d114d 0x38d2327c8b50c9e 0xbc4177831b04c6 0xe9e32783a68ccf) (w 0x23f417882631c61 0x172c490464f8562 0x32c6fd472d87aa 0x1fcc11580088eef)) (q (w 0x23741d3889101f6 0x8ae45a88a70022 0x8dc09b898f0661 0x243455582e48663) (w 0x1f4a1d3c357164a 0x13ac46e86db17d6 0x1fea3e9c8a70022 0xe7c76e47fb9b22))) (q (q (w 0x205e18683551406 0x279c19f84c912c5 0x209e1628328904b 0x111c024828b18a1) (w 0x309c47785171926 0x574012811509d6 0x44406688a70093 0x111e46e815d11a2)) (q (w 0x22d422380f5114d 0x1f4c45a44478a26 0x8ac4398447009a 0xc34026422b8fe6) (w 0xe8615a83a0888f 0x20da289c33f1a4d 0x1f5c42488c501a6 0x10ce15184328fa7)))) (q (q (q (w 0xc023f9ca6b0fe9 0x2552415c05900ae 0x1dbc490484d8622 0x380c1b784cb0986) (w 0x214e36d804c90a3 0xc34212835704f1 0xc4449442798d56 0x13b42e88a4086af)) (q (w 0x174612182d4884b 0x271242ac33d1a4e 0x1aa4414865f02aa 0x1fec6da465f8622) (w 0x28c42f78b668ff7 0x240c05a83410672 0x228444f851d0a32 0x138c274864b10f2))) (q (q (w 0x16b41bf87fb09da 0x228c0b1830d0af2 0x27ec2d040b589d2 0x2be41bfc42d08e6) (w 0x2d540648a6b0a32 0x19c429183330682 0x13b405a89f1006e 0x8ac0b189bd09d2)) (q (w 0x2d63258687009a 0x275447687ef10b5 0xddc49040b5816a 0x4146f345a186de) (w 0x25522d6c6310916 0x26c1fd8be90392 0xb7c1708a030b5a 0xaf41868bbb136a))))) (q (q (q (q (w 0x25540d543fb8992 0xc0476a8057100a 0xb846e28a0303aa 0xaf418689b505be) (w 0x3a8402445ad801e 0x16b406480f502ba 0x1f3c3de87c707f6 0x12f426486db0f72)) (q (w 0x2d6026822b016a 0xe645481210071 0x2d602680b5061a 0x4864728ab91205) (w 0x37a40d589591009 0x2ec49282e10666 0x18418687c5018a 0x31615e8813099a))) (q (q (w 0x147470189330a59 0x60445784cb0986 0xb844568a551206 0x3941fb83331406) (w 0x1f2406280231546 0x22c443e830d0db6 0x204c6e280e90c96 0x296a062c89d057a)) (q (w 0x22721fdc2bd061a 0x1fa43e280611bda 0xfec55182bd061a 0xaf418680c506a6) (w 0x36c436d87c880c3 0xc3448b80c90fd2 0x16c413e40c5913a 0x12f440243fb80ba)))) (q (q (q (w 0x16c660789030b5b 0x1474090885111c9 0x16c42bc8983102e 0x13f41fd87c50176) (w 0xaf418682e70fd2 0x22bc07488b110fa 0x280c12c83471766 0x1341aa87c91026)) (q (w 0x3945fd40bb8666 0x31419980bb079e 0x191c17e82ff113a 0x18602680610c62) (w 0x23fc2d880dd0f89 0xc040ea8671097a 0x34cc6e281790c62 0xc3419983531406))) (q (q (w 0x2ee3258813057a 0x1fa447284fd1139 0x2ec0628b8106d2 0x8ac05a88b700c2) (w 0x2ffc6124061809a 0x16ea05ac3a90246 0x186c30c8573072e 0x178405dc16d08fa)) (q (w 0xd541a98a03073e 0x13941938a59016a 0x22e41c28d8b0ffa 0x31615e830d1026) (w 0x1aa43fe80bb09c9 0x2ecc1a98355061a 0x5ec5018277068e 0x1c242cf87028177))))))))) (q (q (q (q (q (q (q (q (w 0x154422785d50f0a 0x2cec30f864d0a9a 0x233c26486730ce2 0x236444c88e10fae) (w 0x371412c8a550176 0xc340d7817b1406 0xd5419980c5057a 0x27f43fb40bb86a6)) (q (w 0x23843eb84c91156 0xc341aa80bb14b2 0x2bda05dc0c5057a 0x31611580bb014a) (w 0xc9c52c8d670169 0x31432283850d52 0xc3411580610176 0x9e2030c04d057a))) (q (q (w 0x1340308b650926 0x11f40b640618456 0x2b9c62787e6816b 0x12f400880bb913a) (w 0x1aac6e285af0d0a 0xe0c2d98a8f0456 0x8ac25e8882818b 0x5e6649835e8243)) (q (w 0x574406800909ea 0x22ac46784eb1b5a 0x22e446c8899118a 0x22820bdc6650fee) (w 0x23b43f341d58022 0x5ec090801104ef 0x5ee008889c8243 0x8ac2b280610242)))) (q (q (q (w 0x9e62188d1a8243 0x310c4b78b3515f2 0x20e444f8cc50f4e 0x7540bd801105fb) (w 0x354081811285ff 0x1ce41e3890b0006 0x168c3bc877f0db2 0x2cd4218849911ce)) (q (w 0x14740c48c4312de 0x19fc4808eaa861b 0x220c41c889f09b2 0x10f435583570aca) (w 0x26646684347858e 0x10cc25e81550c3a 0x176c5d987370b5e 0x196c32c85f11106))) (q (q (w 0x15b432383470c6a 0x1aac06280610242 0x11f404b41218456 0x9f430d830b00ba) (w 0x17740eb8abb0c7a 0x1762b686471762 0x20e444f8901106d 0xc343f64097858e)) (q (w 0x75e47687dd0fd6 0x199417387d31a4a 0xc360308011097a 0x35ac16984310341) (w 0x310c06986830432 0x233c3eb851d0312 0x228c0eb8849118a 0x163c30c85e307f2))))) (q (q (q (q (w 0x11f44168011061a 0x964030866505ce 0xd5c14d805d02aa 0x12f411586ab018a) (w 0x68426c816c8343 0x314090822f0e6e 0x25a0d0c22b0aca 0x3141ab80610022)) (q (w 0x684342858f0aca 0xbfa0d0c22b0d56 0xa6c02e81a1105a 0x1841ab85650242) (w 0x486062822b0d56 0x30bc08b80451ca1 0x20f43e5816301a6 0x68644088bd115a))) (q (q (w 0x1f34218896f16a5 0x189c15a80d30a56 0x6244ae886505aa 0x1a0c1c68c8e83af) (w 0x1efc28e816301a6 0x75c4208835107e 0x8bc0eb883a845f 0x9641ae83330342)) (q (w 0x163c04b41a1951e 0x15b42ee843d0c2a 0xd7435582c70342 0x8ac0908a8f0536) (w 0x1c41de409780c2 0x4441c87a70f8e 0x15cc2d3861d08fa 0xd743558061012e)))) (q (q (q (w 0x8ac0908a8f0536 0x1742d3803c812f 0x25c18885790c5a 0xb1c0908a8f0536) (w 0x31411586ab00c2 0x10c4485403d8b66 0x25e2628d3080bb 0x316381872706f1)) (q (w 0x332a090c0d51a8d 0x29a0d0c2d1019a 0x282449041d79cf6 0xb44311866e845f) (w 0xc3635e838e85ff 0xd6a1a3c5e5071d 0xdc0264357870a 0x8a61608228806f))) (q (q (w 0x2c521adc4e1136d 0x16444d74397867e 0xbbc09282f2873f 0xd7a092c2e710c6) (w 0x2f421dec517094e 0x5471d43cf81f6 0xfee00d83fc87f3 0xfea1fec71d1139)) (q (w 0x260445643fb803e 0x58c264881c8863 0x2bac35a44338f96 0x38e071804c887b) (w 0x32e21fcc01b07f1 0x31743f344a78b8a 0x134426a83fa89cb 0x167e55b88fc8acb)))))) (q (q (q (q (q (w 0x6bc64e45a3992a 0xcf46ea866e8b5f 0x255c23c87068b63 0xac417388630cf6) (w 0x16ee1aa804c8b67 0xb760d1835305b9 0x1322eaccb31c3d 0x4441c409b8136)) (q (w 0x12607a80488bbb 0x1222f1c34f0fba 0x21042f14049869e 0x20e45f385dd108e) (w 0x178e551804c8bbb 0xeb41d783550629 0x17c62d5855486ab 0x1a5a2eec5dd1075))) (q (q (w 0xc7230ac8e5192a 0x20cc20f84f906e6 0x192c6068a41152a 0x21626b8084863b) (w 0x132024c4eb0091 0x107c20842c18582 0x171c55286048c5b 0xacc58f81a08cb3)) (q (w 0x196e325832f066e 0x1b0a33fc01111a9 0x90c53d46038c06 0x6560ca804c8d0b) (w 0x132170c2e10099 0xd4c02642df85be 0xb8e171804c86a7 0x132172c2e50099)))) (q (q (q (w 0x37402640df81be 0x396072804c81bb 0x13216cc2d90099 0x66c02643138626) (w 0xc3e187804c8337 0x13215ec2bd0099 0x67402642bf857e 0x68e0d1804c833b)) (q (w 0xc520d3c1a70099 0xb1c0d44315858e 0x6b616381ac8353 0x1321b0c3610099) (w 0x269c02646c3927a 0x1b6e543804c8db3 0x13238ec9b50099 0x299c026473794ca))) (q (q (w 0xd9e16383668e73 0x1323bccb650099 0x2bdc02647bd96e6 0x1fee486804c8fa7) (w 0x132406cbbb0099 0xb1c62247fd8ffa 0x20766a2804c902f 0x132414ccef0099)) (q (w 0x37a40264835945a 0x20fe6e8804c907b 0x132424cdbd0099 0x302c02648519b4e) (w 0x21666da804c90af 0x13242dcd8d0099 0x365c026485d9afa 0x218672d804c90bf))))) (q (q (q (q (w 0x1321a6c2c70699 0x48c026486595fe 0x33e067804c8247 0x1321ccc3990099) (w 0xb1c6434873924a 0xc9e193804c9107 0x13200bc0170099 0xb1c116432d865a)) (q (w 0x31e063804c845b 0x132010c0210099 0x133402643f787ee 0x62e163818a899b) (w 0x1320e9c1d30099 0x8a402640398072 0xb1e5b8804c8453 0x132020c0410099))) (q (q (w 0xff402643a7874e 0x13616e804c87fb 0xb7643383cf0221 0x4ee245813b0781) (w 0x13de27f84f70b41 0x36e227fcab70225 0xfea1cdca230736 0x34fa1fdc4d309ae)) (q (w 0x168615882f115d2 0xb42443c0d51d15 0x222e199835d064a 0x60c4b4836d0b41) (w 0xccc17145a1830e 0x230619989809123 0x2ee239cc7390a79 0xbc416981bd004e)))) (q (q (q (w 0x347c25148c58562 0x8fc66c48cb991a 0x1a3446548d1836e 0xc721fac0fb07ea) (w 0xf7c1e2431d940e 0xbb60db89c905da 0xf1635a8c930e95 0x1fa246bc0d5020e)) (q (w 0x1a9c1ab48df86ee 0xf2c2d48c6286af 0x20dc02e852c8797 0x21e415a86bd0e76) (w 0x62466e8627008e 0x7d434e883912ea 0x62466e86270a5a 0x1aa45bb405d9072))) (q (q (w 0xda467e452d8552 0x22ac33582768d3b 0x239e12981a884ef 0x23e62bb819d0a81) (w 0x25a247fcc191151 0x34fa480c26704d6 0x4da19dc3350676 0x15f41cc83a9032a)) (q (w 0xe6615486a90626 0x14ac48e82790dad 0x58404142798a3a 0x2f7422880a30142) (w 0x1d14148884f080a 0x1ad435e87170d9e 0x1e9c3c780af0d76 0x19c03d807d00f2))))))) (q (q (q (q (q (q (w 0x6040c6818f041a 0x6fc2bc839904f2 0x289448381af037a 0x219c43c880f0a3a) (w 0x17842de82a903ca 0x20e45385d91142 0x141426984891009 0xf3c08885570192)) (q (w 0x55445489e70f8e 0x10ec42583ad0f66 0x219c15888a70d52 0x1f7c0f182368143) (w 0x20c44f80a10626 0x203c2ef85d90bc2 0x2bf2041c8a70552 0x1a7c09184df0b76))) (q (q (w 0x216c0aa885f026e 0xb72050c80f0d52 0x6541a982e50192 0x554189889d0142) (w 0x229c40786a910b6 0x1e9c23185308143 0x28e2bc88210c36 0x137c23180910a2d)) (q (w 0x1a7c26f80a2815f 0x227405082b10876 0x229c35482a90106 0xd9c425408390ce) (w 0xebc1d4816b1116 0xff2050c867062a 0x12fc46b41238ae6 0x393423388a9019a)))) (q (q (q (w 0x2843d3888b15f2 0xea441c88791146 0x145409182b1062a 0x1aa434f84df0a2e) (w 0x28643388391392 0x10ec2d582b10ed1 0xd543e34123826e 0x48c050815502c6)) (q (w 0x1aa430d88670c32 0x2bc44e40a1913a 0x1e641fe41238d3e 0xda41c387e718b2) (w 0x48e43386a90246 0x203c5ff85751141 0x2820f1c83910ce 0x3362050c1e30246))) (q (q (w 0x176445081b7079e 0x20c41c80a10b7a 0x3042041c8a710ce 0xf342ab850509a6) (w 0x1aa457c80c9064a 0x22a441287c68143 0x1aa43d9882d0247 0x2a3c511812283c7)) (q (w 0x78c3d34291901e 0x172050c2910142 0x20b4192811703d6 0x28444f8a2505fa) (w 0x207414883ad02aa 0x16f42ef85d91142 0x20e432283850d52 0x1c426d8e4c80bb))))) (q (q (q (q (w 0x1e9c3f38467097e 0x20b42b185170a2a 0x20941d687c702aa 0x21e4451881d0522) (w 0x20e432283850d52 0x137c454864907de 0x17434f8c050d36 0x19141c286a9101e)) (q (w 0xcc425d850680bb 0x207454b85df0522 0x2ffc15186d50586 0x1aa4407805d1766) (w 0x17644e8645070a 0x145406485ad05f9 0x20e43d3816715f2 0xccc4b9839a8143))) (q (q (w 0x203c41680af1d7a 0x2fac3e383850d52 0x28403040af89be 0x137c14d889d015e) (w 0x1a6c3248637186a 0x229c354805d0bc2 0x2282050c645070a 0x355c45480a107de)) (q (w 0x1aa4407805d0bc2 0x5fa02ec083114e 0x20f414885e11526 0x191444e805d0a5a) (w 0x1aa44078083070a 0xdd43f3405d914e 0xfa050c89d0107 0xfe0d2853f04ae)))) (q (q (q (w 0x371a057c6270255 0x169c0ed41a58506 0xfaa0edc4dd1d26 0x223a0f1c4130a76) (w 0xfe440b83c108ea 0x15cc1e680bf0916 0xa460aa83b084af 0xa6e0b3815d0f2d)) (q (w 0x146217ec0e31269 0x11f414d43318536 0xd5675c805c8537 0x2be43d384e90f6d) (w 0xd5628b835513e2 0xd521b3c2db108d 0x17d424488050192 0x11f4198829b097a))) (q (q (w 0x239c29c435588c6 0xd541558e9312be 0x11d423d8573079a 0x361c1e0809a86ab) (w 0x11ec155801b003e 0xb6c3df409b88ea 0xaac26483668557 0x304406480e316ae)) (q (w 0x12f414d83550136 0x118c1e680bf0662 0x2cfc402409b88fa 0x18ec03884d102ce) (w 0x14e441c85050f4e 0xf3404d85a70022 0x11d423d847d0ae6 0x13a407187c68137)))))) (q (q (q (q (q (w 0x201401d85170352 0xa6e28c84bd0992 0x21d20fdc1fb1a4d 0x219a155c8a9149a) (w 0x145c06484e9123a 0x7ec25e8155100a 0x157c0fc82ab14d6 0x183c304860d0276)) (q (w 0x604052858f0b4e 0x32646bb8ca718da 0xf3405f88511d5a 0x26c1f884630ae6) (w 0x275414885168277 0xccc306860f08c6 0x18520fdc58f1a4e 0x1a1c051808911b6))) (q (q (w 0x13a418888668113 0xb4c3f886290112 0x2014064891d03f6 0x12f426284bf067a) (w 0x32242318a6b1a4e 0x163c04d819d0302 0x22630686090c1e 0x3243d68855012d)) (q (w 0x12f428b8c7702ce 0x1f9c4f484e9140e 0x22429c87f11a92 0xf3423e84630ae6) (w 0x6740c08c890276 0x18246ba40898136 0x7ee354869f0962 0x1ebc3d685370f41)))) (q (q (q (w 0x7ec26f851702ce 0x365423181370622 0x16b20fdc5f500ba 0x7ea155cda10192) (w 0xf3423e8573017e 0x26c0ce8c890276 0xb5209dc089014a 0x4dc49441fb8556)) (q (w 0x36540fd83330d52 0x26c0ce8181079a 0x22609d8089014a 0x1eda09dc1370d35) (w 0x7ee535851902ce 0x28c0b981670f41 0x2b9c28b83110a16 0x84c0d7813b03f6))) (q (q (w 0x183c304860d041a 0x257c2a086350b1e 0x118c2b980891c32 0x26c6ca83ff08fa) (w 0x13440ed4089879a 0x59c3d340a389b2 0x43a09dc8030022 0xa1c47c85390302)) (q (w 0x76e2b983cd0b4e 0x12f40ed89e51151 0x26c23185190a2e 0x22623e80890276) (w 0x26e245848907f1 0x1f1448e81cf10d1 0x2554109878b0302 0x1f2209dc5730552))))) (q (q (q (q (w 0x324069880509a6 0x90419b88c483b7 0x328c4ab891d14ba 0x4ec188886901f6) (w 0x22c41ff852303b6 0x5ec45b81e519a2 0x11d404d8089113a 0xffc05f883f08f6)) (q (w 0x45c0ad87e88557 0x1ea441d807105b7 0xd5603088688663 0x1c40b0811501f6) (w 0xd9c17e87c886cf 0x1ea4668889d0bea 0x26c044883b08fa 0xb6a17ec47b08ea))) (q (q (w 0x20ec03882fd03b6 0x22423e87a919a2 0xb6e23d84750136 0xbf626980db1009) (w 0x60443483110425 0x15cc15487751d6a 0x163c0614367913a 0x67447c80dd0452)) (q (w 0x5ec45b83cd06ce 0xbf43e4816107fe 0x1ea466882db0556 0x11ec23a809b0112) (w 0x1e44434408988fa 0x4ec0328311041a 0x3843e280790806 0x22426982fd100a)))) (q (q (q (w 0xf342b981db0552 0x604600866e8187 0xcfc4f387750c46 0x15cc1e680c30f92) (w 0x20fa061c17b116e 0x20a406e87c500f2 0x4ee1e680bf100a 0x12f424988910ce5)) (q (w 0x163c0bd88b70276 0x257c31e83cd11f2 0x30e2b980c3033a 0xf34071831310ad) (w 0x8a603c8df28277 0x201441480dd0836 0x384c668813b083a 0x15cc1e680bf033a))) (q (q (w 0x4ee061817b0112 0xaae45b8d271171 0xaa415586a90159 0x22dc2b987c9067e) (w 0x36c20d42ab82f6 0x8a405f82ab01c2 0xaae1e685730112 0x177c15486a90c35)) (q (w 0x12f453588b905b7 0x33442c782ab100a 0x15cc1e68e130a82 0x30c0bd88b70112) (w 0x15cc16d42ab8276 0x16f40ba42db8112 0x12f4535858f0c2e 0x1f2415480db100a)))))))) (q (q (q (q (q (q (w 0x22dc44e88b90eea 0x106c0c0813b02f6 0xf342b980890452 0xb6c155819f017e) (w 0xaa4354855682eb 0x1e2463589108453 0x2a54434836d01f6 0x22e42de825902fe)) (q (w 0xaa411486170aaa 0x14ec2d4862f0c7a 0x5d466884270796 0x2242b980c30276) (w 0x22dc44e88b110fa 0x95c0ce40c382f6 0x12244af83cb025e 0x30e2b980c30c76))) (q (q (w 0x33b424e8eff1171 0x11744578d1310d2 0x100c2ed83d708b6 0x62c1e583f9007e) (w 0x122c244848f102e 0x18c431b84810c76 0x2242b983cd017e 0xfe061883b113a)) (q (w 0x344c3548a9710d1 0xf8c53588af1172 0x201420184bd08b6 0x16ac0d4803b006a) (w 0x15cc1e680bf0b1e 0xfc061883b0112 0x4ee44e817b116e 0x6bc0bac3a30605)))) (q (q (q (w 0x11742a886170c26 0xd46e2840307ae 0x18f431780bf19ca 0x15cc1e685390a36) (w 0x2a5460e80c482ff 0x177c2a688b90366 0x6a411c8cc70b7a 0x344c4348d4902fe)) (q (w 0x14e46bb851b115e 0x2242b983cd0276 0x30c0c0883b1162 0x4ee44e817b116e) (w 0x8b426b87750f91 0x5ec45b8089079a 0xa8c2f8417f8186 0x201407081a9044a))) (q (q (w 0x15cc3ba87c909a6 0x22dc01f80c30112 0x6040bf8cd102f6 0x204445c418b8276) (w 0x12f425a84b714d6 0x163c0d4803b100a 0x33440c58d7704aa 0xf340c0813b02fe)) (q (w 0xfc061817b116e 0x5fe26f84b08277 0x3d467a88fb1172 0x2fc16986290fd2) (w 0x15042d58e19113a 0x76c09d8573079a 0x17c34c418b807e 0x1aa415680ab0806))))) (q (q (q (q (w 0x444089815500ce 0xcc43f4889d01ea 0x1ad457d854c8157 0x192c2c383a1155e) (w 0x60c0c380ab1172 0x2240ed88230316 0x386401f88b110fa 0x163c4af851b0c6a)) (q (w 0x22742b983cd0a82 0x20ec09d8ead115e 0x2ae0bd88b70186 0x100c02c80570615) (w 0x36c3e283e500b3 0x12f44028dc501c2 0x2fc2898a6b0f92 0x18f470c803f0112))) (q (q (w 0x15042d5858f12be 0x344c4348573079a 0x20ec75688af113a 0x33440bd88b70186) (w 0xfe09d8e130156 0x22e42ef83890a69 0x21a40558cd1007e 0x22bc31a85ab1a26)) (q (w 0x3ab4709895f0a82 0xf3405f813b1c32 0x30c41d889d0ae6 0x19741e58cd0807f) (w 0x18c2a940ab8c6a 0x4ee2fa806080c7 0x1f6c457418b807e 0x3b5a0d9c3d707c6)))) (q (q (q (w 0x1fa408a89b9028e 0x100c64c8067115e 0x2242b983cd0366 0x21a407d80c31076) (w 0xbca0d9c89d0316 0x5cc2de84df135a 0x20ec45781b719b2 0xb0432041db81f6)) (q (w 0x3264430809b077e 0x76c290853b0cf2 0x62c43481b30156 0x30c44e8573017e) (w 0x68c2a040ab807e 0x38a40f841a38b56 0x22bc07d81b70fb6 0x1914321818110d2))) (q (q (w 0x227404480ab1c32 0xf342b980c31076 0x4c46fa83548157 0x201406480e30f92) (w 0x163c535866f097a 0xf3431786310a72 0xfc44e85730bea 0x22dc05588b90c96)) (q (w 0x2344457413182f6 0x37c20d9c0fb1076 0x37411b87c503b2 0x12f406788050cc2) (w 0x163c668809b14d6 0x14ec6bb85db10c2 0x21a40d985211d5a 0x2ac45c81310316)))))) (q (q (q (w 0x22dc061803f0346 0xf3405f889d02f6 0x15244b3403f8ae6 0x26445c589110f3a) (w 0xdcc26284bf02e6 0xb9c431874314d6 0x211a055c0fb09d2 0x163c2fa80ab0722)) (q (w 0x19f2061c4e90b4e 0x218c0db8a31047a 0x30c01f40cf85ce 0x32448e80e28187) (w 0x604222809b100a 0x17d42918c5512ce 0x228c17388630ae6 0x23941b980cf0263))) (q (q (w 0xbb2067c05b1482 0x27241ef8a370d1a 0x18c42ed809a8317 0x228462a85210536) (w 0x16a401f85730a46 0x62c2d388a90b56 0x13b45b3850b0e82 0x1f1c69380cf0a12)) (w 0x12f426484c5097e 0x228c454883914d6 0xfc17388630186 0x30e2d385a90b1e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,53332488675359),(6,1805979735667294212),(8,2072663),(10,119860593524869),(11,127008962437172),(13,119860593524871),(15,119860593524883),(16,69217939977452939333476404),(18,2147663877),(22,32039854985043497856811029),(24,279807698249605407915045617680),(27,1026874047126208553),(28,138550814146612),(30,139654956769392),(31,16175112288),(32,138549740404788),(36,563008234047856671),(38,1031425481684394036),(40,70125372265940914912419872),(44,4990047229547987754162475928797319),(45,69825297080375),(46,17113677910),(48,12281839668),(49,9076694405056833142919),(58,9408924972660920082594),(59,16948995741288587545664319651470974980),(64,495452587550908438),(65,69825498628151),(66,7564011834922329317509),(68,16175112401),(69,1134975282328600663),(72,6510264353),(73,139650796011693),(74,1076416939481702422),(75,2576175538225075449395465035399212),(76,38388006967747942472499229),(77,14161658060),(80,8523530295),(81,76473450466229845768126668),(82,17047003262),(83,631419243840500862888850063522),(84,4685981960860659458085),(85,38388006963245442088493111),(86,9445881516150992003248),(87,508963386164633641),(90,132505178218652),(93,17046405206),(94,896314743211597958),(95,1876131),(96,6936696433976968110220),(97,8892398122545047396407),(98,32038858770779428822024222),(99,594281345004146868788713799732),(107,8375677594009993519254),(108,9408947493957323702462),(110,10000425012),(111,86321663090740),(113,10537312308),(114,10000310324),(115,563012082606710829),(117,1787965338030366724),(126,26296424220596698611761156),(128,391843407506776071),(135,76473265976266161054457892),(144,262470492037476332792856092678),(145,1134992874514595893),(146,32038821863774984626946052),(148,15089828503949330661380),(149,508963389318750249),(150,1071983720276615239),(151,125909249368197),(152,2687551531628947552578641739260589023359852590),(155,17114325164),(156,1338775222962880103470760982626308),(157,16174735412),(158,309516142871230884815804071958),(159,66498963579883003948712076),(164,52231030431764),(165,1807992606000289103894),(167,69825431527479),(172,125351506649129),(175,85771571437601),(178,1436706559140151340),(183,76171182117838041390915780),(184,140204713033911),(185,51682885427238),(186,77682560564108736035430566),(187,67625804152854),(188,20605184110272963916698429520840228892),(189,2072672),(190,8214690355266556165292224770646037),(191,9408947495602899664991),(200,10773132750418941878276),(201,10773348923201055662084),(202,95119098552372),(205,92919806599220),(206,125905424130100),(208,247607957346947703477348139014),(210,508963388110790697),(211,125905155432500),(212,774711505958502453),(213,1026915284316102788),(214,1026915284114505781),(224,37480722248663321169739820),(225,10847144912193109426215),(226,10847144907794660253702),(227,572019281996021847),(230,163423802734129352690551111686),(233,77380587593306240353304628),(234,16980426854),(235,5172588922933320084013672874475682),(238,77077913371533558110601384),(239,1035923583082487942),(240,508960089374457885),(241,1085493418036617350),(251,26296461114090894016036871),(253,76772102770831514504233040),(254,62129789706317),(256,508967237811183693),(257,70126220757660545743331415),(259,3911173669917072728105),(267,1966243),(268,22542136090629),(271,224307217989731),(273,1806001728584532012),(275,563017031214661709),(276,1148550411500232873),(277,1966192),(279,172883715414947216320500868356935667630124),(280,68726725271643),(281,38387490413872933589409831),(282,47832446869511),(283,102266259734690),(285,29140346839060),(287,572018181410316326),(293,105016045478050),(294,68725986951197),(298,132506655170733),(299,72846230222467897685475381),(306,30239925592079),(312,30240126795781),(313,42540468498610616544949466179185377464),(315,9371508999327767511101),(316,3800484172986658881542),(317,3763487110844574400551),(320,14610298719827592028177),(323,1139543212245418148),(325,32040334685965505014628383),(328,1153024871049330721),(329,631423775873361286408464285858),(332,77378041681403195285545105),(336,8523251547150365376647),(338,77380587593332631719485585),(349,311992928684886119410523422742),(350,12282388532),(351,12550823988),(352,12013690932),(355,1153061709319864372),(357,3726683693039764267029),(363,1010193228122421062063626649629),(364,101715899752500),(366,100061329752084),(367,846777896961998900),(368,828760198978109492),(369,846774597487591476),(370,846777896022474804),(372,56631157776391),(373,17044376567816),(379,887277853652852772),(381,29139809861637),(383,563009331076177940),(384,855785096552431766),(386,4990069518815260242032003168616598),(388,213861857525859),(390,20771479608897131142536888386639151108),(391,101717107875892),(393,12416524340),(394,101717040758837),(397,33539064520726),(398,314474553079809161883411824695),(402,85767678763029),(403,140200014569524),(404,131951194325124),(405,571996610207115187458072174742),(406,1031429330310545460),(407,563017031214342189),(413,2150098844510410864821969250082820),(417,30238717501460),(419,2535581006945450578922960612229140),(420,309517050082104427102773518358),(421,572010484829118496),(422,139103723774005),(423,6308945939),(424,38387158331941710465400836),(425,12684992564),(427,1148557005549920429),(428,631422266376491896438263136413),(429,53332421566486),(431,307041169708493860410606764060),(432,139100905906228),(433,110621398517234025747955790),(434,55529833930793),(442,69825498374175),(447,33853944789822183766851600),(448,69827377741871),(452,1148522920622260386),(453,9445881510650212442287),(454,454917441991213061),(455,1010196855158174857030407831584),(457,262474118076930293647676858374),(458,572017632124198943),(459,563009333559205917),(462,9335137998565172445353),(463,563012082607030340),(464,549493036447866899),(467,77078356133923174164365364),(473,1769950940997263366),(477,216060880781411),(478,20605184110272661205574135652058136604),(479,896305396087570564),(481,124804368744580),(482,17614238570641620622588717937046110212),(483,178125984538628),(484,77078097870489597529219142),(485,132506520928461),(487,450583),(489,119989097627480888594112530),(490,572013781216280623),(494,1468229559387799623),(495,1468220762757849094),(496,1468229558850871302),(499,1260136399559208892119734373530681077569470468),(500,9335137996365947863209),(501,126457663250566),(502,53328394502164),(505,14647012062340917231639),(506,8560329651541592694839),(507,1031425481684066356),(509,131956228079773),(512,4612140932571314167849),(520,15053020595190753755202),(522,139646433239132),(524,51682885427219),(526,138553297854620),(527,563017031214809165),(528,8275532637455768428794750962253856),(529,8275532637455916043283586448203842),(530,572025878662996015),(532,69825632854047),(533,307041169708493862060008423452),(536,8412278309693826760740),(537,68914527674210739202826327),(542,14647012066189341933572),(544,138554573168781),(545,127558852305022),(547,12416639028),(549,69827377635407),(554,7181492262),(555,1153061706366836926),(556,131949919002691),(560,2150098843603716459575852614696964),(565,38387453335714109019439118),(571,56630687965263),(572,8052379075887457752606388582162453),(575,563012082002665501),(579,1751949738842415122),(584,140204712779959),(588,3726584609449915523078),(594,74357498236005660521848887),(595,2576175538829833561149505236582446),(597,262470492037476332791379714052),(599,262472003489930288054682533909),(604,8560329696077518348423),(611,8275485590898055752009130818682912),(614,74355690216365974753656884),(626,69824760176693),(631,436893149621911583),(634,6107619359),(635,314468810017930061362114166815),(639,14647012062338702442500),(640,2150173131189928875084353894891550),(641,2555846082366163931527589801771038),(655,1639378441399312433),(666,9408965512754819350718),(667,20937876497287303204485386083500482613),(679,15301697604),(684,591805464962388550286618984615),(689,563017030140936269),(690,139104328851662),(691,68725651234869),(701,67627347927078),(702,103915527094324),(707,68726724976693),(708,563003284902903825),(709,572019281996005467),(710,56630687752199),(714,1842008535035191302),(719,14647012066189342318596),(720,314468808947924322346483367973),(721,540389502315041636290327342778908640903172),(722,13429788191944442740780),(727,9408924972660920205351),(728,563017027187785773),(729,309517048569435384261571362857),(730,17614360195764927819169330526232313860),(731,1085493417566609553),(732,1135039063399170220),(733,12684861492),(740,53332152672276),(741,572024229798355023),(744,490925348289355796),(745,33854018585804027250196524),(746,20937876497283977403954211360545759262),(747,13503584176538181550126),(749,1108018014988288207),(750,1376296),(753,846777896961876020),(754,15089828501748629897236),(756,508963389520404559),(758,1144046262788341934),(759,14647210247115820941390),(761,1144045712428351662),(765,572024230469034015),(769,9777179714920376401947),(773,68726255394893),(776,1148557008704086178),(778,172884213733439056668080114705259582291998),(790,8275532640176109835900290660417602),(793,22542068924433),(807,17614360195764928077464281604348329988),(810,311998672742772290377430056989),(812,572024230469304367),(813,314474553079610977659002355718),(815,631422264568445249989882159196),(817,3557064723),(819,307041168527744598310457147414),(820,563003285573984285),(826,572019281593229374),(827,8275532635339816171544027934752785),(829,562979093835259945),(831,8322375767),(832,1010196854899879905402200621122),(833,463926293533294599),(834,4685981958108189401125),(843,21104029967045927035778136684175474718),(846,1144019317236408417),(847,1153061708313116862),(848,62125158744081),(854,1157564758318620829),(855,1751936540138848260),(856,56631426015279),(857,1769950938648330244),(858,1787965337157812228),(859,37783470270965980770877486),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,125908846542995),(864,19948751844240868136501252),(865,8449599681042431770676),(866,3252489),(867,3318025),(868,3350793),(869,2292179711394285029385142635282476),(870,3219725),(872,3186959),(875,56631627382820),(876,846777897297674292),(877,140200014692404),(878,3350807),(879,3219739),(882,3318043),(883,3350811),(887,3219749),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(894,10134659206),(896,3350823),(897,1769972931565568044),(898,14352044320389790793794),(899,1783483730447679532),(900,14499618272979467206722),(901,1819512527466643500),(902,1842030525603495980),(906,3285297),(908,53330005188628),(910,828760199582089268),(913,15089995132187204485148),(914,140204712960173),(918,1416263395516112259984570931658178929761861676),(919,3350847),(920,47833453936695),(922,508950742452011053),(923,1022420481855488052),(924,70126147029240944149037108),(926,3187015),(928,3252551),(929,572025878663061566),(931,14794766178158820032578),(932,14942340130748496445506),(933,14610298737421724516418),(934,1824007332880343058),(935,1787978535861379090),(936,1801489334743490578),(939,8275537588913694137928542201675842),(940,3318097),(942,1139543212245262498),(943,27204004155144888637243396),(944,15053034108739421585474),(945,3187055),(946,3219821),(947,262474119257706582842947330054),(949,4612194980714175078420),(951,572025878931587117),(952,88859848194340626935234600),(953,80273342496875),(954,68723033800733),(955,17614238573116593933007789571059007492),(956,139100503048244),(957,1134987379439861884),(958,3285357),(961,1143994578694602878),(964,572025875844210733),(967,80273342496854),(969,2068969203677620443952951140073476),(973,657604719426961424),(974,69827377619015),(975,463926289976598566),(977,69826370846779),(978,563017030879158349),(981,1906761924259398075710938697220100),(984,1842020080779714564),(989,2150170653798176453410861072367660),(990,139100503179316),(992,621520257440857817149086294038),(994,80273342496864),(1000,53327656263688),(1001,103366375276596),(1004,9408924967160140628130),(1010,80273342496798),(1016,69825498578975),(1017,1134976932334239774),(1020,307042076661112988414421516332),(1021,140204712886324),(1022,9408924946268010315828),(1023,51682885550111),(1024,436899747228942415),(1025,1134986279256858657),(1026,125908847050900),(1027,16980090932),(1028,121509860581509),(1029,54429382639636),(1030,81922609283100),(1032,1148555360108077278),(1034,2555860940669245102572236379209772),(1036,463924641380319239),(1037,38387195225429858958237718),(1039,47831507533831),(1041,47831507435527),(1042,68725986730013),(1043,1080964527896445060),(1045,855785096552194183),(1046,9445818437715709108369),(1047,140204713058509),(1048,68727664648261),(1049,69826370822199),(1050,55616048501530842670792756),(1051,486444288650321940),(1057,319781964573900807),(1058,139098019905668),(1060,140200013889559),(1062,1085468126852989064),(1065,12282208308),(1066,572025875709927444),(1068,1031427681043161140),(1070,666585525033271324),(1073,1491011),(1074,77380587498725151291490356),(1078,8560329707622524969126),(1080,62128782958640),(1081,103366442246196),(1085,14967087310),(1087,2150098844208105591415721020260358),(1089,92370050850869),(1090,68726725288027),(1091,29140413915141),(1094,32989308690452),(1097,218258158952452),(1099,125908846616723),(1101,77075810226508334890238102),(1106,571983915489803958286568579094),(1113,123616465476733269268643844),(1117,486444289657118765),(1119,563012081197621296),(1120,851249056633888804),(1122,144296839413308217334744189326923936202761),(1124,441403896880578610),(1125,70126220505419381507285014),(1128,4685936913316292403222),(1129,463926292795170823),(1131,144295842370696156140246871918623695454214),(1135,69825431330863),(1137,463924093772251215),(1138,69827377741886),(1140,38388006936217796809031732),(1141,69825297276990),(1142,69825498677279),(1143,53332152991775),(1144,4685936918815998140457),(1145,123615100264526885496700934),(1146,38388006936217796808704029),(1147,572025879736934462),(1148,1062975419295539252),(1149,51682885394454),(1150,34088551882774),(1151,140198269648982),(1152,61026586763311),(1153,69827377725500),(1154,436896996302069777),(1155,60480052568134),(1156,140204712886460),(1159,8322211907),(1160,572017632124526614),(1161,1044962122311065735),(1162,463901001410486280),(1165,1134976933407940663),(1166,30240126828564),(1168,262470492037476332793191841836),(1169,9408979020804116955332),(1171,572025878663061551),(1173,9408924972660920287408),(1176,2150190453584401461496005454520324),(1177,32039854985043497856811012),(1180,423386198426525717),(1184,454892702778163205),(1186,69825498669118),(1187,1148519070989205558),(1189,62125158727697),(1190,1144045712428294318),(1194,1085468676608802952),(1195,32989040254996),(1199,127558718603428),(1202,572010484829143110),(1203,2271904730338006202848682145497134),(1204,34088551882790),(1206,30239925518367),(1207,56627600588807),(1208,76171182117838041390874820),(1210,454892702644117542),(1211,115461875015701),(1213,563012082606932016),(1214,32989040255012),(1216,563012082606768164),(1219,572010484358971423),(1222,16912310364),(1224,572010484829044791),(1225,30240126844950),(1226,563017031214399533),(1230,252569087675446006927650267140),(1232,100064081739863),(1246,53332622934045),(1247,47834259308599),(1252,30239321489415),(1256,29139205685253),(1259,391851654179504150),(1260,463918595073040425),(1261,1044961022799282309),(1264,563000534983155732),(1265,98410317651988),(1269,572010484829044787),(1271,8117513256110117003314),(1279,563017031214735452),(1282,1153061699789250623),(1283,572025879535558743),(1289,9445818464106941358256),(1290,60480052420678),(1291,495452589698629654),(1292,69825095983126),(1293,572024230469492830),(1294,1237125),(1297,103915527094429),(1299,4501496501875354517541),(1300,572025878662602781),(1303,1144046262788087982),(1304,314470321470415540720478142508),(1305,727939572700690847966047551493),(1308,391845606865674271),(1312,69827377872990),(1314,609136323133165828765366542398),(1315,5839044627),(1317,139654889177183),(1318,8560329651540653170743),(1322,8523251547150365376687),(1323,33539064520742),(1324,1148519072331612326),(1326,47832446959624),(1328,572025877991768095),(1329,572025879736934494),(1333,69827377856604),(1337,77380661434325732129390767),(1340,55617339886213690410459230),(1343,66497856797758229383905413),(1344,56631627399206),(1348,463904850170945558),(1351,139100905914530),(1354,69827377872958),(1359,4612194980714644938793),(1362,69827176046639),(1363,563009333827960868),(1364,508960090381459488),(1367,2150190453584585897409895756611588),(1371,1787965339640979460),(1374,123314603042287727034376258),(1375,69826371133531),(1376,8275537589216073184804686313168962),(1380,88521222373392),(1383,436899747496984607),(1384,572010485164269597),(1387,69822679752751),(1389,391858250309730311),(1391,212945636025492529259076435972),(1392,47832447107091),(1393,563012082607079492),(1394,121502545199136),(1395,17046446175),(1396,571987392802971689),(1397,4161200147),(1399,572010485097168925),(1402,105011816611870),(1409,138553766846531),(1416,69825297080351),(1417,7584178256),(1420,34088551858207),(1422,16912310332),(1423,572025879736918076),(1425,37782916774036839080493084),(1427,76171181919654915889037472),(1428,38085074311364760144543774),(1429,563003834994483255),(1430,138546787393569),(1432,8389484636),(1437,68725651234845),(1444,486444287844851717),(1445,262472305868950137102397882384),(1446,277330608654923736974124138512),(1449,342311506240749574),(1454,122408425186410819356295234),(1459,119688342092277903713206338),(1461,14462814841979846115358),(1466,906210194089666827543604756526),(1469,55531578957860),(1474,29017208394613598147706884),(1477,8523702366),(1480,141295700902000),(1483,139644487041056),(1484,563009333827764284),(1488,69824827285535),(1489,283753167957860360),(1492,563012082606833700),(1493,26391030702085),(1508,77380661420849022000152751),(1512,5771812887),(1513,53332421533776),(1517,17614360195764928077450771906454241284),(1518,56631426162767),(1520,5172623582532897679568312717508646),(1521,68725651431484),(1522,62127776063527),(1525,68725987065885),(1528,126458804101254),(1529,563012083211083824),(1534,563012082606833724),(1535,1148550411634221218),(1539,62128917282833),(1545,572025879736918108),(1548,17114833053),(1550,69826371051551),(1552,563012082741321796),(1554,1035925232349929606),(1556,5839020087),(1557,9224480049372071608498),(1559,29139205857302),(1560,53329870954518),(1561,67074706038837),(1564,1148545463832297679),(1566,69825498636355),(1567,441397847553171511),(1568,5839020054),(1569,463926291520200745),(1577,14647165178680061501444),(1579,129757943210148),(1580,34088551882783),(1582,69822679785503),(1583,122608030015634),(1587,62128917299217),(1592,8523538499),(1595,124809335308436),(1599,1148557009375502556),(1601,53332152967199),(1602,262474118076966323544475885574),(1604,67),(1606,423386197419933718),(1609,53332622811168),(1611,8523251547150365376678),(1617,3763527634444456624148),(1618,88859848212345678522023942),(1621,423386197889835030),(1624,563017029805056045),(1625,563000534513369133),(1626,391858251249369095),(1628,309519165997544756919495245870),(1629,252559716987521837668862312452),(1631,262463237744553761983627837444),(1635,8892402627796626940069),(1638,262460819745340580137078677510),(1639,572017632325853246),(1640,119860593524832),(1641,262470492037476332790507159556),(1643,60480052158502),(1645,572013781216305199),(1646,454892702778335252),(1648,262472305979671133941301526556),(1650,8707908163811694452869),(1651,572024230469533775),(1653,119687567288493311217205314),(1654,77078245444448234050519202),(1656,311994441502579288907440308268),(1657,47832917008437),(1658,69824827506719),(1664,68726724984891),(1666,463901001746030614),(1667,1148550411634647206),(1668,32040297760945562395926534),(1669,37480611392548597035008028),(1673,463918594066391081),(1680,609136019573626447386241253544),(1683,69827377856572),(1686,252559717282696764445979361284),(1687,1010193228196248572405989523504),(1690,7181320242),(1691,279807395833728110513388732462),(1692,17614360195764928077464284904494039061),(1693,1148550411634393254),(1694,1031448572636012581),(1697,62129655373895),(1700,68723436593188),(1703,69825297096763),(1704,436900846203625504),(1708,14610330271413866733609),(1709,4095636590559383044100),(1713,68726725247027),(1717,238715522013962260),(1718,495452588557590569),(1723,1085497268072390852),(1724,98530332310453589293457414),(1729,69827377356839),(1731,1135026966690889852),(1733,141304357847136),(1738,1085493417432424617),(1744,563000534983155748),(1745,9445881440274957778999),(1746,4612194985664661921840),(1748,423386197420032007),(1749,17593662578695),(1750,47832312832029),(1759,454896551404675113),(1761,77380587363622660297048226),(1762,105015642783906),(1769,572024230469156911),(1771,572019282331172911),(1776,628947897750361596845895303334),(1778,5111761501465224958596606862622853),(1786,47832447057940),(1788,7010609525906457469073),(1790,572024230469533743),(1796,572024227046481959),(1797,62129655373872),(1801,132506520756388),(1804,1112516666678870180),(1805,463924642386616327),(1806,1035927981732978822),(1807,38085074311364760010285086),(1809,20937491084450417059085756914458673174),(1812,1044949475913162761),(1815,262474421489161483201370275844),(1817,15089828501747421814793),(1818,37480611392548597034950684),(1819,37480611401557445557133340),(1822,60480052453383),(1826,1148557008569884834),(1828,9445881522749001294014),(1829,2292174748450383325177172637827076),(1831,454892702778236933),(1832,2150098844208105591414070947512326),(1847,62127776047141),(1849,633902378470275652120437309614),(1850,20605326116852563957543899932555493420),(1852,22542136033287),(1853,9408884439714383716527),(1855,418872699906048006),(1858,508967235126427693),(1859,2150187984958800258231751212867623),(1864,1022421581367271574),(1865,124809201172684),(1868,98531217871284160153518086),(1869,33551602663466231138934790),(1878,15504023716),(1883,6442721309),(1898,950363987329343654),(1903,436896996301971476),(1922,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac43c485870e59 0x131432582e710c6 0x1b0a067ca6b097e 0x9c42d1418b81c6) (w 0x218c2768b670a16 0x109409841a385ce 0x33c0d186151482 0x349c199818b0f12)) (q (w 0x132426284bf0f8e 0x22a41ba8a6b097a 0xfc17388631146 0x30c2d385a90b1e) (w 0x163c2fa80aa8187 0x2332055c03f0186 0x5cc4c889110a92 0x13a405580fb149a))) (q (q (w 0xfc2b985a70186 0x264440d83508157 0x30e27480fb02e6 0x30a067c39d1151) (w 0x794067813181aa 0x228466d8bda819f 0xb9c43180d50186 0x2cc431580b30562)) (q (w 0x33c32587891a92 0x24740648805097a 0x2240f288f90562 0x146c31d8d77007e) (w 0x2ac2a081810a72 0x1542059c573079a 0x30e0db81f11c52 0x2342067c8391142)))) (q (q (q (w 0x6d474d418b81f6 0x158c4c8835b1222 0x231c466864b191a 0x177407d84e90316) (w 0x60405980cf0022 0x14e46bb85410a36 0x2242b983cd0156 0x1243f640ab807e)) (q (w 0xf3406188c7119a 0x4401f80890ae6 0x1e9446640b38bba 0xbc41ad85470ece) (w 0x187c31380fb137e 0x14e42c785830c4a 0x189c312851b196a 0xfc2b983cd0166))) (q (q (w 0x142c02840b38022 0xbc43148d63137e 0x1fb2061c0fb02e6 0x30c02487dd036e) (w 0x6dc42040cf8b1e 0x163c06180cf118e 0x23346828040819f 0x150407d80cf108e)) (q (w 0x15cc1e680b30302 0x106008803f0112 0x774683826f1255 0x15cc0208ead014a) (w 0x10617380ab0112 0x31fc309845f0145 0x169c41789230d4a 0x362051c573079a))))) (q (q (q (q (w 0x17445540b38c5e 0x2ac2fa8041019f 0x2ac2fa80ce8083 0x18d4317853481b3) (w 0x365409b41a38bbe 0x68e0d183cd0082 0x44406484bd18ed 0xf341e7815d0a2a)) (q (w 0x6ce01f80d909d6 0x44c03382a90419 0x195417741d98192 0x134c6b186730f72) (w 0x6f40ec8c77097a 0x1fd43f680c3035e 0x3a4c1e781b30fde 0x384c2a0858f0346))) (q (q (w 0x4405580890ae6 0xfc02080d90a42 0x5fc29b40c3879a 0x218c3f787f50fda) (w 0x674290862f05ce 0x6042ea82ce82ff 0x5fa0d1c19d0562 0x32463b84bd0012)) (q (w 0x30c0c0819d123a 0x3654055803f017e 0x3640088041079a 0x14342db81fa8187) (w 0x5dc24f83d700a2 0xfc044866d0c42 0x2942a0858f01f6 0x2ac4708573079a)))) (q (q (q (w 0x14602080d90022 0x255c2c3833d1189 0x1f5c06480e30226 0x14425e84c918ee) (w 0x233c2a080fb0b1e 0x30c05288e111b2 0x15cc1e685230a42 0x1040f280ab007e)) (q (w 0x95a028c0d90022 0xecc5b540c38912 0x26340d188cd037e 0x341c40284bd0012) (w 0xb3c1318319035e 0x24740648cf31326 0x441738863007e 0xac405580a50302))) (q (q (w 0x15cc4af819d0186 0x1441e58041025e 0x1f62020c0d901f6 0x281c13b4051896a) (w 0x19c42c786170b7a 0x1fd4154864b14d6 0x1243fb40ab91da 0x2ac47088ab01b3)) (q (w 0xfc0448573131a 0x197c00487e08157 0x21d40288d86825f 0x1aa411480ad025e) (w 0x17d405f80ab00ba 0x12f4020803f0ae6 0xfa415483cd1b2a 0x22a2055c0890ae6)))))) (q (q (q (q (q (w 0x1243f0408b8116 0x219c097c86f015b 0x177c29a417f90ea 0x18d41c480511d26) (w 0x22c25e8a6b082a 0x163c2d5817f097a 0x384c143895f0a82 0x15cc1e680bf1c32)) (q (w 0x5d2045c041007e 0x18bc31e8c251b8a 0x5d629c86170c26 0x11740ba858f0fe5) (w 0x100c00780bf07c6 0x15cc1e681a9006a 0x12f405588ed0112 0x5d601f808b014a))) (q (q (w 0x30ac17a82f90655 0x48c29082030c8e 0x5440483eb096e 0x123401f80a502ea) (w 0xf3401a840303c6 0x6a400780890ae6 0x1f620bac0ab0116 0x5d4028801508b6)) (q (w 0x3c01a840303c6 0x15cc1e680bf0352 0x146055808b0112 0x2ee1b48ccf0175) (w 0xe9402b80c10785 0x107405d8d210616 0x2944a685f30806 0x16f4317863d0d52)))) (q (q (q (w 0x93c2ac85390c3a 0x16ac6728249198e 0xf34028822504aa 0x12f401f80890ae6) (w 0x146055808b1106 0x17d402880a30079 0x2b443a40518112 0x219c02bc86f0022)) (q (w 0x10401f80510117 0x13a4474887480a3 0x219c43788770022 0x14425e8041007e) (w 0x2ae02885f500c2 0x21d2028c0510275 0x219c04480a3025e 0x2ac01f804100a2))) (q (q (w 0xfc020808a80a3 0x2fc42ef80b28083 0x924354861c8117 0x15cc1e685ab0a82) (w 0x18c02c40a38112 0x9f402f840280b3 0x178414b81c900f2 0xb0c4af82370352)) (q (w 0x15cc1e680590c7a 0x28c1c486450112 0xc2a02fc041017e 0x8140fc8403017a) (w 0x15cc1e681a9060a 0x28c1c486450112 0x17c37e8041017e 0x22e04583ea80c7))))) (q (q (q (q (w 0x7fc0ef86a91791 0x3a44185808b0806 0x18c4af86350c7a 0x15cc1e6805f0dfa) (w 0x28c1c486450112 0x100a02fc041017e 0xec019895f0116 0x15cc1e6805f001e)) (q (w 0x2fc05183890112 0x14840eb405f8082 0x15cc05f80a300be 0x1e6a02fc48f0082) (w 0x27ac16940638fa2 0x45a045c12307ae 0x100c2db806702be 0x32404480db0116))) (q (q (w 0x17c05285a70302 0x14e42d581a9007e 0x15cc4af803b079a 0x16dc03380628117) (w 0x2fc04583bf0806 0x6a401f80c90112 0xec1e685390b56 0x2132031c57312be)) (q (w 0x6a403181cf00f2 0x257c29c803b0b56 0x18e0208573079a 0x36c3c7869d00b1) (w 0x2242b981231152 0xec31e862f0082 0x17c01f80a5021e 0x14cc02883cd0302)))) (q (q (q (w 0x35c0d4408b80c6 0x16f41b480e9198e 0x13a4347869311f6 0x15cc16986230116) (w 0x18c06480410112 0x17c052803b0302 0x25c503403b807e 0x1f5c3e68a6b10aa)) (q (w 0xf12045c8250b0e 0x13a40b18aef05d2 0x235447088cd0faa 0xfac52384450116) (w 0x384201812307ae 0x32400780230066 0x324c78285168047 0x58c57781170696))) (q (q (w 0x1fd2019c4e9069e 0x1641b488eb19ea 0xcc3ea80db0786 0x238446684e905d2) (w 0x18bc06488a911aa 0x22c09140338c7a 0x371402c83c301b6 0x16ac64480230066)) (q (w 0xec14385410b1e 0x18c317863d0a42 0xf3405f80c900be 0xfc04485730bea) (w 0x35b438640238082 0x131419e8411012e 0x161c5358d27097e 0x228c45488a11072))))))) (q (q (q (q (q (q (w 0x33b40528c8912ca 0x100c1eb8bf108ba 0x11142ed800f006a 0x67c2c785a70b56) (w 0x18dc240809b0186 0x257c29c83cb0c62 0x2fc0118c77100a 0xfc0448573079a)) (q (w 0x10409d804100a2 0xf4c06585e4801f 0x179440f85948047 0xd627a828a8067) (w 0x127201dc033071d 0x139c2e083d9142a 0x106012830c807f 0x2442028c4e91221))) (q (q (w 0xb4a02fc4e90b7e 0xde2031c1e91262 0x120c397849f01f6 0x2c42044c9670eae) (w 0x189c165408b89e2 0x19645f2857a812f 0x96c2bd409b8b7e 0x6ec4b440a3954a)) (q (w 0x13c47e40ab86e6 0x188c65940bb92d2 0x2fe12288ba817b 0x25a2060c0bb1975) (w 0x1772061c3731c12 0x3dc35740d790b2 0xc03940db81da 0x16f40b840038206)))) (q (q (q (w 0x189c43381b90a9a 0x228c16889571ca2 0x2a3c12c833310f2 0x18440ea835d0f8e) (w 0x3861ae8325101e 0x1244192816305b9 0x306448487c70aca 0x38402e85f5113a)) (q (w 0x38610985dc80bb 0x1772081c5bb05c9 0x1aac0e9410f833a 0x12f417b84948247) (w 0x1adc27d849e82bf 0x5c6338867317c6 0x17720bac20f0bb9 0x1f04408417f92aa))) (q (q (w 0x32ac39884df07ae 0x3fc1b486430bb2 0xe14434889d0fd2 0x24ac22b8cd0833b) (w 0x19744098bff1426 0x1764321819d0d36 0x3fc646419d8d52 0x6762b6819c81ff)) (q (w 0x15741eb81af13ad 0x16ba0d1c0fb0ab6 0xda439882f307ae 0x176407d81a30166) (w 0xc643d140b38c86 0x6e622985d28367 0x1f1a0ddc8df1ba5 0x4443341d38022))))) (q (q (q (q (w 0x33ac011841083af 0x76618985dc8047 0x17720edc8450ef5 0x1a9c16341dd8af2) (w 0x78e0b5829883bf 0x33c20fcc2bd0999 0x85c06341fb8b02 0x7fe1dc84ae818f)) (q (w 0x24ca102c58112cd 0xed4016420f876a 0x28e13080a2805b 0x23d2109c5c7094d) (w 0x18c41e44217904a 0x8a628e8682844b 0x8b617389471135 0x1772122c29d0bb9))) (q (q (w 0x65c2ee4249853e 0x6560ca85dc832f 0x1772127c2950bb9 0xaa42ee4255854e) (w 0x9862b585dc84af 0x1772137c5770bb9 0x15c42ee42778ade 0xa1e18885dc84fb)) (q (w 0x177203ec07d0bb9 0x66c2ee407980f2 0xa2e18785dc8337 0x17720e4c1c90bb9) (w 0x7442ee41cb8396 0x6660cc85dc83a3 0x17720cfc19f0bb9 0x73c2ee407b80f6)))) (q (q (q (w 0x82e10585dc839f 0x1772104c2090bb9 0x8342ee42118422 0x6ae0f281aa841b) (w 0xc520d4c1e50351 0x2e2c30a41e583ca 0xa5e25f8ace852b 0x14e429e82530351)) (q (w 0x94e12b82108353 0xb5214cc1d10ac1 0x27ba14dcda112ee 0x19cc33784bd0c46) (w 0xa6c0c0853f0b1e 0xa6632382988537 0x176422183bf0ab5 0xa763c183c30652))) (q (q (w 0xb54313866b0a55 0x724511429f85a6 0xca413b829c8547 0x12643148ada84ef) (w 0x1243f2429d859e 0x1f143c781db0ee6 0xa9e42a80c483b7 0x9de3c1864304ed)) (q (w 0x158c02d844f0111 0x1d0c4938a071322 0xaa65d0864b09d2 0x218c5d5813903e5) (w 0x76401c413985ce 0x44c01382d28557 0xa1c12942c781aa 0x325c0cb8dc484a7)))))) (q (q (q (q (q (w 0x8220cbc28702ea 0x7641d442cb83a2 0x142432c892085b7 0xb7632584c509da) (w 0xbb60cf83d11bc9 0xbbe0e8828714b1 0x40a17ac2870605 0x151c4c9410381c6)) (q (w 0xbde31280fb137e 0x291217ccc770a7d 0xc0418383690c7a 0x191c0e888a501d2) (w 0xc06015819285fb 0x37f45bd817d0e15 0x304c58f83370ed6 0x22dc325859101ce))) (q (q (w 0x22c443e889d02f6 0x22d2073c8b50312 0x23020bec8ad17fa 0x67c4ed43058302) (w 0x65a183c2610a42 0x93c0d682370586 0x7441088175048a 0x38740ba419784fa)) (q (w 0x92407041ad81c2 0x2fcc1338974848b 0x1c0c5b542498506 0xb0e19b888c84cf) (w 0xc2e250844d093d 0x165c6a488f30821 0x1914149430d9972 0x744130886c8527)))) (q (q (q (w 0xc0c125820a861f 0x290435887ba8497 0x14745188691120e 0x63429543038c96) (w 0x13a417443118b3a 0xc5600788ac8627 0xd4c2be81c903f1 0xc661c2882c83f3)) (q (w 0x13207fc4eb01fd 0x540ed432983b2 0x82200ac01f0036 0x65436c401b9056) (w 0x1cd200fc28b06c2 0x12a4464432b847a 0x5960b2837a8663 0x1b2a19fc16b0f51))) (q (q (w 0xd4625f84c50cd6 0x13ba0b0c1610229 0x6bc104435388ca 0x218c1f981108413) (w 0x202c652435585ce 0x1ad21aec02707be 0x29cc73943619b56 0xbb613782ec86cf)) (q (w 0x147411483df1949 0x9160ca82448453 0x6b2014c0290dad 0x37e2032c17500ca) (w 0xa8c108417584aa 0xa1c12a807d02ea 0x29cc19989e2835b 0x195c2488e7304e6))))) (q (q (q (q (w 0x9ce1c286450d4e 0xa8e12a807d01c1 0xd4c3a580eb06c1 0xd8606a80cd02ce) (w 0xe1e0888e33022d 0x7f619881fd19c1 0x78201acc930069 0x2d430d438982c6)) (q (w 0x1aa43fe857d0bc2 0x18f414c40b58b76 0xd5c053429985de 0xbbc1c58ed50c7a) (w 0x1a9c1c2828703a2 0x1e403d827686af 0x454066807684ef 0x3164079896d004a))) (q (q (w 0xac403bc15d0e32 0x2ca414181ee8717 0x7a448e43919c3e 0x37c53f82e28733) (w 0xdac1b8870681bf 0xb0462f4125824a 0x1ac35a439b857e 0x1af4210874a873b)) (q (w 0x44403580cd0d6a 0xa5c1a982fb022a 0xe962628aa88747 0xd4c14b84ab0745) (w 0xe8e0ae83a505f6 0x18041d6c4690b49 0x20340b18346875f 0x142c11343b18192)))) (q (q (q (w 0x1bc0208e2f0c46 0x27640b98ae105e2 0xd6c0db858d122a 0x3424094404181f6) (w 0x4a62328469157a 0xbcc17882b704cd 0x1bc5d58a5c844f 0xefe3058470876b)) (q (w 0x2c615c80b105e1 0x1c1a15cc38510e9 0x62414e43c189fe 0x562688014853b) (w 0x74009801903b5 0x21a441287c28027 0x762a481fc8033 0xccc0c0810f0861))) (q (q (w 0x374160887305c2 0x9bc0cf80e083fb 0x32cc49040e180f6 0xef428c419f99c2) (w 0xf0e55b8992877b 0x235a175c0f305d5 0x45c08a80cd01e2 0x38d44ab43c582ba)) (q (w 0x240434a43c9923a 0x6cc68543cb86e6 0x28c41ca89208367 0xb4471b82d2879f) (w 0xf141ce874a87a3 0xa14302439d86a6 0x9945f2846a850b 0x37146e1426586e6)))))))) (q (q (q (q (q (q (q (w 0x1f412982a50392 0xa1c12b81dd08fa 0xcf438341c98026 0xa9655b8253866e) (w 0x8da176c07b05d9 0x4c2be42378026 0xf7e0098dc487a7 0x39121acc01306b1)) (q (w 0x4c43243e38026 0x1d6009807487cb 0xcb20f1c01303c5 0x4c3ae432d8026) (w 0x29e00980a687d3 0x6b2091c0130245 0x4c05a41ad8026 0x65e0098196816b))) (q (q (w 0x7e21abc01306ad 0x4c12541f98026 0x4e00982928497 0x8ba149c5e7046d) (w 0x192c27484bf098a 0x29540708826845f 0x244c6f08383049e 0x191c0e8827d0a42)) (q (w 0x171427c8a4081c3 0xfbe411887e87d7 0x13d447283810189 0xbc10743f189e6) (w 0x3ec1588e2287e7 0xa6613e829887f3 0xb141438277032d 0xb213bc68705de)))) (q (q (q (w 0x9842ae42ef898a 0x29a130c52103a2 0x112428140a78332 0xffe0b38daa87fb) (w 0x323420c805b08c1 0xcae1958d0a8827 0x1452149c2930d45 0x12fc2b3441582f2)) (q (w 0xb1c1ad8e2e8833 0xd3c15880fb1322 0x1e40ed441b89d2 0x3e435a407b80f6) (w 0x19b46b18177110e 0x142c2b387071972 0x38ba210c4e10076 0x1096262850b069e))) (q (q (w 0x10c655382cd0ce5 0x13a402882331919 0x1fd45d088748467 0x4c60988ca28877) (w 0x1be410d81c514ad 0x3b438d86b3068a 0xb9c431866701b6 0xe4c1e140db8482)) (q (w 0xe4e17388630e0e 0x996158890104c9 0x23f408d8ab70dc1 0x16c1b6832309c6) (w 0xdd417388630ca6 0x334069897d0056 0x2a21bac2b105a2 0xac0668bdb0486))))) (q (q (q (q (w 0x218c158897d05a2 0x8f474240a985ce 0x18ac5e98486847b 0x90e0c986ed0612) (w 0xf0e2e284ed0d1d 0x1f0c221c64704c1 0x16ca226c7cd0f96 0x2e8c6e9444f86ea)) (q (w 0x75446644518506 0x74e0e987d483ab 0x167a22bc01100b9 0x159c659870704ce) (w 0x23fc0e9445b8562 0xf0616183c088bb 0x8f411d868505a9 0x28cc35a423b8b7e))) (q (q (w 0x3e432d445f8df6 0x192c1978a1907e2 0x23940dc8a9488c3 0x17445541b9818a) (w 0x112c135820480bb 0x158c52088e5097e 0x192c27888ed0fe2 0xcf42ce8d2688cf)) (q (w 0x1e1c5b3836288d7 0x215416181b888eb 0x160450388b088f7 0x231c02488ae890f) (w 0x30fa246c19d0913 0x123e57589450ebe 0x34e2248c33706e9 0xddc54a44998562)))) (q (q (q (w 0x4445b44a18b9a 0x75e0eb8874894f 0x12a619e85d105fd 0x9064ab82411239) (w 0x192c5528d8312e9 0x5626a80148957 0xc064be830112ad 0xa1c0ba86ad03c5)) (q (w 0x574577844d10ce 0x78e1b48687018a 0xc0419889bd1a15 0x25143d381e30562) (w 0x181c3008abd0b7a 0x7045ae8c67051e 0x1c3410f870b0bea 0x1c1c37887030e22))) (q (q (w 0x17fc3b08c0683c7 0x1faa226c0310d2a 0x986433864704c2 0x1fb422684af8b7a) (w 0xe246858301018a 0x78c20284690fe2 0x78e38687070de2 0x1bfc1dd874d187d)) (q (w 0x25a405d81c50df2 0xdb41ba84e315d6 0x41c02a405b80b6 0xcc428a83bb821a) (w 0x23c5ae81c307ba 0x1bdc39e8309157a 0x1bd423784690da2 0x64c12186ed0de6)))))) (q (q (q (q (q (w 0xb440d0802b019a 0xf0c04582b3059e 0x12bc3f6402b8ca6 0x16c01583350366) (w 0x22ba015c1e30116 0x16e43388ad0886 0x1fe2015c02b1139 0x1944276860108d2)) (q (w 0x30c1e58ad704ca 0x13c41ca40c38b8e 0x1f8418787ea8343 0x6843f68261145e) (w 0x96434385f50186 0x1402061c02b0b8e 0x9943008871085a 0x78e2e38ad718ba))) (q (q (w 0x28bc434830f1159 0x1a540f1805b0bda 0x30c0dd88df0ca2 0x17d401582590b8e) (w 0xcec4ab402b8d0e 0xac40698c311c9e 0xf4405d80da80b7 0xac448e89571282)) (q (w 0x30606089688187 0x181a0ddcd371a5d 0x12ca0f1cbd3144e 0x17dc28785290c4a) (w 0x6ec20383c703c6 0x1a343448c67051e 0x1c44386873b0b8a 0x2d7456041e38e06)))) (q (q (q (w 0x78c1ff82010062 0x4644c98047022a 0x342c3728ab712fa 0x1c3438587070726) (w 0x35406680c106da 0xac462e805b0186 0xacc19a82d08187 0x1c2c5ae82d683c7)) (q (w 0x58c1c481e30e1a 0x10bc603425981a6 0x34dc0dd8529051e 0x1c0c388870d1242) (w 0x574078811084cb 0x14132894506f2 0xb4416a8627031e 0x9643818d0b0e4e))) (q (q (w 0x1cc23783bc800b 0x25040888117008a 0x2dc039811284cb 0x1e3158751000e) (w 0x143414786070a4a 0x1b14387826502ce 0x25043a587050e8e 0xa1c16540b785a6)) (q (w 0x99608b806710ce 0x1fc21b8527000d 0x1c5c38a86cd0d8e 0x59c285828f0e22) (w 0x164c303827f04ca 0x6044a280b708d2 0xb4c1e887ed1a9e 0x194c045894105a2))))) (q (q (q (q (w 0xac06180050566 0x27a003c5c504b2 0x1a41ff84350096 0x6ec1478167180e) (w 0x1c443868921157a 0x10c0a6407f8e06 0x23b40788115095a 0x138c4a2837902ba)) (q (w 0x1c0c35d872700fe 0xb34191407f8e16 0x1b8c2fb811b0a5e 0xacc3a3820f077a) (w 0x74413e820a813f 0x9fc0c08867050e 0x164c28c860716f6 0x15204fc09f08d2))) (q (q (w 0x23e0e183dd011e 0x1bec3a086b50da6 0x23a05bc74b0e12 0x23e36886f70e7a) (w 0xa3c388870f0766 0x2dc078c5930c0e 0x43408381670a1a 0x1fb43298693013e)) (q (w 0x354066807f0116 0xac06185c5000e 0x11a4078409f84b2 0x10540868107016e) (w 0x96404f868d18ce 0x354066807f0116 0xac06185c5000e 0x191c13e855c813f)))) (q (q (q (w 0xcc428d886703a2 0x2d4c0478732816f 0x17dc3128529078e 0x1444259810d020e) (w 0x319c18f80b70a2a 0x27c20384e3128a 0xacc329808b0fda 0x1c06a80cd00fe)) (q (w 0xac06185bd0b8a 0xacc1e18004800f 0x1802002c2d10c46 0x18ac603828f0a4a) (w 0x2d740ff835f0e2e 0x194c167868f09c6 0x354100807f0566 0x9640d98005019a))) (q (q (w 0x319c1908030800b 0x13b423286750786 0xac0618007000a 0x1e0228116800b) (w 0x442018c0d3185e 0x289c1674007800e 0x16002889c808b 0x2ac4a0843d16cd)) (q (w 0x1fe15883cb06e6 0x1ca047c46f0509 0x104431186c91282 0xa04fc6751ba6) (w 0x181455e86c90dba 0x45c018809f04ba 0x6840b18c3115de 0x171c100807f011e))))))) (q (q (q (q (q (q (w 0x1c841a282d08007 0x374c4a287490c46 0xe3203fc21b0cea 0x188c313868f0a1a) (w 0x1c039409f9282 0x2d9c28686c5022e 0xb443918abc8157 0x2ac34786230ca2)) (q (w 0x1fc12e8605013e 0x23c100821b0006 0x12c136407f8b8e 0x10c136404b809e) (w 0x147c0258115008e 0x97c02a4043877a 0x41c2868be50c0a 0x1d041ee8043021a))) (q (q (w 0x1d2c294877f0b2a 0xb430f87490822 0x19d46e989450d2a 0x10e06985c70402) (w 0x11434583bb0829 0x1d3c04b834507ba 0xb439085950e82 0x34c3a484110e96)) (q (w 0x18142328abf019a 0x98c134825d0c02 0x86c100807f0086 0xac002889d0b8e) (w 0x7ec22982d6800b 0xae0b181e30e1a 0x45c4b4815d04c1 0x64c0008027038a)))) (q (q (q (w 0xacc377870105a6 0x175c0fd87850f1a 0x382a000c5bd1142 0x1d9438985a5051e) (w 0x2ec0e286f90df6 0x145c0ae826112d2 0x1014232845318ce 0x62de88a10002)) (q (w 0xf4415982b102c9 0xa3a000c02b0002 0x17fc300871108de 0xe240f181c10e06) (w 0x10e1ab88aa8057 0x11630083ad0c09 0x59c3b28713051e 0x71413886f90df6))) (q (q (w 0xf4452b80f70182 0x24744ab866701da 0xac4000802b0792 0x2284454804310ce) (w 0xa3c2d28b748003 0x11a43b187810e26 0x1bd4378846f08ca 0xc044be82430dda)) (q (w 0x3041338b290642 0xe2c00080d5019a 0x228402188670562 0x117445540019152) (w 0x10c433805b0057 0x645488a10002 0x11e08b82710d81 0x12e5f2825b075d))))) (q (q (q (q (w 0x12c4b4825d0089 0x58c1a2871f0efa 0xaec07b80ed008e 0x24041c58957011e) (w 0x228402188670562 0x2274000821b1152 0x36c0b18046808b 0x23c15d80f701da)) (q (w 0xe2c48e89571282 0x10c43382b11202 0x445488a1008a 0x34c0154001913a) (w 0x76a000c0050002 0x832002c307112e 0xf4433402b80fa 0x434384e5007b))) (q (q (w 0x228c00080cf1152 0x148448980048003 0x66448000800b 0x75c1438a4b05f9) (w 0x1160ea86871236 0x60440182550055 0x51c1fc897d094e 0x8d402981150946)) (q (w 0x264c0d782631976 0x3ec67980d5019a 0x9f4487867f1946 0x400881d5008a) (w 0x39ec0538eac8057 0xa1c13b8ed50a42 0xac0eb82b903a2 0x75402288e104fa)))) (q (q (q (w 0xfea000c0010022 0x3c29080051872 0xf7c17a400584fa 0x139447f88aa8057) (w 0xd340008241064a 0x1ec0cb404783aa 0xac2fa80e1058a 0x191c0e8803d050e)) (q (w 0xd3411c868710ce 0xd3402388670086 0x1fd2015c1d50002 0x14c08a84a3028e) (w 0x3344c98cbb046a 0x328c07d8cf301aa 0x10e4548895042a 0x9dc0098e7b046d))) (q (q (w 0x4e0e8827d050e 0x114470804303ae 0x8e40ea802b1152 0x33743fc40018002) (w 0x181456f8465056a 0xa0c2e38dd70342 0x7840188aef05f6 0x228c618816304b2)) (q (w 0x19442fd87068057 0x3ac73c404381d6 0x17ec38587070d76 0x1ac69640458ca2) (w 0x7d40f7866300de 0x11e0c182150512 0x12e0ea834d09c9 0xbec649804306bd)))))) (q (q (q (q (q (w 0x23b404583530222 0xac3f38ae702ba 0x10e34388a310f2 0xd4c649804506bd) (w 0x2b9c0ae88ed0116 0x35406980cd0fce 0x11c44e88a30086 0xd3443c8687007a)) (q (w 0x10e000804b03aa 0x4021834d00b9 0x356c028404383aa 0x40407d8991110e) (w 0x116274834f0562 0x11e45485c90fe9 0x2e5c27a835302f1 0x235444a87f5165a))) (q (q (w 0x1db4267404b9152 0x165450c85151926 0x7c40358109021a 0x80c46181af0312) (w 0x12c46e856d001e 0x1140eb804701a6 0x22540ea800109d2 0x11602186871152)) (q (w 0x3ec4c9839914b9 0x22a402284a68097 0x3ab446140458086 0x13e4be8dbf0302) (w 0xeaa02ac1290655 0xccc18d80551722 0x6c40e9816b009e 0xd6c61883690f6a)))) (q (q (q (w 0x24140f288871326 0xac408080fb19e6 0x22540ea800105ce 0x10c02288a911aa) (w 0x13ac649839c809f 0x3343fa8b2d09ea 0x2254000804701aa 0x602188a911aa)) (q (w 0x446e856d00e9 0x23840ea804f03ae 0x22a42538043008a 0x9640d940018086) (w 0x16fc41980a9047a 0x23a021c2b107aa 0x9c436087070b86 0x90408b835501da))) (q (q (w 0x30c40b1803103c6 0xc6173886301a6 0x3dc0768271197d 0x30c40b181e30482) (w 0x116173886301a6 0x255c1e483d1091d 0x11417388630562 0x12641668374808b)) (q (w 0x9e40c6818f008a 0xb9c431851d1032 0x375a022c2b107aa 0x26c05180031cea) (w 0x784577823b04b2 0x10aa001c0d302c6 0x13c43f883530b16 0x8aa023c15d11da))))) (q (q (q (q (w 0x11444f800f0086 0x1f1a021c8a310f2 0x22ac06788ff0062 0x1f9a018c8a30086) (w 0xf40018043808e 0xc445188790d0e 0xc9413940038002 0x22ac06788ff0bea)) (q (w 0xc443382870006 0xe00880010a86 0xc60088bd11a09 0x10c0698d6b0055) (w 0x228c43c88ab007a 0x400884570062 0x19fc45140038006 0xe001817a8057))) (q (q (w 0x23543fa8b2d0069 0x22a43fa803189d6 0xc45b80010006 0x84c16e8a6a8003) (w 0xe54a88e5128a 0xcbc1d282971241 0x22c1a985fb1146 0x32243f3846702ba)) (q (w 0xa9a01ac0010c96 0x314c6a4403d8586 0xa54062874b163e 0x30f419783c308c2) (w 0xf406a864b0ac6 0x121c49384e911ca 0x1e7449c834a8087 0x1064044404589d2)))) (q (q (q (w 0xf40218045040a 0x249c50388e50ac6 0x121c024813109d2 0x43258035187a) (w 0xac403b87e6806b 0x1413b40439912 0x10c43388ab000b 0x209401a87c71142)) (q (w 0x2cc422d40438002 0x36a408a84eb0a16 0x264c1318cbb046a 0x33cc07d80d5019a) (w 0x11e1588ca31852 0x4c13b81991d59 0x13e3eb80190027 0x13c3fb80050fc1))) (q (q (w 0x10c3f68825008e 0xa62002c001006a 0x23bc43788d907ae 0x11c00280490912) (w 0x1601a80430002 0x1af201ac00f0fd5 0x39bc30f8abd1032 0xb9c43182b10b62)) (q (w 0x11e1378c568087 0x227c027c00f0455 0xcf44be818d0086 0x4440de8499019a) (w 0x2c641b5829704e2 0x1f9c0ae80f312da 0x228c17388630562 0x22046668a808087))))))))) (q (q (q (q (q (q (q (q (w 0x2e1e783b70016 0x349c2c782570c2d 0x774007800b067a 0x2904231822b0b7a) (w 0x22c14b84c514c6 0x23b425084f10fe2 0x10c45187e702ba 0x4002864b0b96)) (q (w 0x1c1ae80ea8017 0x6b202ac111022e 0xd8445587a7070a 0x8a444f826f00aa) (w 0x1c243a586ff0e7e 0x21e41a983a50e92 0xa5c43388250f8e 0x1f9c06788a302ba))) (q (q (w 0x1400080430016 0x94c25f89028017 0x3542ca86b50822 0x23942b1841b007a) (w 0x249c2748049069e 0xc4c61e85cb090e 0x1ad439440438c96 0x161411083a106fa)) (q (w 0x13140908df480ab 0x14dc22d84e70a16 0xbdc6798c2900aa 0x6fc15882c706b6) (w 0x15607d8993037a 0x3245a988050a9d 0x37d41a784bd0902 0x13ac00484091a6a)))) (q (q (q (w 0x6fc02a804902ba 0x10c15880fb1326 0x145412d8da48013 0x32942e1849b0a9a) (w 0xb4c19e86270e1a 0x1c043d8802705aa 0xe3c0888117000e 0x131434040078586)) (q (w 0x12cc1a7811880ab 0x16e27084830c9a 0x15402d8cb91a5d 0x1ae4372870f051e) (w 0xb4202ec70d0e16 0x143c1a88be519ae 0x2c9a03ac5c30586 0x643ca828704aa))) (q (q (w 0x5d43cb40198cca 0x59c57a87e1050e 0x1d44f083330086 0xfc161816700ba) (w 0x640048007104a 0x17403a89e10666 0xb0c01f85f5104a 0x24003816702aa)) (q (w 0x1e00080050016 0x1c19e859905fd 0x189470d40078002 0x1654459811507b6) (w 0x33406a838f0f62 0x142c21284a28033 0x108c717407786b6 0x35471e8a170b2a))))) (q (q (q (q (w 0x64083835b019a 0x32e419e867280ff 0x159c03f85c300ba 0x59c083835b00ee) (w 0x209400380d50032 0x14005803f0002 0x11dc28b40078fc6 0x189c652401989ce)) (q (w 0x9c28b82d30936 0xe1c3d8875308e6 0x12fc02a87050e02 0x44407c8117098a) (w 0x358c169405d8032 0x9e036802706fe 0x9c3d886770d81 0x1464270849b102a))) (q (q (w 0x10c00c805d0a2a 0x3bc07c81170586 0xb1a013c0090222 0xd4115405d91f6) (w 0x1b40c7829e80db 0x1c0a036c0550d7a 0x189437c854b0b9e 0x1b41ec88e30ee2)) (q (w 0x2428582e9069e 0x1b625480270586 0x2e2014c18f0051 0x1b0403982b50c06) (w 0x126c24b81130052 0x1d52014c3db09c2 0x2d34239805b0dbe 0x205401485110c16)))) (q (q (q (w 0x12a41618043104a 0x1ce5ee88008053 0x1b401a851d0052 0x12a401381670456) (w 0x16543d883fe804f 0x154263402981aa 0x452014c5890052 0x22cc3d886251c36)) (q (w 0x12fc02a8e2f0b2a 0x6406680d5098a 0x2d34305803480db 0x1b428a851909c2) (w 0x9c11580190052 0x10c42cd8e2e8033 0x3541158035102a 0x32c2014c567019a))) (q (q (w 0x1cc014406d817a 0x1dc03680350a3a 0x35400c810706b6 0x1f8c1158043004e) (w 0x140058001000e 0xdec0a940078fde 0x1b041d9809d0e4e 0x4441ed834f0a2e)) (q (w 0x88410e8115004a 0x5744778c8309d6 0x24003804901ea 0x4002800b0086) (w 0x21a2003c7e9000b 0x2e45788b90026 0x2272009c3f50639 0x13dc50d4019800a)))))) (q (q (q (q (q (w 0x23dc20f832f08b2 0x9e32585f50b7e 0x22bc43484431159 0xf6c418836315c6) (w 0x1e743c686bb1242 0x16f42d8870d0e16 0xddc5c587ff00ba 0xee4312848506de)) (q (w 0x13f45d08c1d0c52 0x3d43258cf514c2 0x1654316402989ea 0x76c0b78058806b) (w 0x125444b8c770c7e 0x11b43024059879a 0x1c2c208814b0b86 0x159c0368445023e))) (q (q (w 0x1b8c02c84bd07f6 0x1a42ca800d0d76 0x6b43d4815b022a 0x17d4332826f05da) (w 0x35406487c91162 0x10bc0164059819a 0x17a42c88c210862 0x13d46d68059115a)) (q (w 0xb645880f51882 0xccc456859105fd 0x1ea40d6817504de 0xa1c016811102b6) (w 0x1f244348645070a 0x36b407a800b1172 0x3d40fb400b8052 0x30a43c98ca2805b)))) (q (q (q (w 0x56c1a786c080b3 0x1766fa8a5d0292 0x32cc0bb8d430039 0x22c4327832f0b32) (w 0x16417b805d019a 0x25b41638371005a 0xac46148cf31472 0x2e6d680f50016)) (q (w 0xa1c1d4800f06b1 0x21a412b83851b16 0x8ac0ee88b90f92 0x3c18888ac803b) (w 0x17417b88b10932 0xb1c1b8802d00b2 0x30a46798a3912da 0x2c115801d0562))) (q (q (w 0x6407a8dad0052 0x160028001000e 0x286424e80f907c1 0x1e20584f30906) (w 0x1682005c47904a5 0xa00cc3c103d2 0x163c17c4003818a 0x35242c384bd0302)) (q (w 0xa946df401d8ace 0xa615888870692 0x2e22784910015 0x192c61980290fd5) (w 0xa6007815915d2 0x192c61980191239 0xac4443878915d2 0xd9462184668033))))) (q (q (q (q (w 0x2d3403883c4805b 0x3c016888100b3 0x12fc10784f10456 0x23b4262815d05f6) (w 0xe8a016c7f10896 0x228c44e802d1912 0x112c02c402d8fce 0x1fc41d184c5097e)) (q (w 0x1202cc8ed09e2 0x62016c001005a 0x2e57487890016 0xe8435d806f08bd) (w 0x1c3438388f7043e 0x208c161803d0e16 0x2d2a00cc64b065e 0x196427c8071083e))) (q (q (w 0x641c084510b8e 0x192c19782c307e2 0x5a200cc04b0ed6 0x349c40f82cd1296) (w 0x1c1c65c86e90d6a 0xfac325832f0d72 0x17606680d301aa 0x11442e3806b0069)) (q (w 0x6e201ac3f100ba 0x12ac41b859b0606 0x11ea02ec2c30952 0x17418a89270086) (w 0x12a416183f10456 0x1ad2025c4870096 0x35240dc870711a6 0x22b40c484ab08d6)))) (q (q (q (w 0x35424388b5001e 0x1d04003405d819a 0x1142b18475040a 0x249c50384e90086) (w 0xa402e40078c96 0x121c0258007116a 0x20c462188ac800f 0x1e740cf800f0ba6)) (q (w 0x128c1b783770cf6 0x13d460e822b11f6 0x298427e8dad00b2 0x121c325800701ea) (w 0xf3400e8034800f 0xcbc2fa80e7115a 0x121c06483eb0c96 0x1a34209402998e2))) (q (q (w 0xa467980fb063a 0xcbc243801901aa 0x663258c71000e 0x128c18685f91085) (w 0x41c086858706b6 0x1d0c01e8003069e 0x249c50384e90016 0xcbc24380190076)) (q (w 0x31c400383eb0c96 0x122409688ac8007 0x268407384a30b7a 0x13f41d18c1d004e) (w 0x1c2fa800301ea 0x40168c71090e 0x10bc4494003800a 0x2ea4129843101aa))))))) (q (q (q (q (q (q (w 0x62412485910ed6 0xe8c3f34007953e 0xcba005c8791146 0x33a00cc67b0c46) (w 0x14000889d0016 0x34f417f400b8006 0x2dec14e402785aa 0xa02014c1890802)) (q (w 0x27440fa881f0d6a 0x1fa43cb807102ce 0x1ee43548af5105a 0xa4199833d07f2) (w 0x1dd43318d490fee 0x1400083650312 0x1fac115800b0006 0xb63f7822b001e))) (q (q (w 0xa443483330631 0x3c24688ad040e 0x22e43d487c91b16 0xc00080490456) (w 0xb407a86331b5a 0x11ca014c0050016 0x57428b80330eb6 0x102444488b109d6)) (q (w 0x3d43198029081a 0xa60058005005a 0x3684083850b11f5 0x19ca016c2d5059e) (w 0x41c03f80770bf2 0x61c00c828307de 0xfba01ac03b005a 0xec00c89e100ea)))) (q (q (q (w 0xd42da403d8fda 0xec01681870032 0x334086801d0fda 0x3ab41e6803d0192) (w 0x1fac01d802d0302 0x2c01480070fd2 0xb63f18001000a 0x1b8c336805b1971)) (q (w 0x4ac386822300aa 0x209400c86230c4e 0x35640f94035807e 0x44c07786b5155e) (w 0x2af445f403d9046 0x121405c40438822 0x10c37386bd023a 0xf40f6810b06b6))) (q (q (w 0xfc01a888705a6 0x128c2738420806b 0xa0c5578c8500a6 0x41c08681f503e2) (w 0xf606a80cd059a 0xfe0fa845f1ab1 0xfc037810b1339 0x208c33182d30c52)) (q (w 0x60475687ec807f 0x644118035007e 0x1fac01e803b104a 0x641fc83370076) (w 0xa400387e9005a 0x4002800b0006 0x32409f402d8fc6 0x110421f84170916))))) (q (q (q (q (w 0x14e44b8829b004e 0xf3433285690a42 0xb4405783ee804f 0x11dc20f8470806b) (w 0x4ac0d285c30c3e 0x1ad43ad87070077 0xce00c881f0066 0x38f424a85bd0449)) (q (w 0x5c435a84bd07b6 0x4340f982831ab2 0x33400e8aaf0066 0x61c1c280350192) (w 0x22bc689813d10d2 0x310400c85f5004e 0x5ac00388ad079a 0x1f2407a86330f52))) (q (q (w 0x6a200ec0491b5a 0x15a42908971010a 0x392c0f74027879a 0xec12940338cc6) (w 0xd635e86b50eb6 0x12141a781450171 0x18c01982c9006a 0x208c088811300de)) (q (w 0x310431980490032 0xd200cc33701ea 0x35406682cd12de 0xccc01388af0032) (w 0x22b43d4816b003a 0x18cc62087c91172 0xb407a8dad0092 0x2c0008665000e)))) (q (q (q (w 0x1401485f50006 0x1fbc1bd8150800f 0x231c08f808d0012 0x9c371872b0da6) (w 0xbec0b5800d0d66 0x143c3e787af103e 0xe84284833308de 0x2c745898159072e)) (q (w 0x160c44488b11662 0x1034110821d081e 0x1994003857f0b0a 0x17d4001800b0002) (w 0x129a000c0050052 0x62c0ea8569149a 0xaac01c844710ea 0x1aca001c0011152))) (q (q (w 0xdf41448727076a 0xadc2538031044e 0x2b8417882f30b86 0x22542c681b70102) (w 0x111c43a80fb11aa 0x1600082ab0072 0x201425c848b03b5 0x25c44a5843f0f6a)) (q (w 0xb640d3853902de 0x148475685690302 0xf34001800503aa 0xaac00788dd0072) (w 0x10ea001c0011152 0x160008039088e 0x257c40381d90e6d 0x4001810f04de)))))) (q (q (q (q (q (w 0x9bc70c824a800f 0xa2c15e810f079a 0xea2004c00101ae 0xfa44038447065a) (w 0x44041400b8d56 0x3400581d6801b 0x17d406780010006 0xa005c0030022)) (q (w 0x2b9c53c400d801a 0x1f1c0b1811101d2 0x1de442984470192 0x2c453801703aa) (w 0x434380030022 0x3c00681d6801f 0x2adc18b8d58801b 0x17ac0408601046e))) (q (q (w 0x190c34f81d50b7a 0x86428a8e4909be 0x1f1c25e801502c6 0x1fec1f187250b1e) (w 0xac0ef86a71832 0x1c00588a710f2 0xc008800d1156 0x1a9c1b340078002)) (q (w 0xaf43228447065a 0x22ac00381d7002e 0xc008800b001a 0xc008889d0002) (w 0x3240ec82e08007 0x1f9c000815d0686 0x2274137895f0c7a 0xb82003c001021e)))) (q (q (q (w 0x40a005c2c101ba 0xaa2006c00103b2 0x3ec17388630466 0x264413d8172801f) (w 0xfac274805f0e86 0x59c6fa401581f6 0xa8c39c87950192 0x340ec83cd04de)) (q (w 0xf9a00cc001021e 0x4544c680cb046a 0x13241c48edf01a2 0xb9c431866502c6) (w 0x6400ec00101f6 0x1e02780070006 0x1ec21c80650805 0x76419481fd0b72))) (q (q (w 0x11c756895f0c7a 0xc33283cd04de 0x42fa810f05ce 0x25b2003c04f000e) (w 0xf4c157824f0412 0x19c06482e505c2 0x7640ab82eb0686 0x400540198002)) (q (w 0x9e09982468017 0x2b84523830b1af1 0x218c3a086b5090a 0x334a014c0fb05ce) (w 0xa5c1a980250162 0xb9c43180f307da 0x228c4e487e7074a 0xb644e8003036e))))) (q (q (q (q (w 0x228401680911139 0x374402402d809e 0x1e9c25c80c70916 0x14e40b7894b087e) (w 0x3ab42b4818112e2 0x19940168521079a 0x1c001804f0bea 0x121c007402d8002)) (q (w 0x8fc2b18e86801f 0x1444c884e9090e 0x4a019c64b01f6 0xb9c43184870ad2) (w 0x62c0278ba10fda 0x4e01680070006 0x2a240408a0502e5 0xa241134035836e))) (q (q (w 0x115407f85c30082 0xb9c43181b70102 0x12243f6403b81f6 0x272401287aa807b) (w 0x218c0ae84eb07da 0xfe00080fb05ce 0x25c4220843f0285 0x19941e685690a72)) (q (w 0x407185210006 0xfc56485bb0083 0x1c482803b007a 0x17d4001802d003a) (w 0x10e0008013009e 0x10fc1d886bf018d 0x5bc29c89710972 0x1f3c3ca83cd0ad2)))) (q (q (q (w 0xec01e85210086 0x218c332801d120a 0xc016800705ce 0x402785f50026) (w 0x10e00081cc8077 0x1bc0b480290dd5 0x10c6fa81130292 0x5cc57086a105e6)) (q (w 0xb9c43181b70b1a 0x252c19f404381f6 0x3ab42dd81810082 0x22bc00085f50f92) (w 0x132c6b140418086 0x13d410c8cb91c5e 0x89a022c3d902ae 0xadc0228655132a))) (q (q (w 0xbcc17885c30c46 0x2764040845515c2 0x3ec1738863036e 0x16641a08026808b) (w 0x4940c0847f0512 0x22bc00188b11d5a 0xd0c4e482190052 0x10402280fb02ae)) (q (w 0xff42ff40278006 0x109c2c785bd0462 0x12944b885390346 0x22c41e685690c86) (w 0x218c00186651172 0x1fb429085f505ce 0xec0208045004e 0x13c0098003005a)))))))) (q (q (q (q (q (q (w 0x44294007800e 0x9e00388668027 0x86440f8777068d 0xb60b18beb0712) (w 0x21a4013812f0005 0x73c0044027800e 0xa2c1fb800b03b6 0x26000810f057a)) (q (w 0x4ea01dc013004d 0x6043e940418002 0x2a54062826303de 0x29ac19985f70bfa) (w 0x2cec4518a291206 0x400184c908fe 0x21cc1998be0808f 0xc9c52c8105035e))) (q (q (w 0x134455822d0c8a 0x11c450832d088e 0x132400482bd002e 0xc5f584df049a) (w 0x1043e3822b0002 0x1c013803b113a 0x1f3c02487b8800f 0x2262025c003008f)) (q (w 0x13a40168c411092 0x12c2648beb131a 0x8ac00180090cca 0x22ba004c0010082) (w 0x1041158017038e 0x9c003803b0012 0x21ec5f0404b8002 0x201419984bd083a)))) (q (q (q (w 0x1bf401081af0916 0x1b6c1938a59020a 0x22e419684470c8a 0x5c0018665115e) (w 0x240258001057a 0x9c01d80410456 0x41704003800e 0x2600082de800f)) (q (w 0xb8a00bc001088d 0x417240218002 0xee00080e2804f 0x392020c00101b9) (w 0x40c8404b8002 0x13e00082bc809b 0x201a028c001057d 0x41e940538002))) (q (q (w 0x16600086da80ab 0x1ef202dc0010e39 0x43e9405d8002 0x18e00087fa80bf) (w 0x178a01bc001006d 0x441a40658002 0x1a6000885c80cf 0x2c8a035c00107c9)) (q (w 0x4439406d8002 0x1ce000832680df 0xf9a03ac00111d1 0x409140778002) (w 0xe6000803880f7 0xe9a030c00100c1 0x42dd407f8002 0x21600081d88107))))) (q (q (q (q (w 0x652044c0010335 0x4155408b8002 0x23e00082da811b 0x7a048c0010169) (w 0x4122401f8002 0x26e0008138812f 0x37a04ec00103f1 0x41cd409f8002)) (q (w 0x2604180088003 0x28e14482830e15 0x196037806503b5 0x106020804b03b5) (w 0x29e0258089000d 0x23a054c08502fd 0x2ae02982570d56 0x76c013c089004d))) (q (q (w 0x1e40e580a88113 0x76c02580268153 0x12e0378088804f 0x9a004c03b0011) (w 0x2b9c10b402780de 0x1d2a037c8a30d0e 0x119423484c10bde 0x14742df898715a2)) (q (w 0x2ac45088a70fce 0x7c01383df0542 0x58c03788a900a6 0x228c43c80130f8e) (w 0x13c01b8085113e 0x227405088670006 0x1440548236803f 0x20c004804b0116)))) (q (q (q (w 0x12e042803b001a 0x84413a8ae500d5 0x7240ee807d0126 0x1aac12b80850d0e) (w 0x16c0d5406b8156 0x1ec035816c80b7 0xa44042801f09d2 0x95c04680530d56)) (q (w 0x2332025c0850096 0x232a035c0110316 0x13a407d806b0ada 0x1ac03081d680d7) (w 0x12e00f822b0096 0x3e025800f003d 0x121c02480610fc1 0x3e00f804b001e))) (q (q (w 0xc43580130865 0x1a5c214876e8097 0x22146a785631242 0x29041358581163e) (w 0x13a45818ce711ca 0xc2c8864b0cca 0x7c008800480d7 0x7c0078015000b)) (q (w 0x12fc2e28032802b 0x13a445e8075063a 0xc47882e710c6 0x18943b7822e8067) (w 0x127c5358ce70b02 0x164432584e91482 0x543a1836d0066 0x1417380fb10c6)))))) (q (q (w 0x12a00ac01f001e 0x3c00f801500d6 0x53c00f400f800a 0x940144015801e) (w 0x21a200fc0fb1392 0x96007801500c2 0x1f2401d801500d1 0x94458887d0132)) (w 0xc00788ad000a 0x8412881aa800b 0xc01d8143013e 0x1f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14966743195),(1,229),(2,127),(3,101167016476820),(4,12349489309),(5,12349374611),(6,11007139880),(7,8117414167029421940777),(8,2072663),(9,1499293),(11,1515703),(12,738620578143133725),(13,470472832268447833186288853032),(14,4612194978517433638941),(15,1787976884513218592),(17,144295842390978568464424461939687890878493),(19,103366442139688),(21,1015915),(22,309519165886895822622431715357),(24,9297717516134767058975),(26,77380660758732453118812182),(27,125350835830825),(28,16912941180),(29,1286293),(30,126452226637911),(31,3579060193706555727900),(32,1220742),(33,34155954865785855027781660),(34,311998673001206865688713830429),(35,702630267856805916),(36,563008234047856671),(38,1315075283132653572),(39,1499315),(40,1532083),(41,2072765),(42,1548462),(43,100062068400182),(44,17114259606),(45,68915560921584441387679785),(46,16980041892),(47,12617965732),(49,17114833116),(50,103366442500230),(51,6789068420597026693212),(54,4612172457767766163484),(57,17114259591),(59,153825244086817491713834672315841904689156),(60,9195020328),(63,9408979020254293721236),(64,495452587550908438),(65,1548445),(66,1515560),(70,16912449576),(71,1153025970829393960),(72,9408924972658101518512),(74,1076416939481702422),(75,8892375579808234537000),(77,16624501091795206563577864),(78,135252615290920),(81,14905478176593219559465),(82,17047003262),(83,101167016222760),(86,6715177851064324644918),(89,77077913376038259933241399),(95,55529901105197),(108,9371513511724091973719),(126,26296424220596698611761156),(127,436896996302045215),(155,17114325164),(175,63474066329025932306391076),(176,15944395137032),(185,51682885427238),(190,8855464044821544992828),(206,140203907670112),(231,100616522227752),(235,12214829110),(237,9798992004),(238,16175145000),(253,38085258954455229361668140),(263,3911115110478942609412),(268,22542136090629),(275,311992928463484654830424932374),(277,1966192),(282,47832446869511),(294,68725986951197),(295,11879702568),(299,16174686248),(307,38085074311363110877102110),(323,12416639016),(329,631424986976108392359537361068),(349,311992928684886119410523422742),(375,309517049934652090946167545877),(386,851271047671849061),(425,508960089508675615),(429,53332421566486),(452,62128917159965),(455,1010196855158174857030407831584),(456,2555863416547847753644210674499614),(463,563012082607030340),(474,391843407372558341),(479,101554380988563622422233104),(505,3911115110478942609445),(522,2515281263461055152095204502405148),(554,7181492262),(575,563012082002665501),(595,8322285655),(634,6107619359),(773,68726255394893),(793,22542068924433),(820,563003285573984285),(848,62125158744081),(856,56631426015279),(862,1842008532686258180),(890,3350821),(908,53330005188628),(920,47833453936695),(940,3318097),(975,463926289976598566),(1039,47831507533831),(1073,1491011),(1090,68726725288027),(1143,53332152991775),(1154,436896996302069777),(1189,62125158727697),(1213,563012082606932016),(1216,563012082606768164),(1222,16912310364),(1279,563017031214735452),(1294,1237125),(1326,47832446959624),(1363,563009333827960868),(1393,563012082607079492),(1409,138553766846531),(1429,563003834994483255),(1430,138546787393569),(1444,486444287844851717),(1445,262472305868950137102397882384),(1446,277330608654923736974124138512),(1474,29017208394613598147706884),(1484,563009333827764284),(1492,563012082606833700),(1525,68725987065885),(1529,563012083211083824),(1548,17114833053),(1664,68726724984891),(1693,1148550411634393254),(1697,62129655373895),(1704,436900846203625504),(1708,14610330271413866733609),(1713,68726725247027),(1733,141304357847136),(1745,9445881440274957778999),(1797,62129655373872),(1855,418872699906048006),(1868,98531217871284160153518086),(1883,6442721309),(1903,436896996301971476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2741022 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x56001805b000d 0x1da010c09d004d 0xf5c69d40258196 0x137c0b984a3035e) (w 0x21a2014c0fb0166 0x643fb4033815a 0x21dc052800d0fae 0xe0c00d4019800a)) (q (w 0x76c02a81cf049e 0x294053805f0016 0x1400c804f010a 0x1e404b81368017) (w 0x7740488027011e 0x2c12b86a9010a 0x124c03140198456 0x2c2fa803900fe))) (q (q (w 0x2ea200dc003010a 0x57438c835305de 0xec3f3818100ce 0x22144518085001a) (w 0x9e001889f0b22 0xe7c553846507e5 0x1f1c1c484c9049a 0x6c2c88885004e)) (q (w 0x6444f88671146 0x1243f5401b8006 0x12600188bd004f 0x18fc0c0815f00cd) (w 0x214004800d0076 0x3600e80468013 0x2a9c37a802f0099 0x13241c7839f08fe)))) (q (q (q (w 0x3443787c302c6 0x23402485910012 0x64431801b0022 0x23400488ac801b) (w 0x26001800b1832 0x19c73f813502f9 0x44411a80c90196 0x22b407d85f5022a)) (q (w 0x3adc001889d094e 0x2404288690f92 0x27fa004c00d0032 0x189c15d400d8c9a) (w 0x16445cc8ae3017e 0xce46804019800a 0x36261800c8037 0xa1c32280730041))) (q (q (w 0x89a004c00b0012 0x140db82f30d62 0x364470400b8012 0x1401b88d90022) (w 0x1445c80030012 0x23bc6a884148043 0x23543fa8b2d09d6 0x1fac3cf800a805f)) (q (w 0x368c04080ff0a8a 0x2e01e81b708aa 0x2401b80fb0ada 0xa4005403d8006) (w 0xd6c354802f007a 0xdc008886301f6 0x15c0018009024e 0x2e0018009006e))))) (q (q (q (q (w 0x13ac0188e9911dd 0x1d143fa8009103e 0x3b7c40f80cb0d7a 0xdc3ea81630432) (w 0x1f32018c0030012 0xab4014861b012a 0x3ec3ca803d08fa 0x4401886a9120a)) (q (w 0xc0048863006e 0x358c1a082ba8053 0x11245a6842d0ce6 0x9343348beb131a) (w 0xd6c01880290992 0x4443180fb120a 0x14010800b006e 0x8a014c0030012))) (q (q (w 0x2fac305844909c2 0x75c3e18163049a 0x2c014886f10d6 0x240108863006e) (w 0x362c01a400b8006 0x227407d819d115e 0x24010800b10d2 0x287400a400b8456)) (q (w 0x5c02c80730082 0x840058009009e 0xc01b889c8017 0xefc2ff40158012) (w 0xa3405181fb0eb2 0x2400285910506 0xd6c431802e8043 0x92011c1d701f6)))) (q (q (q (w 0x3b7c10c8389103e 0x44253802302c6 0x75c431800b0056 0x192008c009002a) (w 0x17402980a500e6 0x4402780170072 0x36445c4011800a 0x8e002801511b2)) (q (w 0x5445e80271159 0x11a410740258006 0x16444bd8e0b076a 0x3f2013c0090016) (w 0x29744c083911692 0x89c0da81eb03ce 0x6401382890506 0xfc07d835b0b22))) (q (q (w 0x1fbc00280090016 0x2caa013c009007e 0x149c04d81fb090a 0x382c00c81b1030a) (w 0x1a844a58a5d17e6 0x3ec038828d0c66 0x24002800b0b22 0x181c3058b4a8053)) (q (w 0xa4a015c5911c16 0x18e40288001026e 0x5040a1800f010e 0xa24141806d097a) (w 0x5ac3f484f50056 0x22bc32180290f52 0x1f24021803b0106 0x5443180271162)))))) (q (q (q (w 0x2c01180250b22 0x582000c0090022 0xaa007c00900e2 0x55c006801f1ab2) (w 0x3ec00785910036 0x350c398400d8012 0xa24141802104ce 0x24002800b0b22)) (q (w 0xed43058b84803f 0x6400f8e0b0c0e 0x6c458800f001a 0x1644000801d008a) (w 0x440058863004a 0x14004801501f6 0x443780328003 0x1f2a000c0150022))) (q (q (w 0x1a006c0030026 0x1e0208065060a 0x5c00987d700e6 0x2c0068005009e) (w 0x13244c6802c801b 0x19940058b03001a 0x1a004c0030012 0x22e44568073002e)) (w 0x13c008800b0012 0x1400180150002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,(R u108 (R u100 Z1864 100) 108),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z270 u5 5),Z4087,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1188,Z2064,(R Z3207 u122 122)⟩,⟨Z532,Z1388,Z2404,Z3506⟩,⟨Z883,(R u96 Z1583 96),(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨(R Z376 u136 136),(R Z4126 u107 107),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1222 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3262⟩,⟨(R Z644 u5 5),(R u21 Z1462 21),(R u121 Z2516 121),Z3603⟩,⟨Z926,(R u96 Z1647 96),Z2776,Z3902⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z443 65),Z4144,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),Z2333,Z3351⟩,⟨Z720,Z1520,(R Z2593 u122 122),Z3645⟩,⟨Z957,(R u101 (R u65 Z1703 65) 101),Z2812,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z503 106),Z4167,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1338 u122 122),Z2383,Z3445⟩,⟨(R u12 Z788 12),Z1544,Z2644,Z3703⟩,⟨Z986,(R Z1788 u36 36),Z2841,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1036,(R u37 Z1876 37),Z2888⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,Z1195,(R u121 (R u106 Z2096 106) 121),Z3226⟩,⟨(R u12 Z567 12),Z1392,Z2437,Z3522⟩,⟨Z898,Z1592,(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z403,(R Z4131 u107 107),Z403,Z403⟩,(R u96 Z1226 96),(R u37 Z2281 37),(R u96 Z3299 96)⟩,⟨Z672,(R u85 Z1482 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3609⟩,⟨Z930,(R u96 Z1654 96),Z2791,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u37 Z1960 37),Z3105⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1293,Z2345,Z3359⟩,⟨Z743,(R u96 Z1529 96),Z2613,Z3663⟩,⟨Z967,(R u106 (R u100 Z1749 100) 106),Z2816,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4056 u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1143 21),Z2025,Z3168⟩,⟨Z512,Z1352,Z2388,Z3469⟩,⟨(R Z801 u32 32),Z1553,(R u100 Z2676 100),Z3746⟩,⟨Z992,Z1810,Z2851,(R (R Z3972 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,(R u37 (R Z1888 u5 5) 37),Z2903⟩,⟨⟨Z332,Z4095,Z332,Z332⟩,(R Z1204 u32 32),(R u106 Z2152 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1425 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨Z904,(R u96 Z1635 96),Z2764,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z408 1),(R Z4135 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3318⟩,⟨Z687,Z1496,Z2571,Z3613⟩,⟨Z941,(R u96 Z1658 96),Z2795,Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4040 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z470 12),Z4154,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2361 106),Z3382⟩,⟨(R Z748 u143 143),Z1536,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3670⟩,⟨Z971,(R u100 Z1754 100),Z2826,Z3956⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4060,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1157 85),(R Z2033 u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z517 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2392,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1570,(R u100 Z2683 100),Z3756⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u100 Z1849 100) 108),Z2856,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1049 21),(R u101 Z1892 101),Z2909⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4101,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u96 Z1216 96),Z2185,Z3258⟩,⟨(R Z639 u5 5),(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨Z922,(R u96 Z1642 96),Z2768,Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R Z429 u137 137),(R Z4140 u112 112),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3323⟩,⟨(R Z695 u142 142),Z1510,(R Z2588 u122 122),Z3639⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),Z2803,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨(R Z484 u42 42),Z4160,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1328,(R u106 Z2374 106),Z3422⟩,⟨Z781,(R u96 Z1540 96),Z2639,Z3694⟩,⟨Z981,Z1782,Z2837,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4083 u107 107),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1169 85),Z2047,Z3199⟩,⟨(R u12 Z521 12),Z1381,Z2399,Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1574 u32 32),(R u100 Z2692 100),Z3810⟩,⟨Z1017,(R u108 (R u100 Z1858 100) 108),Z2863,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1028,(R u100 Z1867 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z272 u5 5),Z4088,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1189,(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨Z538,Z1389,Z2406,Z3517⟩,⟨Z894,(R u96 Z1584 96),(R u37 (R u21 Z2719 21) 37),Z3818⟩⟩,⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨⟨(R Z378 u136 136),(R Z4127 u107 107),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1223 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3263⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1470 u157 157),Z2541,Z3604⟩,⟨Z927,(R u96 Z1650 96),Z2777,Z3904⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4029,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1083 21),Z1957,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),Z2339,Z3352⟩,⟨Z723,(R Z1521 u32 32),Z2594,Z3649⟩,⟨Z958,(R u101 (R u65 Z1704 65) 101),Z2813,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),Z2011,Z3155⟩,⟨(R u106 Z504 106),(R Z1339 u122 122),Z2385,Z3446⟩,⟨(R u12 Z790 12),Z1545,Z2645,Z3704⟩,⟨Z988,(R u100 Z1797 100),Z2842,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3992,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,(R u37 Z1879 37),Z2889⟩,⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1198,(R u121 (R u106 Z2100 106) 121),Z3227⟩,⟨(R u12 Z570 12),Z1393,Z2439,Z3524⟩,⟨Z899,Z1597,(R u101 (R u85 Z2745 85) 101),Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z404,(R Z4132 u107 107),Z404,Z404⟩,Z1227,(R u37 Z2284 37),(R u96 Z3305 96)⟩,⟨Z678,(R u85 Z1488 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3610⟩,⟨Z932,(R u96 Z1655 96),Z2792,Z3910⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z460 12),Z4150,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1296,Z2349,Z3372⟩,⟨(R Z745 u143 143),(R u96 Z1530 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩,⟨Z968,(R u100 Z1750 100),Z2823,Z3953⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4057,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1144 21),Z2026,Z3178⟩,⟨(R u12 Z513 12),Z1358,Z2389,Z3471⟩,⟨(R u96 Z817 96),Z1565,Z2677,Z3747⟩,⟨Z995,(R Z1817 u107 107),Z2852,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u101 Z1889 101),Z2906⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,(R Z1206 u32 32),(R u108 (R u106 Z2156 106) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1431 96),(R (R Z2457 u44 44) u176 176),Z3547⟩,⟨Z906,(R u96 Z1637 96),Z2765,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z415 1),(R Z4136 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1242 57),(R Z2299 u173 173),Z3319⟩,⟨Z689,Z1500,Z2574,Z3632⟩,⟨Z943,Z1659,Z2796,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4041 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z471 12),Z4155,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2362 106),Z3384⟩,⟨(R Z749 u143 143),(R u96 Z1537 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3689⟩,⟨Z972,(R u106 Z1755 106),Z2829,Z3957⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4061,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1159 85),(R Z2034 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z518 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1571,(R u100 Z2685 100),Z3765⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 (R u100 Z1852 100) 108),Z2858,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2910⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,(R u96 Z1217 96),Z2188,Z3259⟩,⟨(R Z640 u5 5),(R u21 Z1452 21),Z2488,Z3598⟩,⟨Z923,(R u96 Z1643 96),Z2770,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4025 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1935 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1254 57),(R u101 Z2317 101),Z3325⟩,⟨Z708,Z1517,(R Z2589 u122 122),Z3641⟩,⟨Z953,(R u37 (R u1 Z1678 1) 37),Z2804,Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨(R u106 Z492 106),Z4161,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1331,Z2375,Z3427⟩,⟨(R u12 Z782 12),(R u96 Z1541 96),Z2641,Z3696⟩,⟨Z982,Z1785,Z2838,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4084 u107 107),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R u100 Z2049 100),Z3204⟩,⟨(R u12 Z522 12),Z1384,Z2400,Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1575 u32 32),(R Z2695 u124 124),Z3811⟩,⟨Z1019,(R u108 (R u100 Z1859 100) 108),Z2869,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1029,(R u37 Z1873 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z284,Z4089,Z284,Z284⟩,Z1192,(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1390,Z2408,Z3519⟩,⟨Z896,(R u96 Z1586 96),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z400,(R Z4128 u107 107),Z400,Z400⟩,Z1224,Z2276,Z3292⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1475 85),Z2548,Z3606⟩,⟨Z928,(R u96 Z1651 96),Z2778,Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z1958,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1277 121),Z2343,Z3353⟩,⟨Z728,(R Z1524 u32 32),Z2606,Z3651⟩,⟨Z959,Z1712,Z2814,Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),Z2019,Z3158⟩,⟨(R u106 Z505 106),(R Z1340 u122 122),Z2386,Z3447⟩,⟨Z792,Z1546,Z2646,Z3706⟩,⟨Z989,(R u100 Z1798 100),Z2849,(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3997 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u37 Z1880 37),Z2899⟩,⟨⟨(R Z323 u5 5),Z4093,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1201,(R u108 (R u106 Z2144 106) 108),Z3231⟩,⟨(R u12 Z576 12),(R u96 Z1421 96),Z2444,Z3525⟩,⟨Z901,(R Z1605 u79 79),(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨Z405,(R Z4133 u112 112),Z405,Z405⟩,(R u96 Z1228 96),(R u37 Z2285 37),(R (R Z3311 u112 112) u124 124)⟩,⟨Z683,(R u85 Z1490 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3611⟩,⟨Z934,(R u96 Z1656 96),Z2793,Z3911⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4036,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z462 12),Z4152,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1305,(R Z2351 u42 42),Z3373⟩,⟨(R Z746 u143 143),Z1532,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩,⟨Z969,(R u106 (R u100 Z1752 100) 106),Z2824,Z3954⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4058,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1154 u151 151),Z2027,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z515 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2390,Z3488⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1566,(R u100 Z2679 100),Z3749⟩,⟨Z1001,(R u108 (R u100 Z1846 100) 108),Z2854,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u101 Z1890 101),Z2907⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u96 Z1213 96),(R (R u106 Z2168 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1444 u76 76) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩,⟨Z920,(R u96 Z1640 96),Z2766,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1914 37),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),(R Z4137 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3321⟩,⟨Z690,Z1506,Z2583,Z3633⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),Z2797,Z3916⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4042,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z473 12),Z4158,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2372 106),Z3412⟩,⟨Z777,(R u96 Z1538 96),Z2627,Z3690⟩,⟨Z979,(R u106 Z1758 106),Z2830,Z3959⟩⟩,⟨⟨⟨Z173,Z4063,Z173,Z173⟩,(R u85 Z1166 85),(R u100 Z2043 100),Z3186⟩,⟨(R u12 Z519 12),Z1369,Z2395,Z3496⟩,⟨(R u21 (R u1 Z847 1) 21),Z1572,Z2686,Z3767⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1854 100),Z2859,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1052 21),(R u101 Z1895 101),Z2911⟩,⟨⟨Z360,(R (R Z4124 u107 107) u112 112),Z360,Z360⟩,(R u96 Z1219 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3260⟩,⟨(R Z642 u5 5),(R u21 Z1456 21),(R u57 Z2490 57),Z3599⟩,⟨Z924,(R u96 Z1645 96),Z2771,Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),Z2329,Z3327⟩,⟨Z718,Z1518,(R Z2591 u122 122),Z3642⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),Z2806,Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4163,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1336 u122 122),(R Z2379 u112 112),Z3430⟩,⟨(R u12 Z784 12),(R u96 Z1542 96),Z2642,Z3697⟩,⟨Z983,(R Z1786 u36 36),Z2839,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4085 u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1180,(R u100 Z2056 100),(R Z3205 u122 122)⟩,⟨Z528,Z1386,Z2401,Z3503⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1577 u32 32),Z2700,Z3814⟩,⟨Z1022,(R u108 (R u100 Z1861 100) 108),Z2875,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1030,(R u37 Z1875 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,Z1194,(R Z2086 u42 42),Z3211⟩,⟨(R u12 Z566 12),Z1391,(R (R (R Z2430 u79 79) u107 107) u112 112),Z3521⟩,⟨Z897,(R u96 Z1588 96),(R u101 (R u85 Z2736 85) 101),Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z402,(R Z4129 u107 107),Z402,Z402⟩,(R u96 Z1225 96),(R u37 Z2278 37),(R u96 Z3294 96)⟩,⟨Z671,(R u85 Z1481 85),Z2551,Z3608⟩,⟨Z929,(R u96 Z1653 96),Z2790,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1102 u150 150),(R u37 Z1959 37),(R u121 Z3040 121)⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1288,Z2344,Z3357⟩,⟨Z734,(R u96 Z1527 96),Z2610,Z3661⟩,⟨Z962,(R (R Z1734 u36 36) u42 42),Z2815,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4055 u107 107),Z141,Z141⟩,(R u21 Z1142 21),Z2020,Z3167⟩,⟨(R Z506 u76 76),Z1341,Z2387,Z3449⟩,⟨(R u12 Z795 12),Z1551,Z2674,Z3742⟩,⟨Z990,(R u100 Z1801 100),Z2850,(R (R Z3971 u79 79) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,(R u37 Z1885 37),Z2901⟩,⟨⟨(R Z324 u5 5),Z4094,(R Z324 u5 5),(R Z324 u5 5)⟩,(R Z1203 u32 32),(R u108 (R u106 Z2147 106) 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1422,Z2450,Z3545⟩,⟨Z903,(R u96 Z1634 96),Z2753,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z406,(R Z4134 u112 112),Z406,Z406⟩,Z1235,(R u37 Z2287 37),Z3317⟩,⟨Z684,(R u85 Z1493 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3612⟩,⟨Z936,(R u96 Z1657 96),Z2794,Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3375⟩,⟨(R Z747 u143 143),Z1533,(R (R Z2617 u52 52) u179 179),Z3668⟩,⟨Z970,(R u106 (R u100 Z1753 100) 106),Z2825,Z3955⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4059,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1156 85),Z2031,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z516 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2391,Z3489⟩,⟨Z830,Z1569,Z2680,Z3752⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1848 100),Z2855,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1045 21),(R u101 Z1891 101),Z2908⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4100,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1215,Z2181,Z3252⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩,⟨Z921,(R u96 Z1641 96),Z2767,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1931 u166 166),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z421 1),(R Z4139 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3322⟩,⟨(R Z693 u142 142),Z1507,Z2586,Z3635⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),Z2802,Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z3132 121)⟩,⟨⟨Z476,Z4159,Z476,Z476⟩,Z1322,(R u106 Z2373 106),Z3417⟩,⟨(R u12 Z778 12),(R u96 Z1539 96),Z2630,Z3691⟩,⟨Z980,Z1765,Z2832,Z3960⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4064,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1168 85),(R u100 Z2044 100),Z3198⟩,⟨(R u12 Z520 12),Z1375,Z2398,Z3498⟩,⟨(R u21 (R u1 Z849 1) 21),Z1573,(R u100 Z2689 100),Z3774⟩,⟨Z1016,(R u108 (R u100 Z1855 100) 108),Z2862,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨(R Z375 u136 136),(R Z4125 u107 107),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1221,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3261⟩,⟨(R Z643 u5 5),(R u21 Z1461 21),Z2511,Z3602⟩,⟨Z925,(R u96 Z1646 96),Z2773,Z3901⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),Z2332,Z3328⟩,⟨Z719,Z1519,(R Z2592 u122 122),Z3644⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),Z2811,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R u121 Z3144 121)⟩,⟨⟨Z502,Z4164,Z502,Z502⟩,(R Z1337 u122 122),Z2382,Z3443⟩,⟨Z786,Z1543,Z2643,Z3701⟩,⟨Z985,(R Z1787 u36 36),Z2840,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4086 u112 112),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1182,(R Z2061 u112 112),(R Z3206 u122 122)⟩,⟨Z531,Z1387,Z2402,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1580 96),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z1023,(R u108 (R u100 Z1862 100) 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
